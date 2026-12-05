/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Landweber–Lipton–Robertson (1981): Computable Complexity Core & `P`-Splittability

This module establishes the 100%-computable uniform deterministic and nondeterministic
polynomial-time machine model, structural predicates, and lazy delayed-diagonalization engine
underlying our formalization of:

> Lawrence H. Landweber, Richard J. Lipton, and Edward L. Robertson,
> *"On the structure of sets in NP and other complexity classes"*,
> *Theoretical Computer Science* **15**(2):181–200 (1981),
> `doi:10.1016/0304-3975(81)90069-4`.

## Main Components

1. **Binary Words, Pairing, Ranking, Binary Naturals, and Census (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, Boolean language algebra (`langInter`, `langDiff`,
     `langUnion`, `langCompl`, `LangSubset`), self-delimiting bit-doubling pairing
     `pairWord`/`unpairWord`, bijective base-2 word ranking `rankWord`/`unrankWord`, canonical
     LSB-first `natToBits`/`bitsToNat`, exhaustive word slices `wordsOfLen`/`wordsOfLenLE`,
     `census`, and polynomial growth bounds `polyBound`.
2. **Concrete Clocked Machine Model (`LLRProg`) & Gödel Coding (`Section 2`):**
   - Concrete 8-constructor program syntax `LLRProg` with a universal clocked self-simulator
     `.sim`, bijective Gödel coding `encodeProg`/`decodeProg` (`decodeProg_encodeProg`), and
     fuel-monotone deterministic step-counted operational semantics `evalProg`/`evalLoop`
     satisfying `evalProg_steps_le`, `evalProg_mono`, `evalProg_det`, and `evalProg_out_length_le`.
3. **Complexity Classes, Combinators, and Structural Predicates (`Section 3`):**
   - `PolyTimeFn`, `PolyTimeLang` (`InP`), `NPLang` (`InNP`), `RecursiveLang`, `PolyManyOneRed`,
     `IsInfinite`, `IsFinite`, `IsSparse`, `IsTally`, `IsPImmune`, `IsPBiImmune`, `PSplittable`,
     and `FiniteSymmDiff`.
   - Full compositional `PolyTimeFn` combinator algebra (including `.sim` and polynomial-invariant
     `.loop`), Boolean closures of `PolyTimeLang`, intersection/difference closures of `NPLang` with
     `PolyTimeLang`, finite-variation invariance, `IsTally → IsSparse`, and `NPLang → RecursiveLang`.
4. **Constructive `InP` Enumeration & Lazy Delayed-Diagonalization Engine (`Section 4`):**
   - Effective enumeration `clockedP` of all `PolyTimeLang` deciders (`exists_clockedP_of_inP`,
     `clockedP_inP`).
   - Constructive lookback gap filter `llr81GapFilter` provably in `PolyTimeLang` via an explicit
     `LLRProg` simulation loop (`llr81GapFilter_inP`).
   - **Flagship Theorem 1 (`llr81_recursive_nonP_is_psplittable`):** Every recursive language
     `A ∉ InP` admits `S ∈ InP` with `(A ∩ S) ∉ InP` and `(A \ S) ∉ InP`, partitioning `A` into
     disjoint non-`P` pieces (and by induction into arbitrarily many disjoint non-`P` pieces,
     `llr81_recursive_nonP_k_way_split`).
   - **Flagship Theorem 2 (`llr81_np_nonP_splits_into_np_nonP`):** Every `A ∈ InNP \ InP` splits
     via `S ∈ InP` into disjoint halves `A ∩ S ∈ InNP \ InP` and `A \ S ∈ InNP \ InP`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.LLR81SplittabilityAndDensityCore

/-! ## Section 1: Binary Words, Pairing, Ranking, Binary Naturals, and Census -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words represented by its total characteristic predicate. -/
abbrev Lang := Word → Bool

/-- A class of binary decision languages. -/
abbrev LangClass := Lang → Prop

/-- Leading-bit truthiness convention for word-valued computations. -/
def toBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `toBool` on a single-bit word `[b]` equals `b`. -/
@[simp] theorem toBool_singleton (b : Bool) : toBool [b] = b := by
  cases b <;> rfl

/-- `toBool` on `true :: w` is `true`. -/
@[simp] theorem toBool_cons_true (w : Word) : toBool (true :: w) = true := rfl

/-- `toBool` on `false :: w` is `false`. -/
@[simp] theorem toBool_cons_false (w : Word) : toBool (false :: w) = false := rfl

/-- `toBool` on `[]` is `false`. -/
@[simp] theorem toBool_nil : toBool [] = false := rfl

/-- The empty language rejecting every binary word. -/
def emptyLang : Lang := fun _ => false

/-- The universal language accepting every binary word. -/
def fullLang : Lang := fun _ => true

/-- Pointwise intersection `A ∩ B` of two binary languages. -/
def langInter (A B : Lang) : Lang := fun x => A x && B x

/-- Pointwise set difference `A \ B` of two binary languages. -/
def langDiff (A B : Lang) : Lang := fun x => A x && !(B x)

/-- Pointwise union `A ∪ B` of two binary languages. -/
def langUnion (A B : Lang) : Lang := fun x => A x || B x

/-- Pointwise complement `¬ A` of a binary language. -/
def langCompl (A : Lang) : Lang := fun x => !(A x)

/-- Language inclusion `B ⊆ A`. -/
def LangSubset (B A : Lang) : Prop := ∀ x : Word, B x = true → A x = true

/-- Unary encoding `1^n` of exact bit-length `n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- Exact bit-length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := List.length_replicate

/-- `unary 0` is the empty word `[]`. -/
@[simp] theorem unary_zero : unary 0 = [] := rfl

/-- `unary (n + 1)` prepends `true` to `unary n`. -/
@[simp] theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := rfl

/-- Self-delimiting bit-doubling pairing: each bit of `u` is doubled, followed by `01`, then `v`. -/
def pairWord : Word → Word → Word
  | [], v => false :: true :: v
  | b :: u, v => b :: b :: pairWord u v

/-- Exact bit-length of `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 2 + v.length := by
  induction u with
  | nil => simp [pairWord]; omega
  | cons b us ih =>
      simp only [pairWord, List.length_cons, ih]
      omega

/-- Total linear-time inverse of `pairWord`. -/
def unpairWord : Word → Word × Word
  | [] => ([], [])
  | [_] => ([], [])
  | false :: true :: rest => ([], rest)
  | true :: false :: rest => ([], rest)
  | false :: false :: rest =>
      let p := unpairWord rest
      (false :: p.1, p.2)
  | true :: true :: rest =>
      let p := unpairWord rest
      (true :: p.1, p.2)

/-- First projection of `unpairWord`. -/
def fstWord (w : Word) : Word := (unpairWord w).1

/-- Second projection of `unpairWord`. -/
def sndWord (w : Word) : Word := (unpairWord w).2

/-- `unpairWord` is an exact left inverse of `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = (u, v) := by
  induction u with
  | nil => rfl
  | cons b us ih => cases b <;> simp [pairWord, unpairWord, ih]

/-- First projection recovers `u` from `pairWord u v`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by
  simp [fstWord]

/-- Second projection recovers `v` from `pairWord u v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by
  simp [sndWord]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {u₁ v₁ u₂ v₂ : Word}
    (h : pairWord u₁ v₁ = pairWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h' := congrArg unpairWord h
  simpa only [unpairWord_pairWord, Prod.mk.injEq] using h'

/-- Sum of component lengths under `unpairWord` never exceeds input length. -/
theorem unpairWord_length_le (w : Word) :
    (unpairWord w).1.length + (unpairWord w).2.length ≤ w.length := by
  match w with
  | [] => simp [unpairWord]
  | [_] => simp [unpairWord]
  | false :: true :: rest => simp [unpairWord]; omega
  | true :: false :: rest => simp [unpairWord]; omega
  | false :: false :: rest =>
      have ih := unpairWord_length_le rest
      simp only [unpairWord, List.length_cons] at ih ⊢
      omega
  | true :: true :: rest =>
      have ih := unpairWord_length_le rest
      simp only [unpairWord, List.length_cons] at ih ⊢
      omega

/-- Left projection length bound for `fstWord`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length :=
  le_trans (Nat.le_add_right _ _) (unpairWord_length_le w)

/-- Right projection length bound for `sndWord`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length :=
  le_trans (Nat.le_add_left _ _) (unpairWord_length_le w)

/-- Bijective base-2 ranking of binary words into `Nat`. -/
def rankWord : Word → Nat
  | [] => 0
  | b :: bs => 2 * rankWord bs + (if b then 2 else 1)

/-- Bijective base-2 unranking from `Nat` to `Word`. -/
def unrankWord : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: unrankWord (n / 2)

/-- `rankWord` is a left inverse of `unrankWord`. -/
@[simp] theorem rankWord_unrankWord (n : Nat) : rankWord (unrankWord n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [unrankWord, rankWord]
      | succ m =>
          simp only [unrankWord, rankWord]
          have hlt : m / 2 < m + 1 := by omega
          rw [ih (m / 2) hlt]
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] <;> omega

/-- `unrankWord` is a left inverse of `rankWord`. -/
@[simp] theorem unrankWord_rankWord (w : Word) : unrankWord (rankWord w) = w := by
  induction w with
  | nil => simp [rankWord, unrankWord]
  | cons b bs ih =>
      cases b with
      | false =>
          have h1 : rankWord (false :: bs) = (2 * rankWord bs) + 1 := rfl
          rw [h1, unrankWord]
          have hmod : (2 * rankWord bs) % 2 = 0 := Nat.mul_mod_right 2 (rankWord bs)
          have hdiv : (2 * rankWord bs) / 2 = rankWord bs := by omega
          simp [hmod, hdiv, ih]
      | true =>
          have h1 : rankWord (true :: bs) = (2 * rankWord bs + 1) + 1 := rfl
          rw [h1, unrankWord]
          have hmod : (2 * rankWord bs + 1) % 2 = 1 := by omega
          have hdiv : (2 * rankWord bs + 1) / 2 = rankWord bs := by omega
          simp [hmod, hdiv, ih]

/-- Length of `unrankWord n` never exceeds `n`. -/
theorem unrankWord_length_le (n : Nat) : (unrankWord n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [unrankWord]
      | succ m =>
          simp only [unrankWord, List.length_cons]
          have hlt : m / 2 < m + 1 := by omega
          have hih := ih (m / 2) hlt
          omega

/-- Canonical LSB-first binary representation of a natural number (`0 ↦ []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- Value of an LSB-first binary word. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat` recovers `n` from `natToBits n`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits, bitsToNat]
      | succ m =>
          simp only [natToBits, bitsToNat]
          have hlt : (m + 1) / 2 < m + 1 := by omega
          rw [ih ((m + 1) / 2) hlt]
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm | hm <;> simp [hm] <;> omega

/-- Length of `natToBits n` never exceeds `n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          simp only [natToBits, List.length_cons]
          have hlt : (m + 1) / 2 < m + 1 := by omega
          have hih := ih ((m + 1) / 2) hlt
          omega

/-- Upper bound: `n < 2 ^ (natToBits n).length` for every `n : Nat`. -/
theorem lt_two_pow_natToBits_length (n : Nat) : n < 2 ^ (natToBits n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          simp only [natToBits, List.length_cons, Nat.pow_succ]
          have hlt : (m + 1) / 2 < m + 1 := by omega
          have hih := ih ((m + 1) / 2) hlt
          omega

/-- Lower bound: for every `n > 0`, `2 ^ ((natToBits n).length - 1) ≤ n`. -/
theorem two_pow_pred_natToBits_length_le {n : Nat} (hn : 0 < n) :
    2 ^ ((natToBits n).length - 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => omega
      | succ m =>
          by_cases h0 : (m + 1) / 2 = 0
          · have hm : m = 0 := by omega
            subst hm
            simp [natToBits]
          · have hpos : 0 < (m + 1) / 2 := Nat.pos_of_ne_zero h0
            have hlt : (m + 1) / 2 < m + 1 := by omega
            have hih := ih ((m + 1) / 2) hlt hpos
            have hlen_pos : 1 ≤ (natToBits ((m + 1) / 2)).length := by
              cases hq : (m + 1) / 2 with
              | zero => omega
              | succ q => simp [natToBits]
            simp only [natToBits, List.length_cons, Nat.add_sub_cancel]
            have hpow : 2 ^ (natToBits ((m + 1) / 2)).length =
                2 ^ ((natToBits ((m + 1) / 2)).length - 1) * 2 := by
              conv_lhs => rw [← Nat.sub_add_cancel hlen_pos, Nat.pow_succ]
            rw [hpow]
            omega

/-- If `k + 1 ≤ (natToBits n).length`, then `2 ^ k ≤ n`. -/
theorem two_pow_le_of_natToBits_length_ge {n k : Nat} (h : k + 1 ≤ (natToBits n).length) :
    2 ^ k ≤ n := by
  have hn : 0 < n := by
    cases n with
    | zero => simp [natToBits] at h
    | succ m => omega
  have h1 : 2 ^ k ≤ 2 ^ ((natToBits n).length - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact le_trans h1 (two_pow_pred_natToBits_length_le hn)

/-- If `2 ^ k ≤ n`, then `k + 1 ≤ (natToBits n).length`. -/
theorem natToBits_length_ge_of_two_pow_le {n k : Nat} (h : 2 ^ k ≤ n) :
    k + 1 ≤ (natToBits n).length := by
  have hlt : 2 ^ k < 2 ^ (natToBits n).length := lt_of_le_of_lt h (lt_two_pow_natToBits_length n)
  by_contra hge
  have hle : (natToBits n).length ≤ k := by omega
  have hpow : 2 ^ (natToBits n).length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
  omega

/-- Exhaustive duplicate-free list of all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- Exhaustive duplicate-free list of all binary words of length at most `n`. -/
def wordsOfLenLE : Nat → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsOfLenLE n ++ wordsOfLen (n + 1)

/-- Exact count of words in `wordsOfLen n`: `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Exact count of words in `wordsOfLenLE n`: `2 ^ (n + 1) - 1`. -/
theorem wordsOfLenLE_length (n : Nat) : (wordsOfLenLE n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsOfLenLE, List.length_append, ih, wordsOfLen_length, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      omega

/-- Membership in `wordsOfLen n` characterizes exact bit-length `n`. -/
@[simp] theorem mem_wordsOfLen_iff (n : Nat) (w : Word) :
    w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      simp only [wordsOfLen, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b bs =>
            have hbs : bs ∈ wordsOfLen n := (ih bs).mpr (by simpa using hlen)
            cases b
            · exact Or.inl ⟨bs, hbs, rfl⟩
            · exact Or.inr ⟨bs, hbs, rfl⟩

/-- `wordsOfLen n` has no duplicate entries. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      rw [wordsOfLen, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      simp

/-- Membership in `wordsOfLenLE n` characterizes bit-length at most `n`. -/
@[simp] theorem mem_wordsOfLenLE_iff (n : Nat) (w : Word) :
    w ∈ wordsOfLenLE n ↔ w.length ≤ n := by
  induction n with
  | zero => simp [wordsOfLenLE]
  | succ n ih =>
      simp only [wordsOfLenLE, List.mem_append, ih, mem_wordsOfLen_iff]
      omega

/-- `wordsOfLenLE n` has no duplicate entries. -/
theorem wordsOfLenLE_nodup (n : Nat) : (wordsOfLenLE n).Nodup := by
  induction n with
  | zero => exact wordsOfLen_nodup 0
  | succ n ih =>
      rw [wordsOfLenLE, List.nodup_append]
      refine ⟨ih, wordsOfLen_nodup (n + 1), ?_⟩
      intro x hx y hy hxy
      subst hxy
      have h1 := (mem_wordsOfLenLE_iff n x).mp hx
      have h2 := (mem_wordsOfLen_iff (n + 1) x).mp hy
      omega

/-- Census function `|A^{≤ n}|`: number of words of length `≤ n` accepted by `A`. -/
def census (A : Lang) (n : Nat) : Nat := (wordsOfLenLE n).countP A

/-- Census equals cardinality of the filtered `Finset`. -/
theorem census_eq_card (A : Lang) (n : Nat) :
    census A n = ((wordsOfLenLE n).filter A).toFinset.card := by
  rw [census, List.countP_eq_length_filter]
  exact (List.toFinset_card_of_nodup ((wordsOfLenLE_nodup n).filter A)).symm

/-- Census is monotone in the length bound `n`. -/
theorem census_mono (A : Lang) {a b : Nat} (hab : a ≤ b) : census A a ≤ census A b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      unfold census at ih ⊢
      rw [wordsOfLenLE, List.countP_append]
      omega

/-- Census is monotone under language inclusion. -/
theorem census_le_of_subset {B A : Lang} (hsub : LangSubset B A) (n : Nat) :
    census B n ≤ census A n := by
  rw [census_eq_card, census_eq_card]
  refine Finset.card_le_card ?_
  intro x hx
  simp only [List.mem_toFinset, List.mem_filter] at hx ⊢
  exact ⟨hx.1, hsub x hx.2⟩

/-- Census at length `n` is strictly bounded by `2 ^ (n + 1)`. -/
theorem census_lt_two_pow (A : Lang) (n : Nat) : census A n < 2 ^ (n + 1) := by
  have h1 : census A n ≤ (wordsOfLenLE n).length := List.countP_le_length
  rw [wordsOfLenLE_length] at h1
  have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  omega

/-- If `A` rejects every word of length in `(a, b]`, then `census A b = census A a`. -/
theorem census_eq_of_false_above {A : Lang} {a b : Nat} (hab : a ≤ b)
    (hfalse : ∀ x : Word, a < x.length → x.length ≤ b → A x = false) :
    census A b = census A a := by
  induction hab with
  | refl => rfl
  | @step m hm ih =>
      have hih : census A m = census A a :=
        ih (fun x h1 h2 => hfalse x h1 (le_trans h2 (Nat.le_succ m)))
      unfold census
      rw [wordsOfLenLE, List.countP_append]
      have hzero : (wordsOfLen (m + 1)).countP A = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have hlen := (mem_wordsOfLen_iff (m + 1) x).mp hx
        have ham : a ≤ m := hm
        have hf := hfalse x (by omega) (by omega)
        simp [hf]
      rw [hzero, Nat.add_zero]
      exact hih

/-- Injection counting lemma for `census`. -/
theorem census_le_of_inj {A B : Lang} {f : Word → Word} {m M : Nat}
    (hmap : ∀ x, x.length ≤ m → A x = true → (f x).length ≤ M ∧ B (f x) = true)
    (hinj : ∀ x₁ x₂, x₁.length ≤ m → x₂.length ≤ m → A x₁ = true → A x₂ = true →
      f x₁ = f x₂ → x₁ = x₂) :
    census A m ≤ census B M := by
  rw [census_eq_card, census_eq_card]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    have hx' : x.length ≤ m ∧ A x = true := by
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hx
    simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using
      hmap x hx'.1 hx'.2
  · intro x₁ hx₁ x₂ hx₂ hf
    have hx₁' : x₁.length ≤ m ∧ A x₁ = true := by
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hx₁
    have hx₂' : x₂.length ≤ m ∧ A x₂ = true := by
      simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hx₂
    exact hinj x₁ x₂ hx₁'.1 hx₂'.1 hx₁'.2 hx₂'.2 hf

/-- Lower-bound counting lemma from an injection `g : Fin k → Word` into `A^{≤ m}`. -/
theorem census_ge_of_inj_fin {A : Lang} {k m : Nat} (g : Fin k → Word)
    (hmap : ∀ i : Fin k, (g i).length ≤ m ∧ A (g i) = true)
    (hinj : Function.Injective g) :
    k ≤ census A m := by
  rw [census_eq_card]
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ ((wordsOfLenLE m).filter A).toFinset.card := by
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro i _
          simpa only [Finset.mem_coe, List.mem_toFinset, List.mem_filter,
            mem_wordsOfLenLE_iff] using hmap i
        · intro i _ j _ hij
          exact hinj hij

/-- Upper-bound counting lemma from a surjection `g : Fin k → Word` onto `A^{≤ m}`. -/
theorem census_le_of_surj_fin {A : Lang} {k m : Nat} (g : Fin k → Word)
    (hsurj : ∀ w : Word, w.length ≤ m → A w = true → ∃ i : Fin k, g i = w) :
    census A m ≤ k := by
  rw [census_eq_card]
  have hsub : ((wordsOfLenLE m).filter A).toFinset ⊆ Finset.univ.image g := by
    intro w hw
    have hw' : w.length ≤ m ∧ A w = true := by
      simpa only [List.mem_toFinset, List.mem_filter, mem_wordsOfLenLE_iff] using hw
    obtain ⟨i, rfl⟩ := hsurj w hw'.1 hw'.2
    exact Finset.mem_image_of_mem g (Finset.mem_univ i)
  calc
    ((wordsOfLenLE m).filter A).toFinset.card ≤ (Finset.univ.image g).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

/-- Standard polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- `polyBound` is monotone in its length argument `n`. -/
theorem polyBound_mono (c k : Nat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    polyBound c k n₁ ≤ polyBound c k n₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) k)

/-- `polyBound` is monotone in its coefficient `c` and exponent `k`. -/
theorem polyBound_le_of_le {c₁ c₂ k₁ k₂ n : Nat} (hc : c₁ ≤ c₂) (hk : k₁ ≤ k₂) :
    polyBound c₁ k₁ n ≤ polyBound c₂ k₂ n := by
  unfold polyBound
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hk)

/-- Sum of two polynomial bounds is dominated by a single polynomial bound. -/
theorem polyBound_add_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₁ k₁ n + polyBound c₂ k₂ n ≤ polyBound (c₁ + c₂) (max k₁ k₂) n := by
  have h1 : polyBound c₁ k₁ n ≤ polyBound c₁ (max k₁ k₂) n :=
    polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_left _ _)
  have h2 : polyBound c₂ k₂ n ≤ polyBound c₂ (max k₁ k₂) n :=
    polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_right _ _)
  unfold polyBound at h1 h2 ⊢
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-- Product of two polynomial bounds is an exact polynomial bound. -/
theorem polyBound_mul_eq (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₁ k₁ n * polyBound c₂ k₂ n = polyBound (c₁ * c₂) (k₁ + k₂) n := by
  unfold polyBound
  rw [Nat.pow_add]
  ring

/-- Composition of two polynomial bounds is dominated by a single polynomial bound. -/
theorem polyBound_comp_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₁ k₁ (polyBound c₂ k₂ n) ≤
      polyBound (c₁ * (c₂ + 1) ^ k₁) (k₁ * k₂) n := by
  unfold polyBound
  have hbase : c₂ * (n + 1) ^ k₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ k₂ := by
    have hpos : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow k₂ (n + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁
      ≤ c₁ * ((c₂ + 1) * (n + 1) ^ k₂) ^ k₁ :=
          Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase k₁)
    _ = c₁ * ((c₂ + 1) ^ k₁ * ((n + 1) ^ k₂) ^ k₁) := by rw [Nat.mul_pow]
    _ = c₁ * (c₂ + 1) ^ k₁ * (n + 1) ^ (k₁ * k₂) := by
          rw [← Nat.pow_mul, Nat.mul_comm k₂ k₁, Nat.mul_assoc]

/-- Elementary bound: for all `q ≥ 3`, `q + 2 < 2 ^ q`. -/
private theorem add_two_lt_two_pow {q : Nat} (hq : 3 ≤ q) : q + 2 < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [Nat.pow_succ]
      omega

/-- Exponential growth `2 ^ n` eventually strictly dominates any polynomial `polyBound c k n`. -/
theorem exists_two_pow_gt_polyBound (c k : Nat) :
    ∃ N : Nat, ∀ n ≥ N, polyBound c k n < 2 ^ n := by
  let A := 2 * k + 1
  let Q := max (A + 3) (c + 1)
  refine ⟨A * Q, fun n hn => ?_⟩
  let q := n / A
  have hApos : 0 < A := by omega
  have hq_ge : Q ≤ q := (Nat.le_div_iff_mul_le hApos).mpr (by rw [Nat.mul_comm]; exact hn)
  have hq3 : 3 ≤ q := by omega
  have hAq : A ≤ q := by omega
  have hcq : c < q := by omega
  have hA_lt : A < 2 ^ q := lt_of_le_of_lt hAq Nat.lt_two_pow_self
  have hq2_lt : q + 2 < 2 ^ q := add_two_lt_two_pow hq3
  have hn1 : n + 1 ≤ A * (q + 2) := by
    have hdiv : A * q + n % A = n := Nat.div_add_mod n A
    have hmod : n % A < A := Nat.mod_lt n hApos
    nlinarith
  have hbase : n + 1 ≤ 2 ^ (2 * q) := by
    have hmul : A * (q + 2) < 2 ^ q * 2 ^ q := Nat.mul_lt_mul'' hA_lt hq2_lt
    rw [← Nat.pow_add, show q + q = 2 * q from by omega] at hmul
    exact le_trans hn1 (Nat.le_of_lt hmul)
  have hc_lt : c < 2 ^ q := lt_trans hcq Nat.lt_two_pow_self
  have hpow : (n + 1) ^ k ≤ 2 ^ (2 * k * q) := by
    calc
      (n + 1) ^ k ≤ (2 ^ (2 * q)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ (2 * q * k) := (Nat.pow_mul 2 (2 * q) k).symm
      _ = 2 ^ (2 * k * q) := by rw [show 2 * q * k = 2 * k * q from by ring]
  have hpos_pow : 0 < (n + 1) ^ k := Nat.pos_of_ne_zero (by positivity)
  have hAq_le : A * q ≤ n := Nat.mul_div_le n A
  calc
    polyBound c k n = c * (n + 1) ^ k := rfl
    _ ≤ c * 2 ^ (2 * k * q) := Nat.mul_le_mul_left c hpow
    _ < 2 ^ q * 2 ^ (2 * k * q) := by
        exact Nat.mul_lt_mul_of_pos_right hc_lt (Nat.two_pow_pos _)
    _ = 2 ^ (q + 2 * k * q) := (Nat.pow_add 2 q (2 * k * q)).symm
    _ = 2 ^ (A * q) := by rw [show q + 2 * k * q = A * q from by dsimp [A]; ring]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hAq_le

/-! ## Section 2: Concrete Clocked Program Model (`LLRProg`), Gödel Coding, and Operational Semantics -/

/-- Unary primitive operations on binary words, each running in linear time with length increase `≤ 1`. -/
inductive UnaryOp : Type where
  | consBit (b : Bool)
  | headBit
  | tailW
  | isNil
  | lenUnary
  | fstW
  | sndW
  | unpairLeft
  | unpairRight
  | divTwo
  | modTwo
  | unrankW
  | natToBitsOp
  | isAllTrue
  deriving DecidableEq, Repr

/-- Semantics of unary word primitives. -/
def evalUnaryOp : UnaryOp → Word → Word
  | .consBit b, v => b :: v
  | .headBit, [] => []
  | .headBit, b :: _ => [b]
  | .tailW, v => v.tail
  | .isNil, v => [v.isEmpty]
  | .lenUnary, v => unary v.length
  | .fstW, v => fstWord v
  | .sndW, v => sndWord v
  | .unpairLeft, v => unary (Nat.unpair v.length).1
  | .unpairRight, v => unary (Nat.unpair v.length).2
  | .divTwo, v => unary (v.length / 2)
  | .modTwo, v => [v.length % 2 == 0]
  | .unrankW, v => unrankWord v.length
  | .natToBitsOp, v => natToBits v.length
  | .isAllTrue, v => [v.all id]

/-- Every unary primitive increases word length by at most `1`. -/
theorem evalUnaryOp_length_le (op : UnaryOp) (v : Word) :
    (evalUnaryOp op v).length ≤ v.length + 1 := by
  cases op with
  | consBit _ => simp [evalUnaryOp]
  | headBit => cases v <;> simp [evalUnaryOp]
  | tailW => cases v with | nil => simp [evalUnaryOp] | cons _ _ => simp [evalUnaryOp]; omega
  | isNil => simp [evalUnaryOp]
  | lenUnary => simp [evalUnaryOp]
  | fstW => have := fstWord_length_le v; simp [evalUnaryOp]; omega
  | sndW => have := sndWord_length_le v; simp [evalUnaryOp]; omega
  | unpairLeft =>
      have := Nat.unpair_left_le v.length
      simp only [evalUnaryOp, unary_length]
      omega
  | unpairRight =>
      have := Nat.unpair_right_le v.length
      simp only [evalUnaryOp, unary_length]
      omega
  | divTwo => simp [evalUnaryOp]; omega
  | modTwo => simp [evalUnaryOp]
  | unrankW =>
      have := unrankWord_length_le v.length
      simp only [evalUnaryOp]
      omega
  | natToBitsOp =>
      have := natToBits_length_le v.length
      simp only [evalUnaryOp]
      omega
  | isAllTrue => simp [evalUnaryOp]

/-- Binary primitive operations on binary words. -/
inductive BinOp : Type where
  | eqW
  | pairW
  | appendW
  | lenLe
  | mulUnary
  | cappedPoly
  deriving DecidableEq, Repr

/-- Semantics of binary word primitives.
For `cappedPoly u v`, `u` encodes `(unary c, unary k)` and `v` encodes `(unary m, unary cap)`,
returning `unary (min (polyBound c k m) (cap + 1))`. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqW, u, v => [u == v]
  | .pairW, u, v => pairWord u v
  | .appendW, u, v => u ++ v
  | .lenLe, u, v => [decide (u.length ≤ v.length)]
  | .mulUnary, u, v => unary (u.length * v.length)
  | .cappedPoly, u, v =>
      let c := (fstWord u).length
      let k := (sndWord u).length
      let m := (fstWord v).length
      let cap := (sndWord v).length
      unary (min (polyBound c k m) (cap + 1))

/-- Explicit step cost of binary word primitives. -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqW, u, v => u.length + v.length + 1
  | .pairW, u, v => 2 * u.length + v.length + 2
  | .appendW, u, v => u.length + v.length + 1
  | .lenLe, u, v => u.length + v.length + 1
  | .mulUnary, u, v => u.length * v.length + 1
  | .cappedPoly, u, v => (u.length + 1) * (v.length + 1)

/-- Output length of any binary primitive is bounded by its step cost. -/
theorem evalBinOp_length_le (op : BinOp) (u v : Word) :
    (evalBinOp op u v).length ≤ binOpCost op u v := by
  cases op with
  | eqW => simp [evalBinOp, binOpCost]
  | pairW => simp [evalBinOp, binOpCost]; omega
  | appendW => simp [evalBinOp, binOpCost]
  | lenLe => simp [evalBinOp, binOpCost]
  | mulUnary => simp [evalBinOp, binOpCost]
  | cappedPoly =>
      simp only [evalBinOp, unary_length, binOpCost]
      have hs := sndWord_length_le v
      have h1 : min (polyBound (fstWord u).length (sndWord u).length (fstWord v).length)
          ((sndWord v).length + 1) ≤ (sndWord v).length + 1 := Nat.min_le_right _ _
      have h2 : (sndWord v).length + 1 ≤ v.length + 1 := by omega
      have h3 : v.length + 1 ≤ (u.length + 1) * (v.length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact le_trans h1 (le_trans h2 h3)

/-- Step cost of any binary primitive is always positive. -/
theorem binOpCost_pos (op : BinOp) (u v : Word) : 0 < binOpCost op u v := by
  cases op <;> simp [binOpCost]

/-- Uniform quadratic upper bound on `binOpCost`. -/
theorem binOpCost_le (op : BinOp) (u v : Word) :
    binOpCost op u v ≤ 2 * (u.length + 1) * (v.length + 1) := by
  cases op <;> simp [binOpCost] <;> nlinarith

/-- Concrete 8-constructor clocked word-machine program syntax with universal self-simulator. -/
inductive LLRProg : Type where
  | id
  | const (w : Word)
  | unary (op : UnaryOp) (p : LLRProg)
  | bin (op : BinOp) (p q : LLRProg)
  | comp (p q : LLRProg)
  | ite (c t e : LLRProg)
  | loop (bound init step : LLRProg)
  | sim (pCode pInp pBud : LLRProg)
  deriving DecidableEq, Repr

/-- Gödel code for `UnaryOp`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0
  | .consBit true => 1
  | .headBit => 2
  | .tailW => 3
  | .isNil => 4
  | .lenUnary => 5
  | .fstW => 6
  | .sndW => 7
  | .unpairLeft => 8
  | .unpairRight => 9
  | .divTwo => 10
  | .modTwo => 11
  | .unrankW => 12
  | .natToBitsOp => 13
  | .isAllTrue => 14

/-- Decoder for `UnaryOp` Gödel codes. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consBit false
  | 1 => .consBit true
  | 2 => .headBit
  | 3 => .tailW
  | 4 => .isNil
  | 5 => .lenUnary
  | 6 => .fstW
  | 7 => .sndW
  | 8 => .unpairLeft
  | 9 => .unpairRight
  | 10 => .divTwo
  | 11 => .modTwo
  | 12 => .unrankW
  | 13 => .natToBitsOp
  | _ => .isAllTrue

/-- `decodeUnaryOp` is a left inverse of `encodeUnaryOp`. -/
@[simp] theorem decodeUnaryOp_encodeUnaryOp (op : UnaryOp) :
    decodeUnaryOp (encodeUnaryOp op) = op := by
  cases op with
  | consBit b => cases b <;> rfl
  | _ => rfl

/-- Gödel code for `BinOp`. -/
def encodeBinOp : BinOp → Nat
  | .eqW => 0
  | .pairW => 1
  | .appendW => 2
  | .lenLe => 3
  | .mulUnary => 4
  | .cappedPoly => 5

/-- Decoder for `BinOp` Gödel codes. -/
def decodeBinOp : Nat → BinOp
  | 0 => .eqW
  | 1 => .pairW
  | 2 => .appendW
  | 3 => .lenLe
  | 4 => .mulUnary
  | _ => .cappedPoly

/-- `decodeBinOp` is a left inverse of `encodeBinOp`. -/
@[simp] theorem decodeBinOp_encodeBinOp (op : BinOp) :
    decodeBinOp (encodeBinOp op) = op := by
  cases op <;> rfl

/-- Concrete computable Gödel encoding of `LLRProg` into `Nat`. -/
def encodeProg : LLRProg → Nat
  | .id => 0
  | .const w => 1 + 8 * rankWord w
  | .unary op p => 2 + 8 * Nat.pair (encodeUnaryOp op) (encodeProg p)
  | .bin op p q => 3 + 8 * Nat.pair (encodeBinOp op) (Nat.pair (encodeProg p) (encodeProg q))
  | .comp p q => 4 + 8 * Nat.pair (encodeProg p) (encodeProg q)
  | .ite c t e => 5 + 8 * Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e))
  | .loop b i s => 6 + 8 * Nat.pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s))
  | .sim c i b => 7 + 8 * Nat.pair (encodeProg c) (Nat.pair (encodeProg i) (encodeProg b))

/-- Concrete computable Gödel decoder from `Nat` to `LLRProg`. -/
def decodeProg (n : Nat) : LLRProg :=
  if h0 : n = 0 then .id
  else
    let tag := n % 8
    let payload := n / 8
    have hp : payload < n := by omega
    if tag = 1 then .const (unrankWord payload)
    else if tag = 2 then
      let p := Nat.unpair payload
      have h2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le payload) hp
      .unary (decodeUnaryOp p.1) (decodeProg p.2)
    else if tag = 3 then
      let p := Nat.unpair payload
      let q := Nat.unpair p.2
      have h1 : q.1 < n := lt_of_le_of_lt (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hp
      have h2 : q.2 < n := lt_of_le_of_lt (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)) hp
      .bin (decodeBinOp p.1) (decodeProg q.1) (decodeProg q.2)
    else if tag = 4 then
      let p := Nat.unpair payload
      have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le payload) hp
      have h2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le payload) hp
      .comp (decodeProg p.1) (decodeProg p.2)
    else if tag = 5 then
      let p := Nat.unpair payload
      let q := Nat.unpair p.2
      have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le payload) hp
      have h2 : q.1 < n := lt_of_le_of_lt (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hp
      have h3 : q.2 < n := lt_of_le_of_lt (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)) hp
      .ite (decodeProg p.1) (decodeProg q.1) (decodeProg q.2)
    else if tag = 6 then
      let p := Nat.unpair payload
      let q := Nat.unpair p.2
      have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le payload) hp
      have h2 : q.1 < n := lt_of_le_of_lt (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hp
      have h3 : q.2 < n := lt_of_le_of_lt (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)) hp
      .loop (decodeProg p.1) (decodeProg q.1) (decodeProg q.2)
    else if tag = 7 then
      let p := Nat.unpair payload
      let q := Nat.unpair p.2
      have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le payload) hp
      have h2 : q.1 < n := lt_of_le_of_lt (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)) hp
      have h3 : q.2 < n := lt_of_le_of_lt (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)) hp
      .sim (decodeProg p.1) (decodeProg q.1) (decodeProg q.2)
    else .id
termination_by n

/-- Exact round-trip Gödel decoding: `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : LLRProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | id => unfold encodeProg decodeProg; simp
  | const w =>
      unfold encodeProg
      rw [decodeProg]
      have hne : 1 + 8 * rankWord w ≠ 0 := by omega
      have hmod : (1 + 8 * rankWord w) % 8 = 1 := by omega
      have hdiv : (1 + 8 * rankWord w) / 8 = rankWord w := by omega
      simp [hne, hmod, hdiv]
  | unary op p ih =>
      unfold encodeProg
      rw [decodeProg]
      set m := Nat.pair (encodeUnaryOp op) (encodeProg p)
      have hne : 2 + 8 * m ≠ 0 := by omega
      have hmod : (2 + 8 * m) % 8 = 2 := by omega
      have hdiv : (2 + 8 * m) / 8 = m := by omega
      simp [hne, hmod, hdiv, m, Nat.unpair_pair, ih]
  | bin op p q ihp ihq =>
      unfold encodeProg
      rw [decodeProg]
      set m := Nat.pair (encodeBinOp op) (Nat.pair (encodeProg p) (encodeProg q))
      have hne : 3 + 8 * m ≠ 0 := by omega
      have hmod : (3 + 8 * m) % 8 = 3 := by omega
      have hdiv : (3 + 8 * m) / 8 = m := by omega
      simp [hne, hmod, hdiv, m, Nat.unpair_pair, ihp, ihq]
  | comp p q ihp ihq =>
      unfold encodeProg
      rw [decodeProg]
      set m := Nat.pair (encodeProg p) (encodeProg q)
      have hne : 4 + 8 * m ≠ 0 := by omega
      have hmod : (4 + 8 * m) % 8 = 4 := by omega
      have hdiv : (4 + 8 * m) / 8 = m := by omega
      simp [hne, hmod, hdiv, m, Nat.unpair_pair, ihp, ihq]
  | ite c t e ihc iht ihe =>
      unfold encodeProg
      rw [decodeProg]
      set m := Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg e))
      have hne : 5 + 8 * m ≠ 0 := by omega
      have hmod : (5 + 8 * m) % 8 = 5 := by omega
      have hdiv : (5 + 8 * m) / 8 = m := by omega
      simp [hne, hmod, hdiv, m, Nat.unpair_pair, ihc, iht, ihe]
  | loop b i s ihb ihi ihs =>
      unfold encodeProg
      rw [decodeProg]
      set m := Nat.pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s))
      have hne : 6 + 8 * m ≠ 0 := by omega
      have hmod : (6 + 8 * m) % 8 = 6 := by omega
      have hdiv : (6 + 8 * m) / 8 = m := by omega
      simp [hne, hmod, hdiv, m, Nat.unpair_pair, ihb, ihi, ihs]
  | sim c i b ihc ihi ihb =>
      unfold encodeProg
      rw [decodeProg]
      set m := Nat.pair (encodeProg c) (Nat.pair (encodeProg i) (encodeProg b))
      have hne : 7 + 8 * m ≠ 0 := by omega
      have hmod : (7 + 8 * m) % 8 = 7 := by omega
      have hdiv : (7 + 8 * m) / 8 = m := by omega
      simp [hne, hmod, hdiv, m, Nat.unpair_pair, ihc, ihi, ihb]

/-- Step-budget guard returning `some (out, steps)` iff `steps ≤ fuel`. -/
def guardSteps (fuel steps : Nat) (out : Word) : Option (Word × Nat) :=
  if steps ≤ fuel then some (out, steps) else none

/-- Characterization of `guardSteps` succeeding. -/
theorem guardSteps_eq_some {fuel steps : Nat} {out y : Word} {s : Nat} :
    guardSteps fuel steps out = some (y, s) ↔ steps ≤ fuel ∧ out = y ∧ steps = s := by
  unfold guardSteps
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

mutual
/-- Fuel-bounded, step-counted operational semantics of `LLRProg`.
Returns `some (output, steps)` when halting within `fuel`, or `none` on timeout. -/
def evalProg : Nat → LLRProg → Word → Option (Word × Nat)
  | 0, _, _ => none
  | _ + 1, .id, x => some (x, 1)
  | fuel + 1, .const w, _ => guardSteps (fuel + 1) (w.length + 1) w
  | fuel + 1, .unary op p, x =>
      match evalProg fuel p x with
      | none => none
      | some (v, s) => guardSteps (fuel + 1) (s + v.length + 1) (evalUnaryOp op v)
  | fuel + 1, .bin op p q, x =>
      match evalProg fuel p x with
      | none => none
      | some (v₁, s₁) =>
          match evalProg fuel q x with
          | none => none
          | some (v₂, s₂) =>
              guardSteps (fuel + 1) (s₁ + s₂ + binOpCost op v₁ v₂) (evalBinOp op v₁ v₂)
  | fuel + 1, .comp p q, x =>
      match evalProg fuel q x with
      | none => none
      | some (v, s₁) =>
          match evalProg fuel p v with
          | none => none
          | some (w, s₂) => guardSteps (fuel + 1) (s₁ + s₂ + 1) w
  | fuel + 1, .ite c t e, x =>
      match evalProg fuel c x with
      | none => none
      | some (vc, s₁) =>
          match evalProg fuel (if toBool vc then t else e) x with
          | none => none
          | some (w, s₂) => guardSteps (fuel + 1) (s₁ + s₂ + 1) w
  | fuel + 1, .loop bound init step, x =>
      match evalProg fuel bound x with
      | none => none
      | some (vb, s₁) =>
          match evalProg fuel init x with
          | none => none
          | some (acc, s₂) =>
              match evalLoop fuel step x vb.length acc with
              | none => none
              | some (res, s₃) => guardSteps (fuel + 1) (s₁ + s₂ + s₃ + 1) res
  | fuel + 1, .sim pCode pInp pBud, x =>
      match evalProg fuel pCode x with
      | none => none
      | some (wC, sC) =>
          match evalProg fuel pInp x with
          | none => none
          | some (wI, sI) =>
              match evalProg fuel pBud x with
              | none => none
              | some (wB, sB) =>
                  if _ : wB.length ≤ fuel then
                    match evalProg wB.length (decodeProg wC.length) wI with
                    | none =>
                        guardSteps (fuel + 1) (sC + sI + sB + wB.length + 1) [false]
                    | some (out, _) =>
                        guardSteps (fuel + 1) (sC + sI + sB + wB.length + out.length + 2)
                          (true :: out)
                  else none
termination_by fuel _ _ => fuel

/-- Fuel-bounded loop helper executing `k` iterations of `acc ↦ step (pairWord x acc)`. -/
def evalLoop : Nat → LLRProg → Word → Nat → Word → Option (Word × Nat)
  | _, _, _, 0, acc => some (acc, 0)
  | 0, _, _, _ + 1, _ => none
  | fuel + 1, step, x, k + 1, acc =>
      let pCost := 2 * x.length + acc.length + 2
      match evalProg fuel step (pairWord x acc) with
      | none => none
      | some (acc', s₁) =>
          match evalLoop fuel step x k acc' with
          | none => none
          | some (res, s₂) => guardSteps (fuel + 1) (pCost + s₁ + s₂) res
termination_by fuel _ _ _ _ => fuel
end

/-- Step count reported by `evalProg` and `evalLoop` never exceeds the allotted fuel. -/
theorem evalProg_evalLoop_steps_le :
    (∀ fuel p x y s, evalProg fuel p x = some (y, s) → s ≤ fuel) ∧
    (∀ fuel step x k acc y s, evalLoop fuel step x k acc = some (y, s) → s ≤ fuel) := by
  suffices h : ∀ fuel : Nat,
      (∀ p x y s, evalProg fuel p x = some (y, s) → s ≤ fuel) ∧
      (∀ step x k acc y s, evalLoop fuel step x k acc = some (y, s) → s ≤ fuel) by
    exact ⟨fun fuel => (h fuel).1, fun fuel => (h fuel).2⟩
  intro fuel
  cases fuel with
  | zero =>
      refine ⟨fun p x y s hev => by simp [evalProg] at hev,
        fun step x k acc y s hev => ?_⟩
      cases k with
      | zero => simp [evalLoop] at hev; omega
      | succ k => simp [evalLoop] at hev
  | succ fuel =>
      constructor
      · intro p x y s hev
        cases p with
        | id => simp [evalProg] at hev; omega
        | const w =>
            simp only [evalProg] at hev
            exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1
        | unary op p =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel p x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1
        | bin op p q =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel p x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel q x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1
        | comp p q =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel q x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel p r1.1 with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1
        | ite c t e =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel c x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel (if toBool r1.1 then t else e) x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1
        | loop b i st =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel b x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel i x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    cases h3 : evalLoop fuel st x r1.1.length r2.1 with
                    | none => rw [h3] at hev; cases hev
                    | some r3 =>
                        rw [h3] at hev; dsimp only at hev
                        exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1
        | sim pC pI pB =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel pC x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel pI x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    cases h3 : evalProg fuel pB x with
                    | none => rw [h3] at hev; cases hev
                    | some r3 =>
                        rw [h3] at hev; dsimp only at hev
                        split_ifs at hev with hle
                        cases h4 : evalProg r3.1.length (decodeProg r1.1.length) r2.1 with
                        | none =>
                            rw [h4] at hev
                            exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1
                        | some r4 =>
                            rw [h4] at hev
                            exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1
      · intro step x k acc y s hev
        cases k with
        | zero => simp [evalLoop] at hev; omega
        | succ k =>
            simp only [evalLoop] at hev
            cases h1 : evalProg fuel step (pairWord x acc) with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalLoop fuel step x k r1.1 with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    exact (guardSteps_eq_some.mp hev).2.2 ▸ (guardSteps_eq_some.mp hev).1

/-- Step count reported by `evalProg` never exceeds fuel. -/
theorem evalProg_steps_le {fuel : Nat} {p : LLRProg} {x y : Word} {s : Nat}
    (h : evalProg fuel p x = some (y, s)) : s ≤ fuel :=
  evalProg_evalLoop_steps_le.1 fuel p x y s h

/-- Step count reported by `evalLoop` never exceeds fuel. -/
theorem evalLoop_steps_le {fuel : Nat} {step : LLRProg} {x : Word} {k : Nat} {acc y : Word} {s : Nat}
    (h : evalLoop fuel step x k acc = some (y, s)) : s ≤ fuel :=
  evalProg_evalLoop_steps_le.2 fuel step x k acc y s h

/-- Exact fuel monotonicity for both `evalProg` and `evalLoop`: increasing fuel preserves both
the output word and the exact step count. -/
theorem evalProg_evalLoop_mono :
    (∀ f₁ f₂ p x y s, f₁ ≤ f₂ → evalProg f₁ p x = some (y, s) → evalProg f₂ p x = some (y, s)) ∧
    (∀ f₁ f₂ step x k acc y s, f₁ ≤ f₂ →
      evalLoop f₁ step x k acc = some (y, s) → evalLoop f₂ step x k acc = some (y, s)) := by
  suffices h : ∀ f₁ : Nat,
      (∀ f₂ p x y s, f₁ ≤ f₂ → evalProg f₁ p x = some (y, s) → evalProg f₂ p x = some (y, s)) ∧
      (∀ f₂ step x k acc y s, f₁ ≤ f₂ →
        evalLoop f₁ step x k acc = some (y, s) → evalLoop f₂ step x k acc = some (y, s)) by
    exact ⟨fun f₁ => (h f₁).1, fun f₁ => (h f₁).2⟩
  intro f₁
  induction f₁ with
  | zero =>
      refine ⟨fun f₂ p x y s _ hev => by simp [evalProg] at hev,
        fun f₂ step x k acc y s _ hev => ?_⟩
      cases k with
      | zero => simpa [evalLoop] using hev
      | succ k => simp [evalLoop] at hev
  | succ f₁ ih =>
      constructor
      · intro f₂ p x y s hle hev
        obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
        have hle' : f₁ ≤ f₂' := by omega
        cases p with
        | id => simpa [evalProg] using hev
        | const w =>
            simp only [evalProg] at hev ⊢
            obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        | unary op p =>
            simp only [evalProg] at hev ⊢
            cases h1 : evalProg f₁ p x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                rw [ih.1 f₂' p x r1.1 r1.2 hle' h1]; dsimp only
                obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        | bin op p q =>
            simp only [evalProg] at hev ⊢
            cases h1 : evalProg f₁ p x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg f₁ q x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    rw [ih.1 f₂' p x r1.1 r1.2 hle' h1, ih.1 f₂' q x r2.1 r2.2 hle' h2]
                    dsimp only
                    obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        | comp p q =>
            simp only [evalProg] at hev ⊢
            cases h1 : evalProg f₁ q x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg f₁ p r1.1 with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    rw [ih.1 f₂' q x r1.1 r1.2 hle' h1]; dsimp only
                    rw [ih.1 f₂' p r1.1 r2.1 r2.2 hle' h2]; dsimp only
                    obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        | ite c t e =>
            simp only [evalProg] at hev ⊢
            cases h1 : evalProg f₁ c x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg f₁ (if toBool r1.1 then t else e) x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    rw [ih.1 f₂' c x r1.1 r1.2 hle' h1]; dsimp only
                    rw [ih.1 f₂' (if toBool r1.1 then t else e) x r2.1 r2.2 hle' h2]; dsimp only
                    obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        | loop b i st =>
            simp only [evalProg] at hev ⊢
            cases h1 : evalProg f₁ b x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg f₁ i x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    cases h3 : evalLoop f₁ st x r1.1.length r2.1 with
                    | none => rw [h3] at hev; cases hev
                    | some r3 =>
                        rw [h3] at hev; dsimp only at hev
                        rw [ih.1 f₂' b x r1.1 r1.2 hle' h1]; dsimp only
                        rw [ih.1 f₂' i x r2.1 r2.2 hle' h2]; dsimp only
                        rw [ih.2 f₂' st x r1.1.length r2.1 r3.1 r3.2 hle' h3]; dsimp only
                        obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        | sim pC pI pB =>
            simp only [evalProg] at hev ⊢
            cases h1 : evalProg f₁ pC x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg f₁ pI x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    cases h3 : evalProg f₁ pB x with
                    | none => rw [h3] at hev; cases hev
                    | some r3 =>
                        rw [h3] at hev; dsimp only at hev
                        rw [ih.1 f₂' pC x r1.1 r1.2 hle' h1]; dsimp only
                        rw [ih.1 f₂' pI x r2.1 r2.2 hle' h2]; dsimp only
                        rw [ih.1 f₂' pB x r3.1 r3.2 hle' h3]; dsimp only
                        split_ifs at hev with hbud
                        have hbud' : r3.1.length ≤ f₂' := le_trans hbud hle'
                        simp only [hbud', ↓reduceDIte]
                        cases h4 : evalProg r3.1.length (decodeProg r1.1.length) r2.1 with
                        | none =>
                            rw [h4] at hev
                            obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
                        | some r4 =>
                            rw [h4] at hev
                            obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      · intro f₂ step x k acc y s hle hev
        cases k with
        | zero => simpa [evalLoop] using hev
        | succ k =>
            obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
            have hle' : f₁ ≤ f₂' := by omega
            simp only [evalLoop] at hev ⊢
            cases h1 : evalProg f₁ step (pairWord x acc) with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalLoop f₁ step x k r1.1 with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    rw [ih.1 f₂' step (pairWord x acc) r1.1 r1.2 hle' h1]; dsimp only
                    rw [ih.2 f₂' step x k r1.1 r2.1 r2.2 hle' h2]; dsimp only
                    obtain ⟨hs, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Fuel monotonicity for `evalProg`. -/
theorem evalProg_mono {f₁ f₂ : Nat} {p : LLRProg} {x y : Word} {s : Nat}
    (hle : f₁ ≤ f₂) (h : evalProg f₁ p x = some (y, s)) :
    evalProg f₂ p x = some (y, s) :=
  evalProg_evalLoop_mono.1 f₁ f₂ p x y s hle h

/-- Fuel monotonicity for `evalLoop`. -/
theorem evalLoop_mono {f₁ f₂ : Nat} {step : LLRProg} {x : Word} {k : Nat} {acc y : Word} {s : Nat}
    (hle : f₁ ≤ f₂) (h : evalLoop f₁ step x k acc = some (y, s)) :
    evalLoop f₂ step x k acc = some (y, s) :=
  evalProg_evalLoop_mono.2 f₁ f₂ step x k acc y s hle h

/-- Determinism of `evalProg`: any two halting runs produce the exact same output and step count. -/
theorem evalProg_det {f₁ f₂ : Nat} {p : LLRProg} {x y₁ y₂ : Word} {s₁ s₂ : Nat}
    (h₁ : evalProg f₁ p x = some (y₁, s₁)) (h₂ : evalProg f₂ p x = some (y₂, s₂)) :
    y₁ = y₂ ∧ s₁ = s₂ := by
  have hm₁ := evalProg_mono (Nat.le_max_left f₁ f₂) h₁
  have hm₂ := evalProg_mono (Nat.le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂
  simpa only [Option.some.injEq, Prod.mk.injEq] using hm₂

/-- Exact output-length accounting: halting in `s` steps increases word length by at most `s`. -/
theorem evalProg_evalLoop_out_length_le :
    (∀ fuel p x y s, evalProg fuel p x = some (y, s) → y.length ≤ x.length + s) ∧
    (∀ fuel step x k acc y s, evalLoop fuel step x k acc = some (y, s) → y.length ≤ acc.length + s) := by
  suffices h : ∀ fuel : Nat,
      (∀ p x y s, evalProg fuel p x = some (y, s) → y.length ≤ x.length + s) ∧
      (∀ step x k acc y s, evalLoop fuel step x k acc = some (y, s) → y.length ≤ acc.length + s) by
    exact ⟨fun fuel => (h fuel).1, fun fuel => (h fuel).2⟩
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨fun p x y s hev => by simp [evalProg] at hev,
        fun step x k acc y s hev => ?_⟩
      cases k with
      | zero => simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl⟩; omega
      | succ k => simp [evalLoop] at hev
  | succ fuel ih =>
      constructor
      · intro p x y s hev
        cases p with
        | id => simp [evalProg] at hev; rcases hev with ⟨rfl, rfl⟩; omega
        | const w =>
            simp only [evalProg] at hev
            obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
            omega
        | unary op p =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel p x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                have hu := evalUnaryOp_length_le op r1.1
                omega
        | bin op p q =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel p x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel q x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                    have hb := evalBinOp_length_le op r1.1 r2.1
                    omega
        | comp p q =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel q x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel p r1.1 with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                    have hlen1 := ih.1 q x r1.1 r1.2 h1
                    have hlen2 := ih.1 p r1.1 r2.1 r2.2 h2
                    omega
        | ite c t e =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel c x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel (if toBool r1.1 then t else e) x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                    have hlen2 := ih.1 (if toBool r1.1 then t else e) x r2.1 r2.2 h2
                    omega
        | loop b i st =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel b x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel i x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    cases h3 : evalLoop fuel st x r1.1.length r2.1 with
                    | none => rw [h3] at hev; cases hev
                    | some r3 =>
                        rw [h3] at hev; dsimp only at hev
                        obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                        have hlen2 := ih.1 i x r2.1 r2.2 h2
                        have hlen3 := ih.2 st x r1.1.length r2.1 r3.1 r3.2 h3
                        omega
        | sim pC pI pB =>
            simp only [evalProg] at hev
            cases h1 : evalProg fuel pC x with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalProg fuel pI x with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    cases h3 : evalProg fuel pB x with
                    | none => rw [h3] at hev; cases hev
                    | some r3 =>
                        rw [h3] at hev; dsimp only at hev
                        split_ifs at hev with hbud
                        cases h4 : evalProg r3.1.length (decodeProg r1.1.length) r2.1 with
                        | none =>
                            rw [h4] at hev
                            obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                            simp; omega
                        | some r4 =>
                            rw [h4] at hev
                            obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                            simp; omega
      · intro step x k acc y s hev
        cases k with
        | zero => simp [evalLoop] at hev; rcases hev with ⟨rfl, rfl⟩; omega
        | succ k =>
            simp only [evalLoop] at hev
            cases h1 : evalProg fuel step (pairWord x acc) with
            | none => rw [h1] at hev; cases hev
            | some r1 =>
                rw [h1] at hev; dsimp only at hev
                cases h2 : evalLoop fuel step x k r1.1 with
                | none => rw [h2] at hev; cases hev
                | some r2 =>
                    rw [h2] at hev; dsimp only at hev
                    obtain ⟨_, rfl, rfl⟩ := guardSteps_eq_some.mp hev
                    have hlen1 := ih.1 step (pairWord x acc) r1.1 r1.2 h1
                    have hlen2 := ih.2 step x k r1.1 r2.1 r2.2 h2
                    rw [pairWord_length] at hlen1
                    omega

/-- Output length of `evalProg` is bounded by input length plus steps used. -/
theorem evalProg_out_length_le {fuel : Nat} {p : LLRProg} {x y : Word} {s : Nat}
    (h : evalProg fuel p x = some (y, s)) : y.length ≤ x.length + s :=
  evalProg_evalLoop_out_length_le.1 fuel p x y s h

/-! ## Section 3: Uniform Complexity Classes, Combinators, and Structural Predicates -/

/-- Program `p` computes word function `f` in uniform polynomial time. -/
def ComputesInPoly (p : LLRProg) (f : Word → Word) : Prop :=
  ∃ c k : Nat, ∀ x : Word, ∃ s ≤ polyBound c k x.length,
    evalProg (polyBound c k x.length) p x = some (f x, s)

/-- Uniform deterministic polynomial-time computable word functions (`FP`). -/
def PolyTimeFn (f : Word → Word) : Prop := ∃ p : LLRProg, ComputesInPoly p f

/-- Uniform deterministic polynomial-time decidable languages (`P`). -/
def PolyTimeLang (L : Lang) : Prop :=
  ∃ p : LLRProg, ∃ c k : Nat, ∀ x : Word, ∃ out s,
    s ≤ polyBound c k x.length ∧
    evalProg (polyBound c k x.length) p x = some (out, s) ∧
    toBool out = L x

/-- Alias `InP` for `PolyTimeLang`. -/
abbrev InP : LangClass := PolyTimeLang

/-- Uniform nondeterministic polynomial-time languages (`NP`), defined via polynomial-time
witness verification over self-delimiting pairs `pairWord x w`. -/
def NPLang (L : Lang) : Prop :=
  ∃ V : Lang, PolyTimeLang V ∧ ∃ c k : Nat, ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length ≤ polyBound c k x.length ∧ V (pairWord x w) = true

/-- Alias `InNP` for `NPLang`. -/
abbrev InNP : LangClass := NPLang

/-- Program `p` totally decides language `L` (halting on every binary word with output `[L x]`). -/
def DecidedBy (p : LLRProg) (L : Lang) : Prop :=
  ∀ x : Word, ∃ F s, evalProg F p x = some ([L x], s)

/-- Recursive (computably decidable) binary languages. -/
def RecursiveLang (L : Lang) : Prop := ∃ p : LLRProg, DecidedBy p L

/-- Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyTimeFn f ∧ ∀ x : Word, A x = B (f x)

/-- Language `L` is infinite: it accepts words of arbitrarily large bit-length. -/
def IsInfinite (L : Lang) : Prop := ∀ n : Nat, ∃ x : Word, n ≤ x.length ∧ L x = true

/-- Language `L` is finite: it rejects all words from some bit-length onward. -/
def IsFinite (L : Lang) : Prop := ∃ N : Nat, ∀ x : Word, N ≤ x.length → L x = false

/-- Sparse language: census `|A^{≤ n}|` is bounded by a polynomial in `n`. -/
def IsSparse (A : Lang) : Prop := ∃ c k : Nat, ∀ n : Nat, census A n ≤ polyBound c k n

/-- Tally language: every accepted word lies in `1^*`. -/
def IsTally (A : Lang) : Prop := ∀ x : Word, A x = true → x = unary x.length

/-- `P`-immune language: `A` is infinite, yet every `PolyTimeLang` subset `B ⊆ A` is finite. -/
def IsPImmune (A : Lang) : Prop :=
  IsInfinite A ∧ ∀ B : Lang, LangSubset B A → PolyTimeLang B → IsFinite B

/-- `P`-bi-immune language: both `A` and its complement `langCompl A` are `P`-immune. -/
def IsPBiImmune (A : Lang) : Prop := IsPImmune A ∧ IsPImmune (langCompl A)

/-- `P`-splittable language (Landweber–Lipton–Robertson 1981): there exists `S ∈ InP` splitting
`A` into two non-`P` halves `A ∩ S ∉ InP` and `A \ S ∉ InP`. -/
def PSplittable (A : Lang) : Prop :=
  ∃ S : Lang, PolyTimeLang S ∧ ¬ PolyTimeLang (langInter A S) ∧ ¬ PolyTimeLang (langDiff A S)

/-- Finite symmetric difference: `A` and `B` agree on all sufficiently long words. -/
def FiniteSymmDiff (A B : Lang) : Prop := ∃ N : Nat, ∀ x : Word, N ≤ x.length → A x = B x

/-- `IsFinite L` and `IsInfinite L` are mutually exclusive. -/
theorem not_isInfinite_of_isFinite {L : Lang} (hf : IsFinite L) : ¬ IsInfinite L := by
  intro hinf
  obtain ⟨N, hN⟩ := hf
  obtain ⟨x, hxN, hxT⟩ := hinf N
  rw [hN x hxN] at hxT
  cases hxT

/-- Classical negation of `IsInfinite` is `IsFinite`. -/
theorem isFinite_iff_not_isInfinite (L : Lang) : IsFinite L ↔ ¬ IsInfinite L := by
  constructor
  · exact not_isInfinite_of_isFinite
  · intro h
    by_contra hnf
    apply h
    intro n
    by_contra hnone
    apply hnf
    refine ⟨n, fun x hx => ?_⟩
    cases hLx : L x
    · rfl
    · exact False.elim (hnone ⟨x, hx, hLx⟩)

/-- Every tally language is sparse (`census A n ≤ n + 1 = polyBound 1 1 n`). -/
theorem isTally_implies_isSparse {A : Lang} (hT : IsTally A) : IsSparse A := by
  refine ⟨1, 1, fun n => ?_⟩
  simp only [polyBound, Nat.one_mul, Nat.pow_one]
  refine census_le_of_surj_fin (fun i : Fin (n + 1) => unary i.val) (fun w hw hAw => ?_)
  refine ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, ?_⟩
  exact (hT w hAw).symm

/-- `PolyTimeFn` admits polynomial output-length bounds. -/
theorem polyTimeFn_length_bound {f : Word → Word} (hf : PolyTimeFn f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ polyBound c k x.length := by
  obtain ⟨p, c, k, hp⟩ := hf
  refine ⟨c + 1, max k 1, fun x => ?_⟩
  obtain ⟨s, hs, hev⟩ := hp x
  have hout := evalProg_out_length_le hev
  have h1 : x.length ≤ polyBound 1 (max k 1) x.length := by
    have hpow : x.length + 1 ≤ (x.length + 1) ^ (max k 1) :=
      Nat.le_self_pow (by omega) (x.length + 1)
    unfold polyBound
    omega
  have h2 : polyBound c k x.length ≤ polyBound c (max k 1) x.length :=
    polyBound_le_of_le (Nat.le_refl c) (Nat.le_max_left k 1)
  have h3 : polyBound 1 (max k 1) x.length + polyBound c (max k 1) x.length =
      polyBound (c + 1) (max k 1) x.length := by
    unfold polyBound; ring
  omega

/-- Extensional congruence for `PolyTimeFn`. -/
theorem PolyTimeFn.congr {f g : Word → Word} (hf : PolyTimeFn f) (heq : ∀ x, f x = g x) :
    PolyTimeFn g := by
  obtain ⟨p, c, k, hp⟩ := hf
  refine ⟨p, c, k, fun x => ?_⟩
  rw [← heq x]
  exact hp x

/-- Identity function is in `PolyTimeFn`. -/
theorem PolyTimeFn.id : PolyTimeFn (fun x => x) := by
  refine ⟨.id, 1, 0, fun x => ⟨1, by simp [polyBound], by simp [polyBound, evalProg]⟩⟩

/-- Constant word function is in `PolyTimeFn`. -/
theorem PolyTimeFn.const (w : Word) : PolyTimeFn (fun _ => w) := by
  refine ⟨.const w, w.length + 1, 0, fun x => ?_⟩
  refine ⟨w.length + 1, by simp [polyBound], ?_⟩
  simp only [polyBound, Nat.pow_zero, Nat.mul_one, evalProg]
  exact guardSteps_eq_some.mpr ⟨Nat.le_refl _, rfl, rfl⟩

/-- Unary primitive combinator for `PolyTimeFn`. -/
theorem PolyTimeFn.unary (op : UnaryOp) {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => evalUnaryOp op (f x)) := by
  obtain ⟨p, c, k, hp⟩ := hf
  let c' := 2 * c + 2
  let k' := max k 1
  refine ⟨.unary op p, c', k', fun x => ?_⟩
  obtain ⟨s, hs, hev⟩ := hp x
  have hout := evalProg_out_length_le hev
  have hpb1 : polyBound c k x.length ≤ polyBound c k' x.length :=
    polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_left _ _)
  have hxle : x.length + 1 ≤ (x.length + 1) ^ k' := Nat.le_self_pow (by omega) _
  set P := (x.length + 1) ^ k'
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hpb1' : polyBound c k x.length ≤ c * P := hpb1
  have hc' : polyBound c' k' x.length = 2 * (c * P) + 2 * P := by
    change c' * P = _; dsimp only [c']; ring
  have hpb_ge : polyBound c k x.length + 1 ≤ polyBound c' k' x.length := by omega
  have hsteps : s + (f x).length + 1 ≤ polyBound c' k' x.length := by omega
  have hpos : 1 ≤ polyBound c' k' x.length := by omega
  refine ⟨s + (f x).length + 1, hsteps, ?_⟩
  obtain ⟨F, hF⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : polyBound c' k' x.length ≠ 0)
  rw [hF, evalProg]
  have hm := evalProg_mono (by omega : polyBound c k x.length ≤ F) hev
  rw [hm]; dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Binary primitive combinator for `PolyTimeFn`. -/
theorem PolyTimeFn.bin (op : BinOp) {f g : Word → Word}
    (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => evalBinOp op (f x) (g x)) := by
  obtain ⟨p, c₁, k₁, hp⟩ := hf
  obtain ⟨q, c₂, k₂, hq⟩ := hg
  let k0 := max (max k₁ k₂) 1
  let c0 := c₁ + c₂ + 2
  let c' := 2 * c0 * c0 + c0 + 2
  let k' := 2 * k0
  refine ⟨.bin op p q, c', k', fun x => ?_⟩
  obtain ⟨s₁, hs₁, hev₁⟩ := hp x
  obtain ⟨s₂, hs₂, hev₂⟩ := hq x
  have hout₁ := evalProg_out_length_le hev₁
  have hout₂ := evalProg_out_length_le hev₂
  set P0 := (x.length + 1) ^ k0
  have hxle : x.length + 1 ≤ P0 := Nat.le_self_pow (by omega) _
  have hP0 : 1 ≤ P0 := Nat.one_le_pow _ _ (by omega)
  have h1 : polyBound c₁ k₁ x.length ≤ c₁ * P0 :=
    polyBound_le_of_le (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have h2 : polyBound c₂ k₂ x.length ≤ c₂ * P0 :=
    polyBound_le_of_le (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hf_le : (f x).length + 1 ≤ c0 * P0 := by dsimp only [c0]; nlinarith
  have hg_le : (g x).length + 1 ≤ c0 * P0 := by dsimp only [c0]; nlinarith
  set P2 := (x.length + 1) ^ k'
  have hpow : P0 * P0 = P2 := by
    dsimp only [P0, P2, k']
    rw [← Nat.pow_add, show k0 + k0 = 2 * k0 from by omega]
  have hP0_le : P0 ≤ P2 := by
    dsimp only [P0, P2, k']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hP2 : 1 ≤ P2 := Nat.one_le_pow _ _ (by omega)
  have hcost : binOpCost op (f x) (g x) ≤ 2 * c0 * c0 * P2 := by
    have hbc := binOpCost_le op (f x) (g x)
    have hmul : ((f x).length + 1) * ((g x).length + 1) ≤ (c0 * P0) * (c0 * P0) :=
      Nat.mul_le_mul hf_le hg_le
    have hmul2 : (c0 * P0) * (c0 * P0) = c0 * c0 * P2 := by
      calc (c0 * P0) * (c0 * P0) = c0 * c0 * (P0 * P0) := by ring
        _ = c0 * c0 * P2 := by rw [hpow]
    nlinarith
  have h1' : polyBound c₁ k₁ x.length ≤ c₁ * P2 :=
    le_trans h1 (Nat.mul_le_mul_left c₁ hP0_le)
  have h2' : polyBound c₂ k₂ x.length ≤ c₂ * P2 :=
    le_trans h2 (Nat.mul_le_mul_left c₂ hP0_le)
  have hsteps : s₁ + s₂ + binOpCost op (f x) (g x) ≤ polyBound c' k' x.length := by
    change _ ≤ c' * P2
    have hc' : c' * P2 = 2 * c0 * c0 * P2 + c0 * P2 + 2 * P2 := by dsimp only [c']; ring
    have hc0 : c0 * P2 = c₁ * P2 + c₂ * P2 + 2 * P2 := by dsimp only [c0]; ring
    omega
  have hfuel1 : polyBound c₁ k₁ x.length + 1 ≤ polyBound c' k' x.length := by
    change _ ≤ c' * P2
    have hc' : c' * P2 = 2 * c0 * c0 * P2 + c0 * P2 + 2 * P2 := by dsimp only [c']; ring
    have hc0 : c0 * P2 = c₁ * P2 + c₂ * P2 + 2 * P2 := by dsimp only [c0]; ring
    omega
  have hfuel2 : polyBound c₂ k₂ x.length + 1 ≤ polyBound c' k' x.length := by
    change _ ≤ c' * P2
    have hc' : c' * P2 = 2 * c0 * c0 * P2 + c0 * P2 + 2 * P2 := by dsimp only [c']; ring
    have hc0 : c0 * P2 = c₁ * P2 + c₂ * P2 + 2 * P2 := by dsimp only [c0]; ring
    omega
  refine ⟨s₁ + s₂ + binOpCost op (f x) (g x), hsteps, ?_⟩
  obtain ⟨F, hF⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : polyBound c' k' x.length ≠ 0)
  rw [hF, evalProg]
  rw [evalProg_mono (by omega : polyBound c₁ k₁ x.length ≤ F) hev₁]; dsimp only
  rw [evalProg_mono (by omega : polyBound c₂ k₂ x.length ≤ F) hev₂]; dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Function composition combinator for `PolyTimeFn`. -/
theorem PolyTimeFn.comp {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => f (g x)) := by
  obtain ⟨pf, cf, kf, hpf⟩ := hf
  obtain ⟨pg, cg, kg, hpg⟩ := hg
  obtain ⟨cl, kl, hlen⟩ := polyTimeFn_length_bound ⟨pg, cg, kg, hpg⟩
  let cf' := cf * (cl + 1) ^ kf
  let kf' := kf * kl
  let c' := cg + cf' + 2
  let k' := max kg kf'
  refine ⟨.comp pf pg, c', k', fun x => ?_⟩
  obtain ⟨sg, hsg, hevg⟩ := hpg x
  obtain ⟨sf, hsf, hevf⟩ := hpf (g x)
  set P := (x.length + 1) ^ k'
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hcomp_b : polyBound cf kf (g x).length ≤ polyBound cf' kf' x.length :=
    le_trans (polyBound_mono cf kf (hlen x)) (polyBound_comp_le cf kf cl kl x.length)
  have h1 : polyBound cg kg x.length ≤ cg * P :=
    polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_left _ _)
  have h2 : polyBound cf kf (g x).length ≤ cf' * P :=
    le_trans hcomp_b (polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_right _ _))
  have hc' : polyBound c' k' x.length = cg * P + cf' * P + 2 * P := by
    change c' * P = _; dsimp only [c']; ring
  have hsteps : sg + sf + 1 ≤ polyBound c' k' x.length := by omega
  have hfg : polyBound cg kg x.length + 1 ≤ polyBound c' k' x.length := by omega
  have hff : polyBound cf kf (g x).length + 1 ≤ polyBound c' k' x.length := by omega
  refine ⟨sg + sf + 1, hsteps, ?_⟩
  obtain ⟨F, hF⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : polyBound c' k' x.length ≠ 0)
  rw [hF, evalProg]
  rw [evalProg_mono (by omega : polyBound cg kg x.length ≤ F) hevg]; dsimp only
  rw [evalProg_mono (by omega : polyBound cf kf (g x).length ≤ F) hevf]; dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Conditional branching combinator for `PolyTimeFn`. -/
theorem PolyTimeFn.ite {c t e : Word → Word}
    (hc : PolyTimeFn c) (ht : PolyTimeFn t) (he : PolyTimeFn e) :
    PolyTimeFn (fun x => if toBool (c x) then t x else e x) := by
  obtain ⟨pc, cc, kc, hpc⟩ := hc
  obtain ⟨pt, ct, kt, hpt⟩ := ht
  obtain ⟨pe, ce, ke, hpe⟩ := he
  let c' := cc + ct + ce + 2
  let k' := max kc (max kt ke)
  refine ⟨.ite pc pt pe, c', k', fun x => ?_⟩
  obtain ⟨sc, hsc, hevc⟩ := hpc x
  set P := (x.length + 1) ^ k'
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have h1 : polyBound cc kc x.length ≤ cc * P :=
    polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_left _ _)
  have h2 : polyBound ct kt x.length ≤ ct * P :=
    polyBound_le_of_le (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have h3 : polyBound ce ke x.length ≤ ce * P :=
    polyBound_le_of_le (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hc' : polyBound c' k' x.length = cc * P + ct * P + ce * P + 2 * P := by
    change c' * P = _; dsimp only [c']; ring
  have hfc : polyBound cc kc x.length + 1 ≤ polyBound c' k' x.length := by omega
  have hft : polyBound ct kt x.length + 1 ≤ polyBound c' k' x.length := by omega
  have hfe : polyBound ce ke x.length + 1 ≤ polyBound c' k' x.length := by omega
  obtain ⟨F, hF⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : polyBound c' k' x.length ≠ 0)
  by_cases hcond : toBool (c x) = true
  · obtain ⟨st, hst, hevt⟩ := hpt x
    refine ⟨sc + st + 1, by omega, ?_⟩
    rw [hF, evalProg]
    rw [evalProg_mono (by omega : polyBound cc kc x.length ≤ F) hevc]; dsimp only
    simp only [hcond, ↓reduceIte]
    rw [evalProg_mono (by omega : polyBound ct kt x.length ≤ F) hevt]; dsimp only
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  · obtain ⟨se, hse, heve⟩ := hpe x
    refine ⟨sc + se + 1, by omega, ?_⟩
    have hcondF : toBool (c x) = false := Bool.eq_false_iff.mpr hcond
    rw [hF, evalProg]
    rw [evalProg_mono (by omega : polyBound cc kc x.length ≤ F) hevc]; dsimp only
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    rw [evalProg_mono (by omega : polyBound ce ke x.length ≤ F) heve]; dsimp only
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Clocked universal self-simulator combinator for `PolyTimeFn`. -/
theorem PolyTimeFn.sim {fC fI fB : Word → Word}
    (hC : PolyTimeFn fC) (hI : PolyTimeFn fI) (hB : PolyTimeFn fB) :
    PolyTimeFn (fun x =>
      match evalProg (fB x).length (decodeProg (fC x).length) (fI x) with
      | none => [false]
      | some (out, _) => true :: out) := by
  obtain ⟨pC, cC, kC, hpC⟩ := hC
  obtain ⟨pI, cI, kI, hpI⟩ := hI
  obtain ⟨pB, cB, kB, hpB⟩ := hB
  obtain ⟨clI, klI, hlenI⟩ := polyTimeFn_length_bound ⟨pI, cI, kI, hpI⟩
  obtain ⟨clB, klB, hlenB⟩ := polyTimeFn_length_bound ⟨pB, cB, kB, hpB⟩
  let k' := max (max kC (max kI kB)) (max klI klB)
  let c' := cC + cI + cB + clI + 2 * clB + 4
  refine ⟨.sim pC pI pB, c', k', fun x => ?_⟩
  obtain ⟨sC, hsC, hevC⟩ := hpC x
  obtain ⟨sI, hsI, hevI⟩ := hpI x
  obtain ⟨sB, hsB, hevB⟩ := hpB x
  set P := (x.length + 1) ^ k'
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have h1 : polyBound cC kC x.length ≤ cC * P :=
    polyBound_le_of_le (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have h2 : polyBound cI kI x.length ≤ cI * P :=
    polyBound_le_of_le (Nat.le_refl _)
      (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _))
  have h3 : polyBound cB kB x.length ≤ cB * P :=
    polyBound_le_of_le (Nat.le_refl _)
      (le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _))
  have h4 : (fI x).length ≤ clI * P :=
    le_trans (hlenI x) (polyBound_le_of_le (Nat.le_refl _)
      (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  have h5 : (fB x).length ≤ clB * P :=
    le_trans (hlenB x) (polyBound_le_of_le (Nat.le_refl _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hc' : polyBound c' k' x.length =
      cC * P + cI * P + cB * P + clI * P + clB * P + clB * P + 4 * P := by
    change c' * P = _; dsimp only [c']; ring
  obtain ⟨F, hF⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : polyBound c' k' x.length ≠ 0)
  have hC_le : polyBound cC kC x.length ≤ F := by omega
  have hI_le : polyBound cI kI x.length ≤ F := by omega
  have hB_le : polyBound cB kB x.length ≤ F := by omega
  have hBl_le : (fB x).length ≤ F := by omega
  cases hsim : evalProg (fB x).length (decodeProg (fC x).length) (fI x) with
  | none =>
      refine ⟨sC + sI + sB + (fB x).length + 1, by omega, ?_⟩
      rw [hF, evalProg]
      rw [evalProg_mono hC_le hevC]; dsimp only
      rw [evalProg_mono hI_le hevI]; dsimp only
      rw [evalProg_mono hB_le hevB]; dsimp only
      simp only [hBl_le, ↓reduceDIte, hsim]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | some r =>
      rcases r with ⟨out, sSim⟩
      have hsSim := evalProg_steps_le hsim
      have hout := evalProg_out_length_le hsim
      refine ⟨sC + sI + sB + (fB x).length + out.length + 2, by omega, ?_⟩
      rw [hF, evalProg]
      rw [evalProg_mono hC_le hevC]; dsimp only
      rw [evalProg_mono hI_le hevI]; dsimp only
      rw [evalProg_mono hB_le hevB]; dsimp only
      simp only [hBl_le, ↓reduceDIte, hsim]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Functional iteration helper matching `evalLoop`. -/
def iterWord (step : Word → Word) (x : Word) : Nat → Word → Word
  | 0, acc => acc
  | k + 1, acc => iterWord step x k (step (pairWord x acc))

/-- Auxiliary lemma: `evalLoop` computes `iterWord` in `k * B` fuel whenever every step along the
orbit satisfies a uniform per-iteration fuel bound `B`. -/
private theorem evalLoop_iterWord_bound (pStep : LLRProg) (step : Word → Word) (x : Word)
    (B : Nat) :
    ∀ (k : Nat) (acc : Word),
      (∀ j < k,
        let a := iterWord step x j acc
        ∃ s, evalProg (B - 1) pStep (pairWord x a) = some (step (pairWord x a), s) ∧
          2 * x.length + a.length + 2 + s ≤ B) →
      ∃ s ≤ k * B, evalLoop (k * B) pStep x k acc = some (iterWord step x k acc, s) := by
  intro k
  induction k with
  | zero =>
      intro acc _
      exact ⟨0, Nat.zero_le _, by simp [evalLoop, iterWord]⟩
  | succ k ih =>
      intro acc hstep
      have h0 := hstep 0 (Nat.zero_lt_succ k)
      dsimp only [iterWord] at h0
      obtain ⟨s₁, hev₁, hB₁⟩ := h0
      have hBpos : 2 ≤ B := by omega
      have hrest : ∀ j < k,
          let a := iterWord step x j (step (pairWord x acc))
          ∃ s, evalProg (B - 1) pStep (pairWord x a) = some (step (pairWord x a), s) ∧
            2 * x.length + a.length + 2 + s ≤ B := by
        intro j hj
        exact hstep (j + 1) (Nat.succ_lt_succ hj)
      obtain ⟨s₂, hs₂, hev₂⟩ := ih (step (pairWord x acc)) hrest
      have hmul : (k + 1) * B = (k * B + (B - 1)) + 1 := by
        rw [Nat.succ_mul]; omega
      refine ⟨2 * x.length + acc.length + 2 + s₁ + s₂, by rw [Nat.succ_mul]; omega, ?_⟩
      rw [hmul, evalLoop]
      rw [evalProg_mono (by omega : B - 1 ≤ k * B + (B - 1)) hev₁]; dsimp only
      rw [evalLoop_mono (by omega : k * B ≤ k * B + (B - 1)) hev₂]; dsimp only [iterWord]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Polynomial-invariant bounded loop combinator for `PolyTimeFn`. -/
theorem PolyTimeFn.boundedLoop {bound init step : Word → Word}
    (hB : PolyTimeFn bound) (hI : PolyTimeFn init) (hS : PolyTimeFn step)
    (cA kA : Nat)
    (hInv : ∀ (x : Word) (j : Nat), j < (bound x).length →
      (iterWord step x j (init x)).length ≤ polyBound cA kA x.length) :
    PolyTimeFn (fun x => iterWord step x (bound x).length (init x)) := by
  obtain ⟨pB, cB, kB, hpB⟩ := hB
  obtain ⟨pI, cI, kI, hpI⟩ := hI
  obtain ⟨pS, cS, kS, hpS⟩ := hS
  obtain ⟨clB, klB, hlenB⟩ := polyTimeFn_length_bound ⟨pB, cB, kB, hpB⟩
  -- Uniform bound on `(pairWord x a).length` along the orbit
  let cP := cA + 4
  let kP := max kA 1
  -- Step fuel bound `B(n) = polyBound cStep kStep n`
  let cStep := cS * (cP + 1) ^ kS + cA + 6
  let kStep := max (kS * kP) (max kA 1)
  let cLoop := clB * cStep
  let kLoop := klB + kStep
  let c' := cB + cI + cLoop + 2
  let k' := max (max kB kI) kLoop
  refine ⟨.loop pB pI pS, c', k', fun x => ?_⟩
  obtain ⟨sB, hsB, hevB⟩ := hpB x
  obtain ⟨sI, hsI, hevI⟩ := hpI x
  have hStepOrbit : ∀ j < (bound x).length,
      let a := iterWord step x j (init x)
      ∃ s, evalProg (polyBound cStep kStep x.length - 1) pS (pairWord x a) =
          some (step (pairWord x a), s) ∧
        2 * x.length + a.length + 2 + s ≤ polyBound cStep kStep x.length := by
    intro j hj
    dsimp only
    set a := iterWord step x j (init x)
    have ha : a.length ≤ polyBound cA kA x.length := hInv x j hj
    have hxle : x.length + 1 ≤ (x.length + 1) ^ kP := Nat.le_self_pow (by omega) _
    have ha_le : a.length ≤ polyBound cA kP x.length :=
      le_trans ha (polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_left _ _))
    have hpair_le : (pairWord x a).length ≤ polyBound cP kP x.length := by
      rw [pairWord_length]
      unfold polyBound at ha_le ⊢
      dsimp only [cP]
      nlinarith
    obtain ⟨s, hs, hev⟩ := hpS (pairWord x a)
    have hs_comp : polyBound cS kS (pairWord x a).length ≤
        polyBound (cS * (cP + 1) ^ kS) (kS * kP) x.length :=
      le_trans (polyBound_mono cS kS hpair_le) (polyBound_comp_le cS kS cP kP x.length)
    have hs_le : polyBound cS kS (pairWord x a).length ≤
        polyBound (cS * (cP + 1) ^ kS) kStep x.length :=
      le_trans hs_comp (polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_left _ _))
    have hx_step : x.length + 1 ≤ (x.length + 1) ^ kStep :=
      Nat.le_self_pow (by omega) _
    have ha_step : a.length ≤ polyBound cA kStep x.length :=
      le_trans ha (polyBound_le_of_le (Nat.le_refl _)
        (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    have htot : 2 * x.length + a.length + 2 + polyBound cS kS (pairWord x a).length ≤
        polyBound cStep kStep x.length := by
      unfold polyBound at hs_le ha_step ⊢
      dsimp only [cStep]
      nlinarith
    refine ⟨s, evalProg_mono (by omega) hev, by omega⟩
  obtain ⟨sL, hsL, hevL⟩ :=
    evalLoop_iterWord_bound pS step x (polyBound cStep kStep x.length) (bound x).length (init x)
      hStepOrbit
  have hLoop_le : (bound x).length * polyBound cStep kStep x.length ≤
      polyBound cLoop kLoop x.length := by
    calc
      (bound x).length * polyBound cStep kStep x.length
        ≤ polyBound clB klB x.length * polyBound cStep kStep x.length :=
            Nat.mul_le_mul_right _ (hlenB x)
      _ = polyBound cLoop kLoop x.length := polyBound_mul_eq _ _ _ _ _
  set P := (x.length + 1) ^ k'
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have h1 : polyBound cB kB x.length ≤ cB * P :=
    polyBound_le_of_le (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have h2 : polyBound cI kI x.length ≤ cI * P :=
    polyBound_le_of_le (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have h3 : polyBound cLoop kLoop x.length ≤ cLoop * P :=
    polyBound_le_of_le (Nat.le_refl _) (Nat.le_max_right _ _)
  have hc' : polyBound c' k' x.length = cB * P + cI * P + cLoop * P + 2 * P := by
    change c' * P = _; dsimp only [c']; ring
  obtain ⟨F, hF⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : polyBound c' k' x.length ≠ 0)
  refine ⟨sB + sI + sL + 1, by omega, ?_⟩
  rw [hF, evalProg]
  rw [evalProg_mono (by omega : polyBound cB kB x.length ≤ F) hevB]; dsimp only
  rw [evalProg_mono (by omega : polyBound cI kI x.length ≤ F) hevI]; dsimp only
  rw [evalLoop_mono (by omega : (bound x).length * polyBound cStep kStep x.length ≤ F) hevL]
  dsimp only
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- `PolyTimeLang L` holds iff the single-bit characteristic function `x ↦ [L x]` lies in `PolyTimeFn`. -/
theorem polyTimeLang_iff_polyTimeFn_bit (L : Lang) :
    PolyTimeLang L ↔ PolyTimeFn (fun x => [L x]) := by
  constructor
  · rintro ⟨p, c, k, hp⟩
    have hP : PolyTimeFn (fun x => if L x then [true] else [false]) := by
      let c' := c + 4
      refine ⟨.ite p (.const [true]) (.const [false]), c', k, fun x => ?_⟩
      obtain ⟨out, s, hs, hev, hto⟩ := hp x
      set P := (x.length + 1) ^ k
      have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
      have hc' : polyBound c' k x.length = c * P + 4 * P := by
        change c' * P = _; dsimp only [c']; ring
      have hpb : polyBound c k x.length = c * P := rfl
      obtain ⟨F, hF⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : polyBound c' k x.length ≠ 0)
      refine ⟨s + 3, by omega, ?_⟩
      rw [hF, evalProg]
      rw [evalProg_mono (by omega : polyBound c k x.length ≤ F) hev]
      dsimp only
      rw [hto]
      cases hLx : L x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨F', hF'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : F ≠ 0)
        rw [hF', evalProg]
        simp only [List.length_singleton]
        have hconst : guardSteps (F' + 1) (1 + 1) [false] = some ([false], 2) :=
          guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        rw [hconst]; dsimp only
        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      · simp only [↓reduceIte]
        obtain ⟨F', hF'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : F ≠ 0)
        rw [hF', evalProg]
        simp only [List.length_singleton]
        have hconst : guardSteps (F' + 1) (1 + 1) [true] = some ([true], 2) :=
          guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
        rw [hconst]; dsimp only
        exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    exact hP.congr fun x => by cases L x <;> rfl
  · rintro ⟨p, c, k, hp⟩
    refine ⟨p, c, k, fun x => ?_⟩
    obtain ⟨s, hs, hev⟩ := hp x
    exact ⟨[L x], s, hs, hev, toBool_singleton (L x)⟩

/-- Construct `PolyTimeLang` from any `PolyTimeFn` whose `toBool` matches `L`. -/
theorem polyTimeLang_of_polyTimeFn {f : Word → Word} {L : Lang}
    (hf : PolyTimeFn f) (hL : ∀ x, toBool (f x) = L x) : PolyTimeLang L := by
  obtain ⟨p, c, k, hp⟩ := hf
  exact ⟨p, c, k, fun x => let ⟨s, hs, hev⟩ := hp x; ⟨f x, s, hs, hev, hL x⟩⟩

/-- Extensional congruence for `PolyTimeLang`. -/
theorem PolyTimeLang.congr {L₁ L₂ : Lang} (h : PolyTimeLang L₁) (heq : ∀ x, L₁ x = L₂ x) :
    PolyTimeLang L₂ := by
  obtain ⟨p, c, k, hp⟩ := h
  exact ⟨p, c, k, fun x => let ⟨out, s, hs, hev, hto⟩ := hp x; ⟨out, s, hs, hev, hto.trans (heq x)⟩⟩

/-- Constant languages are in `PolyTimeLang`. -/
theorem polyTimeLang_const (b : Bool) : PolyTimeLang (fun _ => b) :=
  (polyTimeLang_iff_polyTimeFn_bit _).mpr (PolyTimeFn.const [b])

/-- `PolyTimeLang` is closed under complement (`langCompl`). -/
theorem polyTimeLang_compl {A : Lang} (hA : PolyTimeLang A) : PolyTimeLang (langCompl A) := by
  have hbit := (polyTimeLang_iff_polyTimeFn_bit A).mp hA
  have hite := PolyTimeFn.ite hbit (PolyTimeFn.const [false]) (PolyTimeFn.const [true])
  exact polyTimeLang_of_polyTimeFn hite fun x => by cases h : A x <;> simp [langCompl, h]

/-- `PolyTimeLang` is closed under intersection (`langInter`). -/
theorem polyTimeLang_inter {A B : Lang} (hA : PolyTimeLang A) (hB : PolyTimeLang B) :
    PolyTimeLang (langInter A B) := by
  have hfA := (polyTimeLang_iff_polyTimeFn_bit A).mp hA
  have hfB := (polyTimeLang_iff_polyTimeFn_bit B).mp hB
  have hite := PolyTimeFn.ite hfA hfB (PolyTimeFn.const [false])
  exact polyTimeLang_of_polyTimeFn hite fun x => by cases h : A x <;> simp [langInter, h]

/-- `PolyTimeLang` is closed under set difference (`langDiff`). -/
theorem polyTimeLang_diff {A B : Lang} (hA : PolyTimeLang A) (hB : PolyTimeLang B) :
    PolyTimeLang (langDiff A B) :=
  polyTimeLang_inter hA (polyTimeLang_compl hB)

/-- `PolyTimeLang` is closed under union (`langUnion`). -/
theorem polyTimeLang_union {A B : Lang} (hA : PolyTimeLang A) (hB : PolyTimeLang B) :
    PolyTimeLang (langUnion A B) := by
  have hfA := (polyTimeLang_iff_polyTimeFn_bit A).mp hA
  have hfB := (polyTimeLang_iff_polyTimeFn_bit B).mp hB
  have hite := PolyTimeFn.ite hfA (PolyTimeFn.const [true]) hfB
  exact polyTimeLang_of_polyTimeFn hite fun x => by cases h : A x <;> simp [langUnion, h]

/-- `PolyTimeLang` is closed downward under `≤_m^p`. -/
theorem polyTimeLang_of_polyManyOneRed {A B : Lang}
    (hred : PolyManyOneRed A B) (hB : PolyTimeLang B) : PolyTimeLang A := by
  obtain ⟨f, hf, hAB⟩ := hred
  have hBbit := (polyTimeLang_iff_polyTimeFn_bit B).mp hB
  exact polyTimeLang_of_polyTimeFn (hBbit.comp hf) fun x => by simp [hAB x]

/-- Every `PolyTimeLang` lies in `NPLang` (`P ⊆ NP`). -/
theorem polyTimeLang_subset_npLang {A : Lang} (hA : PolyTimeLang A) : NPLang A := by
  have hfA := (polyTimeLang_iff_polyTimeFn_bit A).mp hA
  have hV : PolyTimeLang (fun z => A (fstWord z)) :=
    polyTimeLang_of_polyTimeFn (hfA.comp (PolyTimeFn.unary .fstW PolyTimeFn.id))
      fun z => by simp [evalUnaryOp]
  refine ⟨fun z => A (fstWord z), hV, 1, 0, fun x => ?_⟩
  constructor
  · intro hAx
    exact ⟨[], by simp [polyBound], by simpa [fstWord_pairWord] using hAx⟩
  · rintro ⟨w, _, hw⟩
    simpa [fstWord_pairWord] using hw

/-- `NPLang` is closed under intersection with `PolyTimeLang`. -/
theorem npLang_inter_inP {A S : Lang} (hA : NPLang A) (hS : PolyTimeLang S) :
    NPLang (langInter A S) := by
  obtain ⟨V, hV, c, k, hspec⟩ := hA
  have hSfst : PolyTimeLang (fun z => S (fstWord z)) :=
    polyTimeLang_of_polyTimeFn
      (((polyTimeLang_iff_polyTimeFn_bit S).mp hS).comp (PolyTimeFn.unary .fstW PolyTimeFn.id))
      fun z => by simp [evalUnaryOp]
  refine ⟨fun z => V z && S (fstWord z), polyTimeLang_inter hV hSfst, c, k, fun x => ?_⟩
  simp only [langInter, Bool.and_eq_true, fstWord_pairWord, hspec x]
  constructor
  · rintro ⟨⟨w, hwl, hVw⟩, hSx⟩
    exact ⟨w, hwl, hVw, hSx⟩
  · rintro ⟨w, hwl, hVw, hSx⟩
    exact ⟨⟨w, hwl, hVw⟩, hSx⟩

/-- `NPLang` is closed under set difference with `PolyTimeLang`. -/
theorem npLang_diff_inP {A S : Lang} (hA : NPLang A) (hS : PolyTimeLang S) :
    NPLang (langDiff A S) :=
  npLang_inter_inP hA (polyTimeLang_compl hS)

/-- Unary polynomial bound `x ↦ unary (polyBound c k x.length)` is in `PolyTimeFn`. -/
theorem polyTimeFn_unary_polyBound (c k : Nat) :
    PolyTimeFn (fun x => unary (polyBound c k x.length)) := by
  have hpow : ∀ d : Nat, PolyTimeFn (fun x => unary ((x.length + 1) ^ d)) := by
    intro d
    induction d with
    | zero =>
        exact (PolyTimeFn.const [true]).congr fun x => by simp [unary]
    | succ d ih =>
        have hsucc : PolyTimeFn (fun x => unary (x.length + 1)) :=
          (PolyTimeFn.unary (.consBit true) (PolyTimeFn.unary .lenUnary PolyTimeFn.id)).congr
            fun x => by simp [evalUnaryOp, unary, List.replicate_succ]
        exact (PolyTimeFn.bin .mulUnary ih hsucc).congr fun x => by
          simp [evalBinOp, Nat.pow_succ]
  exact (PolyTimeFn.bin .mulUnary (PolyTimeFn.const (unary c)) (hpow k)).congr fun x => by
    simp [evalBinOp, polyBound]

/-- `NPLang` is closed downward under `≤_m^p`. -/
theorem npLang_of_polyManyOneRed {A B : Lang}
    (hred : PolyManyOneRed A B) (hB : NPLang B) : NPLang A := by
  obtain ⟨f, hf, hAB⟩ := hred
  obtain ⟨V, hV, c, k, hspec⟩ := hB
  obtain ⟨cf, kf, hflen⟩ := polyTimeFn_length_bound hf
  have hfx : PolyTimeFn (fun z => f (fstWord z)) :=
    hf.comp (PolyTimeFn.unary .fstW PolyTimeFn.id)
  have hpairF : PolyTimeFn (fun z => pairWord (f (fstWord z)) (sndWord z)) :=
    PolyTimeFn.bin .pairW hfx (PolyTimeFn.unary .sndW PolyTimeFn.id)
  have hVraw : PolyTimeLang (fun z => V (pairWord (f (fstWord z)) (sndWord z))) :=
    polyTimeLang_of_polyTimeFn (((polyTimeLang_iff_polyTimeFn_bit V).mp hV).comp hpairF)
      fun z => by simp [evalBinOp, evalUnaryOp]
  have hbdFn : PolyTimeFn (fun z => unary (polyBound c k (f (fstWord z)).length)) :=
    (polyTimeFn_unary_polyBound c k).comp hfx
  have hlenGuard : PolyTimeLang (fun z => decide ((sndWord z).length ≤ polyBound c k (f (fstWord z)).length)) :=
    polyTimeLang_of_polyTimeFn
      (PolyTimeFn.bin .lenLe (PolyTimeFn.unary .sndW PolyTimeFn.id) hbdFn)
      fun z => by simp [evalBinOp, evalUnaryOp]
  let V' : Lang := fun z =>
    V (pairWord (f (fstWord z)) (sndWord z)) &&
    decide ((sndWord z).length ≤ polyBound c k (f (fstWord z)).length)
  refine ⟨V', polyTimeLang_inter hVraw hlenGuard, c * (cf + 1) ^ k, k * kf, fun x => ?_⟩
  rw [hAB x, hspec (f x)]
  constructor
  · rintro ⟨w, hwl, hVw⟩
    have hbd : polyBound c k (f x).length ≤ polyBound (c * (cf + 1) ^ k) (k * kf) x.length :=
      le_trans (polyBound_mono c k (hflen x)) (polyBound_comp_le c k cf kf x.length)
    refine ⟨w, le_trans hwl hbd, ?_⟩
    simp [V', fstWord_pairWord, sndWord_pairWord, hVw, hwl]
  · rintro ⟨w, _, hVw⟩
    simp only [V', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hVw
    exact ⟨w, hVw.2, hVw.1⟩

/-- Membership in an explicit finite list of words is decidable in `PolyTimeLang`. -/
theorem polyTimeLang_mem_list (ws : List Word) : PolyTimeLang (fun x => decide (x ∈ ws)) := by
  induction ws with
  | nil =>
      exact (polyTimeLang_const false).congr fun _ => by simp
  | cons hd tl ih =>
      have heq : PolyTimeLang (fun x => x == hd) :=
        polyTimeLang_of_polyTimeFn (PolyTimeFn.bin .eqW PolyTimeFn.id (PolyTimeFn.const hd))
          fun x => by simp [evalBinOp]
      exact (polyTimeLang_union heq ih).congr fun x => by
        apply Bool.eq_iff_iff.mpr
        simp [langUnion, List.mem_cons]

/-- Explicit finite-table patch program modifying base program `p` on every word in `tbl`. -/
def patchProg (p : LLRProg) : List (Word × Bool) → LLRProg
  | [] => p
  | (w, b) :: rest => .ite (.bin .eqW .id (.const w)) (.const [b]) (patchProg p rest)

/-- `PolyTimeLang` is invariant under finite symmetric difference (`FiniteSymmDiff`). -/
theorem polyTimeLang_of_finiteSymmDiff {A B : Lang}
    (hdiff : FiniteSymmDiff A B) (hB : PolyTimeLang B) : PolyTimeLang A := by
  obtain ⟨N, hN⟩ := hdiff
  let posList : List Word := (wordsOfLenLE N).filter A
  let smallMask : Lang := fun x => decide (x.length ≤ N)
  have hsmall : PolyTimeLang smallMask :=
    polyTimeLang_of_polyTimeFn
      (PolyTimeFn.bin .lenLe PolyTimeFn.id (PolyTimeFn.const (unary N)))
      fun x => by simp [evalBinOp, smallMask]
  have hpos : PolyTimeLang (fun x => decide (x ∈ posList)) := polyTimeLang_mem_list posList
  have hbig : PolyTimeLang (langDiff B smallMask) := polyTimeLang_diff hB hsmall
  refine (polyTimeLang_union hpos hbig).congr fun x => ?_
  by_cases hle : x.length ≤ N
  · have hsm : smallMask x = true := by simp [smallMask, hle]
    have hmem : (x ∈ posList) ↔ A x = true := by
      simp [posList, List.mem_filter, mem_wordsOfLenLE_iff, hle]
    cases hAx : A x
    · simp only [langUnion, langDiff, hsm, Bool.not_true, Bool.and_false, Bool.or_false]
      have hnot : x ∉ posList := by rw [hmem, hAx]; decide
      simp [hnot]
    · simp only [langUnion, langDiff, hsm, Bool.not_true, Bool.and_false, Bool.or_false]
      have hyes : x ∈ posList := hmem.mpr hAx
      simp [hyes]
  · have hge : N ≤ x.length := by omega
    have hsm : smallMask x = false := by simp [smallMask, hle]
    have hnot : x ∉ posList := by
      simp only [posList, List.mem_filter, mem_wordsOfLenLE_iff]
      intro h
      exact hle h.1
    simp only [langUnion, langDiff, hsm, Bool.not_false, Bool.and_true, decide_eq_false hnot,
      Bool.false_or]
    exact (hN x hge).symm

/-- Every finite language lies in `PolyTimeLang`. -/
theorem polyTimeLang_of_isFinite {A : Lang} (hfin : IsFinite A) : PolyTimeLang A :=
  polyTimeLang_of_finiteSymmDiff hfin (polyTimeLang_const false)

/-- Every co-finite language lies in `PolyTimeLang`. -/
theorem polyTimeLang_of_isCoFinite {A : Lang} (hfin : IsFinite (langCompl A)) : PolyTimeLang A := by
  have hc : PolyTimeLang (langCompl A) := polyTimeLang_of_isFinite hfin
  exact (polyTimeLang_compl hc).congr fun x => by simp [langCompl]

/-- `NPLang` is invariant under finite symmetric difference (`FiniteSymmDiff`). -/
theorem npLang_of_finiteSymmDiff {A B : Lang}
    (hdiff : FiniteSymmDiff A B) (hB : NPLang B) : NPLang A := by
  obtain ⟨N, hN⟩ := hdiff
  let posList : List Word := (wordsOfLenLE N).filter A
  let smallMask : Lang := fun x => decide (x.length ≤ N)
  have hsmall : PolyTimeLang smallMask :=
    polyTimeLang_of_polyTimeFn
      (PolyTimeFn.bin .lenLe PolyTimeFn.id (PolyTimeFn.const (unary N)))
      fun x => by simp [evalBinOp, smallMask]
  have hpos : PolyTimeLang (fun x => decide (x ∈ posList)) := polyTimeLang_mem_list posList
  have hBbig : NPLang (langDiff B smallMask) := npLang_diff_inP hB hsmall
  obtain ⟨V, hV, c, k, hspec⟩ := hBbig
  let posFst : Lang := fun z => decide (fstWord z ∈ posList)
  have hposFst : PolyTimeLang posFst :=
    polyTimeLang_of_polyTimeFn
      (((polyTimeLang_iff_polyTimeFn_bit _).mp hpos).comp (PolyTimeFn.unary .fstW PolyTimeFn.id))
      fun z => by
        dsimp only [evalUnaryOp, posFst]
        exact toBool_singleton _
  refine ⟨langUnion posFst V, polyTimeLang_union hposFst hV, c, k, fun x => ?_⟩
  by_cases hle : x.length ≤ N
  · have hmem : (x ∈ posList) ↔ A x = true := by
      simp [posList, List.mem_filter, mem_wordsOfLenLE_iff, hle]
    have hsm : smallMask x = true := by simp [smallMask, hle]
    have hnoV : ∀ w, w.length ≤ polyBound c k x.length → V (pairWord x w) = false := by
      intro w hwl
      cases hVw : V (pairWord x w)
      · rfl
      · have h1 : langDiff B smallMask x = true := (hspec x).mpr ⟨w, hwl, hVw⟩
        simp [langDiff, hsm] at h1
    constructor
    · intro hAx
      refine ⟨[], Nat.zero_le _, ?_⟩
      simp [langUnion, posFst, fstWord_pairWord, hmem.mpr hAx]
    · rintro ⟨w, hwl, hw⟩
      simp only [langUnion, posFst, fstWord_pairWord, hnoV w hwl, Bool.or_false,
        decide_eq_true_eq] at hw
      exact hmem.mp hw
  · have hge : N ≤ x.length := by omega
    have hnot : x ∉ posList := by
      simp only [posList, List.mem_filter, mem_wordsOfLenLE_iff]
      intro h; exact hle h.1
    have hsm : smallMask x = false := by simp [smallMask, hle]
    have hAB : A x = langDiff B smallMask x := by
      simp [langDiff, hsm, hN x hge]
    rw [hAB, hspec x]
    constructor
    · rintro ⟨w, hwl, hVw⟩
      exact ⟨w, hwl, by simp [langUnion, hVw]⟩
    · rintro ⟨w, hwl, hw⟩
      simp only [langUnion, posFst, fstWord_pairWord, decide_eq_false hnot, Bool.false_or] at hw
      exact ⟨w, hwl, hw⟩

/-- Every `PolyTimeLang` is recursive (`RecursiveLang`). -/
theorem polyTimeLang_implies_recursiveLang {L : Lang} (hL : PolyTimeLang L) : RecursiveLang L := by
  obtain ⟨p, c, k, hp⟩ := (polyTimeLang_iff_polyTimeFn_bit L).mp hL
  exact ⟨p, fun x => let ⟨s, _, hev⟩ := hp x; ⟨polyBound c k x.length, s, hev⟩⟩

/-- Rank upper bound: `rankWord w + 1 < 2 ^ (w.length + 1)`. -/
theorem rankWord_lt_two_pow (w : Word) : rankWord w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => decide
  | cons b bs ih =>
      simp only [rankWord, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- General halting helper for `evalLoop`: if `pStep` halts on every input matching `step`,
then `evalLoop` halts on every iteration count `k` and accumulator `acc`. -/
private theorem evalLoop_halts {pStep : LLRProg} {step : Word → Word}
    (hStep : ∀ z : Word, ∃ F s, evalProg F pStep z = some (step z, s))
    (x : Word) : ∀ (k : Nat) (acc : Word),
      ∃ F s, evalLoop F pStep x k acc = some (iterWord step x k acc, s)
  | 0, acc => ⟨0, 0, by simp [evalLoop, iterWord]⟩
  | k + 1, acc => by
      obtain ⟨F₁, s₁, hev₁⟩ := hStep (pairWord x acc)
      obtain ⟨F₂, s₂, hev₂⟩ := evalLoop_halts hStep x k (step (pairWord x acc))
      let pCost := 2 * x.length + acc.length + 2
      let F := max F₁ F₂ + pCost + s₁ + s₂
      refine ⟨F + 1, pCost + s₁ + s₂, ?_⟩
      rw [evalLoop]
      rw [evalProg_mono (by omega : F₁ ≤ F) hev₁]; dsimp only
      rw [evalLoop_mono (by omega : F₂ ≤ F) hev₂]; dsimp only [iterWord]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-- Halting of `iterWord` doubling `acc ↦ acc ++ acc` computes `unary (2 ^ k)`. -/
private theorem iterWord_double_length (x : Word) :
    ∀ (k : Nat) (acc : Word),
      (iterWord (fun z => sndWord z ++ sndWord z) x k acc).length = acc.length * 2 ^ k
  | 0, acc => by simp [iterWord]
  | k + 1, acc => by
      simp only [iterWord, sndWord_pairWord]
      rw [iterWord_double_length x k (acc ++ acc), List.length_append, Nat.pow_succ]
      ring

/-- Witness-search loop invariant: after `k` steps starting from `(unary r, [found])`,
the counter is `r + k` and the flag holds iff `found` was `true` or some `j < k` satisfies `P`. -/
private theorem iterWord_witnessSearch (P : Nat → Bool) (x : Word) :
    ∀ (k r : Nat) (found : Bool),
      iterWord
        (fun z =>
          let st := sndWord z
          let rW := fstWord st
          let fW := sndWord st
          let found' := if toBool fW then [true] else [P rW.length]
          pairWord (true :: rW) found')
        x k (pairWord (unary r) [found]) =
        pairWord (unary (r + k))
          [found || (List.range k).any (fun j => P (r + j))]
  | 0, r, found => by simp [iterWord]
  | k + 1, r, found => by
      simp only [iterWord, sndWord_pairWord, fstWord_pairWord, unary_length, toBool_singleton]
      have hstep : (if found = true then [true] else [P r]) = [found || P r] := by
        cases found <;> simp
      rw [hstep, show true :: unary r = unary (r + 1) from rfl]
      rw [iterWord_witnessSearch P x k (r + 1) (found || P r)]
      have hidx : r + 1 + k = r + (k + 1) := by omega
      have hany :
          (found || P r || (List.range k).any (fun j => P (r + 1 + j))) =
          (found || (List.range (k + 1)).any (fun j => P (r + j))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range]
        constructor
        · rintro ((hf | h0) | ⟨j, hj, hp⟩)
          · exact Or.inl hf
          · exact Or.inr ⟨0, Nat.zero_lt_succ k, by simpa using h0⟩
          · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, by
              have : r + 1 + j = r + (j + 1) := by omega
              rwa [← this]⟩
        · rintro (hf | ⟨j, hj, hp⟩)
          · exact Or.inl (Or.inl hf)
          · cases j with
            | zero => exact Or.inl (Or.inr (by simpa using hp))
            | succ j =>
                exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, by
                  have : r + 1 + j = r + (j + 1) := by omega
                  rwa [this]⟩
      rw [hidx, hany]

/-- Every `NPLang` is recursive (`NP ⊆ R`): brute-force search over all binary words up to the
polynomial witness length bound halts on every input. -/
theorem npLang_implies_recursiveLang {L : Lang} (hL : NPLang L) : RecursiveLang L := by
  obtain ⟨V, hV, c, k, hspec⟩ := hL
  obtain ⟨pB, cB, kB, hpB⟩ := polyTimeFn_unary_polyBound c k
  have hDoubleStep : PolyTimeFn (fun z => sndWord z ++ sndWord z) :=
    PolyTimeFn.bin .appendW (PolyTimeFn.unary .sndW PolyTimeFn.id)
      (PolyTimeFn.unary .sndW PolyTimeFn.id)
  obtain ⟨pDbl, cD, kD, hpDbl⟩ := hDoubleStep
  -- Build a total program `pCount` whose output has length `2 ^ (polyBound c k x.length + 1)`
  let pCount : LLRProg := .loop (.unary (.consBit true) pB) (.const [true]) pDbl
  have hpCount : ∀ x : Word, ∃ F w s,
      evalProg F pCount x = some (w, s) ∧ w.length = 2 ^ (polyBound c k x.length + 1) := by
    intro x
    obtain ⟨sB, _, hevB⟩ := hpB x
    have hDblHalts : ∀ z, ∃ F s, evalProg F pDbl z = some (sndWord z ++ sndWord z, s) :=
      fun z => let ⟨s, _, h⟩ := hpDbl z; ⟨polyBound cD kD z.length, s, h⟩
    let B := polyBound c k x.length
    obtain ⟨FL, sL, hevL⟩ := evalLoop_halts hDblHalts x (B + 1) [true]
    have hB1 : ∃ FB1 sB1, evalProg FB1 (.unary (.consBit true) pB) x =
        some (unary (B + 1), sB1) := by
      let FB1 := polyBound cB kB x.length + sB + B + 3
      refine ⟨FB1 + 1, sB + B + 1, ?_⟩
      rw [evalProg, evalProg_mono (by omega : polyBound cB kB x.length ≤ FB1) hevB]
      dsimp only [evalUnaryOp]
      simp only [unary_length]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    obtain ⟨FB1, sB1, hevB1⟩ := hB1
    have hInit : evalProg 2 (.const [true]) x = some ([true], 2) := by
      simp [evalProg, guardSteps]
    let F := max (max FB1 2) FL + sB1 + 2 + sL + 1
    refine ⟨F + 1, iterWord (fun z => sndWord z ++ sndWord z) x (B + 1) [true], sB1 + 2 + sL + 1,
      ?_, ?_⟩
    · rw [evalProg]
      rw [evalProg_mono (by omega : FB1 ≤ F) hevB1]; dsimp only
      rw [evalProg_mono (by omega : 2 ≤ F) hInit]; dsimp only
      simp only [unary_length]
      rw [evalLoop_mono (by omega : FL ≤ F) hevL]; dsimp only
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    · rw [iterWord_double_length]; simp [B]
  -- Build the polynomial-time witness-check step function
  have hB_fst : PolyTimeFn (fun z => unary (polyBound c k (fstWord z).length)) :=
    (polyTimeFn_unary_polyBound c k).comp (PolyTimeFn.unary .fstW PolyTimeFn.id)
  have hW_fn : PolyTimeFn (fun z => unrankWord (fstWord (sndWord z)).length) :=
    PolyTimeFn.unary .unrankW (PolyTimeFn.unary .fstW (PolyTimeFn.unary .sndW PolyTimeFn.id))
  have hLenOk : PolyTimeFn (fun z =>
      [decide ((unrankWord (fstWord (sndWord z)).length).length ≤
        polyBound c k (fstWord z).length)]) :=
    (PolyTimeFn.bin .lenLe hW_fn hB_fst).congr fun z => by simp [evalBinOp, evalUnaryOp]
  have hVcheck : PolyTimeFn (fun z =>
      [V (pairWord (fstWord z) (unrankWord (fstWord (sndWord z)).length))]) :=
    ((polyTimeLang_iff_polyTimeFn_bit V).mp hV).comp
      (PolyTimeFn.bin .pairW (PolyTimeFn.unary .fstW PolyTimeFn.id) hW_fn)
  have hTestBit : PolyTimeFn (fun z =>
      if toBool [decide ((unrankWord (fstWord (sndWord z)).length).length ≤
          polyBound c k (fstWord z).length)]
      then [V (pairWord (fstWord z) (unrankWord (fstWord (sndWord z)).length))]
      else [false]) :=
    PolyTimeFn.ite hLenOk hVcheck (PolyTimeFn.const [false])
  have hFoundNext : PolyTimeFn (fun z =>
      if toBool (sndWord (sndWord z)) then [true]
      else if toBool [decide ((unrankWord (fstWord (sndWord z)).length).length ≤
          polyBound c k (fstWord z).length)]
      then [V (pairWord (fstWord z) (unrankWord (fstWord (sndWord z)).length))]
      else [false]) :=
    PolyTimeFn.ite (PolyTimeFn.unary .sndW (PolyTimeFn.unary .sndW PolyTimeFn.id))
      (PolyTimeFn.const [true]) hTestBit
  have hStepFn : PolyTimeFn (fun z =>
      pairWord (true :: fstWord (sndWord z))
        (if toBool (sndWord (sndWord z)) then [true]
         else [decide ((unrankWord (fstWord (sndWord z)).length).length ≤
                polyBound c k (fstWord z).length) &&
               V (pairWord (fstWord z) (unrankWord (fstWord (sndWord z)).length))])) := by
    refine (PolyTimeFn.bin .pairW
      (PolyTimeFn.unary (.consBit true)
        (PolyTimeFn.unary .fstW (PolyTimeFn.unary .sndW PolyTimeFn.id)))
      hFoundNext).congr fun z => ?_
    simp only [evalBinOp, evalUnaryOp, toBool_singleton]
    by_cases h1 : toBool (sndWord (sndWord z)) = true
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (unrankWord (fstWord (sndWord z)).length).length ≤
          polyBound c k (fstWord z).length
      · simp [h2]
      · simp [h2]
  obtain ⟨pStep, cS, kS, hpStep⟩ := hStepFn
  let pMain : LLRProg := .unary .sndW (.loop pCount (.const (pairWord [] [false])) pStep)
  refine ⟨pMain, fun x => ?_⟩
  let B := polyBound c k x.length
  let P : Nat → Bool := fun r =>
    decide ((unrankWord r).length ≤ B) && V (pairWord x (unrankWord r))
  obtain ⟨FC, wC, sC, hevC, hwClen⟩ := hpCount x
  have hStepHalts : ∀ z, ∃ F s, evalProg F pStep z = some (
      pairWord (true :: fstWord (sndWord z))
        (if toBool (sndWord (sndWord z)) then [true]
         else [decide ((unrankWord (fstWord (sndWord z)).length).length ≤
                polyBound c k (fstWord z).length) &&
               V (pairWord (fstWord z) (unrankWord (fstWord (sndWord z)).length))]), s) :=
    fun z => let ⟨s, _, h⟩ := hpStep z; ⟨polyBound cS kS z.length, s, h⟩
  obtain ⟨FL, sL, hevL⟩ := evalLoop_halts hStepHalts x (2 ^ (B + 1)) (pairWord [] [false])
  have hIterEq :
      iterWord
        (fun z =>
          pairWord (true :: fstWord (sndWord z))
            (if toBool (sndWord (sndWord z)) then [true]
             else [decide ((unrankWord (fstWord (sndWord z)).length).length ≤
                    polyBound c k (fstWord z).length) &&
                   V (pairWord (fstWord z) (unrankWord (fstWord (sndWord z)).length))]))
        x (2 ^ (B + 1)) (pairWord [] [false]) =
      pairWord (unary (2 ^ (B + 1))) [(List.range (2 ^ (B + 1))).any P] := by
    have haux := iterWord_witnessSearch P x (2 ^ (B + 1)) 0 false
    have hstep_eq :
        ∀ m acc,
          iterWord
            (fun z =>
              pairWord (true :: fstWord (sndWord z))
                (if toBool (sndWord (sndWord z)) then [true]
                 else [decide ((unrankWord (fstWord (sndWord z)).length).length ≤
                        polyBound c k (fstWord z).length) &&
                       V (pairWord (fstWord z) (unrankWord (fstWord (sndWord z)).length))]))
            x m acc =
          iterWord
            (fun z =>
              let st := sndWord z
              let rW := fstWord st
              let fW := sndWord st
              let found' := if toBool fW then [true] else [P rW.length]
              pairWord (true :: rW) found')
            x m acc := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
          intro acc
          simp only [iterWord, fstWord_pairWord, sndWord_pairWord, P, B]
          exact ih _
    rw [hstep_eq]
    simpa [unary] using haux
  rw [hIterEq] at hevL
  have hAnyEq : (List.range (2 ^ (B + 1))).any P = L x := by
    apply Bool.eq_iff_iff.mpr
    rw [hspec x]
    simp only [List.any_eq_true, List.mem_range, P, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨r, _, hwl, hVw⟩
      exact ⟨unrankWord r, hwl, hVw⟩
    · rintro ⟨w, hwl, hVw⟩
      refine ⟨rankWord w, ?_, ?_, ?_⟩
      · have h1 := rankWord_lt_two_pow w
        have h2 : 2 ^ (w.length + 1) ≤ 2 ^ (B + 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hwl)
        omega
      · simpa [unrankWord_rankWord] using hwl
      · simpa [unrankWord_rankWord] using hVw
  rw [hAnyEq] at hevL
  let wInit := pairWord [] [false]
  have hInit : evalProg (wInit.length + 1) (.const wInit) x = some (wInit, wInit.length + 1) := by
    simp [evalProg, guardSteps]
  let wRes := pairWord (unary (2 ^ (B + 1))) [L x]
  let sLoop := sC + (wInit.length + 1) + sL + 1
  let F1 := max (max FC (wInit.length + 1)) FL + sLoop
  have hevLoopProg :
      evalProg (F1 + 1) (.loop pCount (.const wInit) pStep) x = some (wRes, sLoop) := by
    rw [evalProg]
    rw [evalProg_mono (by omega : FC ≤ F1) hevC]; dsimp only
    rw [evalProg_mono (by omega : wInit.length + 1 ≤ F1) hInit]; dsimp only
    rw [hwClen]
    rw [evalLoop_mono (by omega : FL ≤ F1) hevL]; dsimp only
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  let F2 := F1 + 1 + sLoop + wRes.length + 1
  refine ⟨F2 + 1, sLoop + wRes.length + 1, ?_⟩
  rw [evalProg]
  rw [evalProg_mono (by omega : F1 + 1 ≤ F2) hevLoopProg]
  dsimp only [evalUnaryOp]
  rw [sndWord_pairWord]
  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩

/-! ## Section 4: Effective `InP` Enumeration & Lazy Delayed-Diagonalization Engine (`llr81GapFilter`) -/

/-- Unpack an index `e : Nat` into a clocked polynomial-time decider triple `(progCode, c, k)`. -/
def unpackP (e : Nat) : Nat × Nat × Nat :=
  let p := Nat.unpair e
  let ck := Nat.unpair p.2
  (p.1, ck.1, ck.2)

/-- Effective enumeration of all clocked polynomial-time deciders: runs `decodeProg progCode`
for at most `polyBound c k x.length` steps and reads its leading Boolean bit (defaulting to
`false` on timeout). -/
def clockedP (e : Nat) (x : Word) : Bool :=
  let (progCode, c, k) := unpackP e
  match evalProg (polyBound c k x.length) (decodeProg progCode) x with
  | none => false
  | some (out, _) => toBool out

/-- Every language in the enumeration `clockedP e` lies in `PolyTimeLang`. -/
theorem clockedP_inP (e : Nat) : PolyTimeLang (clockedP e) := by
  let progCode := (unpackP e).1
  let c := (unpackP e).2.1
  let k := (unpackP e).2.2
  have hSim : PolyTimeFn (fun x =>
      match evalProg (unary (polyBound c k x.length)).length
          (decodeProg (unary progCode).length) x with
      | none => [false]
      | some (out, _) => true :: out) :=
    PolyTimeFn.sim (PolyTimeFn.const (unary progCode)) PolyTimeFn.id
      (polyTimeFn_unary_polyBound c k)
  have hDec : PolyTimeFn (fun x =>
      if toBool (match evalProg (polyBound c k x.length) (decodeProg progCode) x with
                 | none => [false]
                 | some (out, _) => true :: out)
      then (match evalProg (polyBound c k x.length) (decodeProg progCode) x with
            | none => [false]
            | some (out, _) => true :: out).tail
      else [false]) :=
    PolyTimeFn.ite
      (hSim.congr fun x => by simp)
      (PolyTimeFn.unary .tailW (hSim.congr fun x => by simp))
      (PolyTimeFn.const [false])
  refine polyTimeLang_of_polyTimeFn hDec fun x => ?_
  dsimp only [clockedP]
  cases h : evalProg (polyBound c k x.length) (decodeProg progCode) x with
  | none => rfl
  | some r => simp

/-- Surjectivity of `clockedP`: every `PolyTimeLang` appears at some index `e : Nat`. -/
theorem exists_clockedP_of_inP {L : Lang} (hL : PolyTimeLang L) :
    ∃ e : Nat, ∀ x : Word, clockedP e x = L x := by
  obtain ⟨p, c, k, hp⟩ := hL
  refine ⟨Nat.pair (encodeProg p) (Nat.pair c k), fun x => ?_⟩
  obtain ⟨out, s, _, hev, hto⟩ := hp x
  simp only [clockedP, unpackP, Nat.unpair_pair, decodeProg_encodeProg, hev]
  exact hto

/-- Lookback state for the LLR81 lazy delayed-diagonalization splitting machine:
`(st, mStart, testIdx, t)` where `st` is the current stage (`2e` diagonalizes `A ∩ S` against
`clockedP e`; `2e + 1` diagonalizes `A \ S` against `clockedP e`), `mStart` is the length at
which stage `st` began, `testIdx` scans candidate `(wordRank, fuelPad)` pairs, and `t` is the
current lookback tick. -/
structure LLR81GapState where
  -- Current diagonalization stage (`2 * e` even or `2 * e + 1` odd).
  st : Nat
  -- First input length belonging to the current stage `st`.
  mStart : Nat
  -- Candidate scan counter within the current stage `st`.
  testIdx : Nat
  -- Current lookback tick (`0, 1, ..., n`).
  tick : Nat
  deriving DecidableEq, Repr

/-- Encode an `LLR81GapState` into a single `Word` using unary fields and `pairWord`. -/
def packGapState (s : LLR81GapState) : Word :=
  pairWord (unary s.st)
    (pairWord (unary s.mStart) (pairWord (unary s.testIdx) (unary s.tick)))

/-- Exact bit-length of `packGapState s`. -/
theorem packGapState_length (s : LLR81GapState) :
    (packGapState s).length = 2 * s.st + 2 * s.mStart + 2 * s.testIdx + s.tick + 6 := by
  simp only [packGapState, pairWord_length, unary_length]
  omega

/-- Initial lookback state `(0, 0, 0, 0)`. -/
def initGapState : LLR81GapState := ⟨0, 0, 0, 0⟩

/-- Single lookback transition step of the LLR81 delayed-diagonalization engine for decider `pA`.
At tick `t`, tests word `w = unrankWord (Nat.unpair testIdx).1` when `mStart ≤ |w| ≤ t` and
`polyBound c k |w| ≤ t`, simulating `pA` for `t` steps and `clockedP (st / 2)` at its exact
polynomial budget. On disagreement `toBool outA ≠ clockedP (st / 2) w`, advances to stage
`st + 1` starting at length `t + 1`. -/
def llr81GapStep (pA : LLRProg) (s : LLR81GapState) : LLR81GapState :=
  let e := s.st / 2
  let (progCode, c, k) := unpackP e
  let r := (Nat.unpair s.testIdx).1
  let w := unrankWord r
  let bud := min (polyBound c k w.length) (s.tick + 1)
  if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
    match evalProg s.tick pA w with
    | none => ⟨s.st, s.mStart, s.testIdx + 1, s.tick + 1⟩
    | some (outA, _) =>
        let pBit :=
          match evalProg bud (decodeProg progCode) w with
          | none => false
          | some (outP, _) => toBool outP
        if toBool outA != pBit then
          ⟨s.st + 1, s.tick + 1, 0, s.tick + 1⟩
        else
          ⟨s.st, s.mStart, s.testIdx + 1, s.tick + 1⟩
  else
    ⟨s.st, s.mStart, s.testIdx + 1, s.tick + 1⟩

/-- Iterating `llr81GapStep pA` for `n` ticks from `initGapState`. -/
def llr81GapState (pA : LLRProg) : Nat → LLR81GapState
  | 0 => initGapState
  | n + 1 => llr81GapStep pA (llr81GapState pA n)

/-- Constructive LLR81 delayed-diagonalization splitting set `S = llr81GapFilter pA`:
accepts word `x` iff the stage at length `x.length` is even. -/
def llr81GapFilter (pA : LLRProg) (x : Word) : Bool :=
  (llr81GapState pA x.length).st % 2 == 0

/-- Exact tick counter invariant: `(llr81GapState pA n).tick = n`, and all state components are
bounded by `n`. -/
theorem llr81GapState_bounds (pA : LLRProg) (n : Nat) :
    (llr81GapState pA n).tick = n ∧
    (llr81GapState pA n).st ≤ n ∧
    (llr81GapState pA n).mStart ≤ n ∧
    (llr81GapState pA n).testIdx ≤ n := by
  induction n with
  | zero => simp [llr81GapState, initGapState]
  | succ n ih =>
      rcases ih with ⟨ht, hst, hm, hi⟩
      set s := llr81GapState pA n
      change (llr81GapStep pA s).tick = n + 1 ∧ (llr81GapStep pA s).st ≤ n + 1 ∧
        (llr81GapStep pA s).mStart ≤ n + 1 ∧ (llr81GapStep pA s).testIdx ≤ n + 1
      unfold llr81GapStep
      dsimp only
      split_ifs
      · cases evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
        | none => dsimp only; omega
        | some r => dsimp only; split_ifs <;> dsimp only <;> omega
      · dsimp only; omega

/-- Normalize any word to a single-bit word `[toBool w]` via `if toBool w then [true] else [false]`. -/
def toBitWord (w : Word) : Word := if toBool w then [true] else [false]

/-- `toBitWord w` equals `[toBool w]`. -/
@[simp] theorem toBitWord_eq (w : Word) : toBitWord w = [toBool w] := by
  unfold toBitWord; cases toBool w <;> rfl

/-- Word-level transition function matching `llr81GapStep pA` on packed states. -/
def llr81GapStepWord (pA : LLRProg) (z : Word) : Word :=
  let acc := sndWord z
  let stW := fstWord acc
  let r1 := sndWord acc
  let mStartW := fstWord r1
  let r2 := sndWord r1
  let testIdxW := fstWord r2
  let tickW := sndWord r2
  let eW := unary (stW.length / 2)
  let progCodeW := unary (Nat.unpair eW.length).1
  let ckW := unary (Nat.unpair eW.length).2
  let cW := unary (Nat.unpair ckW.length).1
  let kW := unary (Nat.unpair ckW.length).2
  let w := unrankWord (Nat.unpair testIdxW.length).1
  let budW := evalBinOp .cappedPoly (pairWord cW kW) (pairWord (unary w.length) tickW)
  let ok123 :=
    if toBool (evalBinOp .lenLe mStartW w) then
      if toBool (evalBinOp .lenLe w tickW) then evalBinOp .lenLe budW tickW else [false]
    else [false]
  let shouldAdv :=
    if toBool ok123 then
      let simA :=
        match evalProg tickW.length (decodeProg (unary (encodeProg pA)).length) w with
        | none => [false]
        | some (out, _) => true :: out
      if toBool simA then
        let aBit := toBitWord simA.tail
        let simP :=
          match evalProg budW.length (decodeProg progCodeW.length) w with
          | none => [false]
          | some (out, _) => true :: out
        let pBit := if toBool simP then toBitWord simP.tail else [false]
        if toBool (evalBinOp .eqW aBit pBit) then [false] else [true]
      else [false]
    else [false]
  if toBool shouldAdv then
    pairWord (true :: stW) (pairWord (true :: tickW) (pairWord [] (true :: tickW)))
  else
    pairWord stW (pairWord mStartW (pairWord (true :: testIdxW) (true :: tickW)))

/-- Exact agreement between `llr81GapStepWord pA` and `packGapState ∘ llr81GapStep pA`. -/
theorem llr81GapStepWord_pack (pA : LLRProg) (x : Word) (s : LLR81GapState) :
    llr81GapStepWord pA (pairWord x (packGapState s)) = packGapState (llr81GapStep pA s) := by
  have h1 : sndWord (pairWord x (packGapState s)) = packGapState s := sndWord_pairWord _ _
  have h2 : fstWord (packGapState s) = unary s.st := by simp [packGapState]
  have h3 : sndWord (packGapState s) =
      pairWord (unary s.mStart) (pairWord (unary s.testIdx) (unary s.tick)) := by
    simp [packGapState]
  have h4 : fstWord (pairWord (unary s.mStart) (pairWord (unary s.testIdx) (unary s.tick))) =
      unary s.mStart := fstWord_pairWord _ _
  have h5 : sndWord (pairWord (unary s.mStart) (pairWord (unary s.testIdx) (unary s.tick))) =
      pairWord (unary s.testIdx) (unary s.tick) := sndWord_pairWord _ _
  have h6 : fstWord (pairWord (unary s.testIdx) (unary s.tick)) = unary s.testIdx :=
    fstWord_pairWord _ _
  have h7 : sndWord (pairWord (unary s.testIdx) (unary s.tick)) = unary s.tick :=
    sndWord_pairWord _ _
  set e := s.st / 2
  set progCode := (Nat.unpair e).1
  set c := (Nat.unpair (Nat.unpair e).2).1
  set k := (Nat.unpair (Nat.unpair e).2).2
  set w := unrankWord (Nat.unpair s.testIdx).1
  set bud := min (polyBound c k w.length) (s.tick + 1)
  have hbudW :
      evalBinOp .cappedPoly (pairWord (unary c) (unary k))
        (pairWord (unary w.length) (unary s.tick)) = unary bud := by
    simp [evalBinOp, bud]
  have hadvEq :
      pairWord (true :: unary s.st)
        (pairWord (true :: unary s.tick) (pairWord [] (true :: unary s.tick))) =
      packGapState ⟨s.st + 1, s.tick + 1, 0, s.tick + 1⟩ := rfl
  have hstayEq :
      pairWord (unary s.st)
        (pairWord (unary s.mStart) (pairWord (true :: unary s.testIdx) (true :: unary s.tick))) =
      packGapState ⟨s.st, s.mStart, s.testIdx + 1, s.tick + 1⟩ := rfl
  unfold llr81GapStepWord llr81GapStep
  dsimp only [unpackP]
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [unary_length, decodeProg_encodeProg, toBitWord_eq]
  change (let ok123 :=
      if toBool (evalBinOp .lenLe (unary s.mStart) w) then
        if toBool (evalBinOp .lenLe w (unary s.tick)) then
          evalBinOp .lenLe (evalBinOp .cappedPoly (pairWord (unary c) (unary k))
            (pairWord (unary w.length) (unary s.tick))) (unary s.tick)
        else [false]
      else [false]
    let shouldAdv :=
      if toBool ok123 then
        let simA := match evalProg s.tick pA w with | none => [false] | some (out, _) => true :: out
        if toBool simA then
          let aBit := [toBool simA.tail]
          let simP :=
            match evalProg (evalBinOp .cappedPoly (pairWord (unary c) (unary k))
                (pairWord (unary w.length) (unary s.tick))).length (decodeProg progCode) w with
            | none => [false]
            | some (out, _) => true :: out
          let pBit := if toBool simP then [toBool simP.tail] else [false]
          if toBool (evalBinOp .eqW aBit pBit) then [false] else [true]
        else [false]
      else [false]
    if toBool shouldAdv then
      pairWord (true :: unary s.st)
        (pairWord (true :: unary s.tick) (pairWord [] (true :: unary s.tick)))
    else
      pairWord (unary s.st)
        (pairWord (unary s.mStart)
          (pairWord (true :: unary s.testIdx) (true :: unary s.tick)))) =
    packGapState (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
      match evalProg s.tick pA w with
      | none => ⟨s.st, s.mStart, s.testIdx + 1, s.tick + 1⟩
      | some (outA, _) =>
          let pBit := match evalProg bud (decodeProg progCode) w with
            | none => false | some (outP, _) => toBool outP
          if toBool outA != pBit then ⟨s.st + 1, s.tick + 1, 0, s.tick + 1⟩
          else ⟨s.st, s.mStart, s.testIdx + 1, s.tick + 1⟩
    else ⟨s.st, s.mStart, s.testIdx + 1, s.tick + 1⟩)
  rw [hbudW, hadvEq, hstayEq]
  simp only [unary_length, evalBinOp, toBool_singleton]
  by_cases hc1 : s.mStart ≤ w.length
  · by_cases hc2 : w.length ≤ s.tick
    · by_cases hc3 : bud ≤ s.tick
      · simp only [hc1, hc2, hc3, decide_true, ↓reduceIte, toBool_singleton, and_self]
        cases hA : evalProg s.tick pA w with
        | none => simp
        | some rA =>
            rcases rA with ⟨outA, sA⟩
            simp only [toBool_cons_true, ↓reduceIte, List.tail_cons]
            cases hP : evalProg bud (decodeProg progCode) w with
            | none =>
                simp only [toBool_singleton, Bool.false_eq_true, ↓reduceIte]
                cases toBool outA <;> simp
            | some rP =>
                rcases rP with ⟨outP, sP⟩
                simp only [toBool_cons_true, ↓reduceIte, List.tail_cons]
                by_cases hbA : toBool outA = true <;> by_cases hbP : toBool outP = true <;>
                  simp [hbA, hbP]
      · simp [hc1, hc2, hc3]
    · simp [hc1, hc2]
  · simp [hc1]

/-- `llr81GapStepWord pA` lies in `PolyTimeFn`. -/
theorem polyTimeFn_llr81GapStepWord (pA : LLRProg) : PolyTimeFn (llr81GapStepWord pA) := by
  let fSt : Word → Word := fun z => fstWord (sndWord z)
  let fR1 : Word → Word := fun z => sndWord (sndWord z)
  let fMS : Word → Word := fun z => fstWord (fR1 z)
  let fR2 : Word → Word := fun z => sndWord (fR1 z)
  let fIdx : Word → Word := fun z => fstWord (fR2 z)
  let fTick : Word → Word := fun z => sndWord (fR2 z)
  let fE : Word → Word := fun z => unary ((fSt z).length / 2)
  let fProgCode : Word → Word := fun z => unary (Nat.unpair (fE z).length).1
  let fCK : Word → Word := fun z => unary (Nat.unpair (fE z).length).2
  let fC : Word → Word := fun z => unary (Nat.unpair (fCK z).length).1
  let fK : Word → Word := fun z => unary (Nat.unpair (fCK z).length).2
  let fR : Word → Word := fun z => unary (Nat.unpair (fIdx z).length).1
  let fW : Word → Word := fun z => unrankWord (Nat.unpair (fIdx z).length).1
  let fBud : Word → Word := fun z =>
    evalBinOp .cappedPoly (pairWord (fC z) (fK z)) (pairWord (unary (fW z).length) (fTick z))
  have hAcc : PolyTimeFn (fun z => sndWord z) := PolyTimeFn.unary .sndW PolyTimeFn.id
  have hSt : PolyTimeFn fSt := PolyTimeFn.unary .fstW hAcc
  have hR1 : PolyTimeFn fR1 := PolyTimeFn.unary .sndW hAcc
  have hMS : PolyTimeFn fMS := PolyTimeFn.unary .fstW hR1
  have hR2 : PolyTimeFn fR2 := PolyTimeFn.unary .sndW hR1
  have hIdx : PolyTimeFn fIdx := PolyTimeFn.unary .fstW hR2
  have hTick : PolyTimeFn fTick := PolyTimeFn.unary .sndW hR2
  have hE : PolyTimeFn fE := PolyTimeFn.unary .divTwo hSt
  have hProgCode : PolyTimeFn fProgCode := PolyTimeFn.unary .unpairLeft hE
  have hCK : PolyTimeFn fCK := PolyTimeFn.unary .unpairRight hE
  have hC : PolyTimeFn fC := PolyTimeFn.unary .unpairLeft hCK
  have hK : PolyTimeFn fK := PolyTimeFn.unary .unpairRight hCK
  have hR : PolyTimeFn fR := PolyTimeFn.unary .unpairLeft hIdx
  have hW : PolyTimeFn fW :=
    (PolyTimeFn.unary .unrankW hR).congr fun _ => by simp [evalUnaryOp, fR, fW]
  have hBud : PolyTimeFn fBud :=
    PolyTimeFn.bin .cappedPoly (PolyTimeFn.bin .pairW hC hK)
      (PolyTimeFn.bin .pairW (PolyTimeFn.unary .lenUnary hW) hTick)
  have hOk123 := PolyTimeFn.ite (PolyTimeFn.bin .lenLe hMS hW)
    (PolyTimeFn.ite (PolyTimeFn.bin .lenLe hW hTick)
      (PolyTimeFn.bin .lenLe hBud hTick) (PolyTimeFn.const [false]))
    (PolyTimeFn.const [false])
  have hSimA := PolyTimeFn.sim (PolyTimeFn.const (unary (encodeProg pA))) hW hTick
  have hSimP := PolyTimeFn.sim hProgCode hW hBud
  have hABit := PolyTimeFn.ite (PolyTimeFn.unary .tailW hSimA)
    (PolyTimeFn.const [true]) (PolyTimeFn.const [false])
  have hPBit := PolyTimeFn.ite hSimP
    (PolyTimeFn.ite (PolyTimeFn.unary .tailW hSimP)
      (PolyTimeFn.const [true]) (PolyTimeFn.const [false]))
    (PolyTimeFn.const [false])
  have hShouldAdv := PolyTimeFn.ite hOk123
    (PolyTimeFn.ite hSimA
      (PolyTimeFn.ite (PolyTimeFn.bin .eqW hABit hPBit)
        (PolyTimeFn.const [false]) (PolyTimeFn.const [true]))
      (PolyTimeFn.const [false]))
    (PolyTimeFn.const [false])
  have hStay := PolyTimeFn.bin .pairW hSt
    (PolyTimeFn.bin .pairW hMS
      (PolyTimeFn.bin .pairW (PolyTimeFn.unary (.consBit true) hIdx)
        (PolyTimeFn.unary (.consBit true) hTick)))
  have hAdv := PolyTimeFn.bin .pairW (PolyTimeFn.unary (.consBit true) hSt)
    (PolyTimeFn.bin .pairW (PolyTimeFn.unary (.consBit true) hTick)
      (PolyTimeFn.bin .pairW (PolyTimeFn.const []) (PolyTimeFn.unary (.consBit true) hTick)))
  exact (PolyTimeFn.ite hShouldAdv hAdv hStay).congr fun z => rfl

/-- Exact iteration identity connecting `iterWord (llr81GapStepWord pA)` with `llr81GapState pA`. -/
theorem iterWord_llr81GapStepWord (pA : LLRProg) (x : Word) :
    ∀ k : Nat, iterWord (llr81GapStepWord pA) x k (packGapState initGapState) =
      packGapState (llr81GapState pA k) := by
  suffices h : ∀ k s,
      iterWord (llr81GapStepWord pA) x k (packGapState s) =
        packGapState ((llr81GapStep pA)^[k] s) by
    intro k
    rw [h k initGapState]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
      intro s
      simp only [iterWord, llr81GapStepWord_pack, ih, Function.iterate_succ_apply]

/-- **Polynomial-time computability of the LLR81 gap filter:**
for every `LLRProg` `pA`, `llr81GapFilter pA ∈ PolyTimeLang` (`InP`). -/
theorem llr81GapFilter_inP (pA : LLRProg) : PolyTimeLang (llr81GapFilter pA) := by
  have hLoop : PolyTimeFn (fun x =>
      iterWord (llr81GapStepWord pA) x x.length (packGapState initGapState)) := by
    refine PolyTimeFn.boundedLoop PolyTimeFn.id (PolyTimeFn.const (packGapState initGapState))
      (polyTimeFn_llr81GapStepWord pA) 7 1 (fun x j hj => ?_)
    rw [iterWord_llr81GapStepWord, packGapState_length]
    have hb := llr81GapState_bounds pA j
    unfold polyBound
    simp only [Nat.pow_one]
    omega
  have hMod := PolyTimeFn.unary .modTwo (PolyTimeFn.unary .fstW hLoop)
  refine polyTimeLang_of_polyTimeFn hMod fun x => ?_
  rw [iterWord_llr81GapStepWord]
  simp [evalUnaryOp, packGapState, llr81GapFilter]

/-- Stage monotonicity of `llr81GapState`: stages are non-decreasing and advance by at most `1`. -/
theorem llr81GapState_st_step (pA : LLRProg) (n : Nat) :
    (llr81GapState pA n).st ≤ (llr81GapState pA (n + 1)).st ∧
    (llr81GapState pA (n + 1)).st ≤ (llr81GapState pA n).st + 1 := by
  set s := llr81GapState pA n
  change s.st ≤ (llr81GapStep pA s).st ∧ (llr81GapStep pA s).st ≤ s.st + 1
  unfold llr81GapStep
  dsimp only
  split_ifs
  · cases evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
    | none => dsimp only; omega
    | some r => dsimp only; split_ifs <;> dsimp only <;> omega
  · dsimp only; omega

/-- Stage monotonicity over arbitrary indices `a ≤ b`. -/
theorem llr81GapState_st_mono (pA : LLRProg) {a b : Nat} (hab : a ≤ b) :
    (llr81GapState pA a).st ≤ (llr81GapState pA b).st := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact le_trans ih (llr81GapState_st_step pA m).1

/-- Core invariant of `llr81GapState`:
1. Every length `m` in `[mStart, n]` lies in the current stage `(llr81GapState pA n).st`.
2. Every completed stage `k < (llr81GapState pA n).st` already has a verified diagonalization
   witness `w` at stage `k` disagreeing with `clockedP (k / 2)`. -/
theorem llr81GapState_inv {pA : LLRProg} {A : Lang} (hA : DecidedBy pA A) (n : Nat) :
    (∀ m : Nat, (llr81GapState pA n).mStart ≤ m → m ≤ n →
      (llr81GapState pA m).st = (llr81GapState pA n).st) ∧
    (∀ k < (llr81GapState pA n).st, ∃ w : Word,
      (llr81GapState pA w.length).st = k ∧ A w ≠ clockedP (k / 2) w) := by
  induction n with
  | zero =>
      refine ⟨fun m hm1 hm2 => ?_, fun k hk => by simp [llr81GapState, initGapState] at hk⟩
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ n ih =>
      rcases ih with ⟨hSpan, hWit⟩
      set s := llr81GapState pA n
      have htick : s.tick = n := (llr81GapState_bounds pA n).1
      set e := s.st / 2
      set w := unrankWord (Nat.unpair s.testIdx).1
      set bud := min (polyBound (unpackP e).2.1 (unpackP e).2.2 w.length) (s.tick + 1)
      have hNext : llr81GapState pA (n + 1) = llr81GapStep pA s := rfl
      have hStayCase :
          llr81GapStep pA s = ⟨s.st, s.mStart, s.testIdx + 1, s.tick + 1⟩ →
          (∀ m, (llr81GapState pA (n + 1)).mStart ≤ m → m ≤ n + 1 →
              (llr81GapState pA m).st = (llr81GapState pA (n + 1)).st) ∧
            (∀ k < (llr81GapState pA (n + 1)).st, ∃ w' : Word,
              (llr81GapState pA w'.length).st = k ∧ A w' ≠ clockedP (k / 2) w') := by
        intro hEq
        rw [hNext, hEq]
        refine ⟨fun m hm1 hm2 => ?_, hWit⟩
        by_cases hmn : m = n + 1
        · subst hmn; rw [hNext, hEq]
        · exact hSpan m hm1 (by omega)
      by_cases hcond : s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick
      · cases hEvA : evalProg s.tick pA w with
        | none =>
            exact hStayCase (by
              change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
                match evalProg s.tick pA w with
                | none => LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)
                | some (outA, _) =>
                    let pBit := match evalProg bud (decodeProg (unpackP e).1) w with
                      | none => false | some (outP, _) => toBool outP
                    if toBool outA != pBit then
                      LLR81GapState.mk (s.st + 1) (s.tick + 1) 0 (s.tick + 1)
                    else LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)
              else LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)) = _
              simp only [hcond, ↓reduceIte, hEvA]; rfl)
        | some rA =>
            rcases rA with ⟨outA, sA⟩
            set pBit :=
              match evalProg bud (decodeProg (unpackP e).1) w with
              | none => false
              | some (outP, _) => toBool outP
            have hStepExpand : llr81GapStep pA s =
                if toBool outA != pBit then
                  LLR81GapState.mk (s.st + 1) (s.tick + 1) 0 (s.tick + 1)
                else LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1) := by
              change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
                match evalProg s.tick pA w with
                | none => LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)
                | some (outA, _) =>
                    let pb := match evalProg bud (decodeProg (unpackP e).1) w with
                      | none => false | some (outP, _) => toBool outP
                    if toBool outA != pb then
                      LLR81GapState.mk (s.st + 1) (s.tick + 1) 0 (s.tick + 1)
                    else LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)
              else LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)) = _
              simp only [hcond, ↓reduceIte, hEvA, pBit]; rfl
            by_cases hneq : (toBool outA != pBit) = true
            · have hAdv : llr81GapStep pA s = ⟨s.st + 1, s.tick + 1, 0, s.tick + 1⟩ := by
                rw [hStepExpand]; simp only [hneq, ↓reduceIte]
              rw [hNext, hAdv]
              refine ⟨fun m hm1 hm2 => ?_, fun k hk => ?_⟩
              · dsimp only at hm1
                have hmn : m = n + 1 := by omega
                subst hmn
                rw [hNext, hAdv]
              · dsimp only at hk
                by_cases hklt : k < s.st
                · exact hWit k hklt
                · have hkeq : k = s.st := by omega
                  subst hkeq
                  refine ⟨w, hSpan w.length hcond.1 (by omega), ?_⟩
                  obtain ⟨FA, sFA, hFA⟩ := hA w
                  have hdet := (evalProg_det hEvA hFA).1
                  have htoA : toBool outA = A w := by rw [hdet]; simp
                  have hbudEq : bud = polyBound (unpackP e).2.1 (unpackP e).2.2 w.length :=
                    Nat.min_eq_left (by have := hcond.2.2; dsimp only [bud] at this; omega)
                  have hpBitEq : pBit = clockedP (s.st / 2) w := by
                    dsimp only [pBit, clockedP, e]
                    rw [hbudEq]
                  intro heq
                  rw [htoA, hpBitEq, heq] at hneq
                  simp at hneq
            · exact hStayCase (by rw [hStepExpand]; simp [hneq])
      · exact hStayCase (by
          change (if s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧ bud ≤ s.tick then
            match evalProg s.tick pA w with
            | none => LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)
            | some (outA, _) =>
                let pBit := match evalProg bud (decodeProg (unpackP e).1) w with
                  | none => false | some (outP, _) => toBool outP
                if toBool outA != pBit then
                  LLR81GapState.mk (s.st + 1) (s.tick + 1) 0 (s.tick + 1)
                else LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)
          else LLR81GapState.mk s.st s.mStart (s.testIdx + 1) (s.tick + 1)) = _
          simp only [hcond, ↓reduceIte])

/-- Unbounded stage progression: whenever `A` is decided by `pA` and `A ∉ PolyTimeLang`,
the delayed-diagonalization stage `(llr81GapState pA n).st` surpasses every natural number `K`. -/
theorem llr81GapState_unbounded {pA : LLRProg} {A : Lang}
    (hA : DecidedBy pA A) (hNotP : ¬ PolyTimeLang A) :
    ∀ K : Nat, ∃ n : Nat, K < (llr81GapState pA n).st := by
  intro K
  by_contra hbdd
  push Not at hbdd
  -- Pick the maximum stage `stMax ≤ K` achieved by `llr81GapState pA`
  have hexMax : ∃ stMax ≤ K, (∃ n₀, (llr81GapState pA n₀).st = stMax) ∧
      ∀ n, (llr81GapState pA n).st ≤ stMax := by
    have hP : ∀ M : Nat, (∀ n, (llr81GapState pA n).st ≤ M) →
        ∃ stMax ≤ M, (∃ n₀, (llr81GapState pA n₀).st = stMax) ∧
          ∀ n, (llr81GapState pA n).st ≤ stMax := by
      intro M
      induction M with
      | zero =>
          intro hM
          exact ⟨0, Nat.le_refl 0, ⟨0, rfl⟩, hM⟩
      | succ M ih =>
          intro hM
          by_cases hhit : ∃ n₀, (llr81GapState pA n₀).st = M + 1
          · exact ⟨M + 1, Nat.le_refl _, hhit, hM⟩
          · push Not at hhit
            have hM' : ∀ n, (llr81GapState pA n).st ≤ M := fun n => by
              have := hM n; have := hhit n; omega
            obtain ⟨stMax, hle, h1, h2⟩ := ih hM'
            exact ⟨stMax, Nat.le_succ_of_le hle, h1, h2⟩
    exact hP K hbdd
  obtain ⟨stMax, _, ⟨n₀, hn₀⟩, hmax⟩ := hexMax
  -- Once stage reaches `stMax` at `n₀`, `st` and `mStart` freeze and `testIdx` increments by 1
  have hStFreeze : ∀ j : Nat,
      (llr81GapState pA (n₀ + j)).st = stMax ∧
      (llr81GapState pA (n₀ + j)).mStart = (llr81GapState pA n₀).mStart ∧
      (llr81GapState pA (n₀ + j)).testIdx = (llr81GapState pA n₀).testIdx + j := by
    intro j
    induction j with
    | zero => simp [hn₀]
    | succ j ih =>
        rcases ih with ⟨hst, hm, hi⟩
        have hEqSt : (llr81GapState pA (n₀ + j + 1)).st = stMax := by
          have hge : stMax ≤ (llr81GapState pA (n₀ + j + 1)).st := by
            rw [← hst]; exact (llr81GapState_st_step pA (n₀ + j)).1
          have hle := hmax (n₀ + j + 1)
          omega
        set s := llr81GapState pA (n₀ + j)
        have hstep : llr81GapState pA (n₀ + j + 1) = llr81GapStep pA s := rfl
        have hstep' : (llr81GapStep pA s).st = s.st := by rw [← hstep, hEqSt, hst]
        have hNotAdv :
            (llr81GapStep pA s).mStart = s.mStart ∧
            (llr81GapStep pA s).testIdx = s.testIdx + 1 := by
          unfold llr81GapStep at hstep' ⊢
          dsimp only at hstep' ⊢
          split_ifs at hstep' ⊢
          · cases hEv : evalProg s.tick pA (unrankWord (Nat.unpair s.testIdx).1) with
            | none => simp [hEv]
            | some rA =>
                simp only [hEv] at hstep' ⊢
                split_ifs at hstep' ⊢
                · dsimp only at hstep'; omega
                · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
        have hadd : n₀ + (j + 1) = n₀ + j + 1 := by omega
        rw [hadd]
        exact ⟨hEqSt, by rw [hstep, hNotAdv.1, hm], by rw [hstep, hNotAdv.2, hi]; omega⟩
  -- Since `A ∉ PolyTimeLang`, `A` must disagree with `clockedP (stMax / 2)` at length `≥ mStart`
  set m₀ := (llr81GapState pA n₀).mStart
  set idx₀ := (llr81GapState pA n₀).testIdx
  set e := stMax / 2
  have hexWit : ∃ w : Word, m₀ ≤ w.length ∧ A w ≠ clockedP e w := by
    by_contra hall
    push Not at hall
    apply hNotP
    exact polyTimeLang_of_finiteSymmDiff ⟨m₀, hall⟩ (clockedP_inP e)
  obtain ⟨w, hwm₀, hwNeq⟩ := hexWit
  obtain ⟨FA, sFA, hFA⟩ := hA w
  let bud := polyBound (unpackP e).2.1 (unpackP e).2.2 w.length
  let b := idx₀ + w.length + FA + bud
  let idx := Nat.pair (rankWord w) b
  have hb_le : b ≤ idx := by
    have h := Nat.unpair_right_le idx
    simpa [idx, Nat.unpair_pair] using h
  have hidx_ge : idx₀ ≤ idx := by omega
  let j := idx - idx₀
  have hfr := hStFreeze j
  have htick : (llr81GapState pA (n₀ + j)).tick = n₀ + j := (llr81GapState_bounds pA (n₀ + j)).1
  have htj : n₀ + j ≥ max w.length (max FA bud) := by omega
  -- At tick `n₀ + j`, the machine tests `w` and MUST advance to `stMax + 1`!
  have hAdv : (llr81GapState pA (n₀ + j + 1)).st = stMax + 1 := by
    set s := llr81GapState pA (n₀ + j)
    change (llr81GapStep pA s).st = stMax + 1
    have hs_st : s.st = stMax := hfr.1
    have hs_m : s.mStart = m₀ := hfr.2.1
    have hs_idx : s.testIdx = idx := by omega
    have hs_tick : s.tick = n₀ + j := htick
    have hunrank : unrankWord (Nat.unpair s.testIdx).1 = w := by
      rw [hs_idx, show (Nat.unpair idx).1 = rankWord w from by simp [idx, Nat.unpair_pair]]
      exact unrankWord_rankWord w
    have hbudLe : bud ≤ s.tick := by omega
    have hbudMin : min (polyBound (unpackP (s.st / 2)).2.1 (unpackP (s.st / 2)).2.2 w.length)
        (s.tick + 1) = bud := by
      rw [hs_st]
      exact Nat.min_eq_left (le_trans hbudLe (Nat.le_succ _))
    have hcond : s.mStart ≤ w.length ∧ w.length ≤ s.tick ∧
        min (polyBound (unpackP (s.st / 2)).2.1 (unpackP (s.st / 2)).2.2 w.length) (s.tick + 1) ≤
          s.tick := by
      rw [hbudMin]; omega
    have hEvA : evalProg s.tick pA w = some ([A w], sFA) :=
      evalProg_mono (by omega : FA ≤ s.tick) hFA
    unfold llr81GapStep
    dsimp only
    rw [hunrank]
    simp only [hcond, ↓reduceIte, hEvA]
    rw [hbudMin, hs_st]
    have hneB : (toBool [A w] != clockedP e w) = true := by
      rw [toBool_singleton]
      cases h1 : A w <;> cases h2 : clockedP e w <;> simp_all
    change (if (toBool [A w] != clockedP e w) = true then
      (⟨stMax + 1, s.tick + 1, 0, s.tick + 1⟩ : LLR81GapState) else _).st = stMax + 1
    simp only [hneB, ↓reduceIte]
  have hle := hmax (n₀ + j + 1)
  omega

/-- The even-stage half `A ∩ llr81GapFilter pA` does not lie in `PolyTimeLang`. -/
theorem llr81GapFilter_inter_not_inP {pA : LLRProg} {A : Lang}
    (hA : DecidedBy pA A) (hNotP : ¬ PolyTimeLang A) :
    ¬ PolyTimeLang (langInter A (llr81GapFilter pA)) := by
  intro hInter
  obtain ⟨e, he⟩ := exists_clockedP_of_inP hInter
  obtain ⟨n, hn⟩ := llr81GapState_unbounded hA hNotP (2 * e)
  obtain ⟨w, hwSt, hwNeq⟩ := (llr81GapState_inv hA n).2 (2 * e) hn
  have hSw : llr81GapFilter pA w = true := by
    simp [llr81GapFilter, hwSt]
  have hdiv : (2 * e) / 2 = e := by omega
  rw [hdiv] at hwNeq
  apply hwNeq
  have h1 := he w
  simp [langInter, hSw] at h1
  exact h1.symm

/-- The odd-stage half `A \ llr81GapFilter pA` does not lie in `PolyTimeLang`. -/
theorem llr81GapFilter_diff_not_inP {pA : LLRProg} {A : Lang}
    (hA : DecidedBy pA A) (hNotP : ¬ PolyTimeLang A) :
    ¬ PolyTimeLang (langDiff A (llr81GapFilter pA)) := by
  intro hDiff
  obtain ⟨e, he⟩ := exists_clockedP_of_inP hDiff
  obtain ⟨n, hn⟩ := llr81GapState_unbounded hA hNotP (2 * e + 1)
  obtain ⟨w, hwSt, hwNeq⟩ := (llr81GapState_inv hA n).2 (2 * e + 1) hn
  have hSw : llr81GapFilter pA w = false := by
    simp [llr81GapFilter, hwSt]
  have hdiv : (2 * e + 1) / 2 = e := by omega
  rw [hdiv] at hwNeq
  apply hwNeq
  have h1 := he w
  simp [langDiff, hSw] at h1
  exact h1.symm

/-- **Flagship Theorem 1 (`llr81_recursive_nonP_is_psplittable`):**
Every recursive language `A ∉ InP` admits a polynomial-time splitting set `S ∈ InP`
such that both `A ∩ S ∉ InP` and `A \ S ∉ InP`, yielding an exact disjoint union decomposition
`A = (A ∩ S) ⊔ (A \ S)` and establishing `PSplittable A`. -/
theorem llr81_recursive_nonP_is_psplittable {A : Lang}
    (hRec : RecursiveLang A) (hNotP : ¬ PolyTimeLang A) :
    PSplittable A ∧
    ∃ S : Lang, PolyTimeLang S ∧
      ¬ PolyTimeLang (langInter A S) ∧
      ¬ PolyTimeLang (langDiff A S) ∧
      (∀ x : Word, A x = langUnion (langInter A S) (langDiff A S) x) ∧
      (∀ x : Word, langInter (langInter A S) (langDiff A S) x = false) := by
  obtain ⟨pA, hA⟩ := hRec
  let S := llr81GapFilter pA
  have hS : PolyTimeLang S := llr81GapFilter_inP pA
  have hInter : ¬ PolyTimeLang (langInter A S) := llr81GapFilter_inter_not_inP hA hNotP
  have hDiff : ¬ PolyTimeLang (langDiff A S) := llr81GapFilter_diff_not_inP hA hNotP
  refine ⟨⟨S, hS, hInter, hDiff⟩, S, hS, hInter, hDiff, ?_, ?_⟩
  · intro x; simp only [langUnion, langInter, langDiff]; cases A x <;> cases S x <;> rfl
  · intro x; simp only [langInter, langDiff]; cases A x <;> cases S x <;> rfl

/-- Helper: intersection of a recursive language with a `PolyTimeLang` is recursive. -/
theorem recursiveLang_inter_inP {A S : Lang}
    (hRec : RecursiveLang A) (hS : PolyTimeLang S) : RecursiveLang (langInter A S) := by
  obtain ⟨pA, hA⟩ := hRec
  obtain ⟨pS, cS, kS, hSp⟩ := (polyTimeLang_iff_polyTimeFn_bit S).mp hS
  refine ⟨.ite pA pS (.const [false]), fun x => ?_⟩
  obtain ⟨FA, sA, hevA⟩ := hA x
  obtain ⟨sS, _, hevS⟩ := hSp x
  cases hAx : A x
  · rw [hAx] at hevA
    let F := max FA 2 + sA + 3
    refine ⟨F + 1, sA + 3, ?_⟩
    rw [evalProg, evalProg_mono (by omega : FA ≤ F) hevA]
    simp only [toBool_singleton, Bool.false_eq_true, ↓reduceIte]
    have hconst : evalProg F (.const [false]) x = some ([false], 2) := by
      obtain ⟨F', hF'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : F ≠ 0)
      rw [hF', evalProg]
      simp only [List.length_singleton]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
    rw [hconst]; dsimp only
    exact guardSteps_eq_some.mpr ⟨by omega, by simp [langInter, hAx], rfl⟩
  · rw [hAx] at hevA
    let F := max FA (polyBound cS kS x.length) + sA + sS + 1
    refine ⟨F + 1, sA + sS + 1, ?_⟩
    rw [evalProg, evalProg_mono (by omega : FA ≤ F) hevA]
    simp only [toBool_singleton, ↓reduceIte]
    rw [evalProg_mono (by omega : polyBound cS kS x.length ≤ F) hevS]
    dsimp only
    exact guardSteps_eq_some.mpr ⟨by omega, by simp [langInter, hAx], rfl⟩

/-- Iterated `k`-way finite disjoint `P`-splitting decomposition of any recursive `A ∉ InP`:
for every `k ≥ 1`, `A` partitions into `k` pairwise-disjoint recursive non-`P` pieces
`B_i = A ∩ S_i` (`S_i ∈ InP`). -/
theorem llr81_recursive_nonP_k_way_split {A : Lang}
    (hRec : RecursiveLang A) (hNotP : ¬ PolyTimeLang A) :
    ∀ k : Nat, ∃ pieces : Fin (k + 1) → Lang,
      (∀ i, RecursiveLang (pieces i) ∧ ¬ PolyTimeLang (pieces i)) ∧
      (∀ i j, i ≠ j → ∀ x, langInter (pieces i) (pieces j) x = false) ∧
      (∀ x, A x = true ↔ ∃ i, pieces i x = true) := by
  intro k
  induction k with
  | zero =>
      refine ⟨fun _ => A, fun _ => ⟨hRec, hNotP⟩, fun i j hne => (hne (Fin.ext (by omega))).elim,
        fun x => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩⟩
  | succ k ih =>
      obtain ⟨pieces, hRecNotP, hDisj, hCover⟩ := ih
      have hLast := hRecNotP (Fin.last k)
      obtain ⟨_, S, hS, hInterNotP, hDiffNotP, _, _⟩ :=
        llr81_recursive_nonP_is_psplittable hLast.1 hLast.2
      let pieces' : Fin (k + 2) → Lang := fun i =>
        if h : i.val < k then pieces ⟨i.val, by omega⟩
        else if i.val = k then langInter (pieces (Fin.last k)) S
        else langDiff (pieces (Fin.last k)) S
      refine ⟨pieces', ?_, ?_, ?_⟩
      · intro i
        dsimp only [pieces']
        split_ifs with h1 h2
        · exact hRecNotP ⟨i.val, by omega⟩
        · exact ⟨recursiveLang_inter_inP hLast.1 hS, hInterNotP⟩
        · exact ⟨recursiveLang_inter_inP hLast.1 (polyTimeLang_compl hS), hDiffNotP⟩
      · intro i j hne x
        dsimp only [pieces']
        split_ifs with hi1 hj1 hj2 hj1' hj2' hi2 hj1'' hj2''
        · have hne' : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ ⟨j.val, by omega⟩ := by
            intro heq; exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
          exact hDisj _ _ hne' x
        · have hne' : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          have hd := hDisj _ _ hne' x
          simp only [langInter] at hd ⊢
          cases hpi : pieces ⟨i.val, by omega⟩ x <;> cases hpl : pieces (Fin.last k) x <;>
            simp_all
        · have hne' : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          have hd := hDisj _ _ hne' x
          simp only [langInter, langDiff] at hd ⊢
          cases hpi : pieces ⟨i.val, by omega⟩ x <;> cases hpl : pieces (Fin.last k) x <;>
            simp_all
        · have hne' : Fin.last k ≠ (⟨j.val, by omega⟩ : Fin (k + 1)) := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          have hd := hDisj _ _ hne' x
          simp only [langInter] at hd ⊢
          cases hpl : pieces (Fin.last k) x <;> cases hpj : pieces ⟨j.val, by omega⟩ x <;>
            simp_all
        · exact False.elim (hne (Fin.ext (by omega)))
        · simp only [langInter, langDiff]
          cases pieces (Fin.last k) x <;> cases S x <;> rfl
        · have hne' : Fin.last k ≠ (⟨j.val, by omega⟩ : Fin (k + 1)) := by
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          have hd := hDisj _ _ hne' x
          simp only [langInter, langDiff] at hd ⊢
          cases hpl : pieces (Fin.last k) x <;> cases hpj : pieces ⟨j.val, by omega⟩ x <;>
            simp_all
        · simp only [langInter, langDiff]
          cases pieces (Fin.last k) x <;> cases S x <;> rfl
        · exact False.elim (hne (Fin.ext (by omega)))
      · intro x
        rw [hCover x]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hilt : i.val < k
          · refine ⟨⟨i.val, by omega⟩, ?_⟩
            dsimp only [pieces']
            simp only [hilt, ↓reduceDIte]
            exact hi
          · have hieq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            subst hieq
            cases hSx : S x
            · refine ⟨⟨k + 1, by omega⟩, ?_⟩
              dsimp only [pieces']
              have hnotlt : ¬ (k + 1 < k) := by omega
              have hnoteq : ¬ (k + 1 = k) := by omega
              simp only [hnotlt, hnoteq, ↓reduceDIte, ↓reduceIte]
              simp [langDiff, hi, hSx]
            · refine ⟨⟨k, by omega⟩, ?_⟩
              dsimp only [pieces']
              have hnotlt : ¬ (k < k) := by omega
              simp only [hnotlt, ↓reduceDIte, ↓reduceIte]
              simp [langInter, hi, hSx]
        · rintro ⟨i, hi⟩
          dsimp only [pieces'] at hi
          split_ifs at hi with h1 h2
          · exact ⟨⟨i.val, by omega⟩, hi⟩
          · simp only [langInter, Bool.and_eq_true] at hi
            exact ⟨Fin.last k, hi.1⟩
          · simp only [langDiff, Bool.and_eq_true] at hi
            exact ⟨Fin.last k, hi.1⟩

/-- **Flagship Theorem 2 (`llr81_np_nonP_splits_into_np_nonP`):**
Every language `A ∈ InNP \ InP` splits cleanly via a polynomial-time set `S ∈ InP` into
disjoint halves `B₁ = A ∩ S ∈ InNP \ InP` and `B₂ = A \ S ∈ InNP \ InP`. -/
theorem llr81_np_nonP_splits_into_np_nonP {A : Lang}
    (hNP : NPLang A) (hNotP : ¬ PolyTimeLang A) :
    ∃ S : Lang, PolyTimeLang S ∧
      let B₁ := langInter A S
      let B₂ := langDiff A S
      NPLang B₁ ∧ ¬ PolyTimeLang B₁ ∧
      NPLang B₂ ∧ ¬ PolyTimeLang B₂ ∧
      (∀ x : Word, A x = langUnion B₁ B₂ x) ∧
      (∀ x : Word, langInter B₁ B₂ x = false) := by
  have hRec : RecursiveLang A := npLang_implies_recursiveLang hNP
  obtain ⟨_, S, hS, hInterNotP, hDiffNotP, hUnion, hDisj⟩ :=
    llr81_recursive_nonP_is_psplittable hRec hNotP
  exact ⟨S, hS, npLang_inter_inP hNP hS, hInterNotP, npLang_diff_inP hNP hS, hDiffNotP,
    hUnion, hDisj⟩

end PNP.LLR81SplittabilityAndDensityCore



