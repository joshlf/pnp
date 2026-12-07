/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniformly Hard Languages, Tally/Sparse Models & Complexity Cores (Downey–Fortnow 1998/2003)

This module builds the concrete clocked-program, bounded-error, circuit, and uniform-hardness
foundation for formalizing Rodney Downey and Lance Fortnow, *"Uniformly hard languages"*,
*Theoretical Computer Science* **298**(2):303–315 (2003, `doi:10.1016/s0304-3975(02)00810-1`;
13th Annual IEEE Conference on Computational Complexity, CCC '98, pp. 228–234,
`doi:10.1109/ccc.1998.694610`).

## Architecture

1. **Binary Words, Self-Delimiting Pairing, Tally Words, Dyadic Enumeration & Growth Bounds:**
   - Binary words `Word := List Bool`, languages `Lang := Word → Bool`, tally words `tallyWord`,
     self-delimiting pairing `pairWord` / `unpairWord`, bijective length-monotone dyadic indexing
     `dyadicIdx` / `ofDyadicIdx`, and fixed-width bit vectors.
   - Concrete polynomial bounds `PolyBound`, single-parameter dominance `clockP k m := (m + 1)^k + k`,
     eventual exponential dominance `exp_dominates_poly`, and quadratic-length dominance
     `clockP_le_two_pow_of_quad_len`.
2. **Concrete Clocked Syntactic Oracle Program Machine (`WordProg`) & Linear Word Encoding:**
   - Finite syntactic word-program AST `WordProg` with explicit bit-level step costs, oracle
     queries, and step-charged oracle-free clocked universal simulation (`simClocked`).
   - Linear-overhead prefix-free binary encoding `encodeProgW` / `decodeProgW`
     (`decodeProgW_encodeProgW`).
   - Fuel-monotone, step-tight big-step evaluator `evalWord` / `evalLoop`, output-length bound
     `evalWord_output_length_le`, compositional `EvalTo` judgment, `shiftProg`, `powLenProg`,
     `clockCapProg`, `callClocked`, and `expLenProg`.
3. **Complexity Classes, Circuits, Tally/Sparse Sets & Reductions:**
   - Concrete `PolyFn` (`polyFn_id`, `polyFn_const`, `polyFn_comp`), Kleene normal-form `RecFn`
     (`polyFn_implies_recFn`, `recFn_of_total_search`, `recFn_comp_polyFn`), `InP`, `InNP`,
     `InBPP`, `InE`, `InEXP`, with `inP_sub_inNP`, `inP_sub_inBPP`, `inP_sub_inE`, `inE_sub_inEXP`,
     and `inP_sub_inPPoly`.
   - Concrete non-uniform Boolean circuits (`BoolCircuit`, `HasCircuitSize`, `IsHardOnSlice`,
     `HasPolyCircuits`, `InPPoly`) with `not_hasPolyCircuits_iff`, `aeHard_implies_ioHard`, and
     `ioHard_implies_not_hasPolyCircuits`.
   - `IsTally`, `IsSparse` (`isTally_implies_isSparse`), `PolyManyOneRed` (`≤_m^p`), and
     `PolyTuringRed` (`≤_T^p`, with `polyManyOneRed_implies_polyTuringRed`).
4. **Uniformly Hard Languages, `P`-Bi-Immunity & Balcázar–Schöning Complexity Cores:**
   - Clocked `P` machine enumeration `clockedPRun` (`inP_iff_exists_clockedDesc`,
     `inP_iff_exists_clockedP`), clocked `BPP` enumeration `clockedBPPRun`, and generic
     `UniformlyHardFor` / `InfUniformlyHardFor`.
   - Recursive and polynomial-time uniform hardness (`IsRecUniformlyHard`, `IsPUniformlyHard`,
     `IsRecInfUniformlyHard`, `IsPInfUniformlyHard`).
   - `IsPImmune`, `IsPBiImmune`, and Balcázar–Schöning `P`-complexity cores (`IsPComplexityCore`),
     proving `bs85_p_bi_immune_iff_univ_complexity_core` and
     `df98_p_bi_immune_infinitely_many_errors_on_every_infinite_p_set`.
-/

set_option autoImplicit false

namespace PNP.DF98UniformHardnessAndTallyModelCore

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Tally Words & Growth Bounds -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Oracle answering membership queries on binary words. -/
abbrev Oracle := Word → Bool

/-- Identically-`false` oracle used for oracle-free computations. -/
def emptyOracle : Oracle := fun _ => false

/-- Complement of a binary language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complement recovers the original language. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Boolean interpretation of a binary word: `true` iff the leading bit is `true`. -/
def headBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Evaluating `headBool` on `[b]` returns `b`. -/
@[simp] theorem headBool_singleton (b : Bool) : headBool [b] = b := by cases b <;> rfl

/-- Evaluating `headBool` on `[]` returns `false`. -/
@[simp] theorem headBool_nil : headBool [] = false := rfl

/-- Pure tally word `1^n` consisting of `n` `true` bits. -/
def tallyWord (n : Nat) : Word := List.replicate n true

/-- Length of `tallyWord n` is `n`. -/
@[simp] theorem tallyWord_length (n : Nat) : (tallyWord n).length = n := by simp [tallyWord]

/-- Boolean predicate testing whether every bit of `w` is `true`. -/
def isTallyWord : Word → Bool
  | [] => true
  | b :: bs => b && isTallyWord bs

/-- `isTallyWord w = true` iff every bit of `w` equals `true`. -/
theorem isTallyWord_iff (w : Word) : isTallyWord w = true ↔ ∀ b ∈ w, b = true := by
  induction w with
  | nil => simp [isTallyWord]
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [isTallyWord, Bool.false_and, Bool.false_eq_true, false_iff]
          intro hall; exact Bool.false_ne_true (hall false List.mem_cons_self)
      | true =>
          simp only [isTallyWord, Bool.true_and, ih, List.mem_cons]
          exact ⟨fun h x hx => hx.elim id (h x), fun h x hx => h x (Or.inr hx)⟩

/-- Every `tallyWord n` satisfies `isTallyWord`. -/
@[simp] theorem isTallyWord_tallyWord (n : Nat) : isTallyWord (tallyWord n) = true :=
  (isTallyWord_iff _).mpr fun _ hb => List.eq_of_mem_replicate hb

/-- Any word passing `isTallyWord` equals `tallyWord w.length`. -/
theorem eq_tallyWord_of_isTallyWord {w : Word} (h : isTallyWord w = true) :
    w = tallyWord w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => simp [isTallyWord] at h
      | true =>
          simp only [isTallyWord, Bool.true_and] at h
          simp only [List.length_cons, tallyWord, List.replicate_succ]
          exact congrArg (true :: ·) (ih h)

/-- Self-delimiting unary prefix: `n` `true` bits terminated by one `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parse a leading `unary n` prefix, returning `(n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate n true ++ [false] ++ rest = unary n ++ rest from rfl, ih]; rfl

/-- Any word parsed by `parseUnary` equals `unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false => simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; simp [unary]
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by simp [pairWord]; omega

/-- Inverse of `pairWord`, returning `none` on malformed encodings. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Round-trip law: `unpairWord (pairWord x y) = some (x, y)`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord; rw [List.append_assoc, parseUnary_append]; simp

/-- Soundness of `unpairWord`: validly unpaired words have canonical form `pairWord x y`. -/
theorem unpairWord_sound {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    xs = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary xs with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨n, rest⟩; simp only [hp] at h
      split_ifs at h with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have htake : (rest.take n).length = n := by simp [Nat.min_eq_left hle]
      rw [parseUnary_sound hp, pairWord, htake, List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  simpa using congrArg unpairWord h

/-- First projection of a self-delimiting pair (defaulting to `[]` if malformed). -/
def fstWord (xs : Word) : Word :=
  match unpairWord xs with | none => [] | some p => p.1

/-- Second projection of a self-delimiting pair (defaulting to `[]` if malformed). -/
def sndWord (xs : Word) : Word :=
  match unpairWord xs with | none => [] | some p => p.2

/-- First projection on `pairWord x y`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by simp [fstWord]

/-- Second projection on `pairWord x y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by simp [sndWord]

/-- `fstWord` never increases word length. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord
  cases hu : unpairWord xs with
  | none => simp
  | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- `sndWord` never increases word length. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord
  cases hu : unpairWord xs with
  | none => simp
  | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- Enumerate all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- Exact membership characterization of `wordsOfLen n`. -/
theorem mem_wordsOfLen {n : Nat} {w : Word} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordsOfLen]
  | succ n ih =>
      cases w with
      | nil => simp [wordsOfLen]
      | cons b bs => cases b <;> simp [wordsOfLen, ih]

/-- Cardinality of `wordsOfLen n` is `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordsOfLen, ih, Nat.pow_succ]; omega

/-- `wordsOfLen n` contains no duplicates. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      rw [wordsOfLen, List.nodup_append]
      refine ⟨List.pairwise_map.mpr (ih.imp fun hne h => hne (List.cons.inj h).2),
        List.pairwise_map.mpr (ih.imp fun hne h => hne (List.cons.inj h).2), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      cases hxy

/-- Bijective base-2 (dyadic) index of a binary word, ordered monotonically by length. -/
def dyadicIdx : Word → Nat
  | [] => 0
  | b :: bs => 2 * dyadicIdx bs + (if b then 2 else 1)

/-- Inverse of `dyadicIdx`, recovering the unique binary word with dyadic index `n`. -/
def ofDyadicIdx : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: ofDyadicIdx (n / 2)
termination_by n => n

/-- Round-trip law: `ofDyadicIdx (dyadicIdx w) = w`. -/
@[simp] theorem ofDyadicIdx_dyadicIdx (w : Word) : ofDyadicIdx (dyadicIdx w) = w := by
  induction w with
  | nil => simp [dyadicIdx, ofDyadicIdx]
  | cons b bs ih =>
      cases b with
      | false =>
          have h1 : dyadicIdx (false :: bs) = (2 * dyadicIdx bs) + 1 := rfl
          rw [h1, ofDyadicIdx]
          have hmod : (2 * dyadicIdx bs) % 2 = 0 := by omega
          have hdiv : (2 * dyadicIdx bs) / 2 = dyadicIdx bs := by omega
          simp [hmod, hdiv, ih]
      | true =>
          have h1 : dyadicIdx (true :: bs) = (2 * dyadicIdx bs + 1) + 1 := by simp [dyadicIdx]
          rw [h1, ofDyadicIdx]
          have hmod : (2 * dyadicIdx bs + 1) % 2 = 1 := by omega
          have hdiv : (2 * dyadicIdx bs + 1) / 2 = dyadicIdx bs := by omega
          simp [hmod, hdiv, ih]

/-- Round-trip law: `dyadicIdx (ofDyadicIdx n) = n`. -/
@[simp] theorem dyadicIdx_ofDyadicIdx (n : Nat) : dyadicIdx (ofDyadicIdx n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [ofDyadicIdx, dyadicIdx]
      | succ m =>
          rw [ofDyadicIdx, dyadicIdx, ih (m / 2) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- Injectivity of `dyadicIdx`. -/
theorem dyadicIdx_inj {w₁ w₂ : Word} (h : dyadicIdx w₁ = dyadicIdx w₂) : w₁ = w₂ := by
  simpa using congrArg ofDyadicIdx h

/-- Injectivity of `ofDyadicIdx`. -/
theorem ofDyadicIdx_inj {n₁ n₂ : Nat} (h : ofDyadicIdx n₁ = ofDyadicIdx n₂) : n₁ = n₂ := by
  simpa using congrArg dyadicIdx h

/-- Exact dyadic index range for a word of length `w.length`. -/
theorem dyadicIdx_bounds (w : Word) :
    2 ^ w.length - 1 ≤ dyadicIdx w ∧ dyadicIdx w < 2 ^ (w.length + 1) - 1 := by
  induction w with
  | nil => simp [dyadicIdx]
  | cons b bs ih =>
      rcases ih with ⟨hlo, hhi⟩
      have hp1 : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by omega)
      have hp2 : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by rw [Nat.pow_succ]; omega
      have hp3 : 2 ^ (bs.length + 2) = 2 * 2 ^ (bs.length + 1) := by rw [Nat.pow_succ]; omega
      simp only [List.length_cons, dyadicIdx]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Exact characterization of short words via dyadic indices:
`w.length ≤ m ↔ dyadicIdx w < 2 ^ (m + 1) - 1`. -/
theorem length_le_iff_dyadicIdx_lt (w : Word) (m : Nat) :
    w.length ≤ m ↔ dyadicIdx w < 2 ^ (m + 1) - 1 := by
  rcases dyadicIdx_bounds w with ⟨hlo, hhi⟩
  constructor
  · intro hle
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · intro hlt
    by_contra hgt
    have hpow : 2 ^ (m + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Word length is bounded above by dyadic index: `(ofDyadicIdx n).length ≤ n`. -/
theorem ofDyadicIdx_length_le (n : Nat) : (ofDyadicIdx n).length ≤ n := by
  have h := (dyadicIdx_bounds (ofDyadicIdx n)).1
  rw [dyadicIdx_ofDyadicIdx] at h
  have hpow : (ofDyadicIdx n).length < 2 ^ (ofDyadicIdx n).length := Nat.lt_two_pow_self
  omega

/-- Ripple-carry successor in bijective base 2. -/
def incDyadic : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: incDyadic bs

/-- `incDyadic` increments `dyadicIdx` by exactly `1`. -/
@[simp] theorem dyadicIdx_incDyadic (w : Word) : dyadicIdx (incDyadic w) = dyadicIdx w + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => simp [incDyadic, dyadicIdx]
      | true => simp [incDyadic, dyadicIdx, ih]; omega

/-- `incDyadic (ofDyadicIdx n) = ofDyadicIdx (n + 1)`. -/
@[simp] theorem incDyadic_ofDyadicIdx (n : Nat) :
    incDyadic (ofDyadicIdx n) = ofDyadicIdx (n + 1) :=
  dyadicIdx_inj (by simp)

/-- Iterating `incDyadic` `n` times from `[]` yields `ofDyadicIdx n`. -/
@[simp] theorem incDyadic_iterate_nil (n : Nat) : incDyadic^[n] [] = ofDyadicIdx n := by
  induction n with
  | zero => simp [ofDyadicIdx]
  | succ n ih => rw [Function.iterate_succ_apply', ih, incDyadic_ofDyadicIdx]

/-- `incDyadic` increases word length by at most `1`. -/
theorem incDyadic_length_le (w : Word) : (incDyadic w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [incDyadic]
  | cons b bs ih =>
      cases b with
      | false => simp [incDyadic]
      | true => simp [incDyadic]; omega

/-- Fixed-width ripple-carry increment modulo `2 ^ w.length`. -/
def incFixed : Word → Word
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: incFixed bs

/-- `incFixed` preserves word length identically. -/
@[simp] theorem incFixed_length (w : Word) : (incFixed w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [incFixed, ih]

/-- Concrete polynomial bound `m ↦ coeff * (m + 1) ^ deg + coeff`. -/
structure PolyBound where
  -- Leading multiplicative and additive constant.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a polynomial bound at input length `m`. -/
def PolyBound.eval (p : PolyBound) (m : Nat) : Nat := p.coeff * (m + 1) ^ p.deg + p.coeff

/-- Constant polynomial bound `m ↦ 2 * c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `m ↦ c * (m + 1) + c`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Pointwise upper-bound sum of two polynomial bounds. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Scale a polynomial bound by a constant factor `k`. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound := ⟨k * p.coeff, p.deg⟩

/-- Pointwise upper-bound product of two polynomial bounds. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨2 * p.coeff * q.coeff + p.coeff + q.coeff, p.deg + q.deg⟩

/-- Composition upper bound for polynomial bounds: `p.eval (q.eval m) ≤ (p.comp q).eval m`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff, p.deg * q.deg⟩

/-- `PolyBound.eval` is monotone in its argument. -/
theorem PolyBound.mono (p : PolyBound) {a b : Nat} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (by omega) p.deg)) p.coeff

/-- Every constant `c` is bounded by `(PolyBound.const c).eval m`. -/
theorem PolyBound.le_const (c m : Nat) : c ≤ (PolyBound.const c).eval m := by
  simp [PolyBound.const, PolyBound.eval]

/-- `PolyBound.add` upper-bounds the sum of two polynomial bounds. -/
theorem PolyBound.add_le (p q : PolyBound) (m : Nat) :
    p.eval m + q.eval m ≤ (p.add q).eval m := by
  unfold PolyBound.eval PolyBound.add; dsimp only
  have hm1 := Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_right (by omega : 1 ≤ m + 1) (le_max_left p.deg q.deg))
  have hm2 := Nat.mul_le_mul_left q.coeff (Nat.pow_le_pow_right (by omega : 1 ≤ m + 1) (le_max_right p.deg q.deg))
  rw [Nat.add_mul]; omega

/-- `PolyBound.scale` equals scalar multiplication of `PolyBound.eval`. -/
theorem PolyBound.scale_eval (k : Nat) (p : PolyBound) (m : Nat) :
    k * p.eval m = (p.scale k).eval m := by
  simp [PolyBound.scale, PolyBound.eval, Nat.mul_add, Nat.mul_assoc]

/-- `PolyBound.mul` upper-bounds the product of two polynomial bounds. -/
theorem PolyBound.mul_le (p q : PolyBound) (m : Nat) :
    p.eval m * q.eval m ≤ (p.mul q).eval m := by
  unfold PolyBound.eval PolyBound.mul; dsimp only
  set A := (m + 1) ^ p.deg; set B := (m + 1) ^ q.deg
  have hA : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hAB : (m + 1) ^ (p.deg + q.deg) = A * B := by simp [A, B, Nat.pow_add]
  rw [hAB]
  have h1 : A + B ≤ A * B + 1 := by nlinarith
  have h2 : (p.coeff * A + p.coeff) * (q.coeff * B + q.coeff) =
      p.coeff * q.coeff * (A * B + A + B + 1) := by ring
  rw [h2]
  have h3 : p.coeff * q.coeff * (A * B + A + B + 1) ≤ p.coeff * q.coeff * (2 * (A * B) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : p.coeff * q.coeff * (2 * (A * B) + 2) =
      2 * p.coeff * q.coeff * (A * B) + 2 * p.coeff * q.coeff := by ring
  rw [h4] at h3
  have h5 : 2 * p.coeff * q.coeff * (A * B) + 2 * p.coeff * q.coeff ≤
      (2 * p.coeff * q.coeff + p.coeff + q.coeff) * (A * B) +
        (2 * p.coeff * q.coeff + p.coeff + q.coeff) := by nlinarith
  omega

/-- `PolyBound.comp` upper-bounds composition `p.eval (q.eval m)`. -/
theorem PolyBound.comp_le (p q : PolyBound) (m : Nat) :
    p.eval (q.eval m) ≤ (p.comp q).eval m := by
  unfold PolyBound.eval PolyBound.comp; dsimp only
  have hq : q.eval m + 1 ≤ (2 * q.coeff + 1) * (m + 1) ^ q.deg := by
    unfold PolyBound.eval; have h1 : 1 ≤ (m + 1) ^ q.deg := Nat.one_le_pow _ _ (by omega); nlinarith
  have hp : (q.eval m + 1) ^ p.deg ≤ ((2 * q.coeff + 1) * (m + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hq p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg] at hp
  have hmul := Nat.mul_le_mul_left p.coeff hp; rw [← Nat.mul_assoc] at hmul
  have hpow1 : 1 ≤ (m + 1) ^ (p.deg * q.deg) := Nat.one_le_pow _ _ (by omega)
  have hadd : p.coeff ≤ p.coeff * (m + 1) ^ (p.deg * q.deg) := by nlinarith
  have hle1 : p.coeff * (2 * q.coeff + 1) ^ p.deg * (m + 1) ^ (p.deg * q.deg) + p.coeff ≤
      (p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff) * (m + 1) ^ (p.deg * q.deg) := by
    rw [Nat.add_mul]; omega
  have hmul' : p.coeff * (q.coeff * (m + 1) ^ q.deg + q.coeff + 1) ^ p.deg ≤
      p.coeff * (2 * q.coeff + 1) ^ p.deg * (m + 1) ^ (p.deg * q.deg) := by
    simpa [PolyBound.eval] using hmul
  omega

/-- Elementary bound `m + 1 ≤ 2 ^ m`. -/
theorem add_one_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with | zero => simp | succ m ih => rw [Nat.pow_succ]; omega

/-- Elementary bound `(m + 1) ^ k ≤ 2 ^ (k * m)`. -/
theorem pow_le_two_pow_mul (k m : Nat) : (m + 1) ^ k ≤ 2 ^ (k * m) := by
  calc (m + 1) ^ k ≤ (2 ^ m) ^ k := Nat.pow_le_pow_left (add_one_le_two_pow m) k
    _ = 2 ^ (m * k) := (Nat.pow_mul 2 m k).symm
    _ = 2 ^ (k * m) := by rw [Nat.mul_comm]

/-- Single-parameter canonical polynomial clock `clockP k m := (m + 1) ^ k + k`. -/
def clockP (k m : Nat) : Nat := (m + 1) ^ k + k

/-- Every `PolyBound` is dominated everywhere by a single-parameter clock `clockP k`. -/
theorem PolyBound.le_clockP (p : PolyBound) :
    ∃ k : Nat, ∀ m : Nat, p.eval m ≤ clockP k m := by
  refine ⟨2 * p.coeff + p.deg + 1, fun m => ?_⟩
  unfold PolyBound.eval clockP
  cases m with
  | zero => simp only [Nat.zero_add, one_pow, Nat.mul_one]; omega
  | succ m' =>
      have hge2 : 2 ≤ m' + 2 := by omega
      have hc : p.coeff ≤ (m' + 2) ^ p.coeff :=
        le_trans (le_trans (Nat.le_succ _) (add_one_le_two_pow p.coeff))
          (Nat.pow_le_pow_left hge2 p.coeff)
      have hterm1 : p.coeff * (m' + 2) ^ p.deg ≤ (m' + 2) ^ (p.coeff + p.deg) := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hc
      have hterm2 : p.coeff ≤ (m' + 2) ^ (p.coeff + p.deg) :=
        le_trans hc (Nat.pow_le_pow_right (by omega) (by omega))
      have hsum : p.coeff * (m' + 2) ^ p.deg + p.coeff ≤ 2 * (m' + 2) ^ (p.coeff + p.deg) := by omega
      have hstep : 2 * (m' + 2) ^ (p.coeff + p.deg) ≤ (m' + 2) ^ (p.coeff + p.deg + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hge2
      have hexp : (m' + 2) ^ (p.coeff + p.deg + 1) ≤ (m' + 2) ^ (2 * p.coeff + p.deg + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have htot := le_trans hsum (le_trans hstep hexp)
      change p.coeff * (m' + 2) ^ p.deg + p.coeff ≤
        (m' + 2) ^ (2 * p.coeff + p.deg + 1) + (2 * p.coeff + p.deg + 1)
      omega

/-- Every `PolyBound` is bounded by `2 ^ (c * (m + 1) + c)` for a fixed constant `c`. -/
theorem PolyBound.le_exp (p : PolyBound) :
    ∃ c : Nat, ∀ m : Nat, p.eval m ≤ 2 ^ (c * (m + 1) + c) := by
  refine ⟨p.coeff + p.deg + 2, fun m => ?_⟩
  unfold PolyBound.eval
  have h1 : p.coeff ≤ 2 ^ p.coeff := le_trans (Nat.le_succ _) (add_one_le_two_pow p.coeff)
  have h2 : (m + 1) ^ p.deg ≤ 2 ^ (p.deg * m) := pow_le_two_pow_mul p.deg m
  have h3 : p.coeff * (m + 1) ^ p.deg ≤ 2 ^ p.coeff * 2 ^ (p.deg * m) := Nat.mul_le_mul h1 h2
  rw [← Nat.pow_add] at h3
  have hexp1 : p.coeff + p.deg * m + 1 ≤ (p.coeff + p.deg + 2) * (m + 1) + (p.coeff + p.deg + 2) := by
    nlinarith
  have h4 : 2 ^ (p.coeff + p.deg * m) + 2 ^ (p.coeff + p.deg * m) = 2 ^ (p.coeff + p.deg * m + 1) := by
    rw [Nat.pow_succ]; omega
  have h5 : p.coeff ≤ 2 ^ (p.coeff + p.deg * m) :=
    le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  calc p.coeff * (m + 1) ^ p.deg + p.coeff
      ≤ 2 ^ (p.coeff + p.deg * m) + 2 ^ (p.coeff + p.deg * m) := Nat.add_le_add h3 h5
    _ = 2 ^ (p.coeff + p.deg * m + 1) := h4
    _ ≤ 2 ^ ((p.coeff + p.deg + 2) * (m + 1) + (p.coeff + p.deg + 2)) :=
        Nat.pow_le_pow_right (by omega) hexp1

private theorem two_pow_dominates_pow (d : Nat) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → (m + 1) ^ d ≤ 2 ^ (m / 2) := by
  cases d with
  | zero => exact ⟨0, fun _ _ => Nat.one_le_pow _ _ (by omega)⟩
  | succ d =>
      let K := 2 * (d + 1)
      have hlin : ∀ c : Nat, ∃ M : Nat, ∀ t : Nat, M ≤ t → c * (t + 1) ≤ 2 ^ t := by
        intro c; refine ⟨2 * c + 4, fun t ht => ?_⟩
        have hsq : ∀ u : Nat, 4 ≤ u → u * u ≤ 2 ^ u := by
          intro u hu; induction u with
          | zero => omega
          | succ u ihu =>
              by_cases h4 : u < 4
              · have hu4 : u = 3 := by omega
                subst hu4; decide
              · have ih4 := ihu (by omega); rw [Nat.pow_succ]; nlinarith
        have htsq := hsq t (by omega); nlinarith
      rcases hlin (2 * K) with ⟨M, hM⟩
      refine ⟨max (2 * K * M) (4 * K), fun m hm => ?_⟩
      let t := m / K
      have hMt : M ≤ t := by
        have h1 : 2 * K * M ≤ m := le_trans (le_max_left _ _) hm
        have hKpos : 0 < K := by dsimp [K]; omega
        exact (Nat.le_div_iff_mul_le hKpos).mpr (by nlinarith)
      have htlin : 2 * K * (t + 1) ≤ 2 ^ t := hM t hMt
      have hmle : m + 1 ≤ 2 * K * (t + 1) := by
        have hKpos : 0 < K := by dsimp [K]; omega
        have hdiv := Nat.div_add_mod m K; have hmod := Nat.mod_lt m hKpos
        have : m < K * (t + 1) := by dsimp [t]; nlinarith
        nlinarith
      have hpow : (m + 1) ^ (d + 1) ≤ (2 ^ t) ^ (d + 1) :=
        Nat.pow_le_pow_left (le_trans hmle htlin) (d + 1)
      rw [← Nat.pow_mul] at hpow
      have hexp : t * (d + 1) ≤ m / 2 := by
        have h1 : 2 * (t * (d + 1)) = K * t := by dsimp [K]; ring
        have h2 : K * t ≤ m := Nat.mul_div_le m K; omega
      exact le_trans hpow (Nat.pow_le_pow_right (by omega) hexp)

/-- Eventual exponential dominance: for every `p : PolyBound`, `p.eval m < 2 ^ m` eventually. -/
theorem exp_dominates_poly (p : PolyBound) :
    ∃ N₀ : Nat, ∀ m : Nat, N₀ ≤ m → p.eval m < 2 ^ m := by
  rcases two_pow_dominates_pow p.deg with ⟨N₁, hN₁⟩
  refine ⟨max N₁ (2 * (p.coeff + 2) + 4), fun m hm => ?_⟩
  have h1 : (m + 1) ^ p.deg ≤ 2 ^ (m / 2) := hN₁ m (le_trans (le_max_left _ _) hm)
  have h3 : 2 * p.coeff + 1 ≤ 2 ^ (m / 2) := by
    have h4 : p.coeff + 2 ≤ m / 2 := by
      have : 2 * (p.coeff + 2) + 4 ≤ m := le_trans (le_max_right _ _) hm; omega
    have hpow : 2 * p.coeff + 1 < 2 ^ (p.coeff + 2) := by
      have hlin := add_one_le_two_pow (p.coeff + 1); rw [Nat.pow_succ]; omega
    exact le_trans (Nat.le_of_lt hpow) (Nat.pow_le_pow_right (by omega) h4)
  unfold PolyBound.eval
  have hpow1 : 1 ≤ (m + 1) ^ p.deg := Nat.one_le_pow _ _ (by omega)
  have hmul : p.coeff * (m + 1) ^ p.deg + p.coeff < (2 * p.coeff + 1) * (m + 1) ^ p.deg := by nlinarith
  have hprod : (2 * p.coeff + 1) * (m + 1) ^ p.deg ≤ 2 ^ (m / 2) * 2 ^ (m / 2) :=
    Nat.mul_le_mul h3 h1
  rw [← Nat.pow_add] at hprod
  exact lt_of_lt_of_le hmul (le_trans hprod (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Eventual exponential dominance for `clockP d`. -/
theorem exp_dominates_clockP (d : Nat) :
    ∃ N₀ : Nat, ∀ m : Nat, N₀ ≤ m → clockP d m ≤ 2 ^ m := by
  rcases exp_dominates_poly ⟨d + 1, d⟩ with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun m hm => ?_⟩
  have hlt := hN₀ m hm; unfold PolyBound.eval at hlt; dsimp only at hlt; unfold clockP
  have h1 : (m + 1) ^ d ≤ (d + 1) * (m + 1) ^ d := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Explicit quadratic-length exponential dominance: whenever `2 * d^2 + 10 * d + 4 ≤ L`,
the polynomial clock `clockP d L` fits inside `2 ^ (L + 1)`. -/
theorem clockP_le_two_pow_of_quad_len (d L : Nat) (hL : 2 * d ^ 2 + 10 * d + 4 ≤ L) :
    clockP d L ≤ 2 ^ (L + 1) := by
  unfold clockP
  cases d with
  | zero => simp only [pow_zero, Nat.add_zero]; exact Nat.one_le_pow _ _ (by omega)
  | succ d' =>
      set d := d' + 1; have hdpos : 0 < d := Nat.succ_pos d'; set q := L / d
      have hq_ge : 2 * d + 10 ≤ q := (Nat.le_div_iff_mul_le hdpos).mpr (by nlinarith)
      have hL_lt : L + 1 ≤ d * (q + 1) := by
        have hdiv : d * q + L % d = L := Nat.div_add_mod L d
        have hmod : L % d < d := Nat.mod_lt L hdpos; nlinarith
      have h2_lin : ∀ h : Nat, 3 ≤ h → 2 * h + 2 ≤ 2 ^ h := by
        intro h hh; induction h with
        | zero => omega
        | succ h ih =>
            by_cases h3 : h < 3
            · have : h = 2 := by omega
              subst this; decide
            · have ih3 := ih (by omega); rw [Nat.pow_succ]; omega
      have hq_half : q + 1 ≤ 2 ^ (q - d) := by
        have hlin := h2_lin (q / 2) (by omega)
        exact le_trans (by omega : q + 1 ≤ 2 * (q / 2) + 2)
          (le_trans hlin (Nat.pow_le_pow_right (by omega) (by omega : q / 2 ≤ q - d)))
      have hd_pow : d ≤ 2 ^ d := le_trans (Nat.le_succ _) (add_one_le_two_pow d)
      have hprod : d * (q + 1) ≤ 2 ^ q := by
        have hmul := Nat.mul_le_mul hd_pow hq_half
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega : d ≤ q)] at hmul; exact hmul
      have hpow : (L + 1) ^ d ≤ 2 ^ L := by
        calc (L + 1) ^ d ≤ (2 ^ q) ^ d := Nat.pow_le_pow_left (le_trans hL_lt hprod) d
          _ = 2 ^ (q * d) := (Nat.pow_mul 2 q d).symm
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega)
              (by rw [Nat.mul_comm]; exact Nat.mul_div_le L d)
      have hd_le : d ≤ 2 ^ L := le_trans hd_pow (Nat.pow_le_pow_right (by omega) (by nlinarith))
      have hsum2 : (L + 1) ^ d + d ≤ 2 ^ L + 2 ^ L := Nat.add_le_add hpow hd_le
      have hpow2 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega

/-! ## Section 2: Concrete Clocked Syntactic Oracle Program Machine (`WordProg`) -/

/-- Unary bit-word primitives of `WordProg`. -/
inductive UnaryOp : Type where
  -- Prepend a constant bit `b`.
  | consBit (b : Bool)
  -- Extract the leading bit as a singleton word (or `[]` on empty input).
  | headBit
  -- Drop the leading bit.
  | tailW
  -- Return `[true]` iff the word is empty, else `[false]`.
  | isNil
  -- First component of a self-delimiting `pairWord`.
  | fstW
  -- Second component of a self-delimiting `pairWord`.
  | sndW
  -- Bijective base-2 ripple-carry successor.
  | incDyadic
  -- Fixed-width ripple-carry successor.
  | incFixed
  -- Boolean negation of `headBool`.
  | notBit
  deriving DecidableEq, Repr

/-- Semantics of unary primitives on binary words. -/
def evalUnaryOp : UnaryOp → Word → Word
  | .consBit b, v => b :: v
  | .headBit, [] => []
  | .headBit, b :: _ => [b]
  | .tailW, v => v.tail
  | .isNil, v => [v.isEmpty]
  | .fstW, v => fstWord v
  | .sndW, v => sndWord v
  | .incDyadic, v => incDyadic v
  | .incFixed, v => incFixed v
  | .notBit, v => [!headBool v]

/-- Explicit linear bit-scan step cost of unary primitives beyond the `1`-step dispatch charge. -/
def unaryOpCost : UnaryOp → Word → Nat
  | .consBit _, _ => 0
  | .headBit, _ => 0
  | .tailW, _ => 0
  | .isNil, _ => 0
  | .fstW, v => v.length
  | .sndW, v => v.length
  | .incDyadic, v => v.length
  | .incFixed, v => v.length
  | .notBit, _ => 0

/-- Output length bound for unary primitives. -/
theorem evalUnaryOp_length_le (op : UnaryOp) (v : Word) :
    (evalUnaryOp op v).length ≤ v.length + 1 := by
  cases op with
  | consBit _ | isNil | incFixed | notBit => simp [evalUnaryOp]
  | headBit => cases v <;> simp [evalUnaryOp]
  | tailW => cases v with
      | nil => simp [evalUnaryOp]
      | cons _ _ => simp [evalUnaryOp]; omega
  | fstW => have := fstWord_length_le v; simp [evalUnaryOp]; omega
  | sndW => have := sndWord_length_le v; simp [evalUnaryOp]; omega
  | incDyadic => exact incDyadic_length_le v

/-- Binary bit-word primitives of `WordProg`. -/
inductive BinOp : Type where
  -- Exact binary word equality test returning `[v₁ == v₂]`.
  | eqWord
  -- Word concatenation `v₁ ++ v₂`.
  | appendW
  -- Self-delimiting pairing `pairWord v₁ v₂`.
  | pairW
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂

/-- Explicit bit-write step cost of binary primitives beyond the `1`-step dispatch charge. -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqWord, v₁, v₂ => v₁.length + v₂.length
  | .appendW, v₁, v₂ => v₁.length + v₂.length
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length

/-- Output length of any binary primitive is bounded by `binOpCost op v₁ v₂ + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ + 1 := by
  cases op <;> simp [evalBinOp, binOpCost]

/-- Concrete syntactic clocked oracle word-machine program. -/
inductive WordProg : Type where
  -- De Bruijn environment variable lookup.
  | var (idx : Nat)
  -- Constant binary word literal.
  | const (w : Word)
  -- Unary bit-word operation.
  | unary (op : UnaryOp) (e : WordProg)
  -- Binary bit-word operation.
  | binary (op : BinOp) (e₁ e₂ : WordProg)
  -- Conditional branch testing `headBool` of `c`.
  | ite (c t f : WordProg)
  -- Local lexical binding pushing `v` onto index `0`.
  | letE (v body : WordProg)
  -- Bounded fold over the bits of `xs`, updating accumulator `acc` via `step` in `[b] :: acc :: env`.
  | loopBits (xs init step : WordProg)
  -- Adaptive oracle query logging `q` and returning `[O q]`.
  | oracleQuery (q : WordProg)
  -- Step-charged oracle-free clocked universal simulation: simulates `decodeProgW code` on `arg`
  -- with polynomial clock `clockP deg.length arg.length` capped at `cap.length`.
  -- Returns `[]` if `cap < budget`, `[false]` if non-oracle-free or timeout, and `true :: out`
  -- if halting within `budget` with output `out`.
  | simClocked (codeE degE argE capE : WordProg)
  deriving DecidableEq, Repr

/-- Decidable check asserting that a program contains no `oracleQuery` instructions. -/
def isOracleFree : WordProg → Bool
  | .var _ | .const _ => true
  | .unary _ e => isOracleFree e
  | .binary _ e₁ e₂ => isOracleFree e₁ && isOracleFree e₂
  | .ite c t f => isOracleFree c && isOracleFree t && isOracleFree f
  | .letE v body => isOracleFree v && isOracleFree body
  | .loopBits xs init step => isOracleFree xs && isOracleFree init && isOracleFree step
  | .oracleQuery _ => false
  | .simClocked c d a b => isOracleFree c && isOracleFree d && isOracleFree a && isOracleFree b

/-- Propositional oracle-freeness predicate. -/
def OracleFree (p : WordProg) : Prop := isOracleFree p = true

/-- Numeric tag of `UnaryOp`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0 | .consBit true => 1 | .headBit => 2 | .tailW => 3
  | .isNil => 4 | .fstW => 5 | .sndW => 6 | .incDyadic => 7 | .incFixed => 8 | .notBit => 9

/-- Left inverse of `encodeUnaryOp`. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consBit false | 1 => .consBit true | 2 => .headBit | 3 => .tailW
  | 4 => .isNil | 5 => .fstW | 6 => .sndW | 7 => .incDyadic | 8 => .incFixed | _ => .notBit

/-- Round-trip law for `UnaryOp`. -/
@[simp] theorem decodeUnaryOp_encode (op : UnaryOp) : decodeUnaryOp (encodeUnaryOp op) = op := by
  cases op with | consBit b => cases b <;> rfl | _ => rfl

/-- Numeric tag of `BinOp`. -/
def encodeBinOp : BinOp → Nat | .eqWord => 0 | .appendW => 1 | .pairW => 2

/-- Left inverse of `encodeBinOp`. -/
def decodeBinOp : Nat → BinOp | 0 => .eqWord | 1 => .appendW | _ => .pairW

/-- Round-trip law for `BinOp`. -/
@[simp] theorem decodeBinOp_encode (op : BinOp) : decodeBinOp (encodeBinOp op) = op := by
  cases op <;> rfl

/-- Linear-overhead prefix-free binary word encoding of `WordProg` ASTs. -/
def encodeProgW : WordProg → Word
  | .var idx => [false, false, false, false] ++ unary idx
  | .const w => [false, false, false, true] ++ unary w.length ++ w
  | .unary op e => [false, false, true, false] ++ unary (encodeUnaryOp op) ++ encodeProgW e
  | .binary op e₁ e₂ =>
      [false, false, true, true] ++ unary (encodeBinOp op) ++ encodeProgW e₁ ++ encodeProgW e₂
  | .ite c t f => [false, true, false, false] ++ encodeProgW c ++ encodeProgW t ++ encodeProgW f
  | .letE v body => [false, true, false, true] ++ encodeProgW v ++ encodeProgW body
  | .loopBits xs init step =>
      [false, true, true, false] ++ encodeProgW xs ++ encodeProgW init ++ encodeProgW step
  | .oracleQuery q => [false, true, true, true] ++ encodeProgW q
  | .simClocked c d a b =>
      [true, false, false, false] ++ encodeProgW c ++ encodeProgW d ++ encodeProgW a ++ encodeProgW b

/-- Every encoded program has bit length at least `4`. -/
theorem encodeProgW_length_ge_four (p : WordProg) : 4 ≤ (encodeProgW p).length := by
  cases p <;> simp [encodeProgW]

/-- Fuel-bounded prefix decoder inverting `encodeProgW`. -/
def decodeProgWAux : Nat → Word → Option (WordProg × Word)
  | 0, _ => none
  | _ + 1, false :: false :: false :: false :: rest =>
      (parseUnary rest).map fun p => (.var p.1, p.2)
  | _ + 1, false :: false :: false :: true :: rest =>
      match parseUnary rest with
      | none => none
      | some (n, r) => if n ≤ r.length then some (.const (r.take n), r.drop n) else none
  | fuel + 1, false :: false :: true :: false :: rest => do
      let (opN, r₁) ← parseUnary rest
      let (e, r₂) ← decodeProgWAux fuel r₁
      pure (.unary (decodeUnaryOp opN) e, r₂)
  | fuel + 1, false :: false :: true :: true :: rest => do
      let (opN, r₁) ← parseUnary rest
      let (e₁, r₂) ← decodeProgWAux fuel r₁
      let (e₂, r₃) ← decodeProgWAux fuel r₂
      pure (.binary (decodeBinOp opN) e₁ e₂, r₃)
  | fuel + 1, false :: true :: false :: false :: rest => do
      let (c, r₁) ← decodeProgWAux fuel rest
      let (t, r₂) ← decodeProgWAux fuel r₁
      let (f, r₃) ← decodeProgWAux fuel r₂
      pure (.ite c t f, r₃)
  | fuel + 1, false :: true :: false :: true :: rest => do
      let (v, r₁) ← decodeProgWAux fuel rest
      let (b, r₂) ← decodeProgWAux fuel r₁
      pure (.letE v b, r₂)
  | fuel + 1, false :: true :: true :: false :: rest => do
      let (xs, r₁) ← decodeProgWAux fuel rest
      let (init, r₂) ← decodeProgWAux fuel r₁
      let (step, r₃) ← decodeProgWAux fuel r₂
      pure (.loopBits xs init step, r₃)
  | fuel + 1, false :: true :: true :: true :: rest => do
      let (q, r₁) ← decodeProgWAux fuel rest
      pure (.oracleQuery q, r₁)
  | fuel + 1, true :: false :: false :: false :: rest => do
      let (c, r₁) ← decodeProgWAux fuel rest
      let (d, r₂) ← decodeProgWAux fuel r₁
      let (a, r₃) ← decodeProgWAux fuel r₂
      let (b, r₄) ← decodeProgWAux fuel r₃
      pure (.simClocked c d a b, r₄)
  | _ + 1, _ => none

private theorem decodeProgWAux_encodeProgW (p : WordProg) :
    ∀ {fuel : Nat} (rest : Word), (encodeProgW p).length ≤ fuel →
      decodeProgWAux fuel (encodeProgW p ++ rest) = some (p, rest) := by
  induction p with
  | var idx =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.var idx); omega
      | succ _ =>
          simp only [encodeProgW, List.cons_append, List.nil_append,
            decodeProgWAux, parseUnary_append, Option.map_some]
  | const w =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.const w); omega
      | succ _ =>
          simp only [encodeProgW, List.cons_append, List.nil_append, List.append_assoc,
            decodeProgWAux, parseUnary_append]; simp
  | unary op e ih =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.unary op e); omega
      | succ fuel =>
          have hfe : (encodeProgW e).length ≤ fuel := by
            simp only [encodeProgW, List.length_append, List.length_cons, List.length_nil,
              unary_length] at hf; omega
          simp only [encodeProgW, List.cons_append, List.nil_append, List.append_assoc,
            decodeProgWAux, Bind.bind, Option.bind, parseUnary_append, ih rest hfe,
            decodeUnaryOp_encode, pure]
  | binary op e₁ e₂ ih₁ ih₂ =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.binary op e₁ e₂); omega
      | succ fuel =>
          have hf1 : (encodeProgW e₁).length ≤ fuel := by
            simp only [encodeProgW, List.length_append, List.length_cons, List.length_nil,
              unary_length] at hf; omega
          have hf2 : (encodeProgW e₂).length ≤ fuel := by
            simp only [encodeProgW, List.length_append, List.length_cons, List.length_nil,
              unary_length] at hf; omega
          simp only [encodeProgW, List.cons_append, List.nil_append, List.append_assoc,
            decodeProgWAux, Bind.bind, Option.bind, parseUnary_append,
            ih₁ (encodeProgW e₂ ++ rest) hf1, ih₂ rest hf2, decodeBinOp_encode, pure]
  | ite c t f ihc iht ihf =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.ite c t f); omega
      | succ fuel =>
          simp only [encodeProgW, List.length_append, List.length_cons, List.length_nil] at hf
          simp only [encodeProgW, List.cons_append, List.nil_append, List.append_assoc,
            decodeProgWAux, Bind.bind, Option.bind,
            ihc (fuel := fuel) (encodeProgW t ++ (encodeProgW f ++ rest)) (by omega),
            iht (fuel := fuel) (encodeProgW f ++ rest) (by omega),
            ihf (fuel := fuel) rest (by omega), pure]
  | letE v body ihv ihb =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.letE v body); omega
      | succ fuel =>
          simp only [encodeProgW, List.length_append, List.length_cons, List.length_nil] at hf
          simp only [encodeProgW, List.cons_append, List.nil_append, List.append_assoc,
            decodeProgWAux, Bind.bind, Option.bind,
            ihv (fuel := fuel) (encodeProgW body ++ rest) (by omega),
            ihb (fuel := fuel) rest (by omega), pure]
  | loopBits xs init step ihx ihi ihs =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.loopBits xs init step); omega
      | succ fuel =>
          simp only [encodeProgW, List.length_append, List.length_cons, List.length_nil] at hf
          simp only [encodeProgW, List.cons_append, List.nil_append, List.append_assoc,
            decodeProgWAux, Bind.bind, Option.bind,
            ihx (fuel := fuel) (encodeProgW init ++ (encodeProgW step ++ rest)) (by omega),
            ihi (fuel := fuel) (encodeProgW step ++ rest) (by omega),
            ihs (fuel := fuel) rest (by omega), pure]
  | oracleQuery q ihq =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.oracleQuery q); omega
      | succ fuel =>
          simp only [encodeProgW, List.length_append, List.length_cons, List.length_nil] at hf
          simp only [encodeProgW, List.cons_append, List.nil_append,
            decodeProgWAux, Bind.bind, Option.bind, ihq (fuel := fuel) rest (by omega), pure]
  | simClocked c d a b ihc ihd iha ihb =>
      intro fuel rest hf; cases fuel with
      | zero => have := encodeProgW_length_ge_four (.simClocked c d a b); omega
      | succ fuel =>
          simp only [encodeProgW, List.length_append, List.length_cons, List.length_nil] at hf
          simp only [encodeProgW, List.cons_append, List.nil_append, List.append_assoc,
            decodeProgWAux, Bind.bind, Option.bind,
            ihc (fuel := fuel) (encodeProgW d ++ (encodeProgW a ++ (encodeProgW b ++ rest))) (by omega),
            ihd (fuel := fuel) (encodeProgW a ++ (encodeProgW b ++ rest)) (by omega),
            iha (fuel := fuel) (encodeProgW b ++ rest) (by omega),
            ihb (fuel := fuel) rest (by omega), pure]

/-- Total word-to-program decoder inverting `encodeProgW` (defaulting to `.const []` on junk). -/
def decodeProgW (xs : Word) : WordProg :=
  match decodeProgWAux xs.length xs with
  | some (p, []) => p
  | _ => .const []

/-- Round-trip word Gödel decoding law: `decodeProgW (encodeProgW p) = p`. -/
@[simp] theorem decodeProgW_encodeProgW (p : WordProg) : decodeProgW (encodeProgW p) = p := by
  unfold decodeProgW
  have h := decodeProgWAux_encodeProgW p [] (Nat.le_refl _)
  rw [List.append_nil] at h; rw [h]

/-- Exact linear-size prefix expansion for `encodeProgW (.letE (.const w) body)`. -/
theorem encodeProgW_letE_const (w : Word) (body : WordProg) :
    encodeProgW (.letE (.const w) body) =
      [false, true, false, true, false, false, false, true] ++
        pairWord w (encodeProgW body) := by
  simp [encodeProgW, pairWord, List.append_assoc]

/-- Maximum word length occurring in an environment list. -/
def maxEnvLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxEnvLen ws)

/-- Lookup in `env` has length at most `maxEnvLen env`. -/
theorem getD_length_le_maxEnvLen (env : List Word) (idx : Nat) :
    (env.getD idx []).length ≤ maxEnvLen env := by
  induction env generalizing idx with
  | nil => simp [maxEnvLen]
  | cons w ws ih =>
      cases idx with
      | zero => simp [maxEnvLen]
      | succ i => have := ih i; simp only [List.getD_cons_succ, maxEnvLen]; omega

mutual
/-- Fuel-indexed big-step evaluator for `WordProg`, returning `(value, stepsUsed, loggedQueries)`. -/
def evalWord (O : Oracle) (p : WordProg) (env : List Word) (fuel : Nat) :
    Option (Word × Nat × List Word) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match p with
      | .var idx => some (env.getD idx [], 1, [])
      | .const w =>
          if w.length + 1 ≤ fuel' + 1 then some (w, w.length + 1, []) else none
      | .unary op e =>
          match evalWord O e env fuel' with
          | none => none
          | some (v, s, qs) =>
              if s + unaryOpCost op v + 1 ≤ fuel' + 1 then
                some (evalUnaryOp op v, s + unaryOpCost op v + 1, qs)
              else none
      | .binary op e₁ e₂ =>
          match evalWord O e₁ env fuel' with
          | none => none
          | some (v₁, s₁, qs₁) =>
              match evalWord O e₂ env (fuel' - s₁) with
              | none => none
              | some (v₂, s₂, qs₂) =>
                  if s₁ + s₂ + binOpCost op v₁ v₂ + 1 ≤ fuel' + 1 then
                    some (evalBinOp op v₁ v₂, s₁ + s₂ + binOpCost op v₁ v₂ + 1, qs₁ ++ qs₂)
                  else none
      | .ite c t f =>
          match evalWord O c env fuel' with
          | none => none
          | some (vc, sc, qsc) =>
              match evalWord O (if headBool vc then t else f) env (fuel' - sc) with
              | none => none
              | some (vr, sr, qsr) =>
                  if sc + sr + 1 ≤ fuel' + 1 then some (vr, sc + sr + 1, qsc ++ qsr) else none
      | .letE v body =>
          match evalWord O v env fuel' with
          | none => none
          | some (vv, sv, qsv) =>
              match evalWord O body (vv :: env) (fuel' - sv) with
              | none => none
              | some (vb, sb, qsb) =>
                  if sv + sb + 1 ≤ fuel' + 1 then some (vb, sv + sb + 1, qsv ++ qsb) else none
      | .loopBits xs init step =>
          match evalWord O xs env fuel' with
          | none => none
          | some (ws, s₁, qs₁) =>
              match evalWord O init env (fuel' - s₁) with
              | none => none
              | some (acc₀, s₂, qs₂) =>
                  match evalLoop O step env ws acc₀ (fuel' - s₁ - s₂) with
                  | none => none
                  | some (accF, s₃, qs₃) =>
                      if s₁ + s₂ + s₃ + 1 ≤ fuel' + 1 then
                        some (accF, s₁ + s₂ + s₃ + 1, qs₁ ++ qs₂ ++ qs₃)
                      else none
      | .oracleQuery q =>
          match evalWord O q env fuel' with
          | none => none
          | some (vq, sq, qsq) =>
              if sq + 1 ≤ fuel' + 1 then some ([O vq], sq + 1, qsq ++ [vq]) else none
      | .simClocked codeE degE argE capE =>
          match evalWord O codeE env fuel' with
          | none => none
          | some (vc, sc, qsc) =>
              match evalWord O degE env (fuel' - sc) with
              | none => none
              | some (vd, sd, qsd) =>
                  match evalWord O argE env (fuel' - sc - sd) with
                  | none => none
                  | some (va, sa, qsa) =>
                      match evalWord O capE env (fuel' - sc - sd - sa) with
                      | none => none
                      | some (vb, sb, qsb) =>
                          let charge := vb.length + va.length + 1
                          if _ : charge ≤ fuel' - sc - sd - sa - sb then
                            if sc + sd + sa + sb + charge + 1 ≤ fuel' + 1 then
                              let bud := clockP vd.length va.length
                              let outW :=
                                if _ : bud ≤ vb.length then
                                  let prog := decodeProgW vc
                                  if isOracleFree prog then
                                    match evalWord emptyOracle prog [va] bud with
                                    | none => [false]
                                    | some (vr, _, _) => true :: vr
                                  else [false]
                                else []
                              some (outW, sc + sd + sa + sb + charge + 1,
                                qsc ++ qsd ++ qsa ++ qsb)
                            else none
                          else none
termination_by 2 * fuel
decreasing_by all_goals omega

/-- Auxiliary bit-fold evaluator for `WordProg.loopBits`. -/
def evalLoop (O : Oracle) (step : WordProg) (env : List Word)
    (ws : List Bool) (acc : Word) (rem : Nat) : Option (Word × Nat × List Word) :=
  match ws with
  | [] => some (acc, 0, [])
  | b :: bs =>
      match evalWord O step ([b] :: acc :: env) rem with
      | none => none
      | some (acc', st, qs') =>
          if 1 ≤ st ∧ st ≤ rem then
            match evalLoop O step env bs acc' (rem - st) with
            | none => none
            | some (accF, sRest, qsRest) =>
                if st + sRest ≤ rem then some (accF, st + sRest, qs' ++ qsRest) else none
          else none
termination_by 2 * rem + 1
decreasing_by all_goals omega
end

/-- Combined step bounds, output-length bounds, and oracle-freeness invariants for `evalWord` and
`evalLoop`. -/
theorem evalWord_evalLoop_invariants :
    ∀ k : Nat,
      (∀ O p env fuel v s qs, 2 * fuel ≤ k →
        evalWord O p env fuel = some (v, s, qs) →
        (1 ≤ s ∧ s ≤ fuel) ∧ v.length ≤ maxEnvLen env + s ∧
        (∀ O₂, OracleFree p → qs = [] ∧ evalWord O₂ p env fuel = some (v, s, []))) ∧
      (∀ O step env ws acc rem v s qs, 2 * rem + 1 ≤ k →
        evalLoop O step env ws acc rem = some (v, s, qs) →
        s ≤ rem ∧ v.length ≤ max (maxEnvLen env) (max acc.length 1) + s ∧
        (∀ O₂, OracleFree step → qs = [] ∧ evalLoop O₂ step env ws acc rem = some (v, s, []))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have ihW := fun a (ha : 2 * a < k) => (ih (2 * a) ha).1
      have ihL := fun a (ha : 2 * a + 1 < k) => (ih (2 * a + 1) ha).2
      constructor
      · intro O p env fuel v s qs hk hev
        cases fuel with
        | zero => simp [evalWord] at hev
        | succ f =>
            cases p with
            | var idx =>
                simp only [evalWord, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have := getD_length_le_maxEnvLen env idx
                exact ⟨⟨by omega, by omega⟩, by omega, fun _ _ => ⟨rfl, by simp [evalWord]⟩⟩
            | const w =>
                simp only [evalWord] at hev; split_ifs at hev with h1
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨⟨by omega, h1⟩, by omega, fun _ _ => ⟨rfl, by simp [evalWord, h1]⟩⟩
            | unary op e =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O e env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev; split_ifs at hev with hle
                  simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  obtain ⟨_, hl1, hof1⟩ := ihW f (by omega) O e env f v1 s1 qs1 (le_refl _) h1
                  have hl2 := evalUnaryOp_length_le op v1
                  refine ⟨⟨by omega, hle⟩, by omega, fun O₂ hof => ?_⟩
                  obtain ⟨rfl, h1'⟩ := hof1 O₂ hof
                  exact ⟨rfl, by simp [evalWord, h1', hle]⟩
            | binary op e₁ e₂ =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O e₁ env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O e₂ env (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨_, _, hof1⟩ := ihW f (by omega) O e₁ env f v1 s1 qs1 (le_refl _) h1
                    obtain ⟨_, _, hof2⟩ := ihW (f - s1) (by omega) O e₂ env (f - s1) v2 s2 qs2 (le_refl _) h2
                    have hl := evalBinOp_length_le op v1 v2
                    refine ⟨⟨by omega, hle⟩, by omega, fun O₂ hof => ?_⟩
                    simp only [OracleFree, isOracleFree, Bool.and_eq_true] at hof
                    obtain ⟨rfl, h1'⟩ := hof1 O₂ hof.1; obtain ⟨rfl, h2'⟩ := hof2 O₂ hof.2
                    exact ⟨rfl, by simp [evalWord, h1', h2', hle]⟩
            | ite c t fE =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O c env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O (if headBool v1 then t else fE) env (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨_, _, hof1⟩ := ihW f (by omega) O c env f v1 s1 qs1 (le_refl _) h1
                    obtain ⟨_, hl2, hof2⟩ := ihW (f - s1) (by omega) O _ env (f - s1) v2 s2 qs2 (le_refl _) h2
                    refine ⟨⟨by omega, hle⟩, by omega, fun O₂ hof => ?_⟩
                    simp only [OracleFree, isOracleFree, Bool.and_eq_true] at hof
                    have hbr : OracleFree (if headBool v1 then t else fE) := by
                      cases headBool v1 <;> [exact hof.2; exact hof.1.2]
                    obtain ⟨rfl, h1'⟩ := hof1 O₂ hof.1.1; obtain ⟨rfl, h2'⟩ := hof2 O₂ hbr
                    exact ⟨rfl, by simp [evalWord, h1', h2', hle]⟩
            | letE vE bE =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O vE env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O bE (v1 :: env) (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨_, hl1, hof1⟩ := ihW f (by omega) O vE env f v1 s1 qs1 (le_refl _) h1
                    obtain ⟨_, hl2, hof2⟩ := ihW (f - s1) (by omega) O bE (v1 :: env) (f - s1) v2 s2 qs2 (le_refl _) h2
                    simp only [maxEnvLen] at hl2
                    refine ⟨⟨by omega, hle⟩, by omega, fun O₂ hof => ?_⟩
                    simp only [OracleFree, isOracleFree, Bool.and_eq_true] at hof
                    obtain ⟨rfl, h1'⟩ := hof1 O₂ hof.1; obtain ⟨rfl, h2'⟩ := hof2 O₂ hof.2
                    exact ⟨rfl, by simp [evalWord, h1', h2', hle]⟩
            | loopBits xs init step =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O xs env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O init env (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev
                    obtain ⟨hs1, _, hof1⟩ := ihW f (by omega) O xs env f v1 s1 qs1 (le_refl _) h1
                    obtain ⟨hs2, hl2, hof2⟩ := ihW (f - s1) (by omega) O init env (f - s1) v2 s2 qs2 (le_refl _) h2
                    rcases h3 : evalLoop O step env v1 v2 (f - s1 - s2) with _ | ⟨v3, s3, qs3⟩
                    · rw [h3] at hev; cases hev
                    · rw [h3] at hev; dsimp only at hev; split_ifs at hev with hle
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      obtain ⟨_, hl3, hof3⟩ := ihL (f - s1 - s2) (by omega) O step env v1 v2
                        (f - s1 - s2) v3 s3 qs3 (le_refl _) h3
                      refine ⟨⟨by omega, hle⟩, by omega, fun O₂ hof => ?_⟩
                      simp only [OracleFree, isOracleFree, Bool.and_eq_true] at hof
                      obtain ⟨rfl, h1'⟩ := hof1 O₂ hof.1.1; obtain ⟨rfl, h2'⟩ := hof2 O₂ hof.1.2
                      obtain ⟨rfl, h3'⟩ := hof3 O₂ hof.2
                      exact ⟨rfl, by simp [evalWord, h1', h2', h3', hle]⟩
            | oracleQuery q =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O q env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev; split_ifs at hev with hle
                  simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  exact ⟨⟨by omega, hle⟩, by simp; omega, fun _ hof => by simp [OracleFree, isOracleFree] at hof⟩
            | simClocked cE dE aE bE =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O cE env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O dE env (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev
                    rcases h3 : evalWord O aE env (f - s1 - s2) with _ | ⟨v3, s3, qs3⟩
                    · rw [h3] at hev; cases hev
                    · rw [h3] at hev; dsimp only at hev
                      rcases h4 : evalWord O bE env (f - s1 - s2 - s3) with _ | ⟨v4, s4, qs4⟩
                      · rw [h4] at hev; cases hev
                      · rw [h4] at hev; dsimp only at hev
                        by_cases hch : v4.length + v3.length + 1 ≤ f - s1 - s2 - s3 - s4
                        · simp only [hch, ↓reduceDIte] at hev
                          by_cases hle : s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) + 1 ≤ f + 1
                          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, rfl⟩
                            obtain ⟨_, _, hof1⟩ := ihW f (by omega) O cE env f v1 s1 qs1 (le_refl _) h1
                            obtain ⟨_, _, hof2⟩ := ihW (f - s1) (by omega) O dE env (f - s1) v2 s2 qs2 (le_refl _) h2
                            obtain ⟨_, _, hof3⟩ := ihW (f - s1 - s2) (by omega) O aE env (f - s1 - s2)
                              v3 s3 qs3 (le_refl _) h3
                            obtain ⟨_, _, hof4⟩ := ihW (f - s1 - s2 - s3) (by omega) O bE env
                              (f - s1 - s2 - s3) v4 s4 qs4 (le_refl _) h4
                            have hlenOut : (if hbud : clockP v2.length v3.length ≤ v4.length then
                                if isOracleFree (decodeProgW v1) then
                                  match evalWord emptyOracle (decodeProgW v1) [v3]
                                      (clockP v2.length v3.length) with
                                  | none => [false]
                                  | some (vr, _, _) => true :: vr
                                else [false]
                              else []).length ≤ maxEnvLen env +
                                (s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) + 1) := by
                              by_cases hbud : clockP v2.length v3.length ≤ v4.length
                              · simp only [hbud, ↓reduceDIte]
                                by_cases hofp : isOracleFree (decodeProgW v1) = true
                                · simp only [hofp, ↓reduceIte]
                                  cases hsim : evalWord emptyOracle (decodeProgW v1) [v3]
                                      (clockP v2.length v3.length) with
                                  | none => simp; omega
                                  | some rr =>
                                      rcases rr with ⟨vr, sr, qsr⟩
                                      obtain ⟨hsr, hlr, _⟩ := ihW (clockP v2.length v3.length)
                                        (by omega) emptyOracle (decodeProgW v1) [v3]
                                        (clockP v2.length v3.length) vr sr qsr (le_refl _) hsim
                                      simp only [maxEnvLen, List.length_cons] at hlr ⊢; omega
                                · simp only [hofp, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
                                  omega
                              · simp only [hbud, ↓reduceDIte, List.length_nil]; omega
                            refine ⟨⟨by omega, hle⟩, hlenOut, fun O₂ hof => ?_⟩
                            simp only [OracleFree, isOracleFree, Bool.and_eq_true] at hof
                            obtain ⟨rfl, h1'⟩ := hof1 O₂ hof.1.1.1; obtain ⟨rfl, h2'⟩ := hof2 O₂ hof.1.1.2
                            obtain ⟨rfl, h3'⟩ := hof3 O₂ hof.1.2; obtain ⟨rfl, h4'⟩ := hof4 O₂ hof.2
                            exact ⟨rfl, by simp [evalWord, h1', h2', h3', h4', hch, hle]⟩
                          · simp only [hle, ↓reduceIte] at hev; cases hev
                        · simp only [hch, ↓reduceDIte] at hev; cases hev
      · intro O step env ws acc rem v s qs hk hev
        cases ws with
        | nil =>
            simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            exact ⟨by omega, by omega, fun _ _ => ⟨rfl, by simp [evalLoop]⟩⟩
        | cons b bs =>
            simp only [evalLoop] at hev
            rcases h1 : evalWord O step ([b] :: acc :: env) rem with _ | ⟨v1, s1, qs1⟩
            · rw [h1] at hev; cases hev
            · rw [h1] at hev; dsimp only at hev; split_ifs at hev with hst
              rcases h2 : evalLoop O step env bs v1 (rem - s1) with _ | ⟨v2, s2, qs2⟩
              · rw [h2] at hev; cases hev
              · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hsum
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hl1, hof1⟩ := ihW rem (by omega) O step ([b] :: acc :: env) rem
                  v1 s1 qs1 (le_refl _) h1
                obtain ⟨_, hl2, hof2⟩ := ihL (rem - s1) (by omega) O step env bs v1
                  (rem - s1) v2 s2 qs2 (le_refl _) h2
                simp only [maxEnvLen, List.length_cons, List.length_nil] at hl1
                refine ⟨hsum, by omega, fun O₂ hof => ?_⟩
                obtain ⟨rfl, h1'⟩ := hof1 O₂ hof; obtain ⟨rfl, h2'⟩ := hof2 O₂ hof
                exact ⟨rfl, by simp [evalLoop, h1', hst, h2', hsum]⟩

/-- Every halting `evalWord` run uses between `1` and `fuel` steps. -/
theorem evalWord_steps_bounds {O p env fuel v s qs}
    (h : evalWord O p env fuel = some (v, s, qs)) : 1 ≤ s ∧ s ≤ fuel :=
  ((evalWord_evalLoop_invariants (2 * fuel)).1 O p env fuel v s qs (le_refl _) h).1

/-- Output length bound: `v.length ≤ maxEnvLen env + s`. -/
theorem evalWord_output_length_le {O p env fuel v s qs}
    (h : evalWord O p env fuel = some (v, s, qs)) : v.length ≤ maxEnvLen env + s :=
  ((evalWord_evalLoop_invariants (2 * fuel)).1 O p env fuel v s qs (le_refl _) h).2.1

/-- Oracle-extensionality for `OracleFree` programs. -/
theorem evalWord_oracleFree_ext {O₁ O₂ p env fuel v s qs} (hof : OracleFree p)
    (h : evalWord O₁ p env fuel = some (v, s, qs)) :
    qs = [] ∧ evalWord O₂ p env fuel = some (v, s, []) :=
  ((evalWord_evalLoop_invariants (2 * fuel)).1 O₁ p env fuel v s qs (le_refl _) h).2.2 O₂ hof

/-- Fuel monotonicity for `evalWord` and `evalLoop`. -/
theorem evalWord_evalLoop_mono :
    ∀ k : Nat,
      (∀ O p env fuel₁ fuel₂ v s qs, 2 * fuel₁ ≤ k → fuel₁ ≤ fuel₂ →
        evalWord O p env fuel₁ = some (v, s, qs) → evalWord O p env fuel₂ = some (v, s, qs)) ∧
      (∀ O step env ws acc rem₁ rem₂ v s qs, 2 * rem₁ + 1 ≤ k → rem₁ ≤ rem₂ →
        evalLoop O step env ws acc rem₁ = some (v, s, qs) →
        evalLoop O step env ws acc rem₂ = some (v, s, qs)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have ihmW := fun a (ha : 2 * a < k) => (ih (2 * a) ha).1
      have ihmL := fun a (ha : 2 * a + 1 < k) => (ih (2 * a + 1) ha).2
      constructor
      · intro O p env fuel₁ fuel₂ v s qs hk hle hev
        cases fuel₁ with
        | zero => simp [evalWord] at hev
        | succ f₁ =>
            cases fuel₂ with
            | zero => omega
            | succ f₂ =>
                have hf : f₁ ≤ f₂ := by omega
                cases p with
                | var _ => simpa [evalWord] using hev
                | const w =>
                    simp only [evalWord] at hev ⊢; split_ifs at hev with h1
                    simpa [show w.length + 1 ≤ f₂ + 1 by omega] using hev
                | unary op e =>
                    simp only [evalWord] at hev ⊢
                    rcases h1 : evalWord O e env f₁ with _ | ⟨v1, s1, qs1⟩
                    · rw [h1] at hev; cases hev
                    · rw [h1] at hev; dsimp only at hev
                      rw [ihmW f₁ (by omega) O e env f₁ f₂ v1 s1 qs1 (le_refl _) hf h1]; dsimp only
                      split_ifs at hev with h2
                      simpa [show s1 + unaryOpCost op v1 + 1 ≤ f₂ + 1 by omega] using hev
                | binary op e₁ e₂ =>
                    simp only [evalWord] at hev ⊢
                    rcases h1 : evalWord O e₁ env f₁ with _ | ⟨v1, s1, qs1⟩
                    · rw [h1] at hev; cases hev
                    · rw [h1] at hev; dsimp only at hev
                      rw [ihmW f₁ (by omega) O e₁ env f₁ f₂ v1 s1 qs1 (le_refl _) hf h1]; dsimp only
                      rcases h2 : evalWord O e₂ env (f₁ - s1) with _ | ⟨v2, s2, qs2⟩
                      · rw [h2] at hev; cases hev
                      · rw [h2] at hev; dsimp only at hev
                        rw [ihmW (f₁ - s1) (by omega) O e₂ env (f₁ - s1) (f₂ - s1) v2 s2 qs2
                          (le_refl _) (by omega) h2]; dsimp only
                        split_ifs at hev with h3
                        simpa [show s1 + s2 + binOpCost op v1 v2 + 1 ≤ f₂ + 1 by omega] using hev
                | ite c t fE =>
                    simp only [evalWord] at hev ⊢
                    rcases h1 : evalWord O c env f₁ with _ | ⟨v1, s1, qs1⟩
                    · rw [h1] at hev; cases hev
                    · rw [h1] at hev; dsimp only at hev
                      rw [ihmW f₁ (by omega) O c env f₁ f₂ v1 s1 qs1 (le_refl _) hf h1]; dsimp only
                      rcases h2 : evalWord O (if headBool v1 then t else fE) env (f₁ - s1) with
                        _ | ⟨v2, s2, qs2⟩
                      · rw [h2] at hev; cases hev
                      · rw [h2] at hev; dsimp only at hev
                        rw [ihmW (f₁ - s1) (by omega) O _ env (f₁ - s1) (f₂ - s1) v2 s2 qs2
                          (le_refl _) (by omega) h2]; dsimp only
                        split_ifs at hev with h3
                        simpa [show s1 + s2 + 1 ≤ f₂ + 1 by omega] using hev
                | letE vE bE =>
                    simp only [evalWord] at hev ⊢
                    rcases h1 : evalWord O vE env f₁ with _ | ⟨v1, s1, qs1⟩
                    · rw [h1] at hev; cases hev
                    · rw [h1] at hev; dsimp only at hev
                      rw [ihmW f₁ (by omega) O vE env f₁ f₂ v1 s1 qs1 (le_refl _) hf h1]; dsimp only
                      rcases h2 : evalWord O bE (v1 :: env) (f₁ - s1) with _ | ⟨v2, s2, qs2⟩
                      · rw [h2] at hev; cases hev
                      · rw [h2] at hev; dsimp only at hev
                        rw [ihmW (f₁ - s1) (by omega) O bE (v1 :: env) (f₁ - s1) (f₂ - s1) v2 s2 qs2
                          (le_refl _) (by omega) h2]; dsimp only
                        split_ifs at hev with h3
                        simpa [show s1 + s2 + 1 ≤ f₂ + 1 by omega] using hev
                | loopBits xs init step =>
                    simp only [evalWord] at hev ⊢
                    rcases h1 : evalWord O xs env f₁ with _ | ⟨v1, s1, qs1⟩
                    · rw [h1] at hev; cases hev
                    · rw [h1] at hev; dsimp only at hev
                      rw [ihmW f₁ (by omega) O xs env f₁ f₂ v1 s1 qs1 (le_refl _) hf h1]; dsimp only
                      rcases h2 : evalWord O init env (f₁ - s1) with _ | ⟨v2, s2, qs2⟩
                      · rw [h2] at hev; cases hev
                      · rw [h2] at hev; dsimp only at hev
                        rw [ihmW (f₁ - s1) (by omega) O init env (f₁ - s1) (f₂ - s1) v2 s2 qs2
                          (le_refl _) (by omega) h2]; dsimp only
                        have hs1 := evalWord_steps_bounds h1; have hs2 := evalWord_steps_bounds h2
                        rcases h3 : evalLoop O step env v1 v2 (f₁ - s1 - s2) with _ | ⟨v3, s3, qs3⟩
                        · rw [h3] at hev; cases hev
                        · rw [h3] at hev; dsimp only at hev
                          rw [ihmL (f₁ - s1 - s2) (by omega) O step env v1 v2 (f₁ - s1 - s2)
                            (f₂ - s1 - s2) v3 s3 qs3 (le_refl _) (by omega) h3]; dsimp only
                          split_ifs at hev with h4
                          simpa [show s1 + s2 + s3 + 1 ≤ f₂ + 1 by omega] using hev
                | oracleQuery q =>
                    simp only [evalWord] at hev ⊢
                    rcases h1 : evalWord O q env f₁ with _ | ⟨v1, s1, qs1⟩
                    · rw [h1] at hev; cases hev
                    · rw [h1] at hev; dsimp only at hev
                      rw [ihmW f₁ (by omega) O q env f₁ f₂ v1 s1 qs1 (le_refl _) hf h1]; dsimp only
                      split_ifs at hev with h2
                      simpa [show s1 + 1 ≤ f₂ + 1 by omega] using hev
                | simClocked cE dE aE bE =>
                    simp only [evalWord] at hev ⊢
                    rcases h1 : evalWord O cE env f₁ with _ | ⟨v1, s1, qs1⟩
                    · rw [h1] at hev; cases hev
                    · rw [h1] at hev; dsimp only at hev
                      rw [ihmW f₁ (by omega) O cE env f₁ f₂ v1 s1 qs1 (le_refl _) hf h1]; dsimp only
                      rcases h2 : evalWord O dE env (f₁ - s1) with _ | ⟨v2, s2, qs2⟩
                      · rw [h2] at hev; cases hev
                      · rw [h2] at hev; dsimp only at hev
                        rw [ihmW (f₁ - s1) (by omega) O dE env (f₁ - s1) (f₂ - s1) v2 s2 qs2
                          (le_refl _) (by omega) h2]; dsimp only
                        rcases h3 : evalWord O aE env (f₁ - s1 - s2) with _ | ⟨v3, s3, qs3⟩
                        · rw [h3] at hev; cases hev
                        · rw [h3] at hev; dsimp only at hev
                          rw [ihmW (f₁ - s1 - s2) (by omega) O aE env (f₁ - s1 - s2) (f₂ - s1 - s2)
                            v3 s3 qs3 (le_refl _) (by omega) h3]; dsimp only
                          rcases h4 : evalWord O bE env (f₁ - s1 - s2 - s3) with _ | ⟨v4, s4, qs4⟩
                          · rw [h4] at hev; cases hev
                          · rw [h4] at hev; dsimp only at hev
                            rw [ihmW (f₁ - s1 - s2 - s3) (by omega) O bE env (f₁ - s1 - s2 - s3)
                              (f₂ - s1 - s2 - s3) v4 s4 qs4 (le_refl _) (by omega) h4]; dsimp only
                            by_cases hch : v4.length + v3.length + 1 ≤ f₁ - s1 - s2 - s3 - s4
                            · simp only [hch, ↓reduceDIte] at hev
                              by_cases hle2 : s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) + 1 ≤ f₁ + 1
                              · simp only [hle2, ↓reduceIte] at hev
                                have hch' : v4.length + v3.length + 1 ≤ f₂ - s1 - s2 - s3 - s4 := by omega
                                have hle2' : s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) + 1 ≤ f₂ + 1 := by
                                  omega
                                simp only [hch', ↓reduceDIte, hle2', ↓reduceIte]; exact hev
                              · simp only [hle2, ↓reduceIte] at hev; cases hev
                            · simp only [hch, ↓reduceDIte] at hev; cases hev
      · intro O step env ws acc rem₁ rem₂ v s qs hk hle hev
        cases ws with
        | nil => simpa [evalLoop] using hev
        | cons b bs =>
            simp only [evalLoop] at hev ⊢
            rcases h1 : evalWord O step ([b] :: acc :: env) rem₁ with _ | ⟨v1, s1, qs1⟩
            · rw [h1] at hev; cases hev
            · rw [h1] at hev; dsimp only at hev
              rw [ihmW rem₁ (by omega) O step ([b] :: acc :: env) rem₁ rem₂ v1 s1 qs1 (le_refl _) hle h1]
              dsimp only; split_ifs at hev with hst
              have hst' : 1 ≤ s1 ∧ s1 ≤ rem₂ := by omega
              simp only [hst']
              rcases h2 : evalLoop O step env bs v1 (rem₁ - s1) with _ | ⟨v2, s2, qs2⟩
              · rw [h2] at hev; cases hev
              · rw [h2] at hev; dsimp only at hev
                rw [ihmL (rem₁ - s1) (by omega) O step env bs v1 (rem₁ - s1) (rem₂ - s1) v2 s2 qs2
                  (le_refl _) (by omega) h2]; dsimp only
                split_ifs at hev with hsum
                simpa [show s1 + s2 ≤ rem₂ by omega] using hev

/-- Fuel monotonicity for `evalWord`. -/
theorem evalWord_mono {O p env fuel₁ fuel₂ v s qs} (hle : fuel₁ ≤ fuel₂)
    (h : evalWord O p env fuel₁ = some (v, s, qs)) :
    evalWord O p env fuel₂ = some (v, s, qs) :=
  (evalWord_evalLoop_mono (2 * fuel₁)).1 O p env fuel₁ fuel₂ v s qs (le_refl _) hle h

/-- Step-tightness (fuel shrinking) for `evalWord` and `evalLoop`. -/
theorem evalWord_evalLoop_shrink :
    ∀ k : Nat,
      (∀ O p env fuel v s qs, 2 * fuel ≤ k →
        evalWord O p env fuel = some (v, s, qs) → evalWord O p env s = some (v, s, qs)) ∧
      (∀ O step env ws acc rem v s qs, 2 * rem + 1 ≤ k →
        evalLoop O step env ws acc rem = some (v, s, qs) → evalLoop O step env ws acc s = some (v, s, qs)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have ihW := fun a (ha : 2 * a < k) => (ih (2 * a) ha).1
      have ihL := fun a (ha : 2 * a + 1 < k) => (ih (2 * a + 1) ha).2
      constructor
      · intro O p env fuel v s qs hk hev
        cases fuel with
        | zero => simp [evalWord] at hev
        | succ f =>
            cases p with
            | var _ =>
                simp only [evalWord, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩; simp [evalWord]
            | const w =>
                simp only [evalWord] at hev; split_ifs at hev with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩; simp [evalWord]
            | unary op e =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O e env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev; split_ifs at hev with hle
                  simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  have hm1 := evalWord_mono (by omega : s1 ≤ s1 + unaryOpCost op v1)
                    (ihW f (by omega) O e env f v1 s1 qs1 (le_refl _) h1)
                  simp only [evalWord, hm1, le_refl, ↓reduceIte]
            | binary op e₁ e₂ =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O e₁ env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O e₂ env (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    have hm1 := evalWord_mono (by omega : s1 ≤ s1 + s2 + binOpCost op v1 v2)
                      (ihW f (by omega) O e₁ env f v1 s1 qs1 (le_refl _) h1)
                    have hm2 := evalWord_mono (by omega : s2 ≤ s1 + s2 + binOpCost op v1 v2 - s1)
                      (ihW (f - s1) (by omega) O e₂ env (f - s1) v2 s2 qs2 (le_refl _) h2)
                    simp only [evalWord, hm1, hm2, le_refl, ↓reduceIte]
            | ite c t fE =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O c env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O (if headBool v1 then t else fE) env (f - s1) with
                    _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    have hm1 := evalWord_mono (by omega : s1 ≤ s1 + s2)
                      (ihW f (by omega) O c env f v1 s1 qs1 (le_refl _) h1)
                    have hm2 := evalWord_mono (by omega : s2 ≤ s1 + s2 - s1)
                      (ihW (f - s1) (by omega) O _ env (f - s1) v2 s2 qs2 (le_refl _) h2)
                    simp only [evalWord, hm1, hm2, le_refl, ↓reduceIte]
            | letE vE bE =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O vE env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O bE (v1 :: env) (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    have hm1 := evalWord_mono (by omega : s1 ≤ s1 + s2)
                      (ihW f (by omega) O vE env f v1 s1 qs1 (le_refl _) h1)
                    have hm2 := evalWord_mono (by omega : s2 ≤ s1 + s2 - s1)
                      (ihW (f - s1) (by omega) O bE (v1 :: env) (f - s1) v2 s2 qs2 (le_refl _) h2)
                    simp only [evalWord, hm1, hm2, le_refl, ↓reduceIte]
            | loopBits xs init step =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O xs env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O init env (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev
                    have hb1 := evalWord_steps_bounds h1; have hb2 := evalWord_steps_bounds h2
                    rcases h3 : evalLoop O step env v1 v2 (f - s1 - s2) with _ | ⟨v3, s3, qs3⟩
                    · rw [h3] at hev; cases hev
                    · rw [h3] at hev; dsimp only at hev; split_ifs at hev with hle
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      have hm1 := evalWord_mono (by omega : s1 ≤ s1 + s2 + s3)
                        (ihW f (by omega) O xs env f v1 s1 qs1 (le_refl _) h1)
                      have hm2 := evalWord_mono (by omega : s2 ≤ s1 + s2 + s3 - s1)
                        (ihW (f - s1) (by omega) O init env (f - s1) v2 s2 qs2 (le_refl _) h2)
                      have hs3 := ihL (f - s1 - s2) (by omega) O step env v1 v2 (f - s1 - s2)
                        v3 s3 qs3 (le_refl _) h3
                      have hsub : s1 + s2 + s3 - s1 - s2 = s3 := by omega
                      simp only [evalWord, hm1, hm2, hsub, hs3, le_refl, ↓reduceIte]
            | oracleQuery q =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O q env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev; split_ifs at hev with hle
                  simp only [Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  have hs1 := ihW f (by omega) O q env f v1 s1 qs1 (le_refl _) h1
                  simp only [evalWord, hs1, le_refl, ↓reduceIte]
            | simClocked cE dE aE bE =>
                simp only [evalWord] at hev
                rcases h1 : evalWord O cE env f with _ | ⟨v1, s1, qs1⟩
                · rw [h1] at hev; cases hev
                · rw [h1] at hev; dsimp only at hev
                  rcases h2 : evalWord O dE env (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rw [h2] at hev; cases hev
                  · rw [h2] at hev; dsimp only at hev
                    rcases h3 : evalWord O aE env (f - s1 - s2) with _ | ⟨v3, s3, qs3⟩
                    · rw [h3] at hev; cases hev
                    · rw [h3] at hev; dsimp only at hev
                      rcases h4 : evalWord O bE env (f - s1 - s2 - s3) with _ | ⟨v4, s4, qs4⟩
                      · rw [h4] at hev; cases hev
                      · rw [h4] at hev; dsimp only at hev
                        by_cases hch : v4.length + v3.length + 1 ≤ f - s1 - s2 - s3 - s4
                        · simp only [hch, ↓reduceDIte] at hev
                          by_cases hle : s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) + 1 ≤ f + 1
                          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, rfl⟩
                            have hm1 := evalWord_mono (by omega : s1 ≤ s1 + s2 + s3 + s4 + (v4.length + v3.length + 1))
                              (ihW f (by omega) O cE env f v1 s1 qs1 (le_refl _) h1)
                            have hm2 := evalWord_mono
                              (by omega : s2 ≤ s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) - s1)
                              (ihW (f - s1) (by omega) O dE env (f - s1) v2 s2 qs2 (le_refl _) h2)
                            have hm3 := evalWord_mono
                              (by omega : s3 ≤ s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) - s1 - s2)
                              (ihW (f - s1 - s2) (by omega) O aE env (f - s1 - s2) v3 s3 qs3 (le_refl _) h3)
                            have hm4 := evalWord_mono
                              (by omega : s4 ≤ s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) - s1 - s2 - s3)
                              (ihW (f - s1 - s2 - s3) (by omega) O bE env (f - s1 - s2 - s3)
                                v4 s4 qs4 (le_refl _) h4)
                            have hch' : v4.length + v3.length + 1 ≤
                                s1 + s2 + s3 + s4 + (v4.length + v3.length + 1) - s1 - s2 - s3 - s4 := by omega
                            simp only [evalWord, hm1, hm2, hm3, hm4, hch', ↓reduceDIte, le_refl, ↓reduceIte]
                          · simp only [hle, ↓reduceIte] at hev; cases hev
                        · simp only [hch, ↓reduceDIte] at hev; cases hev
      · intro O step env ws acc rem v s qs hk hev
        cases ws with
        | nil =>
            simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩; simp [evalLoop]
        | cons b bs =>
            simp only [evalLoop] at hev
            rcases h1 : evalWord O step ([b] :: acc :: env) rem with _ | ⟨v1, s1, qs1⟩
            · rw [h1] at hev; cases hev
            · rw [h1] at hev; dsimp only at hev; split_ifs at hev with hst
              rcases h2 : evalLoop O step env bs v1 (rem - s1) with _ | ⟨v2, s2, qs2⟩
              · rw [h2] at hev; cases hev
              · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hsum
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have hm1 := evalWord_mono (by omega : s1 ≤ s1 + s2)
                  (ihW rem (by omega) O step ([b] :: acc :: env) rem v1 s1 qs1 (le_refl _) h1)
                have hs2 := ihL (rem - s1) (by omega) O step env bs v1 (rem - s1) v2 s2 qs2 (le_refl _) h2
                have hsub : s1 + s2 - s1 = s2 := by omega
                have hst' : 1 ≤ s1 ∧ s1 ≤ s1 + s2 := ⟨hst.1, by omega⟩
                simp only [evalLoop, hm1, hst', and_self, ↓reduceIte, hsub, hs2, le_refl]

/-- Step-tightness for `evalWord`. -/
theorem evalWord_shrink {O p env fuel v s qs}
    (h : evalWord O p env fuel = some (v, s, qs)) : evalWord O p env s = some (v, s, qs) :=
  (evalWord_evalLoop_shrink (2 * fuel)).1 O p env fuel v s qs (le_refl _) h

/-- Determinism of `evalWord` across arbitrary fuel budgets. -/
theorem evalWord_det {O p env f₁ f₂ v₁ s₁ qs₁ v₂ s₂ qs₂}
    (h₁ : evalWord O p env f₁ = some (v₁, s₁, qs₁))
    (h₂ : evalWord O p env f₂ = some (v₂, s₂, qs₂)) : v₁ = v₂ ∧ s₁ = s₂ ∧ qs₁ = qs₂ := by
  have hm₁ := evalWord_mono (le_max_left f₁ f₂) h₁
  have hm₂ := evalWord_mono (le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂; simpa using hm₂

/-- Compositional exact evaluation judgment. -/
def EvalTo (O : Oracle) (p : WordProg) (env : List Word) (v : Word) (s : Nat)
    (qs : List Word) : Prop :=
  1 ≤ s ∧ ∀ fuel, s ≤ fuel → evalWord O p env fuel = some (v, s, qs)

/-- Compositional `evalLoop` judgment. -/
def EvalLoopTo (O : Oracle) (step : WordProg) (env : List Word)
    (ws : List Bool) (acc v : Word) (s : Nat) (qs : List Word) : Prop :=
  ∀ rem, s ≤ rem → evalLoop O step env ws acc rem = some (v, s, qs)

/-- Every halting `evalWord` induces a tight `EvalTo` judgment. -/
theorem evalTo_of_evalWord {O p env fuel v s qs}
    (h : evalWord O p env fuel = some (v, s, qs)) : EvalTo O p env v s qs :=
  ⟨(evalWord_steps_bounds h).1, fun _ hle => evalWord_mono hle (evalWord_shrink h)⟩

/-- Compositional rule for `.var`. -/
theorem evalTo_var (O : Oracle) (env : List Word) (idx : Nat) :
    EvalTo O (.var idx) env (env.getD idx []) 1 [] :=
  ⟨le_refl 1, fun fuel hf => by cases fuel with | zero => omega | succ _ => simp [evalWord]⟩

/-- Compositional rule for `.const`. -/
theorem evalTo_const (O : Oracle) (env : List Word) (w : Word) :
    EvalTo O (.const w) env w (w.length + 1) [] :=
  ⟨by omega, fun fuel hf => by cases fuel with | zero => omega | succ _ => simp [evalWord, hf]⟩

/-- Compositional rule for `.unary`. -/
theorem evalTo_unary {O op e env v s qs} (he : EvalTo O e env v s qs) :
    EvalTo O (.unary op e) env (evalUnaryOp op v) (s + unaryOpCost op v + 1) qs :=
  ⟨by omega, fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f => simp only [evalWord, he.2 f (by omega), hf, ↓reduceIte]⟩

/-- Compositional rule for `.binary`. -/
theorem evalTo_binary {O op e₁ e₂ env v₁ s₁ qs₁ v₂ s₂ qs₂}
    (h₁ : EvalTo O e₁ env v₁ s₁ qs₁) (h₂ : EvalTo O e₂ env v₂ s₂ qs₂) :
    EvalTo O (.binary op e₁ e₂) env (evalBinOp op v₁ v₂)
      (s₁ + s₂ + binOpCost op v₁ v₂ + 1) (qs₁ ++ qs₂) :=
  ⟨by omega, fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f => simp only [evalWord, h₁.2 f (by omega), h₂.2 (f - s₁) (by omega), hf, ↓reduceIte]⟩

/-- Compositional rule for `.ite` when the condition evaluates to `true`. -/
theorem evalTo_ite_true {O c t f env vc sc qsc vt st qst}
    (hc : EvalTo O c env vc sc qsc) (hcond : headBool vc = true)
    (ht : EvalTo O t env vt st qst) :
    EvalTo O (.ite c t f) env vt (sc + st + 1) (qsc ++ qst) :=
  ⟨by omega, fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f' =>
        simp only [evalWord, hc.2 f' (by omega), hcond, ↓reduceIte, ht.2 (f' - sc) (by omega), hf]⟩

/-- Compositional rule for `.ite` when the condition evaluates to `false`. -/
theorem evalTo_ite_false {O c t f env vc sc qsc vf sf qsf}
    (hc : EvalTo O c env vc sc qsc) (hcond : headBool vc = false)
    (hfr : EvalTo O f env vf sf qsf) :
    EvalTo O (.ite c t f) env vf (sc + sf + 1) (qsc ++ qsf) :=
  ⟨by omega, fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f' =>
        simp only [evalWord, hc.2 f' (by omega), hcond, Bool.false_eq_true, ↓reduceIte,
          hfr.2 (f' - sc) (by omega), hf]⟩

/-- Compositional rule for `.letE`. -/
theorem evalTo_letE {O vE bE env vv sv qsv vb sb qsb}
    (hv : EvalTo O vE env vv sv qsv) (hb : EvalTo O bE (vv :: env) vb sb qsb) :
    EvalTo O (.letE vE bE) env vb (sv + sb + 1) (qsv ++ qsb) :=
  ⟨by omega, fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f' => simp only [evalWord, hv.2 f' (by omega), hb.2 (f' - sv) (by omega), hf, ↓reduceIte]⟩

/-- Compositional rule for empty `evalLoop`. -/
theorem evalLoopTo_nil (O : Oracle) (step : WordProg) (env : List Word) (acc : Word) :
    EvalLoopTo O step env [] acc acc 0 [] := fun _ _ => by simp [evalLoop]

/-- Compositional rule for cons `evalLoop`. -/
theorem evalLoopTo_cons {O step env b bs acc acc' accF s₁ s₂ qs₁ qs₂}
    (h₁ : EvalTo O step ([b] :: acc :: env) acc' s₁ qs₁)
    (h₂ : EvalLoopTo O step env bs acc' accF s₂ qs₂) :
    EvalLoopTo O step env (b :: bs) acc accF (s₁ + s₂) (qs₁ ++ qs₂) := by
  intro rem hrem
  have hs1 : 1 ≤ s₁ ∧ s₁ ≤ rem := ⟨h₁.1, by omega⟩
  simp only [evalLoop, h₁.2 rem (by omega), hs1, and_self, ↓reduceIte,
    h₂ (rem - s₁) (by omega), hrem]

/-- Compositional rule for `.loopBits`. -/
theorem evalTo_loopBits {O xs init step env ws s₁ qs₁ acc₀ s₂ qs₂ accF s₃ qs₃}
    (h₁ : EvalTo O xs env ws s₁ qs₁)
    (h₂ : EvalTo O init env acc₀ s₂ qs₂)
    (h₃ : EvalLoopTo O step env ws acc₀ accF s₃ qs₃) :
    EvalTo O (.loopBits xs init step) env accF (s₁ + s₂ + s₃ + 1) (qs₁ ++ qs₂ ++ qs₃) :=
  ⟨by omega, fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f' =>
        simp only [evalWord, h₁.2 f' (by omega), h₂.2 (f' - s₁) (by omega),
          h₃ (f' - s₁ - s₂) (by omega), hf, ↓reduceIte]⟩

/-- Compositional rule for `.oracleQuery`. -/
theorem evalTo_oracleQuery {O q env vq sq qsq} (hq : EvalTo O q env vq sq qsq) :
    EvalTo O (.oracleQuery q) env [O vq] (sq + 1) (qsq ++ [vq]) :=
  ⟨by omega, fun fuel hf => by
    cases fuel with
    | zero => omega
    | succ f' => simp only [evalWord, hq.2 f' (by omega), hf, ↓reduceIte]⟩

/-- Compositional rule for `.simClocked`. -/
theorem evalTo_simClocked {O cE dE aE bE env vc sc qsc vd sd qsd va sa qsa vb sb qsb}
    (hc : EvalTo O cE env vc sc qsc) (hd : EvalTo O dE env vd sd qsd)
    (ha : EvalTo O aE env va sa qsa) (hb : EvalTo O bE env vb sb qsb) :
    let outW :=
      if clockP vd.length va.length ≤ vb.length then
        let prog := decodeProgW vc
        if isOracleFree prog then
          match evalWord emptyOracle prog [va] (clockP vd.length va.length) with
          | none => [false]
          | some (vr, _, _) => true :: vr
        else [false]
      else []
    EvalTo O (.simClocked cE dE aE bE) env outW
      (sc + sd + sa + sb + (vb.length + va.length + 1) + 1)
      (qsc ++ qsd ++ qsa ++ qsb) := by
  refine ⟨by omega, fun fuel hf => ?_⟩
  cases fuel with
  | zero => omega
  | succ f' =>
      have hch : vb.length + va.length + 1 ≤ f' - sc - sd - sa - sb := by omega
      simp only [evalWord, hc.2 f' (by omega), hd.2 (f' - sc) (by omega),
        ha.2 (f' - sc - sd) (by omega), hb.2 (f' - sc - sd - sa) (by omega), hch, ↓reduceDIte, hf,
        ↓reduceIte]
      by_cases hbud : clockP vd.length va.length ≤ vb.length <;> simp [hbud]

/-- Shift free variable indices `≥ k` in a `WordProg` upward by `d`. -/
def shiftProg (d : Nat) : Nat → WordProg → WordProg
  | k, .var idx => if idx < k then .var idx else .var (idx + d)
  | _, .const w => .const w
  | k, .unary op e => .unary op (shiftProg d k e)
  | k, .binary op e₁ e₂ => .binary op (shiftProg d k e₁) (shiftProg d k e₂)
  | k, .ite c t f => .ite (shiftProg d k c) (shiftProg d k t) (shiftProg d k f)
  | k, .letE v body => .letE (shiftProg d k v) (shiftProg d (k + 1) body)
  | k, .loopBits xs init step =>
      .loopBits (shiftProg d k xs) (shiftProg d k init) (shiftProg d (k + 2) step)
  | k, .oracleQuery q => .oracleQuery (shiftProg d k q)
  | k, .simClocked c dr a b =>
      .simClocked (shiftProg d k c) (shiftProg d k dr) (shiftProg d k a) (shiftProg d k b)

/-- Shifting preserves `isOracleFree`. -/
theorem isOracleFree_shiftProg (d k : Nat) (p : WordProg) :
    isOracleFree (shiftProg d k p) = isOracleFree p := by
  induction p generalizing k with
  | var idx => by_cases h : idx < k <;> simp [shiftProg, h, isOracleFree]
  | const _ | oracleQuery _ => rfl
  | unary _ _ ih => exact ih k
  | binary _ _ _ ih₁ ih₂ => simp [shiftProg, isOracleFree, ih₁, ih₂]
  | ite _ _ _ ihc iht ihf => simp [shiftProg, isOracleFree, ihc, iht, ihf]
  | letE _ _ ihv ihb => simp [shiftProg, isOracleFree, ihv, ihb]
  | loopBits _ _ _ ihx ihi ihs => simp [shiftProg, isOracleFree, ihx, ihi, ihs]
  | simClocked _ _ _ _ ihc ihd iha ihb => simp [shiftProg, isOracleFree, ihc, ihd, iha, ihb]

/-- Inserting `mid` of length `d` after prefix `pre` leaves `shiftProg d pre.length p` invariant. -/
theorem evalWord_evalLoop_shiftProg (d : Nat) :
    ∀ n : Nat,
      (∀ O p pre mid suf fuel, mid.length = d → 2 * fuel ≤ n →
        evalWord O (shiftProg d pre.length p) (pre ++ mid ++ suf) fuel =
          evalWord O p (pre ++ suf) fuel) ∧
      (∀ O step pre mid suf ws acc rem, mid.length = d → 2 * rem + 1 ≤ n →
        evalLoop O (shiftProg d (pre.length + 2) step) (pre ++ mid ++ suf) ws acc rem =
          evalLoop O step (pre ++ suf) ws acc rem) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have ihW := fun a (ha : 2 * a < n) => (ih (2 * a) ha).1
      have ihL := fun a (ha : 2 * a + 1 < n) => (ih (2 * a + 1) ha).2
      constructor
      · intro O p pre mid suf fuel hmid hn
        cases fuel with
        | zero => simp [evalWord]
        | succ f =>
            cases p with
            | var idx =>
                simp only [shiftProg, evalWord]
                by_cases hlt : idx < pre.length
                · simp only [hlt, ↓reduceIte, evalWord]; congr 2
                  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hlt, List.getElem?_append_left hlt]
                · simp only [hlt, ↓reduceIte, evalWord]; congr 2
                  have hge : pre.length ≤ idx := by omega
                  have hge2 : (pre ++ mid).length ≤ idx + d := by simp [hmid]; omega
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right hge2, List.getElem?_append_right hge]
                  rw [show idx + d - (pre ++ mid).length = idx - pre.length by simp [hmid]; omega]
            | const _ => simp [shiftProg, evalWord]
            | unary _ e =>
                simp only [shiftProg, evalWord]
                rw [ihW f (by omega) O e pre mid suf f hmid (le_refl _)]
            | binary _ e₁ e₂ =>
                simp only [shiftProg, evalWord]
                rw [ihW f (by omega) O e₁ pre mid suf f hmid (le_refl _)]
                rcases evalWord O e₁ (pre ++ suf) f with _ | ⟨v1, s1, qs1⟩
                · rfl
                · dsimp only; rw [ihW (f - s1) (by omega) O e₂ pre mid suf (f - s1) hmid (le_refl _)]
            | ite c t fE =>
                simp only [shiftProg, evalWord]
                rw [ihW f (by omega) O c pre mid suf f hmid (le_refl _)]
                rcases evalWord O c (pre ++ suf) f with _ | ⟨v1, s1, qs1⟩
                · rfl
                · dsimp only; cases headBool v1
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [ihW (f - s1) (by omega) O fE pre mid suf (f - s1) hmid (le_refl _)]
                  · simp only [↓reduceIte]
                    rw [ihW (f - s1) (by omega) O t pre mid suf (f - s1) hmid (le_refl _)]
            | letE vE bE =>
                simp only [shiftProg, evalWord]
                rw [ihW f (by omega) O vE pre mid suf f hmid (le_refl _)]
                rcases evalWord O vE (pre ++ suf) f with _ | ⟨v1, s1, qs1⟩
                · rfl
                · dsimp only
                  have heq := ihW (f - s1) (by omega) O bE (v1 :: pre) mid suf (f - s1) hmid (le_refl _)
                  simp only [List.length_cons, List.cons_append, List.append_assoc] at heq ⊢
                  rw [heq]
            | loopBits xs init step =>
                simp only [shiftProg, evalWord]
                rw [ihW f (by omega) O xs pre mid suf f hmid (le_refl _)]
                rcases h1 : evalWord O xs (pre ++ suf) f with _ | ⟨v1, s1, qs1⟩
                · rfl
                · dsimp only
                  rw [ihW (f - s1) (by omega) O init pre mid suf (f - s1) hmid (le_refl _)]
                  rcases h2 : evalWord O init (pre ++ suf) (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rfl
                  · dsimp only
                    have hs1 := evalWord_steps_bounds h1; have hs2 := evalWord_steps_bounds h2
                    rw [ihL (f - s1 - s2) (by omega) O step pre mid suf v1 v2 (f - s1 - s2)
                      hmid (le_refl _)]
            | oracleQuery q =>
                simp only [shiftProg, evalWord]
                rw [ihW f (by omega) O q pre mid suf f hmid (le_refl _)]
            | simClocked cE dE aE bE =>
                simp only [shiftProg, evalWord]
                rw [ihW f (by omega) O cE pre mid suf f hmid (le_refl _)]
                rcases evalWord O cE (pre ++ suf) f with _ | ⟨v1, s1, qs1⟩
                · rfl
                · dsimp only
                  rw [ihW (f - s1) (by omega) O dE pre mid suf (f - s1) hmid (le_refl _)]
                  rcases evalWord O dE (pre ++ suf) (f - s1) with _ | ⟨v2, s2, qs2⟩
                  · rfl
                  · dsimp only
                    rw [ihW (f - s1 - s2) (by omega) O aE pre mid suf (f - s1 - s2) hmid (le_refl _)]
                    rcases evalWord O aE (pre ++ suf) (f - s1 - s2) with _ | ⟨v3, s3, qs3⟩
                    · rfl
                    · dsimp only
                      rw [ihW (f - s1 - s2 - s3) (by omega) O bE pre mid suf (f - s1 - s2 - s3)
                        hmid (le_refl _)]
      · intro O step pre mid suf ws acc rem hmid hn
        cases ws with
        | nil => simp [evalLoop]
        | cons b bs =>
            simp only [evalLoop]
            have hstep := ihW rem (by omega) O step ([b] :: acc :: pre) mid suf rem hmid (le_refl _)
            simp only [List.length_cons, List.cons_append] at hstep
            rw [hstep]
            rcases evalWord O step ([b] :: acc :: (pre ++ suf)) rem with _ | ⟨v1, s1, qs1⟩
            · rfl
            · dsimp only; split_ifs with hst
              · rw [ihL (rem - s1) (by omega) O step pre mid suf bs v1 (rem - s1) hmid (le_refl _)]
              · rfl

/-- Polynomial-length unary builder `powLenProg k`: on `v :: env`, outputs a word of exact length
`(v.length + 1) ^ k` in polynomial time. -/
def powLenProg : Nat → WordProg
  | 0 => .const [true]
  | k + 1 =>
      .loopBits (.unary (.consBit true) (.var 0)) (.const [])
        (.binary .appendW (.var 1) (shiftProg 2 0 (powLenProg k)))

/-- `powLenProg k` is oracle-free. -/
theorem powLenProg_oracleFree (k : Nat) : OracleFree (powLenProg k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [OracleFree, powLenProg, isOracleFree, Bool.and_eq_true, isOracleFree_shiftProg]
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, ih⟩⟩

/-- Exact length and polynomial runtime specification of `powLenProg k`. -/
theorem powLenProg_spec (k : Nat) :
    ∃ Bk : PolyBound, ∀ (v : Word) (env : List Word),
      ∃ out s, s ≤ Bk.eval v.length ∧ out.length = (v.length + 1) ^ k ∧
        EvalTo emptyOracle (powLenProg k) (v :: env) out s [] := by
  induction k with
  | zero =>
      exact ⟨PolyBound.const 2, fun v env => ⟨[true], 2, by simp [PolyBound.const, PolyBound.eval],
        by simp, evalTo_const emptyOracle (v :: env) [true]⟩⟩
  | succ k ih =>
      rcases ih with ⟨Bk, hBk⟩
      let Bstep : PolyBound :=
        (((Bk.add (PolyBound.linear 1)).add ⟨1, k + 1⟩).scale 8).add (PolyBound.const 20)
      refine ⟨((PolyBound.linear 1).mul Bstep).add (PolyBound.const 20), fun v env => ?_⟩
      have hstep_ev : ∀ (b : Bool) (acc : Word),
          ∃ out s, s ≤ Bk.eval v.length + acc.length + (v.length + 1) ^ k + 3 ∧
            out.length = acc.length + (v.length + 1) ^ k ∧
            EvalTo emptyOracle (.binary .appendW (.var 1) (shiftProg 2 0 (powLenProg k)))
              ([b] :: acc :: v :: env) out s [] := by
        intro b acc
        rcases hBk v env with ⟨w, sw, hsw, hwlen, hevw⟩
        have hsh : EvalTo emptyOracle (shiftProg 2 0 (powLenProg k))
            ([b] :: acc :: v :: env) w sw [] :=
          ⟨hevw.1, fun fuel hf => by
            have h := (evalWord_evalLoop_shiftProg 2 (2 * fuel)).1 emptyOracle (powLenProg k)
              [] [[b], acc] (v :: env) fuel rfl (le_refl _)
            simpa using h.trans (hevw.2 fuel hf)⟩
        have hbin := evalTo_binary (op := .appendW)
          (evalTo_var emptyOracle ([b] :: acc :: v :: env) 1) hsh
        refine ⟨acc ++ w, 1 + sw + (acc.length + w.length) + 1, by rw [hwlen]; omega,
          by simp [hwlen], by simpa [evalBinOp, binOpCost] using hbin⟩
      have hfold : ∀ (ws : List Bool) (acc : Word),
          ∃ out s, s ≤ ws.length * (Bk.eval v.length + acc.length +
              ws.length * (v.length + 1) ^ k + (v.length + 1) ^ k + 3) ∧
            out.length = acc.length + ws.length * (v.length + 1) ^ k ∧
            EvalLoopTo emptyOracle (.binary .appendW (.var 1) (shiftProg 2 0 (powLenProg k)))
              (v :: env) ws acc out s [] := by
        intro ws; induction ws with
        | nil => intro acc; exact ⟨acc, 0, Nat.zero_le _, by simp, evalLoopTo_nil _ _ _ _⟩
        | cons b bs ihbs =>
            intro acc
            rcases hstep_ev b acc with ⟨acc', s1, hs1, hlen1, hev1⟩
            rcases ihbs acc' with ⟨out, s2, hs2, hlen2, hev2⟩
            refine ⟨out, s1 + s2, ?_, by rw [hlen2, hlen1]; simp only [List.length_cons]; ring,
              evalLoopTo_cons hev1 hev2⟩
            rw [hlen1] at hs2; simp only [List.length_cons]
            have h1 : s1 ≤ Bk.eval v.length + acc.length +
                (bs.length + 1) * (v.length + 1) ^ k + (v.length + 1) ^ k + 3 := by omega
            have h2 : s2 ≤ bs.length * (Bk.eval v.length + acc.length +
                (bs.length + 1) * (v.length + 1) ^ k + (v.length + 1) ^ k + 3) := by
              refine le_trans hs2 (Nat.mul_le_mul_left bs.length ?_)
              have hmul : (bs.length + 1) * (v.length + 1) ^ k =
                  bs.length * (v.length + 1) ^ k + (v.length + 1) ^ k := by ring
              omega
            have htot : (bs.length + 1) * (Bk.eval v.length + acc.length +
                (bs.length + 1) * (v.length + 1) ^ k + (v.length + 1) ^ k + 3) =
                (Bk.eval v.length + acc.length +
                  (bs.length + 1) * (v.length + 1) ^ k + (v.length + 1) ^ k + 3) +
                bs.length * (Bk.eval v.length + acc.length +
                  (bs.length + 1) * (v.length + 1) ^ k + (v.length + 1) ^ k + 3) := by ring
            omega
      rcases hfold (true :: v) [] with ⟨out, sL, hsL, houtLen, hevL⟩
      have hloop := evalTo_loopBits
        (evalTo_unary (op := .consBit true) (evalTo_var emptyOracle (v :: env) 0))
        (evalTo_const emptyOracle (v :: env) []) hevL
      refine ⟨out, (1 + 0 + 1) + (0 + 1) + sL + 1, ?_,
        by simpa [Nat.pow_succ, Nat.mul_comm] using houtLen,
        by simpa [powLenProg, evalUnaryOp, unaryOpCost] using hloop⟩
      simp only [List.length_cons, List.length_nil] at hsL
      have hpow_le : (v.length + 1) ^ (k + 1) ≤ (⟨1, k + 1⟩ : PolyBound).eval v.length := by
        simp [PolyBound.eval]
      have hpow_le2 : (v.length + 1) ^ k ≤ (⟨1, k + 1⟩ : PolyBound).eval v.length := by
        simp only [PolyBound.eval, Nat.one_mul]
        exact le_trans (Nat.pow_le_pow_right (by omega : 1 ≤ v.length + 1) (Nat.le_succ k))
          (Nat.le_add_right _ _)
      have hv1 : v.length + 1 ≤ (PolyBound.linear 1).eval v.length := by
        simp [PolyBound.linear, PolyBound.eval]
      have hinner : Bk.eval v.length + (v.length + 1) * (v.length + 1) ^ k +
          (v.length + 1) ^ k + 3 ≤ Bstep.eval v.length := by
        rw [show (v.length + 1) * (v.length + 1) ^ k = (v.length + 1) ^ (k + 1) by
          rw [Nat.pow_succ, Nat.mul_comm]]
        have hadd1 := PolyBound.add_le Bk (PolyBound.linear 1) v.length
        have hadd2 := PolyBound.add_le (Bk.add (PolyBound.linear 1)) ⟨1, k + 1⟩ v.length
        have hsc := PolyBound.scale_eval 8 ((Bk.add (PolyBound.linear 1)).add ⟨1, k + 1⟩) v.length
        have hadd3 := PolyBound.add_le
          (((Bk.add (PolyBound.linear 1)).add ⟨1, k + 1⟩).scale 8) (PolyBound.const 20) v.length
        have hc20 := PolyBound.le_const 20 v.length; dsimp only [Bstep]; omega
      have hprod := le_trans hsL (le_trans (Nat.mul_le_mul hv1 hinner) (PolyBound.mul_le _ _ v.length))
      have hfin := PolyBound.add_le ((PolyBound.linear 1).mul Bstep) (PolyBound.const 20) v.length
      have hc20 := PolyBound.le_const 20 v.length; omega

/-- Program building a word of exact length `clockP k v.length` on `v :: env`. -/
def clockCapProg (k : Nat) : WordProg :=
  .binary .appendW (powLenProg k) (.const (tallyWord k))

/-- `clockCapProg k` is oracle-free. -/
theorem clockCapProg_oracleFree (k : Nat) : OracleFree (clockCapProg k) := by
  simp only [OracleFree, clockCapProg, isOracleFree, Bool.and_eq_true]
  exact ⟨powLenProg_oracleFree k, trivial⟩

/-- Exact length and polynomial time bound of `clockCapProg k`. -/
theorem clockCapProg_spec (k : Nat) :
    ∃ B : PolyBound, ∀ (v : Word) (env : List Word),
      ∃ out s, s ≤ B.eval v.length ∧ out.length = clockP k v.length ∧
        EvalTo emptyOracle (clockCapProg k) (v :: env) out s [] := by
  rcases powLenProg_spec k with ⟨Bp, hBp⟩
  refine ⟨(Bp.add ⟨1, k⟩).add (PolyBound.const (2 * k + 10)), fun v env => ?_⟩
  rcases hBp v env with ⟨w, sw, hsw, hwlen, hevw⟩
  have hbin := evalTo_binary (op := .appendW) hevw (evalTo_const emptyOracle (v :: env) (tallyWord k))
  refine ⟨w ++ tallyWord k, sw + (k + 1) + (w.length + k) + 1, ?_, by simp [clockP, hwlen],
    by simpa [clockCapProg, evalBinOp, binOpCost, tallyWord_length] using hbin⟩
  have h1 := PolyBound.add_le Bp ⟨1, k⟩ v.length
  have h2 := PolyBound.add_le (Bp.add ⟨1, k⟩) (PolyBound.const (2 * k + 10)) v.length
  have hc := PolyBound.le_const (2 * k + 10) v.length
  have hp : (v.length + 1) ^ k ≤ (⟨1, k⟩ : PolyBound).eval v.length := by simp [PolyBound.eval]
  omega

/-- Syntactic call combinator invoking oracle-free `pf` with clock `kf` on `argE` via `simClocked`. -/
def callClocked (pf : WordProg) (kf : Nat) (argE : WordProg) : WordProg :=
  .letE argE (.unary .tailW
    (.simClocked (.const (encodeProgW pf)) (.const (tallyWord kf)) (.var 0) (clockCapProg kf)))

/-- `callClocked pf kf argE` is oracle-free whenever `argE` is. -/
theorem callClocked_oracleFree (pf : WordProg) (kf : Nat) {argE : WordProg}
    (ha : OracleFree argE) : OracleFree (callClocked pf kf argE) := by
  simp only [OracleFree, callClocked, isOracleFree, Bool.and_eq_true]
  exact ⟨ha, ⟨⟨⟨trivial, trivial⟩, trivial⟩, clockCapProg_oracleFree kf⟩⟩

/-- Program building a word of exact length `2 ^ w.length` by doubling on every bit of `w`. -/
def expLenProg (wE : WordProg) : WordProg :=
  .loopBits wE (.const [true]) (.binary .appendW (.var 1) (.var 1))

/-- `expLenProg wE` is oracle-free whenever `wE` is. -/
theorem expLenProg_oracleFree {wE : WordProg} (hw : OracleFree wE) :
    OracleFree (expLenProg wE) := by
  simp only [OracleFree, expLenProg, isOracleFree, Bool.and_eq_true]
  exact ⟨⟨hw, trivial⟩, ⟨trivial, trivial⟩⟩

/-- Exact output length and exponential step bound of `expLenProg`. -/
theorem evalLoopTo_expLen (env : List Word) (ws : List Bool) (acc : Word) :
    ∃ out s, s + (2 * acc.length + 3) ≤ (2 * acc.length + 3) * 2 ^ ws.length ∧
      out.length = acc.length * 2 ^ ws.length ∧
      EvalLoopTo emptyOracle (.binary .appendW (.var 1) (.var 1)) env ws acc out s [] := by
  induction ws generalizing acc with
  | nil => exact ⟨acc, 0, by simp, by simp, evalLoopTo_nil _ _ _ _⟩
  | cons b bs ih =>
      have hstep := evalTo_binary (op := .appendW)
        (evalTo_var emptyOracle ([b] :: acc :: env) 1)
        (evalTo_var emptyOracle ([b] :: acc :: env) 1)
      rcases ih (acc ++ acc) with ⟨out, s2, hs2, hlen2, hev2⟩
      refine ⟨out, (1 + 1 + (acc.length + acc.length) + 1) + s2, ?_, ?_,
        evalLoopTo_cons (by simpa [evalBinOp, binOpCost] using hstep) hev2⟩
      · simp only [List.length_append, List.length_cons, Nat.pow_succ] at hs2 ⊢
        have hp : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by omega)
        have hring : (2 * acc.length + 3) * (2 ^ bs.length * 2) =
            (2 * (acc.length + acc.length) + 3) * 2 ^ bs.length + 3 * 2 ^ bs.length := by ring
        omega
      · simp only [List.length_append, List.length_cons, Nat.pow_succ] at hlen2 ⊢
        rw [hlen2]; ring

/-! ## Section 3: Complexity Classes, Circuits, Tally/Sparse Sets & Reductions -/

/-- A total binary-word function computable in polynomial time by an oracle-free `WordProg`. -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (B : PolyBound), OracleFree p ∧
    ∀ x : Word, ∃ s ≤ B.eval x.length,
      evalWord emptyOracle p [x] (B.eval x.length) = some (f x, s, [])

/-- Output length of any `PolyFn` is polynomially bounded. -/
theorem PolyFn.length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ B : PolyBound, ∀ x : Word, (f x).length ≤ B.eval x.length := by
  rcases hf with ⟨p, B, _, hB⟩
  refine ⟨B.add (PolyBound.linear 1), fun x => ?_⟩
  rcases hB x with ⟨s, hs, hev⟩
  have hl := evalWord_output_length_le hev; simp only [maxEnvLen] at hl
  have hlin : x.length ≤ (PolyBound.linear 1).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]; omega
  have hadd := PolyBound.add_le B (PolyBound.linear 1) x.length; omega

/-- Identity function is in `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x => x) :=
  ⟨.var 0, PolyBound.const 1, rfl, fun x => ⟨1, by simp [PolyBound.const, PolyBound.eval],
    (evalTo_var emptyOracle [x] 0).2 _ (by simp [PolyBound.const, PolyBound.eval])⟩⟩

/-- Constant functions are in `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ => w) :=
  ⟨.const w, PolyBound.const (w.length + 1), rfl, fun x =>
    ⟨w.length + 1, by simp [PolyBound.const, PolyBound.eval],
      (evalTo_const emptyOracle [x] w).2 _ (by simp [PolyBound.const, PolyBound.eval])⟩⟩

/-- Composition of polynomial-time computable functions is polynomial-time computable. -/
theorem polyFn_comp {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f (g x)) := by
  rcases hf with ⟨pf, Bf, hof_f, hBf⟩; rcases hg with ⟨pg, Bg, hof_g, hBg⟩
  rcases Bf.le_clockP with ⟨kf, hkf⟩
  rcases PolyFn.length_bound ⟨pg, Bg, hof_g, hBg⟩ with ⟨Lg, hLg⟩
  rcases clockCapProg_spec kf with ⟨Bcap, hBcap⟩
  let Bbody : PolyBound :=
    ((Bcap.add ⟨1, kf⟩).add (PolyBound.linear 2)).add
      (PolyBound.const ((encodeProgW pf).length + 3 * kf + 20))
  let Btot : PolyBound := (Bg.add (Bbody.comp Lg)).add (PolyBound.const 20)
  refine ⟨callClocked pf kf pg, Btot, callClocked_oracleFree pf kf hof_g, fun x => ?_⟩
  rcases hBg x with ⟨sg, hsg, hevg⟩
  rcases hBcap (g x) [x] with ⟨capW, scap, hscap, hcapLen, hEtCap⟩
  rcases hBf (g x) with ⟨sf, _, hevf⟩
  have hsim_f : evalWord emptyOracle pf [g x] (clockP kf (g x).length) = some (f (g x), sf, []) :=
    evalWord_mono (hkf (g x).length) hevf
  have hEtFull := evalTo_letE (evalTo_of_evalWord hevg) (evalTo_unary (op := .tailW)
    (evalTo_simClocked (evalTo_const emptyOracle [g x, x] (encodeProgW pf))
      (evalTo_const emptyOracle [g x, x] (tallyWord kf))
      (evalTo_var emptyOracle [g x, x] 0) hEtCap))
  simp only [List.getD_cons_zero] at hEtFull
  have hout : evalUnaryOp .tailW
      (if clockP (tallyWord kf).length (g x).length ≤ capW.length then
        if isOracleFree (decodeProgW (encodeProgW pf)) then
          match evalWord emptyOracle (decodeProgW (encodeProgW pf)) [g x]
              (clockP (tallyWord kf).length (g x).length) with
          | none => [false] | some (vr, _, _) => true :: vr
        else [false]
      else []) = f (g x) := by
    unfold OracleFree at hof_f
    simp only [tallyWord_length, hcapLen, le_refl, ↓reduceIte, decodeProgW_encodeProgW,
      hof_f, hsim_f, evalUnaryOp, List.tail_cons]
  rw [hout] at hEtFull
  simp only [unaryOpCost] at hEtFull
  set stot := sg + ((((encodeProgW pf).length + 1) + ((tallyWord kf).length + 1) + 1 + scap +
    (capW.length + (g x).length + 1) + 1) + 0 + 1) + 1
  have hle_tot : stot ≤ Btot.eval x.length := by
    have hcp : clockP kf (g x).length ≤ (⟨1, kf⟩ : PolyBound).eval (g x).length + kf := by
      simp [clockP, PolyBound.eval]
    have hbody_le : (((encodeProgW pf).length + 1) + ((tallyWord kf).length + 1) + 1 + scap +
        (capW.length + (g x).length + 1) + 1) + 0 + 1 ≤ Bbody.eval (g x).length := by
      have ha1 := PolyBound.add_le Bcap ⟨1, kf⟩ (g x).length
      have ha2 := PolyBound.add_le (Bcap.add ⟨1, kf⟩) (PolyBound.linear 2) (g x).length
      have ha3 := PolyBound.add_le ((Bcap.add ⟨1, kf⟩).add (PolyBound.linear 2))
        (PolyBound.const ((encodeProgW pf).length + 3 * kf + 20)) (g x).length
      have hlin : (g x).length ≤ (PolyBound.linear 2).eval (g x).length := by
        simp [PolyBound.linear, PolyBound.eval]; omega
      have hc := PolyBound.le_const ((encodeProgW pf).length + 3 * kf + 20) (g x).length
      rw [hcapLen, tallyWord_length]; dsimp only [Bbody]; omega
    have hcomp := le_trans (Bbody.mono (hLg x)) (PolyBound.comp_le Bbody Lg x.length)
    have hadd1 := PolyBound.add_le Bg (Bbody.comp Lg) x.length
    have hadd2 := PolyBound.add_le (Bg.add (Bbody.comp Lg)) (PolyBound.const 20) x.length
    have hc20 := PolyBound.le_const 20 x.length; dsimp only [stot, Btot]; omega
  exact ⟨stot, hle_tot, by simpa [callClocked, stot, List.append_nil] using hEtFull.2 _ hle_tot⟩

/-- Concrete polynomial-time decision class `P`. -/
def InP (L : Lang) : Prop :=
  ∃ (p : WordProg) (B : PolyBound), OracleFree p ∧
    ∀ x : Word, ∃ s ≤ B.eval x.length,
      evalWord emptyOracle p [x] (B.eval x.length) = some ([L x], s, [])

/-- Concrete exponential-time decision class `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : WordProg) (c : Nat), OracleFree p ∧
    ∀ x : Word, ∃ s ≤ 2 ^ (c * (x.length + 1) + c),
      evalWord emptyOracle p [x] (2 ^ (c * (x.length + 1) + c)) = some ([L x], s, [])

/-- Concrete exponential-time decision class `EXP = DTIME(2^{poly(n)})`. -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : WordProg) (B : PolyBound), OracleFree p ∧
    ∀ x : Word, ∃ s ≤ 2 ^ (B.eval x.length),
      evalWord emptyOracle p [x] (2 ^ (B.eval x.length)) = some ([L x], s, [])

/-- Concrete nondeterministic polynomial-time class `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : WordProg) (q B : PolyBound), OracleFree V ∧
    (∀ x w : Word, w.length ≤ q.eval x.length →
      ∃ (b : Bool) (s : Nat), s ≤ B.eval (pairWord x w).length ∧
        evalWord emptyOracle V [pairWord x w] (B.eval (pairWord x w).length) = some ([b], s, [])) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ q.eval x.length ∧
        ∃ s ≤ B.eval (pairWord x w).length,
          evalWord emptyOracle V [pairWord x w] (B.eval (pairWord x w).length) = some ([true], s, []))

/-- Concrete bounded-error probabilistic polynomial-time class `BPP`. -/
def InBPP (L : Lang) : Prop :=
  ∃ (M : WordProg) (rLen B : PolyBound), OracleFree M ∧
    (∀ x r : Word, r.length = rLen.eval x.length →
      ∃ (b : Bool) (s : Nat), s ≤ B.eval (pairWord x r).length ∧
        evalWord emptyOracle M [pairWord x r] (B.eval (pairWord x r).length) = some ([b], s, [])) ∧
    (∀ x : Word,
      let good := (wordsOfLen (rLen.eval x.length)).filter fun r =>
        match evalWord emptyOracle M [pairWord x r] (B.eval (pairWord x r).length) with
        | some ([b], _, _) => b == L x
        | _ => false
      2 * 2 ^ (rLen.eval x.length) ≤ 3 * good.length)

/-- Shared helper: wrapping an `InP` decider to run on `fstWord u` of an input `u`. -/
theorem inP_lift_fst {L : Lang} (hL : InP L) :
    ∃ (M : WordProg) (Bm : PolyBound), OracleFree M ∧
      ∀ u : Word, ∃ s ≤ Bm.eval u.length,
        evalWord emptyOracle M [u] (Bm.eval u.length) = some ([L (fstWord u)], s, []) := by
  have hFst : PolyFn fstWord :=
    ⟨.unary .fstW (.var 0), PolyBound.linear 2, rfl, fun u => by
      have hEt := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [u] 0)
      have hle : 1 + unaryOpCost .fstW u + 1 ≤ (PolyBound.linear 2).eval u.length := by
        simp [unaryOpCost, PolyBound.linear, PolyBound.eval]; omega
      exact ⟨_, hle, by simpa [evalUnaryOp] using hEt.2 _ hle⟩⟩
  rcases hL with ⟨p, B, hof, hB⟩
  exact polyFn_comp (f := fun x => [L x]) (g := fstWord) ⟨p, B, hof, hB⟩ hFst

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  rcases hL with ⟨p, B, hof, hB⟩
  refine ⟨.unary .notBit p, B.add (PolyBound.const 4), hof, fun x => ?_⟩
  rcases hB x with ⟨s, hs, hev⟩
  have hEt := evalTo_unary (op := .notBit) (evalTo_of_evalWord hev)
  have hle : s + 0 + 1 ≤ (B.add (PolyBound.const 4)).eval x.length := by
    have h1 := PolyBound.add_le B (PolyBound.const 4) x.length
    have hc := PolyBound.le_const 4 x.length; omega
  exact ⟨s + 0 + 1, hle, by simpa [evalUnaryOp, unaryOpCost, complLang] using hEt.2 _ hle⟩

/-- `InP` is closed under binary Boolean conjunction. -/
theorem inP_and {A B : Lang} (hA : InP A) (hB : InP B) : InP (fun x => A x && B x) := by
  rcases hA with ⟨pA, BA, hofA, hBA⟩; rcases hB with ⟨pB, BB, hofB, hBB⟩
  unfold OracleFree at hofA hofB
  refine ⟨.ite pA pB (.const [false]), (BA.add BB).add (PolyBound.const 8),
    by simp [OracleFree, isOracleFree, hofA, hofB], fun x => ?_⟩
  rcases hBA x with ⟨sA, hsA, hevA⟩
  have ha1 := PolyBound.add_le BA BB x.length
  have ha2 := PolyBound.add_le (BA.add BB) (PolyBound.const 8) x.length
  have hc := PolyBound.le_const 8 x.length
  cases hAx : A x with
  | false =>
      have hite := evalTo_ite_false (t := pB) (evalTo_of_evalWord hevA) (by simp [hAx])
        (evalTo_const emptyOracle [x] [false])
      have hev := hite.2 (((BA.add BB).add (PolyBound.const 8)).eval x.length) (by simp; omega)
      exact ⟨sA + 2 + 1, by omega, by simpa [hAx, List.append_nil] using hev⟩
  | true =>
      rcases hBB x with ⟨sB, hsB, hevB⟩
      have hite := evalTo_ite_true (f := .const [false]) (evalTo_of_evalWord hevA)
        (by simp [hAx]) (evalTo_of_evalWord hevB)
      have hev := hite.2 (((BA.add BB).add (PolyBound.const 8)).eval x.length) (by omega)
      exact ⟨sA + sB + 1, by omega, by simpa [hAx, List.append_nil] using hev⟩

/-- Constant languages belong to `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  ⟨.const [b], PolyBound.const 4, rfl, fun x =>
    ⟨2, by simp [PolyBound.const, PolyBound.eval],
      (evalTo_const emptyOracle [x] [b]).2 _ (by simp [PolyBound.const, PolyBound.eval])⟩⟩

/-- Every language in `P` belongs to `E`. -/
theorem inP_sub_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨p, B, hof, hB⟩; rcases B.le_exp with ⟨c, hc⟩
  exact ⟨p, c, hof, fun x => let ⟨s, hs, hev⟩ := hB x;
    ⟨s, le_trans hs (hc x.length), evalWord_mono (hc x.length) hev⟩⟩

/-- Every language in `E` belongs to `EXP`. -/
theorem inE_sub_inEXP {L : Lang} (hL : InE L) : InEXP L :=
  let ⟨p, c, hof, hc⟩ := hL
  ⟨p, PolyBound.linear c, hof, fun x => by simpa [PolyBound.linear, PolyBound.eval] using hc x⟩

/-- Every language in `P` belongs to `EXP`. -/
theorem inP_sub_inEXP {L : Lang} (hL : InP L) : InEXP L := inE_sub_inEXP (inP_sub_inE hL)

/-- Every language in `P` belongs to `NP`. -/
theorem inP_sub_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases inP_lift_fst hL with ⟨M, Bm, hof, hM⟩
  refine ⟨M, PolyBound.const 0, Bm, hof,
    fun x w _ => let ⟨s, hs, hev⟩ := hM (pairWord x w); ⟨L x, s, hs, by simpa using hev⟩,
    fun x => ⟨fun hLx => let ⟨s, hs, hev⟩ := hM (pairWord x []);
      ⟨[], by simp [PolyBound.const, PolyBound.eval], s, hs, by simpa [hLx] using hev⟩,
      fun ⟨w, _, s, _, hev⟩ => by
        rcases hM (pairWord x w) with ⟨sv, _, hev'⟩
        simp only [fstWord_pairWord] at hev'; rw [hev'] at hev
        exact (by simpa using hev : L x = true ∧ sv = s).1⟩⟩

/-- Every language in `P` belongs to `BPP`. -/
theorem inP_sub_inBPP {L : Lang} (hL : InP L) : InBPP L := by
  rcases inP_lift_fst hL with ⟨M, Bm, hof, hM⟩
  refine ⟨M, PolyBound.const 0, Bm, hof,
    fun x r _ => let ⟨s, hs, hev⟩ := hM (pairWord x r); ⟨L x, s, hs, by simpa using hev⟩,
    fun x => ?_⟩
  rcases hM (pairWord x []) with ⟨sv, _, hev⟩
  simp only [fstWord_pairWord] at hev
  dsimp only
  rw [show (PolyBound.const 0).eval x.length = 0 by simp [PolyBound.const, PolyBound.eval]]
  simp only [wordsOfLen, List.filter_cons, List.filter_nil, hev, beq_self_eq_true, ↓reduceIte,
    List.length_singleton, pow_zero]
  omega

/-- Every finite list language belongs to `InP`. -/
theorem inP_mem_list (ws : List Word) : InP (fun x => ws.contains x) := by
  induction ws with
  | nil => simpa using inP_const false
  | cons w rest ih =>
      rcases ih with ⟨pR, BR, hofR, hBR⟩
      unfold OracleFree at hofR
      let prog : WordProg := .ite (.binary .eqWord (.var 0) (.const w)) (.const [true]) pR
      let B : PolyBound := (BR.add (PolyBound.linear 2)).add (PolyBound.const (2 * w.length + 12))
      refine ⟨prog, B, by simp [OracleFree, prog, isOracleFree, hofR], fun x => ?_⟩
      have heq := evalTo_binary (op := .eqWord) (evalTo_var emptyOracle [x] 0)
        (evalTo_const emptyOracle [x] w)
      simp only [List.getD_cons_zero] at heq
      have ha1 := PolyBound.add_le BR (PolyBound.linear 2) x.length
      have ha2 := PolyBound.add_le (BR.add (PolyBound.linear 2))
        (PolyBound.const (2 * w.length + 12)) x.length
      have hlin : x.length ≤ (PolyBound.linear 2).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]; omega
      have hc := PolyBound.le_const (2 * w.length + 12) x.length
      by_cases hxw : x == w
      · have hite := evalTo_ite_true (f := pR) heq (by simp [evalBinOp, hxw])
          (evalTo_const emptyOracle [x] [true])
        have hle : (1 + (w.length + 1) + binOpCost .eqWord x w + 1) + 2 + 1 ≤ B.eval x.length := by
          simp only [binOpCost]; dsimp only [B]; omega
        refine ⟨_, hle, ?_⟩
        have hmem : (w :: rest).contains x = true := by simp [beq_iff_eq.mp hxw]
        dsimp only; rw [hmem]; simpa [prog, List.append_nil] using hite.2 _ hle
      · rcases hBR x with ⟨sR, hsR, hevR⟩
        have hne : x ≠ w := fun h => hxw (beq_iff_eq.mpr h)
        have hite := evalTo_ite_false (t := .const [true]) heq
          (by simp [evalBinOp, beq_eq_false_iff_ne.mpr hne]) (evalTo_of_evalWord hevR)
        have hle : (1 + (w.length + 1) + binOpCost .eqWord x w + 1) + sR + 1 ≤ B.eval x.length := by
          simp only [binOpCost]; dsimp only [B]; omega
        refine ⟨_, hle, ?_⟩
        have hmem : (w :: rest).contains x = rest.contains x := by
          simp [hne]
        dsimp only; rw [hmem]; simpa [prog, List.append_nil] using hite.2 _ hle

/-- Threshold length test `{x | N ≤ x.length}` belongs to `InP`. -/
theorem inP_length_ge (N : Nat) : InP (fun x => decide (N ≤ x.length)) := by
  let prog : WordProg :=
    .unary .isNil (.loopBits (.var 0) (.const (tallyWord N)) (.unary .tailW (.var 1)))
  refine ⟨prog, PolyBound.linear 6 |>.add (PolyBound.const (N + 12)), rfl, fun x => ?_⟩
  have hloop : ∀ (ws acc : Word),
      EvalLoopTo emptyOracle (.unary .tailW (.var 1)) [x] ws acc (acc.drop ws.length)
        (2 * ws.length) [] := by
    intro ws; induction ws with
    | nil => intro acc; simpa using evalLoopTo_nil emptyOracle (.unary .tailW (.var 1)) [x] acc
    | cons b bs ih =>
        intro acc
        have hst := evalTo_unary (op := .tailW) (evalTo_var emptyOracle ([b] :: acc :: [x]) 1)
        have h2 := ih acc.tail
        have hdrop : acc.tail.drop bs.length = acc.drop (b :: bs).length := by
          cases acc <;> simp
        rw [hdrop] at h2
        have hc := evalLoopTo_cons (by simpa [evalUnaryOp, unaryOpCost] using hst) h2
        simpa [List.length_cons, Nat.mul_succ, Nat.add_comm] using hc
  have hEt := evalTo_unary (op := .isNil)
    (evalTo_loopBits (evalTo_var emptyOracle [x] 0)
      (evalTo_const emptyOracle [x] (tallyWord N)) (hloop x (tallyWord N)))
  have hisNil : ((tallyWord N).drop x.length).isEmpty = decide (N ≤ x.length) := by
    apply Bool.eq_iff_iff.mpr
    simp
  have ha := PolyBound.add_le (PolyBound.linear 6) (PolyBound.const (N + 12)) x.length
  have hlin : 2 * x.length ≤ (PolyBound.linear 6).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]; omega
  have hc := PolyBound.le_const (N + 12) x.length
  have hle : (1 + ((tallyWord N).length + 1) + 2 * x.length + 1) + 0 + 1 ≤
      ((PolyBound.linear 6).add (PolyBound.const (N + 12))).eval x.length := by
    simp only [tallyWord_length]; omega
  exact ⟨_, hle, by simpa [prog, evalUnaryOp, unaryOpCost, hisNil, List.append_nil] using hEt.2 _ hle⟩

/-! ### Total Computable & Kleene Normal-Form Recursive Functions (`RecFn`) -/

/-- An oracle-free `WordProg` is total if it halts in finitely many steps on every input word. -/
def TotalProg (p : WordProg) : Prop :=
  OracleFree p ∧ ∀ x : Word, ∃ fuel v s, evalWord emptyOracle p [x] fuel = some (v, s, [])

/-- A language is computable (decidable) if decided by a halting oracle-free `WordProg`. -/
def ComputableLang (L : Lang) : Prop :=
  ∃ p : WordProg, OracleFree p ∧
    ∀ x : Word, ∃ fuel s, evalWord emptyOracle p [x] fuel = some ([L x], s, [])

/-- Every language in `EXP` is computable. -/
theorem inEXP_implies_computableLang {L : Lang} (hL : InEXP L) : ComputableLang L :=
  let ⟨p, B, hof, hB⟩ := hL
  ⟨p, hof, fun x => let ⟨s, _, hev⟩ := hB x; ⟨2 ^ B.eval x.length, s, hev⟩⟩

/-- Kleene normal-form total recursive function (`RecFn`): an oracle-free total search predicate
`pred` on `pairWord x cand` that accepts at least one dyadic candidate for every `x`, paired with
an oracle-free total extractor `extract` returning `f x` from `pairWord x (least witness)`. -/
def RecFn (f : Word → Word) : Prop :=
  ∃ (pred extract : WordProg), TotalProg pred ∧ TotalProg extract ∧
    ∀ x : Word, ∃ k : Nat,
      (∃ f₁ v₁ s₁,
        evalWord emptyOracle pred [pairWord x (ofDyadicIdx k)] f₁ = some (v₁, s₁, []) ∧
        headBool v₁ = true) ∧
      (∀ j < k, ∀ f₀ v₀ s₀,
        evalWord emptyOracle pred [pairWord x (ofDyadicIdx j)] f₀ = some (v₀, s₀, []) →
        headBool v₀ = false) ∧
      (∃ f₂ s₂,
        evalWord emptyOracle extract [pairWord x (ofDyadicIdx k)] f₂ = some (f x, s₂, []))

/-- Every polynomial-time computable function is recursive (`PolyFn → RecFn`). -/
theorem polyFn_implies_recFn {f : Word → Word} (hf : PolyFn f) : RecFn f := by
  have hFst : PolyFn fstWord :=
    ⟨.unary .fstW (.var 0), PolyBound.linear 2, rfl, fun u => by
      have hEt := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [u] 0)
      have hle : 1 + unaryOpCost .fstW u + 1 ≤ (PolyBound.linear 2).eval u.length := by
        simp [unaryOpCost, PolyBound.linear, PolyBound.eval]; omega
      exact ⟨_, hle, by simpa [evalUnaryOp] using hEt.2 _ hle⟩⟩
  rcases polyFn_comp hf hFst with ⟨extP, Bext, hofExt, hBext⟩
  refine ⟨.const [true], extP,
    ⟨rfl, fun x => ⟨2, [true], 2, (evalTo_const emptyOracle [x] [true]).2 2 (le_refl 2)⟩⟩,
    ⟨hofExt, fun u => let ⟨s, _, h⟩ := hBext u; ⟨Bext.eval u.length, _, s, h⟩⟩,
    fun x => ⟨0, ⟨2, [true], 2, (evalTo_const emptyOracle _ [true]).2 2 (le_refl 2), rfl⟩,
      fun _ hj => absurd hj (Nat.not_lt_zero _), ?_⟩⟩
  rcases hBext (pairWord x (ofDyadicIdx 0)) with ⟨s, _, hev⟩
  exact ⟨Bext.eval (pairWord x (ofDyadicIdx 0)).length, s, by simpa using hev⟩

/-- Unbounded effective witness search (`μ`-minimization): any total oracle-free `WordProg`
`pred` deciding an inhabited binary relation `R` yields a `RecFn` minimal dyadic witness finder. -/
theorem recFn_of_total_search {R : Word → Word → Bool}
    (pred : WordProg) (hTot : TotalProg pred)
    (hpred : ∀ x y : Word, ∃ fuel s,
      evalWord emptyOracle pred [pairWord x y] fuel = some ([R x y], s, []))
    (hinh : ∀ x : Word, ∃ y : Word, R x y = true) :
    ∃ f : Word → Word, RecFn f ∧ ∀ x : Word, R x (f x) = true := by
  classical
  have hex : ∀ x : Word, ∃ k : Nat, R x (ofDyadicIdx k) = true := fun x =>
    let ⟨y, hy⟩ := hinh x; ⟨dyadicIdx y, by simpa using hy⟩
  let f : Word → Word := fun x => ofDyadicIdx (Nat.find (hex x))
  have hSndTot : TotalProg (.unary .sndW (.var 0)) :=
    ⟨rfl, fun u => ⟨u.length + 2, sndWord u, 1 + u.length + 1, by
      have hEt := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [u] 0)
      simpa [List.getD_cons_zero, evalUnaryOp, unaryOpCost] using hEt.2 (u.length + 2)
        (by simp [unaryOpCost]; omega)⟩⟩
  refine ⟨f, ⟨pred, .unary .sndW (.var 0), hTot, hSndTot, fun x => ?_⟩,
    fun x => Nat.find_spec (hex x)⟩
  set k := Nat.find (hex x)
  refine ⟨k, ?_, ?_, ?_⟩
  · rcases hpred x (ofDyadicIdx k) with ⟨fl, s, hev⟩
    exact ⟨fl, [R x (ofDyadicIdx k)], s, hev, by simp [k, Nat.find_spec (hex x)]⟩
  · intro j hj f₀ v₀ s₀ hev₀
    rcases hpred x (ofDyadicIdx j) with ⟨fl, s, hev⟩
    rcases evalWord_det hev₀ hev with ⟨rfl, _, _⟩
    have hfalse : R x (ofDyadicIdx j) ≠ true := Nat.find_min (hex x) hj
    cases hR : R x (ofDyadicIdx j) with
    | false => rfl
    | true => exact absurd hR hfalse
  · refine ⟨(pairWord x (ofDyadicIdx k)).length + 2, 1 + (pairWord x (ofDyadicIdx k)).length + 1, ?_⟩
    have hEt := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [pairWord x (ofDyadicIdx k)] 0)
    simpa [f, k, List.getD_cons_zero, evalUnaryOp, unaryOpCost] using
      hEt.2 ((pairWord x (ofDyadicIdx k)).length + 2) (by simp [unaryOpCost]; omega)

private def clampProg (k : Nat) : WordProg → WordProg
  | .var idx => if idx ≤ k then .var idx else .const []
  | .const w => .const w
  | .unary op e => .unary op (clampProg k e)
  | .binary op e₁ e₂ => .binary op (clampProg k e₁) (clampProg k e₂)
  | .ite c t f => .ite (clampProg k c) (clampProg k t) (clampProg k f)
  | .letE v b => .letE (clampProg k v) (clampProg (k + 1) b)
  | .loopBits xs i st => .loopBits (clampProg k xs) (clampProg k i) (clampProg (k + 2) st)
  | .oracleQuery q => .oracleQuery (clampProg k q)
  | .simClocked c d a b =>
      .simClocked (clampProg k c) (clampProg k d) (clampProg k a) (clampProg k b)

/-- Pre-composing a `RecFn` with a `PolyFn` yields a `RecFn`. -/
theorem recFn_comp_polyFn {f g : Word → Word} (hf : RecFn f) (hg : PolyFn g) :
    RecFn (fun x => f (g x)) := by
  rcases hf with ⟨pred, ext, ⟨hofP, hTotP⟩, ⟨hofE, hTotE⟩, hspec⟩
  rcases hg with ⟨pg, Bg, hofG, hBg⟩
  rcases Bg.le_clockP with ⟨kg, hkg⟩
  have hMap : PolyFn (fun u => pairWord (g (fstWord u)) (sndWord u)) := by
    have hFst : PolyFn fstWord :=
      ⟨.unary .fstW (.var 0), PolyBound.linear 2, rfl, fun u => by
        have hEt := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [u] 0)
        have hle : 1 + unaryOpCost .fstW u + 1 ≤ (PolyBound.linear 2).eval u.length := by
          simp [unaryOpCost, PolyBound.linear, PolyBound.eval]; omega
        exact ⟨_, hle, by simpa [evalUnaryOp] using hEt.2 _ hle⟩⟩
    rcases polyFn_comp ⟨pg, Bg, hofG, hBg⟩ hFst with ⟨pGF, BGF, hofGF, hBGF⟩
    rcases PolyFn.length_bound ⟨pGF, BGF, hofGF, hBGF⟩ with ⟨LGF, hLGF⟩
    unfold OracleFree at hofGF
    let prog : WordProg := .binary .pairW pGF (.unary .sndW (.var 0))
    let B : PolyBound :=
      ((BGF.add (LGF.scale 2)).add (PolyBound.linear 4)).add (PolyBound.const 12)
    refine ⟨prog, B, by simp [OracleFree, prog, isOracleFree, hofGF], fun u => ?_⟩
    rcases hBGF u with ⟨s1, hs1, hev1⟩
    have h2 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [u] 0)
    have hbin := evalTo_binary (op := .pairW) (evalTo_of_evalWord hev1) h2
    have hle : s1 + (1 + unaryOpCost .sndW u + 1) +
        binOpCost .pairW (g (fstWord u)) (sndWord u) + 1 ≤ B.eval u.length := by
      have ha1 := PolyBound.add_le BGF (LGF.scale 2) u.length
      have hsc := PolyBound.scale_eval 2 LGF u.length
      have ha2 := PolyBound.add_le (BGF.add (LGF.scale 2)) (PolyBound.linear 4) u.length
      have ha3 := PolyBound.add_le ((BGF.add (LGF.scale 2)).add (PolyBound.linear 4))
        (PolyBound.const 12) u.length
      have hlin : 2 * u.length ≤ (PolyBound.linear 4).eval u.length := by
        simp [PolyBound.linear, PolyBound.eval]; omega
      have hc := PolyBound.le_const 12 u.length
      have hgl := hLGF u; have hsl := sndWord_length_le u
      simp only [unaryOpCost, binOpCost]; dsimp only [B]; omega
    exact ⟨_, hle, by simpa [prog, evalUnaryOp, evalBinOp, List.append_nil] using hbin.2 _ hle⟩
  have hofClamp : ∀ k p, isOracleFree (clampProg k p) = isOracleFree p := by
    intro k p; induction p generalizing k with
    | var idx => by_cases h : idx ≤ k <;> simp [clampProg, h, isOracleFree]
    | const _ | oracleQuery _ => rfl
    | unary _ _ ih => exact ih k
    | binary _ _ _ ih1 ih2 => simp [clampProg, isOracleFree, ih1, ih2]
    | ite _ _ _ ih1 ih2 ih3 => simp [clampProg, isOracleFree, ih1, ih2, ih3]
    | letE _ _ ih1 ih2 => simp [clampProg, isOracleFree, ih1, ih2]
    | loopBits _ _ _ ih1 ih2 ih3 => simp [clampProg, isOracleFree, ih1, ih2, ih3]
    | simClocked _ _ _ _ ih1 ih2 ih3 ih4 => simp [clampProg, isOracleFree, ih1, ih2, ih3, ih4]
  have hclampEq : ∀ n : Nat,
      (∀ O p pre suf fuel, 2 * fuel ≤ n → pre.length > 0 →
        evalWord O (clampProg (pre.length - 1) p) (pre ++ suf) fuel = evalWord O p pre fuel) ∧
      (∀ O step pre suf ws acc rem, 2 * rem + 1 ≤ n → pre.length > 0 →
        evalLoop O (clampProg (pre.length + 1) step) (pre ++ suf) ws acc rem =
          evalLoop O step pre ws acc rem) := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
        have ihW := fun a (ha : 2 * a < n) => (ih (2 * a) ha).1
        have ihL := fun a (ha : 2 * a + 1 < n) => (ih (2 * a + 1) ha).2
        constructor
        · intro O p pre suf fuel hn hpos
          cases fuel with
          | zero => simp [evalWord]
          | succ f =>
              cases p with
              | var idx =>
                  simp only [clampProg]
                  by_cases hle : idx ≤ pre.length - 1
                  · simp only [hle, ↓reduceIte, evalWord]; congr 2
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left (by omega)]
                  · simp only [hle, ↓reduceIte, evalWord, List.length_nil, Nat.zero_add,
                      Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]; congr 2
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              | const _ => simp [clampProg, evalWord]
              | unary _ e =>
                  simp only [clampProg, evalWord]; rw [ihW f (by omega) O e pre suf f (le_refl _) hpos]
              | binary _ e₁ e₂ =>
                  simp only [clampProg, evalWord]; rw [ihW f (by omega) O e₁ pre suf f (le_refl _) hpos]
                  rcases evalWord O e₁ pre f with _ | ⟨v1, s1, qs1⟩
                  · rfl
                  · dsimp only; rw [ihW (f - s1) (by omega) O e₂ pre suf (f - s1) (le_refl _) hpos]
              | ite c t fE =>
                  simp only [clampProg, evalWord]; rw [ihW f (by omega) O c pre suf f (le_refl _) hpos]
                  rcases evalWord O c pre f with _ | ⟨v1, s1, qs1⟩
                  · rfl
                  · dsimp only; cases headBool v1
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [ihW (f - s1) (by omega) O fE pre suf (f - s1) (le_refl _) hpos]
                    · simp only [↓reduceIte]
                      rw [ihW (f - s1) (by omega) O t pre suf (f - s1) (le_refl _) hpos]
              | letE vE bE =>
                  simp only [clampProg, evalWord]; rw [ihW f (by omega) O vE pre suf f (le_refl _) hpos]
                  rcases evalWord O vE pre f with _ | ⟨v1, s1, qs1⟩
                  · rfl
                  · dsimp only
                    have h1 := ihW (f - s1) (by omega) O bE (v1 :: pre) suf (f - s1) (le_refl _) (by simp)
                    have hlen : (v1 :: pre).length - 1 = pre.length - 1 + 1 := by simp; omega
                    rw [hlen] at h1; simp only [List.cons_append] at h1 ⊢; rw [h1]
              | loopBits xs init step =>
                  simp only [clampProg, evalWord]; rw [ihW f (by omega) O xs pre suf f (le_refl _) hpos]
                  rcases h1 : evalWord O xs pre f with _ | ⟨v1, s1, qs1⟩
                  · rfl
                  · dsimp only
                    rw [ihW (f - s1) (by omega) O init pre suf (f - s1) (le_refl _) hpos]
                    rcases h2 : evalWord O init pre (f - s1) with _ | ⟨v2, s2, qs2⟩
                    · rfl
                    · dsimp only
                      have hs1 := evalWord_steps_bounds h1; have hs2 := evalWord_steps_bounds h2
                      have h3 := ihL (f - s1 - s2) (by omega) O step pre suf v1 v2 (f - s1 - s2)
                        (le_refl _) hpos
                      have hidx : pre.length - 1 + 2 = pre.length + 1 := by omega
                      rw [hidx, h3]
              | oracleQuery q =>
                  simp only [clampProg, evalWord]; rw [ihW f (by omega) O q pre suf f (le_refl _) hpos]
              | simClocked cE dE aE bE =>
                  simp only [clampProg, evalWord]; rw [ihW f (by omega) O cE pre suf f (le_refl _) hpos]
                  rcases evalWord O cE pre f with _ | ⟨v1, s1, qs1⟩
                  · rfl
                  · dsimp only
                    rw [ihW (f - s1) (by omega) O dE pre suf (f - s1) (le_refl _) hpos]
                    rcases evalWord O dE pre (f - s1) with _ | ⟨v2, s2, qs2⟩
                    · rfl
                    · dsimp only
                      rw [ihW (f - s1 - s2) (by omega) O aE pre suf (f - s1 - s2) (le_refl _) hpos]
                      rcases evalWord O aE pre (f - s1 - s2) with _ | ⟨v3, s3, qs3⟩
                      · rfl
                      · dsimp only
                        rw [ihW (f - s1 - s2 - s3) (by omega) O bE pre suf (f - s1 - s2 - s3)
                          (le_refl _) hpos]
        · intro O step pre suf ws acc rem hn hpos
          cases ws with
          | nil => simp [evalLoop]
          | cons b bs =>
              simp only [evalLoop]
              have h1 := ihW rem (by omega) O step ([b] :: acc :: pre) suf rem (le_refl _) (by simp)
              have hlen : ([b] :: acc :: pre).length - 1 = pre.length + 1 := by simp
              rw [hlen] at h1; simp only [List.cons_append] at h1; rw [h1]
              rcases evalWord O step ([b] :: acc :: pre) rem with _ | ⟨v1, s1, qs1⟩
              · rfl
              · dsimp only; split_ifs with hst
                · rw [ihL (rem - s1) (by omega) O step pre suf bs v1 (rem - s1) (le_refl _) hpos]
                · rfl
  rcases hMap with ⟨pM, BM, hofM, hBM⟩
  let pred' : WordProg := .letE pM (clampProg 0 pred)
  let ext' : WordProg := .letE pM (clampProg 0 ext)
  have hofP' : OracleFree pred' := by
    unfold OracleFree at hofM hofP ⊢
    simp [pred', isOracleFree, hofM, hofClamp, hofP]
  have hofE' : OracleFree ext' := by
    unfold OracleFree at hofM hofE ⊢
    simp [ext', isOracleFree, hofM, hofClamp, hofE]
  have hRunComp : ∀ (body : WordProg) (u v : Word) (fl s : Nat),
      evalWord emptyOracle body [pairWord (g (fstWord u)) (sndWord u)] fl = some (v, s, []) →
      ∃ fl' s', evalWord emptyOracle (.letE pM (clampProg 0 body)) [u] fl' = some (v, s', []) := by
    intro body u v fl s hev
    rcases hBM u with ⟨sm, _, hevm⟩
    have hEtB : EvalTo emptyOracle (clampProg 0 body) [pairWord (g (fstWord u)) (sndWord u), u] v s [] := by
      have h0 := evalTo_of_evalWord hev
      refine ⟨h0.1, fun fuel hf => ?_⟩
      have hc := (hclampEq (2 * fuel)).1 emptyOracle body
        [pairWord (g (fstWord u)) (sndWord u)] [u] fuel (le_refl _) (by simp)
      simpa using hc.trans (h0.2 fuel hf)
    have hEt := evalTo_letE (evalTo_of_evalWord hevm) hEtB
    exact ⟨sm + s + 1, sm + s + 1, by simpa [List.append_nil] using hEt.2 _ (le_refl _)⟩
  have hRunBack : ∀ (body : WordProg) (u v : Word) (fl s : Nat),
      evalWord emptyOracle (.letE pM (clampProg 0 body)) [u] fl = some (v, s, []) →
      ∃ fl' s', evalWord emptyOracle body [pairWord (g (fstWord u)) (sndWord u)] fl' = some (v, s', []) := by
    intro body u v fl s hev
    cases fl with
    | zero => simp [evalWord] at hev
    | succ f =>
        simp only [evalWord] at hev
        rcases h1 : evalWord emptyOracle pM [u] f with _ | ⟨v1, s1, qs1⟩
        · rw [h1] at hev; cases hev
        · rw [h1] at hev; dsimp only at hev
          rcases hBM u with ⟨sm, _, hevm⟩
          rcases evalWord_det h1 hevm with ⟨rfl, _, _⟩
          rcases h2 : evalWord emptyOracle (clampProg 0 body)
              [pairWord (g (fstWord u)) (sndWord u), u] (f - s1) with _ | ⟨v2, s2, qs2⟩
          · rw [h2] at hev; cases hev
          · rw [h2] at hev; dsimp only at hev; split_ifs at hev with hle
            simp only [Option.some.injEq, Prod.mk.injEq, List.append_eq_nil_iff] at hev
            rcases hev with ⟨rfl, rfl, _, rfl⟩
            have hc := (hclampEq (2 * (f - s1))).1 emptyOracle body
              [pairWord (g (fstWord u)) (sndWord u)] [u] (f - s1) (le_refl _) (by simp)
            exact ⟨f - s1, s2, by simpa using hc.symm.trans h2⟩
  refine ⟨pred', ext',
    ⟨hofP', fun u => let ⟨fl, v, s, h⟩ := hTotP _; let ⟨fl', s', h'⟩ := hRunComp pred u v fl s h; ⟨fl', v, s', h'⟩⟩,
    ⟨hofE', fun u => let ⟨fl, v, s, h⟩ := hTotE _; let ⟨fl', s', h'⟩ := hRunComp ext u v fl s h; ⟨fl', v, s', h'⟩⟩,
    fun x => ?_⟩
  rcases hspec (g x) with ⟨k, ⟨f1, v1, s1, h1, hhd1⟩, hmin, ⟨f2, s2, h2⟩⟩
  refine ⟨k, ?_, ?_, ?_⟩
  · rcases hRunComp pred (pairWord x (ofDyadicIdx k)) v1 f1 s1 (by simpa using h1) with ⟨fl', s', h'⟩
    exact ⟨fl', v1, s', h', hhd1⟩
  · intro j hj f0 v0 s0 hev0
    rcases hRunBack pred (pairWord x (ofDyadicIdx j)) v0 f0 s0 hev0 with ⟨fl', s', h'⟩
    exact hmin j hj fl' v0 s' (by simpa using h')
  · rcases hRunComp ext (pairWord x (ofDyadicIdx k)) (f (g x)) f2 s2 (by simpa using h2) with ⟨fl', s', h'⟩
    exact ⟨fl', s', h'⟩

/-! ### Non-Uniform Circuits (`BoolCircuit`, `HasCircuitSize`, `IsHardOnSlice`, `InPPoly`) -/

/-- Gate of a non-uniform `n`-input Boolean circuit. -/
inductive BoolGate (n : Nat) : Type where
  -- Input wire `i : Fin n`.
  | input (i : Fin n)
  -- Constant Boolean gate.
  | const (b : Bool)
  -- Negation of an earlier gate `u`.
  | not (u : Nat)
  -- Conjunction of two earlier gates `u, v`.
  | and (u v : Nat)
  -- Disjunction of two earlier gates `u, v`.
  | or (u v : Nat)
  deriving DecidableEq, Repr

/-- Concrete non-uniform Boolean circuit on `n` input bits. -/
structure BoolCircuit (n : Nat) where
  -- Topologically ordered gate list.
  gates : List (BoolGate n)
  -- Output gate index.
  out : Nat
  deriving DecidableEq, Repr

/-- Evaluate a single `BoolGate n`. -/
def evalBoolGate {n : Nat} (x : Fin n → Bool) (vals : List Bool) : BoolGate n → Bool
  | .input i => x i
  | .const b => b
  | .not u => !(vals.getD u false)
  | .and u v => vals.getD u false && vals.getD v false
  | .or u v => vals.getD u false || vals.getD v false

/-- Evaluate a gate list sequentially. -/
def evalBoolGates {n : Nat} (x : Fin n → Bool) : List (BoolGate n) → List Bool → List Bool
  | [], vals => vals
  | g :: gs, vals => evalBoolGates x gs (vals ++ [evalBoolGate x vals g])

/-- Boolean function computed by a `BoolCircuit n`. -/
def BoolCircuit.eval {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  (evalBoolGates x C.gates []).getD C.out false

/-- Gate count (size) of a `BoolCircuit n`. -/
def BoolCircuit.size {n : Nat} (C : BoolCircuit n) : Nat := C.gates.length

/-- Language `L` has an `n`-input Boolean circuit of size at most `s`. -/
def HasCircuitSize (L : Lang) (n s : Nat) : Prop :=
  ∃ C : BoolCircuit n, C.size ≤ s ∧ ∀ x : Fin n → Bool, C.eval x = L (List.ofFn x)

/-- Slice hardness: `L` has no `n`-input circuit of size at most `s`. -/
def IsHardOnSlice (L : Lang) (n s : Nat) : Prop := ¬ HasCircuitSize L n s

/-- Non-uniform polynomial-size circuit class: `L` has circuits of size `n^c + c` for all `n`. -/
def HasPolyCircuits (L : Lang) : Prop :=
  ∃ c : Nat, ∀ n : Nat, HasCircuitSize L n (n ^ c + c)

/-- Infinitely-often circuit hardness: for every `c` and `m`, some slice `n ≥ m` is hard for `n^c + c`. -/
def IsIOHardForCircuits (L : Lang) : Prop :=
  ∀ c m : Nat, ∃ n : Nat, m ≤ n ∧ IsHardOnSlice L n (n ^ c + c)

/-- Almost-everywhere circuit hardness: for every `c`, all sufficiently large slices are hard. -/
def IsAEHardForCircuits (L : Lang) : Prop :=
  ∀ c : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → IsHardOnSlice L n (n ^ c + c)

/-- Exact negation characterization of `HasPolyCircuits`. -/
theorem not_hasPolyCircuits_iff (L : Lang) :
    ¬ HasPolyCircuits L ↔ ∀ c : Nat, ∃ n : Nat, IsHardOnSlice L n (n ^ c + c) := by
  unfold HasPolyCircuits IsHardOnSlice; push Not; rfl

/-- Almost-everywhere circuit hardness implies infinitely-often circuit hardness. -/
theorem aeHard_implies_ioHard {L : Lang} (h : IsAEHardForCircuits L) : IsIOHardForCircuits L :=
  fun c m => let ⟨n₀, hn₀⟩ := h c; ⟨max n₀ m, le_max_right _ _, hn₀ _ (le_max_left _ _)⟩

/-- Infinitely-often circuit hardness refutes `HasPolyCircuits`. -/
theorem ioHard_implies_not_hasPolyCircuits {L : Lang} (h : IsIOHardForCircuits L) :
    ¬ HasPolyCircuits L :=
  (not_hasPolyCircuits_iff L).mpr fun c => let ⟨n, _, hn⟩ := h c 0; ⟨n, hn⟩

/-- Non-uniform polynomial-time advice class `P/poly` over clocked `WordProg`s. -/
def InPPoly (L : Lang) : Prop :=
  ∃ (p : WordProg) (B Ladv : PolyBound) (adv : Nat → Word), OracleFree p ∧
    (∀ n : Nat, (adv n).length ≤ Ladv.eval n) ∧
    ∀ x : Word, ∃ s ≤ B.eval (pairWord x (adv x.length)).length,
      evalWord emptyOracle p [pairWord x (adv x.length)]
        (B.eval (pairWord x (adv x.length)).length) = some ([L x], s, [])

/-- Every language in `P` belongs to `P/poly`. -/
theorem inP_sub_inPPoly {L : Lang} (hL : InP L) : InPPoly L :=
  let ⟨M, Bm, hof, hM⟩ := inP_lift_fst hL
  ⟨M, Bm, PolyBound.const 0, fun _ => [], hof, fun _ => Nat.zero_le _,
    fun x => let ⟨s, hs, hev⟩ := hM (pairWord x []); ⟨s, hs, by simpa using hev⟩⟩

/-! ### Tally Languages, Sparse Languages & Polynomial Reductions -/

/-- A tally language accepts only strings over `{true}^*`. -/
def IsTally (L : Lang) : Prop := ∀ x : Word, L x = true → ∀ b ∈ x, b = true

/-- A sparse language has polynomially many accepted strings of each length `n`. -/
def IsSparse (L : Lang) : Prop :=
  ∃ B : PolyBound, ∀ n : Nat, ((wordsOfLen n).filter fun x => L x).length ≤ B.eval n

/-- Every tally language is sparse (at most `1` accepted word per length `n`). -/
theorem isTally_implies_isSparse {L : Lang} (hT : IsTally L) : IsSparse L := by
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  have hsub : ∀ w ∈ (wordsOfLen n).filter (fun x => L x), w = tallyWord n := by
    intro w hw; rcases List.mem_filter.mp hw with ⟨hm, hLw⟩
    rw [← mem_wordsOfLen.mp hm]
    exact eq_tallyWord_of_isTallyWord ((isTallyWord_iff w).mpr (hT w hLw))
  have hnd : ((wordsOfLen n).filter (fun x => L x)).Nodup :=
    (wordsOfLen_nodup n).filter _
  have hle1 : ((wordsOfLen n).filter (fun x => L x)).length ≤ 1 := by
    cases hfl : (wordsOfLen n).filter (fun x => L x) with
    | nil => simp
    | cons a tl =>
        cases tl with
        | nil => simp
        | cons b rest =>
            have ha := hsub a (by rw [hfl]; simp); have hb := hsub b (by rw [hfl]; simp)
            rw [hfl] at hnd
            exact absurd (ha.trans hb.symm)
              (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self))
  have hc := PolyBound.le_const 1 n; omega

/-- Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) (f : Word → Word) : Prop :=
  PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A (fun x => x) :=
  ⟨polyFn_id, fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {A B C : Lang} {f g : Word → Word}
    (h1 : PolyManyOneRed A B f) (h2 : PolyManyOneRed B C g) :
    PolyManyOneRed A C (fun x => g (f x)) :=
  ⟨polyFn_comp h2.1 h1.1, fun x => (h1.2 x).trans (h2.2 (f x))⟩

/-- `InP` is closed downward under polynomial-time many-one reductions. -/
theorem inP_closed_polyManyOneRed {A B : Lang} {f : Word → Word}
    (hred : PolyManyOneRed A B f) (hB : InP B) : InP A := by
  rcases hB with ⟨pB, BB, hofB, hBB⟩
  rcases polyFn_comp (f := fun y => [B y]) (g := f) ⟨pB, BB, hofB, hBB⟩ hred.1 with ⟨p, Bp, hof, hBp⟩
  exact ⟨p, Bp, hof, fun x => by simpa [hred.2 x] using hBp x⟩

/-- Polynomial-time Turing reducibility `A ≤_T^p B`. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ (p : WordProg) (Bnd : PolyBound),
    ∀ x : Word, ∃ s qs, s ≤ Bnd.eval x.length ∧
      evalWord B p [x] (Bnd.eval x.length) = some ([A x], s, qs)

/-- Every polynomial-time many-one reduction induces a polynomial-time Turing reduction. -/
theorem polyManyOneRed_implies_polyTuringRed {A B : Lang} {f : Word → Word}
    (h : PolyManyOneRed A B f) : PolyTuringRed A B := by
  rcases h with ⟨⟨pf, Bf, hof, hBf⟩, hred⟩
  refine ⟨.oracleQuery pf, Bf.add (PolyBound.const 4), fun x => ?_⟩
  rcases hBf x with ⟨s, hs, hev⟩
  have hEt := evalTo_oracleQuery (evalTo_of_evalWord (evalWord_oracleFree_ext (O₂ := B) hof hev).2)
  have hle : s + 1 ≤ (Bf.add (PolyBound.const 4)).eval x.length := by
    have ha := PolyBound.add_le Bf (PolyBound.const 4) x.length
    have hc := PolyBound.le_const 4 x.length; omega
  exact ⟨s + 1, [f x], hle, by rw [hred x]; simpa using hEt.2 _ hle⟩

/-! ## Section 4: Uniformly Hard Languages, `P`-Bi-Immunity & Complexity Cores -/

/-- Canonical partial clocked `P`-machine evaluator indexed by a description word `desc`:
returns `some (headBool v)` if `decodeProgW (fstWord desc)` is oracle-free and halts within
`clockP (sndWord desc).length x.length` steps, and `none` otherwise. -/
def clockedPPartialW (desc x : Word) : Option Bool :=
  let prog := decodeProgW (fstWord desc)
  let deg := (sndWord desc).length
  if isOracleFree prog then
    match evalWord emptyOracle prog [x] (clockP deg x.length) with
    | none => none
    | some (v, _, _) => some (headBool v)
  else none

/-- Total clocked `P`-machine decision family indexed by description words `desc : Word`. -/
def clockedPRunW (desc x : Word) : Bool := (clockedPPartialW desc x).getD false

/-- Total clocked `P`-machine decision family indexed by `i : Nat` via `ofDyadicIdx i`. -/
def clockedPRun (i : Nat) (x : Word) : Bool := clockedPRunW (ofDyadicIdx i) x

/-- Canonical description word packing `(p, d)` for `clockedPRunW`. -/
def packClockedDesc (p : WordProg) (d : Nat) : Word :=
  pairWord (encodeProgW p) (tallyWord d)

/-- Exact evaluation of `clockedPPartialW` on `packClockedDesc p d`. -/
theorem clockedPPartialW_pack (p : WordProg) (d : Nat) (x : Word) (hof : OracleFree p) :
    clockedPPartialW (packClockedDesc p d) x =
      match evalWord emptyOracle p [x] (clockP d x.length) with
      | none => none
      | some (v, _, _) => some (headBool v) := by
  simp [clockedPPartialW, packClockedDesc, OracleFree] at hof ⊢; simp [hof]

/-- The halting acceptance set `{x | clockedPPartialW desc x = some want}` belongs to `InP`. -/
theorem inP_clockedPPartialW_eq_some (desc : Word) (want : Bool) :
    InP (fun x => clockedPPartialW desc x == some want) := by
  let prog := decodeProgW (fstWord desc)
  let d := (sndWord desc).length
  rcases clockCapProg_spec d with ⟨Bcap, hBcap⟩
  let checkBit : WordProg :=
    if want then .unary .notBit (.unary .notBit (.unary .tailW (.var 0)))
    else .unary .notBit (.unary .tailW (.var 0))
  let decProg : WordProg :=
    .letE (.simClocked (.const (fstWord desc)) (.const (sndWord desc)) (.var 0) (clockCapProg d))
      (.ite (.unary .headBit (.var 0)) checkBit (.const [false]))
  have hof : OracleFree decProg := by
    have hofC : OracleFree checkBit := by cases want <;> rfl
    simp only [OracleFree, decProg, isOracleFree, Bool.and_eq_true]
    exact ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, clockCapProg_oracleFree d⟩, ⟨⟨trivial, hofC⟩, trivial⟩⟩
  let Bdec : PolyBound :=
    ((Bcap.add ⟨1, d⟩).add (PolyBound.linear 2)).add
      (PolyBound.const ((fstWord desc).length + 3 * d + 40))
  refine ⟨decProg, Bdec, hof, fun x => ?_⟩
  rcases hBcap x [] with ⟨capW, scap, hscap, hcapLen, hEtCap⟩
  have hEtSim := evalTo_simClocked (evalTo_const emptyOracle [x] (fstWord desc))
    (evalTo_const emptyOracle [x] (sndWord desc)) (evalTo_var emptyOracle [x] 0) hEtCap
  simp only [List.getD_cons_zero] at hEtSim
  have hcp_le : clockP d x.length ≤ (⟨1, d⟩ : PolyBound).eval x.length + d := by
    simp [clockP, PolyBound.eval]
  have hbase_le : ((fstWord desc).length + 1) + (d + 1) + 1 + scap +
      (clockP d x.length + x.length + 1) + 1 + 20 ≤ Bdec.eval x.length := by
    have ha1 := PolyBound.add_le Bcap ⟨1, d⟩ x.length
    have ha2 := PolyBound.add_le (Bcap.add ⟨1, d⟩) (PolyBound.linear 2) x.length
    have ha3 := PolyBound.add_le ((Bcap.add ⟨1, d⟩).add (PolyBound.linear 2))
      (PolyBound.const ((fstWord desc).length + 3 * d + 40)) x.length
    have hlin : x.length ≤ (PolyBound.linear 2).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    have hc := PolyBound.le_const ((fstWord desc).length + 3 * d + 40) x.length
    dsimp only [Bdec]; omega
  unfold clockedPPartialW; dsimp only
  by_cases hofp : isOracleFree prog = true
  · dsimp only [prog] at hofp
    cases hevp : evalWord emptyOracle (decodeProgW (fstWord desc)) [x]
        (clockP (sndWord desc).length x.length) with
    | none =>
        have hout : (if clockP (sndWord desc).length x.length ≤ capW.length then
            if isOracleFree (decodeProgW (fstWord desc)) then
              match evalWord emptyOracle (decodeProgW (fstWord desc)) [x]
                  (clockP (sndWord desc).length x.length) with
              | none => [false] | some (vr, _, _) => true :: vr
            else [false]
          else []) = [false] := by simp [d, hcapLen, hofp, hevp]
        rw [hout] at hEtSim
        have hlet := evalTo_letE hEtSim (evalTo_ite_false (t := checkBit)
          (evalTo_unary (op := .headBit) (evalTo_var emptyOracle [[false], x] 0)) rfl
          (evalTo_const emptyOracle [[false], x] [false]))
        have hev := hlet.2 (Bdec.eval x.length) (by
          simp only [unaryOpCost, List.length_cons, List.length_nil, hcapLen]
          dsimp only [d] at *; omega)
        refine ⟨_, ?_, by
          simp only [hofp, ↓reduceIte]
          change evalWord emptyOracle decProg [x] (Bdec.eval x.length) = some ([false], _, [])
          simpa [decProg, List.append_nil] using hev⟩
        simp only [unaryOpCost, hcapLen]; dsimp only [d] at *; omega
    | some r =>
        rcases r with ⟨vr, sr, qsr⟩
        have hout : (if clockP (sndWord desc).length x.length ≤ capW.length then
            if isOracleFree (decodeProgW (fstWord desc)) then
              match evalWord emptyOracle (decodeProgW (fstWord desc)) [x]
                  (clockP (sndWord desc).length x.length) with
              | none => [false] | some (vr, _, _) => true :: vr
            else [false]
          else []) = true :: vr := by simp [d, hcapLen, hofp, hevp]
        rw [hout] at hEtSim
        have hcond := evalTo_unary (op := .headBit) (evalTo_var emptyOracle [true :: vr, x] 0)
        cases want with
        | true =>
            have hbr := evalTo_unary (op := .notBit) (evalTo_unary (op := .notBit)
              (evalTo_unary (op := .tailW) (evalTo_var emptyOracle [true :: vr, x] 0)))
            have hlet := evalTo_letE hEtSim
              (evalTo_ite_true (f := .const [false]) hcond rfl hbr)
            have hev := hlet.2 (Bdec.eval x.length) (by
              simp only [unaryOpCost, hcapLen]; dsimp only [d] at *; omega)
            refine ⟨_, ?_, by
              simp only [hofp, ↓reduceIte]
              have hb : (some (headBool vr) == some true) = headBool vr := by
                cases headBool vr <;> rfl
              rw [hb]; simpa [decProg, checkBit, evalUnaryOp, List.append_nil] using hev⟩
            simp only [unaryOpCost, hcapLen]; dsimp only [d] at *; omega
        | false =>
            have hbr := evalTo_unary (op := .notBit)
              (evalTo_unary (op := .tailW) (evalTo_var emptyOracle [true :: vr, x] 0))
            have hlet := evalTo_letE hEtSim
              (evalTo_ite_true (f := .const [false]) hcond rfl hbr)
            have hev := hlet.2 (Bdec.eval x.length) (by
              simp only [unaryOpCost, hcapLen]; dsimp only [d] at *; omega)
            refine ⟨_, ?_, by
              simp only [hofp, ↓reduceIte]
              have hb : (some (headBool vr) == some false) = !headBool vr := by
                cases headBool vr <;> rfl
              rw [hb]; simpa [decProg, checkBit, evalUnaryOp, List.append_nil] using hev⟩
            simp only [unaryOpCost, hcapLen]; dsimp only [d] at *; omega
  · dsimp only [prog] at hofp
    have hout : (if clockP (sndWord desc).length x.length ≤ capW.length then
        if isOracleFree (decodeProgW (fstWord desc)) then
          match evalWord emptyOracle (decodeProgW (fstWord desc)) [x]
              (clockP (sndWord desc).length x.length) with
          | none => [false] | some (vr, _, _) => true :: vr
        else [false]
      else []) = [false] := by simp [d, hcapLen, hofp]
    rw [hout] at hEtSim
    have hlet := evalTo_letE hEtSim (evalTo_ite_false (t := checkBit)
      (evalTo_unary (op := .headBit) (evalTo_var emptyOracle [[false], x] 0)) rfl
      (evalTo_const emptyOracle [[false], x] [false]))
    have hev := hlet.2 (Bdec.eval x.length) (by
      simp only [unaryOpCost, List.length_cons, List.length_nil, hcapLen]
      dsimp only [d] at *; omega)
    refine ⟨_, ?_, by
      simp only [hofp]
      change evalWord emptyOracle decProg [x] (Bdec.eval x.length) = some ([false], _, [])
      simpa [decProg, List.append_nil] using hev⟩
    simp only [unaryOpCost, hcapLen]; dsimp only [d] at *; omega

/-- Adequacy of the clocked `P` description enumeration. -/
theorem inP_iff_exists_clockedDesc (L : Lang) :
    InP L ↔ ∃ desc : Word, ∀ x : Word, clockedPRunW desc x = L x := by
  constructor
  · rintro ⟨p, B, hof, hB⟩; rcases B.le_clockP with ⟨d, hd⟩
    refine ⟨packClockedDesc p d, fun x => ?_⟩
    rcases hB x with ⟨s, _, hev⟩
    simp [clockedPRunW, clockedPPartialW_pack p d x hof, evalWord_mono (hd x.length) hev]
  · rintro ⟨desc, hdesc⟩
    have heq : L = fun x => clockedPPartialW desc x == some true := by
      funext x; rw [← hdesc x]; unfold clockedPRunW
      cases clockedPPartialW desc x with
      | none => rfl | some b => cases b <;> rfl
    rw [heq]; exact inP_clockedPPartialW_eq_some desc true

/-- Adequacy of the `Nat`-indexed clocked `P` machine enumeration `clockedPRun`. -/
theorem inP_iff_exists_clockedP (L : Lang) :
    InP L ↔ ∃ i : Nat, ∀ x : Word, clockedPRun i x = L x := by
  rw [inP_iff_exists_clockedDesc]
  exact ⟨fun ⟨d, hd⟩ => ⟨dyadicIdx d, fun x => by simpa [clockedPRun] using hd x⟩,
    fun ⟨i, hi⟩ => ⟨ofDyadicIdx i, hi⟩⟩

/-- Clocked bounded-error (`BPP`) enumeration indexed by `i : Nat`. -/
def clockedBPPRun (i : Nat) (x : Word) : Bool :=
  let desc := ofDyadicIdx i
  let prog := decodeProgW (fstWord desc)
  let rDeg := (fstWord (sndWord desc)).length
  let tDeg := (sndWord (sndWord desc)).length
  if isOracleFree prog then
    let rLen := clockP rDeg x.length
    let accs := (wordsOfLen rLen).filter fun r =>
      match evalWord emptyOracle prog [pairWord x r] (clockP tDeg (pairWord x r).length) with
      | some (v, _, _) => headBool v
      | none => false
    decide (2 * 2 ^ rLen ≤ 3 * accs.length)
  else false

/-- Downey–Fortnow generic uniform hardness for an indexed class `fam` with finder class
`FinderClass`. -/
def UniformlyHardFor (fam : Nat → Lang) (L : Lang) (FinderClass : (Word → Word) → Prop) : Prop :=
  ∃ f : Word → Word, FinderClass f ∧ ∀ i : Nat, fam i (f (ofDyadicIdx i)) ≠ L (f (ofDyadicIdx i))

/-- Infinitely-many-lengths uniform hardness for an indexed class `fam`. -/
def InfUniformlyHardFor (fam : Nat → Lang) (L : Lang)
    (FinderClass : (Word → Word) → Prop) : Prop :=
  ∃ g : Word → Word, FinderClass g ∧
    ∀ i m : Nat,
      let x := g (pairWord (ofDyadicIdx i) (tallyWord m))
      m ≤ x.length ∧ fam i x ≠ L x

/-- Recursive (computable) uniform hardness for `P` (Downey–Fortnow 1998/2003). -/
def IsRecUniformlyHard (L : Lang) : Prop := UniformlyHardFor clockedPRun L RecFn

/-- Polynomial-time uniform hardness for `P` (Downey–Fortnow 1998/2003). -/
def IsPUniformlyHard (L : Lang) : Prop := UniformlyHardFor clockedPRun L PolyFn

/-- Recursive uniform hardness for `P` across infinitely many input lengths (`≥ m`). -/
def IsRecInfUniformlyHard (L : Lang) : Prop := InfUniformlyHardFor clockedPRun L RecFn

/-- Polynomial-time uniform hardness for `P` across infinitely many input lengths (`≥ m`). -/
def IsPInfUniformlyHard (L : Lang) : Prop := InfUniformlyHardFor clockedPRun L PolyFn

/-- Every `P`-uniformly hard language is recursively uniformly hard. -/
theorem isPUniformlyHard_implies_rec {L : Lang} (h : IsPUniformlyHard L) :
    IsRecUniformlyHard L :=
  let ⟨f, hfP, hdef⟩ := h; ⟨f, polyFn_implies_recFn hfP, hdef⟩

/-- Every infinitely-many-lengths `P`-uniformly hard language is `P`-uniformly hard. -/
theorem isPInfUniformlyHard_implies_p {L : Lang} (h : IsPInfUniformlyHard L) :
    IsPUniformlyHard L := by
  rcases h with ⟨g, hgP, hdef⟩
  have hpair : PolyFn (fun u => pairWord u []) :=
    ⟨.binary .pairW (.var 0) (.const []), PolyBound.linear 4, rfl, fun u => by
      have hEt := evalTo_binary (op := .pairW) (evalTo_var emptyOracle [u] 0)
        (evalTo_const emptyOracle [u] [])
      have hle : 1 + 1 + binOpCost .pairW u [] + 1 ≤ (PolyBound.linear 4).eval u.length := by
        simp [binOpCost, PolyBound.linear, PolyBound.eval]; omega
      exact ⟨_, hle, by simpa [evalBinOp] using hEt.2 _ hle⟩⟩
  exact ⟨fun u => g (pairWord u []), polyFn_comp hgP hpair, fun i => (hdef i 0).2⟩

/-- Every infinitely-many-lengths recursively uniformly hard language is recursively uniformly hard. -/
theorem isRecInfUniformlyHard_implies_rec {L : Lang} (h : IsRecInfUniformlyHard L) :
    IsRecUniformlyHard L := by
  rcases h with ⟨g, hgR, hdef⟩
  have hpair : PolyFn (fun u => pairWord u []) :=
    ⟨.binary .pairW (.var 0) (.const []), PolyBound.linear 4, rfl, fun u => by
      have hEt := evalTo_binary (op := .pairW) (evalTo_var emptyOracle [u] 0)
        (evalTo_const emptyOracle [u] [])
      have hle : 1 + 1 + binOpCost .pairW u [] + 1 ≤ (PolyBound.linear 4).eval u.length := by
        simp [binOpCost, PolyBound.linear, PolyBound.eval]; omega
      exact ⟨_, hle, by simpa [evalBinOp] using hEt.2 _ hle⟩⟩
  exact ⟨fun u => g (pairWord u []), recFn_comp_polyFn hgR hpair, fun i => (hdef i 0).2⟩

/-- No recursively uniformly hard language belongs to `P`. -/
theorem isRecUniformlyHard_not_inP {L : Lang} (h : IsRecUniformlyHard L) : ¬ InP L := by
  intro hP; rcases (inP_iff_exists_clockedP L).mp hP with ⟨i, hi⟩
  rcases h with ⟨f, _, hdef⟩; exact hdef i (hi (f (ofDyadicIdx i)))

/-- No `P`-uniformly hard language belongs to `P`. -/
theorem isPUniformlyHard_not_inP {L : Lang} (h : IsPUniformlyHard L) : ¬ InP L :=
  isRecUniformlyHard_not_inP (isPUniformlyHard_implies_rec h)

/-! ### `P`-Immunity, `P`-Bi-Immunity & Balcázar–Schöning `P`-Complexity Cores -/

/-- A language is infinite if it accepts words of arbitrarily large length. -/
def IsInfiniteLang (L : Lang) : Prop := ∀ n : Nat, ∃ x : Word, n ≤ x.length ∧ L x = true

/-- A language is `P`-immune if it is infinite and contains no infinite `InP` subset. -/
def IsPImmune (L : Lang) : Prop :=
  IsInfiniteLang L ∧ ∀ A : Lang, InP A → IsInfiniteLang A → ¬ (∀ x : Word, A x = true → L x = true)

/-- A language is `P`-bi-immune if both `L` and `complLang L` are `P`-immune. -/
def IsPBiImmune (L : Lang) : Prop := IsPImmune L ∧ IsPImmune (complLang L)

/-- A partial clocked `P`-decider `desc` is consistent with `L` if every halting output matches `L`. -/
def IsConsistentPartialP (L : Lang) (desc : Word) : Prop :=
  ∀ (x : Word) (b : Bool), clockedPPartialW desc x = some b → b = L x

/-- Balcázar–Schöning / Lynch `P`-complexity core (`IsPComplexityCore L C`). -/
def IsPComplexityCore (L C : Lang) : Prop :=
  IsInfiniteLang C ∧
    ∀ desc : Word, IsConsistentPartialP L desc →
      ∃ N : Nat, ∀ x : Word, N ≤ x.length → C x = true → clockedPPartialW desc x = none

/-- No language admitting a `P`-complexity core belongs to `P`. -/
theorem has_p_complexity_core_not_inP {L C : Lang} (hCore : IsPComplexityCore L C) : ¬ InP L := by
  intro hP; rcases hP with ⟨p, B, hof, hB⟩; rcases B.le_clockP with ⟨d, hd⟩
  let desc := packClockedDesc p d
  have hCons : IsConsistentPartialP L desc := by
    intro x b hb; rcases hB x with ⟨s, _, hev⟩
    rw [clockedPPartialW_pack p d x hof, evalWord_mono (hd x.length) hev] at hb
    simp only [Option.some.injEq, headBool_singleton] at hb; exact hb.symm
  rcases hCore.2 desc hCons with ⟨N, hN⟩
  rcases hCore.1 N with ⟨x, hxN, hxC⟩
  have hnone := hN x hxN hxC
  rcases hB x with ⟨s, _, hev⟩
  rw [clockedPPartialW_pack p d x hof, evalWord_mono (hd x.length) hev] at hnone; cases hnone

/-- No `P`-immune language belongs to `P`. -/
theorem p_immune_not_inP {L : Lang} (hImm : IsPImmune L) : ¬ InP L :=
  fun hP => hImm.2 L hP hImm.1 (fun _ h => h)

/-- **Balcázar–Schöning (1985) Universal Complexity-Core Characterization:**
for any coinfinite infinite language `L`, `L` is `P`-bi-immune iff `Σ^*` is a `P`-complexity core
for `L`. -/
theorem bs85_p_bi_immune_iff_univ_complexity_core {L : Lang}
    (hInf : IsInfiniteLang L) (hCoInf : IsInfiniteLang (complLang L)) :
    IsPBiImmune L ↔ IsPComplexityCore L (fun _ => true) := by
  constructor
  · intro hBi
    refine ⟨fun n => ⟨tallyWord n, by simp, rfl⟩, fun desc hCons => ?_⟩
    have hFinY : ¬ IsInfiniteLang (fun x => clockedPPartialW desc x == some true) :=
      fun hI => hBi.1.2 _ (inP_clockedPPartialW_eq_some desc true) hI
        (fun x hx => (hCons x true (beq_iff_eq.mp hx)).symm)
    have hFinN : ¬ IsInfiniteLang (fun x => clockedPPartialW desc x == some false) :=
      fun hI => hBi.2.2 _ (inP_clockedPPartialW_eq_some desc false) hI
        (fun x hx => by have := hCons x false (beq_iff_eq.mp hx); simp [complLang, ← this])
    unfold IsInfiniteLang at hFinY hFinN; push Not at hFinY hFinN
    rcases hFinY with ⟨Ny, hNy⟩; rcases hFinN with ⟨Nn, hNn⟩
    refine ⟨max Ny Nn, fun x hx _ => ?_⟩
    cases hp : clockedPPartialW desc x with
    | none => rfl
    | some b =>
        cases b with
        | true => exact absurd (by simp [hp]) (hNy x (le_trans (le_max_left _ _) hx))
        | false => exact absurd (by simp [hp]) (hNn x (le_trans (le_max_right _ _) hx))
  · intro hCore
    have hOneSide : ∀ (A : Lang) (want : Bool), InP A →
        (∀ x, A x = true → L x = want) → ¬ IsInfiniteLang A := by
      intro A want hAP hSub hAinf
      rcases hAP with ⟨pA, BA, hofA, hBA⟩
      rcases (BA.add (PolyBound.const 20)).le_clockP with ⟨d0, hd0⟩
      let d := d0 + 1
      let partProg : WordProg :=
        .ite pA (.const [want]) (.binary .appendW (powLenProg (d + 1)) (.const (tallyWord (d + 1))))
      have hofPart : OracleFree partProg := by
        simp only [OracleFree, partProg, isOracleFree, Bool.and_eq_true]
        exact ⟨⟨hofA, trivial⟩, ⟨powLenProg_oracleFree (d + 1), trivial⟩⟩
      let desc := packClockedDesc partProg d
      have hOnA : ∀ x, A x = true → clockedPPartialW desc x = some want := by
        intro x hxA; rcases hBA x with ⟨sA, hsA, hevA⟩
        have hite := evalTo_ite_true
          (f := .binary .appendW (powLenProg (d + 1)) (.const (tallyWord (d + 1))))
          (evalTo_of_evalWord hevA) (by simp [hxA]) (evalTo_const emptyOracle [x] [want])
        have hle : sA + 2 + 1 ≤ clockP d x.length := by
          have ha := PolyBound.add_le BA (PolyBound.const 20) x.length
          have hc := PolyBound.le_const 20 x.length; have h1 := hd0 x.length
          have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 1) (by dsimp [d]; omega : d0 ≤ d)
          simp only [clockP] at h1 ⊢; dsimp only [d] at hpow ⊢; omega
        rw [clockedPPartialW_pack partProg d x hofPart, hite.2 (clockP d x.length) hle]; simp
      have hOffA : ∀ x, A x = false → clockedPPartialW desc x = none := by
        intro x hxA; rw [clockedPPartialW_pack partProg d x hofPart]
        cases hev : evalWord emptyOracle partProg [x] (clockP d x.length) with
        | none => rfl
        | some rr =>
            rcases rr with ⟨vr, sr, qsr⟩; exfalso
            rcases hBA x with ⟨sA, _, hevA⟩; rcases powLenProg_spec (d + 1) with ⟨_, hpow⟩
            rcases hpow x [] with ⟨pw, spw, _, hpwlen, hEtPw⟩
            have hfull := evalTo_ite_false (t := .const [want]) (evalTo_of_evalWord hevA)
              (by simp [hxA])
              (evalTo_binary (op := .appendW) hEtPw (evalTo_const emptyOracle [x] (tallyWord (d + 1))))
            rcases evalWord_det hev (hfull.2 _ (le_refl _)) with ⟨hvr, _, _⟩
            have hsb := evalWord_steps_bounds hev; have hlen := evalWord_output_length_le hev
            rw [hvr] at hlen
            simp only [evalBinOp, List.length_append, hpwlen, tallyWord_length, maxEnvLen] at hlen
            have hbig : x.length + clockP d x.length < (x.length + 1) ^ (d + 1) + (d + 1) := by
              simp only [clockP]
              cases hx0 : x.length with
              | zero => simp
              | succ m =>
                  have h1 : (m + 1 + 1) ^ (d + 1) = (m + 1 + 1) ^ d * (m + 1 + 1) :=
                    Nat.pow_succ _ _
                  have hge1 : 1 ≤ (m + 1 + 1) ^ d := Nat.one_le_pow _ _ (by omega)
                  have hpow_ge : m + 2 ≤ (m + 1 + 1) ^ d :=
                    le_trans (by simp) (Nat.pow_le_pow_right (by omega : 1 ≤ m + 1 + 1)
                      (by dsimp [d]; omega : 1 ≤ d))
                  rw [h1]; nlinarith
            omega
      have hCons : IsConsistentPartialP L desc := by
        intro x b hb; cases hxA : A x with
        | true => rw [hOnA x hxA] at hb; simp only [Option.some.injEq] at hb; rw [← hb, hSub x hxA]
        | false => rw [hOffA x hxA] at hb; cases hb
      rcases hCore.2 desc hCons with ⟨N, hN⟩; rcases hAinf N with ⟨x, hxN, hxA⟩
      have hnone := hN x hxN rfl; rw [hOnA x hxA] at hnone; cases hnone
    refine ⟨⟨hInf, fun A hAP hAinf hSub => hOneSide A true hAP hSub hAinf⟩,
      ⟨hCoInf, fun A hAP hAinf hSub => hOneSide A false hAP (fun x hx => by
        have := hSub x hx; simp [complLang] at this; exact this) hAinf⟩⟩

/-- **Downey–Fortnow / Bi-Immunity Infinite-Error Density:**
if `L` is `P`-bi-immune, then for EVERY infinite `InP` set `A` and EVERY clocked `P`-machine `i`,
`clockedPRun i` errs against `L` on infinitely many inputs inside `A`. -/
theorem df98_p_bi_immune_infinitely_many_errors_on_every_infinite_p_set {L A : Lang}
    (hBi : IsPBiImmune L) (hAP : InP A) (hAinf : IsInfiniteLang A) (i : Nat) :
    ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧ A x = true ∧ clockedPRun i x ≠ L x := by
  intro N
  by_contra hnone; push Not at hnone
  let M : Lang := clockedPRun i
  have hMP : InP M := (inP_iff_exists_clockedP M).mpr ⟨i, fun _ => rfl⟩
  let A_tail : Lang := fun x => A x && decide (N ≤ x.length)
  have hTailP : InP A_tail := inP_and hAP (inP_length_ge N)
  let A_yes : Lang := fun x => A_tail x && M x
  let A_no : Lang := fun x => A_tail x && complLang M x
  have hYesP : InP A_yes := inP_and hTailP hMP
  have hNoP : InP A_no := inP_and hTailP (inP_compl hMP)
  have hSubY : ∀ x, A_yes x = true → L x = true := by
    intro x hx
    simp only [A_yes, A_tail, Bool.and_eq_true, decide_eq_true_eq] at hx
    rw [← hnone x hx.1.2 hx.1.1]; exact hx.2
  have hSubN : ∀ x, A_no x = true → complLang L x = true := by
    intro x hx
    simp only [A_no, A_tail, complLang, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
    simp only [complLang, Bool.not_eq_true', ← hnone x hx.1.2 hx.1.1]
    exact hx.2
  have hFinY : ¬ IsInfiniteLang A_yes := fun hI => hBi.1.2 A_yes hYesP hI hSubY
  have hFinN : ¬ IsInfiniteLang A_no := fun hI => hBi.2.2 A_no hNoP hI hSubN
  unfold IsInfiniteLang at hFinY hFinN; push Not at hFinY hFinN
  rcases hFinY with ⟨Ny, hNy⟩; rcases hFinN with ⟨Nn, hNn⟩
  rcases hAinf (max N (max Ny Nn)) with ⟨x, hx, hxA⟩
  have hxN : N ≤ x.length := le_trans (le_max_left _ _) hx
  have hxNy : Ny ≤ x.length := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxNn : Nn ≤ x.length := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  cases hMx : M x with
  | true =>
      exact hNy x hxNy (by simp [A_yes, A_tail, hxA, hxN, hMx])
  | false =>
      exact hNn x hxNn (by simp [A_no, A_tail, complLang, hxA, hxN, hMx])

end PNP.DF98UniformHardnessAndTallyModelCore
