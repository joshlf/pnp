/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Clocked Transducers, Multivalued Function Classes, and Refinements (Selman 1994)

This module formalizes the concrete clocked machine foundation, multivalued function taxonomy,
and unconditional refinement lattice of Alan L. Selman, *"A taxonomy of complexity classes of
functions"*, *Journal of Computer and System Sciences* **48**(2):357–381 (April 1994),
`doi:10.1016/s0022-0000(05)80009-1`.

## Architecture

1. **Polynomial Bounds and Prefix-Free Binary Encodings (`polyBound`, `pairWord`, `encodeWordList`):**
   - Defines explicit polynomial time and length bounds `polyBound c d n = c * (n + 1) ^ d + c`
     together with closure laws under addition, multiplication, and composition.
   - Defines linear-overhead prefix-free pairing (`pairWord`, `fstWord`, `sndWord`) and word-list
     coding (`encodeWordList`, `decodeWordList`) over binary words `Word := List Bool`.
2. **Concrete Clocked Deterministic Transducers (`DetFnProg`, `PolyDetProg`):**
   - `DetFnProg` is a concrete 16-constructor deterministic partial transducer syntax over `Word`
     with step-counted fuel operational semantics `execDet : DetFnProg → Word → ℕ → Option (Option Word × ℕ)`.
     Returning `some (some y, s)` models halting with output `y` in `s` steps; returning
     `some (none, s)` models halting with undefined output (`⊥`) in `s` steps; returning `none`
     models running out of fuel.
   - Proves fuel monotonicity (`execDet_mono`), step soundness (`execDet_steps_le`), the automatic
     output-length bound `y.length ≤ x.length + s` (`execDet_output_len_le`), and a direct
     non-vacuity separation (`no_polyDetProg_exp_output`).
   - Builds a compositional `PolyDetProg` combinator library (pairing, conditionals, composition,
     bounded folding, unary arithmetic, prefix checking, word-list indexing, and history expansion).
3. **Decision and Multivalued Function Classes (`InP`, `InNP`, `InCoNP`, `InPF`, `InPFt`,
   `InNPMV`, `InNPMVt`, `InNPSV`, `InNPSVt`):**
   - Defines multivalued functions `MVFn := Word → Word → Prop`, domain `dom`, totality `IsTotal`,
     single-valuedness `IsSingleValued`, and Selman's refinement order `Refines` and `RefinesClass`
     (`⊆_c`).
   - Defines `InNPMV` directly via concrete clocked nondeterministic polynomial-time transducers
     (`NondetFnTransducer`) and proves exact equivalence with the graph-and-length characterization
     (`inNPMV_iff_graph_inNP_and_polyLen`).
4. **Oracle Transducers and Unconditional Refinement Lattice (`OracleFnProg`, `ParOracleFnProg`,
   `InPForacle`, `InPFNP`, `InPFParNP`, `InPFLogNP`):**
   - Defines adaptive (`OracleFnProg`) and parallel (`ParOracleFnProg`) polynomial-time oracle
     transducers and their relativized and `NP`-oracle classes.
   - Proves the complete unconditional inclusion and refinement lattice:
     * `PF_t ⊆ PF ⊆ NPSV ⊆ NPMV`, `PF_t ⊆ NPSV_t ⊆ NPMV_t`;
     * `PF_t ⊆ PF^{NP[O(log n)]} ⊆ PF_{||}^{NP} ⊆ PF^{NP}` (including explicit `PolyDetProg`
       adaptive-tree parallelization);
     * `NPMV ⊆_c PF^{NP}` (`selman94_npmv_refines_pfnp`) via prefix binary search over an `NP`
       prefix/exact oracle, and `NPSV_t ⊆ PF_t^{NP} ⊆ PF^{NP}` (`selman94_npsvt_subset_pfnp`).

## Scope Note

The deterministic transducer model `DetFnProg` operates directly on binary words `List Bool` with
explicit step accounting and linear-overhead prefix-free pairing; compilation to single-tape Turing
machine transition tables is not performed in this module.
-/

set_option autoImplicit false

namespace PNP.Selman94MultivaluedFnClassesCore

/-! ## Section 1: Polynomial Bounds and Arithmetic Closure Laws -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool
/-- Decision languages over binary words. -/
abbrev Lang := Word → Prop
/-- Decidable binary oracle predicate on words. -/
abbrev Oracle := Word → Bool
/-- Multivalued (possibly partial) function `f : Word → 𝒫(Word)` represented as a relation. -/
abbrev MVFn := Word → Word → Prop
/-- Explicit polynomial bound `c * (n + 1) ^ d + c` used for step, witness, and output limits. -/
def polyBound (c d n : ℕ) : ℕ := c * (n + 1) ^ d + c

/-- Monotonicity of `polyBound` in all three arguments. -/
theorem polyBound_mono {c₁ c₂ d₁ d₂ n₁ n₂ : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    polyBound c₁ d₁ n₁ ≤ polyBound c₂ d₂ n₂ := by
  unfold polyBound
  have h1 : (n₁ + 1) ^ d₁ ≤ (n₁ + 1) ^ d₂ := Nat.pow_le_pow_right (Nat.succ_pos n₁) hd
  have h2 : (n₁ + 1) ^ d₂ ≤ (n₂ + 1) ^ d₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) d₂
  exact Nat.add_le_add (Nat.mul_le_mul hc (le_trans h1 h2)) hc

/-- Monotonicity of `polyBound` in the input size argument. -/
theorem polyBound_mono_n (c d : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    polyBound c d n₁ ≤ polyBound c d n₂ := polyBound_mono le_rfl le_rfl hn

/-- Every `polyBound c d n` is bounded above by `2 * c * (n + 1) ^ d`. -/
theorem polyBound_le_two_mul (c d n : ℕ) : polyBound c d n ≤ 2 * c * (n + 1) ^ d := by
  unfold polyBound
  have hc : c ≤ c * (n + 1) ^ d := Nat.le_mul_of_pos_right c (Nat.one_le_pow d (n + 1) (Nat.succ_pos n))
  have h2 : 2 * c * (n + 1) ^ d = c * (n + 1) ^ d + c * (n + 1) ^ d := by ring
  omega

/-- Sum of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_add_le (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ n + polyBound c₂ d₂ n ≤ polyBound (c₁ + c₂) (max d₁ d₂) n := by
  have h1 : polyBound c₁ d₁ n ≤ polyBound c₁ (max d₁ d₂) n := polyBound_mono le_rfl (le_max_left d₁ d₂) le_rfl
  have h2 : polyBound c₂ d₂ n ≤ polyBound c₂ (max d₁ d₂) n := polyBound_mono le_rfl (le_max_right d₁ d₂) le_rfl
  unfold polyBound at h1 h2 ⊢
  have hdist : (c₁ + c₂) * (n + 1) ^ max d₁ d₂ =
      c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ := Nat.add_mul c₁ c₂ _
  omega

/-- Linear expressions `a * n + b` are bounded by `polyBound (a + b) 1 n`. -/
theorem linear_le_polyBound (a b n : ℕ) : a * n + b ≤ polyBound (a + b) 1 n := by
  unfold polyBound; simp only [pow_one]
  have h : (a + b) * (n + 1) + (a + b) = a * n + b * n + 2 * a + 2 * b := by ring
  omega

/-- Product of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_mul_le (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ n * polyBound c₂ d₂ n ≤ polyBound (4 * c₁ * c₂) (d₁ + d₂) n := by
  have hmul : polyBound c₁ d₁ n * polyBound c₂ d₂ n ≤
      (2 * c₁ * (n + 1) ^ d₁) * (2 * c₂ * (n + 1) ^ d₂) :=
    Nat.mul_le_mul (polyBound_le_two_mul c₁ d₁ n) (polyBound_le_two_mul c₂ d₂ n)
  have hrew : (2 * c₁ * (n + 1) ^ d₁) * (2 * c₂ * (n + 1) ^ d₂) =
      (4 * c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring
  rw [hrew] at hmul; exact le_trans hmul (Nat.le_add_right _ _)

/-- Composition of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_comp_le (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ (polyBound c₂ d₂ n) ≤ polyBound (c₁ * (2 * c₂ + 1) ^ d₁ + c₁) (d₁ * d₂) n := by
  have hbase : polyBound c₂ d₂ n + 1 ≤ (2 * c₂ + 1) * (n + 1) ^ d₂ := by
    have h1 := polyBound_le_two_mul c₂ d₂ n
    have hpow : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
    have hdist : (2 * c₂ + 1) * (n + 1) ^ d₂ = 2 * c₂ * (n + 1) ^ d₂ + (n + 1) ^ d₂ := by ring
    omega
  have hpow : (polyBound c₂ d₂ n + 1) ^ d₁ ≤ (2 * c₂ + 1) ^ d₁ * (n + 1) ^ (d₁ * d₂) :=
    calc (polyBound c₂ d₂ n + 1) ^ d₁ ≤ ((2 * c₂ + 1) * (n + 1) ^ d₂) ^ d₁ := Nat.pow_le_pow_left hbase d₁
      _ = (2 * c₂ + 1) ^ d₁ * ((n + 1) ^ d₂) ^ d₁ := Nat.mul_pow _ _ d₁
      _ = (2 * c₂ + 1) ^ d₁ * (n + 1) ^ (d₁ * d₂) := by rw [← Nat.pow_mul, Nat.mul_comm d₂ d₁]
  have hmul : c₁ * (polyBound c₂ d₂ n + 1) ^ d₁ ≤ (c₁ * (2 * c₂ + 1) ^ d₁) * (n + 1) ^ (d₁ * d₂) := by
    have := Nat.mul_le_mul_left c₁ hpow; linarith
  have hc1 : c₁ ≤ c₁ * (n + 1) ^ (d₁ * d₂) :=
    Nat.le_mul_of_pos_right c₁ (Nat.one_le_pow _ _ (Nat.succ_pos n))
  have hdist : (c₁ * (2 * c₂ + 1) ^ d₁ + c₁) * (n + 1) ^ (d₁ * d₂) =
      (c₁ * (2 * c₂ + 1) ^ d₁) * (n + 1) ^ (d₁ * d₂) + c₁ * (n + 1) ^ (d₁ * d₂) := by ring
  change c₁ * (polyBound c₂ d₂ n + 1) ^ d₁ + c₁ ≤
      (c₁ * (2 * c₂ + 1) ^ d₁ + c₁) * (n + 1) ^ (d₁ * d₂) + (c₁ * (2 * c₂ + 1) ^ d₁ + c₁)
  omega

/-- Adding a constant inside a `polyBound` is absorbed into a larger `polyBound`. -/
theorem polyBound_add_const_le (c d k n : ℕ) : polyBound c d n + k ≤ polyBound (c + k) d n := by
  unfold polyBound
  have hdist : (c + k) * (n + 1) ^ d = c * (n + 1) ^ d + k * (n + 1) ^ d := Nat.add_mul c k _
  omega

/-- Exponential of `O(log n)` is bounded by a polynomial in `n`. -/
theorem pow2_log_le_polyBound (c n : ℕ) :
    2 ^ (c * Nat.clog 2 (n + 2) + c) ≤ polyBound (2 ^ (2 * c) * 2 ^ c) c n := by
  have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by omega) (by omega)
  have hclog : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by
    have hpowlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have hsplit : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
      conv_lhs => rw [show Nat.clog 2 (n + 2) = (Nat.clog 2 (n + 2) - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hstep : 2 ^ Nat.clog 2 (n + 2) ≤ 4 * (n + 1) := by omega
  calc 2 ^ (c * Nat.clog 2 (n + 2) + c)
      = (2 ^ Nat.clog 2 (n + 2)) ^ c * 2 ^ c := by rw [Nat.pow_add, Nat.mul_comm c, Nat.pow_mul]
    _ ≤ (4 * (n + 1)) ^ c * 2 ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hstep c)
    _ = (4 ^ c * 2 ^ c) * (n + 1) ^ c := by rw [Nat.mul_pow]; ring
    _ = (2 ^ (2 * c) * 2 ^ c) * (n + 1) ^ c := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    _ ≤ polyBound (2 ^ (2 * c) * 2 ^ c) c n := by unfold polyBound; omega

/-! ## Section 2: Prefix-Free Binary Pairing and Word-List Coding -/

/-- Escape each bit of a word by prefixing `false`: `false ↦ 00`, `true ↦ 01`. -/
def escWord : Word → Word
  | [] => []
  | b :: rest => false :: b :: escWord rest

/-- Exact length of `escWord u`. -/
@[simp] theorem escWord_length (u : Word) : (escWord u).length = 2 * u.length := by
  induction u with | nil => rfl | cons _ _ ih => simp [escWord, ih]; omega

/-- Prefix-free pairing of two words using delimiter `[true, false]`. -/
def pairWord (u v : Word) : Word := escWord u ++ [true, false] ++ v

/-- Exact length of `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) : (pairWord u v).length = 2 * u.length + v.length + 2 := by
  simp [pairWord]; omega

/-- Structural decoder inverting `pairWord`. -/
def splitPairAux : Word → Word × Word
  | false :: b :: rest => let p := splitPairAux rest; (b :: p.1, p.2)
  | true :: false :: rest => ([], rest)
  | _ => ([], [])

/-- First projection of a paired word. -/
def fstWord (w : Word) : Word := (splitPairAux w).1
/-- Second projection of a paired word. -/
def sndWord (w : Word) : Word := (splitPairAux w).2

/-- `splitPairAux` is an exact left inverse of `pairWord`. -/
@[simp] theorem splitPairAux_pairWord (u v : Word) : splitPairAux (pairWord u v) = (u, v) := by
  unfold pairWord
  induction u with
  | nil => simp [escWord, splitPairAux]
  | cons b t ih => simp only [escWord, List.cons_append, splitPairAux]; rw [ih]

/-- First projection recovers `u` from `pairWord u v`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by simp [fstWord]
/-- Second projection recovers `v` from `pairWord u v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by simp [sndWord]

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {u₁ v₁ u₂ v₂ : Word} (h : pairWord u₁ v₁ = pairWord u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 := congrArg fstWord h; have h2 := congrArg sndWord h; simp at h1 h2; exact ⟨h1, h2⟩

/-- Combined length bound on both projections of `splitPairAux w`. -/
theorem splitPairAux_length_le (w : Word) :
    (splitPairAux w).1.length + (splitPairAux w).2.length ≤ w.length := by
  match w with
  | [] => simp [splitPairAux]
  | [a] => cases a <;> simp [splitPairAux]
  | false :: b :: rest => have ih := splitPairAux_length_le rest; simp only [splitPairAux, List.length_cons]; omega
  | true :: false :: rest => simp [splitPairAux]; omega
  | true :: true :: rest => simp [splitPairAux]

/-- First projection never exceeds the input word length. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  have h := splitPairAux_length_le w; unfold fstWord; omega
/-- Second projection never exceeds the input word length. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  have h := splitPairAux_length_le w; unfold sndWord; omega

/-- Prefix-free encoding of a list of binary words as a single word. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => true :: pairWord w (encodeWordList ws)

/-- Fueled decoder inverting `encodeWordList`. -/
def decodeWordListAux : ℕ → Word → List Word
  | 0, _ => []
  | k + 1, true :: rest => fstWord rest :: decodeWordListAux k (sndWord rest)
  | _, _ => []

/-- Decode a binary word into a list of words. -/
def decodeWordList (w : Word) : List Word := decodeWordListAux w.length w

/-- Fuel sufficiency for `decodeWordListAux` on encoded word lists. -/
theorem decodeWordListAux_encodeWordList (ws : List Word) {k : ℕ}
    (hk : (encodeWordList ws).length ≤ k) : decodeWordListAux k (encodeWordList ws) = ws := by
  induction ws generalizing k with
  | nil => cases k <;> rfl
  | cons w rest ih =>
    cases k with
    | zero => simp [encodeWordList] at hk
    | succ k' =>
      simp only [encodeWordList, decodeWordListAux, fstWord_pairWord, sndWord_pairWord]
      congr 1; exact ih (by simp [encodeWordList] at hk; omega)

/-- `decodeWordList` is an exact left inverse of `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws := decodeWordListAux_encodeWordList ws le_rfl

/-- Number of decoded words is bounded by the fuel `k` and word length. -/
theorem decodeWordListAux_length_le (k : ℕ) (w : Word) :
    (decodeWordListAux k w).length ≤ min k w.length := by
  induction k generalizing w with
  | zero => simp [decodeWordListAux]
  | succ k ih =>
    cases w with
    | nil => simp [decodeWordListAux]
    | cons b rest =>
      cases b with
      | false => simp [decodeWordListAux]
      | true =>
        simp only [decodeWordListAux, List.length_cons]
        have := ih (sndWord rest); have := sndWord_length_le rest; omega

/-- Number of decoded words is bounded by the encoded word length. -/
theorem decodeWordList_length_le (w : Word) : (decodeWordList w).length ≤ w.length := by
  have := decodeWordListAux_length_le w.length w; unfold decodeWordList; omega

/-- Every word decoded by `decodeWordListAux` has length at most `w.length`. -/
theorem mem_decodeWordListAux_length_le {k : ℕ} {w u : Word}
    (hu : u ∈ decodeWordListAux k w) : u.length ≤ w.length := by
  induction k generalizing w with
  | zero => simp [decodeWordListAux] at hu
  | succ k ih =>
    cases w with
    | nil => simp [decodeWordListAux] at hu
    | cons b rest =>
      cases b with
      | false => simp [decodeWordListAux] at hu
      | true =>
        simp only [decodeWordListAux, List.mem_cons] at hu
        rcases hu with rfl | hrest
        · have := fstWord_length_le rest; simp; omega
        · have := ih hrest; have := sndWord_length_le rest; simp; omega

/-- Every word in `decodeWordList w` has length at most `w.length`. -/
theorem mem_decodeWordList_length_le {w u : Word} (hu : u ∈ decodeWordList w) :
    u.length ≤ w.length := mem_decodeWordListAux_length_le hu

/-- Length bound on `encodeWordList ws` when all elements have length `≤ M`. -/
theorem encodeWordList_length_le (ws : List Word) (M : ℕ) (hM : ∀ w ∈ ws, w.length ≤ M) :
    (encodeWordList ws).length ≤ ws.length * (2 * M + 3) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w rest ih =>
    simp only [encodeWordList, List.length_cons, pairWord_length]
    have hw : w.length ≤ M := hM w (List.mem_cons_self ..)
    have hrest := ih (fun u hu => hM u (List.mem_cons_of_mem _ hu))
    have hmul : (rest.length + 1) * (2 * M + 3) = rest.length * (2 * M + 3) + (2 * M + 3) := by ring
    omega

/-- Unary encoding of a natural number as `n` copies of `true`. -/
def unaryOfNat (n : ℕ) : Word := List.replicate n true
/-- Length of `unaryOfNat n` is `n`. -/
@[simp] theorem unaryOfNat_length (n : ℕ) : (unaryOfNat n).length = n := by simp [unaryOfNat]

/-- Prefix relation on unary words is equivalent to `≤`. -/
theorem unaryOfNat_prefix_iff (m n : ℕ) : unaryOfNat m <+: unaryOfNat n ↔ m ≤ n := by
  unfold unaryOfNat
  constructor
  · rintro ⟨t, ht⟩; have hlen := congrArg List.length ht; simp at hlen; omega
  · intro hle; refine ⟨List.replicate (n - m) true, ?_⟩; rw [← List.replicate_add]; congr 1; omega

/-! ## Section 3: Concrete Clocked Deterministic Transducers (`DetFnProg`) -/

/-- Concrete 16-constructor deterministic partial transducer syntax over binary words.
Every constructor has explicit operational step-cost semantics `execDet` ensuring
output length never exceeds input length plus steps spent. -/
inductive DetFnProg : Type
  -- Identity transducer `x ↦ some x`.
  | id : DetFnProg
  -- Constant transducer `x ↦ some w`.
  | const : Word → DetFnProg
  -- Undefined / rejecting partial transducer `x ↦ none`.
  | undef : DetFnProg
  -- Prepend a constant bit to the output of `p`.
  | cons : Bool → DetFnProg → DetFnProg
  -- Extract leading bit as a singleton word (or `[]` on empty word).
  | head : DetFnProg → DetFnProg
  -- Drop leading bit (or `[]` on empty word).
  | tail : DetFnProg → DetFnProg
  -- Concatenate outputs of `p` and `q`.
  | append : DetFnProg → DetFnProg → DetFnProg
  -- Prefix-free pair of outputs of `p` and `q`.
  | pair : DetFnProg → DetFnProg → DetFnProg
  -- First projection of a paired word.
  | fst : DetFnProg → DetFnProg
  -- Second projection of a paired word.
  | snd : DetFnProg → DetFnProg
  -- Structural equality test returning `[true]` or `[false]`.
  | eq : DetFnProg → DetFnProg → DetFnProg
  -- Prefix test `p(x) <+: q(x)` returning `[true]` or `[false]`.
  | isPrefix : DetFnProg → DetFnProg → DetFnProg
  -- Conditional branch testing whether `c(x)` begins with `true`.
  | cond : DetFnProg → DetFnProg → DetFnProg → DetFnProg
  -- Sequential composition `g ∘ f` (strict in `none`).
  | comp : DetFnProg → DetFnProg → DetFnProg
  -- Fallback operator: run `p`; if `p` halts with `none`, run `q`.
  | tryElse : DetFnProg → DetFnProg → DetFnProg
  -- Bounded bit-fold: split input as `(iter, ctx)`, initialize `acc := init ctx`, and
  -- fold `acc := step (pairWord [b] (pairWord acc ctx))` over `b ∈ iter`.
  | foldBits : DetFnProg → DetFnProg → DetFnProg
  deriving DecidableEq, Repr

/-- Helper executing a unary post-processing operation with explicit step cost. -/
def execUnary (fn : Word → Word) (cost : Word → ℕ)
    (sub : Option (Option Word × ℕ)) (fuel : ℕ) : Option (Option Word × ℕ) :=
  match sub with
  | none => none
  | some (none, s) => some (none, s)
  | some (some y, s) =>
    let extra := cost y
    if s + extra ≤ fuel then some (some (fn y), s + extra) else none

/-- Helper executing a binary post-processing operation with explicit step cost. -/
def execBinary (fn : Word → Word → Word) (cost : Word → Word → ℕ)
    (sub1 : Option (Option Word × ℕ)) (run2 : ℕ → Option (Option Word × ℕ))
    (fuel : ℕ) : Option (Option Word × ℕ) :=
  match sub1 with
  | none => none
  | some (none, s₁) => some (none, s₁)
  | some (some u, s₁) =>
    match run2 (fuel - s₁) with
    | none => none
    | some (none, s₂) => some (none, s₁ + s₂)
    | some (some v, s₂) =>
      let extra := cost u v
      if s₁ + s₂ + extra ≤ fuel then some (some (fn u v), s₁ + s₂ + extra) else none

/-- Helper executing the loop body of `DetFnProg.foldBits` structurally over `iter`. -/
def execFoldBits (stepFn : Word → ℕ → Option (Option Word × ℕ))
    (iter ctx acc : Word) (remFuel spent : ℕ) : Option (Option Word × ℕ) :=
  match iter with
  | [] => some (some acc, spent)
  | b :: rest =>
    let arg := pairWord [b] (pairWord acc ctx)
    let overhead := arg.length + 1
    if overhead ≤ remFuel then
      match stepFn arg (remFuel - overhead) with
      | none => none
      | some (none, s) => some (none, spent + overhead + s)
      | some (some acc', s) =>
        execFoldBits stepFn rest ctx acc' (remFuel - overhead - s) (spent + overhead + s)
    else none

/-- Extract the leading bit as a singleton word, or `[]` on the empty word. -/
def headWord : Word → Word
  | [] => []
  | b :: _ => [b]

/-- Step-counted operational semantics of `DetFnProg`.
Returns `none` if fuel is exhausted, `some (none, s)` if the transducer halts undefined (`⊥`)
in `s` steps, and `some (some y, s)` if it halts with output `y` in `s` steps. -/
def execDet : DetFnProg → Word → ℕ → Option (Option Word × ℕ)
  | .id, x, fuel => if 1 ≤ fuel then some (some x, 1) else none
  | .const w, _, fuel => let cost := w.length + 1; if cost ≤ fuel then some (some w, cost) else none
  | .undef, _, fuel => if 1 ≤ fuel then some (none, 1) else none
  | .cons b p, x, fuel => execUnary (fun y => b :: y) (fun _ => 1) (execDet p x fuel) fuel
  | .head p, x, fuel => execUnary headWord (fun _ => 1) (execDet p x fuel) fuel
  | .tail p, x, fuel => execUnary List.tail (fun _ => 1) (execDet p x fuel) fuel
  | .append p q, x, fuel =>
    execBinary (· ++ ·) (fun u v => u.length + v.length + 1) (execDet p x fuel) (execDet q x) fuel
  | .pair p q, x, fuel =>
    execBinary pairWord (fun u v => 2 * u.length + v.length + 3) (execDet p x fuel) (execDet q x) fuel
  | .fst p, x, fuel => execUnary fstWord (fun w => w.length + 1) (execDet p x fuel) fuel
  | .snd p, x, fuel => execUnary sndWord (fun w => w.length + 1) (execDet p x fuel) fuel
  | .eq p q, x, fuel =>
    execBinary (fun u v => [decide (u = v)]) (fun u v => u.length + v.length + 1) (execDet p x fuel) (execDet q x) fuel
  | .isPrefix p q, x, fuel =>
    execBinary (fun u v => [decide (u <+: v)]) (fun u v => u.length + v.length + 1)
      (execDet p x fuel) (execDet q x) fuel
  | .cond c t e, x, fuel =>
    match execDet c x fuel with
    | none => none
    | some (none, s₁) => some (none, s₁)
    | some (some co, s₁) =>
      if s₁ + 1 ≤ fuel then
        match co with
        | true :: _ => match execDet t x (fuel - s₁ - 1) with | none => none | some (res, s₂) => some (res, s₁ + 1 + s₂)
        | _ => match execDet e x (fuel - s₁ - 1) with | none => none | some (res, s₂) => some (res, s₁ + 1 + s₂)
      else none
  | .comp g f, x, fuel =>
    match execDet f x fuel with
    | none => none
    | some (none, s₁) => some (none, s₁)
    | some (some y, s₁) =>
      if s₁ + 1 ≤ fuel then
        match execDet g y (fuel - s₁ - 1) with | none => none | some (res, s₂) => some (res, s₁ + 1 + s₂)
      else none
  | .tryElse p q, x, fuel =>
    match execDet p x fuel with
    | none => none
    | some (some y, s₁) => some (some y, s₁)
    | some (none, s₁) =>
      if s₁ + 1 ≤ fuel then
        match execDet q x (fuel - s₁ - 1) with | none => none | some (res, s₂) => some (res, s₁ + 1 + s₂)
      else none
  | .foldBits init step, w, fuel =>
    let cost0 := w.length + 1
    if cost0 ≤ fuel then
      let p := splitPairAux w
      match execDet init p.2 (fuel - cost0) with
      | none => none
      | some (none, s₀) => some (none, cost0 + s₀)
      | some (some acc₀, s₀) => execFoldBits (execDet step) p.1 p.2 acc₀ (fuel - cost0 - s₀) (cost0 + s₀)
    else none

private theorem execUnary_steps_len {fn : Word → Word} {cost : Word → ℕ}
    {sub : Option (Option Word × ℕ)} {fuel xlen : ℕ} {res : Option Word} {s : ℕ}
    (hSub : ∀ r s₀, sub = some (r, s₀) → s₀ ≤ fuel ∧ ∀ u, r = some u → u.length ≤ xlen + s₀)
    (hFn : ∀ u, (fn u).length ≤ u.length + cost u)
    (h : execUnary fn cost sub fuel = some (res, s)) :
    s ≤ fuel ∧ ∀ y, res = some y → y.length ≤ xlen + s := by
  unfold execUnary at h
  cases sub with
  | none => cases h
  | some p =>
    rcases p with ⟨r, s₀⟩; have ⟨h0, hl0⟩ := hSub r s₀ rfl
    cases r with
    | none => cases h; exact ⟨h0, fun _ hy => by cases hy⟩
    | some u =>
      dsimp only at h; split_ifs at h with hle; cases h
      exact ⟨hle, fun y hy => by cases hy; have := hl0 u rfl; have := hFn u; omega⟩

private theorem execBinary_steps_len {fn : Word → Word → Word} {cost : Word → Word → ℕ}
    {sub1 : Option (Option Word × ℕ)} {run2 : ℕ → Option (Option Word × ℕ)}
    {fuel xlen : ℕ} {res : Option Word} {s : ℕ}
    (h1 : ∀ r s₁, sub1 = some (r, s₁) → s₁ ≤ fuel)
    (h2 : ∀ f r s₂, run2 f = some (r, s₂) → s₂ ≤ f)
    (hFn : ∀ u v, (fn u v).length ≤ cost u v)
    (h : execBinary fn cost sub1 run2 fuel = some (res, s)) :
    s ≤ fuel ∧ ∀ y, res = some y → y.length ≤ xlen + s := by
  unfold execBinary at h
  cases sub1 with
  | none => cases h
  | some p₁ =>
    rcases p₁ with ⟨o₁, s₁⟩; have hs₁ := h1 o₁ s₁ rfl
    cases o₁ with
    | none => cases h; exact ⟨hs₁, fun _ hy => by cases hy⟩
    | some u =>
      dsimp only at h
      cases hr2 : run2 (fuel - s₁) with
      | none => rw [hr2] at h; cases h
      | some p₂ =>
        rcases p₂ with ⟨o₂, s₂⟩; rw [hr2] at h; have hs₂ := h2 _ o₂ s₂ hr2
        cases o₂ with
        | none => cases h; exact ⟨by omega, fun _ hy => by cases hy⟩
        | some v =>
          dsimp only at h; split_ifs at h with hle; cases h
          exact ⟨hle, fun y hy => by cases hy; have := hFn u v; omega⟩

private theorem execFoldBits_steps_len {stepFn : Word → ℕ → Option (Option Word × ℕ)}
    (hStep : ∀ u f r s, stepFn u f = some (r, s) → s ≤ f ∧ ∀ y, r = some y → y.length ≤ u.length + s) :
    ∀ iter ctx acc remFuel spent res s,
      acc.length ≤ ctx.length + spent →
      execFoldBits stepFn iter ctx acc remFuel spent = some (res, s) →
      (spent ≤ s ∧ s ≤ spent + remFuel) ∧ ∀ y, res = some y → y.length ≤ ctx.length + s := by
  intro iter
  induction iter with
  | nil =>
    intro ctx acc remFuel spent res s hacc h; unfold execFoldBits at h; cases h
    exact ⟨⟨le_rfl, Nat.le_add_right _ _⟩, fun y hy => by cases hy; exact hacc⟩
  | cons b rest ih =>
    intro ctx acc remFuel spent res s hacc h; unfold execFoldBits at h; dsimp only at h
    split_ifs at h with hov
    cases hst : stepFn (pairWord [b] (pairWord acc ctx))
        (remFuel - ((pairWord [b] (pairWord acc ctx)).length + 1)) with
    | none => rw [hst] at h; cases h
    | some p =>
      rcases p with ⟨r, s₁⟩; rw [hst] at h; have ⟨hs₁, hl₁⟩ := hStep _ _ _ _ hst
      cases r with
      | none => cases h; exact ⟨⟨by omega, by omega⟩, fun _ hy => by cases hy⟩
      | some acc' =>
        have hlen' := hl₁ acc' rfl
        have ⟨⟨hlo, hhi⟩, hyl⟩ := ih ctx acc' _ _ res s (by omega) h
        exact ⟨⟨by omega, by omega⟩, hyl⟩

private theorem execDet_steps_and_len :
    ∀ (p : DetFnProg) (x : Word) (fuel : ℕ) (res : Option Word) (s : ℕ),
      execDet p x fuel = some (res, s) →
      s ≤ fuel ∧ ∀ y, res = some y → y.length ≤ x.length + s := by
  intro p
  induction p with
  | id =>
    intro x fuel res s h; unfold execDet at h; split_ifs at h with hle; cases h
    exact ⟨hle, fun y hy => by cases hy; omega⟩
  | const w =>
    intro x fuel res s h; unfold execDet at h; dsimp only at h; split_ifs at h with hle; cases h
    exact ⟨hle, fun y hy => by cases hy; omega⟩
  | undef =>
    intro x fuel res s h; unfold execDet at h; split_ifs at h with hle; cases h
    exact ⟨hle, fun _ hy => by cases hy⟩
  | cons _ _ ih =>
    intro x fuel res s h; unfold execDet at h
    exact execUnary_steps_len (fun r s₀ hp => ih x fuel r s₀ hp) (fun _ => by simp) h
  | head _ ih =>
    intro x fuel res s h; unfold execDet at h
    exact execUnary_steps_len (fun r s₀ hp => ih x fuel r s₀ hp)
      (fun u => by cases u <;> simp [headWord]) h
  | tail _ ih =>
    intro x fuel res s h; unfold execDet at h
    exact execUnary_steps_len (fun r s₀ hp => ih x fuel r s₀ hp)
      (fun u => by cases u with | nil => simp | cons _ _ => simp; omega) h
  | append _ _ ihp ihq | eq _ _ ihp ihq | isPrefix _ _ ihp ihq =>
    intro x fuel res s h; unfold execDet at h
    exact execBinary_steps_len (fun r s₁ hp => (ihp x fuel r s₁ hp).1)
      (fun f r s₂ hq => (ihq x f r s₂ hq).1) (fun _ _ => by simp) h
  | pair _ _ ihp ihq =>
    intro x fuel res s h; unfold execDet at h
    exact execBinary_steps_len (fun r s₁ hp => (ihp x fuel r s₁ hp).1)
      (fun f r s₂ hq => (ihq x f r s₂ hq).1) (fun _ _ => by simp [pairWord_length]) h
  | fst _ ih =>
    intro x fuel res s h; unfold execDet at h
    exact execUnary_steps_len (fun r s₀ hp => ih x fuel r s₀ hp)
      (fun u => by have := fstWord_length_le u; omega) h
  | snd _ ih =>
    intro x fuel res s h; unfold execDet at h
    exact execUnary_steps_len (fun r s₀ hp => ih x fuel r s₀ hp)
      (fun u => by have := sndWord_length_le u; omega) h
  | cond c t e ihc iht ihe =>
    intro x fuel res s h; unfold execDet at h
    cases hc : execDet c x fuel with
    | none => rw [hc] at h; cases h
    | some p₁ =>
      rcases p₁ with ⟨o₁, s₁⟩; rw [hc] at h; have h1 := (ihc x fuel o₁ s₁ hc).1
      cases o₁ with
      | none => cases h; exact ⟨h1, fun _ hy => by cases hy⟩
      | some co =>
        dsimp only at h; split_ifs at h with hle
        cases co with
        | nil =>
          dsimp only at h; cases he : execDet e x (fuel - s₁ - 1) with
          | none => rw [he] at h; cases h
          | some p₂ =>
            rcases p₂ with ⟨o₂, s₂⟩; rw [he] at h; have ⟨h2, hl2⟩ := ihe x _ o₂ s₂ he; cases h
            exact ⟨by omega, fun y hy => by have := hl2 y hy; omega⟩
        | cons b _ =>
          cases b with
          | true =>
            dsimp only at h; cases ht : execDet t x (fuel - s₁ - 1) with
            | none => rw [ht] at h; cases h
            | some p₂ =>
              rcases p₂ with ⟨o₂, s₂⟩; rw [ht] at h; have ⟨h2, hl2⟩ := iht x _ o₂ s₂ ht; cases h
              exact ⟨by omega, fun y hy => by have := hl2 y hy; omega⟩
          | false =>
            dsimp only at h; cases he : execDet e x (fuel - s₁ - 1) with
            | none => rw [he] at h; cases h
            | some p₂ =>
              rcases p₂ with ⟨o₂, s₂⟩; rw [he] at h; have ⟨h2, hl2⟩ := ihe x _ o₂ s₂ he; cases h
              exact ⟨by omega, fun y hy => by have := hl2 y hy; omega⟩
  | comp g f ihg ihf =>
    intro x fuel res s h; unfold execDet at h
    cases hf : execDet f x fuel with
    | none => rw [hf] at h; cases h
    | some p₁ =>
      rcases p₁ with ⟨o₁, s₁⟩; rw [hf] at h; have ⟨h1, hl1⟩ := ihf x fuel o₁ s₁ hf
      cases o₁ with
      | none => cases h; exact ⟨h1, fun _ hy => by cases hy⟩
      | some z =>
        dsimp only at h; split_ifs at h with hle
        cases hg : execDet g z (fuel - s₁ - 1) with
        | none => rw [hg] at h; cases h
        | some p₂ =>
          rcases p₂ with ⟨o₂, s₂⟩; rw [hg] at h; have ⟨h2, hl2⟩ := ihg z _ o₂ s₂ hg; cases h
          exact ⟨by omega, fun y hy => by have := hl1 z rfl; have := hl2 y hy; omega⟩
  | tryElse p q ihp ihq =>
    intro x fuel res s h; unfold execDet at h
    cases hp : execDet p x fuel with
    | none => rw [hp] at h; cases h
    | some p₁ =>
      rcases p₁ with ⟨o₁, s₁⟩; rw [hp] at h; have ⟨h1, hl1⟩ := ihp x fuel o₁ s₁ hp
      cases o₁ with
      | some u => cases h; exact ⟨h1, fun y hy => hl1 y hy⟩
      | none =>
        dsimp only at h; split_ifs at h with hle
        cases hq : execDet q x (fuel - s₁ - 1) with
        | none => rw [hq] at h; cases h
        | some p₂ =>
          rcases p₂ with ⟨o₂, s₂⟩; rw [hq] at h; have ⟨h2, hl2⟩ := ihq x _ o₂ s₂ hq; cases h
          exact ⟨by omega, fun y hy => by have := hl2 y hy; omega⟩
  | foldBits init step ihi ihs =>
    intro w fuel res s h; unfold execDet at h; dsimp only at h; split_ifs at h with h0
    cases hi : execDet init (splitPairAux w).2 (fuel - (w.length + 1)) with
    | none => rw [hi] at h; cases h
    | some p₀ =>
      rcases p₀ with ⟨o₀, s₀⟩; rw [hi] at h; have ⟨h1, hl1⟩ := ihi _ _ o₀ s₀ hi
      cases o₀ with
      | none => cases h; exact ⟨by omega, fun _ hy => by cases hy⟩
      | some acc₀ =>
        have hlen₀ := hl1 acc₀ rfl
        have ⟨⟨_, hhi⟩, hyl⟩ := execFoldBits_steps_len ihs (splitPairAux w).1 (splitPairAux w).2 acc₀
          (fuel - (w.length + 1) - s₀) (w.length + 1 + s₀) res s (by omega) h
        have hsnd := splitPairAux_length_le w
        exact ⟨by omega, fun y hy => by have := hyl y hy; omega⟩

/-- Every halting `execDet` execution consumes at most the provided fuel. -/
theorem execDet_steps_le (p : DetFnProg) (x : Word) (fuel : ℕ) (res : Option Word) (s : ℕ)
    (h : execDet p x fuel = some (res, s)) : s ≤ fuel :=
  (execDet_steps_and_len p x fuel res s h).1

/-- Fundamental step-to-output-length bound: any output produced by `execDet` has length at most
the input length plus the number of steps executed. -/
theorem execDet_output_len_le (p : DetFnProg) (x : Word) (fuel : ℕ) (y : Word) (s : ℕ)
    (h : execDet p x fuel = some (some y, s)) : y.length ≤ x.length + s :=
  (execDet_steps_and_len p x fuel (some y) s h).2 y rfl

private theorem execUnary_mono {fn : Word → Word} {cost : Word → ℕ}
    {run : ℕ → Option (Option Word × ℕ)} {f₁ f₂ : ℕ} {res : Option Word} {s : ℕ} (hle : f₁ ≤ f₂)
    (hMono : ∀ r s₀, run f₁ = some (r, s₀) → run f₂ = some (r, s₀))
    (h : execUnary fn cost (run f₁) f₁ = some (res, s)) :
    execUnary fn cost (run f₂) f₂ = some (res, s) := by
  unfold execUnary at h ⊢
  cases hr : run f₁ with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨r, s₀⟩; rw [hr] at h; rw [hMono r s₀ hr]
    cases r with
    | none => exact h
    | some _ => dsimp only at h ⊢; split_ifs at h with h1; simp only [le_trans h1 hle, ↓reduceIte]; exact h

private theorem execBinary_mono {fn : Word → Word → Word} {cost : Word → Word → ℕ}
    {run1 run2 : ℕ → Option (Option Word × ℕ)} {f₁ f₂ : ℕ} {res : Option Word} {s : ℕ} (hle : f₁ ≤ f₂)
    (hM1 : ∀ r s₁, run1 f₁ = some (r, s₁) → run1 f₂ = some (r, s₁))
    (hM2 : ∀ g₁ g₂ r s₂, g₁ ≤ g₂ → run2 g₁ = some (r, s₂) → run2 g₂ = some (r, s₂))
    (h : execBinary fn cost (run1 f₁) run2 f₁ = some (res, s)) :
    execBinary fn cost (run1 f₂) run2 f₂ = some (res, s) := by
  unfold execBinary at h ⊢
  cases hr1 : run1 f₁ with
  | none => rw [hr1] at h; cases h
  | some p₁ =>
    rcases p₁ with ⟨o₁, s₁⟩; rw [hr1] at h; rw [hM1 o₁ s₁ hr1]
    cases o₁ with
    | none => exact h
    | some _ =>
      dsimp only at h ⊢
      cases hr2 : run2 (f₁ - s₁) with
      | none => rw [hr2] at h; cases h
      | some p₂ =>
        rcases p₂ with ⟨o₂, s₂⟩; rw [hr2] at h; rw [hM2 _ _ o₂ s₂ (Nat.sub_le_sub_right hle _) hr2]
        cases o₂ with
        | none => exact h
        | some _ => dsimp only at h ⊢; split_ifs at h with h1; simp only [le_trans h1 hle, ↓reduceIte]; exact h

private theorem execFoldBits_mono {stepFn : Word → ℕ → Option (Option Word × ℕ)}
    (hMono : ∀ u f₁ f₂ r s, f₁ ≤ f₂ → stepFn u f₁ = some (r, s) → stepFn u f₂ = some (r, s)) :
    ∀ iter ctx acc f₁ f₂ spent res s, f₁ ≤ f₂ →
      execFoldBits stepFn iter ctx acc f₁ spent = some (res, s) →
      execFoldBits stepFn iter ctx acc f₂ spent = some (res, s) := by
  intro iter
  induction iter with
  | nil => intro _ _ _ _ _ _ _ _ h; exact h
  | cons b rest ih =>
    intro ctx acc f₁ f₂ spent res s hle h
    unfold execFoldBits at h ⊢; dsimp only at h ⊢; split_ifs at h with hov
    simp only [le_trans hov hle, ↓reduceIte]
    cases hst : stepFn (pairWord [b] (pairWord acc ctx))
        (f₁ - ((pairWord [b] (pairWord acc ctx)).length + 1)) with
    | none => rw [hst] at h; cases h
    | some p =>
      rcases p with ⟨r, s₁⟩; rw [hst] at h; rw [hMono _ _ _ r s₁ (Nat.sub_le_sub_right hle _) hst]
      cases r with
      | none => exact h
      | some acc' => exact ih ctx acc' _ _ _ res s (Nat.sub_le_sub_right (Nat.sub_le_sub_right hle _) _) h

/-- Fuel monotonicity: increasing fuel preserves every halting `execDet` result and step count. -/
theorem execDet_mono : ∀ (p : DetFnProg) (x : Word) (f₁ f₂ : ℕ) (res : Option Word) (s : ℕ),
    f₁ ≤ f₂ → execDet p x f₁ = some (res, s) → execDet p x f₂ = some (res, s) := by
  intro p
  induction p with
  | id | undef =>
    intro x f₁ f₂ res s hle h; unfold execDet at h ⊢; split_ifs at h with h1
    simp only [le_trans h1 hle, ↓reduceIte]; exact h
  | const w =>
    intro x f₁ f₂ res s hle h; unfold execDet at h ⊢; dsimp only at h ⊢; split_ifs at h with h1
    simp only [le_trans h1 hle, ↓reduceIte]; exact h
  | cons _ _ ih | head _ ih | tail _ ih | fst _ ih | snd _ ih =>
    intro x f₁ f₂ res s hle h; unfold execDet at h ⊢
    exact execUnary_mono hle (fun r s₀ hp => ih x f₁ f₂ r s₀ hle hp) h
  | append _ _ ihp ihq | pair _ _ ihp ihq | eq _ _ ihp ihq | isPrefix _ _ ihp ihq =>
    intro x f₁ f₂ res s hle h; unfold execDet at h ⊢
    exact execBinary_mono hle (fun r s₁ hp => ihp x f₁ f₂ r s₁ hle hp)
      (fun g₁ g₂ r s₂ hg hq => ihq x g₁ g₂ r s₂ hg hq) h
  | cond c t e ihc iht ihe =>
    intro x f₁ f₂ res s hle h; unfold execDet at h ⊢
    cases hc : execDet c x f₁ with
    | none => rw [hc] at h; cases h
    | some p₁ =>
      rcases p₁ with ⟨o₁, s₁⟩; rw [hc] at h; rw [ihc x f₁ f₂ o₁ s₁ hle hc]
      cases o₁ with
      | none => exact h
      | some co =>
        dsimp only at h ⊢; split_ifs at h with h1; simp only [le_trans h1 hle, ↓reduceIte]
        cases co with
        | nil =>
          dsimp only at h ⊢; cases he : execDet e x (f₁ - s₁ - 1) with
          | none => rw [he] at h; cases h
          | some p₂ =>
            rcases p₂ with ⟨o₂, s₂⟩; rw [he] at h
            rw [ihe x _ _ o₂ s₂ (Nat.sub_le_sub_right (Nat.sub_le_sub_right hle _) _) he]; exact h
        | cons b _ =>
          cases b with
          | true =>
            dsimp only at h ⊢; cases ht : execDet t x (f₁ - s₁ - 1) with
            | none => rw [ht] at h; cases h
            | some p₂ =>
              rcases p₂ with ⟨o₂, s₂⟩; rw [ht] at h
              rw [iht x _ _ o₂ s₂ (Nat.sub_le_sub_right (Nat.sub_le_sub_right hle _) _) ht]; exact h
          | false =>
            dsimp only at h ⊢; cases he : execDet e x (f₁ - s₁ - 1) with
            | none => rw [he] at h; cases h
            | some p₂ =>
              rcases p₂ with ⟨o₂, s₂⟩; rw [he] at h
              rw [ihe x _ _ o₂ s₂ (Nat.sub_le_sub_right (Nat.sub_le_sub_right hle _) _) he]; exact h
  | comp g f ihg ihf =>
    intro x f₁ f₂ res s hle h; unfold execDet at h ⊢
    cases hf : execDet f x f₁ with
    | none => rw [hf] at h; cases h
    | some p₁ =>
      rcases p₁ with ⟨o₁, s₁⟩; rw [hf] at h; rw [ihf x f₁ f₂ o₁ s₁ hle hf]
      cases o₁ with
      | none => exact h
      | some y =>
        dsimp only at h ⊢; split_ifs at h with h1; simp only [le_trans h1 hle, ↓reduceIte]
        cases hg : execDet g y (f₁ - s₁ - 1) with
        | none => rw [hg] at h; cases h
        | some p₂ =>
          rcases p₂ with ⟨o₂, s₂⟩; rw [hg] at h
          rw [ihg y _ _ o₂ s₂ (Nat.sub_le_sub_right (Nat.sub_le_sub_right hle _) _) hg]; exact h
  | tryElse p q ihp ihq =>
    intro x f₁ f₂ res s hle h; unfold execDet at h ⊢
    cases hp : execDet p x f₁ with
    | none => rw [hp] at h; cases h
    | some p₁ =>
      rcases p₁ with ⟨o₁, s₁⟩; rw [hp] at h; rw [ihp x f₁ f₂ o₁ s₁ hle hp]
      cases o₁ with
      | some _ => exact h
      | none =>
        dsimp only at h ⊢; split_ifs at h with h1; simp only [le_trans h1 hle, ↓reduceIte]
        cases hq : execDet q x (f₁ - s₁ - 1) with
        | none => rw [hq] at h; cases h
        | some p₂ =>
          rcases p₂ with ⟨o₂, s₂⟩; rw [hq] at h
          rw [ihq x _ _ o₂ s₂ (Nat.sub_le_sub_right (Nat.sub_le_sub_right hle _) _) hq]; exact h
  | foldBits init step ihi ihs =>
    intro w f₁ f₂ res s hle h; unfold execDet at h ⊢; dsimp only at h ⊢
    split_ifs at h with h0; simp only [le_trans h0 hle, ↓reduceIte]
    cases hi : execDet init (splitPairAux w).2 (f₁ - (w.length + 1)) with
    | none => rw [hi] at h; cases h
    | some p₀ =>
      rcases p₀ with ⟨o₀, s₀⟩; rw [hi] at h
      rw [ihi _ _ _ o₀ s₀ (Nat.sub_le_sub_right hle _) hi]
      cases o₀ with
      | none => exact h
      | some acc₀ =>
        exact execFoldBits_mono ihs (splitPairAux w).1 (splitPairAux w).2 acc₀
          (f₁ - (w.length + 1) - s₀) (f₂ - (w.length + 1) - s₀) (w.length + 1 + s₀) res s
          (Nat.sub_le_sub_right (Nat.sub_le_sub_right hle _) _) h

/-- Determinism of `execDet`: two halting runs on the same input agree on output and steps. -/
theorem execDet_det {p : DetFnProg} {x : Word} {f₁ f₂ : ℕ} {r₁ r₂ : Option Word} {s₁ s₂ : ℕ}
    (h₁ : execDet p x f₁ = some (r₁, s₁)) (h₂ : execDet p x f₂ = some (r₂, s₂)) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hm₁ := execDet_mono p x f₁ (max f₁ f₂) r₁ s₁ (le_max_left _ _) h₁
  have hm₂ := execDet_mono p x f₂ (max f₁ f₂) r₂ s₂ (le_max_right _ _) h₂
  rw [hm₁] at hm₂
  cases hm₂
  exact ⟨rfl, rfl⟩

/-! ## Section 4: Polynomial-Time Deterministic Transducers (`PolyDetProg`) and Combinators -/

/-- A concrete polynomial-time deterministic partial transducer: bundles a `DetFnProg` AST,
explicit polynomial step-bound constants `(c, d)`, its semantic partial function `eval`, and a
machine-checked halting proof within `polyBound c d x.length` steps on every input `x`. -/
structure PolyDetProg where
  -- Underlying concrete transducer program.
  prog : DetFnProg
  -- Multiplicative/additive polynomial constant.
  c : ℕ
  -- Polynomial degree.
  d : ℕ
  -- Semantic partial function computed by `prog`.
  eval : Word → Option Word
  -- Proof that `prog` halts with `eval x` within `polyBound c d x.length` steps on every `x`.
  halts : ∀ x : Word, ∃ s : ℕ, s ≤ polyBound c d x.length ∧
    execDet prog x (polyBound c d x.length) = some (eval x, s)

/-- Replace the semantic function of a `PolyDetProg` with an extensionally equal one. -/
def PolyDetProg.ofEq (P : PolyDetProg) (f : Word → Option Word)
    (heq : ∀ x, P.eval x = f x) : PolyDetProg where
  prog := P.prog
  c := P.c
  d := P.d
  eval := f
  halts x := by
    obtain ⟨s, hs, hexec⟩ := P.halts x
    exact ⟨s, hs, by rw [← heq x]; exact hexec⟩

/-- Running a `PolyDetProg` with any fuel at least `polyBound P.c P.d x.length` produces `P.eval x`. -/
theorem PolyDetProg.exec_of_le (P : PolyDetProg) (x : Word) (fuel : ℕ)
    (hf : polyBound P.c P.d x.length ≤ fuel) :
    ∃ s : ℕ, s ≤ polyBound P.c P.d x.length ∧ execDet P.prog x fuel = some (P.eval x, s) := by
  obtain ⟨s, hs, hexec⟩ := P.halts x
  exact ⟨s, hs, execDet_mono P.prog x _ fuel _ s hf hexec⟩

/-- Automatic polynomial output-length bound for every `PolyDetProg`. -/
theorem PolyDetProg.output_len_le (P : PolyDetProg) (x y : Word) (h : P.eval x = some y) :
    y.length ≤ x.length + polyBound P.c P.d x.length := by
  obtain ⟨s, hs, hexec⟩ := P.halts x
  rw [h] at hexec
  have hlen := execDet_output_len_le P.prog x _ y s hexec
  omega

/-- Simplified polynomial output-length bound for `PolyDetProg`. -/
theorem PolyDetProg.output_len_poly (P : PolyDetProg) (x y : Word) (h : P.eval x = some y) :
    y.length ≤ polyBound (P.c + 1) (max P.d 1) x.length := by
  have h1 := P.output_len_le x y h
  have h2 : x.length ≤ polyBound 1 1 x.length := by
    have := linear_le_polyBound 1 0 x.length; simpa using this
  have h3 := polyBound_add_le P.c P.d 1 1 x.length
  omega

/-- Quadratic-vs-exponential domination: `n ^ 2 ≤ 2 ^ n` for all `n ≥ 4`. -/
theorem sq_le_pow2 {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with heq | hgt
    · rw [← heq]; decide
    · have hk : 4 ≤ k := by omega
      have hih := ih hk
      have hlin : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc
        (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hlin _
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Explicit computable witness that `k * (m + 1) ^ d < 2 ^ m` for `m = 2 ^ (k + 2 * d + 4)`. -/
theorem poly_lt_pow2_explicit (k d : ℕ) :
    let m := 2 ^ (k + 2 * d + 4)
    k * (m + 1) ^ d < 2 ^ m := by
  dsimp only
  set r := k + 2 * d + 4
  have hr4 : 4 ≤ r := by omega
  have hr2 : r ^ 2 ≤ 2 ^ r := sq_le_pow2 hr4
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have h1 : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
    omega
  have hpow : (2 ^ r + 1) ^ d ≤ 2 ^ ((r + 1) * d) := by
    calc
      (2 ^ r + 1) ^ d ≤ (2 ^ (r + 1)) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ ((r + 1) * d) := by rw [← Nat.pow_mul]
  have hexp : k + (r + 1) * d ≤ r ^ 2 := by
    have hrDef : r = k + 2 * d + 4 := rfl
    nlinarith
  have hle_exp : k + (r + 1) * d ≤ 2 ^ r := le_trans hexp hr2
  calc
    k * (2 ^ r + 1) ^ d ≤ k * 2 ^ ((r + 1) * d) := Nat.mul_le_mul_left k hpow
    _ < 2 ^ k * 2 ^ ((r + 1) * d) := Nat.mul_lt_mul_of_pos_right hk_lt (Nat.pos_of_ne_zero (by positivity))
    _ = 2 ^ (k + (r + 1) * d) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by omega) hle_exp

/-- Non-vacuity witness: no `PolyDetProg` can compute the exponential-length output function
`x ↦ some (unaryOfNat (2 ^ x.length))`. -/
theorem no_polyDetProg_exp_output :
    ¬ ∃ P : PolyDetProg, ∀ x : Word, P.eval x = some (unaryOfNat (2 ^ x.length)) := by
  rintro ⟨P, hP⟩
  let C := P.c + 1
  let D := max P.d 1
  let m := 2 ^ (2 * C + 2 * D + 4)
  have hbound : 2 ^ m ≤ polyBound C D m := by
    have h := P.output_len_poly (unaryOfNat m) (unaryOfNat (2 ^ m)) (by simpa using hP (unaryOfNat m))
    simpa [C, D] using h
  have hle2 : 2 ^ m ≤ 2 * C * (m + 1) ^ D := le_trans hbound (polyBound_le_two_mul C D m)
  have hlt : 2 * C * (m + 1) ^ D < 2 ^ m := poly_lt_pow2_explicit (2 * C) D
  omega

/-- Pure semantic specification of `DetFnProg.foldBits` given a step function. -/
def foldBitsEval (stepEval : Word → Option Word) (iter ctx acc : Word) : Option Word :=
  match iter with
  | [] => some acc
  | b :: rest =>
    match stepEval (pairWord [b] (pairWord acc ctx)) with
    | none => none
    | some acc' => foldBitsEval stepEval rest ctx acc'

/-- Helper: `foldBitsEval` splits across list append. -/
theorem foldBitsEval_append (stepEval : Word → Option Word) (u v ctx acc : Word) :
    foldBitsEval stepEval (u ++ v) ctx acc =
      match foldBitsEval stepEval u ctx acc with
      | none => none
      | some acc' => foldBitsEval stepEval v ctx acc' := by
  induction u generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.cons_append, foldBitsEval]
    cases stepEval (pairWord [b] (pairWord acc ctx)) with
    | none => rfl
    | some acc' => exact ih acc'

/-- Helper: executing `execFoldBits` with a polynomial step budget matching `foldBitsEval`. -/
private theorem execFoldBits_of_poly (step : PolyDetProg) (B M : ℕ)
    (hB : ∀ acc ctx b, acc.length ≤ M → ctx.length ≤ M →
      (pairWord [b] (pairWord acc ctx)).length + 1 +
        polyBound step.c step.d (pairWord [b] (pairWord acc ctx)).length ≤ B) :
    ∀ (iter ctx acc : Word) (spent remFuel : ℕ),
      ctx.length ≤ M →
      (∀ pref suf acc', iter = pref ++ suf →
        foldBitsEval step.eval pref ctx acc = some acc' → acc'.length ≤ M) →
      iter.length * B ≤ remFuel →
      ∃ s : ℕ, s ≤ spent + iter.length * B ∧
        execFoldBits (execDet step.prog) iter ctx acc remFuel spent =
          some (foldBitsEval step.eval iter ctx acc, s) := by
  intro iter
  induction iter with
  | nil =>
    intro ctx acc spent remFuel _ _ _
    exact ⟨spent, by simp, rfl⟩
  | cons b rest ih =>
    intro ctx acc spent remFuel hctx hM hfuel
    have haccM : acc.length ≤ M := hM [] (b :: rest) acc rfl rfl
    have hargB := hB acc ctx b haccM hctx
    have hrem : B ≤ remFuel := by
      have : 1 * B ≤ (rest.length + 1) * B := Nat.mul_le_mul_right B (Nat.succ_pos _)
      simp only [List.length_cons] at hfuel
      omega
    have hov : (pairWord [b] (pairWord acc ctx)).length + 1 ≤ remFuel := by omega
    have hstFuel : polyBound step.c step.d (pairWord [b] (pairWord acc ctx)).length ≤
        remFuel - ((pairWord [b] (pairWord acc ctx)).length + 1) := by omega
    obtain ⟨s₁, hs₁, hst⟩ := step.exec_of_le (pairWord [b] (pairWord acc ctx))
      (remFuel - ((pairWord [b] (pairWord acc ctx)).length + 1)) hstFuel
    unfold execFoldBits
    dsimp only
    simp only [hov, ↓reduceIte, hst]
    unfold foldBitsEval
    cases heval : step.eval (pairWord [b] (pairWord acc ctx)) with
    | none =>
      refine ⟨spent + ((pairWord [b] (pairWord acc ctx)).length + 1) + s₁, ?_, rfl⟩
      have : (rest.length + 1) * B = rest.length * B + B := by ring
      simp only [List.length_cons]
      omega
    | some acc' =>
      have hM' : ∀ pref suf acc'', rest = pref ++ suf →
          foldBitsEval step.eval pref ctx acc' = some acc'' → acc''.length ≤ M := by
        intro pref suf acc'' hsplit hfe
        apply hM (b :: pref) suf acc'' (by simp [hsplit])
        simp only [foldBitsEval, heval]
        exact hfe
      have hstepCost : (pairWord [b] (pairWord acc ctx)).length + 1 + s₁ ≤ B := by omega
      have hrem' : rest.length * B ≤
          remFuel - ((pairWord [b] (pairWord acc ctx)).length + 1) - s₁ := by
        simp only [List.length_cons] at hfuel
        have : (rest.length + 1) * B = rest.length * B + B := by ring
        omega
      obtain ⟨s, hs, hrec⟩ := ih ctx acc'
        (spent + ((pairWord [b] (pairWord acc ctx)).length + 1) + s₁)
        (remFuel - ((pairWord [b] (pairWord acc ctx)).length + 1) - s₁) hctx hM' hrem'
      refine ⟨s, ?_, hrec⟩
      simp only [List.length_cons]
      have : (rest.length + 1) * B = rest.length * B + B := by ring
      omega

/-- Identity `PolyDetProg`. -/
def PolyDetProg.id : PolyDetProg where
  prog := .id
  c := 1
  d := 0
  eval x := some x
  halts x := ⟨1, by unfold polyBound; omega, by unfold execDet polyBound; simp⟩

/-- Constant `PolyDetProg`. -/
def PolyDetProg.const (w : Word) : PolyDetProg where
  prog := .const w
  c := w.length + 1
  d := 0
  eval _ := some w
  halts x := ⟨w.length + 1, by unfold polyBound; simp, by
    unfold execDet polyBound; dsimp only; simp⟩

/-- Always-undefined (`⊥`) partial `PolyDetProg`. -/
def PolyDetProg.undef : PolyDetProg where
  prog := .undef
  c := 1
  d := 0
  eval _ := none
  halts x := ⟨1, by unfold polyBound; omega, by unfold execDet polyBound; simp⟩

private def mkUnaryUnitPoly (ctor : DetFnProg → DetFnProg) (fn : Word → Word)
    (hExec : ∀ p x f, execDet (ctor p) x f = execUnary fn (fun _ => 1) (execDet p x f) f)
    (P : PolyDetProg) : PolyDetProg where
  prog := ctor P.prog
  c := P.c + 1
  d := P.d
  eval x := (P.eval x).map fn
  halts x := by
    have hf := polyBound_add_const_le P.c P.d 1 x.length
    obtain ⟨s, hs, hex⟩ := P.exec_of_le x (polyBound (P.c + 1) P.d x.length) (by omega)
    rw [hExec]; unfold execUnary; rw [hex]
    cases P.eval x with
    | none => exact ⟨s, by omega, rfl⟩
    | some _ =>
      have hle : s + 1 ≤ polyBound (P.c + 1) P.d x.length := by omega
      exact ⟨s + 1, hle, by simp [hle]⟩

private def mkUnaryLinPoly (ctor : DetFnProg → DetFnProg) (fn : Word → Word)
    (hExec : ∀ p x f, execDet (ctor p) x f = execUnary fn (fun w => w.length + 1) (execDet p x f) f)
    (P : PolyDetProg) : PolyDetProg where
  prog := ctor P.prog
  c := 2 * P.c + 2
  d := max P.d 1
  eval x := (P.eval x).map fn
  halts x := by
    have hmono : polyBound P.c P.d x.length ≤ polyBound P.c (max P.d 1) x.length :=
      polyBound_mono le_rfl (le_max_left _ _) le_rfl
    have hlin : x.length + 1 ≤ polyBound 2 1 x.length := by
      have := linear_le_polyBound 1 1 x.length; simpa using this
    have hsum : polyBound P.c P.d x.length + (x.length + polyBound P.c P.d x.length + 1) ≤
        polyBound (2 * P.c + 2) (max P.d 1) x.length := by
      have h1 : polyBound 2 1 x.length ≤ polyBound 2 (max P.d 1) x.length :=
        polyBound_mono le_rfl (le_max_right _ _) le_rfl
      have h2 := polyBound_add_le P.c (max P.d 1) P.c (max P.d 1) x.length
      have h3 := polyBound_add_le (P.c + P.c) (max P.d 1) 2 (max P.d 1) x.length
      simp only [max_self] at h2 h3
      have hrew : P.c + P.c + 2 = 2 * P.c + 2 := by omega
      rw [hrew] at h3; omega
    obtain ⟨s, hs, hex⟩ := P.exec_of_le x (polyBound (2 * P.c + 2) (max P.d 1) x.length) (by omega)
    rw [hExec]; unfold execUnary; rw [hex]
    cases hP : P.eval x with
    | none => exact ⟨s, by omega, rfl⟩
    | some w =>
      have hw := P.output_len_le x w hP
      have hle : s + (w.length + 1) ≤ polyBound (2 * P.c + 2) (max P.d 1) x.length := by omega
      exact ⟨s + (w.length + 1), hle, by simp [hle]⟩

/-- Prepend constant bit `b` to the output of `P`. -/
def PolyDetProg.cons (b : Bool) (P : PolyDetProg) : PolyDetProg :=
  mkUnaryUnitPoly (.cons b) (b :: ·) (fun _ _ _ => rfl) P

/-- Leading-bit extraction combinator on `PolyDetProg`. -/
def PolyDetProg.head (P : PolyDetProg) : PolyDetProg :=
  mkUnaryUnitPoly .head headWord (fun _ _ _ => rfl) P

/-- Tail combinator on `PolyDetProg`. -/
def PolyDetProg.tail (P : PolyDetProg) : PolyDetProg :=
  mkUnaryUnitPoly .tail List.tail (fun _ _ _ => rfl) P

/-- First projection combinator on `PolyDetProg`. -/
def PolyDetProg.fst (P : PolyDetProg) : PolyDetProg :=
  mkUnaryLinPoly .fst fstWord (fun _ _ _ => rfl) P

/-- Second projection combinator on `PolyDetProg`. -/
def PolyDetProg.snd (P : PolyDetProg) : PolyDetProg :=
  mkUnaryLinPoly .snd sndWord (fun _ _ _ => rfl) P

/-- Helper combining two `PolyDetProg` evaluations via `execBinary`. -/
private def mkBinaryPoly (ctor : DetFnProg → DetFnProg → DetFnProg)
    (fn : Word → Word → Word) (cost : Word → Word → ℕ)
    (hExec : ∀ p q x f, execDet (ctor p q) x f = execBinary fn cost (execDet p x f) (execDet q x) f)
    (k : ℕ) (hCost : ∀ u v, cost u v ≤ k * (u.length + v.length + 1))
    (P Q : PolyDetProg) : PolyDetProg where
  prog := ctor P.prog Q.prog
  c := (k + 1) * (P.c + Q.c) + 3 * k + 2
  d := max (max P.d Q.d) 1
  eval x := match P.eval x, Q.eval x with | some u, some v => some (fn u v) | _, _ => none
  halts x := by
    set D := max (max P.d Q.d) 1; set C := (k + 1) * (P.c + Q.c) + 3 * k + 2
    have hP : polyBound P.c P.d x.length ≤ polyBound P.c D x.length :=
      polyBound_mono le_rfl (le_trans (le_max_left P.d Q.d) (le_max_left _ 1)) le_rfl
    have hQ : polyBound Q.c Q.d x.length ≤ polyBound Q.c D x.length :=
      polyBound_mono le_rfl (le_trans (le_max_right P.d Q.d) (le_max_left _ 1)) le_rfl
    have hX : x.length ≤ polyBound 1 D x.length :=
      le_trans (by have := linear_le_polyBound 1 0 x.length; simpa using this)
        (polyBound_mono le_rfl (le_max_right (max P.d Q.d) 1) le_rfl)
    have h1D : 1 ≤ polyBound 1 D x.length := by unfold polyBound; omega
    have hTot : polyBound P.c P.d x.length + polyBound Q.c Q.d x.length +
        k * (x.length + polyBound P.c P.d x.length + (x.length + polyBound Q.c Q.d x.length) + 1) ≤
        polyBound C D x.length := by
      have hstep : polyBound P.c D x.length + polyBound Q.c D x.length +
          k * (polyBound 1 D x.length + polyBound P.c D x.length +
            (polyBound 1 D x.length + polyBound Q.c D x.length) + polyBound 1 D x.length) =
          polyBound ((k + 1) * (P.c + Q.c) + 3 * k) D x.length := by unfold polyBound; ring
      have hmonoC : polyBound ((k + 1) * (P.c + Q.c) + 3 * k) D x.length ≤ polyBound C D x.length :=
        polyBound_mono (by omega) le_rfl le_rfl
      have hmul := Nat.mul_le_mul_left k (show x.length + polyBound P.c P.d x.length +
          (x.length + polyBound Q.c Q.d x.length) + 1 ≤
          polyBound 1 D x.length + polyBound P.c D x.length +
          (polyBound 1 D x.length + polyBound Q.c D x.length) + polyBound 1 D x.length by omega)
      omega
    obtain ⟨s₁, hs₁, hex₁⟩ := P.exec_of_le x (polyBound C D x.length) (by omega)
    rw [hExec]; unfold execBinary; rw [hex₁]
    cases hPe : P.eval x with
    | none => exact ⟨s₁, by omega, rfl⟩
    | some u =>
      have hu := P.output_len_le x u hPe
      obtain ⟨s₂, hs₂, hex₂⟩ := Q.exec_of_le x (polyBound C D x.length - s₁) (by omega)
      dsimp only; rw [hex₂]
      cases hQe : Q.eval x with
      | none => exact ⟨s₁ + s₂, by omega, rfl⟩
      | some v =>
        have hv := Q.output_len_le x v hQe; have hcost := hCost u v
        have hmul := Nat.mul_le_mul_left k (show u.length + v.length + 1 ≤
          x.length + polyBound P.c P.d x.length + (x.length + polyBound Q.c Q.d x.length) + 1 by omega)
        have hle : s₁ + s₂ + cost u v ≤ polyBound C D x.length := by omega
        exact ⟨s₁ + s₂ + cost u v, hle, by simp [hle]⟩

/-- Concatenation combinator on `PolyDetProg`. -/
def PolyDetProg.append (P Q : PolyDetProg) : PolyDetProg :=
  mkBinaryPoly .append (· ++ ·) (fun u v => u.length + v.length + 1) (fun _ _ _ _ => rfl) 1 (fun _ _ => by omega) P Q
/-- Prefix-free pairing combinator on `PolyDetProg`. -/
def PolyDetProg.pair (P Q : PolyDetProg) : PolyDetProg :=
  mkBinaryPoly .pair pairWord (fun u v => 2 * u.length + v.length + 3) (fun _ _ _ _ => rfl) 3 (fun _ _ => by omega) P Q
/-- Structural equality combinator on `PolyDetProg`. -/
def PolyDetProg.eq (P Q : PolyDetProg) : PolyDetProg :=
  mkBinaryPoly .eq (fun u v => [decide (u = v)]) (fun u v => u.length + v.length + 1)
    (fun _ _ _ _ => rfl) 1 (fun _ _ => by omega) P Q
/-- Prefix-testing combinator on `PolyDetProg`. -/
def PolyDetProg.isPrefix (P Q : PolyDetProg) : PolyDetProg :=
  mkBinaryPoly .isPrefix (fun u v => [decide (u <+: v)]) (fun u v => u.length + v.length + 1)
    (fun _ _ _ _ => rfl) 1 (fun _ _ => by omega) P Q

/-- Conditional combinator on `PolyDetProg`. -/
def PolyDetProg.cond (C T E : PolyDetProg) : PolyDetProg where
  prog := .cond C.prog T.prog E.prog
  c := C.c + T.c + E.c + 1
  d := max C.d (max T.d E.d)
  eval x := match C.eval x with | none => none | some (true :: _) => T.eval x | some _ => E.eval x
  halts x := by
    set D := max C.d (max T.d E.d); set K := C.c + T.c + E.c + 1
    have hC : polyBound C.c C.d x.length ≤ polyBound C.c D x.length :=
      polyBound_mono le_rfl (le_max_left C.d _) le_rfl
    have hT : polyBound T.c T.d x.length ≤ polyBound T.c D x.length :=
      polyBound_mono le_rfl (le_trans (le_max_left T.d E.d) (le_max_right C.d _)) le_rfl
    have hE : polyBound E.c E.d x.length ≤ polyBound E.c D x.length :=
      polyBound_mono le_rfl (le_trans (le_max_right T.d E.d) (le_max_right C.d _)) le_rfl
    have hSum : polyBound C.c D x.length + polyBound T.c D x.length + polyBound E.c D x.length + 1 ≤
        polyBound K D x.length := by
      unfold K polyBound
      have hdist : (C.c + T.c + E.c + 1) * (x.length + 1) ^ D =
          C.c * (x.length + 1) ^ D + T.c * (x.length + 1) ^ D + E.c * (x.length + 1) ^ D + (x.length + 1) ^ D := by ring
      omega
    obtain ⟨s₁, hs₁, hexC⟩ := C.exec_of_le x (polyBound K D x.length) (by omega)
    unfold execDet; rw [hexC]
    cases hCe : C.eval x with
    | none => exact ⟨s₁, by omega, rfl⟩
    | some co =>
      have h1 : s₁ + 1 ≤ polyBound K D x.length := by omega
      simp only [h1, ↓reduceIte]
      cases co with
      | nil =>
        obtain ⟨s₂, hs₂, hexE⟩ := E.exec_of_le x (polyBound K D x.length - s₁ - 1) (by omega)
        rw [hexE]; exact ⟨s₁ + 1 + s₂, by omega, rfl⟩
      | cons b _ =>
        cases b with
        | true =>
          obtain ⟨s₂, hs₂, hexT⟩ := T.exec_of_le x (polyBound K D x.length - s₁ - 1) (by omega)
          rw [hexT]; exact ⟨s₁ + 1 + s₂, by omega, rfl⟩
        | false =>
          obtain ⟨s₂, hs₂, hexE⟩ := E.exec_of_le x (polyBound K D x.length - s₁ - 1) (by omega)
          rw [hexE]; exact ⟨s₁ + 1 + s₂, by omega, rfl⟩

/-- Sequential composition `G ∘ F` of two `PolyDetProg`s. -/
def PolyDetProg.comp (G F : PolyDetProg) : PolyDetProg where
  prog := .comp G.prog F.prog
  c := F.c + (G.c * (2 * (F.c + 1) + 1) ^ G.d + G.c) + 1
  d := max F.d (G.d * max F.d 1)
  eval x := (F.eval x).bind G.eval
  halts x := by
    set D := max F.d (G.d * max F.d 1); set Cg := G.c * (2 * (F.c + 1) + 1) ^ G.d + G.c; set K := F.c + Cg + 1
    have hF : polyBound F.c F.d x.length ≤ polyBound F.c D x.length :=
      polyBound_mono le_rfl (le_max_left F.d _) le_rfl
    have hComp : polyBound G.c G.d (polyBound (F.c + 1) (max F.d 1) x.length) ≤ polyBound Cg D x.length :=
      le_trans (polyBound_comp_le G.c G.d (F.c + 1) (max F.d 1) x.length)
        (polyBound_mono le_rfl (le_max_right F.d _) le_rfl)
    have hSum : polyBound F.c D x.length + polyBound Cg D x.length + 1 ≤ polyBound K D x.length := by
      unfold K polyBound
      have hdist : (F.c + Cg + 1) * (x.length + 1) ^ D =
          F.c * (x.length + 1) ^ D + Cg * (x.length + 1) ^ D + (x.length + 1) ^ D := by ring
      omega
    obtain ⟨s₁, hs₁, hexF⟩ := F.exec_of_le x (polyBound K D x.length) (by omega)
    unfold execDet; rw [hexF]
    cases hFe : F.eval x with
    | none => exact ⟨s₁, by omega, rfl⟩
    | some y =>
      have hGy : polyBound G.c G.d y.length ≤ polyBound Cg D x.length :=
        le_trans (polyBound_mono_n G.c G.d (F.output_len_poly x y hFe)) hComp
      have h1 : s₁ + 1 ≤ polyBound K D x.length := by omega
      simp only [h1, ↓reduceIte]
      obtain ⟨s₂, hs₂, hexG⟩ := G.exec_of_le y (polyBound K D x.length - s₁ - 1) (by omega)
      rw [hexG]; exact ⟨s₁ + 1 + s₂, by omega, rfl⟩

/-- Fallback combinator: run `P`, and if `P` halts with `none`, run `Q`. -/
def PolyDetProg.tryElse (P Q : PolyDetProg) : PolyDetProg where
  prog := .tryElse P.prog Q.prog
  c := P.c + Q.c + 1
  d := max P.d Q.d
  eval x := match P.eval x with | some y => some y | none => Q.eval x
  halts x := by
    set D := max P.d Q.d; set K := P.c + Q.c + 1
    have hP : polyBound P.c P.d x.length ≤ polyBound P.c D x.length :=
      polyBound_mono le_rfl (le_max_left P.d Q.d) le_rfl
    have hQ : polyBound Q.c Q.d x.length ≤ polyBound Q.c D x.length :=
      polyBound_mono le_rfl (le_max_right P.d Q.d) le_rfl
    have hSum : polyBound P.c D x.length + polyBound Q.c D x.length + 1 ≤ polyBound K D x.length := by
      unfold K polyBound
      have hdist : (P.c + Q.c + 1) * (x.length + 1) ^ D =
          P.c * (x.length + 1) ^ D + Q.c * (x.length + 1) ^ D + (x.length + 1) ^ D := by ring
      omega
    obtain ⟨s₁, hs₁, hexP⟩ := P.exec_of_le x (polyBound K D x.length) (by omega)
    unfold execDet; rw [hexP]
    cases hPe : P.eval x with
    | some _ => exact ⟨s₁, by omega, rfl⟩
    | none =>
      have h1 : s₁ + 1 ≤ polyBound K D x.length := by omega
      simp only [h1, ↓reduceIte]
      obtain ⟨s₂, hs₂, hexQ⟩ := Q.exec_of_le x (polyBound K D x.length - s₁ - 1) (by omega)
      rw [hexQ]; exact ⟨s₁ + 1 + s₂, by omega, rfl⟩

/-- Bounded polynomial-time bit-fold combinator: given `init`, `step`, and a polynomial bound
`polyBound cm dm w.length` on every intermediate accumulator length, packages `DetFnProg.foldBits`. -/
def PolyDetProg.foldBits (init step : PolyDetProg) (cm dm : ℕ)
    (hAcc : ∀ (w pref suf acc₀ acc : Word),
      init.eval (sndWord w) = some acc₀ → fstWord w = pref ++ suf →
      foldBitsEval step.eval pref (sndWord w) acc₀ = some acc →
      acc.length ≤ polyBound cm dm w.length) : PolyDetProg where
  prog := .foldBits init.prog step.prog
  c :=
    let cm' := max cm 1; let carg := 3 * cm' + 7
    let cstep := step.c * (2 * carg + 1) ^ step.d + step.c
    1 + 1 + init.c + 4 * 1 * (carg + 1 + cstep)
  d := let dm' := max dm 1; max (max 1 init.d) (1 + max dm' (step.d * dm'))
  eval w := (init.eval (sndWord w)).bind (foldBitsEval step.eval (fstWord w) (sndWord w))
  halts w := by
    set cm' := max cm 1; set dm' := max dm 1; set M := polyBound cm' dm' w.length
    set carg := 3 * cm' + 7; set darg := dm'
    set cstep := step.c * (2 * carg + 1) ^ step.d + step.c; set dstep := step.d * dm'
    set cB := carg + 1 + cstep; set dB := max darg dstep; set B := polyBound cB dB w.length
    set C := 1 + 1 + init.c + 4 * 1 * cB; set D := max (max 1 init.d) (1 + dB)
    have hM_ge_w : w.length ≤ M :=
      le_trans (by have := linear_le_polyBound 1 0 w.length; simpa using this)
        (polyBound_mono (le_max_right cm 1) (le_max_right dm 1) le_rfl)
    have hM_ge_cm : polyBound cm dm w.length ≤ M :=
      polyBound_mono (le_max_left cm 1) (le_max_left dm 1) le_rfl
    have hArgB : ∀ acc ctx b, acc.length ≤ M → ctx.length ≤ M →
        (pairWord [b] (pairWord acc ctx)).length + 1 +
          polyBound step.c step.d (pairWord [b] (pairWord acc ctx)).length ≤ B := by
      intro acc ctx b hacc hctx
      have hlen : (pairWord [b] (pairWord acc ctx)).length ≤ polyBound carg darg w.length := by
        simp only [pairWord_length, List.length_singleton]
        have h1 : 2 * (1 : ℕ) + (2 * acc.length + ctx.length + 2) + 2 ≤ 3 * M + 7 := by omega
        have h2 : 3 * M + 7 ≤ polyBound carg darg w.length := by
          have hpow : 1 ≤ (w.length + 1) ^ dm' := Nat.one_le_pow _ _ (Nat.succ_pos _)
          change 3 * (cm' * (w.length + 1) ^ dm' + cm') + 7 ≤
            (3 * cm' + 7) * (w.length + 1) ^ dm' + (3 * cm' + 7)
          have hdist : (3 * cm' + 7) * (w.length + 1) ^ dm' =
              3 * (cm' * (w.length + 1) ^ dm') + 7 * (w.length + 1) ^ dm' := by ring
          omega
        omega
      have hst : polyBound step.c step.d (pairWord [b] (pairWord acc ctx)).length ≤
          polyBound cstep dstep w.length :=
        le_trans (polyBound_mono_n step.c step.d hlen)
          (polyBound_comp_le step.c step.d carg darg w.length)
      have h1 := polyBound_add_const_le carg darg 1 w.length
      have h2 : polyBound (carg + 1) darg w.length + polyBound cstep dstep w.length ≤ B :=
        polyBound_add_le (carg + 1) darg cstep dstep w.length
      omega
    have hIterB : (fstWord w).length * B ≤ polyBound (4 * 1 * cB) (1 + dB) w.length :=
      le_trans (Nat.mul_le_mul_right B (le_trans (fstWord_length_le w)
        (by have := linear_le_polyBound 1 0 w.length; simpa using this)))
        (polyBound_mul_le 1 1 cB dB w.length)
    have hInit := polyBound_mono_n init.c init.d (sndWord_length_le w)
    have hTot : (w.length + 1) + polyBound init.c init.d (sndWord w).length +
        (fstWord w).length * B ≤ polyBound C D w.length := by
      have hw1 : w.length + 1 ≤ polyBound 2 1 w.length := by
        have := linear_le_polyBound 1 1 w.length; simpa using this
      have h1 : polyBound 2 1 w.length ≤ polyBound 2 D w.length :=
        polyBound_mono le_rfl (le_trans (le_max_left 1 init.d) (le_max_left _ _)) le_rfl
      have h2 : polyBound init.c init.d w.length ≤ polyBound init.c D w.length :=
        polyBound_mono le_rfl (le_trans (le_max_right 1 init.d) (le_max_left _ _)) le_rfl
      have h3 : polyBound (4 * 1 * cB) (1 + dB) w.length ≤ polyBound (4 * 1 * cB) D w.length :=
        polyBound_mono le_rfl (le_max_right _ (1 + dB)) le_rfl
      have hsum : polyBound 2 D w.length + polyBound init.c D w.length +
          polyBound (4 * 1 * cB) D w.length = polyBound C D w.length := by unfold C polyBound; ring
      omega
    unfold execDet; dsimp only
    have h0 : w.length + 1 ≤ polyBound C D w.length := by omega
    simp only [h0, ↓reduceIte]
    have hSndEq : (splitPairAux w).2 = sndWord w := rfl
    have hFstEq : (splitPairAux w).1 = fstWord w := rfl
    rw [hSndEq, hFstEq]
    obtain ⟨s₀, hs₀, hexI⟩ := init.exec_of_le (sndWord w) (polyBound C D w.length - (w.length + 1)) (by omega)
    rw [hexI]
    cases hIe : init.eval (sndWord w) with
    | none => exact ⟨w.length + 1 + s₀, by omega, rfl⟩
    | some acc₀ =>
      have hctxM : (sndWord w).length ≤ M := le_trans (sndWord_length_le w) hM_ge_w
      have hMloop : ∀ pref suf acc', fstWord w = pref ++ suf →
          foldBitsEval step.eval pref (sndWord w) acc₀ = some acc' → acc'.length ≤ M :=
        fun pref suf acc' hsplit hfe => le_trans (hAcc w pref suf acc₀ acc' hIe hsplit hfe) hM_ge_cm
      obtain ⟨s, hs, hrec⟩ := execFoldBits_of_poly step B M hArgB (fstWord w) (sndWord w) acc₀
        (w.length + 1 + s₀) (polyBound C D w.length - (w.length + 1) - s₀) hctxM hMloop (by omega)
      exact ⟨s, by omega, hrec⟩

/-- Evaluation simp lemma for `PolyDetProg.ofEq`. -/
@[simp] theorem PolyDetProg.ofEq_eval (P : PolyDetProg) (f : Word → Option Word)
    (heq : ∀ x, P.eval x = f x) (x : Word) : (P.ofEq f heq).eval x = f x := rfl
/-- Evaluation simp lemma for `PolyDetProg.id`. -/
@[simp] theorem PolyDetProg.id_eval (x : Word) : PolyDetProg.id.eval x = some x := rfl
/-- Evaluation simp lemma for `PolyDetProg.const`. -/
@[simp] theorem PolyDetProg.const_eval (w x : Word) : (PolyDetProg.const w).eval x = some w := rfl
/-- Evaluation simp lemma for `PolyDetProg.undef`. -/
@[simp] theorem PolyDetProg.undef_eval (x : Word) : PolyDetProg.undef.eval x = none := rfl
/-- Evaluation simp lemma for `PolyDetProg.cons`. -/
@[simp] theorem PolyDetProg.cons_eval (b : Bool) (P : PolyDetProg) (x : Word) :
    (P.cons b).eval x = (P.eval x).map (b :: ·) := rfl
/-- Evaluation simp lemma for `PolyDetProg.head`. -/
@[simp] theorem PolyDetProg.head_eval (P : PolyDetProg) (x : Word) : P.head.eval x = (P.eval x).map headWord := rfl
/-- Evaluation simp lemma for `PolyDetProg.tail`. -/
@[simp] theorem PolyDetProg.tail_eval (P : PolyDetProg) (x : Word) : P.tail.eval x = (P.eval x).map List.tail := rfl
/-- Evaluation simp lemma for `PolyDetProg.fst`. -/
@[simp] theorem PolyDetProg.fst_eval (P : PolyDetProg) (x : Word) : P.fst.eval x = (P.eval x).map fstWord := rfl
/-- Evaluation simp lemma for `PolyDetProg.snd`. -/
@[simp] theorem PolyDetProg.snd_eval (P : PolyDetProg) (x : Word) : P.snd.eval x = (P.eval x).map sndWord := rfl

/-- Evaluation simp lemma for `PolyDetProg.append`. -/
@[simp] theorem PolyDetProg.append_eval (P Q : PolyDetProg) (x : Word) :
    (P.append Q).eval x = match P.eval x, Q.eval x with | some u, some v => some (u ++ v) | _, _ => none := rfl
/-- Evaluation simp lemma for `PolyDetProg.pair`. -/
@[simp] theorem PolyDetProg.pair_eval (P Q : PolyDetProg) (x : Word) :
    (P.pair Q).eval x = match P.eval x, Q.eval x with | some u, some v => some (pairWord u v) | _, _ => none := rfl
/-- Evaluation simp lemma for `PolyDetProg.eq`. -/
@[simp] theorem PolyDetProg.eq_eval (P Q : PolyDetProg) (x : Word) :
    (P.eq Q).eval x = match P.eval x, Q.eval x with | some u, some v => some [decide (u = v)] | _, _ => none := rfl
/-- Evaluation simp lemma for `PolyDetProg.isPrefix`. -/
@[simp] theorem PolyDetProg.isPrefix_eval (P Q : PolyDetProg) (x : Word) :
    (P.isPrefix Q).eval x =
      match P.eval x, Q.eval x with | some u, some v => some [decide (u <+: v)] | _, _ => none := rfl
/-- Evaluation simp lemma for `PolyDetProg.cond`. -/
@[simp] theorem PolyDetProg.cond_eval (C T E : PolyDetProg) (x : Word) :
    (PolyDetProg.cond C T E).eval x =
      match C.eval x with | none => none | some (true :: _) => T.eval x | some _ => E.eval x := rfl
/-- Evaluation simp lemma for `PolyDetProg.comp`. -/
@[simp] theorem PolyDetProg.comp_eval (G F : PolyDetProg) (x : Word) :
    (G.comp F).eval x = (F.eval x).bind G.eval := rfl
/-- Evaluation simp lemma for `PolyDetProg.tryElse`. -/
@[simp] theorem PolyDetProg.tryElse_eval (P Q : PolyDetProg) (x : Word) :
    (P.tryElse Q).eval x = match P.eval x with | some y => some y | none => Q.eval x := rfl
/-- Evaluation simp lemma for `PolyDetProg.foldBits`. -/
@[simp] theorem PolyDetProg.foldBits_eval (init step : PolyDetProg) (cm dm : ℕ)
    (hAcc : ∀ (w pref suf acc₀ acc : Word),
      init.eval (sndWord w) = some acc₀ → fstWord w = pref ++ suf →
      foldBitsEval step.eval pref (sndWord w) acc₀ = some acc →
      acc.length ≤ polyBound cm dm w.length) (w : Word) :
    (PolyDetProg.foldBits init step cm dm hAcc).eval w =
      (init.eval (sndWord w)).bind (foldBitsEval step.eval (fstWord w) (sndWord w)) := rfl

/-! ## Section 5: Derived `PolyDetProg` Arithmetic, Bit, and Word-List Utilities -/

/-- Boolean negation combinator on `[b]`-valued `PolyDetProg`s. -/
def PolyDetProg.notBool (P : PolyDetProg) : PolyDetProg :=
  (PolyDetProg.cond P (.const [false]) (.const [true])).ofEq
    (fun x => match P.eval x with | none => none | some (true :: _) => some [false] | some _ => some [true])
    (fun _ => rfl)
/-- Evaluation simp lemma for `PolyDetProg.notBool`. -/
@[simp] theorem PolyDetProg.notBool_eval (P : PolyDetProg) (x : Word) :
    P.notBool.eval x =
      match P.eval x with | none => none | some (true :: _) => some [false] | some _ => some [true] := rfl
/-- Boolean conjunction combinator on `[b]`-valued `PolyDetProg`s. -/
def PolyDetProg.andBool (P Q : PolyDetProg) : PolyDetProg :=
  (PolyDetProg.cond P (PolyDetProg.cond Q (.const [true]) (.const [false])) (.const [false])).ofEq
    (fun x => match P.eval x with
      | none => none
      | some (true :: _) =>
        match Q.eval x with | none => none | some (true :: _) => some [true] | some _ => some [false]
      | some _ => some [false])
    (fun _ => rfl)
/-- Evaluation simp lemma for `PolyDetProg.andBool`. -/
@[simp] theorem PolyDetProg.andBool_eval (P Q : PolyDetProg) (x : Word) :
    (P.andBool Q).eval x = match P.eval x with
      | none => none
      | some (true :: _) =>
        match Q.eval x with | none => none | some (true :: _) => some [true] | some _ => some [false]
      | some _ => some [false] := rfl
/-- Boolean disjunction combinator on `[b]`-valued `PolyDetProg`s. -/
def PolyDetProg.orBool (P Q : PolyDetProg) : PolyDetProg :=
  (PolyDetProg.cond P (.const [true]) (PolyDetProg.cond Q (.const [true]) (.const [false]))).ofEq
    (fun x => match P.eval x with
      | none => none | some (true :: _) => some [true]
      | some _ =>
        match Q.eval x with | none => none | some (true :: _) => some [true] | some _ => some [false])
    (fun _ => rfl)
/-- Evaluation simp lemma for `PolyDetProg.orBool`. -/
@[simp] theorem PolyDetProg.orBool_eval (P Q : PolyDetProg) (x : Word) :
    (P.orBool Q).eval x = match P.eval x with
      | none => none | some (true :: _) => some [true]
      | some _ =>
        match Q.eval x with | none => none | some (true :: _) => some [true] | some _ => some [false] := rfl

private theorem foldBitsEval_cons_true (iter ctx acc : Word) :
    foldBitsEval (fun u => some (true :: fstWord (sndWord u))) iter ctx acc =
      some (unaryOfNat iter.length ++ acc) := by
  induction iter generalizing acc with
  | nil => simp [foldBitsEval, unaryOfNat]
  | cons b rest ih =>
    simp only [foldBitsEval, sndWord_pairWord, fstWord_pairWord, List.length_cons]
    rw [ih (true :: acc)]
    simp only [unaryOfNat, Option.some.injEq]
    rw [List.replicate_succ', List.append_assoc]; rfl

/-- Compute the unary length `unaryOfNat x.length` of any input word `x`. -/
def PolyDetProg.lenUnary : PolyDetProg :=
  let step : PolyDetProg :=
    (PolyDetProg.cons true (PolyDetProg.fst (PolyDetProg.snd .id))).ofEq
      (fun u => some (true :: fstWord (sndWord u))) (fun _ => rfl)
  let body : PolyDetProg :=
    PolyDetProg.foldBits (.const []) step 1 1 (fun w pref _ _ acc hinit hsplit hfe => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at hinit; subst hinit
      have hfe' : foldBitsEval (fun u => some (true :: fstWord (sndWord u))) pref (sndWord w) [] = some acc := hfe
      rw [foldBitsEval_cons_true] at hfe'; cases hfe'
      have h1 : pref.length ≤ (fstWord w).length := by rw [hsplit]; simp
      have h2 := fstWord_length_le w
      have h3 : w.length ≤ polyBound 1 1 w.length := by have := linear_le_polyBound 1 0 w.length; simpa using this
      simp only [List.append_nil, unaryOfNat_length]; omega)
  (PolyDetProg.comp body (PolyDetProg.pair .id (.const []))).ofEq (fun x => some (unaryOfNat x.length))
    (fun x => by
      simp only [PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
        Option.bind_some, body, PolyDetProg.foldBits_eval, sndWord_pairWord, fstWord_pairWord]
      change foldBitsEval (fun u => some (true :: fstWord (sndWord u))) x [] [] = _
      rw [foldBitsEval_cons_true]; simp)

/-- Evaluation simp lemma for `PolyDetProg.lenUnary`. -/
@[simp] theorem PolyDetProg.lenUnary_eval (x : Word) : PolyDetProg.lenUnary.eval x = some (unaryOfNat x.length) := rfl

private theorem foldBitsEval_append_ctx (iter ctx acc : Word) :
    foldBitsEval (fun u => some (fstWord (sndWord u) ++ sndWord (sndWord u))) iter ctx acc =
      some (acc ++ (List.replicate iter.length ctx).flatten) := by
  induction iter generalizing acc with
  | nil => simp [foldBitsEval]
  | cons _ _ ih =>
    simp only [foldBitsEval, sndWord_pairWord, fstWord_pairWord, List.length_cons]
    rw [ih (acc ++ ctx)]; simp [List.replicate_succ, List.append_assoc]

private theorem length_flatten_replicate (k : ℕ) (w : Word) :
    (List.replicate k w).flatten.length = k * w.length := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]; ring

private theorem flatten_replicate_unary (k m : ℕ) :
    (List.replicate k (unaryOfNat m)).flatten = unaryOfNat (k * m) := by
  induction k with
  | zero => simp [unaryOfNat]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, ih]; unfold unaryOfNat
    rw [← List.replicate_add]; congr 1; ring

/-- Multiply two unary lengths: `pairWord u v ↦ some (unaryOfNat (u.length * v.length))`. -/
def PolyDetProg.mulUnary : PolyDetProg :=
  let step : PolyDetProg :=
    (PolyDetProg.append (PolyDetProg.fst (PolyDetProg.snd .id)) (PolyDetProg.snd (PolyDetProg.snd .id))).ofEq
      (fun u => some (fstWord (sndWord u) ++ sndWord (sndWord u))) (fun _ => rfl)
  let body : PolyDetProg :=
    PolyDetProg.foldBits (.const []) step 1 2 (fun w pref _ _ acc hinit hsplit hfe => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at hinit; subst hinit
      have hfe' : foldBitsEval (fun u => some (fstWord (sndWord u) ++ sndWord (sndWord u)))
          pref (sndWord w) [] = some acc := hfe
      rw [foldBitsEval_append_ctx] at hfe'; cases hfe'
      simp only [List.nil_append, length_flatten_replicate]
      have h1 : pref.length ≤ (fstWord w).length := by rw [hsplit]; simp
      have hmul := Nat.mul_le_mul (le_trans h1 (fstWord_length_le w)) (sndWord_length_le w)
      have hpoly : w.length * w.length ≤ polyBound 1 2 w.length := by unfold polyBound; nlinarith
      omega)
  (PolyDetProg.comp body (PolyDetProg.pair (PolyDetProg.comp lenUnary (PolyDetProg.fst .id))
      (PolyDetProg.comp lenUnary (PolyDetProg.snd .id)))).ofEq
    (fun w => some (unaryOfNat ((fstWord w).length * (sndWord w).length)))
    (fun w => by
      simp only [PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, Option.map_some, Option.bind_some, PolyDetProg.lenUnary_eval, body,
        PolyDetProg.foldBits_eval, PolyDetProg.const_eval, sndWord_pairWord, fstWord_pairWord]
      change foldBitsEval (fun u => some (fstWord (sndWord u) ++ sndWord (sndWord u)))
        (unaryOfNat (fstWord w).length) (unaryOfNat (sndWord w).length) [] = _
      rw [foldBitsEval_append_ctx]; simp [flatten_replicate_unary])

/-- Evaluation simp lemma for `PolyDetProg.mulUnary`. -/
@[simp] theorem PolyDetProg.mulUnary_eval (w : Word) :
    PolyDetProg.mulUnary.eval w = some (unaryOfNat ((fstWord w).length * (sndWord w).length)) := rfl

/-- Compute unary `x.length ^ d` for any fixed exponent `d : ℕ`. -/
def PolyDetProg.powUnary : ℕ → PolyDetProg
  | 0 => PolyDetProg.const [true]
  | d + 1 => PolyDetProg.comp PolyDetProg.mulUnary (PolyDetProg.pair (PolyDetProg.powUnary d) PolyDetProg.lenUnary)

/-- Evaluation simp lemma for `PolyDetProg.powUnary`. -/
@[simp] theorem PolyDetProg.powUnary_eval (d : ℕ) (x : Word) :
    (PolyDetProg.powUnary d).eval x = some (unaryOfNat (x.length ^ d)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [PolyDetProg.powUnary, PolyDetProg.comp_eval, PolyDetProg.pair_eval, ih, PolyDetProg.lenUnary_eval,
      Option.bind_some, PolyDetProg.mulUnary_eval, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, Nat.pow_succ]

/-- Compute unary `polyBound c d x.length` as a `PolyDetProg`. -/
def PolyDetProg.polyUnary (c d : ℕ) : PolyDetProg :=
  let powPart : PolyDetProg := PolyDetProg.comp (PolyDetProg.powUnary d) (PolyDetProg.cons true PolyDetProg.lenUnary)
  let mulPart : PolyDetProg := PolyDetProg.comp PolyDetProg.mulUnary (PolyDetProg.pair (.const (unaryOfNat c)) powPart)
  (PolyDetProg.append mulPart (.const (unaryOfNat c))).ofEq
    (fun x => some (unaryOfNat (polyBound c d x.length)))
    (fun x => by
      simp only [PolyDetProg.append_eval, mulPart, powPart, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.const_eval, PolyDetProg.cons_eval, PolyDetProg.lenUnary_eval, Option.map_some, Option.bind_some,
        PolyDetProg.powUnary_eval, PolyDetProg.mulUnary_eval, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length,
        List.length_cons]
      simp only [unaryOfNat, polyBound, Option.some.injEq]
      rw [← List.replicate_add])

/-- Evaluation simp lemma for `PolyDetProg.polyUnary`. -/
@[simp] theorem PolyDetProg.polyUnary_eval (c d : ℕ) (x : Word) :
    (PolyDetProg.polyUnary c d).eval x = some (unaryOfNat (polyBound c d x.length)) := rfl

/-- Compare output lengths: returns `[decide (u.length ≤ v.length)]`. -/
def PolyDetProg.leLen (P Q : PolyDetProg) : PolyDetProg :=
  (PolyDetProg.isPrefix (PolyDetProg.comp PolyDetProg.lenUnary P) (PolyDetProg.comp PolyDetProg.lenUnary Q)).ofEq
    (fun x => match P.eval x, Q.eval x with | some u, some v => some [decide (u.length ≤ v.length)] | _, _ => none)
    (fun x => by
      simp only [PolyDetProg.isPrefix_eval, PolyDetProg.comp_eval]
      cases P.eval x with
      | none => rfl
      | some u => cases Q.eval x with | none => rfl | some v => simp [unaryOfNat_prefix_iff])

/-- Evaluation simp lemma for `PolyDetProg.leLen`. -/
@[simp] theorem PolyDetProg.leLen_eval (P Q : PolyDetProg) (x : Word) :
    (P.leLen Q).eval x =
      match P.eval x, Q.eval x with | some u, some v => some [decide (u.length ≤ v.length)] | _, _ => none := rfl

/-- Length-guarded polynomial bit-fold: wraps `step` so any intermediate accumulator exceeding
`polyBound C D ctx.length` is left unchanged, discharging the accumulator-size proof automatically. -/
def PolyDetProg.guardedFoldBits (init step : PolyDetProg) (C D : ℕ)
    (hInit : ∀ ctx acc₀, init.eval ctx = some acc₀ → acc₀.length ≤ polyBound C D ctx.length) :
    PolyDetProg :=
  let capP : PolyDetProg :=
    PolyDetProg.comp (PolyDetProg.polyUnary C D) (PolyDetProg.snd (PolyDetProg.snd .id))
  let gStep : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.leLen step capP) step (PolyDetProg.fst (PolyDetProg.snd .id))
  have hgLen : ∀ (iter ctx acc acc' : Word),
      acc.length ≤ polyBound C D ctx.length →
      foldBitsEval gStep.eval iter ctx acc = some acc' →
      acc'.length ≤ polyBound C D ctx.length := by
    intro iter
    induction iter with
    | nil => intro ctx acc acc' ha h; simp [foldBitsEval] at h; subst h; exact ha
    | cons b rest ih =>
      intro ctx acc acc' ha h
      simp only [foldBitsEval, gStep, PolyDetProg.cond_eval, PolyDetProg.leLen_eval, capP,
        PolyDetProg.comp_eval, PolyDetProg.polyUnary_eval, PolyDetProg.snd_eval,
        PolyDetProg.fst_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some,
        sndWord_pairWord, fstWord_pairWord] at h
      cases hst : step.eval (pairWord [b] (pairWord acc ctx)) with
      | none => rw [hst] at h; cases h
      | some next =>
        rw [hst] at h
        by_cases hle : next.length ≤ polyBound C D ctx.length
        · simp only [unaryOfNat_length, hle, decide_true] at h; exact ih ctx next acc' hle h
        · simp only [unaryOfNat_length, hle, decide_false] at h; exact ih ctx acc acc' ha h
  PolyDetProg.foldBits init gStep C D (fun w pref _ acc₀ acc hinit _ hfe =>
    le_trans (hgLen pref (sndWord w) acc₀ acc (hInit _ _ hinit) hfe)
      (polyBound_mono_n C D (sndWord_length_le w)))

/-- Semantic agreement for `PolyDetProg.guardedFoldBits`: whenever every intermediate state along
`foldBitsEval step.eval` stays within `polyBound C D ctx.length`, the guarded fold matches
`foldBitsEval step.eval` identically. -/
theorem PolyDetProg.guardedFoldBits_eq (init step : PolyDetProg) (C D : ℕ)
    (hInit : ∀ ctx acc₀, init.eval ctx = some acc₀ → acc₀.length ≤ polyBound C D ctx.length)
    (iter ctx acc₀ : Word)
    (hI : init.eval ctx = some acc₀)
    (hStay : ∀ pref suf acc, iter = pref ++ suf →
      foldBitsEval step.eval pref ctx acc₀ = some acc → acc.length ≤ polyBound C D ctx.length) :
    (PolyDetProg.guardedFoldBits init step C D hInit).eval (pairWord iter ctx) =
      foldBitsEval step.eval iter ctx acc₀ := by
  simp only [PolyDetProg.guardedFoldBits, PolyDetProg.foldBits_eval, sndWord_pairWord,
    fstWord_pairWord, hI, Option.bind_some]
  suffices h : ∀ (l acc : Word),
      (∀ pref suf a, l = pref ++ suf → foldBitsEval step.eval pref ctx acc = some a →
        a.length ≤ polyBound C D ctx.length) →
      foldBitsEval (PolyDetProg.cond (PolyDetProg.leLen step
          (PolyDetProg.comp (PolyDetProg.polyUnary C D) (PolyDetProg.snd (PolyDetProg.snd .id))))
        step (PolyDetProg.fst (PolyDetProg.snd .id))).eval l ctx acc =
        foldBitsEval step.eval l ctx acc from h iter acc₀ hStay
  intro l
  induction l with
  | nil => intros; rfl
  | cons b rest ih =>
    intro acc hS
    simp only [foldBitsEval, PolyDetProg.cond_eval, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
      PolyDetProg.polyUnary_eval, PolyDetProg.snd_eval, PolyDetProg.fst_eval, PolyDetProg.id_eval,
      Option.map_some, Option.bind_some, sndWord_pairWord, fstWord_pairWord]
    cases hst : step.eval (pairWord [b] (pairWord acc ctx)) with
    | none => rfl
    | some next =>
      have hlen : next.length ≤ polyBound C D ctx.length :=
        hS [b] rest next rfl (by simp [foldBitsEval, hst])
      simp only [unaryOfNat_length, hlen, decide_true]
      exact ih next (fun pref suf a hsp hfe =>
        hS (b :: pref) suf a (by simp [hsp]) (by simp [foldBitsEval, hst, hfe]))

private def popEncodedList : Word → Word
  | true :: rest => sndWord rest
  | _ => []

private theorem popEncodedList_length_le (w : Word) : (popEncodedList w).length ≤ w.length := by
  cases w with
  | nil => simp [popEncodedList]
  | cons b rest =>
    cases b with
    | false => simp [popEncodedList]
    | true => simp only [popEncodedList, List.length_cons]; have := sndWord_length_le rest; omega

private theorem foldBitsEval_popList_len (iter ctx acc acc' : Word)
    (h : foldBitsEval (fun u => some (popEncodedList (fstWord (sndWord u)))) iter ctx acc = some acc') :
    acc'.length ≤ acc.length := by
  induction iter generalizing acc with
  | nil => simp [foldBitsEval] at h; subst h; exact le_rfl
  | cons b rest ih =>
    simp only [foldBitsEval, sndWord_pairWord, fstWord_pairWord] at h
    exact le_trans (ih _ h) (popEncodedList_length_le acc)

private theorem popEncodedList_decodeAux (k : ℕ) (w : Word) :
    decodeWordListAux k (popEncodedList w) = (decodeWordListAux (k + 1) w).tail := by
  cases w with
  | nil => cases k <;> rfl
  | cons b rest => cases b <;> (cases k <;> rfl)

private theorem decodeWordListAux_eq_of_ge : ∀ (w : Word) (k : ℕ),
    w.length ≤ k → decodeWordListAux k w = decodeWordList w := by
  intro w
  induction hlen : w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    intro k hk
    cases w with
    | nil => unfold decodeWordList; cases k <;> rfl
    | cons b rest =>
      cases k with
      | zero => simp at hlen; omega
      | succ k' =>
        unfold decodeWordList; simp only [List.length_cons]
        cases b with
        | false => rfl
        | true =>
          simp only [decodeWordListAux]
          congr 1
          have hlt : (sndWord rest).length < n := by
            have := sndWord_length_le rest; simp at hlen; omega
          have h1 := ih (sndWord rest).length hlt (sndWord rest) rfl k' (by
            have := sndWord_length_le rest; simp at hlen; omega)
          have h2 := ih (sndWord rest).length hlt (sndWord rest) rfl rest.length
            (sndWord_length_le rest)
          rw [h1, h2]

private theorem foldBitsEval_popList_decode : ∀ (iter ctx acc : Word),
    ∃ rem, foldBitsEval (fun u => some (popEncodedList (fstWord (sndWord u)))) iter ctx acc =
      some rem ∧ decodeWordList rem = (decodeWordList acc).drop iter.length := by
  intro iter
  induction iter with
  | nil => intro ctx acc; exact ⟨acc, rfl, by simp⟩
  | cons b rest ih =>
    intro ctx acc
    simp only [foldBitsEval, sndWord_pairWord, fstWord_pairWord, List.length_cons]
    obtain ⟨rem, hfe, hdec⟩ := ih ctx (popEncodedList acc)
    refine ⟨rem, hfe, ?_⟩
    rw [hdec]
    have hstep : decodeWordList (popEncodedList acc) = (decodeWordList acc).tail := by
      have h1 := popEncodedList_decodeAux acc.length acc
      have h2 := decodeWordListAux_eq_of_ge (popEncodedList acc) acc.length (popEncodedList_length_le acc)
      have h3 := decodeWordListAux_eq_of_ge acc (acc.length + 1) (Nat.le_succ _)
      rw [← h2, h1, h3]
    rw [hstep, ← List.drop_one, List.drop_drop, Nat.add_comm]

/-- Partial list-indexing combinator: returns `some ((decodeWordList w)[idx.length])` when
`idx.length < (decodeWordList w).length`, and `none` otherwise. -/
def PolyDetProg.nthEncodedWordOpt : PolyDetProg :=
  let popStep : PolyDetProg :=
    (PolyDetProg.cond (PolyDetProg.head (PolyDetProg.fst (PolyDetProg.snd .id)))
      (PolyDetProg.snd (PolyDetProg.tail (PolyDetProg.fst (PolyDetProg.snd .id))))
      (.const [])).ofEq
      (fun u => some (popEncodedList (fstWord (sndWord u))))
      (fun u => by
        simp only [PolyDetProg.cond_eval, PolyDetProg.head_eval, PolyDetProg.snd_eval,
          PolyDetProg.tail_eval, PolyDetProg.fst_eval, PolyDetProg.id_eval, Option.map_some]
        cases h : fstWord (sndWord u) with | nil => rfl | cons b _ => cases b <;> rfl)
  let dropList : PolyDetProg :=
    PolyDetProg.foldBits .id popStep 1 1 (by
      intro w pref suf acc₀ acc hinit _ hfe
      simp only [PolyDetProg.id_eval, Option.some.injEq] at hinit; subst hinit
      have h1 := foldBitsEval_popList_len pref (sndWord w) (sndWord w) acc hfe
      have h2 := sndWord_length_le w
      have h3 : w.length ≤ polyBound 1 1 w.length := by
        have := linear_le_polyBound 1 0 w.length; simpa using this
      omega)
  let shifted : PolyDetProg :=
    PolyDetProg.comp dropList (PolyDetProg.pair (PolyDetProg.snd .id) (PolyDetProg.fst .id))
  (PolyDetProg.cond (PolyDetProg.head shifted)
    (PolyDetProg.fst (PolyDetProg.tail shifted)) .undef).ofEq
    (fun w => (decodeWordList (fstWord w))[(sndWord w).length]?)
    (fun w => by
      simp only [PolyDetProg.cond_eval, PolyDetProg.head_eval, shifted, PolyDetProg.comp_eval,
        PolyDetProg.pair_eval, PolyDetProg.snd_eval, PolyDetProg.fst_eval, PolyDetProg.id_eval,
        PolyDetProg.tail_eval, PolyDetProg.undef_eval, Option.map_some, Option.bind_some, dropList,
        PolyDetProg.foldBits_eval, sndWord_pairWord, fstWord_pairWord]
      obtain ⟨rem, hfe, hdec⟩ := foldBitsEval_popList_decode (sndWord w) (fstWord w) (fstWord w)
      have hfe' : foldBitsEval popStep.eval (sndWord w) (fstWord w) (fstWord w) = some rem := hfe
      rw [hfe']; simp only [Option.map_some]
      have hget : (decodeWordList rem)[0]? = (decodeWordList (fstWord w))[(sndWord w).length]? := by
        rw [hdec]; simp [List.getElem?_drop]
      cases hrem : rem with
      | nil => rw [hrem] at hget; simpa [headWord, decodeWordList, decodeWordListAux] using hget
      | cons b rest =>
        cases b <;> (rw [hrem] at hget; simpa [headWord, decodeWordList, decodeWordListAux] using hget))

/-- Evaluation simp lemma for `PolyDetProg.nthEncodedWordOpt`. -/
@[simp] theorem PolyDetProg.nthEncodedWordOpt_eval (w : Word) :
    PolyDetProg.nthEncodedWordOpt.eval w = (decodeWordList (fstWord w))[(sndWord w).length]? := rfl

/-- Half-length unary division: `u ↦ some (unaryOfNat (u.length / 2))`. -/
def PolyDetProg.halfUnary : PolyDetProg :=
  let step : PolyDetProg :=
    (PolyDetProg.cond (PolyDetProg.fst (PolyDetProg.fst (PolyDetProg.snd .id)))
      (PolyDetProg.pair (.const [false])
        (PolyDetProg.cons true (PolyDetProg.snd (PolyDetProg.fst (PolyDetProg.snd .id)))))
      (PolyDetProg.pair (.const [true])
        (PolyDetProg.snd (PolyDetProg.fst (PolyDetProg.snd .id))))).ofEq
      (fun u =>
        let st := fstWord (sndWord u)
        match fstWord st with
        | true :: _ => some (pairWord [false] (true :: sndWord st))
        | _ => some (pairWord [true] (sndWord st)))
      (fun u => by
        simp only [PolyDetProg.cond_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.pair_eval, PolyDetProg.const_eval, PolyDetProg.cons_eval, PolyDetProg.id_eval,
          Option.map_some]
        cases fstWord (fstWord (sndWord u)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl)
  have hfold : ∀ (iter ctx acc : Word) (par : Bool),
      foldBitsEval step.eval iter ctx (pairWord [par] acc) =
        some (pairWord [xor par (decide (iter.length % 2 = 1))]
          (unaryOfNat ((iter.length + if par then 1 else 0) / 2) ++ acc)) := by
    intro iter
    induction iter with
    | nil => intro ctx acc par; cases par <;> simp [foldBitsEval, unaryOfNat]
    | cons b rest ih =>
      intro ctx acc par
      simp only [foldBitsEval, step, PolyDetProg.ofEq_eval, sndWord_pairWord, fstWord_pairWord]
      cases par with
      | false =>
        dsimp only; rw [ih ctx acc true]
        simp only [Option.some.injEq, List.length_cons]
        congr 1
        · congr 1; rcases Nat.mod_two_eq_zero_or_one rest.length with h | h <;> simp [h, Nat.add_mod]
      | true =>
        dsimp only; rw [ih ctx (true :: acc) false]
        simp only [Option.some.injEq, List.length_cons]
        congr 1
        · congr 1; rcases Nat.mod_two_eq_zero_or_one rest.length with h | h <;> simp [h, Nat.add_mod]
        · simp only [unaryOfNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega]
          rw [List.replicate_succ', List.append_assoc]; rfl
  let body : PolyDetProg :=
    PolyDetProg.foldBits (.const (pairWord [false] [])) step 5 1 (by
      intro w pref suf acc₀ acc hinit hsplit hfe
      simp only [PolyDetProg.const_eval, Option.some.injEq] at hinit; subst hinit
      rw [hfold] at hfe; cases hfe
      simp only [pairWord_length, List.length_singleton, List.append_nil, unaryOfNat_length,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h1 : pref.length ≤ (fstWord w).length := by rw [hsplit]; simp
      have h2 := fstWord_length_le w
      have h3 : w.length + 4 ≤ polyBound 5 1 w.length := by
        unfold polyBound; simp only [pow_one]; omega
      omega)
  (PolyDetProg.snd (PolyDetProg.comp body (PolyDetProg.pair .id (.const [])))).ofEq
    (fun x => some (unaryOfNat (x.length / 2)))
    (fun x => by
      simp only [PolyDetProg.snd_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.id_eval, PolyDetProg.const_eval, Option.bind_some, body,
        PolyDetProg.foldBits_eval, sndWord_pairWord, fstWord_pairWord, hfold]
      simp)

/-- Evaluation simp lemma for `PolyDetProg.halfUnary`. -/
@[simp] theorem PolyDetProg.halfUnary_eval (x : Word) :
    PolyDetProg.halfUnary.eval x = some (unaryOfNat (x.length / 2)) := rfl

/-- Every natural number satisfies `Nat.clog 2 n ≤ n`. -/
theorem clog2_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  exact le_of_lt Nat.lt_two_pow_self

/-- Ceiling base-2 logarithm in unary: `u ↦ some (unaryOfNat (Nat.clog 2 u.length))`. -/
def PolyDetProg.clog2Unary : PolyDetProg :=
  let curP : PolyDetProg := PolyDetProg.fst (PolyDetProg.fst (PolyDetProg.snd .id))
  let stepsP : PolyDetProg := PolyDetProg.snd (PolyDetProg.fst (PolyDetProg.snd .id))
  let gtOne : PolyDetProg := PolyDetProg.leLen (.const [true, true]) curP
  let nextCur : PolyDetProg := PolyDetProg.comp PolyDetProg.halfUnary (PolyDetProg.cons true curP)
  let step : PolyDetProg :=
    (PolyDetProg.cond gtOne
      (PolyDetProg.pair nextCur (PolyDetProg.cons true stepsP))
      (PolyDetProg.fst (PolyDetProg.snd .id))).ofEq
      (fun u =>
        let st := fstWord (sndWord u)
        let cur := fstWord st
        let stp := sndWord st
        if 2 ≤ cur.length then
          some (pairWord (unaryOfNat ((cur.length + 1) / 2)) (true :: stp))
        else some st)
      (fun u => by
        simp only [PolyDetProg.cond_eval, gtOne, nextCur, curP, stepsP, PolyDetProg.leLen_eval,
          PolyDetProg.pair_eval, PolyDetProg.comp_eval, PolyDetProg.cons_eval, PolyDetProg.const_eval,
          PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.halfUnary_eval,
          Option.map_some, Option.bind_some, List.length_cons, List.length_nil]
        by_cases h2 : 2 ≤ (fstWord (fstWord (sndWord u))).length <;> simp [h2])
  have hclog_step : ∀ (n : ℕ), 1 < n → Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
    intro n hn; rw [Nat.clog_of_one_lt (by omega) hn, show n + 2 - 1 = n + 1 by omega]
  have hfold : ∀ (iter ctx : Word) (n k : ℕ),
      Nat.clog 2 n ≤ iter.length →
      foldBitsEval step.eval iter ctx (pairWord (unaryOfNat n) (unaryOfNat k)) =
        some (pairWord (unaryOfNat (if n = 0 then 0 else 1))
          (unaryOfNat (k + Nat.clog 2 n))) := by
    intro iter
    induction iter with
    | nil =>
      intro ctx n k hle
      have h0 : Nat.clog 2 n = 0 := by simp at hle; omega
      have hn1 : n ≤ 1 := by
        by_contra hgt; have := Nat.clog_pos (b := 2) (by omega) (by omega : 1 < n); omega
      simp only [foldBitsEval, h0, Nat.add_zero, Option.some.injEq]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
    | cons b rest ih =>
      intro ctx n k hle
      simp only [foldBitsEval]
      have hst : step.eval (pairWord [b] (pairWord (pairWord (unaryOfNat n) (unaryOfNat k)) ctx)) =
          if 2 ≤ n then some (pairWord (unaryOfNat ((n + 1) / 2)) (true :: unaryOfNat k))
          else some (pairWord (unaryOfNat n) (unaryOfNat k)) := by
        dsimp only [step, PolyDetProg.ofEq_eval]; simp [fstWord_pairWord, sndWord_pairWord]
      rw [hst]
      by_cases hgt : 2 ≤ n
      · simp only [hgt, ↓reduceIte]
        have hclog := hclog_step n (by omega)
        rw [hclog] at hle
        have hrem : Nat.clog 2 ((n + 1) / 2) ≤ rest.length := by
          simp only [List.length_cons] at hle; omega
        have hcons : true :: unaryOfNat k = unaryOfNat (k + 1) := by
          simp [unaryOfNat, List.replicate_succ]
        rw [hcons, ih ctx ((n + 1) / 2) (k + 1) hrem]
        have hpos1 : (n + 1) / 2 ≠ 0 := by omega
        have hpos2 : n ≠ 0 := by omega
        simp only [hpos1, hpos2, ↓reduceIte, hclog, Option.some.injEq]
        congr 1
        rw [show k + 1 + Nat.clog 2 ((n + 1) / 2) = k + (Nat.clog 2 ((n + 1) / 2) + 1) by omega]
      · simp only [hgt, ↓reduceIte]
        have h0 : Nat.clog 2 n = 0 := by
          rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
        have hrem : Nat.clog 2 n ≤ rest.length := by omega
        rw [ih ctx n k hrem]
  have hfold_len : ∀ (iter ctx cur stp acc : Word),
      foldBitsEval step.eval iter ctx (pairWord cur stp) = some acc →
      acc.length ≤ 2 * cur.length + stp.length + iter.length + 2 := by
    intro iter
    induction iter with
    | nil =>
      intro ctx cur stp acc hfe; simp only [foldBitsEval, Option.some.injEq] at hfe
      subst hfe; simp [pairWord_length]
    | cons b rest ih =>
      intro ctx cur stp acc hfe; simp only [foldBitsEval] at hfe
      have hst : step.eval (pairWord [b] (pairWord (pairWord cur stp) ctx)) =
          if 2 ≤ cur.length then
            some (pairWord (unaryOfNat ((cur.length + 1) / 2)) (true :: stp))
          else some (pairWord cur stp) := by
        dsimp only [step, PolyDetProg.ofEq_eval]; simp [fstWord_pairWord, sndWord_pairWord]
      rw [hst] at hfe
      split_ifs at hfe with hgt
      · have hrec := ih ctx (unaryOfNat ((cur.length + 1) / 2)) (true :: stp) acc hfe
        simp only [unaryOfNat_length, List.length_cons] at hrec ⊢; omega
      · have hrec := ih ctx cur stp acc hfe
        simp only [List.length_cons]; omega
  let body : PolyDetProg :=
    PolyDetProg.foldBits (PolyDetProg.pair .id (.const [])) step 5 1 (by
      intro w pref suf acc₀ acc hinit hsplit hfe
      simp only [PolyDetProg.pair_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
        Option.some.injEq] at hinit; subst hinit
      have hlen := hfold_len pref (sndWord w) (sndWord w) [] acc hfe
      have h1 : pref.length ≤ (fstWord w).length := by rw [hsplit]; simp
      have h2 := fstWord_length_le w
      have h3 := sndWord_length_le w
      have h4 : 3 * w.length + 2 ≤ polyBound 5 1 w.length := by
        unfold polyBound; simp only [pow_one]; omega
      simp only [List.length_nil] at hlen; omega)
  (PolyDetProg.snd (PolyDetProg.comp body
    (PolyDetProg.pair PolyDetProg.lenUnary PolyDetProg.lenUnary))).ofEq
    (fun x => some (unaryOfNat (Nat.clog 2 x.length)))
    (fun x => by
      simp only [PolyDetProg.snd_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.lenUnary_eval, Option.bind_some, body, PolyDetProg.foldBits_eval,
        PolyDetProg.id_eval, PolyDetProg.const_eval, sndWord_pairWord, fstWord_pairWord]
      have hle : Nat.clog 2 x.length ≤ (unaryOfNat x.length).length := by
        rw [unaryOfNat_length]; exact clog2_le_self x.length
      have h0 : ([] : Word) = unaryOfNat 0 := rfl
      rw [h0, hfold (unaryOfNat x.length) (unaryOfNat x.length) x.length 0 hle]
      simp)

/-- Evaluation simp lemma for `PolyDetProg.clog2Unary`. -/
@[simp] theorem PolyDetProg.clog2Unary_eval (x : Word) :
    PolyDetProg.clog2Unary.eval x = some (unaryOfNat (Nat.clog 2 x.length)) := rfl

/-- Compute unary `c * Nat.clog 2 (x.length + 2) + c` as a `PolyDetProg`. -/
def PolyDetProg.logBoundUnary (c : ℕ) : PolyDetProg :=
  let logPart : PolyDetProg :=
    PolyDetProg.comp PolyDetProg.clog2Unary (PolyDetProg.cons true (PolyDetProg.cons true .id))
  let mulPart : PolyDetProg :=
    PolyDetProg.comp PolyDetProg.mulUnary (PolyDetProg.pair (.const (unaryOfNat c)) logPart)
  (PolyDetProg.append mulPart (.const (unaryOfNat c))).ofEq
    (fun x => some (unaryOfNat (c * Nat.clog 2 (x.length + 2) + c)))
    (fun x => by
      simp only [PolyDetProg.append_eval, mulPart, logPart, PolyDetProg.comp_eval,
        PolyDetProg.pair_eval, PolyDetProg.const_eval, PolyDetProg.cons_eval, PolyDetProg.id_eval,
        Option.map_some, Option.bind_some, PolyDetProg.clog2Unary_eval, PolyDetProg.mulUnary_eval,
        fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, List.length_cons]
      simp only [unaryOfNat, Option.some.injEq]
      rw [← List.replicate_add])

/-- Evaluation simp lemma for `PolyDetProg.logBoundUnary`. -/
@[simp] theorem PolyDetProg.logBoundUnary_eval (c : ℕ) (x : Word) :
    (PolyDetProg.logBoundUnary c).eval x =
      some (unaryOfNat (c * Nat.clog 2 (x.length + 2) + c)) := rfl

/-! ## Section 6: Multivalued Function Taxonomy, Refinements, and `NPMV` Graph Characterization -/

/-- Domain of a multivalued function: inputs having at least one valid output. -/
def dom (f : MVFn) : Lang := fun x => ∃ y : Word, f x y

/-- A multivalued function is total if every input has at least one valid output. -/
def IsTotal (f : MVFn) : Prop := ∀ x : Word, dom f x

/-- A multivalued function is single-valued if every input has at most one output. -/
def IsSingleValued (f : MVFn) : Prop := ∀ x y₁ y₂ : Word, f x y₁ → f x y₂ → y₁ = y₂

/-- A multivalued function is Boolean-valued if every output is `[false]` or `[true]`. -/
def IsBoolValued (f : MVFn) : Prop := ∀ x y : Word, f x y → y = [false] ∨ y = [true]

/-- Graph language `{(x, y) | f x y}` encoded via `pairWord`. -/
def graphFn (f : MVFn) : Lang := fun w => ∃ x y : Word, w = pairWord x y ∧ f x y

/-- Selman's refinement relation (`g` refines `f`): same domain and pointwise subset of outputs. -/
def Refines (g f : MVFn) : Prop :=
  (∀ x : Word, dom g x ↔ dom f x) ∧ (∀ x y : Word, g x y → f x y)

/-- Selman's class refinement order `ℱ ⊆_c 𝒢`: every `f ∈ ℱ` admits a refinement `g ∈ 𝒢`. -/
def RefinesClass (ℱ 𝒢 : MVFn → Prop) : Prop :=
  ∀ f : MVFn, ℱ f → ∃ g : MVFn, 𝒢 g ∧ Refines g f

/-- Reflexivity of `Refines`. -/
theorem Refines.refl (f : MVFn) : Refines f f :=
  ⟨fun _ => Iff.rfl, fun _ _ h => h⟩

/-- Transitivity of `Refines`. -/
theorem Refines.trans {h g f : MVFn} (h₁ : Refines h g) (h₂ : Refines g f) : Refines h f :=
  ⟨fun x => (h₁.1 x).trans (h₂.1 x), fun x y hy => h₂.2 x y (h₁.2 x y hy)⟩

/-- Any refinement of a total function is total. -/
theorem Refines.isTotal {g f : MVFn} (hr : Refines g f) (ht : IsTotal f) : IsTotal g :=
  fun x => (hr.1 x).mpr (ht x)

/-- Any refinement of a single-valued function equals that function pointwise. -/
theorem refines_eq_of_singleValued {g f : MVFn} (hr : Refines g f) (hsv : IsSingleValued f) :
    ∀ x y : Word, g x y ↔ f x y := by
  intro x y
  constructor
  · exact hr.2 x y
  · intro hfx
    obtain ⟨y', hgy'⟩ := (hr.1 x).mpr ⟨y, hfx⟩
    have heq : y' = y := hsv x y' y (hr.2 x y' hgy') hfx
    rwa [← heq]

/-- Reflexivity of `RefinesClass`. -/
theorem RefinesClass.refl (ℱ : MVFn → Prop) : RefinesClass ℱ ℱ :=
  fun f hf => ⟨f, hf, Refines.refl f⟩

/-- Transitivity of `RefinesClass`. -/
theorem RefinesClass.trans {ℱ 𝒢 ℋ : MVFn → Prop}
    (h₁ : RefinesClass ℱ 𝒢) (h₂ : RefinesClass 𝒢 ℋ) : RefinesClass ℱ ℋ := by
  intro f hf
  obtain ⟨g, hg, hgf⟩ := h₁ f hf
  obtain ⟨k, hk, hkg⟩ := h₂ g hg
  exact ⟨k, hk, hkg.trans hgf⟩

/-- Plain class inclusion implies class refinement. -/
theorem RefinesClass.of_subset {ℱ 𝒢 : MVFn → Prop} (hsub : ∀ f, ℱ f → 𝒢 f) :
    RefinesClass ℱ 𝒢 :=
  fun f hf => ⟨f, hsub f hf, Refines.refl f⟩

/-- Concrete deterministic polynomial-time decision class `P`. -/
def InP (L : Lang) : Prop :=
  ∃ P : PolyDetProg, (∀ x : Word, ∃ b : Bool, P.eval x = some [b]) ∧
    ∀ x : Word, L x ↔ P.eval x = some [true]

/-- Concrete polynomial-time nondeterministic verifier (`NP` witness machine). -/
structure NPVerifier where
  -- Deterministic polynomial-time verifier taking `pairWord x w`.
  prog : PolyDetProg
  -- Witness-length polynomial constant.
  cw : ℕ
  -- Witness-length polynomial degree.
  dw : ℕ

/-- Language accepted by an `NPVerifier`. -/
def NPVerifier.accepts (V : NPVerifier) (x : Word) : Prop :=
  ∃ w : Word, w.length ≤ polyBound V.cw V.dw x.length ∧ V.prog.eval (pairWord x w) = some [true]

/-- Concrete nondeterministic polynomial-time decision class `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ V : NPVerifier, ∀ x : Word, L x ↔ V.accepts x

/-- Concrete co-nondeterministic polynomial-time decision class `co-NP`. -/
def InCoNP (L : Lang) : Prop :=
  InNP (fun x => ¬L x)

/-- Every language in `P` lies in `NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨P, _, hP⟩
  refine ⟨⟨PolyDetProg.comp P (PolyDetProg.fst .id), 0, 0⟩, fun x => ?_⟩
  simp only [NPVerifier.accepts, PolyDetProg.comp_eval, PolyDetProg.fst_eval, PolyDetProg.id_eval,
    Option.map_some, Option.bind_some, fstWord_pairWord, hP]
  constructor
  · intro hx; exact ⟨[], by simp [polyBound], hx⟩
  · rintro ⟨_, _, hx⟩; exact hx

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (fun x => ¬L x) := by
  rcases hL with ⟨P, hBool, hP⟩
  refine ⟨PolyDetProg.notBool P, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb⟩ := hBool x
    cases b
    · exact ⟨true, by simp [hb]⟩
    · exact ⟨false, by simp [hb]⟩
  · intro x
    obtain ⟨b, hb⟩ := hBool x
    dsimp only
    rw [hP x]
    cases b <;> simp [hb]

/-- Every language in `P` lies in `co-NP`. -/
theorem inP_subset_inCoNP {L : Lang} (hL : InP L) : InCoNP L :=
  inP_subset_inNP (inP_compl hL)

/-- Concrete deterministic polynomial-time partial functions `PF`. -/
def InPF (f : MVFn) : Prop :=
  ∃ P : PolyDetProg, ∀ x y : Word, f x y ↔ P.eval x = some y

/-- Concrete deterministic polynomial-time total functions `PF_t`. -/
def InPFt (f : MVFn) : Prop :=
  InPF f ∧ IsTotal f

/-- Concrete clocked nondeterministic polynomial-time transducer computing a multivalued function. -/
structure NondetFnTransducer where
  -- Deterministic polynomial-time partial transducer taking `pairWord x w` (`w` = guess path).
  prog : PolyDetProg
  -- Polynomial constant bounding witness/guess path length.
  cw : ℕ
  -- Polynomial degree bounding witness/guess path length.
  dw : ℕ

/-- Multivalued function computed by a `NondetFnTransducer`: `y ∈ T(x)` iff some polynomial-length
nondeterministic path `w` causes `T.prog` to halt and output `y`. -/
def NondetFnTransducer.rel (T : NondetFnTransducer) : MVFn :=
  fun x y => ∃ w : Word, w.length ≤ polyBound T.cw T.dw x.length ∧ T.prog.eval (pairWord x w) = some y

/-- Concrete nondeterministic polynomial-time multivalued functions `NPMV`. -/
def InNPMV (f : MVFn) : Prop :=
  ∃ T : NondetFnTransducer, ∀ x y : Word, f x y ↔ T.rel x y

/-- Concrete total `NPMV` functions `NPMV_t`. -/
def InNPMVt (f : MVFn) : Prop :=
  InNPMV f ∧ IsTotal f

/-- Concrete single-valued `NPMV` functions `NPSV`. -/
def InNPSV (f : MVFn) : Prop :=
  InNPMV f ∧ IsSingleValued f

/-- Concrete total single-valued `NPMV` functions `NPSV_t`. -/
def InNPSVt (f : MVFn) : Prop :=
  InNPSV f ∧ IsTotal f

/-- Extensionality helper for `InPF`. -/
theorem inPF_of_iff {f g : MVFn} (hf : InPF f) (h : ∀ x y, f x y ↔ g x y) : InPF g := by
  rcases hf with ⟨P, hP⟩
  exact ⟨P, fun x y => (h x y).symm.trans (hP x y)⟩

/-- Extensionality helper for `InNPMV`. -/
theorem inNPMV_of_iff {f g : MVFn} (hf : InNPMV f) (h : ∀ x y, f x y ↔ g x y) : InNPMV g := by
  rcases hf with ⟨T, hT⟩
  exact ⟨T, fun x y => (h x y).symm.trans (hT x y)⟩

/-- Every `PF` function is single-valued. -/
theorem inPF_singleValued {f : MVFn} (hf : InPF f) : IsSingleValued f := by
  rcases hf with ⟨P, hP⟩
  intro x y₁ y₂ h₁ h₂
  rw [hP] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- `PF_t ⊆ PF`. -/
theorem inPFt_subset_inPF {f : MVFn} (hf : InPFt f) : InPF f := hf.1

/-- `PF ⊆ NPSV`. -/
theorem inPF_subset_inNPSV {f : MVFn} (hf : InPF f) : InNPSV f := by
  refine ⟨?_, inPF_singleValued hf⟩
  rcases hf with ⟨P, hP⟩
  refine ⟨⟨PolyDetProg.comp P (PolyDetProg.fst .id), 0, 0⟩, fun x y => ?_⟩
  simp only [NondetFnTransducer.rel, PolyDetProg.comp_eval, PolyDetProg.fst_eval,
    PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord, hP]
  constructor
  · intro h; exact ⟨[], by simp [polyBound], h⟩
  · rintro ⟨_, _, h⟩; exact h

/-- `NPSV ⊆ NPMV`. -/
theorem inNPSV_subset_inNPMV {f : MVFn} (hf : InNPSV f) : InNPMV f := hf.1

/-- `PF_t ⊆ NPSV_t`. -/
theorem inPFt_subset_inNPSVt {f : MVFn} (hf : InPFt f) : InNPSVt f :=
  ⟨inPF_subset_inNPSV hf.1, hf.2⟩

/-- `NPSV_t ⊆ NPMV_t`. -/
theorem inNPSVt_subset_inNPMVt {f : MVFn} (hf : InNPSVt f) : InNPMVt f :=
  ⟨hf.1.1, hf.2⟩

/-- Helper: check whether `w` is a canonical `pairWord (fstWord w) (sndWord w)`. -/
def PolyDetProg.isValidPair : PolyDetProg :=
  (PolyDetProg.eq .id (PolyDetProg.pair (PolyDetProg.fst .id) (PolyDetProg.snd .id))).ofEq
    (fun w => some [decide (w = pairWord (fstWord w) (sndWord w))])
    (fun _ => rfl)

/-- Evaluation simp lemma for `PolyDetProg.isValidPair`. -/
@[simp] theorem PolyDetProg.isValidPair_eval (w : Word) :
    PolyDetProg.isValidPair.eval w = some [decide (w = pairWord (fstWord w) (sndWord w))] := rfl

/-- Exact equivalence between the concrete clocked transducer definition of `NPMV` and Selman's
graph-and-polynomial-output-length characterization:
`f ∈ NPMV ↔ graph(f) ∈ NP ∧ ∃ c d, ∀ x y, f x y → y.length ≤ polyBound c d x.length`. -/
theorem inNPMV_iff_graph_inNP_and_polyLen (f : MVFn) :
    InNPMV f ↔
      InNP (graphFn f) ∧ ∃ c d : ℕ, ∀ x y : Word, f x y → y.length ≤ polyBound c d x.length := by
  constructor
  · rintro ⟨T, hT⟩
    -- (1) Output-length polynomial bound directly from `T.prog.output_len_poly` and `T.cw, T.dw`.
    have hLen : ∃ c d : ℕ, ∀ x y : Word, f x y → y.length ≤ polyBound c d x.length := by
      let cIn := 2 + T.cw + 2
      let dIn := max 1 T.dw
      let cOut := (T.prog.c + 1) * (2 * cIn + 1) ^ max T.prog.d 1 + (T.prog.c + 1)
      let dOut := max T.prog.d 1 * dIn
      refine ⟨cOut, dOut, fun x y hfxy => ?_⟩
      obtain ⟨w, hw, heval⟩ := (hT x y).mp hfxy
      have h1 := T.prog.output_len_poly (pairWord x w) y heval
      have hpair : (pairWord x w).length ≤ polyBound cIn dIn x.length := by
        rw [pairWord_length]
        have hx : 2 * x.length + 2 ≤ polyBound 4 1 x.length := by
          have := linear_le_polyBound 2 2 x.length; simpa using this
        have hx' : polyBound 4 1 x.length ≤ polyBound 4 dIn x.length :=
          polyBound_mono le_rfl (le_max_left _ _) le_rfl
        have hw' : polyBound T.cw T.dw x.length ≤ polyBound T.cw dIn x.length :=
          polyBound_mono le_rfl (le_max_right _ _) le_rfl
        have hsum : polyBound 4 dIn x.length + polyBound T.cw dIn x.length =
            polyBound cIn dIn x.length := by
          unfold cIn polyBound; ring
        omega
      exact le_trans h1 (le_trans (polyBound_mono_n _ _ hpair)
        (polyBound_comp_le (T.prog.c + 1) (max T.prog.d 1) cIn dIn x.length))
    -- (2) `graphFn f ∈ InNP`: given `pairWord u w`, check `u` is a pair `(x, y)`, `w.length ≤ poly |x|`,
    -- and `T.prog (pairWord x w) = some y`.
    have hGraph : InNP (graphFn f) := by
      let uP : PolyDetProg := PolyDetProg.fst .id
      let wP : PolyDetProg := PolyDetProg.snd .id
      let xP : PolyDetProg := PolyDetProg.fst uP
      let yP : PolyDetProg := PolyDetProg.snd uP
      let runT : PolyDetProg := PolyDetProg.comp T.prog (PolyDetProg.pair xP wP)
      let eqY : PolyDetProg :=
        PolyDetProg.tryElse (PolyDetProg.eq runT yP) (.const [false])
      let chkPair : PolyDetProg := PolyDetProg.comp PolyDetProg.isValidPair uP
      let chkLen : PolyDetProg := PolyDetProg.leLen wP (PolyDetProg.comp (PolyDetProg.polyUnary T.cw T.dw) xP)
      let verProg : PolyDetProg := PolyDetProg.andBool chkPair (PolyDetProg.andBool chkLen eqY)
      refine ⟨⟨verProg, T.cw, T.dw⟩, fun u => ?_⟩
      simp only [graphFn, NPVerifier.accepts]
      have hver : ∀ w : Word, verProg.eval (pairWord u w) = some [true] ↔
          u = pairWord (fstWord u) (sndWord u) ∧
          w.length ≤ polyBound T.cw T.dw (fstWord u).length ∧
          T.prog.eval (pairWord (fstWord u) w) = some (sndWord u) := by
        intro w
        have hrun : eqY.eval (pairWord u w) =
            some [decide (T.prog.eval (pairWord (fstWord u) w) = some (sndWord u))] := by
          simp only [eqY, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, runT,
            PolyDetProg.comp_eval, PolyDetProg.pair_eval, xP, yP, uP, wP, PolyDetProg.fst_eval,
            PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some,
            fstWord_pairWord, sndWord_pairWord, PolyDetProg.const_eval]
          cases T.prog.eval (pairWord (fstWord u) w) <;> simp
        simp only [verProg, PolyDetProg.andBool, PolyDetProg.ofEq_eval, chkPair, chkLen,
          PolyDetProg.comp_eval, PolyDetProg.isValidPair_eval, PolyDetProg.leLen_eval,
          PolyDetProg.polyUnary_eval, xP, uP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord,
          sndWord_pairWord, unaryOfNat_length, hrun]
        by_cases hp : u = pairWord (fstWord u) (sndWord u)
        · rw [decide_eq_true hp]
          by_cases hl : w.length ≤ polyBound T.cw T.dw (fstWord u).length
          · rw [decide_eq_true hl]
            by_cases he : T.prog.eval (pairWord (fstWord u) w) = some (sndWord u)
            · rw [decide_eq_true he]; exact ⟨fun _ => ⟨hp, hl, he⟩, fun _ => rfl⟩
            · rw [decide_eq_false he]; simp [he]
          · rw [decide_eq_false hl]; simp [hl]
        · rw [decide_eq_false hp]; simp [hp]
      constructor
      · rintro ⟨x, y, rfl, hfxy⟩
        obtain ⟨w, hw, heval⟩ := (hT x y).mp hfxy
        refine ⟨w, le_trans hw (polyBound_mono_n T.cw T.dw (by simp; omega)), ?_⟩
        rw [hver]
        simp [hw, heval]
      · rintro ⟨w, _, hacc⟩
        rw [hver] at hacc
        rcases hacc with ⟨hpair, hw, heval⟩
        exact ⟨fstWord u, sndWord u, hpair, (hT _ _).mpr ⟨w, hw, heval⟩⟩
    exact ⟨hGraph, hLen⟩
  · -- Reverse direction: `graphFn f ∈ InNP` + polynomial output length bound → `NondetFnTransducer`.
    rintro ⟨⟨V, hV⟩, cy, dy, hLen⟩
    -- Witness `w = pairWord y v` with `|y| ≤ polyBound cy dy |x|` and `|v| ≤ polyBound V.cw V.dw |pairWord x y|`.
    let cPair := cy + 4
    let dPair := max dy 1
    let cv := V.cw * (2 * cPair + 1) ^ V.dw + V.cw
    let dv := V.dw * dPair
    let cwTot := 2 * cy + cv + 2
    let dwTot := max dy dv
    let xP : PolyDetProg := PolyDetProg.fst .id
    let wP : PolyDetProg := PolyDetProg.snd .id
    let yP : PolyDetProg := PolyDetProg.fst wP
    let vP : PolyDetProg := PolyDetProg.snd wP
    let xyP : PolyDetProg := PolyDetProg.pair xP yP
    let chkVlen : PolyDetProg :=
      PolyDetProg.leLen vP (PolyDetProg.comp (PolyDetProg.polyUnary V.cw V.dw) xyP)
    let chkV : PolyDetProg :=
      PolyDetProg.tryElse
        (PolyDetProg.eq (PolyDetProg.comp V.prog (PolyDetProg.pair xyP vP)) (.const [true]))
        (.const [false])
    let chkBoth : PolyDetProg := PolyDetProg.andBool chkVlen chkV
    let transProg : PolyDetProg := PolyDetProg.cond chkBoth yP .undef
    refine ⟨⟨transProg, cwTot, dwTot⟩, fun x y => ?_⟩
    simp only [NondetFnTransducer.rel]
    have htrans : ∀ w : Word, transProg.eval (pairWord x w) = some y ↔
        fstWord w = y ∧
        (sndWord w).length ≤ polyBound V.cw V.dw (pairWord x (fstWord w)).length ∧
        V.prog.eval (pairWord (pairWord x (fstWord w)) (sndWord w)) = some [true] := by
      intro w
      have hchkV : chkV.eval (pairWord x w) =
          some [decide (V.prog.eval (pairWord (pairWord x (fstWord w)) (sndWord w)) = some [true])] := by
        simp only [chkV, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.comp_eval,
          PolyDetProg.pair_eval, xyP, xP, yP, vP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord,
          sndWord_pairWord, PolyDetProg.const_eval]
        cases V.prog.eval (pairWord (pairWord x (fstWord w)) (sndWord w)) <;> simp
      simp only [transProg, PolyDetProg.cond_eval, chkBoth, PolyDetProg.andBool,
        PolyDetProg.ofEq_eval, chkVlen, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
        PolyDetProg.polyUnary_eval, xyP, xP, yP, vP, wP, PolyDetProg.pair_eval,
        PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some,
        Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, hchkV,
        PolyDetProg.undef_eval]
      by_cases hl : (sndWord w).length ≤ polyBound V.cw V.dw (pairWord x (fstWord w)).length
      · have hl' : (sndWord w).length ≤ polyBound V.cw V.dw (2 * x.length + (fstWord w).length + 2) := by
          simpa [pairWord_length] using hl
        by_cases hv : V.prog.eval (pairWord (pairWord x (fstWord w)) (sndWord w)) = some [true]
        · simp [hl', hv]
        · simp [hl', hv]
      · have hl' : ¬ (sndWord w).length ≤ polyBound V.cw V.dw (2 * x.length + (fstWord w).length + 2) := by
          simpa [pairWord_length] using hl
        simp [hl']
    constructor
    · intro hfxy
      have hyLen : y.length ≤ polyBound cy dy x.length := hLen x y hfxy
      have hgr : graphFn f (pairWord x y) := ⟨x, y, rfl, hfxy⟩
      obtain ⟨v, hvLen, hvAcc⟩ := (hV (pairWord x y)).mp hgr
      refine ⟨pairWord y v, ?_, (htrans (pairWord y v)).mpr ⟨by simp, by simpa using hvLen, by simpa using hvAcc⟩⟩
      rw [pairWord_length]
      have hxyLen : (pairWord x y).length ≤ polyBound cPair dPair x.length := by
        rw [pairWord_length]
        have hx : 2 * x.length + 2 ≤ polyBound 4 1 x.length := by
          have := linear_le_polyBound 2 2 x.length; simpa using this
        have hx' : polyBound 4 1 x.length ≤ polyBound 4 dPair x.length :=
          polyBound_mono le_rfl (le_max_right _ _) le_rfl
        have hy' : polyBound cy dy x.length ≤ polyBound cy dPair x.length :=
          polyBound_mono le_rfl (le_max_left _ _) le_rfl
        have hsum : polyBound cy dPair x.length + polyBound 4 dPair x.length =
            polyBound cPair dPair x.length := by
          unfold cPair polyBound; ring
        omega
      have hvBound : v.length ≤ polyBound cv dv x.length :=
        le_trans hvLen (le_trans (polyBound_mono_n V.cw V.dw hxyLen)
          (polyBound_comp_le V.cw V.dw cPair dPair x.length))
      have hy' : polyBound cy dy x.length ≤ polyBound cy dwTot x.length :=
        polyBound_mono le_rfl (le_max_left _ _) le_rfl
      have hv' : polyBound cv dv x.length ≤ polyBound cv dwTot x.length :=
        polyBound_mono le_rfl (le_max_right _ _) le_rfl
      have hsum : 2 * polyBound cy dwTot x.length + polyBound cv dwTot x.length + 2 ≤
          polyBound cwTot dwTot x.length := by
        have h1 : 1 ≤ (x.length + 1) ^ dwTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
        unfold cwTot polyBound
        have hdist : (2 * cy + cv + 2) * (x.length + 1) ^ dwTot =
            2 * (cy * (x.length + 1) ^ dwTot) + cv * (x.length + 1) ^ dwTot +
            2 * (x.length + 1) ^ dwTot := by ring
        omega
      omega
    · rintro ⟨w, _, hte⟩
      rw [htrans] at hte
      rcases hte with ⟨rfl, hvLen, hvAcc⟩
      have hgr : graphFn f (pairWord x (fstWord w)) :=
        (hV (pairWord x (fstWord w))).mpr ⟨sndWord w, hvLen, hvAcc⟩
      rcases hgr with ⟨x', y', hpair, hf'⟩
      rcases pairWord_inj hpair with ⟨rfl, rfl⟩
      exact hf'

/-! ## Section 7: Oracle Transducers, Prefix Search (`NPMV ⊆_c PF^{NP}`), and Inclusion Lattice -/

/-- Concrete adaptive polynomial-time oracle transducer: at each round `nextQuery` maps
`pairWord x hist` to `some q` (next oracle query) or `none` (stop early), and `finish` maps
`pairWord x hist` to the final `Option Word` output. -/
structure OracleFnProg where
  -- Polynomial-time query generator given `(x, history)`.
  nextQuery : PolyDetProg
  -- Polynomial-time final output transducer given `(x, history)`.
  finish : PolyDetProg

/-- Execute `M : OracleFnProg` against oracle `A` starting from answer history `hist` with at most
`rem` remaining adaptive oracle queries. -/
def runAdaptiveAux (M : OracleFnProg) (A : Oracle) (x hist : Word) : ℕ → Option Word
  | 0 => M.finish.eval (pairWord x hist)
  | rem + 1 =>
    match M.nextQuery.eval (pairWord x hist) with
    | none => M.finish.eval (pairWord x hist)
    | some q => runAdaptiveAux M A x (hist ++ [A q]) rem

/-- Run `M : OracleFnProg` on input `x` with oracle `A` and adaptive query budget `qBudget`. -/
def OracleFnProg.run (M : OracleFnProg) (A : Oracle) (x : Word) (qBudget : ℕ) : Option Word :=
  runAdaptiveAux M A x [] qBudget

/-- Concrete parallel (non-adaptive / truth-table) polynomial-time oracle transducer:
`qgen` emits an encoded list of queries `q₁, ..., q_m` in one round, and `post` computes the
output from `pairWord x [A q₁, ..., A q_m]`. -/
structure ParOracleFnProg where
  -- Polynomial-time non-adaptive query-list generator (`x ↦ encodeWordList qs`).
  qgen : PolyDetProg
  -- Polynomial-time post-processor (`pairWord x answers ↦ Option Word`).
  post : PolyDetProg

/-- List of parallel queries emitted by `M` on input `x`. -/
def ParOracleFnProg.queries (M : ParOracleFnProg) (x : Word) : List Word :=
  match M.qgen.eval x with
  | none => []
  | some w => decodeWordList w

/-- Run `M : ParOracleFnProg` on input `x` with oracle `A`. -/
def ParOracleFnProg.run (M : ParOracleFnProg) (A : Oracle) (x : Word) : Option Word :=
  match M.qgen.eval x with
  | none => none
  | some w => M.post.eval (pairWord x ((decodeWordList w).map A))

/-- `A : Oracle` is the characteristic oracle of decision language `L : Lang`. -/
def IsOracleFor (A : Oracle) (L : Lang) : Prop :=
  ∀ x : Word, A x = true ↔ L x

/-- Classical existence of a characteristic oracle for any language `L`. -/
theorem exists_oracle_for (L : Lang) : ∃ A : Oracle, IsOracleFor A L := by
  classical
  exact ⟨fun x => decide (L x), fun x => by simp⟩

/-- Relativized adaptive polynomial-time partial functions `PF^A`. -/
def InPForacle (A : Oracle) (f : MVFn) : Prop :=
  ∃ (M : OracleFnProg) (c d : ℕ), ∀ x y : Word,
    f x y ↔ M.run A x (polyBound c d x.length) = some y

/-- Relativized adaptive polynomial-time total functions `PF_t^A`. -/
def InPFtOracle (A : Oracle) (f : MVFn) : Prop :=
  InPForacle A f ∧ IsTotal f

/-- Relativized parallel-query polynomial-time partial functions `PF_{||}^A`. -/
def InPFParOracle (A : Oracle) (f : MVFn) : Prop :=
  ∃ M : ParOracleFnProg, ∀ x y : Word, f x y ↔ M.run A x = some y

/-- Relativized `O(log n)`-adaptive-query polynomial-time partial functions `PF^{A[O(log n)]}`. -/
def InPFLogOracle (A : Oracle) (f : MVFn) : Prop :=
  ∃ (M : OracleFnProg) (c : ℕ), ∀ x y : Word,
    f x y ↔ M.run A x (c * Nat.clog 2 (x.length + 2) + c) = some y

/-- Relativized deterministic polynomial-time decision class `P^A`. -/
def InPOracle (A : Oracle) (L : Lang) : Prop :=
  ∃ (M : OracleFnProg) (c d : ℕ),
    (∀ x : Word, ∃ b : Bool, M.run A x (polyBound c d x.length) = some [b]) ∧
    ∀ x : Word, L x ↔ M.run A x (polyBound c d x.length) = some [true]

/-- Relativized nondeterministic polynomial-time decision class `NP^A`. -/
def InNPOracle (A : Oracle) (L : Lang) : Prop :=
  ∃ (M : OracleFnProg) (c d cw dw : ℕ),
    ∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ polyBound cw dw x.length ∧
      M.run A (pairWord x w) (polyBound c d (pairWord x w).length) = some [true]

/-- Functions in `PF^{NP}` (adaptive polynomial queries to an `NP` oracle). -/
def InPFNP (f : MVFn) : Prop :=
  ∃ (A : Oracle) (L : Lang), InNP L ∧ IsOracleFor A L ∧ InPForacle A f

/-- Total functions in `PF_t^{NP}`. -/
def InPFtNP (f : MVFn) : Prop :=
  InPFNP f ∧ IsTotal f

/-- Functions in `PF_{||}^{NP}` (parallel polynomial queries to an `NP` oracle). -/
def InPFParNP (f : MVFn) : Prop :=
  ∃ (A : Oracle) (L : Lang), InNP L ∧ IsOracleFor A L ∧ InPFParOracle A f

/-- Functions in `PF^{NP[O(log n)]}` (`O(log n)` adaptive queries to an `NP` oracle). -/
def InPFLogNP (f : MVFn) : Prop :=
  ∃ (A : Oracle) (L : Lang), InNP L ∧ IsOracleFor A L ∧ InPFLogOracle A f

/-- Every `PF` function lies in `PF^{A[O(log n)]}` for any oracle `A` (0 queries). -/
theorem inPF_subset_inPFLogOracle (A : Oracle) {f : MVFn} (hf : InPF f) : InPFLogOracle A f := by
  rcases hf with ⟨P, hP⟩
  refine ⟨⟨.undef, PolyDetProg.comp P (PolyDetProg.fst .id)⟩, 0, fun x y => ?_⟩
  simp [OracleFnProg.run, runAdaptiveAux, hP]

/-- `PF_t ⊆ PF^{NP[O(log n)]}`. -/
theorem inPFt_subset_inPFLogNP {f : MVFn} (hf : InPFt f) : InPFLogNP f := by
  have hEmptyNP : InNP (fun _ => False) :=
    ⟨⟨.const [false], 0, 0⟩, fun x => by simp [NPVerifier.accepts]⟩
  exact ⟨fun _ => false, fun _ => False, hEmptyNP, fun _ => by simp,
    inPF_subset_inPFLogOracle _ hf.1⟩

/-- `PF_{||}^A ⊆ PF^A`: every parallel-query oracle transducer is simulated by an adaptive one. -/
theorem inPFParOracle_subset_inPForacle (A : Oracle) {f : MVFn} (hf : InPFParOracle A f) :
    InPForacle A f := by
  rcases hf with ⟨M, hM⟩
  let qgX : PolyDetProg := PolyDetProg.comp M.qgen (PolyDetProg.fst .id)
  let nextQ : PolyDetProg :=
    PolyDetProg.comp PolyDetProg.nthEncodedWordOpt (PolyDetProg.pair qgX (PolyDetProg.snd .id))
  let finP : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.comp (.const [true]) qgX) M.post .undef
  let adapt : OracleFnProg := ⟨nextQ, finP⟩
  refine ⟨adapt, M.qgen.c + 1, max M.qgen.d 1, fun x y => ?_⟩
  rw [hM x y]
  unfold ParOracleFnProg.run OracleFnProg.run
  cases hq : M.qgen.eval x with
  | none =>
    have hrun : ∀ k, runAdaptiveAux adapt A x [] k = none := by
      intro k
      cases k with
      | zero => simp [runAdaptiveAux, adapt, finP, qgX, hq]
      | succ k' => simp [runAdaptiveAux, adapt, nextQ, finP, qgX, hq]
    rw [hrun]
  | some w =>
    set qs := decodeWordList w
    have hqlen : qs.length ≤ polyBound (M.qgen.c + 1) (max M.qgen.d 1) x.length :=
      le_trans (decodeWordList_length_le w) (M.qgen.output_len_poly x w hq)
    have hloop : ∀ (k : ℕ) (i : ℕ), i ≤ qs.length → qs.length - i ≤ k →
        runAdaptiveAux adapt A x ((qs.take i).map A) k = M.post.eval (pairWord x (qs.map A)) := by
      intro k
      induction k with
      | zero =>
        intro i hi h0
        have heq : i = qs.length := by omega
        subst heq
        simp [runAdaptiveAux, adapt, finP, qgX, hq, List.take_length]
      | succ k' ih =>
        intro i hi hle
        simp only [runAdaptiveAux, adapt, nextQ, finP, qgX, PolyDetProg.comp_eval,
          PolyDetProg.pair_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
          Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, hq,
          PolyDetProg.nthEncodedWordOpt_eval, List.length_map, List.length_take,
          Nat.min_eq_left hi]
        by_cases hlt : i < qs.length
        · rw [List.getElem?_eq_getElem hlt]
          dsimp only
          have htake : (qs.take i).map A ++ [A qs[i]] = (qs.take (i + 1)).map A := by
            rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.map_append]
            rfl
          rw [htake]
          exact ih (i + 1) (by omega) (by omega)
        · have heq : i = qs.length := by omega
          subst heq
          rw [List.getElem?_eq_none le_rfl]
          dsimp only
          simp [List.take_length, hq]
    have h0 := hloop (polyBound (M.qgen.c + 1) (max M.qgen.d 1) x.length) 0 (Nat.zero_le _) (by omega)
    simpa using congrArg (· = some y) h0.symm

/-- `PF_{||}^{NP} ⊆ PF^{NP}`. -/
theorem inPFParNP_subset_inPFNP {f : MVFn} (hf : InPFParNP f) : InPFNP f := by
  rcases hf with ⟨A, L, hL, hA, hPar⟩
  exact ⟨A, L, hL, hA, inPFParOracle_subset_inPForacle A hPar⟩

/-- Combined prefix-and-exact `NP` search oracle for a multivalued function `f`:
- tag `[false]`: exact membership `f x u`;
- tag `[true]`: prefix existence `∃ y, f x y ∧ u <+: y`. -/
def searchOracleLang (f : MVFn) : Lang := fun w =>
  (∃ x u : Word, w = pairWord [false] (pairWord x u) ∧ f x u) ∨
  (∃ x u y : Word, w = pairWord [true] (pairWord x u) ∧ f x y ∧ u <+: y)

/-- For any `f ∈ InNPMV`, `searchOracleLang f` lies in `InNP`. -/
theorem inNP_searchOracleLang {f : MVFn} (hf : InNPMV f) : InNP (searchOracleLang f) := by
  rcases hf with ⟨T, hT⟩
  let tagP : PolyDetProg := PolyDetProg.fst (PolyDetProg.fst .id)
  let xuP : PolyDetProg := PolyDetProg.snd (PolyDetProg.fst .id)
  let xP : PolyDetProg := PolyDetProg.fst xuP
  let uP : PolyDetProg := PolyDetProg.snd xuP
  let wP : PolyDetProg := PolyDetProg.snd .id
  let runT : PolyDetProg := PolyDetProg.comp T.prog (PolyDetProg.pair xP wP)
  let chkW : PolyDetProg := PolyDetProg.leLen wP (PolyDetProg.comp (PolyDetProg.polyUnary T.cw T.dw) xP)
  let isFalseTag : PolyDetProg :=
    PolyDetProg.eq (PolyDetProg.fst .id) (PolyDetProg.pair (.const [false]) (PolyDetProg.pair xP uP))
  let isTrueTag : PolyDetProg :=
    PolyDetProg.eq (PolyDetProg.fst .id) (PolyDetProg.pair (.const [true]) (PolyDetProg.pair xP uP))
  let eqOut : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.eq runT uP) (.const [false])
  let prefOut : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.isPrefix uP runT) (.const [false])
  let branch0 : PolyDetProg := PolyDetProg.andBool isFalseTag eqOut
  let branch1 : PolyDetProg := PolyDetProg.andBool isTrueTag prefOut
  let verProg : PolyDetProg := PolyDetProg.andBool chkW (PolyDetProg.orBool branch0 branch1)
  refine ⟨⟨verProg, T.cw, T.dw⟩, fun z => ?_⟩
  simp only [searchOracleLang, NPVerifier.accepts]
  have hver : ∀ w : Word, verProg.eval (pairWord z w) = some [true] ↔
      w.length ≤ polyBound T.cw T.dw (fstWord (sndWord z)).length ∧
      ((z = pairWord [false] (pairWord (fstWord (sndWord z)) (sndWord (sndWord z))) ∧
        T.prog.eval (pairWord (fstWord (sndWord z)) w) = some (sndWord (sndWord z))) ∨
       (z = pairWord [true] (pairWord (fstWord (sndWord z)) (sndWord (sndWord z))) ∧
        ∃ y, T.prog.eval (pairWord (fstWord (sndWord z)) w) = some y ∧ sndWord (sndWord z) <+: y)) := by
    intro w
    have heq : eqOut.eval (pairWord z w) =
        some [decide (T.prog.eval (pairWord (fstWord (sndWord z)) w) = some (sndWord (sndWord z)))] := by
      simp only [eqOut, PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, runT, PolyDetProg.comp_eval,
        PolyDetProg.pair_eval, xP, uP, xuP, wP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord,
        PolyDetProg.const_eval]
      cases T.prog.eval (pairWord (fstWord (sndWord z)) w) <;> simp
    have hpref : prefOut.eval (pairWord z w) =
        some [decide (∃ y, T.prog.eval (pairWord (fstWord (sndWord z)) w) = some y ∧
          sndWord (sndWord z) <+: y)] := by
      simp only [prefOut, PolyDetProg.tryElse_eval, PolyDetProg.isPrefix_eval, runT,
        PolyDetProg.comp_eval, PolyDetProg.pair_eval, xP, uP, xuP, wP, PolyDetProg.fst_eval,
        PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some,
        fstWord_pairWord, sndWord_pairWord, PolyDetProg.const_eval]
      cases T.prog.eval (pairWord (fstWord (sndWord z)) w) <;> simp
    simp only [verProg, PolyDetProg.andBool_eval, PolyDetProg.orBool_eval, branch0, branch1, chkW,
      isFalseTag, isTrueTag, PolyDetProg.leLen_eval, PolyDetProg.eq_eval, PolyDetProg.comp_eval,
      PolyDetProg.polyUnary_eval, PolyDetProg.pair_eval, PolyDetProg.const_eval, xP, uP, xuP, wP,
      PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some,
      Option.bind_some, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, heq, hpref]
    by_cases hw : w.length ≤ polyBound T.cw T.dw (fstWord (sndWord z)).length
    · rw [decide_eq_true hw]
      by_cases hf0 : z = pairWord [false] (pairWord (fstWord (sndWord z)) (sndWord (sndWord z)))
      · rw [decide_eq_true hf0]
        have hf1 : z ≠ pairWord [true] (pairWord (fstWord (sndWord z)) (sndWord (sndWord z))) := by
          intro h; rw [hf0] at h; have := (pairWord_inj h).1; cases this
        rw [decide_eq_false hf1]
        by_cases he : T.prog.eval (pairWord (fstWord (sndWord z)) w) = some (sndWord (sndWord z))
        · rw [decide_eq_true he]; exact ⟨fun _ => ⟨hw, Or.inl ⟨hf0, he⟩⟩, fun _ => rfl⟩
        · rw [decide_eq_false he]; simp [he, hf1]
      · rw [decide_eq_false hf0]
        by_cases hf1 : z = pairWord [true] (pairWord (fstWord (sndWord z)) (sndWord (sndWord z)))
        · rw [decide_eq_true hf1]
          by_cases hp : ∃ y, T.prog.eval (pairWord (fstWord (sndWord z)) w) = some y ∧
              sndWord (sndWord z) <+: y
          · rw [decide_eq_true hp]; exact ⟨fun _ => ⟨hw, Or.inr ⟨hf1, hp⟩⟩, fun _ => rfl⟩
          · rw [decide_eq_false hp]; simp [hp, hf0]
        · rw [decide_eq_false hf1]; simp [hf0, hf1]
    · rw [decide_eq_false hw]; simp [hw]
  constructor
  · rintro (⟨x, u, rfl, hfxu⟩ | ⟨x, u, y, rfl, hfxy, hpre⟩)
    · obtain ⟨w, hw, heval⟩ := (hT x u).mp hfxu
      have hxle : x.length ≤ (pairWord [false] (pairWord x u)).length := by simp; omega
      refine ⟨w, le_trans hw (polyBound_mono_n T.cw T.dw hxle), (hver w).mpr ?_⟩
      simp [hw, heval]
    · obtain ⟨w, hw, heval⟩ := (hT x y).mp hfxy
      have hxle : x.length ≤ (pairWord [true] (pairWord x u)).length := by simp; omega
      refine ⟨w, le_trans hw (polyBound_mono_n T.cw T.dw hxle), (hver w).mpr ?_⟩
      exact ⟨by simpa using hw, Or.inr ⟨by simp, y, by simpa using heval, by simpa using hpre⟩⟩
  · rintro ⟨w, _, hacc⟩
    rw [hver] at hacc
    rcases hacc with ⟨hw, ⟨hz, heval⟩ | ⟨hz, y, heval, hpre⟩⟩
    · exact Or.inl ⟨fstWord (sndWord z), sndWord (sndWord z), hz, (hT _ _).mpr ⟨w, hw, heval⟩⟩
    · exact Or.inr ⟨fstWord (sndWord z), sndWord (sndWord z), y, hz, (hT _ _).mpr ⟨w, hw, heval⟩, hpre⟩

/-- Helper decoding `(mode, prefix)` from an oracle answer history `hist` during prefix search:
- `mode = []`: before initial `dom` check;
- `mode = [false]`: awaiting exact-match answer `f x u`;
- `mode = [false, false]`: awaiting `u ++ [false]` prefix answer;
- `mode = [true]`: found valid output `u`;
- `mode = [true, true]`: rejected (`x ∉ dom f`). -/
private def searchStepState (b : Bool) (st : Word) : Word :=
  let mode := fstWord st
  let u := sndWord st
  if mode = [] then
    if b then pairWord [false] u else pairWord [true, true] u
  else if mode = [false] then
    if b then pairWord [true] u else pairWord [false, false] u
  else if mode = [false, false] then
    if b then pairWord [false] (u ++ [false]) else pairWord [false] (u ++ [true])
  else st

private theorem searchStepState_len (b : Bool) (st : Word) :
    (searchStepState b st).length ≤ st.length + 7 := by
  unfold searchStepState
  dsimp only
  have hlen := splitPairAux_length_le st
  unfold fstWord sndWord at *
  cases b <;> split_ifs <;> simp <;> omega

private theorem foldBitsEval_searchStep_len (iter ctx st acc : Word)
    (h : foldBitsEval (fun u => some (searchStepState (match fstWord u with | true :: _ => true | _ => false)
      (fstWord (sndWord u)))) iter ctx st = some acc) :
    acc.length ≤ st.length + 7 * iter.length := by
  induction iter generalizing st with
  | nil => simp [foldBitsEval] at h; subst h; omega
  | cons b rest ih =>
    simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord] at h
    have h1 := ih _ h
    cases b
    · have h2 := searchStepState_len false st
      simp only [List.length_cons] at h1 ⊢; omega
    · have h2 := searchStepState_len true st
      simp only [List.length_cons] at h1 ⊢; omega

/-- `PolyDetProg` decoding `(mode, prefix)` from a prefix-search answer history `hist`. -/
private def decodeSearchState : PolyDetProg :=
  let bP : PolyDetProg := PolyDetProg.fst .id
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let mP : PolyDetProg := PolyDetProg.fst stP
  let uP : PolyDetProg := PolyDetProg.snd stP
  let step : PolyDetProg :=
    (PolyDetProg.cond (PolyDetProg.eq mP (.const []))
      (PolyDetProg.cond bP (PolyDetProg.pair (.const [false]) uP)
        (PolyDetProg.pair (.const [true, true]) uP))
      (PolyDetProg.cond (PolyDetProg.eq mP (.const [false]))
        (PolyDetProg.cond bP (PolyDetProg.pair (.const [true]) uP)
          (PolyDetProg.pair (.const [false, false]) uP))
        (PolyDetProg.cond (PolyDetProg.eq mP (.const [false, false]))
          (PolyDetProg.cond bP
            (PolyDetProg.pair (.const [false]) (PolyDetProg.append uP (.const [false])))
            (PolyDetProg.pair (.const [false]) (PolyDetProg.append uP (.const [true]))))
          stP))).ofEq
      (fun u => some (searchStepState
        (match fstWord u with | true :: _ => true | _ => false) (fstWord (sndWord u))))
      (fun u => by
        simp only [PolyDetProg.cond_eval, PolyDetProg.eq_eval, PolyDetProg.pair_eval,
          PolyDetProg.append_eval, PolyDetProg.const_eval, mP, uP, stP, bP, PolyDetProg.fst_eval,
          PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, searchStepState]
        by_cases h0 : fstWord (fstWord (sndWord u)) = []
        · simp only [h0, decide_true, ↓reduceIte]
          cases fstWord u with | nil => rfl | cons b _ => cases b <;> rfl
        · simp only [h0, decide_false, ↓reduceIte]
          by_cases h1 : fstWord (fstWord (sndWord u)) = [false]
          · simp only [h1, decide_true, ↓reduceIte]
            cases fstWord u with | nil => rfl | cons b _ => cases b <;> rfl
          · simp only [h1, decide_false, ↓reduceIte]
            by_cases h2 : fstWord (fstWord (sndWord u)) = [false, false]
            · simp only [h2, decide_true, ↓reduceIte]
              cases fstWord u with | nil => rfl | cons b _ => cases b <;> rfl
            · simp only [h2, decide_false, ↓reduceIte])
  let body : PolyDetProg :=
    PolyDetProg.foldBits (.const (pairWord [] [])) step 9 1 (by
      intro w pref suf acc₀ acc hinit hsplit hfe
      simp only [PolyDetProg.const_eval, Option.some.injEq] at hinit; subst hinit
      have hlen := foldBitsEval_searchStep_len pref (sndWord w) (pairWord [] []) acc hfe
      have h1 : pref.length ≤ (fstWord w).length := by rw [hsplit]; simp
      have h2 := fstWord_length_le w
      have h3 : 2 + 7 * w.length ≤ polyBound 9 1 w.length := by
        unfold polyBound; simp only [pow_one]; omega
      simp only [pairWord_length, List.length_nil] at hlen; omega)
  (PolyDetProg.comp body (PolyDetProg.pair .id (.const []))).ofEq
    (fun hist => some (hist.foldl (fun st b => searchStepState b st) (pairWord [] [])))
    (fun hist => by
      simp only [PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.id_eval,
        PolyDetProg.const_eval, Option.bind_some, body, PolyDetProg.foldBits_eval,
        sndWord_pairWord, fstWord_pairWord]
      suffices h : ∀ (l st : Word),
          foldBitsEval step.eval l [] st = some (l.foldl (fun s b => searchStepState b s) st) from
        h hist (pairWord [] [])
      intro l
      induction l with
      | nil => intro st; rfl
      | cons b rest ih =>
        intro st
        simp only [foldBitsEval, step, PolyDetProg.ofEq_eval, fstWord_pairWord, sndWord_pairWord,
          List.foldl_cons]
        cases b <;> simpa using ih _)

/-- **Selman (1994) Prefix-Search Refinement (`NPMV ⊆_c PF^{NP}`):**
every `f ∈ NPMV` admits a refinement `g ∈ PF^{NP}` computed by an adaptive polynomial-time oracle
transducer querying `searchOracleLang f ∈ NP` to construct a valid output bit-by-bit. -/
theorem selman94_npmv_refines_pfnp : RefinesClass InNPMV InPFNP := by
  intro f hf
  obtain ⟨_, cy, dy, hLen⟩ := (inNPMV_iff_graph_inNP_and_polyLen f).mp hf
  have hOrcNP : InNP (searchOracleLang f) := inNP_searchOracleLang hf
  obtain ⟨A, hA⟩ := exists_oracle_for (searchOracleLang f)
  let xP : PolyDetProg := PolyDetProg.fst .id
  let stP : PolyDetProg := PolyDetProg.comp decodeSearchState (PolyDetProg.snd .id)
  let mP : PolyDetProg := PolyDetProg.fst stP; let uP : PolyDetProg := PolyDetProg.snd stP
  let nextQ : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.eq mP (.const []))
      (PolyDetProg.pair (.const [true]) (PolyDetProg.pair xP (.const [])))
      (PolyDetProg.cond (PolyDetProg.eq mP (.const [false]))
        (PolyDetProg.pair (.const [false]) (PolyDetProg.pair xP uP))
        (PolyDetProg.cond (PolyDetProg.eq mP (.const [false, false]))
          (PolyDetProg.pair (.const [true]) (PolyDetProg.pair xP (PolyDetProg.append uP (.const [false])))) .undef))
  let finP : PolyDetProg := PolyDetProg.cond (PolyDetProg.eq mP (.const [true])) uP .undef
  let M : OracleFnProg := ⟨nextQ, finP⟩
  let qC := 2 * cy + 4; let qD := dy
  let g : MVFn := fun x y => M.run A x (polyBound qC qD x.length) = some y
  have hgPFNP : InPFNP g := ⟨A, searchOracleLang f, hOrcNP, hA, ⟨M, qC, qD, fun _ _ => Iff.rfl⟩⟩
  have hSearch : ∀ (x : Word) (L : ℕ), (∀ y, f x y → y.length ≤ L) →
      ∀ (k : ℕ) (hist u : Word),
        hist.foldl (fun s b => searchStepState b s) (pairWord [] []) = pairWord [false] u →
        (∃ y, f x y ∧ u <+: y) → 2 * (L - u.length) + 1 ≤ k →
        ∃ yStar, f x yStar ∧ runAdaptiveAux M A x hist k = some yStar := by
    intro x L hL k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hist u hst ⟨y0, hfy0, hupre⟩ hk
      have huLe : u.length ≤ L := le_trans hupre.length_le (hL y0 hfy0)
      cases k with
      | zero => omega
      | succ k₁ =>
        have hnq : M.nextQuery.eval (pairWord x hist) = some (pairWord [false] (pairWord x u)) := by
          simp only [M, nextQ, PolyDetProg.cond_eval, PolyDetProg.eq_eval, PolyDetProg.pair_eval,
            PolyDetProg.const_eval, mP, uP, stP, xP, PolyDetProg.comp_eval, decodeSearchState,
            PolyDetProg.ofEq_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
            Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, hst]; rfl
        simp only [runAdaptiveAux, hnq]
        by_cases hfxu : f x u
        · have hA1 : A (pairWord [false] (pairWord x u)) = true := (hA _).mpr (Or.inl ⟨x, u, rfl, hfxu⟩)
          rw [hA1]
          have hst1 : (hist ++ [true]).foldl (fun s b => searchStepState b s) (pairWord [] []) =
              pairWord [true] u := by rw [List.foldl_append, hst]; rfl
          have hstop : ∀ r, runAdaptiveAux M A x (hist ++ [true]) r = some u := fun r => by
            cases r <;> simp [runAdaptiveAux, M, nextQ, finP, mP, uP, stP, decodeSearchState, hst1]
          exact ⟨u, hfxu, hstop k₁⟩
        · have hA0 : A (pairWord [false] (pairWord x u)) = false := by
            cases hval : A (pairWord [false] (pairWord x u)) with
            | false => rfl
            | true =>
              exfalso; rcases (hA _).mp hval with ⟨_, _, hp, h⟩ | ⟨_, _, _, hp, _, _⟩
              · rcases pairWord_inj hp with ⟨_, hp2⟩; rcases pairWord_inj hp2 with ⟨rfl, rfl⟩; exact hfxu h
              · cases (pairWord_inj hp).1
          rw [hA0]
          have hlt : u.length < y0.length := by
            rcases eq_or_lt_of_le hupre.length_le with heq | hlt
            · exfalso; obtain ⟨t, ht⟩ := hupre
              have ht0 : t = [] :=
                List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht; simp at this; omega)
              subst ht0; simp at ht; subst ht; exact hfxu hfy0
            · exact hlt
          have hst1 : (hist ++ [false]).foldl (fun s b => searchStepState b s) (pairWord [] []) =
              pairWord [false, false] u := by rw [List.foldl_append, hst]; rfl
          have huLt : u.length < L := lt_of_lt_of_le hlt (hL y0 hfy0)
          cases k₁ with
          | zero => omega
          | succ k₂ =>
            have hnq2 : M.nextQuery.eval (pairWord x (hist ++ [false])) =
                some (pairWord [true] (pairWord x (u ++ [false]))) := by
              simp only [M, nextQ, PolyDetProg.cond_eval, PolyDetProg.eq_eval, PolyDetProg.pair_eval,
                PolyDetProg.append_eval, PolyDetProg.const_eval, mP, uP, stP, xP, PolyDetProg.comp_eval,
                decodeSearchState, PolyDetProg.ofEq_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
                PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord, sndWord_pairWord, hst1]; rfl
            simp only [runAdaptiveAux, hnq2]
            cases hb : A (pairWord [true] (pairWord x (u ++ [false]))) with
            | true =>
              have hpref0 : ∃ y, f x y ∧ u ++ [false] <+: y := by
                rcases (hA _).mp hb with ⟨_, _, hp, _⟩ | ⟨_, _, y', hp, hfy', hpr'⟩
                · cases (pairWord_inj hp).1
                · rcases pairWord_inj hp with ⟨_, hp2⟩; rcases pairWord_inj hp2 with ⟨rfl, rfl⟩; exact ⟨y', hfy', hpr'⟩
              have hst2 : (hist ++ [false] ++ [true]).foldl (fun s b => searchStepState b s) (pairWord [] []) =
                  pairWord [false] (u ++ [false]) := by rw [List.foldl_append, hst1]; rfl
              exact ih k₂ (by omega) _ (u ++ [false]) hst2 hpref0 (by have := hL y0 hfy0; simp; omega)
            | false =>
              have hno0 : ¬ ∃ y, f x y ∧ u ++ [false] <+: y := by
                rintro ⟨y', hfy', hpr'⟩
                have := (hA _).mpr (Or.inr ⟨x, u ++ [false], y', rfl, hfy', hpr'⟩); rw [hb] at this; cases this
              obtain ⟨t, ht⟩ := hupre
              cases t with
              | nil => simp at ht; subst ht; exact absurd hfy0 hfxu
              | cons b' t' =>
                have hb' : b' = true := by
                  cases b' with
                  | true => rfl
                  | false => exact absurd ⟨y0, hfy0, ⟨t', by simpa [List.append_assoc] using ht⟩⟩ hno0
                subst hb'
                have hst2 : (hist ++ [false] ++ [false]).foldl (fun s b => searchStepState b s) (pairWord [] []) =
                    pairWord [false] (u ++ [true]) := by rw [List.foldl_append, hst1]; rfl
                exact ih k₂ (by omega) _ (u ++ [true]) hst2
                  ⟨y0, hfy0, ⟨t', by simpa [List.append_assoc] using ht⟩⟩ (by have := hL y0 hfy0; simp; omega)
  have hchar : ∀ x : Word,
      (dom f x → ∃ yStar, f x yStar ∧ M.run A x (polyBound qC qD x.length) = some yStar) ∧
      (¬ dom f x → M.run A x (polyBound qC qD x.length) = none) := by
    intro x
    have hqge : 2 * polyBound cy dy x.length + 2 ≤ polyBound qC qD x.length := by
      unfold qC qD polyBound
      have hpow : 1 ≤ (x.length + 1) ^ dy := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hdist : (2 * cy + 4) * (x.length + 1) ^ dy =
          2 * (cy * (x.length + 1) ^ dy) + 4 * (x.length + 1) ^ dy := by ring
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : polyBound qC qD x.length ≠ 0)
    have hnq0 : M.nextQuery.eval (pairWord x []) = some (pairWord [true] (pairWord x [])) := by
      simp [M, nextQ, mP, uP, stP, xP, decodeSearchState]
    constructor
    · rintro ⟨y0, hfy0⟩
      have hA1 : A (pairWord [true] (pairWord x [])) = true :=
        (hA _).mpr (Or.inr ⟨x, [], y0, rfl, hfy0, List.nil_prefix⟩)
      obtain ⟨yStar, hfyStar, hrun⟩ := hSearch x (polyBound cy dy x.length) (hLen x) k [true] [] rfl
        ⟨y0, hfy0, List.nil_prefix⟩ (by simp; omega)
      refine ⟨yStar, hfyStar, ?_⟩
      unfold OracleFnProg.run; rw [hk]; simp only [runAdaptiveAux, hnq0, hA1, List.nil_append]; exact hrun
    · intro hndom
      have hA0 : A (pairWord [true] (pairWord x [])) = false := by
        cases hval : A (pairWord [true] (pairWord x [])) with
        | false => rfl
        | true =>
          exfalso; rcases (hA _).mp hval with ⟨_, _, hp, _⟩ | ⟨_, _, y', hp, hfy', _⟩
          · cases (pairWord_inj hp).1
          · rcases pairWord_inj hp with ⟨_, hp2⟩; rcases pairWord_inj hp2 with ⟨rfl, _⟩; exact hndom ⟨y', hfy'⟩
      have hst0 : [false].foldl (fun s b => searchStepState b s) (pairWord [] []) = pairWord [true, true] [] := rfl
      have hnone : ∀ r, runAdaptiveAux M A x [false] r = none := fun r => by
        cases r <;> simp [runAdaptiveAux, M, nextQ, finP, mP, stP, decodeSearchState, hst0]
      unfold OracleFnProg.run; rw [hk]; simp only [runAdaptiveAux, hnq0, hA0, List.nil_append]; exact hnone k
  refine ⟨g, hgPFNP, fun x => ⟨fun ⟨y, hgy⟩ => ?_, fun hdom => ?_⟩, fun x y hgy => ?_⟩
  · by_contra hndom; have hnone := (hchar x).2 hndom; dsimp only [g] at hgy; rw [hnone] at hgy; cases hgy
  · obtain ⟨yStar, _, hrun⟩ := (hchar x).1 hdom; exact ⟨yStar, hrun⟩
  · by_cases hdom : dom f x
    · obtain ⟨yStar, hfyStar, hrun⟩ := (hchar x).1 hdom
      dsimp only [g] at hgy; rw [hrun] at hgy; cases hgy; exact hfyStar
    · have hnone := (hchar x).2 hdom; dsimp only [g] at hgy; rw [hnone] at hgy; cases hgy

/-- Total specialization: `NPMV_t ⊆_c PF_t^{NP}`. -/
theorem selman94_npmvt_refines_pftnp : RefinesClass InNPMVt InPFtNP := by
  intro f ⟨hf, htot⟩
  obtain ⟨g, hg, href⟩ := selman94_npmv_refines_pfnp f hf
  exact ⟨g, ⟨hg, href.isTotal htot⟩, href⟩

/-- Every `NPSV` function is computed exactly in `PF^{NP}`. -/
theorem selman94_npsv_subset_pfnp {f : MVFn} (hf : InNPSV f) : InPFNP f := by
  obtain ⟨g, ⟨A, L, hL, hA, M, c, d, hg⟩, href⟩ := selman94_npmv_refines_pfnp f hf.1
  have heq := refines_eq_of_singleValued href hf.2
  exact ⟨A, L, hL, hA, M, c, d, fun x y => (heq x y).symm.trans (hg x y)⟩

/-- Every `NPSV_t` function is computed exactly in `PF_t^{NP}` (and `PF^{NP}`). -/
theorem selman94_npsvt_subset_pfnp {f : MVFn} (hf : InNPSVt f) : InPFtNP f :=
  ⟨selman94_npsv_subset_pfnp hf.1, hf.2⟩

/-- Encoded word-list concatenation is plain word concatenation. -/
theorem encodeWordList_append (u v : List Word) :
    encodeWordList (u ++ v) = encodeWordList u ++ encodeWordList v := by
  induction u with
  | nil => rfl
  | cons w rest ih => simp [encodeWordList, pairWord, ih, List.append_assoc]

/-- Complete list of all binary answer histories of length `< k`. -/
def allHistories : ℕ → List Word
  | 0 => []
  | k + 1 => [] :: ((allHistories k).map (false :: ·) ++ (allHistories k).map (true :: ·))

/-- Membership characterization: `allHistories k` contains every word of length `< k`. -/
theorem mem_allHistories_iff : ∀ (k : ℕ) (h : Word), h ∈ allHistories k ↔ h.length < k := by
  intro k
  induction k with
  | zero => intro h; simp [allHistories]
  | succ k ih =>
    intro h; cases h with
    | nil => simp [allHistories]
    | cons b t => cases b <;> simp [allHistories, ih]

/-- Cardinality bound: `(allHistories k).length < 2 ^ k`. -/
theorem allHistories_length_lt : ∀ k : ℕ, (allHistories k).length < 2 ^ k
  | 0 => by simp [allHistories]
  | k + 1 => by
    have ih := allHistories_length_lt k
    simp only [allHistories, List.length_cons, List.length_append, List.length_map, Nat.pow_succ]
    omega

/-- Map a `PolyDetProg` `F` (taking `pairWord ctx h`) across an encoded word list:
`pairWord listEnc ctx ↦ some (encodeWordList ((decodeWordList listEnc).map (fun h =>
(F.eval (pairWord ctx h)).getD [])))`. -/
def PolyDetProg.mapEncodedList (F : PolyDetProg) : PolyDetProg :=
  let fSafe : PolyDetProg := PolyDetProg.tryElse F (.const [])
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let ctxP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd .id))
  let remP : PolyDetProg := PolyDetProg.fst stP
  let outP : PolyDetProg := PolyDetProg.snd stP
  let hItem : PolyDetProg := PolyDetProg.fst (PolyDetProg.tail remP)
  let yItem : PolyDetProg := PolyDetProg.comp fSafe (PolyDetProg.pair ctxP hItem)
  let step : PolyDetProg :=
    (PolyDetProg.cond (PolyDetProg.head remP)
      (PolyDetProg.pair (PolyDetProg.snd (PolyDetProg.tail remP))
        (PolyDetProg.append outP (PolyDetProg.cons true (PolyDetProg.pair yItem (.const [])))))
      stP).ofEq
      (fun u =>
        let st := fstWord (sndWord u); let ctx := sndWord (sndWord (sndWord u))
        match fstWord st with
        | true :: rest =>
          let y := (F.eval (pairWord ctx (fstWord rest))).getD []
          some (pairWord (sndWord rest) (sndWord st ++ encodeWordList [y]))
        | _ => some st)
      (fun u => by
        simp only [PolyDetProg.cond_eval, PolyDetProg.head_eval, PolyDetProg.pair_eval,
          PolyDetProg.append_eval, PolyDetProg.cons_eval, PolyDetProg.const_eval, yItem, fSafe,
          PolyDetProg.tryElse_eval, PolyDetProg.comp_eval, hItem, remP, outP, stP, ctxP,
          PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.tail_eval, PolyDetProg.id_eval,
          Option.map_some, Option.bind_some]
        cases h : fstWord (fstWord (sndWord u)) with
        | nil => rfl
        | cons b rest =>
          cases b with
          | false => rfl
          | true =>
            simp only [headWord, List.tail_cons, encodeWordList]
            cases F.eval (pairWord (sndWord (sndWord (sndWord u))) (fstWord rest)) <;> rfl)
  let cF := (F.c + 1) * (2 * 5 + 1) ^ max F.d 1 + (F.c + 1)
  let dF := max F.d 1
  let cOut := 4 * 1 * (2 * cF + 3) + 5
  let dOut := 1 + dF
  have hstep_inv : ∀ (iter wctx rem out : Word),
      ∃ rem' out', foldBitsEval step.eval iter wctx (pairWord rem out) = some (pairWord rem' out') ∧
        rem'.length ≤ rem.length ∧
        out'.length ≤ out.length + iter.length *
          (2 * polyBound (F.c + 1) (max F.d 1) (2 * (sndWord wctx).length + rem.length + 2) + 3) ∧
        (rem.length ≤ iter.length →
          out' = out ++ encodeWordList ((decodeWordList rem).map
            (fun h => (F.eval (pairWord (sndWord wctx) h)).getD []))) := by
    intro iter
    induction iter with
    | nil =>
      intro wctx rem out
      refine ⟨rem, out, rfl, le_rfl, by simp, fun h0 => ?_⟩
      cases rem with
      | nil => simp [decodeWordList, decodeWordListAux, encodeWordList]
      | cons _ _ => simp at h0
    | cons b rest ih =>
      intro wctx rem out
      simp only [foldBitsEval, step, PolyDetProg.ofEq_eval, fstWord_pairWord, sndWord_pairWord]
      cases hrem : rem with
      | nil =>
        obtain ⟨r', o', hfe, hrl, hol, heq⟩ := ih wctx [] out
        refine ⟨r', o', hfe, hrl, le_trans hol (Nat.add_le_add_left (Nat.mul_le_mul_right _
          (by simp)) _), fun _ => heq (Nat.zero_le _)⟩
      | cons b0 tail =>
        cases b0 with
        | false =>
          have hno : ∀ it c o, foldBitsEval step.eval it c (pairWord (false :: tail) o) =
              some (pairWord (false :: tail) o) := by
            intro it; induction it with
            | nil => intros; rfl
            | cons _ _ ih2 => intro c o; simpa [foldBitsEval, step] using ih2 c o
          refine ⟨false :: tail, out, hno _ _ _, le_rfl, Nat.le_add_right _ _, fun _ => ?_⟩
          simp [decodeWordList, decodeWordListAux, encodeWordList]
        | true =>
          let y := (F.eval (pairWord (sndWord wctx) (fstWord tail))).getD []
          have hyLen : y.length ≤ polyBound (F.c + 1) (max F.d 1)
              (2 * (sndWord wctx).length + (true :: tail).length + 2) := by
            dsimp only [y]
            cases hFy : F.eval (pairWord (sndWord wctx) (fstWord tail)) with
            | none => simp [Option.getD]
            | some w0 =>
              have h1 := F.output_len_poly _ w0 hFy
              have h2 := fstWord_length_le tail
              exact le_trans h1 (polyBound_mono_n _ _ (by simp [pairWord_length]; omega))
          obtain ⟨r', o', hfe, hrl, hol, heq⟩ := ih wctx (sndWord tail) (out ++ encodeWordList [y])
          have hsnd : (sndWord tail).length ≤ tail.length := sndWord_length_le tail
          have hmono : polyBound (F.c + 1) (max F.d 1)
              (2 * (sndWord wctx).length + (sndWord tail).length + 2) ≤
              polyBound (F.c + 1) (max F.d 1)
              (2 * (sndWord wctx).length + (true :: tail).length + 2) :=
            polyBound_mono_n _ _ (by simp; omega)
          refine ⟨r', o', hfe, by simp; omega, ?_, fun hlen => ?_⟩
          · have h1 : (encodeWordList [y]).length = 2 * y.length + 3 := by simp [encodeWordList]
            have hmul := Nat.mul_le_mul_left rest.length (show 2 * polyBound (F.c + 1) (max F.d 1)
                (2 * (sndWord wctx).length + (sndWord tail).length + 2) + 3 ≤
                2 * polyBound (F.c + 1) (max F.d 1)
                (2 * (sndWord wctx).length + (true :: tail).length + 2) + 3 by omega)
            have hstep : (rest.length + 1) * (2 * polyBound (F.c + 1) (max F.d 1)
                (2 * (sndWord wctx).length + (true :: tail).length + 2) + 3) =
                rest.length * (2 * polyBound (F.c + 1) (max F.d 1)
                (2 * (sndWord wctx).length + (true :: tail).length + 2) + 3) +
                (2 * polyBound (F.c + 1) (max F.d 1)
                (2 * (sndWord wctx).length + (true :: tail).length + 2) + 3) := by ring
            simp only [List.length_append, h1, List.length_cons] at hol hmul hstep hyLen ⊢; omega
          · rw [heq (by simp at hlen; omega), List.append_assoc]
            congr 1
            have hdec : decodeWordList (true :: tail) = fstWord tail :: decodeWordList (sndWord tail) := by
              unfold decodeWordList; simp only [List.length_cons, decodeWordListAux]
              congr 1; exact decodeWordListAux_eq_of_ge (sndWord tail) tail.length hsnd
            rw [hdec, List.map_cons, ← encodeWordList_append [y]]; rfl
  let body : PolyDetProg :=
    PolyDetProg.foldBits (PolyDetProg.pair (PolyDetProg.fst .id) (.const [])) step cOut dOut (by
      intro w pref suf acc₀ acc hinit hsplit hfe
      simp only [PolyDetProg.pair_eval, PolyDetProg.fst_eval, PolyDetProg.id_eval,
        PolyDetProg.const_eval, Option.map_some, Option.some.injEq] at hinit; subst hinit
      obtain ⟨r', o', hfe2, hrl, hol, _⟩ := hstep_inv pref (sndWord w) (fstWord (sndWord w)) []
      rw [hfe2] at hfe; cases hfe
      have hp : pref.length ≤ w.length := le_trans (by rw [hsplit]; simp) (fstWord_length_le w)
      have hctx : (sndWord w).length ≤ w.length := sndWord_length_le w
      have hsnd2 : (sndWord (sndWord w)).length ≤ w.length := le_trans (sndWord_length_le _) hctx
      have hf2 : (fstWord (sndWord w)).length ≤ w.length := le_trans (fstWord_length_le _) hctx
      have harg : 2 * (sndWord (sndWord w)).length + (fstWord (sndWord w)).length + 2 ≤
          polyBound 5 1 w.length := by unfold polyBound; simp only [pow_one]; omega
      have hFpoly : polyBound (F.c + 1) (max F.d 1)
          (2 * (sndWord (sndWord w)).length + (fstWord (sndWord w)).length + 2) ≤
          polyBound cF dF w.length :=
        le_trans (polyBound_mono_n _ _ harg) (by
          have := polyBound_comp_le (F.c + 1) (max F.d 1) 5 1 w.length
          simpa [cF, dF] using this)
      have hprod : pref.length * (2 * polyBound cF dF w.length + 3) ≤
          polyBound (4 * 1 * (2 * cF + 3)) (1 + dF) w.length := by
        have h1 : pref.length ≤ polyBound 1 1 w.length := by
          have hlin : w.length ≤ polyBound 1 1 w.length := by
            have := linear_le_polyBound 1 0 w.length; simpa using this
          omega
        have h2 : 2 * polyBound cF dF w.length + 3 ≤ polyBound (2 * cF + 3) dF w.length := by
          have hpow : 1 ≤ (w.length + 1) ^ dF := Nat.one_le_pow _ _ (Nat.succ_pos _)
          unfold polyBound
          have : (2 * cF + 3) * (w.length + 1) ^ dF =
              2 * (cF * (w.length + 1) ^ dF) + 3 * (w.length + 1) ^ dF := by ring
          omega
        exact le_trans (Nat.mul_le_mul h1 h2) (polyBound_mul_le 1 1 (2 * cF + 3) dF w.length)
      have hoBound : o'.length ≤ polyBound (4 * 1 * (2 * cF + 3)) (1 + dF) w.length := by
        have hmul := Nat.mul_le_mul_left pref.length (show 2 * polyBound (F.c + 1) (max F.d 1)
            (2 * (sndWord (sndWord w)).length + (fstWord (sndWord w)).length + 2) + 3 ≤
            2 * polyBound cF dF w.length + 3 by omega)
        simp only [List.length_nil, Nat.zero_add] at hol; omega
      simp only [pairWord_length]
      have hw : 2 * w.length + 2 ≤ polyBound 5 dOut w.length := by
        have h1 : 2 * w.length + 2 ≤ polyBound 4 1 w.length := by
          have := linear_le_polyBound 2 2 w.length; simpa using this
        exact le_trans h1 (polyBound_mono (by omega) (by omega) le_rfl)
      have htot : 2 * w.length + polyBound (4 * 1 * (2 * cF + 3)) (1 + dF) w.length + 2 ≤
          polyBound cOut dOut w.length := by
        unfold cOut dOut polyBound at hw ⊢
        have hdist : (4 * 1 * (2 * cF + 3) + 5) * (w.length + 1) ^ (1 + dF) =
            (4 * 1 * (2 * cF + 3)) * (w.length + 1) ^ (1 + dF) +
            5 * (w.length + 1) ^ (1 + dF) := by ring
        omega
      omega)
  (PolyDetProg.snd (PolyDetProg.comp body (PolyDetProg.pair (PolyDetProg.fst .id) .id))).ofEq
    (fun w => some (encodeWordList ((decodeWordList (fstWord w)).map
      (fun h => (F.eval (pairWord (sndWord w) h)).getD []))))
    (fun w => by
      simp only [PolyDetProg.snd_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.fst_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some, body,
        PolyDetProg.foldBits_eval, PolyDetProg.const_eval, sndWord_pairWord, fstWord_pairWord]
      obtain ⟨r', o', hfe, _, _, heq⟩ := hstep_inv (fstWord w) w (fstWord w) []
      rw [hfe]; simp only [Option.map_some, Option.some.injEq]
      have := heq le_rfl; simpa using this)

/-- Evaluation simp lemma for `PolyDetProg.mapEncodedList`. -/
@[simp] theorem PolyDetProg.mapEncodedList_eval (F : PolyDetProg) (w : Word) :
    (PolyDetProg.mapEncodedList F).eval w =
      some (encodeWordList ((decodeWordList (fstWord w)).map
        (fun h => (F.eval (pairWord (sndWord w) h)).getD []))) := rfl

/-- Polynomial-time generator producing `encodeWordList (allHistories (c * Nat.clog 2 (x.length + 2) + c))`. -/
def PolyDetProg.allHistoriesProg (c : ℕ) : PolyDetProg :=
  let prep0 : PolyDetProg :=
    PolyDetProg.comp (PolyDetProg.mapEncodedList (PolyDetProg.cons false (PolyDetProg.snd .id)))
      (PolyDetProg.pair (PolyDetProg.fst (PolyDetProg.snd .id)) (.const []))
  let prep1 : PolyDetProg :=
    PolyDetProg.comp (PolyDetProg.mapEncodedList (PolyDetProg.cons true (PolyDetProg.snd .id)))
      (PolyDetProg.pair (PolyDetProg.fst (PolyDetProg.snd .id)) (.const []))
  let step : PolyDetProg :=
    (PolyDetProg.cons true (PolyDetProg.pair (.const []) (PolyDetProg.append prep0 prep1))).ofEq
      (fun u =>
        let ws := decodeWordList (fstWord (sndWord u))
        some (encodeWordList ([] :: (ws.map (false :: ·) ++ ws.map (true :: ·)))))
      (fun u => by
        simp only [PolyDetProg.cons_eval, PolyDetProg.pair_eval, PolyDetProg.const_eval,
          PolyDetProg.append_eval, prep0, prep1, PolyDetProg.comp_eval,
          PolyDetProg.mapEncodedList_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some, Option.bind_some, fstWord_pairWord,
          sndWord_pairWord, Option.getD_some]
        rw [← encodeWordList_append]; rfl)
  let cCap := 4 * (2 ^ (2 * c) * 2 ^ c) * (4 * c + 5) + 4
  let dCap := c + 1
  let body : PolyDetProg :=
    PolyDetProg.guardedFoldBits (.const []) step cCap dCap (fun _ _ h => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at h; subst h; simp)
  have hfold : ∀ (iter ctx : Word) (j : ℕ),
      foldBitsEval step.eval iter ctx (encodeWordList (allHistories j)) =
        some (encodeWordList (allHistories (j + iter.length))) := by
    intro iter
    induction iter with
    | nil => intro ctx j; simp [foldBitsEval]
    | cons _ rest ih =>
      intro ctx j
      simp only [foldBitsEval, step, PolyDetProg.ofEq_eval, sndWord_pairWord, fstWord_pairWord,
        decodeWordList_encodeWordList, List.length_cons]
      have h1 : allHistories (j + 1) =
          [] :: ((allHistories j).map (false :: ·) ++ (allHistories j).map (true :: ·)) := rfl
      rw [← h1, ih ctx (j + 1), show j + 1 + rest.length = j + (rest.length + 1) by omega]
  have hlen_bound : ∀ (x : Word) (m : ℕ), m ≤ c * Nat.clog 2 (x.length + 2) + c →
      (encodeWordList (allHistories m)).length ≤ polyBound cCap dCap x.length := by
    intro x m hm
    have h1 := encodeWordList_length_le (allHistories m) m
      (fun h hh => le_of_lt ((mem_allHistories_iff m h).mp hh))
    have h2 : (allHistories m).length ≤ 2 ^ (c * Nat.clog 2 (x.length + 2) + c) :=
      le_trans (le_of_lt (allHistories_length_lt m)) (Nat.pow_le_pow_right (by omega) hm)
    have h3 : 2 ^ (c * Nat.clog 2 (x.length + 2) + c) ≤
        polyBound (2 ^ (2 * c) * 2 ^ c) c x.length := pow2_log_le_polyBound c x.length
    have hclog : Nat.clog 2 (x.length + 2) ≤ x.length + 2 := clog2_le_self _
    have h4 : 2 * m + 3 ≤ polyBound (4 * c + 5) 1 x.length := by
      have hlin : 2 * c * x.length + (6 * c + 3) ≤ polyBound (2 * c + (6 * c + 3)) 1 x.length :=
        linear_le_polyBound (2 * c) (6 * c + 3) x.length
      have hm2 : 2 * m + 3 ≤ 2 * (c * (x.length + 2) + c) + 3 := by
        have := Nat.mul_le_mul_left c hclog; omega
      have hpoly : 2 * (c * (x.length + 2) + c) + 3 ≤ polyBound (4 * c + 5) 1 x.length := by
        unfold polyBound; simp only [pow_one]; nlinarith
      omega
    have hmul : (allHistories m).length * (2 * m + 3) ≤
        polyBound (4 * (2 ^ (2 * c) * 2 ^ c) * (4 * c + 5)) (c + 1) x.length :=
      le_trans (Nat.mul_le_mul (le_trans h2 h3) h4)
        (polyBound_mul_le (2 ^ (2 * c) * 2 ^ c) c (4 * c + 5) 1 x.length)
    exact le_trans h1 (le_trans hmul (polyBound_mono (by omega) le_rfl le_rfl))
  (PolyDetProg.comp body (PolyDetProg.pair (PolyDetProg.logBoundUnary c) .id)).ofEq
    (fun x => some (encodeWordList (allHistories (c * Nat.clog 2 (x.length + 2) + c))))
    (fun x => by
      simp only [PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.logBoundUnary_eval,
        PolyDetProg.id_eval, Option.bind_some]
      rw [PolyDetProg.guardedFoldBits_eq (.const []) step cCap dCap _ _ x [] rfl]
      · have h0 : ([] : Word) = encodeWordList (allHistories 0) := rfl
        rw [h0, hfold]; simp
      · intro pref suf acc hsp hfe
        have h0 : ([] : Word) = encodeWordList (allHistories 0) := rfl
        rw [h0, hfold] at hfe; cases hfe
        have hple : pref.length ≤ c * Nat.clog 2 (x.length + 2) + c := by
          have := congrArg List.length hsp; simp at this; omega
        simpa using hlen_bound x pref.length hple)

/-- Evaluation simp lemma for `PolyDetProg.allHistoriesProg`. -/
@[simp] theorem PolyDetProg.allHistoriesProg_eval (c : ℕ) (x : Word) :
    (PolyDetProg.allHistoriesProg c).eval x =
      some (encodeWordList (allHistories (c * Nat.clog 2 (x.length + 2) + c))) := rfl

private def lookupHistStepFn (u : Word) : Word :=
  let st := fstWord (sndWord u); let target := fstWord (sndWord (sndWord u))
  let remH := fstWord (fstWord st); let remA := sndWord (fstWord st); let fnd := sndWord st
  match remH with
  | true :: rest =>
    let nf := if fstWord rest = target then headWord remA else fnd
    pairWord (pairWord (sndWord rest) remA.tail) nf
  | _ => st

/-- Lookup the oracle answer for history `target` inside a parallel `(histList, ansWord)` pair:
on `pairWord target (pairWord (encodeWordList hs) (hs.map g))`, returns `some [g target]` whenever
`target ∈ hs`. -/
def PolyDetProg.lookupHistAns : PolyDetProg :=
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let ctxP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd .id)
  let targetP : PolyDetProg := PolyDetProg.fst ctxP
  let remHP : PolyDetProg := PolyDetProg.fst (PolyDetProg.fst stP)
  let remAP : PolyDetProg := PolyDetProg.snd (PolyDetProg.fst stP)
  let foundP : PolyDetProg := PolyDetProg.snd stP
  let hHead : PolyDetProg := PolyDetProg.fst (PolyDetProg.tail remHP)
  let nextH : PolyDetProg := PolyDetProg.snd (PolyDetProg.tail remHP)
  let nextFound : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.eq hHead targetP) (PolyDetProg.head remAP) foundP
  let step : PolyDetProg :=
    (PolyDetProg.cond (PolyDetProg.head remHP)
      (PolyDetProg.pair (PolyDetProg.pair nextH (PolyDetProg.tail remAP)) nextFound) stP).ofEq
      (fun u => some (lookupHistStepFn u))
      (fun u => by
        simp only [PolyDetProg.cond_eval, PolyDetProg.head_eval, PolyDetProg.pair_eval,
          PolyDetProg.eq_eval, PolyDetProg.tail_eval, nextFound, nextH, hHead, remHP, remAP,
          foundP, targetP, stP, ctxP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some, lookupHistStepFn]
        cases fstWord (fstWord (fstWord (sndWord u))) with
        | nil => rfl
        | cons b rest =>
          cases b with
          | false => rfl
          | true =>
            by_cases heq : fstWord rest = fstWord (sndWord (sndWord u)) <;>
              simp [headWord, heq])
  let initP : PolyDetProg := PolyDetProg.pair (PolyDetProg.snd .id) (.const [false])
  let body : PolyDetProg :=
    PolyDetProg.guardedFoldBits initP step 6 1 (fun ctx acc₀ h => by
      simp only [initP, PolyDetProg.pair_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
        PolyDetProg.const_eval, Option.map_some, Option.some.injEq] at h
      subst h; have := sndWord_length_le ctx
      simp only [pairWord_length, List.length_singleton]
      unfold polyBound; simp only [pow_one]; omega)
  PolyDetProg.snd (PolyDetProg.comp body
    (PolyDetProg.pair (PolyDetProg.snd (PolyDetProg.snd .id)) .id))

/-- Exact lookup specification for `PolyDetProg.lookupHistAns` on parallel oracle answer vectors. -/
theorem lookupHistAns_eval (target : Word) (hs : List Word) (g : Word → Bool) (hmem : target ∈ hs) :
    PolyDetProg.lookupHistAns.eval (pairWord target (pairWord (encodeWordList hs) (hs.map g))) = some [g target] := by
  set w := pairWord target (pairWord (encodeWordList hs) (hs.map g))
  have hinv : ∀ (l : List Word) (iter fnd : Word), l.length = iter.length → fnd.length ≤ 1 →
      (target ∈ l ∨ fnd = [g target]) →
      ∃ remH remA, foldBitsEval (fun u => some (lookupHistStepFn u)) iter w
          (pairWord (pairWord (encodeWordList l) (l.map g)) fnd) =
          some (pairWord (pairWord remH remA) [g target]) := by
    intro l; induction l with
    | nil =>
      intro iter fnd hlen _ hor
      cases iter with
      | nil =>
        rcases hor with hm | hf
        · cases hm
        · exact ⟨[], [], by simp [foldBitsEval, encodeWordList, hf]⟩
      | cons _ _ => simp at hlen
    | cons h rest ih =>
      intro iter fnd hlen hfnd hor
      cases iter with
      | nil => simp at hlen
      | cons _ it =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [foldBitsEval, lookupHistStepFn, fstWord_pairWord, sndWord_pairWord,
          encodeWordList, List.map_cons, List.tail_cons, headWord, w]
        by_cases heq : h = target
        · subst heq; simp only [↓reduceIte]; exact ih it [g h] hlen (by simp) (Or.inr rfl)
        · simp only [heq, ↓reduceIte]
          refine ih it fnd hlen hfnd ?_
          rcases hor with hm | hf
          · rcases List.mem_cons.mp hm with rfl | hr
            · exact absurd rfl heq
            · exact Or.inl hr
          · exact Or.inr hf
  have hstay : ∀ (iter remH remA fnd acc : Word),
      remH.length ≤ (encodeWordList hs).length → remA.length ≤ (hs.map g).length → fnd.length ≤ 1 →
      foldBitsEval (fun u => some (lookupHistStepFn u)) iter w (pairWord (pairWord remH remA) fnd) = some acc →
      acc.length ≤ polyBound 6 1 w.length := by
    intro iter; induction iter with
    | nil =>
      intro remH remA fnd acc hH hA hf hfe
      simp only [foldBitsEval, Option.some.injEq] at hfe; subst hfe
      have hw : (encodeWordList hs).length + (hs.map g).length ≤ w.length := by
        dsimp only [w]; simp only [pairWord_length]; omega
      simp only [pairWord_length]; unfold polyBound; simp only [pow_one]; omega
    | cons _ it ih =>
      intro remH remA fnd acc hH hA hf hfe
      simp only [foldBitsEval, lookupHistStepFn, fstWord_pairWord, sndWord_pairWord, w] at hfe
      cases remH with
      | nil => exact ih [] remA fnd acc hH hA hf hfe
      | cons b0 rest =>
        cases b0 with
        | false => exact ih (false :: rest) remA fnd acc hH hA hf hfe
        | true =>
          have h1 : (sndWord rest).length ≤ (encodeWordList hs).length :=
            le_trans (sndWord_length_le rest) (by simp at hH; omega)
          have h2 : remA.tail.length ≤ (hs.map g).length := by
            cases remA with | nil => simp | cons _ _ => simp at hA ⊢; omega
          have h3 : (if fstWord rest = target then headWord remA else fnd).length ≤ 1 := by
            by_cases hc : fstWord rest = target
            · simp only [hc, ↓reduceIte]; cases remA <;> simp [headWord]
            · simp only [hc, ↓reduceIte]; exact hf
          exact ih (sndWord rest) remA.tail _ acc h1 h2 h3 hfe
  unfold PolyDetProg.lookupHistAns
  simp only [PolyDetProg.snd_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
    PolyDetProg.id_eval, Option.map_some, Option.bind_some]
  have hw2 : sndWord (sndWord w) = hs.map g := by simp [w]
  rw [hw2, PolyDetProg.guardedFoldBits_eq _ _ 6 1 _ (hs.map g) w
    (pairWord (pairWord (encodeWordList hs) (hs.map g)) [false]) (by simp [w])]
  · obtain ⟨remH, remA, hfe⟩ := hinv hs (hs.map g) [false] (by simp) (by simp) (Or.inl hmem)
    change Option.map sndWord (foldBitsEval (fun u => some (lookupHistStepFn u)) (hs.map g) w
      (pairWord (pairWord (encodeWordList hs) (hs.map g)) [false])) = some [g target]
    rw [hfe]; simp
  · intro pref _ acc _ hfe; exact hstay pref (encodeWordList hs) (hs.map g) [false] acc le_rfl le_rfl (by simp) hfe

/-- **Tree Parallelization (`PF^{A[O(log n)]} ⊆ PF_{||}^A`):**
every `O(log n)`-adaptive-query oracle transducer is simulated by a single parallel-query round
evaluating all `2^{O(log n)} = poly(n)` query-tree nodes simultaneously. -/
theorem inPFLogOracle_subset_inPFParOracle (A : Oracle) {f : MVFn} (hf : InPFLogOracle A f) :
    InPFParOracle A f := by
  rcases hf with ⟨M, c, hM⟩
  let qSafe : PolyDetProg := PolyDetProg.tryElse M.nextQuery (.const [])
  let qgenP : PolyDetProg :=
    PolyDetProg.comp (PolyDetProg.mapEncodedList qSafe) (PolyDetProg.pair (PolyDetProg.allHistoriesProg c) .id)
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let ctxP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd .id)
  let xP : PolyDetProg := PolyDetProg.fst ctxP; let ansP : PolyDetProg := PolyDetProg.snd ctxP
  let hsP : PolyDetProg := PolyDetProg.comp (PolyDetProg.allHistoriesProg c) xP
  let stopP : PolyDetProg := PolyDetProg.fst stP; let histP : PolyDetProg := PolyDetProg.snd stP
  let hasQ : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.comp (.const [true]) (PolyDetProg.comp M.nextQuery (PolyDetProg.pair xP histP)))
      (.const [false])
  let ansBit : PolyDetProg :=
    PolyDetProg.comp PolyDetProg.lookupHistAns (PolyDetProg.pair histP (PolyDetProg.pair hsP ansP))
  let replayStep : PolyDetProg :=
    PolyDetProg.cond stopP stP
      (PolyDetProg.cond hasQ (PolyDetProg.pair (.const [false]) (PolyDetProg.append histP ansBit))
        (PolyDetProg.pair (.const [true]) histP))
  let replayLoop : PolyDetProg :=
    PolyDetProg.guardedFoldBits (.const (pairWord [false] [])) replayStep (4 * c + 12) 1 (fun _ _ h => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at h; subst h
      simp only [pairWord_length, List.length_singleton, List.length_nil, polyBound, pow_one]; nlinarith)
  let postP : PolyDetProg :=
    PolyDetProg.comp M.finish (PolyDetProg.pair (PolyDetProg.fst .id)
      (PolyDetProg.snd (PolyDetProg.comp replayLoop
        (PolyDetProg.pair (PolyDetProg.comp (PolyDetProg.logBoundUnary c) (PolyDetProg.fst .id)) .id))))
  refine ⟨⟨qgenP, postP⟩, fun x y => ?_⟩
  rw [hM x y]
  set k := c * Nat.clog 2 (x.length + 2) + c; set hs := allHistories k
  set qOf : Word → Word := fun h => (M.nextQuery.eval (pairWord x h)).getD []; set ans := (hs.map qOf).map A
  have hqgen : qgenP.eval x = some (encodeWordList (hs.map qOf)) := by
    simp [qgenP, PolyDetProg.allHistoriesProg, qSafe, hs, qOf]
    congr 1; apply List.map_congr_left; intro h _; cases M.nextQuery.eval (pairWord x h) <;> rfl
  have hlenBound : ∀ h : Word, h.length ≤ k →
      (pairWord [false] h).length ≤ polyBound (4 * c + 12) 1 (pairWord x ans).length := fun h hh => by
    have hkl : k ≤ 2 * c * x.length + 3 * c := by
      have := Nat.mul_le_mul_left c (clog2_le_self (x.length + 2)); dsimp only [k]; nlinarith
    simp only [pairWord_length, List.length_singleton]; unfold polyBound; simp only [pow_one]; nlinarith
  have hreplay : ∀ (rem : ℕ) (hist : Word), hist.length + rem ≤ k →
      ∃ stFin, foldBitsEval replayStep.eval (unaryOfNat rem) (pairWord x ans) (pairWord [false] hist) = some stFin ∧
        M.finish.eval (pairWord x (sndWord stFin)) = runAdaptiveAux M A x hist rem ∧
        (∀ pref suf a, unaryOfNat rem = pref ++ suf →
          foldBitsEval replayStep.eval pref (pairWord x ans) (pairWord [false] hist) = some a →
          a.length ≤ polyBound (4 * c + 12) 1 (pairWord x ans).length) := by
    intro rem; induction rem with
    | zero =>
      intro hist hle
      refine ⟨pairWord [false] hist, rfl, by simp [runAdaptiveAux], fun pref _ a hsp hfe => ?_⟩
      cases pref with
      | nil => simp only [foldBitsEval, Option.some.injEq] at hfe; subst hfe; exact hlenBound hist (by omega)
      | cons _ _ => simp [unaryOfNat] at hsp
    | succ r ih =>
      intro hist hle
      have hmem : hist ∈ hs := (mem_allHistories_iff k hist).mpr (by omega)
      have hlook : PolyDetProg.lookupHistAns.eval (pairWord hist (pairWord (encodeWordList hs) ans)) =
          some [A (qOf hist)] := by simpa [ans, List.map_map] using lookupHistAns_eval hist hs (A ∘ qOf) hmem
      have hstep_eq : replayStep.eval (pairWord [true] (pairWord (pairWord [false] hist) (pairWord x ans))) =
          match M.nextQuery.eval (pairWord x hist) with
          | none => some (pairWord [true] hist) | some q => some (pairWord [false] (hist ++ [A q])) := by
        simp only [replayStep, PolyDetProg.cond_eval, hasQ, PolyDetProg.tryElse_eval, PolyDetProg.comp_eval,
          PolyDetProg.pair_eval, PolyDetProg.append_eval, PolyDetProg.const_eval, stopP, histP, xP, ansP, hsP,
          ansBit, stP, ctxP, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some,
          Option.bind_some, fstWord_pairWord, sndWord_pairWord, PolyDetProg.allHistoriesProg_eval]
        cases hnq : M.nextQuery.eval (pairWord x hist) with
        | none => rfl
        | some q =>
          have hq : qOf hist = q := by simp [qOf, hnq]
          have hlook' : PolyDetProg.lookupHistAns.eval
              (pairWord hist (pairWord (encodeWordList (allHistories (c * Nat.clog 2 (x.length + 2) + c))) ans)) =
              some [A q] := by rw [← hq]; exact hlook
          simp only [Option.bind_some, PolyDetProg.const_eval, hlook']
      have hbound_cur := hlenBound hist (by omega)
      cases hnq : M.nextQuery.eval (pairWord x hist) with
      | none =>
        have hstay_stopped : ∀ it,
            foldBitsEval replayStep.eval it (pairWord x ans) (pairWord [true] hist) = some (pairWord [true] hist) := by
          intro it; induction it with
          | nil => rfl
          | cons _ _ ihs =>
            simp only [foldBitsEval, replayStep, PolyDetProg.cond_eval, stopP, stP, PolyDetProg.fst_eval,
              PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, fstWord_pairWord, sndWord_pairWord]
            exact ihs
        refine ⟨pairWord [true] hist, ?_, by simp [runAdaptiveAux, hnq], fun pref _ a hsp hfe => ?_⟩
        · simp only [unaryOfNat, List.replicate_succ, foldBitsEval, hstep_eq, hnq]; exact hstay_stopped _
        · cases pref with
          | nil => simp [foldBitsEval] at hfe; subst hfe; exact hbound_cur
          | cons b pref' =>
            have hb : b = true := by
              have h0 := congrArg List.head? hsp; simp [unaryOfNat, List.replicate_succ] at h0; exact h0
            subst hb; simp only [foldBitsEval, hstep_eq, hnq, hstay_stopped, Option.some.injEq] at hfe
            subst hfe; simpa [pairWord_length] using hbound_cur
      | some q =>
        obtain ⟨stFin, hfeRec, hfinRec, hstayRec⟩ := ih (hist ++ [A q]) (by simp; omega)
        refine ⟨stFin, ?_, by simp [runAdaptiveAux, hnq, hfinRec], fun pref suf a hsp hfe => ?_⟩
        · simp only [unaryOfNat, List.replicate_succ, foldBitsEval, hstep_eq, hnq]; exact hfeRec
        · cases pref with
          | nil => simp [foldBitsEval] at hfe; subst hfe; exact hbound_cur
          | cons b pref' =>
            have hb : b = true := by
              have h0 := congrArg List.head? hsp; simp [unaryOfNat, List.replicate_succ] at h0; exact h0
            subst hb
            have hsp' : unaryOfNat r = pref' ++ suf := by simp [unaryOfNat, List.replicate_succ] at hsp; exact hsp
            simp only [foldBitsEval, hstep_eq, hnq] at hfe; exact hstayRec pref' suf a hsp' hfe
  unfold ParOracleFnProg.run OracleFnProg.run; rw [hqgen]; simp only [decodeWordList_encodeWordList]
  obtain ⟨stFin, hfe, hfin, hstay⟩ := hreplay k [] (by simp)
  have hloopEval : replayLoop.eval (pairWord (unaryOfNat k) (pairWord x ans)) = some stFin := by
    rw [PolyDetProg.guardedFoldBits_eq (.const (pairWord [false] [])) replayStep (4 * c + 12) 1
      _ (unaryOfNat k) (pairWord x ans) (pairWord [false] []) rfl hstay]; exact hfe
  simp only [postP, PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
    PolyDetProg.id_eval, PolyDetProg.logBoundUnary_eval, Option.map_some, Option.bind_some, fstWord_pairWord]
  rw [hloopEval]; simp only [Option.map_some, Option.bind_some, hfin]

/-- `PF^{NP[O(log n)]} ⊆ PF_{||}^{NP}`. -/
theorem inPFLogNP_subset_inPFParNP {f : MVFn} (hf : InPFLogNP f) : InPFParNP f := by
  rcases hf with ⟨A, L, hL, hA, hLog⟩
  exact ⟨A, L, hL, hA, inPFLogOracle_subset_inPFParOracle A hLog⟩

/-- **Complete Unconditional Selman (1994) Inclusion and Refinement Lattice:**
unites all unconditional inclusions and refinements established in this core module. -/
theorem selman94_unconditional_lattice :
    (∀ f, InPFt f → InPF f) ∧
    (∀ f, InPF f → InNPSV f) ∧
    (∀ f, InNPSV f → InNPMV f) ∧
    (∀ f, InPFt f → InNPSVt f) ∧
    (∀ f, InNPSVt f → InNPMVt f) ∧
    (∀ f, InPFt f → InPFLogNP f) ∧
    (∀ f, InPFLogNP f → InPFParNP f) ∧
    (∀ f, InPFParNP f → InPFNP f) ∧
    RefinesClass InNPMV InPFNP ∧
    RefinesClass InNPMVt InPFtNP ∧
    (∀ f, InNPSVt f → InPFtNP f) :=
  ⟨fun _ => inPFt_subset_inPF, fun _ => inPF_subset_inNPSV, fun _ => inNPSV_subset_inNPMV,
   fun _ => inPFt_subset_inNPSVt, fun _ => inNPSVt_subset_inNPMVt, fun _ => inPFt_subset_inPFLogNP,
   fun _ => inPFLogNP_subset_inPFParNP, fun _ => inPFParNP_subset_inPFNP,
   selman94_npmv_refines_pfnp, selman94_npmvt_refines_pftnp, fun _ => selman94_npsvt_subset_pfnp⟩

end PNP.Selman94MultivaluedFnClassesCore
