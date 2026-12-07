/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Order.Monotone.Defs
import PNP.HeytingFPBinaryBridge
import PNP.ConstructiveKarpLipton

/-!
# Instance Compression, `OR`-Distillation, and Kernelization (Fortnow–Santhanam 2011, Part 1)

Fortnow and Santhanam, *Infeasibility of instance compression and succinct PCPs for NP*,
J. Comput. System Sci. 77(1):91–106, 2011 (preliminary version STOC 2008), prove that a
polynomial-time `OR`-distillation of a language `L` into an arbitrary target set `B` forces
`L ∈ coNP/poly`. This module fixes the definitions that the rest of the development uses.

## Encoding of tuples

A tuple `(z₁, …, z_t)` of `t ≥ 1` instances that all have the same length `n` is written as one
binary word `tupleWord n [z₁, …, z_t] = 1ⁿ 0 z₁ z₂ ⋯ z_t`. The unary header records the block
length, so the encoding is decodable (`decodeBlocks`) and different block lengths never collide.

## Main definitions

* `IsORCompressor L B f bound`: on every block tuple, `|f(tuple)| ≤ bound n t` and
  `f(tuple) ∈ B ↔ ∃ i, zᵢ ∈ L`. The target `B : Word → Prop` is arbitrary (it need not be
  decidable).
* `IsORDistillation L B f p`: the special case in which the bound `p n` does not depend on `t`.
* `IsANDCompressor` / `IsANDDistillation`: the dual notions (`f(tuple) ∈ B ↔ ∀ i, zᵢ ∈ L`), with
  the exact duality `isANDCompressor_iff_neg`.
* `IsRandORDistillation`: a bounded-error randomized variant with an explicit random string.
* `HasPolyORDistillation L`: there is a `BinaryMachine` polynomial-time computable `OR`-distillation
  of `L` with polynomial output length `c · (n + 1)^k`.
* Parameterized problems `(L, κ)`: `IsCompression` (Harnik–Naor instance compression, also
  available as `IsInstanceCompression`), `IsKernelization`, and the Bodlaender–Downey–Fellows–
  Hermelin `OR`-composition `IsORComposition`.

## Main results

* `orComposition_compression_isORDistillation` and `hasPolyORDistillation_of_composition`: an
  `OR`-composition followed by a polynomial compression is an `OR`-distillation (the reduction of
  Bodlaender, Downey, Fellows, and Hermelin, 2009, which Fortnow–Santhanam combine with their
  main theorem to rule out polynomial kernels).
* Non-vacuity: every language has a *non-uniform*, output-length-1 `OR`-distillation
  (`orDecide_isORDistillation`), so the complexity requirement on `f` is what makes the notion
  meaningful; the identity is an `OR`-compressor of length `n + 1 + t · n`
  (`id_isORCompressor`); constant languages have polynomial-time `OR`-distillations.
-/

namespace PNP.FS11InstanceCompressionCore

open PNP.HeytingFPBinaryBridge (BMPolyTimeFn bmPolyTimeFn_comp bmPolyTimeFn_const)

/-- Binary words (`List Bool`), definitionally equal to the word type of the other modules. -/
abbrev Word := List Bool

/-! ## Section 1: Block tuples and their encoding -/

/-- Unary block-length header `1ⁿ 0`. -/
def header (n : ℕ) : Word := List.replicate n true ++ [false]

/-- Encoding `1ⁿ 0 z₁ ⋯ z_t` of a list of instances, all of which are meant to have length `n`. -/
def tupleWord (n : ℕ) (zs : List Word) : Word := header n ++ zs.flatten

/-- A block tuple of block length `n`: a nonempty list of words that all have length `n`. -/
def BlockTuple (n : ℕ) (zs : List Word) : Prop := zs ≠ [] ∧ ∀ z ∈ zs, z.length = n

/-- The header `1ⁿ 0` has length `n + 1`. -/
@[simp] theorem header_length (n : ℕ) : (header n).length = n + 1 := by
  simp [header]

/-- The flattening of a list of length-`n` words has length `(number of words) · n`. -/
theorem flatten_length_of_block {n : ℕ} :
    ∀ zs : List Word, (∀ z ∈ zs, z.length = n) → zs.flatten.length = zs.length * n
  | [], _ => by simp
  | z :: zs, h => by
      have hz : z.length = n := h z (by simp)
      have ih := flatten_length_of_block zs fun y hy => h y (by simp [hy])
      simp only [List.flatten_cons, List.length_append, hz, ih, List.length_cons]
      rw [Nat.succ_mul]
      omega

/-- Exact length of the encoding of a block tuple: `n + 1 + t · n`. -/
theorem tupleWord_length {n : ℕ} {zs : List Word} (h : BlockTuple n zs) :
    (tupleWord n zs).length = n + 1 + zs.length * n := by
  simp [tupleWord, flatten_length_of_block zs h.2]

/-- Split a word into the number of leading `true` bits and the remainder after the first
`false` (the inverse of the header). -/
def splitHeader : Word → ℕ × Word
  | [] => (0, [])
  | false :: w => (0, w)
  | true :: w => ((splitHeader w).1 + 1, (splitHeader w).2)

/-- `splitHeader` inverts the header: `splitHeader (1ⁿ 0 w) = (n, w)`. -/
theorem splitHeader_header_append (n : ℕ) (w : Word) : splitHeader (header n ++ w) = (n, w) := by
  induction n with
  | zero => simp [header, splitHeader]
  | succ n ih =>
      have h : header (n + 1) ++ w = true :: (header n ++ w) := by
        simp [header, List.replicate_succ]
      rw [h, splitHeader, ih]

/-- Cut a word into `j` consecutive chunks of length `n` (the last chunks may be short or empty
if the word is too short). -/
def chunks (n : ℕ) : ℕ → Word → List Word
  | 0, _ => []
  | j + 1, w => w.take n :: chunks n j (w.drop n)

/-- Chunking the flattening of a list of length-`n` words recovers the list. -/
theorem chunks_flatten {n : ℕ} :
    ∀ zs : List Word, (∀ z ∈ zs, z.length = n) → chunks n zs.length zs.flatten = zs
  | [], _ => rfl
  | z :: zs, h => by
      have hz : z.length = n := h z (by simp)
      have ih := chunks_flatten zs fun y hy => h y (by simp [hy])
      simp only [List.length_cons, chunks, List.flatten_cons]
      rw [← hz, List.take_left, List.drop_left, hz, ih]

/-- A word of length `j · n` is the flattening of its `j` chunks, all of which have length `n`. -/
theorem chunks_spec {n : ℕ} :
    ∀ (j : ℕ) (w : Word), w.length = j * n →
      (chunks n j w).length = j ∧ (∀ z ∈ chunks n j w, z.length = n) ∧ (chunks n j w).flatten = w
  | 0, w, h => by
      have hw : w = [] := List.length_eq_zero_iff.mp (by simpa using h)
      subst hw
      simp [chunks]
  | j + 1, w, h => by
      have hd : (w.drop n).length = j * n := by
        rw [List.length_drop, h, Nat.succ_mul]
        omega
      obtain ⟨h1, h2, h3⟩ := chunks_spec j (w.drop n) hd
      refine ⟨by simp [chunks, h1], ?_, ?_⟩
      · intro z hz
        simp only [chunks, List.mem_cons] at hz
        rcases hz with rfl | hz
        · rw [List.length_take, h, Nat.succ_mul]
          omega
        · exact h2 z hz
      · simp [chunks, List.flatten_cons, h3, List.take_append_drop]

/-- Decode a word into its list of blocks: read the header `1ⁿ 0`, then cut the rest into chunks
of length `n` (for `n = 0` the single block `[]` is returned). -/
def decodeBlocks (e : Word) : List Word :=
  if (splitHeader e).1 = 0 then [[]]
  else chunks (splitHeader e).1 ((splitHeader e).2.length / (splitHeader e).1) (splitHeader e).2

/-- On a block tuple, decoding preserves every existential block property `∃ z, P z`. -/
theorem exists_mem_decodeBlocks_tupleWord (P : Word → Prop) {n : ℕ} {zs : List Word}
    (h : BlockTuple n zs) :
    (∃ z ∈ decodeBlocks (tupleWord n zs), P z) ↔ ∃ z ∈ zs, P z := by
  unfold decodeBlocks tupleWord
  rw [splitHeader_header_append]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, List.mem_singleton, exists_eq_left]
    constructor
    · intro hP
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil zs h.1
      have hz0 : z = [] := List.length_eq_zero_iff.mp (h.2 z hz)
      exact ⟨z, hz, hz0 ▸ hP⟩
    · rintro ⟨z, hz, hP⟩
      have hz0 : z = [] := List.length_eq_zero_iff.mp (h.2 z hz)
      exact hz0 ▸ hP
  · simp only [hn, ↓reduceIte]
    rw [flatten_length_of_block zs h.2, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn),
      chunks_flatten zs h.2]

/-- Splitting a block tuple at a member `x` yields the witness data used by the `coNP/poly`
verifier: `tupleWord n zs = header n ++ (pre ++ (x ++ suf))` with `|pre| = |s| · n` and
`|suf| = |r| · n`. -/
theorem tupleWord_split_of_mem {n : ℕ} {zs : List Word} (h : ∀ z ∈ zs, z.length = n) {x : Word}
    (hx : x ∈ zs) :
    ∃ s r : List Word, zs = s ++ x :: r ∧ s.flatten.length = s.length * n ∧
      r.flatten.length = r.length * n ∧
      tupleWord n zs = header n ++ (s.flatten ++ (x ++ r.flatten)) := by
  obtain ⟨s, r, rfl⟩ := List.append_of_mem hx
  refine ⟨s, r, rfl, flatten_length_of_block s fun z hz => h z (by simp [hz]),
    flatten_length_of_block r fun z hz => h z (by simp [hz]), ?_⟩
  simp [tupleWord, List.flatten_append, List.flatten_cons]

/-- Conversely, any `pre`/`suf` of lengths `j · n` and `i · n` around a length-`n` word `x`
assemble into the encoding of a block tuple that contains `x`. -/
theorem exists_blockTuple_of_split {n : ℕ} {x pre suf : Word} {j i : ℕ} (hx : x.length = n)
    (hpre : pre.length = j * n) (hsuf : suf.length = i * n) :
    ∃ zs : List Word, BlockTuple n zs ∧ x ∈ zs ∧ zs.length = j + 1 + i ∧
      header n ++ (pre ++ (x ++ suf)) = tupleWord n zs := by
  obtain ⟨a1, a2, a3⟩ := chunks_spec j pre hpre
  obtain ⟨b1, b2, b3⟩ := chunks_spec i suf hsuf
  refine ⟨chunks n j pre ++ x :: chunks n i suf, ⟨by simp, ?_⟩, by simp, by simp [a1, b1]; omega, ?_⟩
  · intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | hz
    · exact a2 z hz
    · exact hx
    · exact b2 z hz
  · simp [tupleWord, List.flatten_append, List.flatten_cons, a3, b3]

/-! ## Section 2: `OR`- and `AND`-compressors and distillations -/

/-- `f` is an `OR`-compressor of `L` into the (arbitrary) target set `B` with size bound
`bound n t`: on every block tuple of `t` instances of length `n`, the output has length at most
`bound n t`, and it lies in `B` exactly when at least one instance lies in `L`. -/
def IsORCompressor (L : Word → Bool) (B : Word → Prop) (f : Word → Word)
    (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (zs : List Word), BlockTuple n zs →
    (f (tupleWord n zs)).length ≤ bound n zs.length ∧
      (B (f (tupleWord n zs)) ↔ ∃ z ∈ zs, L z = true)

/-- `f` is an `OR`-distillation of `L` into `B` with output length `p n`: an `OR`-compressor whose
size bound depends only on the instance length `n`, not on the number `t` of instances. -/
def IsORDistillation (L : Word → Bool) (B : Word → Prop) (f : Word → Word) (p : ℕ → ℕ) : Prop :=
  IsORCompressor L B f (fun n _ => p n)

/-- `f` is an `AND`-compressor of `L` into `B`: the output lies in `B` exactly when every
instance lies in `L`. -/
def IsANDCompressor (L : Word → Bool) (B : Word → Prop) (f : Word → Word)
    (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (zs : List Word), BlockTuple n zs →
    (f (tupleWord n zs)).length ≤ bound n zs.length ∧
      (B (f (tupleWord n zs)) ↔ ∀ z ∈ zs, L z = true)

/-- `AND`-distillation: an `AND`-compressor whose size bound does not depend on `t`. -/
def IsANDDistillation (L : Word → Bool) (B : Word → Prop) (f : Word → Word) (p : ℕ → ℕ) : Prop :=
  IsANDCompressor L B f (fun n _ => p n)

/-- The polynomial `c · (n + 1)^k` used for all polynomial bounds in this development. -/
def polyBound (c k : ℕ) (n : ℕ) : ℕ := c * (n + 1) ^ k

/-- `L` has a polynomial-time `OR`-distillation of polynomial output length into some target
set `B` (which may be arbitrary, even undecidable). -/
def HasPolyORDistillation (L : Word → Bool) : Prop :=
  ∃ (B : Word → Prop) (f : Word → Word) (c k : ℕ),
    BMPolyTimeFn f ∧ IsORDistillation L B f (polyBound c k)

/-- `L` has a polynomial-time `AND`-distillation of polynomial output length. -/
def HasPolyANDDistillation (L : Word → Bool) : Prop :=
  ∃ (B : Word → Prop) (f : Word → Word) (c k : ℕ),
    BMPolyTimeFn f ∧ IsANDDistillation L B f (polyBound c k)

/-- Weakening the size bound of an `OR`-compressor. -/
theorem IsORCompressor.mono {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {b b' : ℕ → ℕ → ℕ} (h : IsORCompressor L B f b) (hb : ∀ n t, b n t ≤ b' n t) :
    IsORCompressor L B f b' := fun n zs hz =>
  ⟨(h n zs hz).1.trans (hb n zs.length), (h n zs hz).2⟩

/-- Weakening the output-length bound of an `OR`-distillation. -/
theorem IsORDistillation.mono {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {p p' : ℕ → ℕ} (h : IsORDistillation L B f p) (hp : ∀ n, p n ≤ p' n) :
    IsORDistillation L B f p' :=
  IsORCompressor.mono h fun n _ => hp n

/-- An `OR`-distillation is in particular an `OR`-compressor with the same bound. -/
theorem IsORDistillation.isORCompressor {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {p : ℕ → ℕ} (h : IsORDistillation L B f p) : IsORCompressor L B f (fun n _ => p n) := h

/-- Membership in the target of an `OR`-distillation, at a block tuple. -/
theorem IsORDistillation.mem_iff {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {p : ℕ → ℕ} (h : IsORDistillation L B f p) {n : ℕ} {zs : List Word} (hz : BlockTuple n zs) :
    B (f (tupleWord n zs)) ↔ ∃ z ∈ zs, L z = true :=
  (h n zs hz).2

/-- Output-length bound of an `OR`-distillation, at a block tuple. -/
theorem IsORDistillation.length_le {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {p : ℕ → ℕ} (h : IsORDistillation L B f p) {n : ℕ} {zs : List Word} (hz : BlockTuple n zs) :
    (f (tupleWord n zs)).length ≤ p n :=
  (h n zs hz).1

/-- **`AND`/`OR` duality.** An `AND`-compressor of `L` into `B` is exactly an `OR`-compressor of
the complement of `L` into the complement of `B`. -/
theorem isANDCompressor_iff_neg (L : Word → Bool) (B : Word → Prop) (f : Word → Word)
    (bound : ℕ → ℕ → ℕ) :
    IsANDCompressor L B f bound ↔ IsORCompressor (fun x => !L x) (fun y => ¬B y) f bound := by
  constructor
  · intro h n zs hz
    refine ⟨(h n zs hz).1, ?_⟩
    show ¬B (f (tupleWord n zs)) ↔ ∃ z ∈ zs, (!L z) = true
    rw [(h n zs hz).2]
    simp
  · intro h n zs hz
    refine ⟨(h n zs hz).1, ?_⟩
    have h2 := (h n zs hz).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h2
    constructor
    · intro hB z hzm
      by_contra hL
      exact (h2.mpr ⟨z, hzm, by simpa using hL⟩) hB
    · intro hall
      by_contra hB
      obtain ⟨z, hzm, hzf⟩ := h2.mp hB
      have := hall z hzm
      simp [hzf] at this

/-- `AND`-distillation of `L` is `OR`-distillation of the complement. -/
theorem isANDDistillation_iff_neg (L : Word → Bool) (B : Word → Prop) (f : Word → Word)
    (p : ℕ → ℕ) :
    IsANDDistillation L B f p ↔ IsORDistillation (fun x => !L x) (fun y => ¬B y) f p :=
  isANDCompressor_iff_neg L B f _

/-- A polynomial-time `AND`-distillation of `L` is a polynomial-time `OR`-distillation of its
complement. -/
theorem hasPolyANDDistillation_iff_neg (L : Word → Bool) :
    HasPolyANDDistillation L ↔ HasPolyORDistillation (fun x => !L x) := by
  constructor
  · rintro ⟨B, f, c, k, hf, hd⟩
    exact ⟨fun y => ¬B y, f, c, k, hf, (isANDDistillation_iff_neg L B f _).mp hd⟩
  · rintro ⟨B, f, c, k, hf, hd⟩
    refine ⟨fun y => ¬B y, f, c, k, hf, (isANDDistillation_iff_neg L _ f _).mpr ?_⟩
    intro n zs hz
    refine ⟨(hd n zs hz).1, ?_⟩
    simpa using (hd n zs hz).2

/-! ## Section 3: Polynomial bounds -/

/-- `polyBound c k` is monotone. -/
theorem polyBound_mono (c k : ℕ) : Monotone (polyBound c k) := by
  intro a b hab
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)

/-- Composition of polynomial bounds stays polynomial:
`c · (d · (n + 1)^b + 1)^a ≤ (c · (d + 1)^a) · (n + 1)^(a · b)`. -/
theorem polyBound_comp_le (c a d b n : ℕ) :
    polyBound c a (polyBound d b n) ≤ polyBound (c * (d + 1) ^ a) (a * b) n := by
  unfold polyBound
  have hpos : 1 ≤ (n + 1) ^ b := Nat.one_le_pow _ _ (by omega)
  have h1 : d * (n + 1) ^ b + 1 ≤ (d + 1) * (n + 1) ^ b := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (d * (n + 1) ^ b + 1) ^ a ≤ ((d + 1) * (n + 1) ^ b) ^ a := Nat.pow_le_pow_left h1 a
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b a] at h2
  calc c * (d * (n + 1) ^ b + 1) ^ a ≤ c * ((d + 1) ^ a * (n + 1) ^ (a * b)) :=
        Nat.mul_le_mul_left c h2
    _ = c * (d + 1) ^ a * (n + 1) ^ (a * b) := by rw [Nat.mul_assoc]

/-- Every word of length at most `polyBound c k n` is also bounded by `polyBound (c + 1) k n`. -/
theorem polyBound_le_succ (c k n : ℕ) : polyBound c k n ≤ polyBound (c + 1) k n :=
  Nat.mul_le_mul_right _ (Nat.le_succ c)

/-! ## Section 4: Non-vacuity -/

/-- The identity map is an `OR`-compressor of any language `L` into the "some decoded block is in
`L`" set, with the trivial size bound `n + 1 + t · n` (which grows with `t`). -/
theorem id_isORCompressor (L : Word → Bool) :
    IsORCompressor L (fun e => ∃ z ∈ decodeBlocks e, L z = true) (fun e => e)
      (fun n t => n + 1 + t * n) := by
  intro n zs hz
  exact ⟨(tupleWord_length hz).le, exists_mem_decodeBlocks_tupleWord _ hz⟩

/-- The (generally non-uniform) map that decodes the blocks and outputs the single bit
"some block lies in `L`". -/
def orDecide (L : Word → Bool) (e : Word) : Word := [(decodeBlocks e).any L]

/-- **Information-theoretic triviality.** Every language has an `OR`-distillation of output
length `1` into the set `{[true]}`; the decision procedure is uncomputable in general. Hence the
complexity requirement on the distillation map is essential for the Fortnow–Santhanam theorem. -/
theorem orDecide_isORDistillation (L : Word → Bool) :
    IsORDistillation L (fun y => y = [true]) (orDecide L) (fun _ => 1) := by
  intro n zs hz
  refine ⟨by simp [orDecide], ?_⟩
  simp only [orDecide, List.cons.injEq, and_true, List.any_eq_true]
  exact exists_mem_decodeBlocks_tupleWord _ hz

/-- Every language has a (possibly uncomputable) `OR`-distillation of constant output length. -/
theorem exists_orDistillation_const (L : Word → Bool) :
    ∃ (B : Word → Prop) (f : Word → Word), IsORDistillation L B f (polyBound 1 0) :=
  ⟨_, _, (orDecide_isORDistillation L).mono fun n => by simp [polyBound]⟩

/-- The empty language has a polynomial-time `OR`-distillation (the constant map into `∅`). -/
theorem hasPolyORDistillation_false : HasPolyORDistillation (fun _ => false) := by
  refine ⟨fun _ => False, fun _ => [], 0, 0, bmPolyTimeFn_const [], ?_⟩
  intro n zs _
  simp

/-- The full language has a polynomial-time `OR`-distillation (the constant map into `Word`). -/
theorem hasPolyORDistillation_true : HasPolyORDistillation (fun _ => true) := by
  refine ⟨fun _ => True, fun _ => [], 0, 0, bmPolyTimeFn_const [], ?_⟩
  intro n zs hz
  obtain ⟨z, hzm⟩ := List.exists_mem_of_ne_nil zs hz.1
  refine ⟨by simp, ?_⟩
  simp only [true_iff]
  exact ⟨z, hzm, trivial⟩

/-- Every language has a (possibly uncomputable) `AND`-distillation of output length `1`. -/
theorem exists_andDistillation_const (L : Word → Bool) :
    ∃ (B : Word → Prop) (f : Word → Word), IsANDDistillation L B f (fun _ => 1) := by
  refine ⟨fun y => ¬y = [true], orDecide (fun x => !L x), ?_⟩
  rw [isANDDistillation_iff_neg]
  intro n zs hz
  refine ⟨(orDecide_isORDistillation _ n zs hz).1, ?_⟩
  simpa using (orDecide_isORDistillation (fun x => !L x) n zs hz).2

/-! ## Section 5: Bounded-error randomized `OR`-distillation -/

open Classical in
/-- Bounded-error randomized `OR`-distillation: `f ρ` is evaluated on a random string `ρ` of length
`r n`; on every block tuple, all outputs have length at most `p n`, and at least two thirds of the
`2^(r n)` random strings give a correct answer (`f ρ (tuple) ∈ B ↔ ∃ i, zᵢ ∈ L`). -/
def IsRandORDistillation (L : Word → Bool) (B : Word → Prop) (f : Word → Word → Word)
    (p r : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (zs : List Word), BlockTuple n zs →
    (∀ ρ : Word, ρ.length = r n → (f ρ (tupleWord n zs)).length ≤ p n) ∧
      2 * 2 ^ r n ≤ 3 * ((ConstructiveKarpLipton.wordsOfLen (r n)).filter
        (fun ρ => decide (B (f ρ (tupleWord n zs)) ↔ ∃ z ∈ zs, L z = true))).length

open Classical in
/-- A deterministic `OR`-distillation is a randomized one that uses no random bits. -/
theorem IsORDistillation.isRandORDistillation {L : Word → Bool} {B : Word → Prop}
    {f : Word → Word} {p : ℕ → ℕ} (h : IsORDistillation L B f p) :
    IsRandORDistillation L B (fun _ => f) p (fun _ => 0) := by
  intro n zs hz
  refine ⟨fun _ _ => h.length_le hz, ?_⟩
  have hp : (B (f (tupleWord n zs)) ↔ ∃ z ∈ zs, L z = true) := h.mem_iff hz
  simp [ConstructiveKarpLipton.wordsOfLen, hp]

/-! ## Section 6: Parameterized problems, compression, kernels, and `OR`-composition -/

/-- The parameter `κ` is bounded by the instance length (as for a parameter written in unary,
or the number of variables of a formula). -/
def LengthBoundedParam (κ : Word → ℕ) : Prop := ∀ x, κ x ≤ x.length

/-- Polynomial compression of the parameterized problem `(L, κ)` into `B`: `|C x| ≤ p (κ x)` and
`C x ∈ B ↔ x ∈ L`. -/
def IsCompression (L : Word → Bool) (κ : Word → ℕ) (B : Word → Prop) (C : Word → Word)
    (p : ℕ → ℕ) : Prop :=
  ∀ x, (C x).length ≤ p (κ x) ∧ (B (C x) ↔ L x = true)

/-- Harnik–Naor instance compression: a compression with respect to a parameter `κ` (usually the
witness length). It is the same notion as `IsCompression`. -/
abbrev IsInstanceCompression (L : Word → Bool) (κ : Word → ℕ) (B : Word → Prop)
    (C : Word → Word) (p : ℕ → ℕ) : Prop :=
  IsCompression L κ B C p

/-- Kernelization of `(L, κ)` of size `p`: the output is again an instance of `L`, both its length
and its parameter are bounded by `p (κ x)`, and membership is preserved. -/
def IsKernelization (L : Word → Bool) (κ : Word → ℕ) (K : Word → Word) (p : ℕ → ℕ) : Prop :=
  ∀ x, (K x).length ≤ p (κ x) ∧ κ (K x) ≤ p (κ x) ∧ L (K x) = L x

/-- Bodlaender–Downey–Fellows–Hermelin `OR`-composition of `(L, κ)` with parameter blow-up `q`:
a tuple of instances with parameters at most `k` is mapped to one instance of `L` with parameter at
most `q k` that is a yes-instance exactly when some input instance is. -/
def IsORComposition (L : Word → Bool) (κ : Word → ℕ) (g : Word → Word) (q : ℕ → ℕ) : Prop :=
  ∀ (n k : ℕ) (zs : List Word), BlockTuple n zs → (∀ z ∈ zs, κ z ≤ k) →
    κ (g (tupleWord n zs)) ≤ q k ∧ (L (g (tupleWord n zs)) = true ↔ ∃ z ∈ zs, L z = true)

/-- A kernelization is a compression into `L` itself. -/
theorem IsKernelization.isCompression {L : Word → Bool} {κ : Word → ℕ} {K : Word → Word}
    {p : ℕ → ℕ} (h : IsKernelization L κ K p) : IsCompression L κ (fun y => L y = true) K p :=
  fun x => ⟨(h x).1, by show L (K x) = true ↔ L x = true; rw [(h x).2.2]⟩

/-- Weakening the size bound of a compression. -/
theorem IsCompression.mono {L : Word → Bool} {κ : Word → ℕ} {B : Word → Prop} {C : Word → Word}
    {p p' : ℕ → ℕ} (h : IsCompression L κ B C p) (hp : ∀ k, p k ≤ p' k) :
    IsCompression L κ B C p' :=
  fun x => ⟨(h x).1.trans (hp _), (h x).2⟩

/-- The identity is a kernelization when the parameter is the instance length itself. -/
theorem id_isKernelization_length (L : Word → Bool) :
    IsKernelization L (fun x => x.length) (fun x => x) (polyBound 1 1) := by
  intro x
  simp [polyBound]

/-- **Bodlaender–Downey–Fellows–Hermelin (2009).** An `OR`-composition `g` followed by a
compression `C` with monotone size bound `p` is an `OR`-distillation of `L` into `B` with output
length `p (q n)`. -/
theorem orComposition_compression_isORDistillation {L : Word → Bool} {κ : Word → ℕ}
    {B : Word → Prop} {g C : Word → Word} {q p : ℕ → ℕ} (hκ : LengthBoundedParam κ)
    (hg : IsORComposition L κ g q) (hC : IsCompression L κ B C p) (hp : Monotone p) :
    IsORDistillation L B (fun e => C (g e)) (fun n => p (q n)) := by
  intro n zs hz
  have hk : ∀ z ∈ zs, κ z ≤ n := fun z hzm => (hκ z).trans (hz.2 z hzm).le
  obtain ⟨hq, hiff⟩ := hg n n zs hz hk
  exact ⟨(hC _).1.trans (hp hq), (hC _).2.trans hiff⟩

/-- Polynomial-time version: a polynomial-time `OR`-composition with polynomial parameter blow-up
and a polynomial-time compression of polynomial size give a polynomial-time `OR`-distillation. -/
theorem hasPolyORDistillation_of_composition {L : Word → Bool} {κ : Word → ℕ} {B : Word → Prop}
    {g C : Word → Word} {c a d b : ℕ} (hκ : LengthBoundedParam κ)
    (hg : IsORComposition L κ g (polyBound d b)) (hgp : BMPolyTimeFn g)
    (hC : IsCompression L κ B C (polyBound c a)) (hCp : BMPolyTimeFn C) :
    HasPolyORDistillation L := by
  refine ⟨B, fun e => C (g e), c * (d + 1) ^ a, a * b, bmPolyTimeFn_comp hCp hgp, ?_⟩
  exact (orComposition_compression_isORDistillation hκ hg hC (polyBound_mono c a)).mono
    fun n => polyBound_comp_le c a d b n

/-- Kernel version: an `OR`-composition together with a polynomial kernel (both polynomial-time)
gives a polynomial-time `OR`-distillation of `L` into `L` itself. -/
theorem hasPolyORDistillation_of_kernel {L : Word → Bool} {κ : Word → ℕ} {g K : Word → Word}
    {c a d b : ℕ} (hκ : LengthBoundedParam κ)
    (hg : IsORComposition L κ g (polyBound d b)) (hgp : BMPolyTimeFn g)
    (hK : IsKernelization L κ K (polyBound c a)) (hKp : BMPolyTimeFn K) :
    HasPolyORDistillation L :=
  hasPolyORDistillation_of_composition hκ hg hgp hK.isCompression hKp

/-- A (generally non-uniform) `OR`-composition with parameter `0` exists for every parameterized
problem that has both a yes-instance and a no-instance: output the yes-instance when some block is
in `L` and the no-instance otherwise. -/
theorem exists_orComposition_select (L : Word → Bool) {yes no : Word} (hy : L yes = true)
    (hn : L no = false) :
    IsORComposition L (fun _ => 0) (fun e => if (decodeBlocks e).any L then yes else no)
      (fun _ => 0) := by
  intro n k zs hz _
  refine ⟨le_rfl, ?_⟩
  have hdec := exists_mem_decodeBlocks_tupleWord (fun z => L z = true) hz
  by_cases h : (decodeBlocks (tupleWord n zs)).any L = true
  · simp only [h, ↓reduceIte, hy, true_iff]
    exact hdec.mp (List.any_eq_true.mp h)
  · simp only [h, Bool.false_eq_true, ↓reduceIte, hn]
    constructor
    · intro hc
      cases hc
    · intro hex
      exact absurd (List.any_eq_true.mpr (hdec.mpr hex)) h

end PNP.FS11InstanceCompressionCore
