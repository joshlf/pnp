/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot
import PNP.BFVPNC1Completeness

/-!
# Characteristic-2 Finite-Field Lagrange + DFT Recovery & Sparse-Fiber Extraction

This module establishes the algebraic and combinatorial engine behind Cai and Sivakumar's
resolution of Hartmanis's conjecture for `P` (*JCSS* 58(2):280–296, 1999) and `NL`
(*TCS* 240(2):257–269, 2000), working over characteristic-2 finite fields `𝔽_{2^k}` without
number-theoretic hypotheses on primes in arithmetic progressions:

1. **Transcript Polynomials & Explicit `O(1)`-Register Lagrange Evaluation (`Section 1`):**
   Encodes any length-`m` transcript `b : Fin m → K` as `transcriptPoly b = ∑ j, b j * X^j`,
   defines `lagrangeEval α y β` using only nested sums and products over `K`, and proves
   `lagrangeEval_eq_poly_eval` and `lagrangeEval_eq_transcriptPoly_eval`.
2. **Exact Characteristic-2 DFT Coefficient Recovery (`Section 2`):**
   Uses the fact that `N = |Kˣ| = 2^k - 1` is odd (so `(N : K) = 1` in characteristic `2`)
   and geometric-series orthogonality over a primitive generator `ω : Kˣ` to prove
   `dft_coeff_recovery` and the combined direct reconstruction theorem
   `lagrange_dft_recovers_transcript`, plus Galois-field parameter instantiation
   `exists_char2_galoisField_for_params`.
3. **Bit-Exact `𝔽_{2^k}` Arithmetic over `Nat` & Primitive Irreducibles (`Section 3`):**
   Encodes polynomials over `ZMod 2` as natural numbers (`natToGF2Poly` / `gf2PolyToNat`),
   defines elementary register-width arithmetic (`gf2Xor`, `gf2MulMod`, `gf2PowMod`,
   `gf2InvMod`, `gf2PolyRem`, `gf2IsIrred`, `gf2IsPrimitive`), proves exact correspondence
   with the quotient field `AdjoinRoot (natToGF2Poly f)`, and proves existence of an
   irreducible degree-`k` polynomial and primitive root for every `k ≥ 1`.
4. **Pigeonhole Heavy-Fiber Sound Extraction & Zero-Oracle Candidate Enumeration (`Section 4`):**
   For any many-one reduction `f : K × K → W` from `polyEvalLang b` to a set `S` hitting at
   most `s` positive targets in `range f` with `s * (m - 1) < |K|`, proves fiber soundness
   (`fiber_in_S_all_true`, `fiber_in_S_functional`), heavy-fiber existence
   (`exists_heavy_sound_fiber`, `exists_heavy_sound_fiber_rep`), and zero-oracle candidate
   enumeration (`candidate_list_contains_exact_transcript`, `sparse_reduction_fiber_extraction`).
5. **Streaming Evaluation & Tuple-Fiber `Nat` Lagrange–DFT Extraction (`Sections 5–6`):**
   Proves `streamPolyEval_eq_transcriptPoly_eval` and bit-exact `adjoinRoot_mk_streamGF2PolyEval`,
   establishes exponent-amplified tuple-fiber pigeonhole extraction
   `exists_heavy_sound_tuple_fiber_rep`, and proves pure-`Nat` Lagrange–DFT recovery
   `natLagrangeDftBit_eq_transcript`.
6. **Local-Check Transcripts for `CVP` & `STCON` and Unique Reconstruction (`Sections 7–9`):**
   Defines acyclic circuits (`BoolCircuit`, `isValidCircuitTranscript`), layered reachability
   (`DiGraph`, `reachIn`, `isValidReachTranscript`), generic unique-transcript reconstruction
   (`reconstruct_unique_valid_transcript`, `cvp_reconstruct_from_sparse_reduction`,
   `stcon_reconstruct_from_sparse_reduction`), and `natToBits`/`bitsToNat`/`countLeadingOnes`.
7. **Self-Verifiable `CVP` Transcript & `CorePolyTimeFn` Evaluators (`Section 10`):**
   Defines `cvpTranscriptVec`, local slice verifier `isValidCVPTranscript` (with exact
   completeness and uniqueness), and `CorePolyTimeFn` proofs for both `cvpTranscriptVec`; and `cvpTupleEvalRaw`.
-/

set_option autoImplicit false

namespace PNP.CaiSivakumarSparse

open Polynomial
open scoped BigOperators

/-! ## Section 1: Transcript Polynomials & Explicit Lagrange Evaluation -/

/-- Encodes a transcript `b : Fin m → K` as the degree-`< m` polynomial `∑ j, b j * X ^ j`. -/
noncomputable def transcriptPoly {K : Type*} [Semiring K] {m : Nat} (b : Fin m → K) : Polynomial K :=
  ∑ j : Fin m, Polynomial.C (b j) * Polynomial.X ^ j.val

/-- Evaluates `transcriptPoly b` at `x` as the explicit power sum `∑ j, b j * x ^ j`. -/
theorem transcriptPoly_eval {K : Type*} [Semiring K] {m : Nat} (b : Fin m → K) (x : K) :
    (transcriptPoly b).eval x = ∑ j : Fin m, b j * x ^ j.val := by
  simp [transcriptPoly, Polynomial.eval_finsetSum]

/-- Extracts the `r`-th coefficient of `transcriptPoly b`. -/
theorem transcriptPoly_coeff {K : Type*} [Semiring K] {m : Nat} (b : Fin m → K) (r : Nat) :
    (transcriptPoly b).coeff r = if h : r < m then b ⟨r, h⟩ else 0 := by
  rw [transcriptPoly, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro j _ hne; have hval : r ≠ j.val := fun h => hne (Fin.ext h.symm); simp [hval]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hval : r ≠ j.val := by omega
    simp [hval]

private theorem degree_sum_lt_of_forall {K : Type*} [Semiring K] {ι : Type*} (s : Finset ι)
    (g : ι → Polynomial K) (m : Nat) (h : ∀ i ∈ s, (g i).degree < (m : WithBot Nat)) :
    (∑ i ∈ s, g i).degree < (m : WithBot Nat) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]; refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact h a (Finset.mem_insert_self a s)
      · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

/-- Every transcript polynomial of length `m` has degree strictly below `m`. -/
theorem transcriptPoly_degree_lt {K : Type*} [Semiring K] {m : Nat} (b : Fin m → K) :
    (transcriptPoly b).degree < (m : WithBot Nat) := by
  rw [transcriptPoly]; refine degree_sum_lt_of_forall Finset.univ _ m fun j _ => ?_
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  calc
    (Polynomial.C (b j)).degree + (Polynomial.X ^ j.val : Polynomial K).degree
      ≤ 0 + (j.val : WithBot Nat) :=
        add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le j.val)
    _ = (j.val : WithBot Nat) := zero_add _
    _ < (m : WithBot Nat) := WithBot.coe_lt_coe.mpr j.isLt

/-- Embeds a Boolean transcript `b : Fin m → Bool` into `{0, 1} ⊆ K`. -/
def boolToField {K : Type*} [Zero K] [One K] {m : Nat} (b : Fin m → Bool) : Fin m → K :=
  fun j => if b j then 1 else 0

/-- Decodes a `{0, 1}`-valued vector `v : Fin m → K` back to a Boolean transcript, returning `none` if any coordinate
lies outside `{0, 1}`. -/
def fieldToBool {K : Type*} [Zero K] [One K] [DecidableEq K] {m : Nat} (v : Fin m → K) : Option (Fin m → Bool) :=
  if ∀ j : Fin m, v j = 0 ∨ v j = 1 then
    some (fun j => decide (v j = 1))
  else
    none

/-- `fieldToBool` recovers every Boolean transcript embedded via `boolToField` in any nontrivial ring or field. -/
theorem fieldToBool_boolToField {K : Type*} [Zero K] [One K] [DecidableEq K] [NeZero (1 : K)]
    {m : Nat} (b : Fin m → Bool) : fieldToBool (boolToField (K := K) b) = some b := by
  have h10 : (1 : K) ≠ 0 := NeZero.ne (1 : K)
  have hall : ∀ j : Fin m, boolToField (K := K) b j = 0 ∨ boolToField (K := K) b j = 1 := by
    intro j; dsimp only [boolToField]; cases hb : b j <;> simp
  dsimp only [fieldToBool]; rw [ite_eq_left_iff.mpr (fun hn => absurd hall hn)]; congr 1; funext j
  dsimp only [boolToField]; rcases Bool.dichotomy (b j) with hb | hb <;> simp [hb, h10.symm]

/-- `fieldToBool v = some b` holds if and only if `v = boolToField b`. -/
theorem fieldToBool_eq_some_iff {K : Type*} [Zero K] [One K] [DecidableEq K] [NeZero (1 : K)]
    {m : Nat} (v : Fin m → K) (b : Fin m → Bool) : fieldToBool v = some b ↔ v = boolToField b := by
  constructor
  · intro h
    dsimp only [fieldToBool] at h; split_ifs at h with hall
    · have hb : (fun j => decide (v j = 1)) = b := Option.some.inj h
      funext j; have hbj := congrFun hb j; dsimp only [boolToField]; rcases hall j with h0 | h1
      · have hne : v j ≠ 1 := by rw [h0]; exact (NeZero.ne (1 : K)).symm
        rw [h0]; simp [← hbj, hne]
      · rw [h1]; simp [← hbj, h1]
  · rintro rfl; exact fieldToBool_boolToField b

/-- The `i`-th Lagrange basis weight at `β` for interpolation nodes `α : Fin m → K`. -/
def lagrangeBasis {K : Type*} [Field K] {m : Nat} (α : Fin m → K) (i : Fin m) (β : K) : K :=
  (∏ l ∈ Finset.univ.erase i, (β - α l)) *
    (∏ l ∈ Finset.univ.erase i, (α i - α l))⁻¹

/-- Explicit `O(1)`-register Lagrange interpolation evaluator `∑ i, y i * L_i(β)`. -/
def lagrangeEval {K : Type*} [Field K] {m : Nat} (α y : Fin m → K) (β : K) : K :=
  ∑ i : Fin m, y i * lagrangeBasis α i β

/-- At node `α i`, the `i`-th Lagrange basis weight equals `1` when `α` is injective. -/
theorem lagrangeBasis_same {K : Type*} [Field K] {m : Nat} {α : Fin m → K}
    (hα : Function.Injective α) (i : Fin m) : lagrangeBasis α i (α i) = 1 := by
  dsimp only [lagrangeBasis]; refine mul_inv_cancel₀ ?_; rw [Finset.prod_ne_zero_iff]; intro l hl
  have hne : l ≠ i := (Finset.mem_erase.mp hl).1; exact sub_ne_zero.mpr (fun h => hne (hα h).symm)

/-- At node `α j` with `j ≠ i`, the `i`-th Lagrange basis weight vanishes. -/
theorem lagrangeBasis_ne {K : Type*} [Field K] {m : Nat} (α : Fin m → K) {i j : Fin m}
    (hij : i ≠ j) : lagrangeBasis α i (α j) = 0 := by
  dsimp only [lagrangeBasis]; have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hzero : ∏ l ∈ Finset.univ.erase i, (α j - α l) = 0 :=
    Finset.prod_eq_zero hj (sub_self (α j))
  rw [hzero, zero_mul]

/-- Evaluating `lagrangeEval α y` at node `α j` recovers `y j` whenever `α` is injective. -/
theorem lagrangeEval_at_node {K : Type*} [Field K] {m : Nat} {α : Fin m → K}
    (hα : Function.Injective α) (y : Fin m → K) (j : Fin m) : lagrangeEval α y (α j) = y j := by
  dsimp only [lagrangeEval]; rw [Finset.sum_eq_single j]
  · rw [lagrangeBasis_same hα j, mul_one]
  · intro i _ hij; rw [lagrangeBasis_ne α hij, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- The Lagrange interpolating polynomial matching `lagrangeEval α y`. -/
noncomputable def lagrangePoly {K : Type*} [Field K] {m : Nat} (α y : Fin m → K) : Polynomial K :=
  ∑ i : Fin m, Polynomial.C (y i * (∏ l ∈ Finset.univ.erase i, (α i - α l))⁻¹) *
      ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α l))

/-- Pointwise evaluation of `lagrangePoly α y` equals `lagrangeEval α y`. -/
theorem lagrangePoly_eval {K : Type*} [Field K] {m : Nat} (α y : Fin m → K) (β : K) :
    (lagrangePoly α y).eval β = lagrangeEval α y β := by
  simp only [lagrangePoly, lagrangeEval, lagrangeBasis, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- `lagrangePoly α y` has degree strictly below `m`. -/
theorem lagrangePoly_degree_lt {K : Type*} [Field K] {m : Nat} (α y : Fin m → K) :
    (lagrangePoly α y).degree < (m : WithBot Nat) := by
  rw [lagrangePoly]; refine degree_sum_lt_of_forall Finset.univ _ m fun i _ => ?_
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  have hprod : (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α l))).degree =
      ((Finset.univ.erase i).card : WithBot Nat) := by
    rw [Polynomial.degree_prod]; simp [Polynomial.degree_X_sub_C]
  have hcard : (Finset.univ.erase i).card < m := by
    have := Finset.card_erase_lt_of_mem (Finset.mem_univ i); simpa using this
  calc
    (Polynomial.C (y i * (∏ l ∈ Finset.univ.erase i, (α i - α l))⁻¹)).degree +
        (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α l))).degree
      ≤ 0 + ((Finset.univ.erase i).card : WithBot Nat) := by
        rw [hprod]; exact add_le_add Polynomial.degree_C_le le_rfl
    _ = ((Finset.univ.erase i).card : WithBot Nat) := zero_add _
    _ < (m : WithBot Nat) := WithBot.coe_lt_coe.mpr hcard

/-- Any two polynomials of degree `< m` that agree on `m` distinct nodes `α : Fin m → K` are identical. -/
theorem poly_eq_of_degree_lt_of_eval_eq {K : Type*} [Field K] [DecidableEq K] {m : Nat}
    {P Q : Polynomial K} (hP : P.degree < (m : WithBot Nat)) (hQ : Q.degree < (m : WithBot Nat))
    {α : Fin m → K} (hα : Function.Injective α) (heq : ∀ i : Fin m, P.eval (α i) = Q.eval (α i)) : P = Q := by
  by_contra hne; have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).degree < (m : WithBot Nat) :=
    (Polynomial.degree_sub_le P Q).trans_lt (max_lt hP hQ)
  have hnat : (P - Q).natDegree < m := by
    rw [Polynomial.degree_eq_natDegree hsub_ne] at hdeg; exact WithBot.coe_lt_coe.mp hdeg
  let S : Finset K := Finset.univ.image α
  have hScard : S.card = m := by rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
  have hsub : S.val ⊆ (P - Q).roots := by
    intro x hx; rw [Finset.mem_val] at hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, heq i, sub_self]
  have hle : S.card ≤ (P - Q).roots.card := by
    have hnd : S.val.Nodup := S.nodup; exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub)
  have hroots : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q); omega

/-- **Explicit Lagrange Evaluation Theorem:** For any polynomial `P` of degree `< m`, any `m` distinct nodes `α : Fin
m → K`, values `y i = P.eval (α i)`, and any evaluation point `β ∈ K`, `lagrangeEval α y β = P.eval β`. -/
theorem lagrangeEval_eq_poly_eval {K : Type*} [Field K] {m : Nat}
    (P : Polynomial K) (hP : P.degree < (m : WithBot Nat)) {α : Fin m → K} (hα : Function.Injective α)
    (y : Fin m → K) (hy : ∀ i : Fin m, y i = P.eval (α i)) (β : K) : lagrangeEval α y β = P.eval β := by
  classical
  have hpoly : lagrangePoly α y = P := by
    refine poly_eq_of_degree_lt_of_eval_eq (lagrangePoly_degree_lt α y) hP hα fun i => ?_
    rw [lagrangePoly_eval, lagrangeEval_at_node hα y i, hy i]
  rw [← lagrangePoly_eval, hpoly]

/-- Explicit Lagrange evaluation recovers `(transcriptPoly b).eval β` at every `β ∈ K` from any `m` distinct
evaluations of `transcriptPoly b`. -/
theorem lagrangeEval_eq_transcriptPoly_eval {K : Type*} [Field K] {m : Nat}
    (b : Fin m → K) {α : Fin m → K} (hα : Function.Injective α)
    (y : Fin m → K) (hy : ∀ i : Fin m, y i = (transcriptPoly b).eval (α i)) (β : K) :
    lagrangeEval α y β = (transcriptPoly b).eval β :=
  lagrangeEval_eq_poly_eval (transcriptPoly b) (transcriptPoly_degree_lt b) hα y hy β

/-! ## Section 2: Exact Characteristic-2 DFT Coefficient Recovery -/

/-- Geometric-series orthogonality: if `z ≠ 1` and `z ^ N = 1` in a field, then `∑ t : Fin N, z ^ t = 0`. -/
theorem geom_sum_eq_zero_of_ne_one {K : Type*} [Field K] {N : Nat} {z : K}
    (hz : z ≠ 1) (hpow : z ^ N = 1) : ∑ t : Fin N, z ^ t.val = 0 := by
  have hmul : (z - 1) * ∑ t : Fin N, z ^ t.val = z ^ N - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun t => z ^ t), mul_comm]; exact geom_sum_mul z N
  rw [hpow, sub_self] at hmul; exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz)

/-- In characteristic `2`, every odd natural number casts to `1`. -/
theorem char2_natCast_eq_one_of_odd {K : Type*} [Field K] [CharP K 2] {N : Nat}
    (hodd : N % 2 = 1) : (N : K) = 1 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2; have hdecomp : N = 2 * (N / 2) + 1 := by omega
  rw [hdecomp]; push_cast; rw [h2, zero_mul, zero_add]

/-- Every finite field of characteristic `2` has odd unit-group cardinality `|Kˣ| = 2^k - 1`. -/
theorem finiteField_char2_units_card_odd (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] : Fintype.card Kˣ % 2 = 1 := by
  obtain ⟨n, _, hcard⟩ := FiniteField.card K 2; have hpos : 1 ≤ (n : Nat) := n.pos
  have h2dvd : 2 ∣ Fintype.card K := by rw [hcard]; exact dvd_pow_self 2 (by omega)
  have hge2 : 2 ≤ Fintype.card K := by
    rw [hcard]; have : 2 ^ 1 ≤ 2 ^ (n : Nat) := Nat.pow_le_pow_right (by decide) hpos
    simpa using this
  have hunits : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K; rw [hunits]; omega

/-- In any finite field of characteristic `2`, `(Fintype.card Kˣ : K) = 1`. -/
theorem finiteField_char2_units_card_cast (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] : (Fintype.card Kˣ : K) = 1 :=
  char2_natCast_eq_one_of_odd (finiteField_char2_units_card_odd K)

/-- Characteristic-2 inverse DFT formula extracting the `j`-th coefficient of a polynomial from its evaluations along
powers of a primitive unit `ω : Kˣ` of order `N`. -/
def dftCoeff {K : Type*} [Field K] (ω : Kˣ) (N : Nat) (evalFn : K → K) (j : Nat) : K :=
  ∑ t : Fin N, (((ω ^ t.val)⁻¹ : Kˣ) : K) ^ j * evalFn ((ω ^ t.val : Kˣ) : K)

/-- **Exact Characteristic-2 DFT Coefficient Recovery:** For any finite field `K` of characteristic `2`, any primitive
unit `ω : Kˣ` of order `N = |Kˣ|`, any transcript `b : Fin m → K` with `m ≤ N`, and every coordinate `j : Fin m`,
`dftCoeff ω N (eval (transcriptPoly b)) j = b j`. -/
theorem dft_coeff_recovery {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (ω : Kˣ) (hω : orderOf ω = Fintype.card Kˣ) {m : Nat} (hm : m ≤ Fintype.card Kˣ) (b : Fin m → K) (j : Fin m) :
    dftCoeff ω (Fintype.card Kˣ) (fun x => (transcriptPoly b).eval x) j.val = b j := by
  let N := Fintype.card Kˣ; dsimp only [dftCoeff]
  have hrewrite :
      ∑ t : Fin N, (((ω ^ t.val)⁻¹ : Kˣ) : K) ^ j.val *
          (transcriptPoly b).eval ((ω ^ t.val : Kˣ) : K) =
      ∑ r : Fin m, b r *
        ∑ t : Fin N, (((ω⁻¹ ^ j.val * ω ^ r.val : Kˣ) : K) ^ t.val) := by
    calc
      ∑ t : Fin N, (((ω ^ t.val)⁻¹ : Kˣ) : K) ^ j.val *
            (transcriptPoly b).eval ((ω ^ t.val : Kˣ) : K)
        = ∑ t : Fin N, ∑ r : Fin m, b r * ((((ω ^ t.val)⁻¹ : Kˣ) : K) ^ j.val * ((ω ^ t.val : Kˣ) : K) ^ r.val) := by
            refine Finset.sum_congr rfl fun t _ => ?_; rw [transcriptPoly_eval, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_; ring
      _ = ∑ r : Fin m, ∑ t : Fin N, b r * ((((ω ^ t.val)⁻¹ : Kˣ) : K) ^ j.val * ((ω ^ t.val : Kˣ) : K) ^ r.val) :=
            Finset.sum_comm
      _ = ∑ r : Fin m, b r *
            ∑ t : Fin N, (((ω⁻¹ ^ j.val * ω ^ r.val : Kˣ) : K) ^ t.val) := by
            refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            have hu : (ω ^ t.val)⁻¹ ^ j.val * (ω ^ t.val) ^ r.val =
                (ω⁻¹ ^ j.val * ω ^ r.val) ^ t.val := by
              simp only [inv_pow, ← pow_mul, mul_pow, Nat.mul_comm t.val]
            have hcoe := congrArg (Units.val : Kˣ → K) hu; simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hcoe
  rw [hrewrite, Finset.sum_eq_single j]
  · have h1 : (ω⁻¹ ^ j.val * ω ^ j.val : Kˣ) = 1 := by
      rw [← mul_pow, inv_mul_cancel, one_pow]
    rw [h1]
    simp only [Units.val_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, N, finiteField_char2_units_card_cast K]
  · intro r _ hrj
    let u : Kˣ := ω⁻¹ ^ j.val * ω ^ r.val
    have hu_ne : (u : K) ≠ 1 := by
      intro hEq; have hu1 : u = 1 := Units.ext hEq
      have hpow_eq : ω ^ r.val = ω ^ j.val := by
        calc
          ω ^ r.val = ω ^ j.val * u := by
            dsimp only [u]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, one_mul]
          _ = ω ^ j.val * 1 := by rw [hu1]
          _ = ω ^ j.val := mul_one _
      have hinj : r.val = j.val := by
        have h1 : r.val % orderOf ω = j.val % orderOf ω :=
          (pow_eq_pow_iff_modEq (x := ω)).mp hpow_eq
        rw [hω] at h1
        rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le r.isLt hm), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le j.isLt hm)] at h1
      exact hrj (Fin.ext hinj)
    have hu_pow : (u : K) ^ N = 1 := by
      have hωN : ω ^ N = 1 := by dsimp only [N]; rw [← hω]; exact pow_orderOf_eq_one ω
      have huN : u ^ N = 1 := by
        dsimp only [u]
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm j.val N, Nat.mul_comm r.val N,
          pow_mul, pow_mul, inv_pow, hωN, inv_one, one_pow, one_pow, mul_one]
      have := congrArg (Units.val : Kˣ → K) huN; simpa [Units.val_pow_eq_pow_val] using this
    rw [geom_sum_eq_zero_of_ne_one hu_ne hu_pow, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- Combined direct Lagrange + characteristic-2 DFT coordinate recovery operator using only bounded nested sums and
products over `K`. -/
def lagrangeDftRecover {K : Type*} [Field K] (ω : Kˣ) (N : Nat) {m : Nat}
    (α y : Fin m → K) (j : Fin m) : K :=
  dftCoeff ω N (lagrangeEval α y) j.val

/-- **Combined Lagrange + DFT Transcript Recovery Theorem:** From any `m` distinct evaluations `(α i, y i)` of
`transcriptPoly b` over a characteristic-2 finite field `K` with `m ≤ |Kˣ|`, `lagrangeDftRecover` recovers every
coordinate `b j` exactly. -/
theorem lagrange_dft_recovers_transcript {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (ω : Kˣ) (hω : orderOf ω = Fintype.card Kˣ) {m : Nat} (hm : m ≤ Fintype.card Kˣ) (b : Fin m → K)
    {α : Fin m → K} (hα : Function.Injective α)
    (y : Fin m → K) (hy : ∀ i : Fin m, y i = (transcriptPoly b).eval (α i)) :
    lagrangeDftRecover ω (Fintype.card Kˣ) α y = b := by
  funext j; dsimp only [lagrangeDftRecover]
  have hfn : lagrangeEval α y = fun x => (transcriptPoly b).eval x := by
    funext x; exact lagrangeEval_eq_transcriptPoly_eval b hα y hy x
  rw [hfn]; exact dft_coeff_recovery ω hω hm b j

/-- Every finite field `K` possesses a primitive unit `ω : Kˣ` of order `Fintype.card Kˣ`. -/
theorem exists_primitive_unit (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∃ ω : Kˣ, orderOf ω = Fintype.card Kˣ := by
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Kˣ); refine ⟨ω, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_eq_fintype_card]

private theorem lt_pow_succ_log2 (a : Nat) : a < 2 ^ (Nat.log2 a + 1) := by
  rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) a

/-- Degree parameter `k = ⌊log₂(max (s * m + 1) (m + 1))⌋ + 1` yielding `2^k > s * (m - 1)` and `2^k - 1 ≥ m` for all
`s, m : Nat`. -/
def adequateFieldDegree (s m : Nat) : Nat :=
  Nat.log2 (max (s * m + 1) (m + 1)) + 1

/-- Lower bound `max (s * m + 1) (m + 1) < 2 ^ adequateFieldDegree s m`. -/
theorem lt_pow_adequateFieldDegree (s m : Nat) : max (s * m + 1) (m + 1) < 2 ^ adequateFieldDegree s m :=
  lt_pow_succ_log2 _

/-- Instantiates `GaloisField 2 k` for any sparsity parameter `s` and transcript length `m`, providing exact
characteristic `2`, cardinality `2^k`, a primitive unit `ω`, `s * (m - 1) < |K|`, and `m ≤ |Kˣ|`. -/
theorem exists_char2_galoisField_for_params (s m : Nat) : let k := adequateFieldDegree s m; let K := GaloisField 2 k
    ∃ (_ : Fintype K) (_ : DecidableEq K), Fintype.card K = 2 ^ k ∧
      CharP K 2 ∧
      s * (m - 1) < Fintype.card K ∧
      m ≤ Fintype.card Kˣ ∧
      ∃ ω : Kˣ, orderOf ω = Fintype.card Kˣ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; dsimp only; let k := adequateFieldDegree s m
  have hk : k ≠ 0 := Nat.succ_ne_zero _; let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite (GaloisField 2 k)
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hcard : Fintype.card (GaloisField 2 k) = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk
  have hlt : max (s * m + 1) (m + 1) < 2 ^ k := lt_pow_adequateFieldDegree s m
  have hsm : s * (m - 1) < Fintype.card (GaloisField 2 k) := by
    rw [hcard]; have hle1 : s * (m - 1) ≤ s * m := Nat.mul_le_mul_left s (Nat.sub_le m 1)
    have hle2 : s * m + 1 ≤ max (s * m + 1) (m + 1) := le_max_left _ _; omega
  have hm : m ≤ Fintype.card (GaloisField 2 k)ˣ := by
    rw [Fintype.card_units (GaloisField 2 k), hcard]; have hle2 : m + 1 ≤ max (s * m + 1) (m + 1) := le_max_right _ _
    omega
  exact ⟨hcard, inferInstance, hsm, hm, exists_primitive_unit (GaloisField 2 k)⟩

/-! ## Section 3: Bit-Exact `𝔽_{2^k}` Arithmetic over `Nat` & Primitive Irreducibles -/

/-- Decodes a natural number `n` into the polynomial `∑ i, bit(n, i) * X ^ i` over `ZMod 2`. -/
noncomputable def natToGF2Poly : Nat → Polynomial (ZMod 2)
  | 0 => 0
  | n + 1 =>
      Polynomial.C (((n + 1) % 2 : Nat) : ZMod 2) +
        Polynomial.X * natToGF2Poly ((n + 1) / 2)
termination_by n => n

/-- Zero decodes to the zero polynomial. -/
@[simp] theorem natToGF2Poly_zero : natToGF2Poly 0 = 0 := by unfold natToGF2Poly; rfl

/-- Unfolding equation for `natToGF2Poly n` valid for all `n : Nat`. -/
theorem natToGF2Poly_eq (n : Nat) : natToGF2Poly n =
      Polynomial.C ((n % 2 : Nat) : ZMod 2) + Polynomial.X * natToGF2Poly (n / 2) := by
  cases n with
  | zero => simp
  | succ m => rw [natToGF2Poly]

/-- The `i`-th coefficient of `natToGF2Poly n` is the `i`-th binary bit `(n / 2^i) % 2` in `ZMod 2`. -/
theorem natToGF2Poly_coeff (n i : Nat) : (natToGF2Poly n).coeff i = (((n / 2 ^ i) % 2 : Nat) : ZMod 2) := by
  induction i generalizing n with
  | zero =>
      rw [natToGF2Poly_eq n, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, add_zero, Nat.pow_zero, Nat.div_one]
  | succ i ih =>
      rw [natToGF2Poly_eq n, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih (n / 2), Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ i), ← Nat.pow_succ]

/-- `natToGF2Poly` is injective on `Nat`. -/
theorem natToGF2Poly_injective : Function.Injective natToGF2Poly := by
  intro a b hab; induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
      rcases eq_or_ne a 0 with rfl | ha
      · by_contra hb
        have hb0 : b ≠ 0 := Ne.symm hb; have h0 := congrArg (fun p => p.coeff (Nat.log2 b)) hab
        simp only [natToGF2Poly_zero, Polynomial.coeff_zero, natToGF2Poly_coeff] at h0
        have hpow_le : 2 ^ Nat.log2 b ≤ b := Nat.log2_self_le hb0
        have hpow_gt : b < 2 ^ (Nat.log2 b + 1) := lt_pow_succ_log2 b
        have hdiv : b / 2 ^ Nat.log2 b = 1 := by
          have hpos : 0 < 2 ^ Nat.log2 b := Nat.pow_pos (by decide); rw [Nat.pow_succ] at hpow_gt
          have h1 : 1 ≤ b / 2 ^ Nat.log2 b := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
          have h2 : b / 2 ^ Nat.log2 b < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega); omega
        rw [hdiv] at h0; simp at h0
      · have hbit : a % 2 = b % 2 := by
          have h0 := congrArg (fun p => p.coeff 0) hab
          simp only [natToGF2Poly_coeff, Nat.pow_zero, Nat.div_one] at h0
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide); have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
          have := congrArg ZMod.val h0
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at this; exact this
        have hdiv_poly : natToGF2Poly (a / 2) = natToGF2Poly (b / 2) := by
          ext i; have h1 := congrArg (fun p => p.coeff (i + 1)) hab; simp only [natToGF2Poly_coeff] at h1 ⊢
          simpa only [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul] using h1
        have hdiv_eq : a / 2 = b / 2 := ih (a / 2) (by omega) hdiv_poly; omega

/-- `natToGF2Poly n = 0` iff `n = 0`. -/
theorem natToGF2Poly_eq_zero_iff {n : Nat} : natToGF2Poly n = 0 ↔ n = 0 :=
  ⟨fun h => natToGF2Poly_injective (h.trans natToGF2Poly_zero.symm), fun h => h ▸ natToGF2Poly_zero⟩

/-- Encodes any polynomial over `ZMod 2` as its binary natural-number code. -/
noncomputable def gf2PolyToNat (p : Polynomial (ZMod 2)) : Nat :=
  ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).val * 2 ^ i

private theorem sum_bits_lt_pow (c : Nat → Nat) (hc : ∀ i, c i < 2) :
    ∀ m : Nat, ∑ i ∈ Finset.range m, c i * 2 ^ i < 2 ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, Nat.pow_succ]; have ih := sum_bits_lt_pow c hc m; have hcm := hc m
      have hmul : c m * 2 ^ m ≤ 2 ^ m := by
        calc c m * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ m := Nat.one_mul _
      omega

private theorem sum_bits_div_pow_mod_two (c : Nat → Nat) (hc : ∀ i, c i < 2) : ∀ (m j : Nat),
      (∑ i ∈ Finset.range m, c i * 2 ^ i) / 2 ^ j % 2 = if j < m then c j else 0
  | 0, j => by simp
  | m + 1, j => by
      rw [Finset.sum_range_succ]; have hlt := sum_bits_lt_pow c hc m; rcases lt_trichotomy j m with hjm | rfl | hmj
      · have hsplit : 2 ^ m = 2 ^ j * (2 * 2 ^ (m - j - 1)) := by
          conv_lhs =>
            rw [show m = j + (1 + (m - j - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
        have hrew : (∑ i ∈ Finset.range m, c i * 2 ^ i) + c m * 2 ^ m =
            (∑ i ∈ Finset.range m, c i * 2 ^ i) + 2 ^ j * (2 * (c m * 2 ^ (m - j - 1))) := by
          rw [hsplit]; ring
        rw [hrew, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
          Nat.add_mul_mod_self_left, sum_bits_div_pow_mod_two c hc m j]
        simp [hjm, show j < m + 1 by omega]
      · rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
          Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt (hc j)]
        simp
      · have htot : (∑ i ∈ Finset.range m, c i * 2 ^ i) + c m * 2 ^ m < 2 ^ j := by
          have h1 : (∑ i ∈ Finset.range m, c i * 2 ^ i) + c m * 2 ^ m < 2 ^ (m + 1) := by
            simpa only [Finset.sum_range_succ] using sum_bits_lt_pow c hc (m + 1)
          exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hmj)
        rw [Nat.div_eq_of_lt htot, Nat.zero_mod]; simp [show ¬j < m + 1 by omega]

/-- `natToGF2Poly` is a left inverse to `gf2PolyToNat`. -/
theorem natToGF2Poly_gf2PolyToNat (p : Polynomial (ZMod 2)) : natToGF2Poly (gf2PolyToNat p) = p := by
  ext j
  rw [natToGF2Poly_coeff, gf2PolyToNat, sum_bits_div_pow_mod_two (fun i => (p.coeff i).val) (fun i => ZMod.val_lt _)]
  split_ifs with hj
  · exact ZMod.natCast_zmod_val (p.coeff j)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

/-- `gf2PolyToNat` is a left inverse to `natToGF2Poly`. -/
theorem gf2PolyToNat_natToGF2Poly (n : Nat) : gf2PolyToNat (natToGF2Poly n) = n :=
  natToGF2Poly_injective (natToGF2Poly_gf2PolyToNat (natToGF2Poly n))

/-- Exact degree characterization of `natToGF2Poly n` for nonzero `n`: `natDegree = Nat.log2 n`. -/
theorem natToGF2Poly_natDegree {n : Nat} (hn : n ≠ 0) : (natToGF2Poly n).natDegree = Nat.log2 n := by
  have hle : (natToGF2Poly n).natDegree ≤ Nat.log2 n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_; rw [natToGF2Poly_coeff]
    have hlt : n < 2 ^ i :=
      Nat.lt_of_lt_of_le (lt_pow_succ_log2 n) (Nat.pow_le_pow_right (by decide) hi)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.cast_zero]
  have hge : Nat.log2 n ≤ (natToGF2Poly n).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_; rw [natToGF2Poly_coeff]
    have hpow_le : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn
    have hpow_gt : n < 2 ^ (Nat.log2 n + 1) := lt_pow_succ_log2 n
    have hpos : 0 < 2 ^ Nat.log2 n := Nat.pow_pos (by decide); rw [Nat.pow_succ] at hpow_gt
    have h1 : 1 ≤ n / 2 ^ Nat.log2 n := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have h2 : n / 2 ^ Nat.log2 n < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    have hdiv : n / 2 ^ Nat.log2 n = 1 := by omega
    rw [hdiv]; decide
  omega

/-- A nonzero `n : Nat` satisfies `n < 2 ^ k` iff `(natToGF2Poly n).natDegree < k`. -/
theorem natToGF2Poly_natDegree_lt_iff {k n : Nat} (hn : n ≠ 0) : (natToGF2Poly n).natDegree < k ↔ n < 2 ^ k := by
  rw [natToGF2Poly_natDegree hn]; constructor
  · intro h
    exact Nat.lt_of_lt_of_le (lt_pow_succ_log2 n) (Nat.pow_le_pow_right (by decide) h)
  · intro h
    by_contra hge; have h1 : 2 ^ k ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn; omega

/-- `gf2PolyToNat p < 2 ^ k` whenever `p = 0 ∨ p.natDegree < k`. -/
theorem gf2PolyToNat_lt_pow {k : Nat} {p : Polynomial (ZMod 2)}
    (hp : p = 0 ∨ p.natDegree < k) : gf2PolyToNat p < 2 ^ k := by
  rcases hp with rfl | hdeg
  · simp [gf2PolyToNat]
  · rcases eq_or_ne (gf2PolyToNat p) 0 with h0 | hne
    · rw [h0]; exact Nat.pow_pos (by decide)
    · rw [← natToGF2Poly_natDegree_lt_iff hne, natToGF2Poly_gf2PolyToNat]; exact hdeg

/-- `n` encodes a degree-`k` nonzero polynomial over `ZMod 2` iff `2 ^ k ≤ n < 2 ^ (k + 1)`. -/
theorem natToGF2Poly_natDegree_eq_iff (k n : Nat) :
    (natToGF2Poly n).natDegree = k ∧ n ≠ 0 ↔ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  constructor
  · rintro ⟨hdeg, hn⟩
    rw [natToGF2Poly_natDegree hn] at hdeg; exact ⟨hdeg ▸ Nat.log2_self_le hn, hdeg ▸ lt_pow_succ_log2 n⟩
  · rintro ⟨hlo, hhi⟩
    have hn : n ≠ 0 := by have : 0 < 2 ^ k := Nat.pow_pos (by decide); omega
    refine ⟨?_, hn⟩; rw [natToGF2Poly_natDegree hn]
    have h1 : Nat.log2 n < k + 1 := by rw [← natToGF2Poly_natDegree hn, natToGF2Poly_natDegree_lt_iff hn]; exact hhi
    have h2 : ¬ Nat.log2 n < k := by rw [← natToGF2Poly_natDegree hn, natToGF2Poly_natDegree_lt_iff hn]; omega
    omega

/-- Every nonzero polynomial over `ZMod 2` is monic. -/
theorem zmod2_poly_monic_of_ne_zero {p : Polynomial (ZMod 2)} (hp : p ≠ 0) : p.Monic := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp; change p.leadingCoeff = 1
  generalize p.leadingCoeff = c at hlc ⊢
  fin_cases c
  · exact absurd rfl hlc
  · rfl

/-- Bitwise XOR on `Nat`, implementing addition in `𝔽₂[X]` and `𝔽_{2^k}`. -/
def gf2Xor (a b : Nat) : Nat := Nat.xor a b

/-- `gf2Xor` agrees with polynomial addition under `natToGF2Poly`. -/
theorem natToGF2Poly_gf2Xor (a b : Nat) : natToGF2Poly (gf2Xor a b) = natToGF2Poly a + natToGF2Poly b := by
  ext i; rw [Polynomial.coeff_add, natToGF2Poly_coeff, natToGF2Poly_coeff, natToGF2Poly_coeff]
  have hbit : (Nat.xor a b / 2 ^ i) % 2 = ((a / 2 ^ i) % 2 + (b / 2 ^ i) % 2) % 2 := by
    have htb := Nat.testBit_xor a b i; simp only [Nat.testBit_eq_decide_div_mod_eq] at htb
    have ha : (a / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hb : (b / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hx : (Nat.xor a b / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (by omega : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1) with ha0 | ha1
    · rcases (by omega : (b / 2 ^ i) % 2 = 0 ∨ (b / 2 ^ i) % 2 = 1) with hb0 | hb1
      · simp [ha0, hb0] at htb ⊢; omega
      · simp [ha0, hb1] at htb ⊢; omega
    · rcases (by omega : (b / 2 ^ i) % 2 = 0 ∨ (b / 2 ^ i) % 2 = 1) with hb0 | hb1
      · simp [ha1, hb0] at htb ⊢; omega
      · simp [ha1, hb1] at htb ⊢; omega
  dsimp only [gf2Xor]; rw [hbit]
  have hcast : ∀ u : Nat, ((u % 2 : Nat) : ZMod 2) = (u : ZMod 2) := fun u => by
    rw [ZMod.natCast_mod]
  rw [hcast, Nat.cast_add]

/-- `gf2Xor` preserves the register bound `< 2 ^ k`. -/
theorem gf2Xor_lt_pow {k a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : gf2Xor a b < 2 ^ k := by
  rcases eq_or_ne (gf2Xor a b) 0 with h0 | hne
  · rw [h0]; exact Nat.pow_pos (by decide)
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.pow_zero] at ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; exact absurd rfl hne
    · rw [← natToGF2Poly_natDegree_lt_iff hne, natToGF2Poly_gf2Xor]
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · rcases eq_or_ne a 0 with rfl | ha0
        · simp only [natToGF2Poly_zero, Polynomial.natDegree_zero]; omega
        · exact (natToGF2Poly_natDegree_lt_iff ha0).mpr ha
      · rcases eq_or_ne b 0 with rfl | hb0
        · simp only [natToGF2Poly_zero, Polynomial.natDegree_zero]; omega
        · exact (natToGF2Poly_natDegree_lt_iff hb0).mpr hb

private theorem gf2Xor_cancel_top_bit {k a b : Nat} (ha1 : 2 ^ k ≤ a) (ha2 : a < 2 ^ (k + 1))
    (hb1 : 2 ^ k ≤ b) (hb2 : b < 2 ^ (k + 1)) : gf2Xor a b < 2 ^ k := by
  rcases eq_or_ne (gf2Xor a b) 0 with h0 | hne
  · rw [h0]; exact Nat.pow_pos (by decide)
  · rw [← natToGF2Poly_natDegree_lt_iff hne, natToGF2Poly_gf2Xor]
    have hda := (natToGF2Poly_natDegree_eq_iff k a).mpr ⟨ha1, ha2⟩
    have hdb := (natToGF2Poly_natDegree_eq_iff k b).mpr ⟨hb1, hb2⟩
    have hle : (natToGF2Poly a + natToGF2Poly b).natDegree ≤ k :=
      (Polynomial.natDegree_add_le _ _).trans (by rw [hda.1, hdb.1, max_self])
    have hcoeff : (natToGF2Poly a + natToGF2Poly b).coeff k = 0 := by
      rw [Polynomial.coeff_add]
      have h1 : (natToGF2Poly a).coeff k = 1 := by
        rw [← hda.1]; exact zmod2_poly_monic_of_ne_zero (mt natToGF2Poly_eq_zero_iff.mp hda.2)
      have h2 : (natToGF2Poly b).coeff k = 1 := by
        rw [← hdb.1]; exact zmod2_poly_monic_of_ne_zero (mt natToGF2Poly_eq_zero_iff.mp hdb.2)
      rw [h1, h2]; decide
    have hne_deg : (natToGF2Poly a + natToGF2Poly b).natDegree ≠ k := by
      intro heq
      have hne_p : natToGF2Poly a + natToGF2Poly b ≠ 0 := by
        rw [← natToGF2Poly_gf2Xor]; exact mt natToGF2Poly_eq_zero_iff.mp hne
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne_p; rw [Polynomial.leadingCoeff, heq] at hlc
      exact hlc hcoeff
    omega

/-- Single Russian-peasant multiplication-by-`X` step modulo `f` in `𝔽₂[X] / (f)`. -/
def gf2ShiftMod (k f a : Nat) : Nat :=
  let a2 := 2 * a; if 2 ^ k ≤ a2 then gf2Xor a2 f else a2

/-- `gf2ShiftMod` preserves `< 2 ^ k` whenever `2 ^ k ≤ f < 2 ^ (k + 1)` and `a < 2 ^ k`. -/
theorem gf2ShiftMod_lt_pow {k f a : Nat} (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1)) (ha : a < 2 ^ k) :
    gf2ShiftMod k f a < 2 ^ k := by
  dsimp only [gf2ShiftMod]; split_ifs with hge
  · exact gf2Xor_cancel_top_bit hge (by rw [Nat.pow_succ]; omega) hf1 hf2
  · omega

/-- Under `AdjoinRoot.mk (natToGF2Poly f)`, `gf2ShiftMod k f a` multiplies by `X`. -/
theorem adjoinRoot_mk_gf2ShiftMod (k f a : Nat) : AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (gf2ShiftMod k f a)) =
      AdjoinRoot.mk (natToGF2Poly f) (Polynomial.X * natToGF2Poly a) := by
  have h2a : natToGF2Poly (2 * a) = Polynomial.X * natToGF2Poly a := by
    rw [natToGF2Poly_eq (2 * a)]; simp [Nat.mul_mod_right, Nat.mul_div_right a (by decide : 0 < 2)]
  dsimp only [gf2ShiftMod]; split_ifs
  · rw [natToGF2Poly_gf2Xor, h2a, map_add, AdjoinRoot.mk_self, add_zero]
  · rw [h2a]

/-- Russian-peasant loop computing `(acc + a * b) mod f` in `steps` iterations over `𝔽₂[X] / (f)`. -/
def gf2MulModAux (k f : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | steps + 1, acc, a, b =>
      let acc' := if b % 2 = 1 then gf2Xor acc a else acc; gf2MulModAux k f steps acc' (gf2ShiftMod k f a) (b / 2)

/-- Register-width multiplication in `𝔽₂[X] / (f)` (`k` iterations, all intermediates `< 2^(k+1)`). -/
def gf2MulMod (k f a b : Nat) : Nat :=
  gf2MulModAux k f k 0 a b

/-- `gf2MulModAux` preserves the register bound `< 2 ^ k`. -/
theorem gf2MulModAux_lt_pow {k f : Nat} (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1)) :
    ∀ (steps acc a b : Nat), acc < 2 ^ k → a < 2 ^ k → gf2MulModAux k f steps acc a b < 2 ^ k
  | 0, _, _, _, hacc, _ => hacc
  | steps + 1, acc, a, b, hacc, ha => by
      dsimp only [gf2MulModAux]
      refine gf2MulModAux_lt_pow hf1 hf2 steps _ _ (b / 2) ?_ (gf2ShiftMod_lt_pow hf1 hf2 ha); split_ifs
      · exact gf2Xor_lt_pow hacc ha
      · exact hacc

/-- `gf2MulMod` preserves `< 2 ^ k` whenever `2 ^ k ≤ f < 2 ^ (k + 1)` and `a < 2 ^ k`. -/
theorem gf2MulMod_lt_pow {k f a b : Nat} (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1)) (ha : a < 2 ^ k) :
    gf2MulMod k f a b < 2 ^ k :=
  gf2MulModAux_lt_pow hf1 hf2 k 0 a b (Nat.pow_pos (by decide)) ha

/-- Loop invariant for `gf2MulModAux` inside `AdjoinRoot (natToGF2Poly f)`. -/
theorem adjoinRoot_mk_gf2MulModAux (k f : Nat) : ∀ (steps acc a b : Nat), b < 2 ^ steps →
      AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (gf2MulModAux k f steps acc a b)) =
        AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly acc) +
          AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a) *
            AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly b)
  | 0, acc, _, b, hb => by
      have hb0 : b = 0 := by simpa using hb
      subst hb0; simp [gf2MulModAux]
  | steps + 1, acc, a, b, hb => by
      dsimp only [gf2MulModAux]
      have hdiv_lt : b / 2 < 2 ^ steps := by rw [Nat.pow_succ] at hb; omega
      rw [adjoinRoot_mk_gf2MulModAux k f steps _ _ (b / 2) hdiv_lt, adjoinRoot_mk_gf2ShiftMod]
      rw [natToGF2Poly_eq b, map_add, map_mul, map_mul]; have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hb_mod with h0 | h1
      · simp [h0]; ring
      · simp only [h1, ↓reduceIte, natToGF2Poly_gf2Xor, map_add, Nat.cast_one, map_one]; ring

/-- `gf2MulMod k f a b` agrees exactly with multiplication in `AdjoinRoot (natToGF2Poly f)`. -/
theorem adjoinRoot_mk_gf2MulMod {k f a b : Nat} (hb : b < 2 ^ k) :
    AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (gf2MulMod k f a b)) =
      AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a) *
        AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly b) := by
  dsimp only [gf2MulMod]; rw [adjoinRoot_mk_gf2MulModAux k f k 0 a b hb]; simp

/-- Iterative register-width exponentiation `a ^ e` in `𝔽₂[X] / (f)`. -/
def gf2PowMod (k f a : Nat) : Nat → Nat
  | 0 => if k = 0 then 0 else 1
  | e + 1 => gf2MulMod k f (gf2PowMod k f a e) a

/-- `gf2PowMod` preserves `< 2 ^ k` whenever `1 ≤ k` and `2 ^ k ≤ f < 2 ^ (k + 1)`. -/
theorem gf2PowMod_lt_pow {k f a : Nat} (hk : 1 ≤ k) (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1)) :
    ∀ e : Nat, gf2PowMod k f a e < 2 ^ k
  | 0 => by
      dsimp only [gf2PowMod]; have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]; have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
  | e + 1 => gf2MulMod_lt_pow hf1 hf2 (gf2PowMod_lt_pow hk hf1 hf2 e)

/-- `gf2PowMod k f a e` agrees with `(AdjoinRoot.mk _ (natToGF2Poly a)) ^ e`. -/
theorem adjoinRoot_mk_gf2PowMod {k f a : Nat} (hk : 1 ≤ k) (ha : a < 2 ^ k) : ∀ e : Nat,
      AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (gf2PowMod k f a e)) =
        (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a)) ^ e
  | 0 => by
      dsimp only [gf2PowMod]; have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]; rw [natToGF2Poly_eq 1]; simp
  | e + 1 => by
      dsimp only [gf2PowMod]; rw [adjoinRoot_mk_gf2MulMod ha, adjoinRoot_mk_gf2PowMod hk ha e, pow_succ]

/-- Linear search in `[1, 2^k)` for the multiplicative inverse of `a` in `𝔽₂[X] / (f)`. -/
def gf2InvMod (k f a : Nat) : Nat :=
  (List.range (2 ^ k)).find? (fun b => decide (1 ≤ b ∧ gf2MulMod k f a b = 1)) |>.getD 0

/-- Bitwise Euclidean polynomial remainder `a mod g` over `𝔽₂[X]`. -/
def gf2PolyRem (a g : Nat) : Nat :=
  if hg : g = 0 then a
  else if hlt : a = 0 ∨ Nat.log2 a < Nat.log2 g then a
  else
    let shift := Nat.log2 a - Nat.log2 g; gf2PolyRem (gf2Xor a (g * 2 ^ shift)) g
termination_by a
decreasing_by
  have ha0 : a ≠ 0 := fun h => hlt (Or.inl h)
  have hlog_ge : Nat.log2 g ≤ Nat.log2 a := by have : ¬ Nat.log2 a < Nat.log2 g := fun h => hlt (Or.inr h); omega
  have hgs_lo : 2 ^ Nat.log2 a ≤ g * 2 ^ (Nat.log2 a - Nat.log2 g) := by
    have h1 := Nat.log2_self_le hg
    calc
      2 ^ Nat.log2 a = 2 ^ Nat.log2 g * 2 ^ (Nat.log2 a - Nat.log2 g) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hlog_ge]
      _ ≤ g * 2 ^ (Nat.log2 a - Nat.log2 g) := Nat.mul_le_mul_right _ h1
  have hgs_hi : g * 2 ^ (Nat.log2 a - Nat.log2 g) < 2 ^ (Nat.log2 a + 1) := by
    have h1 := lt_pow_succ_log2 g
    calc
      g * 2 ^ (Nat.log2 a - Nat.log2 g)
        < 2 ^ (Nat.log2 g + 1) * 2 ^ (Nat.log2 a - Nat.log2 g) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
      _ = 2 ^ (Nat.log2 a + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have ha_lo : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha0; have ha_hi : a < 2 ^ (Nat.log2 a + 1) := lt_pow_succ_log2 a
  have hxor_lt : gf2Xor a (g * 2 ^ (Nat.log2 a - Nat.log2 g)) < 2 ^ Nat.log2 a :=
    gf2Xor_cancel_top_bit ha_lo ha_hi hgs_lo hgs_hi
  omega

/-- Multiplication by `2 ^ s` shifts a `ZMod 2` polynomial by `X ^ s`. -/
theorem natToGF2Poly_mul_pow2 (g : Nat) : ∀ s : Nat, natToGF2Poly (g * 2 ^ s) = natToGF2Poly g * Polynomial.X ^ s
  | 0 => by simp
  | s + 1 => by
      rw [Nat.pow_succ, ← Nat.mul_assoc, natToGF2Poly_eq (g * 2 ^ s * 2)]
      simp only [Nat.mul_mod_left, Nat.cast_zero, map_zero, zero_add, Nat.mul_div_left _ (by decide : 0 < 2)]
      rw [natToGF2Poly_mul_pow2 g s, pow_succ]; ring

private theorem poly_add_mul_mod_self {K : Type*} [Field K] (a g q : Polynomial K) : (a + g * q) % g = a % g := by
  by_cases hg : g = 0
  · subst hg; simp
  · have hdiv1 := EuclideanDomain.div_add_mod (a + g * q) g
    have hdiv2 := EuclideanDomain.div_add_mod a g
    have hdiff : (a + g * q) % g - a % g = g * (a / g + q - (a + g * q) / g) := by linear_combination hdiv1 - hdiv2
    by_contra hne; have hsub_ne : (a + g * q) % g - a % g ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : ((a + g * q) % g - a % g).degree < g.degree :=
      (Polynomial.degree_sub_le _ _).trans_lt
        (max_lt (Polynomial.degree_mod_lt _ hg) (Polynomial.degree_mod_lt _ hg))
    have hq_ne : a / g + q - (a + g * q) / g ≠ 0 := by intro hz; rw [hz, mul_zero] at hdiff; exact hsub_ne hdiff
    have hdeg_ge : g.degree ≤ ((a + g * q) % g - a % g).degree := by
      rw [hdiff, Polynomial.degree_mul]
      have h0 : (0 : WithBot Nat) ≤ (a / g + q - (a + g * q) / g).degree := by
        rw [Polynomial.degree_eq_natDegree hq_ne]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      calc
        g.degree = g.degree + 0 := (add_zero _).symm
        _ ≤ g.degree + (a / g + q - (a + g * q) / g).degree := add_le_add le_rfl h0
    exact not_lt_of_ge hdeg_ge hdeg_lt

/-- `gf2PolyRem a g` agrees with Euclidean remainder `%` in `Polynomial (ZMod 2)` when `g ≠ 0`. -/
theorem natToGF2Poly_gf2PolyRem (a g : Nat) (hg : g ≠ 0) :
    natToGF2Poly (gf2PolyRem a g) = natToGF2Poly a % natToGF2Poly g := by
  have hg_poly : natToGF2Poly g ≠ 0 := mt natToGF2Poly_eq_zero_iff.mp hg
  induction a using Nat.strong_induction_on with
  | h a ih =>
      unfold gf2PolyRem; simp only [hg, ↓reduceDIte]; split_ifs with hlt
      · refine ((Polynomial.mod_eq_self_iff hg_poly).mpr ?_).symm
        rcases hlt with rfl | hlog
        · simp [Polynomial.degree_eq_natDegree hg_poly]
        · rcases eq_or_ne a 0 with rfl | ha0
          · simp [Polynomial.degree_eq_natDegree hg_poly]
          · have ha_poly : natToGF2Poly a ≠ 0 := mt natToGF2Poly_eq_zero_iff.mp ha0
            rw [Polynomial.degree_eq_natDegree ha_poly, Polynomial.degree_eq_natDegree hg_poly,
              natToGF2Poly_natDegree ha0, natToGF2Poly_natDegree hg]
            exact WithBot.coe_lt_coe.mpr hlog
      · have ha0 : a ≠ 0 := fun h => hlt (Or.inl h)
        have hlog_ge : Nat.log2 g ≤ Nat.log2 a := by
          have : ¬ Nat.log2 a < Nat.log2 g := fun h => hlt (Or.inr h); omega
        let s := Nat.log2 a - Nat.log2 g
        have hgs_lo : 2 ^ Nat.log2 a ≤ g * 2 ^ s := by
          have h1 := Nat.log2_self_le hg
          calc
            2 ^ Nat.log2 a = 2 ^ Nat.log2 g * 2 ^ s := by rw [← Nat.pow_add, Nat.add_sub_of_le hlog_ge]
            _ ≤ g * 2 ^ s := Nat.mul_le_mul_right _ h1
        have hgs_hi : g * 2 ^ s < 2 ^ (Nat.log2 a + 1) := by
          have h1 := lt_pow_succ_log2 g
          calc
            g * 2 ^ s < 2 ^ (Nat.log2 g + 1) * 2 ^ s :=
              Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
            _ = 2 ^ (Nat.log2 a + 1) := by rw [← Nat.pow_add]; congr 1; omega
        have hdec : gf2Xor a (g * 2 ^ s) < a :=
          Nat.lt_of_lt_of_le
            (gf2Xor_cancel_top_bit (Nat.log2_self_le ha0) (lt_pow_succ_log2 a) hgs_lo hgs_hi) (Nat.log2_self_le ha0)
        rw [ih _ hdec, natToGF2Poly_gf2Xor, natToGF2Poly_mul_pow2]
        exact poly_add_mul_mod_self (natToGF2Poly a) (natToGF2Poly g) (Polynomial.X ^ s)

/-- `gf2PolyRem a g = 0` holds iff `natToGF2Poly g ∣ natToGF2Poly a` (when `g ≠ 0`). -/
theorem gf2PolyRem_eq_zero_iff {a g : Nat} (hg : g ≠ 0) : gf2PolyRem a g = 0 ↔ natToGF2Poly g ∣ natToGF2Poly a := by
  rw [← EuclideanDomain.mod_eq_zero, ← natToGF2Poly_gf2PolyRem a g hg, natToGF2Poly_eq_zero_iff]

/-- Computable irreducibility test for a degree-`k` polynomial `f` over `𝔽₂`. -/
def gf2IsIrred (k f : Nat) : Bool :=
  decide (1 ≤ k ∧ 2 ^ k ≤ f ∧ f < 2 ^ (k + 1)) &&
    (List.range (2 ^ k)).all (fun g => decide (g < 2 ∨ gf2PolyRem f g ≠ 0))

/-- Exact soundness and completeness of `gf2IsIrred k f`. -/
theorem gf2IsIrred_eq_true_iff (k f : Nat) : gf2IsIrred k f = true ↔
      1 ≤ k ∧ (natToGF2Poly f).natDegree = k ∧ Irreducible (natToGF2Poly f) := by
  dsimp only [gf2IsIrred]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hk, hf1, hf2⟩, hall⟩
    have hdegf := (natToGF2Poly_natDegree_eq_iff k f).mpr ⟨hf1, hf2⟩
    have hf_ne : natToGF2Poly f ≠ 0 := mt natToGF2Poly_eq_zero_iff.mp hdegf.2; refine ⟨hk, hdegf.1, ?_⟩
    rw [irreducible_iff]; refine ⟨?_, fun a b hab => ?_⟩
    · intro hu; have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf_ne)
      have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf_ne)
      have hsum : a.natDegree + b.natDegree = k := by rw [← hdegf.1, hab, Polynomial.natDegree_mul ha_ne hb_ne]
      by_cases ha0 : a.natDegree = 0
      · left; rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha_ne, ha0]; rfl
      · by_cases hb0 : b.natDegree = 0
        · right; rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb_ne, hb0]; rfl
        · exfalso
          have ha_lt : a.natDegree < k := by omega
          let g := gf2PolyToNat a; have hg_eq : natToGF2Poly g = a := natToGF2Poly_gf2PolyToNat a
          have hg_lt : g < 2 ^ k := gf2PolyToNat_lt_pow (Or.inr ha_lt)
          have hg_ge2 : ¬ g < 2 := by
            intro hlt2; have hg0 : g ≠ 0 := fun hz => ha_ne (by rw [← hg_eq, hz, natToGF2Poly_zero])
            have hg1 : g = 1 := by omega
            have hdeg_g : (natToGF2Poly g).natDegree = 0 := by rw [natToGF2Poly_natDegree hg0, hg1]; rfl
            rw [hg_eq] at hdeg_g; exact ha0 hdeg_g
          have hrem := (hall g hg_lt).resolve_left hg_ge2
          have hdvd : natToGF2Poly g ∣ natToGF2Poly f := ⟨b, by rw [hg_eq, hab]⟩
          exact hrem ((gf2PolyRem_eq_zero_iff (by omega)).mpr hdvd)
  · rintro ⟨hk, hdeg, hirred⟩
    have hf_ne : natToGF2Poly f ≠ 0 := hirred.ne_zero
    have hf0 : f ≠ 0 := fun hz => hf_ne (by rw [hz, natToGF2Poly_zero])
    have hbounds := (natToGF2Poly_natDegree_eq_iff k f).mp ⟨hdeg, hf0⟩
    refine ⟨⟨hk, hbounds.1, hbounds.2⟩, fun g hg => ?_⟩
    by_cases hg2 : g < 2
    · exact Or.inl hg2
    · right
      intro hrem; have hg0 : g ≠ 0 := by omega
      obtain ⟨q, hq⟩ := (gf2PolyRem_eq_zero_iff hg0).mp hrem
      have hdeg_g_pos : 1 ≤ (natToGF2Poly g).natDegree := by
        rw [natToGF2Poly_natDegree hg0]; exact (Nat.le_log2 hg0).mpr (by omega)
      have hdeg_g_lt : (natToGF2Poly g).natDegree < k :=
        (natToGF2Poly_natDegree_lt_iff hg0).mpr hg
      rcases hirred.isUnit_or_isUnit hq with hug | huq
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hug; omega
      · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit huq
        have hq_ne : q ≠ 0 := huq.ne_zero; have hg_poly_ne : natToGF2Poly g ≠ 0 := mt natToGF2Poly_eq_zero_iff.mp hg0
        have hadd := congrArg Polynomial.natDegree hq
        rw [hdeg, Polynomial.natDegree_mul hg_poly_ne hq_ne, hq0, add_zero] at hadd; omega

/-- Explicit bijection `Fin (2 ^ k) ≃ AdjoinRoot (natToGF2Poly f)` for any nonzero degree-`k` polynomial `f` over
`ZMod 2`. -/
noncomputable def finPowEquivAdjoinRoot (k f : Nat) (hf_deg : (natToGF2Poly f).natDegree = k) (hf0 : f ≠ 0) :
    Fin (2 ^ k) ≃ AdjoinRoot (natToGF2Poly f) where
  toFun a := AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a.val)
  invFun x :=
    let r := Quotient.out x % natToGF2Poly f
    ⟨gf2PolyToNat r, gf2PolyToNat_lt_pow (by
      have hf_ne : natToGF2Poly f ≠ 0 := mt natToGF2Poly_eq_zero_iff.mp hf0; rcases eq_or_ne r 0 with hr0 | hr_ne
      · exact Or.inl hr0
      · right
        have hlt := Polynomial.degree_mod_lt (Quotient.out x) hf_ne
        rw [Polynomial.degree_eq_natDegree hr_ne, Polynomial.degree_eq_natDegree hf_ne, hf_deg] at hlt
        exact WithBot.coe_lt_coe.mp hlt)⟩
  left_inv a := by
    apply Fin.ext; dsimp only; have hf_ne : natToGF2Poly f ≠ 0 := mt natToGF2Poly_eq_zero_iff.mp hf0
    have hq_eq : AdjoinRoot.mk (natToGF2Poly f)
        (Quotient.out (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a.val))) =
        AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a.val) :=
      Quotient.out_eq _
    have hdvd : natToGF2Poly f ∣
        Quotient.out (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a.val)) - natToGF2Poly a.val :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq_eq)
    have hmod_eq :
        Quotient.out (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a.val)) % natToGF2Poly f =
          natToGF2Poly a.val % natToGF2Poly f := by
      obtain ⟨c, hc⟩ := hdvd
      have hrew : Quotient.out (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a.val)) =
          natToGF2Poly a.val + natToGF2Poly f * c := by
        calc
          Quotient.out (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a.val))
            = natToGF2Poly a.val +
                (Quotient.out (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly a.val)) -
                  natToGF2Poly a.val) := by ring
          _ = natToGF2Poly a.val + natToGF2Poly f * c := by rw [hc]
      rw [hrew]; exact poly_add_mul_mod_self _ _ _
    have hmod_self : natToGF2Poly a.val % natToGF2Poly f = natToGF2Poly a.val := by
      refine (Polynomial.mod_eq_self_iff hf_ne).mpr ?_; rcases eq_or_ne a.val 0 with ha0 | ha0
      · simp [ha0, Polynomial.degree_eq_natDegree hf_ne]
      · have hap : natToGF2Poly a.val ≠ 0 := mt natToGF2Poly_eq_zero_iff.mp ha0
        rw [Polynomial.degree_eq_natDegree hap, Polynomial.degree_eq_natDegree hf_ne, hf_deg]
        exact WithBot.coe_lt_coe.mpr ((natToGF2Poly_natDegree_lt_iff ha0).mpr a.isLt)
    rw [hmod_eq, hmod_self, gf2PolyToNat_natToGF2Poly]
  right_inv x := by
    dsimp only; rw [natToGF2Poly_gf2PolyToNat]
    have hmod : AdjoinRoot.mk (natToGF2Poly f) (Quotient.out x % natToGF2Poly f) =
        AdjoinRoot.mk (natToGF2Poly f) (Quotient.out x) := by
      have hdiv := EuclideanDomain.div_add_mod (Quotient.out x) (natToGF2Poly f)
      have h := congrArg (AdjoinRoot.mk (natToGF2Poly f)) hdiv
      simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] at h; exact h
    rw [hmod]; exact Quotient.out_eq x

/-- When `natToGF2Poly f` is irreducible of degree `k ≥ 1`, `AdjoinRoot (natToGF2Poly f)` is a finite field of
characteristic `2` and cardinality `2 ^ k`. -/
theorem adjoinRoot_card_and_char2 {k f : Nat}
    (hf_deg : (natToGF2Poly f).natDegree = k) (hf_irred : Irreducible (natToGF2Poly f)) :
    let hf0 : f ≠ 0 := fun h => hf_irred.ne_zero (by rw [h, natToGF2Poly_zero])
    let _ : Fact (Irreducible (natToGF2Poly f)) := ⟨hf_irred⟩
    let _ : Fintype (AdjoinRoot (natToGF2Poly f)) :=
      Fintype.ofEquiv (Fin (2 ^ k)) (finPowEquivAdjoinRoot k f hf_deg hf0)
    Fintype.card (AdjoinRoot (natToGF2Poly f)) = 2 ^ k ∧
      CharP (AdjoinRoot (natToGF2Poly f)) 2 := by
  have hf0 : f ≠ 0 := fun h => hf_irred.ne_zero (by rw [h, natToGF2Poly_zero])
  have : Fact (Irreducible (natToGF2Poly f)) := ⟨hf_irred⟩; let e := finPowEquivAdjoinRoot k f hf_deg hf0
  let _ : Fintype (AdjoinRoot (natToGF2Poly f)) := Fintype.ofEquiv (Fin (2 ^ k)) e; refine ⟨?_, ?_⟩
  · rw [Fintype.card_congr e.symm, Fintype.card_fin]
  · exact charP_of_injective_algebraMap
      (algebraMap (ZMod 2) (AdjoinRoot (natToGF2Poly f))).injective 2

/-- Correctness of `gf2InvMod`: for irreducible `f` of degree `k ≥ 1` and nonzero `a < 2^k`, `gf2InvMod k f a < 2^k`
and `gf2MulMod k f a (gf2InvMod k f a) = 1`. -/
theorem gf2InvMod_spec {k f a : Nat} (hk : 1 ≤ k) (hf_deg : (natToGF2Poly f).natDegree = k)
    (hf_irred : Irreducible (natToGF2Poly f)) (ha0 : 1 ≤ a) (ha : a < 2 ^ k) :
    1 ≤ gf2InvMod k f a ∧ gf2InvMod k f a < 2 ^ k ∧ gf2MulMod k f a (gf2InvMod k f a) = 1 := by
  have hf0 : f ≠ 0 := fun h => hf_irred.ne_zero (by rw [h, natToGF2Poly_zero])
  have hbounds := (natToGF2Poly_natDegree_eq_iff k f).mp ⟨hf_deg, hf0⟩
  have : Fact (Irreducible (natToGF2Poly f)) := ⟨hf_irred⟩; let e := finPowEquivAdjoinRoot k f hf_deg hf0
  have ha_ne : e ⟨a, ha⟩ ≠ 0 := by
    intro hz
    have h0 : e ⟨0, Nat.pow_pos (by decide)⟩ = 0 := by
      change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly 0) = 0; simp
    have hinj := e.injective (hz.trans h0.symm); have : a = 0 := congrArg Fin.val hinj; omega
  let invElem : Fin (2 ^ k) := e.symm (e ⟨a, ha⟩)⁻¹
  have hmul_one : gf2MulMod k f a invElem.val = 1 := by
    have h1lt : 1 < 2 ^ k := by have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
    have heq : e ⟨gf2MulMod k f a invElem.val, gf2MulMod_lt_pow hbounds.1 hbounds.2 ha⟩ =
        e ⟨1, h1lt⟩ := by
      change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (gf2MulMod k f a invElem.val)) =
        AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly 1)
      rw [adjoinRoot_mk_gf2MulMod invElem.isLt]
      have hinv : AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly invElem.val) = (e ⟨a, ha⟩)⁻¹ :=
        e.apply_symm_apply (e ⟨a, ha⟩)⁻¹
      rw [hinv]; change e ⟨a, ha⟩ * (e ⟨a, ha⟩)⁻¹ = AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly 1)
      rw [mul_inv_cancel₀ ha_ne, natToGF2Poly_eq 1]; simp
    exact congrArg Fin.val (e.injective heq)
  have hinv_pos : 1 ≤ invElem.val := by
    by_contra h0; have hinv0 : invElem.val = 0 := by omega
    rw [hinv0] at hmul_one
    have hz : gf2MulMod k f a 0 = 0 := by
      have h0lt : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have heq : e ⟨gf2MulMod k f a 0, gf2MulMod_lt_pow hbounds.1 hbounds.2 ha⟩ =
          e ⟨0, h0lt⟩ := by
        change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (gf2MulMod k f a 0)) =
          AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly 0)
        rw [adjoinRoot_mk_gf2MulMod h0lt]; simp
      exact congrArg Fin.val (e.injective heq)
    omega
  have hex : ∃ b ∈ List.range (2 ^ k), decide (1 ≤ b ∧ gf2MulMod k f a b = 1) = true :=
    ⟨invElem.val, List.mem_range.mpr invElem.isLt, decide_eq_true ⟨hinv_pos, hmul_one⟩⟩
  cases hfind : (List.range (2 ^ k)).find? (fun b => decide (1 ≤ b ∧ gf2MulMod k f a b = 1)) with
  | none => rcases hex with ⟨b, hmem, hsat⟩; exact absurd ((List.find?_eq_none.mp hfind) b hmem) (by simp [hsat])
  | some b =>
      have hmem := List.mem_of_find?_eq_some hfind; have hsat := List.find?_some hfind; rw [decide_eq_true_eq] at hsat
      dsimp only [gf2InvMod]; rw [hfind]; exact ⟨hsat.1, List.mem_range.mp hmem, hsat.2⟩

/-- Computable primitivity test for `ω ∈ [1, 2^k)` in `𝔽₂[X] / (f)`. -/
def gf2IsPrimitive (k f ω : Nat) : Bool :=
  decide (1 ≤ k ∧ 1 ≤ ω ∧ ω < 2 ^ k) &&
    (List.range (2 ^ k - 1)).all (fun t => decide (t = 0 ∨ gf2PowMod k f ω t ≠ 1))

/-- Exact equivalence between `gf2IsPrimitive k f ω = true` and `ω` having multiplicative order `2 ^ k - 1` in
`(AdjoinRoot (natToGF2Poly f))ˣ`. -/
theorem gf2IsPrimitive_eq_true_iff {k f ω : Nat} (hk : 1 ≤ k)
    (hf_deg : (natToGF2Poly f).natDegree = k) (hf_irred : Irreducible (natToGF2Poly f))
    (hω1 : 1 ≤ ω) (hω2 : ω < 2 ^ k) [Fact (Irreducible (natToGF2Poly f))] (u : (AdjoinRoot (natToGF2Poly f))ˣ)
    (hu : (u : AdjoinRoot (natToGF2Poly f)) =
      AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly ω)) :
    gf2IsPrimitive k f ω = true ↔ orderOf u = 2 ^ k - 1 := by
  classical
  have hf0 : f ≠ 0 := fun h => hf_irred.ne_zero (by rw [h, natToGF2Poly_zero])
  have hbounds := (natToGF2Poly_natDegree_eq_iff k f).mp ⟨hf_deg, hf0⟩; let e := finPowEquivAdjoinRoot k f hf_deg hf0
  let _ : Fintype (AdjoinRoot (natToGF2Poly f)) := Fintype.ofEquiv (Fin (2 ^ k)) e
  have h1lt : 1 < 2 ^ k := by have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; omega
  have hpow_iff : ∀ t : Nat, gf2PowMod k f ω t = 1 ↔ u ^ t = 1 := by
    intro t
    have hmk : e ⟨gf2PowMod k f ω t, gf2PowMod_lt_pow hk hbounds.1 hbounds.2 t⟩ =
        ((u ^ t : (AdjoinRoot (natToGF2Poly f))ˣ) : AdjoinRoot (natToGF2Poly f)) := by
      change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (gf2PowMod k f ω t)) =
        ((u ^ t : (AdjoinRoot (natToGF2Poly f))ˣ) : AdjoinRoot (natToGF2Poly f))
      rw [adjoinRoot_mk_gf2PowMod hk hω2 t, Units.val_pow_eq_pow_val, hu]
    have he1 : e ⟨1, h1lt⟩ = 1 := by
      change AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly 1) = 1; rw [natToGF2Poly_eq 1]; simp
    constructor
    · intro h; apply Units.ext; rw [Units.val_one, ← hmk, ← he1]; congr 1; exact Fin.ext h
    · intro h
      have hcoe : ((u ^ t : (AdjoinRoot (natToGF2Poly f))ˣ) : AdjoinRoot (natToGF2Poly f)) = 1 := by
        rw [h, Units.val_one]
      rw [← hmk, ← he1] at hcoe; exact congrArg Fin.val (e.injective hcoe)
  have hcardK : Fintype.card (AdjoinRoot (natToGF2Poly f)) = 2 ^ k := by
    rw [Fintype.card_congr e.symm, Fintype.card_fin]
  have hcardU : Fintype.card (AdjoinRoot (natToGF2Poly f))ˣ = 2 ^ k - 1 := by
    rw [Fintype.card_units (AdjoinRoot (natToGF2Poly f)), hcardK]
  have hdvd : orderOf u ∣ 2 ^ k - 1 := by rw [← hcardU]; exact orderOf_dvd_card
  have hpos_ord : 0 < orderOf u := orderOf_pos u
  have hle_ord : orderOf u ≤ 2 ^ k - 1 := Nat.le_of_dvd (by omega) hdvd; dsimp only [gf2IsPrimitive]
  simp only [hk, hω1, hω2, and_self, decide_true, Bool.true_and, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hall
    by_contra hne; have hlt : orderOf u < 2 ^ k - 1 := by omega
    have hne1 := (hall (orderOf u) hlt).resolve_left (by omega)
    exact hne1 ((hpow_iff (orderOf u)).mpr (pow_orderOf_eq_one u))
  · intro hord t ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · right
      intro h1; have hu1 : u ^ t = 1 := (hpow_iff t).mp h1; have hd : orderOf u ∣ t := orderOf_dvd_of_pow_eq_one hu1
      have hge : orderOf u ≤ t := Nat.le_of_dvd (by omega) hd; omega

/-- **Unconditional Existence of Bit-Encoded Primitive Irreducible Polynomials:** For every `k ≥ 1`, there exist `f ∈
[2^k, 2^(k+1))` and `ω ∈ [1, 2^k)` passing both `gf2IsIrred k f = true` and `gf2IsPrimitive k f ω = true`. -/
theorem exists_gf2_irred_and_primitive {k : Nat} (hk : 1 ≤ k) :
    ∃ f ω : Nat, gf2IsIrred k f = true ∧ gf2IsPrimitive k f ω = true := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let K := GaloisField 2 k; have hk0 : k ≠ 0 := by omega
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ k := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk0
  obtain ⟨ωK, hωK_ord⟩ := exists_primitive_unit K
  have : Algebra.IsIntegral (ZMod 2) K := Algebra.IsIntegral.of_finite (ZMod 2) K
  have hint : IsIntegral (ZMod 2) (ωK : K) := Algebra.IsIntegral.isIntegral (ωK : K)
  let p : Polynomial (ZMod 2) := minpoly (ZMod 2) (ωK : K); have hp_irred : Irreducible p := minpoly.irreducible hint
  let f := gf2PolyToNat p; have hf_eq : natToGF2Poly f = p := natToGF2Poly_gf2PolyToNat p
  have hf0 : f ≠ 0 := fun h => hp_irred.ne_zero (by rw [← hf_eq, h, natToGF2Poly_zero])
  have : Fact (Irreducible p) := ⟨hp_irred⟩
  have hpaeval : p.eval₂ (algebraMap (ZMod 2) K) (ωK : K) = 0 := by
    simpa [p, Polynomial.aeval_def] using minpoly.aeval (ZMod 2) (ωK : K)
  let φ : AdjoinRoot p →+* K := AdjoinRoot.lift (algebraMap (ZMod 2) K) (ωK : K) hpaeval
  have hφ_root : φ (AdjoinRoot.root p) = (ωK : K) := AdjoinRoot.lift_root hpaeval
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_surj : Function.Surjective φ := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero]⟩
    · let ux : Kˣ := Units.mk0 x hx
      have hmem : ux ∈ Subgroup.zpowers ωK := by
        have hcard_eq : Nat.card (Subgroup.zpowers ωK) = Nat.card Kˣ := by
          rw [Nat.card_zpowers, hωK_ord, Nat.card_eq_fintype_card]
        have htop : Subgroup.zpowers ωK = ⊤ :=
          Subgroup.eq_top_of_card_eq _ hcard_eq
        rw [htop]; trivial
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨z, hz⟩
      have hord_pos : (0 : ℤ) < (orderOf ωK : ℤ) := Int.natCast_pos.mpr (orderOf_pos ωK)
      let t : Nat := (z % (orderOf ωK : ℤ)).toNat
      have ht : ωK ^ t = ux := by
        have hnonneg : 0 ≤ z % (orderOf ωK : ℤ) := Int.emod_nonneg z (ne_of_gt hord_pos)
        have hmod : ωK ^ z = ωK ^ (z % (orderOf ωK : ℤ)) := (zpow_mod_orderOf ωK z).symm
        have hcast : (t : ℤ) = z % (orderOf ωK : ℤ) := Int.toNat_of_nonneg hnonneg
        rw [← zpow_natCast, hcast, ← hmod, hz]
      refine ⟨(AdjoinRoot.root p) ^ t, ?_⟩; rw [map_pow, hφ_root]; have hcoe := congrArg (Units.val : Kˣ → K) ht
      simpa [ux, Units.val_pow_eq_pow_val] using hcoe
  have hφ_bij : Function.Bijective φ := ⟨hφ_inj, hφ_surj⟩
  let eFin := finPowEquivAdjoinRoot p.natDegree f (by rw [hf_eq]) hf0
  let _ : Fintype (AdjoinRoot (natToGF2Poly f)) := Fintype.ofEquiv (Fin (2 ^ p.natDegree)) eFin
  have hcard_eq : 2 ^ p.natDegree = 2 ^ k := by
    have h1 : Fintype.card (AdjoinRoot (natToGF2Poly f)) = 2 ^ p.natDegree := by
      rw [Fintype.card_congr eFin.symm, Fintype.card_fin]
    have h2 : Fintype.card (AdjoinRoot (natToGF2Poly f)) = Fintype.card K := by
      let eCast : AdjoinRoot (natToGF2Poly f) ≃ AdjoinRoot p := by rw [hf_eq]
      exact Fintype.card_congr (eCast.trans (Equiv.ofBijective φ hφ_bij))
    omega
  have hp_deg : p.natDegree = k := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard_eq
  have hf_deg : (natToGF2Poly f).natDegree = k := by rw [hf_eq, hp_deg]
  have hf_irred_nat : Irreducible (natToGF2Poly f) := by rw [hf_eq]; exact hp_irred
  let rMod : Polynomial (ZMod 2) := Polynomial.X % p; let ω := gf2PolyToNat rMod
  have hω_lt : ω < 2 ^ k := gf2PolyToNat_lt_pow (by
    rcases eq_or_ne rMod 0 with hr0 | hr_ne
    · exact Or.inl hr0
    · right
      have hlt := Polynomial.degree_mod_lt Polynomial.X hp_irred.ne_zero
      rw [Polynomial.degree_eq_natDegree hr_ne, Polynomial.degree_eq_natDegree hp_irred.ne_zero, hp_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt)
  have hω_mk : AdjoinRoot.mk p (natToGF2Poly ω) = AdjoinRoot.root p := by
    rw [natToGF2Poly_gf2PolyToNat]; have hdiv := EuclideanDomain.div_add_mod Polynomial.X p
    have h := congrArg (AdjoinRoot.mk p) hdiv
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] at h; exact h
  have hω_pos : 1 ≤ ω := by
    by_contra h0; have hω0 : ω = 0 := by omega
    rw [hω0, natToGF2Poly_zero, map_zero] at hω_mk; have hφ0 := congrArg φ hω_mk
    rw [map_zero, hφ_root] at hφ0; exact ωK.ne_zero hφ0.symm
  have hφ_ω : φ (AdjoinRoot.mk p (natToGF2Poly ω)) = (ωK : K) := by rw [hω_mk, hφ_root]
  have hirred_bool : gf2IsIrred k f = true :=
    (gf2IsIrred_eq_true_iff k f).mpr ⟨hk, hf_deg, hf_irred_nat⟩
  have hprim_bool : gf2IsPrimitive k f ω = true := by
    dsimp only [gf2IsPrimitive]
    simp only [hk, hω_pos, hω_lt, and_self, decide_true, Bool.true_and, List.all_eq_true,
      List.mem_range, decide_eq_true_eq]
    intro t ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · right
      intro hpow1
      have hmk1 : AdjoinRoot.mk p (natToGF2Poly (gf2PowMod k f ω t)) = 1 := by rw [hpow1, natToGF2Poly_eq 1]; simp
      have hmk2 : AdjoinRoot.mk p (natToGF2Poly (gf2PowMod k f ω t)) =
          (AdjoinRoot.mk p (natToGF2Poly ω)) ^ t := by
        have hsub : ∀ {q : Polynomial (ZMod 2)}, natToGF2Poly f = q →
            AdjoinRoot.mk q (natToGF2Poly (gf2PowMod k f ω t)) =
              (AdjoinRoot.mk q (natToGF2Poly ω)) ^ t := by
          intro q hq; subst hq; exact adjoinRoot_mk_gf2PowMod hk hω_lt t
        exact hsub hf_eq
      have hφt : (ωK : K) ^ t = 1 := by
        calc
          (ωK : K) ^ t = (φ (AdjoinRoot.mk p (natToGF2Poly ω))) ^ t := by rw [hφ_ω]
          _ = φ ((AdjoinRoot.mk p (natToGF2Poly ω)) ^ t) := (map_pow φ _ t).symm
          _ = φ 1 := by rw [← hmk2, hmk1]
          _ = 1 := map_one φ
      have hωKt : ωK ^ t = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hφt)
      have hdvd_ord : orderOf ωK ∣ t := orderOf_dvd_of_pow_eq_one hωKt
      have hord_val : orderOf ωK = 2 ^ k - 1 := by rw [hωK_ord, Fintype.card_units K, hcardK]
      rw [hord_val] at hdvd_ord; have hle := Nat.le_of_dvd (by omega) hdvd_ord; omega
  exact ⟨f, ω, hirred_bool, hprim_bool⟩

/-! ## Section 4: Many-One Reduction Pigeonhole Fiber Extraction & Candidate Enumeration -/

/-- The polynomial-evaluation language for transcript `b : Fin m → K`: accepts `(α, y)` iff `(transcriptPoly b).eval α
= y`. -/
def polyEvalLang {K : Type*} [Semiring K] {m : Nat} (b : Fin m → K) (p : K × K) : Prop :=
  (transcriptPoly b).eval p.1 = p.2

/-- Decidable Boolean version of `polyEvalLang b`. -/
noncomputable def polyEvalBool {K : Type*} [Semiring K] [DecidableEq K] {m : Nat}
    (b : Fin m → K) (p : K × K) : Bool :=
  decide ((transcriptPoly b).eval p.1 = p.2)

/-- The fiber `F_w = { (α, y) ∈ K × K | f (α, y) = w }` of a target `w : W` under `f`. -/
def fiber {K W : Type*} [Fintype K] [DecidableEq W] (f : K × K → W) (w : W) : Finset (K × K) :=
  Finset.univ.filter fun p => f p = w

/-- The set of distinct `α`-coordinates appearing in `fiber f w`. -/
def fiberAlphas {K W : Type*} [Fintype K] [DecidableEq K] [DecidableEq W]
    (f : K × K → W) (w : W) : Finset K :=
  (fiber f w).image Prod.fst

/-- A fiber `F_w` is functional if each `α ∈ K` appears with at most one `y ∈ K`. -/
def IsFunctionalFiber {K W : Type*} [Fintype K] [DecidableEq W] (f : K × K → W) (w : W) : Prop :=
  ∀ α y₁ y₂ : K, (α, y₁) ∈ fiber f w → (α, y₂) ∈ fiber f w → y₁ = y₂

/-- A fiber `F_w` is heavy (`≥ m`) and functional if it is functional and covers at least `m` distinct
`α`-coordinates. -/
def IsHeavyFunctionalFiber {K W : Type*} [Fintype K] [DecidableEq K] [DecidableEq W]
    (f : K × K → W) (m : Nat) (w : W) : Prop :=
  IsFunctionalFiber f w ∧ m ≤ (fiberAlphas f w).card

/-- **Fiber Soundness:** If `f` many-one reduces `polyEvalLang b` to `S` and `S w = true`, then every `(α, y) ∈ fiber
f w` satisfies `(transcriptPoly b).eval α = y`. -/
theorem fiber_in_S_all_true {K W : Type*} [Semiring K] [Fintype K] [DecidableEq W]
    {m : Nat} (b : Fin m → K) (f : K × K → W) (S : W → Bool) (hred : ∀ p : K × K, polyEvalLang b p ↔ S (f p) = true)
    {w : W} (hw : S w = true) : ∀ p ∈ fiber f w, (transcriptPoly b).eval p.1 = p.2 := by
  intro p hp; have hfp : f p = w := (Finset.mem_filter.mp hp).2; exact (hred p).mpr (hfp ▸ hw)

/-- Every positive fiber `w` with `S w = true` is automatically functional (at most one `y` per `α`). -/
theorem fiber_in_S_functional {K W : Type*} [Semiring K] [Fintype K] [DecidableEq W]
    {m : Nat} (b : Fin m → K) (f : K × K → W) (S : W → Bool) (hred : ∀ p : K × K, polyEvalLang b p ↔ S (f p) = true)
    {w : W} (hw : S w = true) : IsFunctionalFiber f w := by
  intro α y₁ y₂ h₁ h₂; have e₁ := fiber_in_S_all_true b f S hred hw (α, y₁) h₁
  have e₂ := fiber_in_S_all_true b f S hred hw (α, y₂) h₂; exact e₁.symm.trans e₂

/-- **Pigeonhole Heavy-Fiber Existence (`exists_heavy_sound_fiber`):** If `f : K × K → W` many-one
reduces `polyEvalLang b` to `S`, the image of `f` hits at most `s` elements of `S`, and
`s * (m - 1) < Fintype.card K`, then there exists `w ∈ Finset.univ.image f` with `S w = true`
whose fiber `fiber f w` is functional, covers at least `m` distinct `α`-coordinates, and contains
only exact evaluations `(α, (transcriptPoly b).eval α)`. -/
theorem exists_heavy_sound_fiber {K W : Type*} [Semiring K] [Fintype K] [DecidableEq K]
    [DecidableEq W] {m s : Nat} (b : Fin m → K) (f : K × K → W) (S : W → Bool)
    (hred : ∀ p : K × K, polyEvalLang b p ↔ S (f p) = true)
    (hsparse : ((Finset.univ.image f).filter fun w => S w = true).card ≤ s) (hcard : s * (m - 1) < Fintype.card K) :
    ∃ w ∈ Finset.univ.image f, S w = true ∧
      IsHeavyFunctionalFiber f m w ∧
      ∀ p ∈ fiber f w, (transcriptPoly b).eval p.1 = p.2 := by
  let graph : Finset (K × K) := Finset.univ.image fun α : K => (α, (transcriptPoly b).eval α)
  have hgraph_inj : Function.Injective (fun α : K => (α, (transcriptPoly b).eval α)) := by
    intro α₁ α₂ h; exact congrArg Prod.fst h
  have hgraph_card : graph.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ hgraph_inj, Finset.card_univ]
  have himg_sub : graph.image f ⊆ (Finset.univ.image f).filter fun w => S w = true := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩; rcases Finset.mem_image.mp hp with ⟨α, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(α, (transcriptPoly b).eval α),
      Finset.mem_univ _, rfl⟩, (hred _).mp rfl⟩
  have himg_card : (graph.image f).card ≤ s :=
    (Finset.card_le_card himg_sub).trans hsparse
  have hsum_card : ∑ w ∈ graph.image f, (graph.filter fun p => f p = w).card = Fintype.card K := by
    rw [← hgraph_card]; exact Finset.card_eq_sum_card_image f graph |>.symm
  have hex : ∃ w ∈ graph.image f, m ≤ (graph.filter fun p => f p = w).card := by
    by_contra hall; push Not at hall
    have hle_sum : ∑ w ∈ graph.image f, (graph.filter fun p => f p = w).card ≤
        (graph.image f).card * (m - 1) := by
      calc
        ∑ w ∈ graph.image f, (graph.filter fun p => f p = w).card
          ≤ ∑ _w ∈ graph.image f, (m - 1) := by refine Finset.sum_le_sum fun w hw => ?_; have := hall w hw; omega
        _ = (graph.image f).card * (m - 1) := by simp
    have hle_s : (graph.image f).card * (m - 1) ≤ s * (m - 1) :=
      Nat.mul_le_mul_right (m - 1) himg_card
    omega
  rcases hex with ⟨w, hw_img, hwm⟩; have hw_filt := himg_sub hw_img
  have hw_range : w ∈ Finset.univ.image f := (Finset.mem_filter.mp hw_filt).1
  have hwS : S w = true := (Finset.mem_filter.mp hw_filt).2
  have hsub_alpha : (graph.filter fun p => f p = w).image Prod.fst ⊆ fiberAlphas f w := by
    intro α hα; rcases Finset.mem_image.mp hα with ⟨p, hp, rfl⟩; have hfp : f p = w := (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hfp⟩, rfl⟩
  have hfst_inj : Set.InjOn Prod.fst (graph.filter fun p => f p = w : Set (K × K)) := by
    intro p₁ hp₁ p₂ hp₂ hfst; have hp₁' : p₁ ∈ graph := (Finset.mem_filter.mp hp₁).1
    have hp₂' : p₂ ∈ graph := (Finset.mem_filter.mp hp₂).1; rcases Finset.mem_image.mp hp₁' with ⟨α₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂' with ⟨α₂, _, rfl⟩; dsimp only at hfst; subst hfst; rfl
  have halpha_card : m ≤ (fiberAlphas f w).card := by
    calc
      m ≤ (graph.filter fun p => f p = w).card := hwm
      _ = ((graph.filter fun p => f p = w).image Prod.fst).card :=
          (Finset.card_image_of_injOn hfst_inj).symm
      _ ≤ (fiberAlphas f w).card := Finset.card_le_card hsub_alpha
  exact ⟨w, hw_range, hwS, ⟨fiber_in_S_functional b f S hred hwS, halpha_card⟩, fiber_in_S_all_true b f S hred hwS⟩

/-- Representative-pair formulation of `exists_heavy_sound_fiber`: names the heavy fiber by an `O(log |K|)`-bit pair
`p₀ = (α₀, y₀) ∈ K × K` rather than storing the target string `w = f p₀`. -/
theorem exists_heavy_sound_fiber_rep {K W : Type*} [Semiring K] [Fintype K] [DecidableEq K]
    [DecidableEq W] {m s : Nat} (b : Fin m → K) (f : K × K → W) (S : W → Bool)
    (hred : ∀ p : K × K, polyEvalLang b p ↔ S (f p) = true)
    (hsparse : ((Finset.univ.image f).filter fun w => S w = true).card ≤ s) (hcard : s * (m - 1) < Fintype.card K) :
    ∃ p₀ : K × K, S (f p₀) = true ∧
      IsHeavyFunctionalFiber f m (f p₀) ∧
      ∀ p ∈ fiber f (f p₀), (transcriptPoly b).eval p.1 = p.2 := by
  obtain ⟨w, hw_img, hwS, hheavy, hsound⟩ :=
    exists_heavy_sound_fiber b f S hred hsparse hcard
  rcases Finset.mem_image.mp hw_img with ⟨p₀, _, rfl⟩; exact ⟨p₀, hwS, hheavy, hsound⟩

/-- Extracts the ordered list of `α`-coordinates from `fiber f w` along an enumeration `enumK` of `K`, keeping only
`α` with a unique `y` in `fiber f w`. -/
def extractFiberPairs {K W : Type*} [DecidableEq W] (enumK : List K) (f : K × K → W) (w : W) : List (K × K) :=
  enumK.filterMap fun α =>
    match enumK.filter fun y => decide (f (α, y) = w) with
    | [y] => some (α, y)
    | _ => none

/-- Zero-oracle candidate transcript reconstructed from a target `w` via `extractFiberPairs` and `lagrangeDftRecover`,
returning `none` if fewer than `m` unique pairs are found. -/
def candidateFromTarget {K W : Type*} [Field K] [DecidableEq W]
    (enumK : List K) (ω : Kˣ) (N m : Nat) (f : K × K → W) (w : W) : Option (Fin m → K) :=
  let pairs := extractFiberPairs enumK f w
  if h : m ≤ pairs.length then
    let α : Fin m → K := fun i => (pairs[i.val]'(Nat.lt_of_lt_of_le i.isLt h)).1
    let y : Fin m → K := fun i => (pairs[i.val]'(Nat.lt_of_lt_of_le i.isLt h)).2; some (lagrangeDftRecover ω N α y)
  else
    none

/-- Zero-oracle candidate transcript reconstructed from a representative pair `p₀ : K × K`. -/
def candidateFromRep {K W : Type*} [Field K] [DecidableEq W]
    (enumK : List K) (ω : Kˣ) (N m : Nat) (f : K × K → W) (p₀ : K × K) : Option (Fin m → K) :=
  candidateFromTarget enumK ω N m f (f p₀)

/-- Helper: when `enumK` is a nodup complete list of `K` and `w` is a functional fiber, `extractFiberPairs enumK f w`
has length `(fiberAlphas f w).card`, distinct first coordinates, and every pair lies in `fiber f w`. -/
theorem extractFiberPairs_spec {K W : Type*} [Fintype K] [DecidableEq K] [DecidableEq W]
    (enumK : List K) (hnd : enumK.Nodup) (hcomp : ∀ x : K, x ∈ enumK)
    (f : K × K → W) {w : W} (hfunc : IsFunctionalFiber f w) : let pairs := extractFiberPairs enumK f w
    pairs.length = (fiberAlphas f w).card ∧
      (pairs.map Prod.fst).Nodup ∧
      ∀ p ∈ pairs, p ∈ fiber f w := by
  have hmem_iff : ∀ α : K, (∃ y : K, (α, y) ∈ fiber f w) ↔
        ∃ y : K, (enumK.filter fun y' => decide (f (α, y') = w)) = [y] ∧
          (α, y) ∈ fiber f w := by
    intro α; constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_, hy⟩
      have hsub : ∀ z ∈ enumK.filter (fun y' => decide (f (α, y') = w)), z = y := by
        intro z hz; rw [List.mem_filter, decide_eq_true_eq] at hz
        exact hfunc α z y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩) hy
      have hmem_y : y ∈ enumK.filter (fun y' => decide (f (α, y') = w)) :=
        List.mem_filter.mpr ⟨hcomp y, decide_eq_true (Finset.mem_filter.mp hy).2⟩
      have hnd_filt : (enumK.filter fun y' => decide (f (α, y') = w)).Nodup :=
        hnd.filter _
      cases hL : enumK.filter (fun y' => decide (f (α, y') = w)) with
      | nil => rw [hL] at hmem_y; cases hmem_y
      | cons a rest =>
          have ha : a = y := hsub a (by rw [hL]; exact List.mem_cons_self ..); subst ha
          cases rest with
          | nil => rfl
          | cons b tl =>
              rw [hL] at hnd_filt; have hb : b = a := hsub b (by rw [hL]; simp); rw [List.nodup_cons] at hnd_filt
              exact absurd (hb ▸ List.mem_cons_self ..) hnd_filt.1
    · rintro ⟨y, _, hy⟩; exact ⟨y, hy⟩
  have hmap_aux : ∀ l : List K, (l.filterMap fun α =>
        match enumK.filter fun y => decide (f (α, y) = w) with
        | [y] => some (α, y)
        | _ => none).map Prod.fst =
      l.filter fun α => decide (α ∈ fiberAlphas f w) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases hfilt : (enumK.filter fun y => decide (f (a, y) = w)) with
        | nil =>
            have hnot : a ∉ fiberAlphas f w := by
              intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨α', y⟩, hp, hfst⟩; dsimp only at hfst
              rw [hfst] at hp; obtain ⟨y', hsingle, _⟩ := (hmem_iff a).mp ⟨y, hp⟩
              rw [hfilt] at hsingle; cases hsingle
            simp [hnot, ih]
        | cons y rest =>
            cases rest with
            | nil =>
                have hmem_a : a ∈ fiberAlphas f w := by
                  have hy_in : y ∈ enumK.filter (fun y' => decide (f (a, y') = w)) := by
                    rw [hfilt]; exact List.mem_cons_self ..
                  rw [List.mem_filter, decide_eq_true_eq] at hy_in
                  exact Finset.mem_image.mpr
                    ⟨(a, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_in.2⟩, rfl⟩
                simp [hmem_a, ih]
            | cons y2 tl2 =>
                have hnot : a ∉ fiberAlphas f w := by
                  intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨α', y'⟩, hp, hfst⟩; dsimp only at hfst
                  rw [hfst] at hp; obtain ⟨y0, hsingle, _⟩ := (hmem_iff a).mp ⟨y', hp⟩
                  rw [hfilt] at hsingle; cases hsingle
                simp [hnot, ih]
  have hmap_eq : (extractFiberPairs enumK f w).map Prod.fst =
      enumK.filter fun α => decide (α ∈ fiberAlphas f w) := hmap_aux enumK
  refine ⟨?_, ?_, ?_⟩
  · have hlen : (extractFiberPairs enumK f w).length =
        ((extractFiberPairs enumK f w).map Prod.fst).length := (List.length_map ..).symm
    rw [hlen, hmap_eq]; have hnd_f : (enumK.filter fun α => decide (α ∈ fiberAlphas f w)).Nodup := hnd.filter _
    have htoFinset : (enumK.filter fun α => decide (α ∈ fiberAlphas f w)).toFinset =
        fiberAlphas f w := by
      ext α; simp [List.mem_toFinset, hcomp α]
    rw [← List.toFinset_card_of_nodup hnd_f, htoFinset]
  · rw [hmap_eq]; exact hnd.filter _
  · intro p hp
    dsimp only [extractFiberPairs] at hp; rw [List.mem_filterMap] at hp; rcases hp with ⟨α, _, hsome⟩
    cases hfilt : enumK.filter (fun y => decide (f (α, y) = w)) with
    | nil => rw [hfilt] at hsome; cases hsome
    | cons y rest =>
        cases rest with
        | nil =>
            rw [hfilt] at hsome; cases hsome
            have hy_in : y ∈ enumK.filter (fun y' => decide (f (α, y') = w)) := by
              rw [hfilt]; exact List.mem_cons_self ..
            rw [List.mem_filter, decide_eq_true_eq] at hy_in; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_in.2⟩
        | cons _ _ => rw [hfilt] at hsome; cases hsome

/-- **Zero-Oracle Candidate Enumeration Theorem (`candidate_list_contains_exact_transcript`):** Enumerating all `p₀ ∈
K × K` (at most `|K|^2` pairs) and running `candidateFromRep enumK ω N m f p₀` uses zero queries to `S` and is
guaranteed to produce `some b` for some representative pair `p₀`. -/
theorem candidate_list_contains_exact_transcript {K W : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] [DecidableEq W] (enumK : List K) (hnd : enumK.Nodup) (hcomp : ∀ x : K, x ∈ enumK)
    (ω : Kˣ) (hω : orderOf ω = Fintype.card Kˣ) {m s : Nat} (hm : m ≤ Fintype.card Kˣ) (b : Fin m → K)
    (f : K × K → W) (S : W → Bool) (hred : ∀ p : K × K, polyEvalLang b p ↔ S (f p) = true)
    (hsparse : ((Finset.univ.image f).filter fun w => S w = true).card ≤ s) (hcard : s * (m - 1) < Fintype.card K) :
    ∃ p₀ : K × K, candidateFromRep enumK ω (Fintype.card Kˣ) m f p₀ = some b := by
  obtain ⟨p₀, _, ⟨hfunc, hheavy⟩, hsound⟩ :=
    exists_heavy_sound_fiber_rep b f S hred hsparse hcard
  refine ⟨p₀, ?_⟩; have hspec := extractFiberPairs_spec enumK hnd hcomp f hfunc
  dsimp only [candidateFromRep, candidateFromTarget]
  have hlen : m ≤ (extractFiberPairs enumK f (f p₀)).length := by rw [hspec.1]; exact hheavy
  simp only [hlen, ↓reduceDIte]; congr 1; let pairs := extractFiberPairs enumK f (f p₀)
  let α : Fin m → K := fun i => (pairs[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen)).1
  let y : Fin m → K := fun i => (pairs[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen)).2
  have hα_inj : Function.Injective α := by
    intro i j hij; have hnd_fst : (pairs.map Prod.fst).Nodup := hspec.2.1
    have hlen_map : (pairs.map Prod.fst).length = pairs.length := List.length_map ..; let mfst := pairs.map Prod.fst
    have hi : i.val < mfst.length := by dsimp only [mfst, pairs] at hlen_map ⊢; omega
    have hj : j.val < mfst.length := by dsimp only [mfst, pairs] at hlen_map ⊢; omega
    have heq : mfst[i.val]'hi = mfst[j.val]'hj := by simpa only [mfst, List.getElem_map] using hij
    have hfin := List.nodup_iff_injective_getElem.mp hnd_fst (a₁ := ⟨i.val, hi⟩)
      (a₂ := ⟨j.val, hj⟩) heq
    exact Fin.ext (Fin.mk.inj hfin)
  have hy_eval : ∀ i : Fin m, y i = (transcriptPoly b).eval (α i) := by
    intro i; have hmem : pairs[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen) ∈ pairs := List.getElem_mem _
    exact (hsound _ (hspec.2.2 _ hmem)).symm
  exact lagrange_dft_recovers_transcript ω hω hm b hα_inj y hy_eval

/-- **Bundled Sparse-Reduction Fiber Extraction Theorem:** Packages fiber soundness, heavy-fiber existence, candidate
list size bound `(Finset.univ : Finset (K × K)).card = (Fintype.card K)^2`, and exact zero-oracle transcript recovery
into a single theorem. -/
theorem sparse_reduction_fiber_extraction {K W : Type*} [Field K] [Fintype K]
    [DecidableEq K] [CharP K 2] [DecidableEq W] (enumK : List K) (hnd : enumK.Nodup) (hcomp : ∀ x : K, x ∈ enumK)
    (ω : Kˣ) (hω : orderOf ω = Fintype.card Kˣ) {m s : Nat} (hm : m ≤ Fintype.card Kˣ) (b : Fin m → K)
    (f : K × K → W) (S : W → Bool) (hred : ∀ p : K × K, polyEvalLang b p ↔ S (f p) = true)
    (hsparse : ((Finset.univ.image f).filter fun w => S w = true).card ≤ s) (hcard : s * (m - 1) < Fintype.card K) :
    (Finset.univ : Finset (K × K)).card = Fintype.card K * Fintype.card K ∧
      (∀ w, S w = true → ∀ p ∈ fiber f w, (transcriptPoly b).eval p.1 = p.2) ∧
      (∃ p₀ : K × K, S (f p₀) = true ∧ IsHeavyFunctionalFiber f m (f p₀)) ∧
      (∃ p₀ : K × K, candidateFromRep enumK ω (Fintype.card Kˣ) m f p₀ = some b) := by
  obtain ⟨p₀, hpS, hpH, _⟩ := exists_heavy_sound_fiber_rep b f S hred hsparse hcard
  exact ⟨by simp [Fintype.card_prod], fun w hw => fiber_in_S_all_true b f S hred hw,
    ⟨p₀, hpS, hpH⟩, candidate_list_contains_exact_transcript enumK hnd hcomp ω hω hm b f S hred hsparse hcard⟩

/-! ## Section 5: Streaming Polynomial Evaluation over Finite Fields & `𝔽₂[X] / (f)` -/

/-- Two-register streaming prefix evaluator returning `(∑_{j < r} b_j * α^j, α^r)`. -/
def streamPolyEvalPrefix {K : Type*} [Semiring K] {m : Nat} (b : Fin m → Bool) (α : K) : (r : Nat) → r ≤ m → K × K
  | 0, _ => (0, 1)
  | r + 1, hr =>
      let prev := streamPolyEvalPrefix b α r (Nat.le_of_succ_le hr)
      let acc' := if b ⟨r, hr⟩ then prev.1 + prev.2 else prev.1
      (acc', prev.2 * α)

/-- Streaming `O(1)`-register evaluator for `transcriptPoly (boolToField b)` at `α`. -/
def streamPolyEval {K : Type*} [Semiring K] {m : Nat} (b : Fin m → Bool) (α : K) : K :=
  (streamPolyEvalPrefix b α m le_rfl).1

private theorem streamPolyEvalPrefix_spec {K : Type*} [Semiring K] {m : Nat}
    (b : Fin m → Bool) (α : K) : ∀ (r : Nat) (hr : r ≤ m), (streamPolyEvalPrefix b α r hr).1 =
        (∑ j : Fin r, boolToField (K := K) b ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩ * α ^ j.val) ∧
      (streamPolyEvalPrefix b α r hr).2 = α ^ r
  | 0, _ => by simp [streamPolyEvalPrefix]
  | r + 1, hr => by
      have ih := streamPolyEvalPrefix_spec b α r (Nat.le_of_succ_le hr); dsimp only [streamPolyEvalPrefix]
      refine ⟨?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]; rw [← ih.1, ih.2]; dsimp only [boolToField]
        cases b ⟨r, hr⟩ <;> simp
      · rw [ih.2, pow_succ]

/-- **Streaming Polynomial Evaluation Theorem:** The 2-register streaming loop `streamPolyEval` agrees exactly with
`(transcriptPoly (boolToField b)).eval α`. -/
theorem streamPolyEval_eq_transcriptPoly_eval {K : Type*} [Semiring K] {m : Nat}
    (b : Fin m → Bool) (α : K) : streamPolyEval b α = (transcriptPoly (boolToField (K := K) b)).eval α := by
  dsimp only [streamPolyEval]; rw [(streamPolyEvalPrefix_spec b α m le_rfl).1, transcriptPoly_eval]

/-- Bit-exact `Nat` two-register streaming prefix evaluator over `𝔽₂[X] / (f)`. -/
def streamGF2PolyEvalPrefix (k f : Nat) {m : Nat} (b : Fin m → Bool) (α : Nat) : (r : Nat) → r ≤ m → Nat × Nat
  | 0, _ => (0, if k = 0 then 0 else 1)
  | r + 1, hr =>
      let prev := streamGF2PolyEvalPrefix k f b α r (Nat.le_of_succ_le hr)
      let acc' := if b ⟨r, hr⟩ then gf2Xor prev.1 prev.2 else prev.1
      (acc', gf2MulMod k f prev.2 α)

/-- Bit-exact `Nat` streaming polynomial evaluator over `𝔽₂[X] / (f)`. -/
def streamGF2PolyEval (k f : Nat) {m : Nat} (b : Fin m → Bool) (α : Nat) : Nat :=
  (streamGF2PolyEvalPrefix k f b α m le_rfl).1

/-- `streamGF2PolyEvalPrefix` keeps both registers strictly below `2 ^ k`. -/
theorem streamGF2PolyEvalPrefix_lt_pow {k f : Nat} (hk : 1 ≤ k)
    (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1)) {m : Nat} (b : Fin m → Bool) (α : Nat) : ∀ (r : Nat) (hr : r ≤ m),
      (streamGF2PolyEvalPrefix k f b α r hr).1 < 2 ^ k ∧
      (streamGF2PolyEvalPrefix k f b α r hr).2 < 2 ^ k
  | 0, _ => by
      dsimp only [streamGF2PolyEvalPrefix]; have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk; exact ⟨Nat.pow_pos (by decide), by omega⟩
  | r + 1, hr => by
      have ih := streamGF2PolyEvalPrefix_lt_pow hk hf1 hf2 b α r (Nat.le_of_succ_le hr)
      dsimp only [streamGF2PolyEvalPrefix]; refine ⟨?_, gf2MulMod_lt_pow hf1 hf2 ih.2⟩; cases b ⟨r, hr⟩
      · exact ih.1
      · exact gf2Xor_lt_pow ih.1 ih.2

/-- Exact correspondence between bit-encoded `streamGF2PolyEval` and polynomial evaluation in `AdjoinRoot
(natToGF2Poly f)`. -/
theorem adjoinRoot_mk_streamGF2PolyEval {k f : Nat} (hk : 1 ≤ k) {m : Nat}
    (b : Fin m → Bool) {α : Nat} (hα : α < 2 ^ k) :
    AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (streamGF2PolyEval k f b α)) =
      (transcriptPoly (boolToField (K := AdjoinRoot (natToGF2Poly f)) b)).eval
        (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly α)) := by
  let K := AdjoinRoot (natToGF2Poly f); let mkF := AdjoinRoot.mk (natToGF2Poly f)
  have haux : ∀ (r : Nat) (hr : r ≤ m), mkF (natToGF2Poly (streamGF2PolyEvalPrefix k f b α r hr).1) =
        (streamPolyEvalPrefix (K := K) b (mkF (natToGF2Poly α)) r hr).1 ∧
      mkF (natToGF2Poly (streamGF2PolyEvalPrefix k f b α r hr).2) =
        (streamPolyEvalPrefix (K := K) b (mkF (natToGF2Poly α)) r hr).2 := by
    intro r; induction r with
    | zero =>
        intro _; dsimp only [streamGF2PolyEvalPrefix, streamPolyEvalPrefix]; have hk0 : k ≠ 0 := by omega
        simp only [hk0, ↓reduceIte, natToGF2Poly_zero, map_zero, true_and]; rw [natToGF2Poly_eq 1]; simp
    | succ r ih =>
        intro hr; have hprev := ih (Nat.le_of_succ_le hr); dsimp only [streamGF2PolyEvalPrefix, streamPolyEvalPrefix]
        refine ⟨?_, ?_⟩
        · cases b ⟨r, hr⟩
          · exact hprev.1
          · simp only [↓reduceIte, natToGF2Poly_gf2Xor, map_add, hprev.1, hprev.2]
        · rw [adjoinRoot_mk_gf2MulMod hα, hprev.2]
  dsimp only [streamGF2PolyEval]; rw [(haux m le_rfl).1]
  exact streamPolyEval_eq_transcriptPoly_eval b (mkF (natToGF2Poly α))

/-! ## Section 6: Tuple-Fiber Pigeonhole Extraction & Pure-`Nat` Lagrange–DFT Recovery -/

private theorem sq_succ_le_two_pow : ∀ m : Nat, 6 ≤ m → (m + 1) ^ 2 ≤ 2 ^ m
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h => absurd h (by omega)
  | 6, _ => by decide
  | m + 7, _ => by
      have ih := sq_succ_le_two_pow (m + 6) (by omega); have hmul : (m + 8) ^ 2 ≤ 2 * (m + 7) ^ 2 := by nlinarith
      rw [Nat.pow_succ _ (m + 6), Nat.mul_comm _ 2]; exact le_trans hmul (Nat.mul_le_mul_left 2 ih)

/-- For any fixed constants `A, B, E : Nat`, there exists a constant `k₀ ≥ 2` such that `A * (4 * k₀ + B) ^ E + 1 < 2
^ k₀`. Used to choose `k = k₀ + K₀ * (Nat.log2 (n + 2) + 1)` so that `2^k` exceeds `s(n) * m(n)` while remaining
polynomially bounded (`2^k = poly(n)`). -/
theorem exists_const_exp_beat_poly (A B E : Nat) : ∃ k₀ : Nat, 2 ≤ k₀ ∧ A * (4 * k₀ + B) ^ E + 1 < 2 ^ k₀ := by
  let E' := E + 1; let s := max (5 * E') (max (A + B + 1) 6)
  have hs6 : 6 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsq : (s + 1) ^ 2 ≤ 2 ^ s := sq_succ_le_two_pow s hs6
  have h5Es : 5 * E' * s ≤ 2 ^ s := by
    have h1 : 5 * E' ≤ s := le_max_left _ _; have h2 : 5 * E' * s ≤ (s + 1) ^ 2 := by nlinarith
    exact le_trans h2 hsq
  have hAs : A + 1 < 2 ^ s := by
    have h1 : A + B + 1 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _); have h2 : A + 1 ≤ s := by omega
    have h3 : s < (s + 1) ^ 2 := by nlinarith
    exact lt_of_le_of_lt h2 (lt_of_lt_of_le h3 hsq)
  let k₀ := E' * s; refine ⟨k₀, by dsimp [k₀, E']; nlinarith, ?_⟩
  have hk_bd : 4 * k₀ + B ≤ 2 ^ s := by
    have hBs : B ≤ s := by have : A + B + 1 ≤ s := le_trans (le_max_left _ _) (le_max_right _ _); omega
    have hE1 : 1 ≤ E' := Nat.succ_pos E; have h1 : 4 * k₀ + B ≤ 5 * E' * s := by dsimp [k₀]; nlinarith
    exact le_trans h1 h5Es
  have hk_pow : (4 * k₀ + B) ^ E ≤ (2 ^ s) ^ E := Nat.pow_le_pow_left hk_bd E
  have h1le : 1 ≤ (4 * k₀ + B) ^ E := Nat.pow_pos (by dsimp [k₀, E']; nlinarith)
  have hmul : A * (4 * k₀ + B) ^ E + 1 ≤ (A + 1) * (4 * k₀ + B) ^ E := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hlt : (A + 1) * (4 * k₀ + B) ^ E < 2 ^ s * (2 ^ s) ^ E := by
    calc (A + 1) * (4 * k₀ + B) ^ E
        ≤ (A + 1) * (2 ^ s) ^ E := Nat.mul_le_mul_left _ hk_pow
      _ < 2 ^ s * (2 ^ s) ^ E := Nat.mul_lt_mul_of_pos_right hAs (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hpowEq : 2 ^ s * (2 ^ s) ^ E = 2 ^ k₀ := by rw [← Nat.pow_succ', ← Nat.pow_mul, Nat.mul_comm s (E + 1)]
  exact lt_of_le_of_lt hmul (hpowEq ▸ hlt)

/-- Variant of `exists_const_exp_beat_poly` for exponent amplification with `r₀` tuples: for fixed constants `A, B, E
: Nat`, there exists `r₀ ≥ 1` with `A * (2 * r₀ + B) ^ E < 2 ^ r₀`. -/
theorem exists_r_exp_beat_poly (A B E : Nat) : ∃ r₀ : Nat, 1 ≤ r₀ ∧ A * (2 * r₀ + B) ^ E < 2 ^ r₀ := by
  obtain ⟨k₀, hk₀, hgt⟩ := exists_const_exp_beat_poly A B E; refine ⟨k₀, by omega, ?_⟩
  have hle : A * (2 * k₀ + B) ^ E ≤ A * (4 * k₀ + B) ^ E :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) E)
  omega

/-- Checks whether `code < pow2k^(2*r)` has some coordinate `j < r` with first entry `α`. -/
def codeHasAlpha (pow2k r code α : Nat) : Bool :=
  (List.range r).any fun j => decide ((code / pow2k ^ (2 * j)) % pow2k = α)

/-- Returns `(code / pow2k^(2*j+1)) % pow2k` for the first `j < r` matching `α`. -/
def codeFindVal (pow2k r code α : Nat) : Option Nat :=
  ((List.range r).find? fun j => decide ((code / pow2k ^ (2 * j)) % pow2k = α)).map
    fun j => (code / pow2k ^ (2 * j + 1)) % pow2k

/-- Tuple-fiber predicate: `true` iff some `code < pow2k^(2*r)` maps to `target` under `red` and contains `α` among
its `r` query coordinates. -/
def tupleFiberHas (pow2k r : Nat) (red : Nat → List Bool) (target : List Bool) (α : Nat) : Bool :=
  (List.range (pow2k ^ (2 * r))).any fun code =>
    decide (red code = target) && codeHasAlpha pow2k r code α

/-- Tuple-fiber value lookup: returns `y` at the first matching `(code, j)` or `0` if absent. -/
def tupleFiberVal (pow2k r : Nat) (red : Nat → List Bool) (target : List Bool) (α : Nat) : Nat :=
  (((List.range (pow2k ^ (2 * r))).find? fun code =>
      decide (red code = target) && codeHasAlpha pow2k r code α).bind
    fun code => codeFindVal pow2k r code α).getD 0

private theorem base_pack_digits (Q : Nat) (hQ : 0 < Q) : ∀ (r : Nat) (d : Fin r → Nat), (∀ j, d j < Q) →
      (∑ j : Fin r, d j * Q ^ j.val) < Q ^ r ∧
      ∀ j : Fin r, ((∑ l : Fin r, d l * Q ^ l.val) / Q ^ j.val) % Q = d j
  | 0, d, _ => ⟨by simp, fun j => Fin.elim0 j⟩
  | r + 1, d, hd => by
      let dTail : Fin r → Nat := fun j => d j.succ; have ih := base_pack_digits Q hQ r dTail (fun j => hd j.succ)
      have hsplit : (∑ j : Fin (r + 1), d j * Q ^ j.val) =
          d 0 + Q * (∑ l : Fin r, dTail l * Q ^ l.val) := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.pow_zero, Nat.mul_one, Fin.val_succ, dTail]
        rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun l _ => ?_; rw [Nat.pow_succ]; ring
      refine ⟨?_, ?_⟩
      · rw [hsplit, Nat.pow_succ]
        have h0 := hd 0; have h1 : ∑ l : Fin r, dTail l * Q ^ l.val + 1 ≤ Q ^ r := ih.1; nlinarith
      · intro j
        refine Fin.cases ?_ (fun l => ?_) j
        · rw [hsplit, Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hd 0)]
        · rw [hsplit, Fin.val_succ, Nat.pow_succ, Nat.mul_comm (Q ^ l.val) Q,
            ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt (hd 0), Nat.zero_add]
          exact ih.2 l

/-- **Tuple-Fiber Pigeonhole Extraction Theorem:** If `red` reduces `r`-tuple evaluations of
`streamGF2PolyEval k f b` on `[0, (2^k)^(2*r))` to a sparse set `S` with at most `s` positive
targets and `s * (m - 1) ^ r < (2 ^ k) ^ r`, then there exists `code₀ < (2^k)^(2*r)` whose
computable fiber `(tupleFiberHas, tupleFiberVal)` is 100% sound on `[0, 2^k)` and covers at least
`m` distinct `α`-points. -/
theorem exists_heavy_sound_tuple_fiber_rep {k f r m s : Nat} {b : Fin m → Bool}
    {red : Nat → List Bool} {S : List Bool → Bool} (hk : 1 ≤ k) (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1)) (hm : 1 ≤ m)
    (hred : ∀ code < (2 ^ k) ^ (2 * r), S (red code) = true ↔
      ∀ j < r, streamGF2PolyEval k f b ((code / (2 ^ k) ^ (2 * j)) % 2 ^ k) =
        (code / (2 ^ k) ^ (2 * j + 1)) % 2 ^ k)
    (hsparse : (((Finset.range ((2 ^ k) ^ (2 * r))).image red).filter fun w => S w = true).card ≤ s)
    (hgt : s * (m - 1) ^ r < (2 ^ k) ^ r) : ∃ code₀ < (2 ^ k) ^ (2 * r),
      (∀ α < 2 ^ k, tupleFiberHas (2 ^ k) r red (red code₀) α = true →
        tupleFiberVal (2 ^ k) r red (red code₀) α = streamGF2PolyEval k f b α) ∧
      m ≤ ((List.range (2 ^ k)).filter (tupleFiberHas (2 ^ k) r red (red code₀))).length := by
  let Q := 2 ^ k; have hQpos : 0 < Q := Nat.pow_pos (by decide); have hQ2pos : 0 < Q * Q := Nat.mul_pos hQpos hQpos
  let N := Q ^ (2 * r); have hN_eq : (Q * Q) ^ r = N := by dsimp only [N]; rw [← sq, ← Nat.pow_mul]
  let evalB : Nat → Nat := fun α => streamGF2PolyEval k f b α
  have hevalB_lt : ∀ α, evalB α < Q := fun α =>
    (streamGF2PolyEvalPrefix_lt_pow hk hf1 hf2 b α m le_rfl).1
  let enc : (Fin r → Fin Q) → Nat := fun αs =>
    ∑ j : Fin r, ((αs j).val + Q * evalB (αs j).val) * (Q * Q) ^ j.val
  have henc_spec : ∀ αs : Fin r → Fin Q, enc αs < N ∧
      ∀ j : Fin r, (enc αs / Q ^ (2 * j.val)) % Q = (αs j).val ∧
        (enc αs / Q ^ (2 * j.val + 1)) % Q = evalB (αs j).val := by
    intro αs
    have hdig : ∀ j : Fin r, (αs j).val + Q * evalB (αs j).val < Q * Q := fun j => by
      have h1 := (αs j).isLt; have h2 : evalB (αs j).val + 1 ≤ Q := hevalB_lt _; nlinarith
    obtain ⟨hlt, hget⟩ := base_pack_digits (Q * Q) hQ2pos r
      (fun j => (αs j).val + Q * evalB (αs j).val) hdig
    refine ⟨by rwa [hN_eq] at hlt, fun j => ?_⟩
    have hpow : (Q * Q) ^ j.val = Q ^ (2 * j.val) := by rw [← sq, ← Nat.pow_mul]
    have hgj := hget j; rw [hpow] at hgj
    have hmodQ : (enc αs / Q ^ (2 * j.val)) % Q = ((enc αs / Q ^ (2 * j.val)) % (Q * Q)) % Q :=
      (Nat.mod_mul_right_mod _ Q Q).symm
    have hdivQ : (enc αs / Q ^ (2 * j.val + 1)) % Q = ((enc αs / Q ^ (2 * j.val)) % (Q * Q)) / Q := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_mul_right_div_self]
    refine ⟨?_, ?_⟩
    · rw [hmodQ, hgj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (αs j).isLt]
    · rw [hdivQ, hgj, Nat.add_mul_div_left _ _ hQpos, Nat.div_eq_of_lt (αs j).isLt, Nat.zero_add]
  have henc_inj : Function.Injective enc := by
    intro a b hab; funext j; apply Fin.ext; have ha := ((henc_spec a).2 j).1; have hb := ((henc_spec b).2 j).1
    rw [hab] at ha; exact ha.symm.trans hb
  let T : Finset Nat := Finset.univ.image enc
  have hT_card : T.card = Q ^ r := by
    rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  let Pos := ((Finset.range N).image red).filter fun w => S w = true
  have hmaps : ∀ c ∈ T, red c ∈ Pos := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨αs, _, rfl⟩; have hlt := (henc_spec αs).1; rw [Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨enc αs, Finset.mem_range.mpr hlt, rfl⟩, ?_⟩; rw [hred (enc αs) hlt]; intro j hj
    have hpair := (henc_spec αs).2 ⟨j, hj⟩; rw [hpair.1, hpair.2]
  have himg_sub : T.image red ⊆ Pos := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩; exact hmaps c hc
  have himg_card : (T.image red).card ≤ s := (Finset.card_le_card himg_sub).trans hsparse
  have hsum_card : ∑ w ∈ T.image red, (T.filter fun c => red c = w).card = Q ^ r := by
    rw [← hT_card]; exact (Finset.card_eq_sum_card_image red T).symm
  have hex : ∃ w ∈ T.image red, (m - 1) ^ r < (T.filter fun c => red c = w).card := by
    by_contra hall; push Not at hall
    have hle : Q ^ r ≤ (T.image red).card * (m - 1) ^ r := by
      rw [← hsum_card]
      calc ∑ w ∈ T.image red, (T.filter fun c => red c = w).card
          ≤ ∑ _w ∈ T.image red, (m - 1) ^ r := Finset.sum_le_sum hall
        _ = (T.image red).card * (m - 1) ^ r := by simp
    exact Nat.not_lt_of_ge (le_trans hle (Nat.mul_le_mul_right _ himg_card)) hgt
  obtain ⟨w, hwImg, hfib⟩ := hex; have hSw : S w = true := (Finset.mem_filter.mp (himg_sub hwImg)).2
  have hfib_nonempty : (T.filter fun c => red c = w).Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hfib)
  obtain ⟨code₀, hcode₀⟩ := hfib_nonempty; rw [Finset.mem_filter] at hcode₀
  rcases Finset.mem_image.mp hcode₀.1 with ⟨αs₀, _, rfl⟩; refine ⟨enc αs₀, (henc_spec αs₀).1, ?_, ?_⟩
  · intro α _ hhas
    dsimp only [tupleFiberHas] at hhas; rw [List.any_eq_true] at hhas; rcases hhas with ⟨cW, hcW_mem, hcW_pred⟩
    have hfindC : ((List.range N).find? fun code =>
        decide (red code = red (enc αs₀)) && codeHasAlpha Q r code α).isSome := by
      rw [List.find?_isSome]; exact ⟨cW, hcW_mem, hcW_pred⟩
    rw [Option.isSome_iff_exists] at hfindC; rcases hfindC with ⟨cF, hcF⟩
    have hcF_mem : cF ∈ List.range N := List.mem_of_find?_eq_some hcF; have hcF_pred := List.find?_some hcF
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcF_pred; have hcF_has := hcF_pred.2
    dsimp only [codeHasAlpha] at hcF_has; rw [List.any_eq_true] at hcF_has
    rcases hcF_has with ⟨jW, hjW_mem, hjW_pred⟩
    have hfindJ : ((List.range r).find? fun j => decide ((cF / Q ^ (2 * j)) % Q = α)).isSome := by
      rw [List.find?_isSome]; exact ⟨jW, hjW_mem, hjW_pred⟩
    rw [Option.isSome_iff_exists] at hfindJ; rcases hfindJ with ⟨jF, hjF⟩
    have hjF_mem : jF ∈ List.range r := List.mem_of_find?_eq_some hjF
    have hjF_eq : (cF / Q ^ (2 * jF)) % Q = α := by simpa only [decide_eq_true_eq] using List.find?_some hjF
    have hval_eq : tupleFiberVal Q r red (red (enc αs₀)) α = (cF / Q ^ (2 * jF + 1)) % Q := by
      dsimp only [tupleFiberVal, codeFindVal]; change (((List.range N).find? _).bind _).getD 0 = _
      rw [hcF, Option.bind_some, hjF]; rfl
    have hScF : S (red cF) = true := by rw [hcF_pred.1, hcode₀.2]; exact hSw
    have hcoord := (hred cF (List.mem_range.mp hcF_mem)).mp hScF jF (List.mem_range.mp hjF_mem)
    dsimp only [Q] at hval_eq; rw [hval_eq]; rw [hjF_eq] at hcoord; exact hcoord.symm
  · let Pα := tupleFiberHas Q r red (red (enc αs₀))
    let A : Finset (Fin Q) := Finset.univ.filter fun α : Fin Q => Pα α.val = true
    have hA_card : A.card = ((List.range Q).filter Pα).length := by
      have hnd : ((List.range Q).filter Pα).Nodup := List.nodup_range.filter Pα
      rw [← List.toFinset_card_of_nodup hnd]; refine Finset.card_bij (fun α _ => α.val) ?_ ?_ ?_
      · intro α hα; rw [Finset.mem_filter] at hα
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]; exact ⟨α.isLt, hα.2⟩
      · intro a _ b _ hab; exact Fin.ext hab
      · intro n hn; rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hn
        exact ⟨⟨n, hn.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.2⟩, rfl⟩
    let FTuples : Finset (Fin r → Fin Q) := Finset.univ.filter fun αs => red (enc αs) = w
    have hF_card : FTuples.card = (T.filter fun c => red c = w).card := by
      refine Finset.card_bij (fun αs _ => enc αs) ?_ ?_ ?_
      · intro αs hαs; rw [Finset.mem_filter] at hαs ⊢
        exact ⟨Finset.mem_image.mpr ⟨αs, Finset.mem_univ _, rfl⟩, hαs.2⟩
      · intro a _ b _ hab; exact henc_inj hab
      · intro c hc; rw [Finset.mem_filter] at hc
        rcases Finset.mem_image.mp hc.1 with ⟨αs, _, rfl⟩
        exact ⟨αs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩, rfl⟩
    have hF_sub : FTuples ⊆ Fintype.piFinset (fun _ : Fin r => A) := by
      intro αs hαs; rw [Finset.mem_filter] at hαs; rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩; dsimp only [Pα, tupleFiberHas]; rw [List.any_eq_true]
      refine ⟨enc αs, List.mem_range.mpr (henc_spec αs).1, ?_⟩; rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hαs.2.trans hcode₀.2.symm, ?_⟩; dsimp only [codeHasAlpha]; rw [List.any_eq_true]
      exact ⟨j.val, List.mem_range.mpr j.isLt, decide_eq_true_eq.mpr ((henc_spec αs).2 j).1⟩
    have hpow_le : (T.filter fun c => red c = w).card ≤ A.card ^ r := by
      rw [← hF_card]
      calc FTuples.card
          ≤ (Fintype.piFinset (fun _ : Fin r => A)).card := Finset.card_le_card hF_sub
        _ = ∏ _ : Fin r, A.card := Fintype.card_piFinset _
        _ = A.card ^ r := by simp
    have hlt_pow : (m - 1) ^ r < A.card ^ r := Nat.lt_of_lt_of_le hfib hpow_le
    have hlt_A : m - 1 < A.card := by
      by_contra hge; exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) r) hlt_pow
    change m ≤ ((List.range Q).filter Pα).length; omega

/-- First `m` elements of `[0, pow2k)` satisfying `has`. -/
def firstMAlphas (pow2k m : Nat) (has : Nat → Bool) : List Nat :=
  ((List.range pow2k).filter has).take m

/-- Pure-`Nat` Lagrange basis term for node `α` evaluated at `z` in `𝔽₂[X] / (f)`. -/
def natLagrangeTerm (k f : Nat) (pts : List Nat) (val : Nat → Nat) (α z : Nat) : Nat :=
  let num := pts.foldl (fun acc β => if β = α then acc else gf2MulMod k f acc (gf2Xor z β)) 1
  let den := pts.foldl (fun acc β => if β = α then acc else gf2MulMod k f acc (gf2Xor α β)) 1
  gf2MulMod k f (val α) (gf2MulMod k f num (gf2PowMod k f den (2 ^ k - 2)))

/-- Pure-`Nat` Lagrange interpolation evaluated at `z` over `firstMAlphas (2^k) m has`. -/
def natLagrangeEval (k f m : Nat) (has : Nat → Bool) (val : Nat → Nat) (z : Nat) : Nat :=
  let pts := firstMAlphas (2 ^ k) m has; pts.foldl (fun acc α => gf2Xor acc (natLagrangeTerm k f pts val α z)) 0

/-- Pure-`Nat` characteristic-2 DFT coordinate `i` of `natLagrangeEval` using generator `ω`. -/
def natLagrangeDft (k f ω m : Nat) (has : Nat → Bool) (val : Nat → Nat) (i : Nat) : Nat :=
  let ωInv := gf2PowMod k f ω (2 ^ k - 2); let ωInvI := gf2PowMod k f ωInv i
  ((List.range (2 ^ k - 1)).foldl
    (fun (st : Nat × Nat × Nat) _ =>
      let ev := natLagrangeEval k f m has val st.2.1
      (gf2Xor st.1 (gf2MulMod k f st.2.2 ev), gf2MulMod k f st.2.1 ω, gf2MulMod k f st.2.2 ωInvI))
    (0, 1, 1)).1

/-- Boolean bit recovered by `natLagrangeDft` at coordinate `i`. -/
def natLagrangeDftBit (k f ω m : Nat) (has : Nat → Bool) (val : Nat → Nat) (i : Nat) : Bool :=
  decide (natLagrangeDft k f ω m has val i = 1)

private theorem adjoinRoot_mk_foldl_xor {f : Nat} (g : Nat → Nat) : ∀ (l : List Nat) (acc : Nat),
      AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (l.foldl (fun a x => gf2Xor a (g x)) acc)) =
        AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly acc) +
          (l.map fun x => AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly (g x))).sum
  | [], acc => by simp
  | a :: rest, acc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [adjoinRoot_mk_foldl_xor g rest (gf2Xor acc (g a)), natToGF2Poly_gf2Xor, map_add, add_assoc]

/-- **Algebraic Soundness of `natLagrangeDftBit`:** Under any irreducible `f` of degree `k ≥ 2`, primitive `ω` of
order `2^k - 1`, and sound heavy fiber `(has, val)` agreeing with `streamGF2PolyEval k f b` on at least `m ≤ 2^k - 1`
points, `natLagrangeDftBit` recovers every transcript bit `b i` exactly. -/
theorem natLagrangeDftBit_eq_transcript {k f ω m : Nat} {b : Fin m → Bool}
    {has : Nat → Bool} {val : Nat → Nat} (hk : 2 ≤ k) (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1))
    (hirr : Irreducible (natToGF2Poly f)) (hω1 : 1 ≤ ω) (hω2 : ω < 2 ^ k)
    (hω_ord : orderOf (AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly ω)) = 2 ^ k - 1) (hm_le : m ≤ 2 ^ k - 1)
    (hheavy : m ≤ ((List.range (2 ^ k)).filter has).length)
    (hsound : ∀ α < 2 ^ k, has α = true → val α = streamGF2PolyEval k f b α) :
    ∀ i : Fin m, natLagrangeDftBit k f ω m has val i.val = b i := by
  have hk1 : 1 ≤ k := by omega
  have hdeg0 := (natToGF2Poly_natDegree_eq_iff k f).mpr ⟨hf1, hf2⟩
  have hdeg : (natToGF2Poly f).natDegree = k := hdeg0.1; have hf0 : f ≠ 0 := hdeg0.2
  let _ : Fact (Irreducible (natToGF2Poly f)) := ⟨hirr⟩; let K := AdjoinRoot (natToGF2Poly f)
  let mk : Nat → K := fun n => AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly n)
  let equiv := finPowEquivAdjoinRoot k f hdeg hf0; let _ : Fintype K := Fintype.ofEquiv (Fin (2 ^ k)) equiv
  have hcard : Fintype.card K = 2 ^ k := by rw [Fintype.card_congr equiv.symm, Fintype.card_fin]
  have hchar2 : CharP K 2 := (adjoinRoot_card_and_char2 hdeg hirr).2
  have hmk_inj : ∀ {a c : Nat}, a < 2 ^ k → c < 2 ^ k → mk a = mk c → a = c := by
    intro a c ha hc heq; have h1 : equiv ⟨a, ha⟩ = equiv ⟨c, hc⟩ := heq; exact congrArg Fin.val (equiv.injective h1)
  have hmk1 : mk 1 = (1 : K) := by dsimp only [mk]; rw [natToGF2Poly_eq 1]; simp
  have hmk0 : mk 0 = (0 : K) := by dsimp only [mk]; simp
  have hpow_inv : ∀ x : K, x ^ (2 ^ k - 2) = x⁻¹ := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hpos : 0 < 2 ^ k - 2 := by
        have : 4 ≤ 2 ^ k := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        omega
      rw [zero_pow (by omega), inv_zero]
    · have hunit : IsUnit x := isUnit_iff_ne_zero.mpr hx
      let u : Kˣ := hunit.unit
      have hcardU : Fintype.card Kˣ = 2 ^ k - 1 := by rw [Fintype.card_units, hcard]
      have hpowU : (u : K) ^ (2 ^ k - 1) = 1 := by
        rw [← hcardU, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      have hxpow : x ^ (2 ^ k - 1) = 1 := by simpa [u] using hpowU
      have hmul : x ^ (2 ^ k - 2) * x = 1 := by
        rw [← pow_succ, show 2 ^ k - 2 + 1 = 2 ^ k - 1 by
          have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
          omega, hxpow]
      exact eq_inv_of_mul_eq_one_left hmul
  have hchar2_sub : ∀ x y : K, x - y = x + y := fun x y => by
    have h2y : y + y = 0 := by
      have := CharP.cast_eq_zero K 2
      calc y + y = (2 : K) * y := by ring
        _ = 0 * y := by rw [show (2 : K) = 0 by exact_mod_cast this]
        _ = 0 := zero_mul y
    calc x - y = x - y + (y + y) := by rw [h2y, add_zero]
      _ = x + y := by ring
  let pts := firstMAlphas (2 ^ k) m has
  have hpts_len : pts.length = m := by dsimp only [pts, firstMAlphas]; rw [List.length_take]; omega
  have hpts_nd : pts.Nodup := (List.nodup_range.filter has).take
  have hpts_mem : ∀ α ∈ pts, α < 2 ^ k ∧ has α = true := by
    intro α hα; have hmem := List.mem_of_mem_take hα; rw [List.mem_filter, List.mem_range] at hmem; exact hmem
  let nodes : Fin m → K := fun j => mk (pts[j.val]'(by omega))
  let ys : Fin m → K := fun j => mk (val (pts[j.val]'(by omega)))
  have hnodes_inj : Function.Injective nodes := by
    intro j₁ j₂ hEq; have hlt1 := (hpts_mem (pts[j₁.val]'(by omega)) (List.getElem_mem _)).1
    have hlt2 := (hpts_mem (pts[j₂.val]'(by omega)) (List.getElem_mem _)).1; have hval := hmk_inj hlt1 hlt2 hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hpts_nd).mp hval)
  have hys_eval : ∀ j : Fin m, ys j = (transcriptPoly (boolToField (K := K) b)).eval (nodes j) := by
    intro j; have hm_j := hpts_mem (pts[j.val]'(by omega)) (List.getElem_mem _); dsimp only [ys, nodes, mk]
    rw [hsound _ hm_j.1 hm_j.2, adjoinRoot_mk_streamGF2PolyEval hk1 b hm_j.1]
  have hLagEq : ∀ z < 2 ^ k,
      mk (natLagrangeEval k f m has val z) = (transcriptPoly (boolToField (K := K) b)).eval (mk z) := by
    intro z hz
    have hterm : ∀ j : Fin m, mk (natLagrangeTerm k f pts val (pts[j.val]'(by omega)) z) =
          ys j * lagrangeBasis nodes j (mk z) := by
      intro j; let α := pts[j.val]'(by omega); have hα_lt : α < 2 ^ k := (hpts_mem α (List.getElem_mem _)).1
      have hval_lt : val α < 2 ^ k := by
        rw [hsound α hα_lt (hpts_mem α (List.getElem_mem _)).2]
        exact (streamGF2PolyEvalPrefix_lt_pow hk1 hf1 hf2 b α m le_rfl).1
      let num := pts.foldl (fun acc β => if β = α then acc else gf2MulMod k f acc (gf2Xor z β)) 1
      let den := pts.foldl (fun acc β => if β = α then acc else gf2MulMod k f acc (gf2Xor α β)) 1
      have hfold_lt : ∀ (g : Nat → Nat), (∀ β ∈ pts, g β < 2 ^ k) →
          ∀ (l : List Nat) (acc : Nat), (∀ β ∈ l, β ∈ pts) → acc < 2 ^ k →
            l.foldl (fun a β => if β = α then a else gf2MulMod k f a (g β)) acc < 2 ^ k := by
        intro g _ l; induction l with
        | nil => intro acc _ hacc; exact hacc
        | cons β rest ih =>
            intro acc hsub hacc; simp only [List.foldl_cons]
            refine ih _ (fun u hu => hsub u (List.mem_cons_of_mem β hu)) ?_; split_ifs
            · exact hacc
            · exact gf2MulMod_lt_pow hf1 hf2 hacc
      have h1lt : 1 < 2 ^ k := by
        have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk); omega
      have hnum_lt : num < 2 ^ k := hfold_lt (fun β => gf2Xor z β)
        (fun β hβ => gf2Xor_lt_pow hz (hpts_mem β hβ).1) pts 1 (fun _ h => h) h1lt
      have hden_lt : den < 2 ^ k := hfold_lt (fun β => gf2Xor α β)
        (fun β hβ => gf2Xor_lt_pow hα_lt (hpts_mem β hβ).1) pts 1 (fun _ h => h) h1lt
      have hdenInv_lt : gf2PowMod k f den (2 ^ k - 2) < 2 ^ k := gf2PowMod_lt_pow hk1 hf1 hf2 _
      have hprod_lt : gf2MulMod k f num (gf2PowMod k f den (2 ^ k - 2)) < 2 ^ k :=
        gf2MulMod_lt_pow hf1 hf2 hnum_lt
      have hmk_num : mk num = ∏ l ∈ Finset.univ.erase j, (mk z - nodes l) := by
        dsimp only [num, mk]
        have hlist : ∀ (l : List Nat) (acc : Nat), (∀ β ∈ l, β < 2 ^ k) →
            AdjoinRoot.mk (natToGF2Poly f)
              (natToGF2Poly (l.foldl (fun a β => if β = α then a else gf2MulMod k f a (gf2Xor z β)) acc)) =
              AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly acc) *
                (l.map fun β => if β = α then (1 : K) else mk z - mk β).prod := by
          intro l; induction l with
          | nil => intro acc _; simp
          | cons β rest ih =>
              intro acc hlt; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
              by_cases h : β = α
              · simp only [h, ↓reduceIte, one_mul]; exact ih acc (fun u hu => hlt u (List.mem_cons_of_mem β hu))
              · simp only [h, ↓reduceIte]
                rw [ih _ (fun u hu => hlt u (List.mem_cons_of_mem β hu)),
                  adjoinRoot_mk_gf2MulMod (gf2Xor_lt_pow hz (hlt β (List.mem_cons_self ..))),
                  natToGF2Poly_gf2Xor, map_add, mul_assoc]
                congr 2; exact (hchar2_sub (mk z) (mk β)).symm
        rw [hlist pts 1 (fun β hβ => (hpts_mem β hβ).1)]; change mk 1 * _ = _; rw [hmk1, one_mul]
        have hfin : (pts.map fun β => if β = α then (1 : K) else mk z - mk β).prod =
            ∏ l : Fin m, (if l = j then (1 : K) else mk z - nodes l) := by
          rw [← Fin.prod_ofFn]; congr 1; refine List.ext_getElem (by simp [hpts_len]) (fun r hr1 _ => ?_)
          have hr_m : r < m := by simp [hpts_len] at hr1; exact hr1
          have hr_p : r < pts.length := by omega
          simp only [List.getElem_map, List.getElem_ofFn]
          have heq_iff : pts[r]'hr_p = α ↔ (⟨r, hr_m⟩ : Fin m) = j := by
            dsimp only [α]; rw [List.Nodup.getElem_inj_iff hpts_nd, Fin.ext_iff]
          by_cases h : (⟨r, hr_m⟩ : Fin m) = j
          · simp only [heq_iff.mpr h, h, ↓reduceIte]
          · simp only [show pts[r]'hr_p ≠ α from fun hh => h (heq_iff.mp hh), h, ↓reduceIte, nodes]
        rw [hfin, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp only [↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun l hl => ?_; simp [Finset.ne_of_mem_erase hl, mk]
      have hmk_den : mk den = ∏ l ∈ Finset.univ.erase j, (nodes j - nodes l) := by
        dsimp only [den, mk]
        have hlist : ∀ (l : List Nat) (acc : Nat), (∀ β ∈ l, β < 2 ^ k) →
            AdjoinRoot.mk (natToGF2Poly f)
              (natToGF2Poly (l.foldl (fun a β => if β = α then a else gf2MulMod k f a (gf2Xor α β)) acc)) =
              AdjoinRoot.mk (natToGF2Poly f) (natToGF2Poly acc) *
                (l.map fun β => if β = α then (1 : K) else mk α - mk β).prod := by
          intro l; induction l with
          | nil => intro acc _; simp
          | cons β rest ih =>
              intro acc hlt; simp only [List.foldl_cons, List.map_cons, List.prod_cons]
              by_cases h : β = α
              · simp only [h, ↓reduceIte, one_mul]; exact ih acc (fun u hu => hlt u (List.mem_cons_of_mem β hu))
              · simp only [h, ↓reduceIte]
                rw [ih _ (fun u hu => hlt u (List.mem_cons_of_mem β hu)),
                  adjoinRoot_mk_gf2MulMod (gf2Xor_lt_pow hα_lt (hlt β (List.mem_cons_self ..))),
                  natToGF2Poly_gf2Xor, map_add, mul_assoc]
                congr 2; exact (hchar2_sub (mk α) (mk β)).symm
        rw [hlist pts 1 (fun β hβ => (hpts_mem β hβ).1)]; change mk 1 * _ = _; rw [hmk1, one_mul]
        have hfin : (pts.map fun β => if β = α then (1 : K) else mk α - mk β).prod =
            ∏ l : Fin m, (if l = j then (1 : K) else nodes j - nodes l) := by
          rw [← Fin.prod_ofFn]; congr 1; refine List.ext_getElem (by simp [hpts_len]) (fun r hr1 _ => ?_)
          have hr_m : r < m := by simp [hpts_len] at hr1; exact hr1
          have hr_p : r < pts.length := by omega
          simp only [List.getElem_map, List.getElem_ofFn]
          have heq_iff : pts[r]'hr_p = α ↔ (⟨r, hr_m⟩ : Fin m) = j := by
            dsimp only [α]; rw [List.Nodup.getElem_inj_iff hpts_nd, Fin.ext_iff]
          by_cases h : (⟨r, hr_m⟩ : Fin m) = j
          · simp only [heq_iff.mpr h, h, ↓reduceIte]
          · simp only [show pts[r]'hr_p ≠ α from fun hh => h (heq_iff.mp hh), h, ↓reduceIte, nodes, α]
        rw [hfin, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp only [↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun l hl => ?_; simp [Finset.ne_of_mem_erase hl]
      dsimp only [natLagrangeTerm, lagrangeBasis, ys]
      change mk (gf2MulMod k f (val α) (gf2MulMod k f num (gf2PowMod k f den (2 ^ k - 2)))) = _
      rw [show mk (gf2MulMod k f (val α) (gf2MulMod k f num (gf2PowMod k f den (2 ^ k - 2)))) =
          mk (val α) * mk (gf2MulMod k f num (gf2PowMod k f den (2 ^ k - 2))) from
            adjoinRoot_mk_gf2MulMod hprod_lt,
        show mk (gf2MulMod k f num (gf2PowMod k f den (2 ^ k - 2))) =
          mk num * mk (gf2PowMod k f den (2 ^ k - 2)) from adjoinRoot_mk_gf2MulMod hdenInv_lt,
        show mk (gf2PowMod k f den (2 ^ k - 2)) = (mk den) ^ (2 ^ k - 2) from
          adjoinRoot_mk_gf2PowMod hk1 hden_lt (2 ^ k - 2)]
      rw [hpow_inv, hmk_num, hmk_den]
    dsimp only [natLagrangeEval]
    change mk (pts.foldl (fun acc α => gf2Xor acc (natLagrangeTerm k f pts val α z)) 0) = _
    rw [show mk (pts.foldl (fun acc α => gf2Xor acc (natLagrangeTerm k f pts val α z)) 0) =
        mk 0 + (pts.map fun α => mk (natLagrangeTerm k f pts val α z)).sum from
          adjoinRoot_mk_foldl_xor _ pts 0, hmk0, zero_add]
    have hsum : (pts.map fun α => mk (natLagrangeTerm k f pts val α z)).sum =
        ∑ j : Fin m, ys j * lagrangeBasis nodes j (mk z) := by
      rw [← Fin.sum_ofFn]; congr 1; refine List.ext_getElem (by simp [hpts_len]) (fun r hr1 _ => ?_)
      simp only [List.getElem_map, List.getElem_ofFn]; exact hterm ⟨r, by simp [hpts_len] at hr1; exact hr1⟩
    rw [hsum]; exact lagrangeEval_eq_transcriptPoly_eval (boolToField b) hnodes_inj ys hys_eval (mk z)
  have hω_ne : mk ω ≠ 0 := by intro h0; have := hmk_inj hω2 (Nat.pow_pos (by decide)) (h0.trans hmk0.symm); omega
  let ωU : Kˣ := Units.mk0 (mk ω) hω_ne
  have hωU_ord : orderOf ωU = 2 ^ k - 1 := by
    have h := orderOf_injective (Units.coeHom K) Units.val_injective ωU
    dsimp only [ωU, Units.coeHom_apply] at h; rw [Units.val_mk0] at h; exact h.symm.trans hω_ord
  have hLag_lt : ∀ z, natLagrangeEval k f m has val z < 2 ^ k := fun z => by
    dsimp only [natLagrangeEval]
    have hfold : ∀ (l : List Nat) (acc : Nat), (∀ α ∈ l, α ∈ pts) → acc < 2 ^ k →
        l.foldl (fun a α => gf2Xor a (natLagrangeTerm k f pts val α z)) acc < 2 ^ k := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons α rest ih =>
          intro acc hsub hacc; simp only [List.foldl_cons]
          refine ih _ (fun u hu => hsub u (List.mem_cons_of_mem α hu)) (gf2Xor_lt_pow hacc ?_)
          have hαm := hpts_mem α (hsub α (List.mem_cons_self ..))
          have hval_lt : val α < 2 ^ k := by
            rw [hsound α hαm.1 hαm.2]; exact (streamGF2PolyEvalPrefix_lt_pow hk1 hf1 hf2 b α m le_rfl).1
          exact gf2MulMod_lt_pow hf1 hf2 hval_lt
    exact hfold pts 0 (fun _ h => h) (Nat.pow_pos (by decide))
  intro i; let N := 2 ^ k - 1; let ωInv := gf2PowMod k f ω (2 ^ k - 2); let ωInvI := gf2PowMod k f ωInv i.val
  have hωInv_lt : ωInv < 2 ^ k := gf2PowMod_lt_pow hk1 hf1 hf2 _
  have hωInvI_lt : ωInvI < 2 ^ k := gf2PowMod_lt_pow hk1 hf1 hf2 _
  have hmk_ωInv : mk ωInv = (ωU : K)⁻¹ := by
    dsimp only [ωInv, mk, ωU]; rw [adjoinRoot_mk_gf2PowMod hk1 hω2, hpow_inv, Units.val_mk0]
  have hmk_ωInvI : mk ωInvI = ((ωU : K)⁻¹) ^ i.val := by
    dsimp only [ωInvI, mk]; rw [adjoinRoot_mk_gf2PowMod hk1 hωInv_lt]; exact congrArg (· ^ i.val) hmk_ωInv
  have hdft_loop : ∀ t : Nat,
      let st := (List.range t).foldl
        (fun (st : Nat × Nat × Nat) _ =>
          let ev := natLagrangeEval k f m has val st.2.1
          (gf2Xor st.1 (gf2MulMod k f st.2.2 ev), gf2MulMod k f st.2.1 ω, gf2MulMod k f st.2.2 ωInvI))
        (0, 1, 1)
      st.1 < 2 ^ k ∧ st.2.1 < 2 ^ k ∧ st.2.2 < 2 ^ k ∧
      mk st.2.1 = (ωU : K) ^ t ∧
      mk st.2.2 = ((ωU : K)⁻¹ ^ i.val) ^ t ∧
      mk st.1 = ∑ s : Fin t, ((ωU ^ s.val : Kˣ)⁻¹ : K) ^ i.val *
        (transcriptPoly (boolToField (K := K) b)).eval ((ωU ^ s.val : Kˣ) : K) := by
    intro t
    have h1lt : 1 < 2 ^ k := by
      have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk); omega
    induction t with
    | zero =>
        simp only [List.range_zero, List.foldl_nil, pow_zero, Finset.univ_eq_empty, Finset.sum_empty]
        exact ⟨Nat.pow_pos (by decide), h1lt, h1lt, hmk1, hmk1, hmk0⟩
    | succ t ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only [] at ih ⊢
        obtain ⟨h1lt', h2lt', h3lt', hmk2, hmk3, hmk1'⟩ := ih; set st := (List.range t).foldl
          (fun (st : Nat × Nat × Nat) _ =>
            let ev := natLagrangeEval k f m has val st.2.1
            (gf2Xor st.1 (gf2MulMod k f st.2.2 ev), gf2MulMod k f st.2.1 ω, gf2MulMod k f st.2.2 ωInvI))
          (0, 1, 1)
        refine ⟨gf2Xor_lt_pow h1lt' (gf2MulMod_lt_pow hf1 hf2 h3lt'), gf2MulMod_lt_pow hf1 hf2 h2lt',
          gf2MulMod_lt_pow hf1 hf2 h3lt', ?_, ?_, ?_⟩
        · rw [show mk (gf2MulMod k f st.2.1 ω) = mk st.2.1 * mk ω from adjoinRoot_mk_gf2MulMod hω2,
            hmk2, pow_succ]; rfl
        · rw [show mk (gf2MulMod k f st.2.2 ωInvI) = mk st.2.2 * mk ωInvI from
            adjoinRoot_mk_gf2MulMod hωInvI_lt, hmk3, hmk_ωInvI, pow_succ]
        · rw [show mk (gf2Xor st.1 (gf2MulMod k f st.2.2 (natLagrangeEval k f m has val st.2.1))) =
              mk st.1 + mk st.2.2 * mk (natLagrangeEval k f m has val st.2.1) by
                dsimp only [mk]; rw [natToGF2Poly_gf2Xor, map_add, adjoinRoot_mk_gf2MulMod (hLag_lt _)]]
          rw [hmk1', hmk3, hLagEq st.2.1 h2lt', hmk2, Fin.sum_univ_castSucc]; congr 1
          have hinv_pow : (((ωU : K)⁻¹) ^ i.val) ^ t = (((ωU ^ t : Kˣ)⁻¹ : K) ^ i.val) := by
            simp only [Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, mul_comm]
          rw [hinv_pow]; simp only [Fin.val_last, Units.val_pow_eq_pow_val]
  obtain ⟨hres_lt, _, _, _, _, hres_mk⟩ := hdft_loop N
  have hωU_card : orderOf ωU = Fintype.card Kˣ := by rw [hωU_ord, Fintype.card_units, hcard]
  have hm_card : m ≤ Fintype.card Kˣ := by rw [Fintype.card_units, hcard]; exact hm_le
  have hdft_rec := dft_coeff_recovery (K := K) ωU hωU_card hm_card (boolToField b) i
  dsimp only [dftCoeff] at hdft_rec; simp only [Units.val_inv_eq_inv_val] at hdft_rec
  have hmk_final : mk (natLagrangeDft k f ω m has val i.val) = boolToField (K := K) b i := by
    change mk ((List.range N).foldl _ (0, 1, 1)).1 = _; rw [hres_mk]
    have hcardN : N = Fintype.card Kˣ := by rw [Fintype.card_units, hcard]
    have hsumEq : (∑ s : Fin N, ((ωU ^ s.val : Kˣ)⁻¹ : K) ^ i.val *
          (transcriptPoly (boolToField (K := K) b)).eval ((ωU ^ s.val : Kˣ) : K)) =
        ∑ t : Fin (Fintype.card Kˣ), ((ωU ^ t.val : Kˣ)⁻¹ : K) ^ i.val *
          (transcriptPoly (boolToField (K := K) b)).eval ((ωU ^ t.val : Kˣ) : K) := by
      refine Finset.sum_equiv (Fin.castOrderIso hcardN).toEquiv (fun _ => by simp) (fun s _ => by simp)
    rw [hsumEq]; exact hdft_rec
  have hnat_eq : natLagrangeDft k f ω m has val i.val = if b i then 1 else 0 := by
    have h1lt : 1 < 2 ^ k := by
      have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk); omega
    cases hbi : b i
    · simp only [boolToField, hbi, Bool.false_eq_true, ↓reduceIte] at hmk_final
      exact hmk_inj hres_lt (Nat.pow_pos (by decide)) (hmk_final.trans hmk0.symm)
    · simp only [boolToField, hbi, ↓reduceIte] at hmk_final; exact hmk_inj hres_lt h1lt (hmk_final.trans hmk1.symm)
  dsimp only [natLagrangeDftBit]; rw [hnat_eq]; cases b i <;> rfl

/-! ## Section 7: Circuit Value Problem (`CVP`) Local Transcripts -/

/-- Fan-in-2 Boolean gate with `n` input wires and `m` gate wires. -/
inductive BoolGate (n m : Nat) : Type where
  | input (idx : Fin n)
  | const (val : Bool)
  | notGate (u : Fin m)
  | andGate (u v : Fin m)
  | orGate (u v : Fin m)
  deriving DecidableEq, Repr

/-- Acyclicity predicate requiring every wire referenced by gate `g` to have index `< bound`. -/
def BoolGate.refsLt {n m : Nat} (bound : Nat) : BoolGate n m → Prop
  | .input _ | .const _ => True
  | .notGate u => u.val < bound
  | .andGate u v | .orGate u v => u.val < bound ∧ v.val < bound

/-- Decidability of `BoolGate.refsLt`. -/
instance {n m : Nat} (bound : Nat) (g : BoolGate n m) : Decidable (g.refsLt bound) := by
  cases g with
  | input _ | const _ => exact isTrue trivial
  | notGate u => dsimp [BoolGate.refsLt]; infer_instance
  | andGate u v | orGate u v => dsimp [BoolGate.refsLt]; infer_instance

/-- Fan-in-2 Boolean circuit with `n` inputs, `m` topologically ordered gates, and output wire. -/
structure BoolCircuit (n m : Nat) : Type where
  -- Gate specification for each wire `g : Fin m`.
  gates : Fin m → BoolGate n m
  -- Designated output wire of the circuit.
  output : Fin m

/-- Well-formedness (topological acyclicity) of a `BoolCircuit`: every gate `g` references only strictly earlier gates
`< g.val`. -/
def BoolCircuit.WellFormed {n m : Nat} (C : BoolCircuit n m) : Prop :=
  ∀ g : Fin m, (C.gates g).refsLt g.val

/-- Evaluates a single gate `g` given input assignment `x` and wire transcript `b`. -/
def evalGateLocal {n m : Nat} (g : BoolGate n m) (x : Fin n → Bool) (b : Fin m → Bool) : Bool :=
  match g with
  | .input idx => x idx
  | .const val => val
  | .notGate u => !b u
  | .andGate u v => b u && b v
  | .orGate u v => b u || b v

/-- Local dependence lemma: `evalGateLocal g x b` depends only on coordinates `< bound` when `g.refsLt bound`. -/
theorem evalGateLocal_congr {n m bound : Nat} {g : BoolGate n m} (hg : g.refsLt bound)
    (x : Fin n → Bool) {b₁ b₂ : Fin m → Bool} (hagree : ∀ w : Fin m, w.val < bound → b₁ w = b₂ w) :
    evalGateLocal g x b₁ = evalGateLocal g x b₂ := by
  cases g with
  | input _ | const _ => rfl
  | notGate u => dsimp only [evalGateLocal]; rw [hagree u hg]
  | andGate u v => dsimp only [evalGateLocal]; rw [hagree u hg.1, hagree v hg.2]
  | orGate u v => dsimp only [evalGateLocal]; rw [hagree u hg.1, hagree v hg.2]

private def evalTranscriptAux {n m : Nat} (C : BoolCircuit n m) (hC : C.WellFormed)
    (x : Fin n → Bool) (idx : Nat) (hidx : idx < m) : Bool :=
  match hgate : C.gates ⟨idx, hidx⟩ with
  | .input i => x i
  | .const c => c
  | .notGate u =>
      have hu : u.val < idx := by have h := hC ⟨idx, hidx⟩; rw [hgate] at h; exact h
      !evalTranscriptAux C hC x u.val u.isLt
  | .andGate u v =>
      have huv : u.val < idx ∧ v.val < idx := by have h := hC ⟨idx, hidx⟩; rw [hgate] at h; exact h
      have hu : u.val < idx := huv.1; have hv : v.val < idx := huv.2
      evalTranscriptAux C hC x u.val u.isLt && evalTranscriptAux C hC x v.val v.isLt
  | .orGate u v =>
      have huv : u.val < idx ∧ v.val < idx := by have h := hC ⟨idx, hidx⟩; rw [hgate] at h; exact h
      have hu : u.val < idx := huv.1; have hv : v.val < idx := huv.2
      evalTranscriptAux C hC x u.val u.isLt || evalTranscriptAux C hC x v.val v.isLt
termination_by idx

/-- Canonical gate-by-gate evaluation transcript `Fin m → Bool` of a well-formed `BoolCircuit`. -/
def evalTranscript {n m : Nat} (C : BoolCircuit n m) (hC : C.WellFormed) (x : Fin n → Bool) : Fin m → Bool :=
  fun g => evalTranscriptAux C hC x g.val g.isLt

/-- Fixed-point equation characterizing `evalTranscript C hC x` at every gate `g : Fin m`. -/
theorem evalTranscript_eq {n m : Nat} (C : BoolCircuit n m) (hC : C.WellFormed) (x : Fin n → Bool) (g : Fin m) :
    evalTranscript C hC x g = evalGateLocal (C.gates g) x (evalTranscript C hC x) := by
  dsimp only [evalTranscript]; conv_lhs => unfold evalTranscriptAux
  split <;> rename_i hgate <;> simp [evalGateLocal, evalTranscript, hgate]

/-- Output value of a well-formed `BoolCircuit` on input `x` (`CVP`). -/
def cvpEval {n m : Nat} (C : BoolCircuit n m) (hC : C.WellFormed) (x : Fin n → Bool) : Bool :=
  evalTranscript C hC x C.output

/-- Local gate-by-gate consistency verifier for a candidate circuit transcript `b : Fin m → Bool`: checks every gate
`g : Fin m` using only `O(1)` pointers into `b`. -/
def isValidCircuitTranscript {n m : Nat} (C : BoolCircuit n m) (x : Fin n → Bool) (b : Fin m → Bool) : Bool :=
  decide (∀ g : Fin m, b g = evalGateLocal (C.gates g) x b)

/-- The canonical evaluation transcript always passes `isValidCircuitTranscript`. -/
theorem evalTranscript_isValid {n m : Nat} (C : BoolCircuit n m) (hC : C.WellFormed) (x : Fin n → Bool) :
    isValidCircuitTranscript C x (evalTranscript C hC x) = true := by
  rw [isValidCircuitTranscript, decide_eq_true_eq]; exact evalTranscript_eq C hC x

/-- **Uniqueness of Locally Valid Circuit Transcripts:** Every candidate `b` passing the local gate-by-gate verifier
equals `evalTranscript C hC x`. -/
theorem isValidCircuitTranscript_unique {n m : Nat} (C : BoolCircuit n m) (hC : C.WellFormed)
    (x : Fin n → Bool) {b : Fin m → Bool} (hb : isValidCircuitTranscript C x b = true) :
    b = evalTranscript C hC x := by
  rw [isValidCircuitTranscript, decide_eq_true_eq] at hb; funext g
  suffices hstrong : ∀ k : Nat, ∀ hk : k < m, b ⟨k, hk⟩ = evalTranscript C hC x ⟨k, hk⟩ by
    exact hstrong g.val g.isLt
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk; rw [hb ⟨k, hk⟩, evalTranscript_eq C hC x ⟨k, hk⟩]
      exact evalGateLocal_congr (hC ⟨k, hk⟩) x fun w hw => ih w.val hw w.isLt

/-- **Exact Local-Check Characterization of `CVP` Transcripts:** `b` passes the `O(1)`-pointer local gate verifier if
and only if `b = evalTranscript C hC x`. -/
theorem isValidCircuitTranscript_iff {n m : Nat} (C : BoolCircuit n m) (hC : C.WellFormed)
    (x : Fin n → Bool) (b : Fin m → Bool) : isValidCircuitTranscript C x b = true ↔ b = evalTranscript C hC x :=
  ⟨isValidCircuitTranscript_unique C hC x, fun h => h ▸ evalTranscript_isValid C hC x⟩

/-! ## Section 8: Directed Reachability (`STCON`) Layered Local Transcripts -/

/-- Finite directed graph on vertex set `Fin n`. -/
structure DiGraph (n : Nat) : Type where
  -- Boolean adjacency matrix `adj u v = true` iff directed edge `u → v` is present.
  adj : Fin n → Fin n → Bool

/-- Bellman–Ford bounded reachability: `reachIn G s d v = true` iff `v` is reachable from `s` in `G` via a directed
walk of length at most `d`. -/
def reachIn {n : Nat} (G : DiGraph n) (s : Fin n) : Nat → Fin n → Bool
  | 0, v => decide (v = s)
  | d + 1, v => reachIn G s d v || decide (∃ u : Fin n, reachIn G s d u = true ∧ G.adj u v = true)

/-- Valid directed walk in `G` starting at `s` and ending at `v`, listed by its intermediate and terminal vertices
(`[]` is the zero-step walk `s = v`). -/
def IsWalk {n : Nat} (G : DiGraph n) : Fin n → Fin n → List (Fin n) → Prop
  | s, v, [] => v = s
  | s, v, w :: rest => (w = s ∨ G.adj s w = true) ∧ IsWalk G w v rest

/-- Step-length monotonicity of `reachIn`. -/
theorem reachIn_mono {n : Nat} (G : DiGraph n) (s : Fin n) {d₁ d₂ : Nat} (hle : d₁ ≤ d₂)
    {v : Fin n} (hv : reachIn G s d₁ v = true) : reachIn G s d₂ v = true := by
  induction d₂ with
  | zero =>
      have h0 : d₁ = 0 := by omega
      subst h0; exact hv
  | succ d₂ ih =>
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · dsimp only [reachIn]; rw [ih (Nat.le_of_lt_succ hlt), Bool.true_or]
      · exact hv

/-- Reachability by a single outgoing edge advances `reachIn` by one layer. -/
theorem reachIn_step_edge {n : Nat} (G : DiGraph n) (s : Fin n) {d : Nat} {u v : Fin n}
    (hu : reachIn G s d u = true) (hedge : G.adj u v = true) : reachIn G s (d + 1) v = true := by
  dsimp only [reachIn]; rw [Bool.or_eq_true]; right; rw [decide_eq_true_eq]; exact ⟨u, hu, hedge⟩

/-- Exact equivalence between `reachIn G s d v = true` and existence of a directed walk of length `≤ d` from `s` to
`v`. -/
theorem reachIn_iff_exists_walk {n : Nat} (G : DiGraph n) (s : Fin n) : ∀ (d : Nat) (v : Fin n),
      reachIn G s d v = true ↔ ∃ l : List (Fin n), l.length ≤ d ∧ IsWalk G s v l
  | 0, v => by
      dsimp only [reachIn]; rw [decide_eq_true_eq]; constructor
      · intro h; exact ⟨[], le_rfl, h⟩
      · rintro ⟨l, hl, hw⟩
        cases l with
        | nil => exact hw
        | cons _ _ => simp at hl
  | d + 1, v => by
      dsimp only [reachIn]; rw [Bool.or_eq_true, decide_eq_true_eq, reachIn_iff_exists_walk G s d v]; constructor
      · rintro (⟨l, hl, hw⟩ | ⟨u, hu, hedge⟩)
        · exact ⟨l, Nat.le_succ_of_le hl, hw⟩
        · obtain ⟨l, hl, hw⟩ := (reachIn_iff_exists_walk G s d u).mp hu
          refine ⟨l ++ [v], by simp; omega, ?_⟩
          clear hl hu; induction l generalizing s with
          | nil => dsimp only [IsWalk] at hw; subst hw; exact ⟨Or.inr hedge, rfl⟩
          | cons w rest ih => exact ⟨hw.1, ih w hw.2⟩
      · rintro ⟨l, hl, hw⟩
        cases hrev : l.reverse with
        | nil => have hl0 : l = [] := List.reverse_eq_nil_iff.mp hrev; subst hl0; left; exact ⟨[], Nat.zero_le d, hw⟩
        | cons last prefRev =>
            have hdecomp : l = prefRev.reverse ++ [last] := by have h := congrArg List.reverse hrev; simpa using h
            have hwalk_split : ∀ (a : Fin n) (p : List (Fin n)) (b : Fin n), IsWalk G a v (p ++ [b]) →
                v = b ∧ ∃ u : Fin n, IsWalk G a u p ∧ (b = u ∨ G.adj u b = true) := by
              intro a p; induction p generalizing a with
              | nil => intro b hwb; exact ⟨hwb.2, a, rfl, hwb.1⟩
              | cons w rest ih =>
                  intro b hwb; obtain ⟨hvb, u, hwu, hstep⟩ := ih w b hwb.2; exact ⟨hvb, u, ⟨hwb.1, hwu⟩, hstep⟩
            rw [hdecomp] at hw hl; obtain ⟨hvl, u, hwu, hstep⟩ := hwalk_split s prefRev.reverse last hw; subst hvl
            have hlen : prefRev.reverse.length ≤ d := by
              simp only [List.length_append, List.length_reverse, List.length_singleton] at hl ⊢; omega
            have hu_reach : reachIn G s d u = true :=
              (reachIn_iff_exists_walk G s d u).mpr ⟨prefRev.reverse, hlen, hwu⟩
            rcases hstep with rfl | hedge
            · left; exact ⟨prefRev.reverse, hlen, hwu⟩
            · right; exact ⟨u, hu_reach, hedge⟩

private theorem isWalk_append {n : Nat} (G : DiGraph n) {a b c : Fin n}
    {p q : List (Fin n)} (hp : IsWalk G a b p) (hq : IsWalk G b c q) : IsWalk G a c (p ++ q) := by
  induction p generalizing a with
  | nil => dsimp only [IsWalk] at hp; subst hp; exact hq
  | cons w rest ih => exact ⟨hp.1, ih hp.2⟩

private theorem isWalk_cycle_elim {n : Nat} (G : DiGraph n) (s t : Fin n) : ∀ (l : List (Fin n)), IsWalk G s t l →
      ∃ l' : List (Fin n), l'.length ≤ n ∧ IsWalk G s t l' := by
  intro l; induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
      intro hw
      by_cases hle : l.length ≤ n
      · exact ⟨l, hle, hw⟩
      · let xs : List (Fin n) := s :: l
        have hgt : Fintype.card (Fin n) < xs.length := by simp only [xs, Fintype.card_fin, List.length_cons]; omega
        have hnotnd : ¬ xs.Nodup := by
          intro hnd; have hcard := List.toFinset_card_of_nodup hnd
          have hle_univ : xs.toFinset.card ≤ Fintype.card (Fin n) :=
            Finset.card_le_univ _
          omega
        have hdup : ∃ i j : Fin xs.length, i.val < j.val ∧ xs[i.val] = xs[j.val] := by
          by_contra hall; push Not at hall; apply hnotnd; rw [List.nodup_iff_injective_getElem]; intro i j hij
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt'
          · exact absurd hij (hall i j hlt)
          · exact Fin.ext heq
          · exact absurd hij.symm (hall j i hgt')
        rcases hdup with ⟨i, j, hij, heq⟩
        have hwalk_take_drop : ∀ (a : Fin n) (p : List (Fin n)) (m : Nat) (hm : m ≤ p.length), IsWalk G a t p →
            let ap := a :: p; let v := ap[m]'(by simp [ap]; omega)
            IsWalk G a v (p.take m) ∧ IsWalk G v t (p.drop m) := by
          intro a p m; induction m generalizing a p with
          | zero => intro _ hwp; exact ⟨rfl, hwp⟩
          | succ m ihm =>
              intro hm hwp; cases p with
              | nil => simp at hm
              | cons w rest => have hsub := ihm w rest (by simp at hm; omega) hwp.2; exact ⟨⟨hwp.1, hsub.1⟩, hsub.2⟩
        have hi_le : i.val ≤ l.length := by have := i.isLt; simp [xs] at this; omega
        have hj_le : j.val ≤ l.length := by have := j.isLt; simp [xs] at this; omega
        have h1 := hwalk_take_drop s l i.val hi_le hw; have h2 := hwalk_take_drop s l j.val hj_le hw
        have hshort : IsWalk G s t (l.take i.val ++ l.drop j.val) := by
          refine isWalk_append G h1.1 ?_; simpa only [xs, heq] using h2.2
        have hlen_lt : (l.take i.val ++ l.drop j.val).length < k := by
          simp only [List.length_append, List.length_take, List.length_drop]; omega
        exact ih _ hlen_lt _ rfl hshort

/-- **Pigeonhole Cycle Elimination (`reachIn_stabilizes`):** Reachability on an `n`-vertex graph stabilizes by layer
`n`, so `reachIn G s d v = reachIn G s n v` for all `d ≥ n`. -/
theorem reachIn_stabilizes {n : Nat} (G : DiGraph n) (s v : Fin n) {d : Nat} (hd : n ≤ d) :
    reachIn G s d v = reachIn G s n v := by
  apply Bool.eq_iff_iff.mpr; constructor
  · intro h
    obtain ⟨l, _, hw⟩ := (reachIn_iff_exists_walk G s d v).mp h; obtain ⟨l', hl', hw'⟩ := isWalk_cycle_elim G s v l hw
    exact (reachIn_iff_exists_walk G s n v).mpr ⟨l', hl', hw'⟩
  · exact reachIn_mono G s hd

/-- Unbounded directed reachability predicate `s →* t` in `G`. -/
def Reaches {n : Nat} (G : DiGraph n) (s t : Fin n) : Prop :=
  ∃ d : Nat, reachIn G s d t = true

/-- Directed `s`-`t` connectivity decision function `STCON` (`reachIn G s n t`). -/
def stcon {n : Nat} (G : DiGraph n) (s t : Fin n) : Bool :=
  reachIn G s n t

/-- Exact characterization of `STCON`: `stcon G s t = true ↔ Reaches G s t`. -/
theorem stcon_eq_true_iff {n : Nat} (G : DiGraph n) (s t : Fin n) : stcon G s t = true ↔ Reaches G s t := by
  constructor
  · intro h; exact ⟨n, h⟩
  · rintro ⟨d, hd⟩
    rcases le_or_gt d n with hle | hgt
    · exact reachIn_mono G s hle hd
    · rwa [reachIn_stabilizes G s t (Nat.le_of_lt hgt)] at hd

/-- Canonical flattening bijection `Fin (n + 1) × Fin n ≃ Fin ((n + 1) * n)` sending `(d, v)` to `d * n + v`. -/
def layerIdxEquiv (n : Nat) : Fin (n + 1) × Fin n ≃ Fin ((n + 1) * n) where
  toFun dv :=
    ⟨dv.1.val * n + dv.2.val, by
      have h1 : (dv.1.val + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n dv.1.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; have := dv.2.isLt; omega⟩
  invFun idx :=
    have hn : 0 < n := by
      by_contra h0; have : n = 0 := by omega
      subst this; have := idx.isLt; simp at this
    (⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm (n + 1) n))⟩,
     ⟨idx.val % n, Nat.mod_lt idx.val hn⟩)
  left_inv dv := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) dv.2.isLt; apply Prod.ext <;> apply Fin.ext
    · dsimp only; rw [Nat.mul_comm dv.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt dv.2.isLt, Nat.add_zero]
    · dsimp only; rw [Nat.mul_comm dv.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt dv.2.isLt]
  right_inv idx := by apply Fin.ext; dsimp only; rw [Nat.mul_comm (idx.val / n) n]; exact Nat.div_add_mod idx.val n

/-- Flattened Bellman–Ford layered reachability transcript `Fin ((n + 1) * n) → Bool`. -/
def reachTranscript {n : Nat} (G : DiGraph n) (s : Fin n) : Fin ((n + 1) * n) → Bool :=
  fun idx =>
    let dv := (layerIdxEquiv n).symm idx; reachIn G s dv.1.val dv.2

/-- Reading `reachTranscript G s` at `layerIdxEquiv n (d, v)` gives `reachIn G s d.val v`. -/
@[simp] theorem reachTranscript_apply {n : Nat} (G : DiGraph n) (s : Fin n)
    (d : Fin (n + 1)) (v : Fin n) : reachTranscript G s (layerIdxEquiv n (d, v)) = reachIn G s d.val v := by
  dsimp only [reachTranscript]; rw [(layerIdxEquiv n).symm_apply_apply]

/-- Local layer-by-layer consistency verifier for a candidate `STCON` transcript `b : Fin ((n + 1) * n) → Bool`
(checks layer `0` and each transition `d → d + 1` in `O(log n)` space using `O(1)` pointers). -/
def isValidReachTranscript {n : Nat} (G : DiGraph n) (s : Fin n) (b : Fin ((n + 1) * n) → Bool) : Bool :=
  decide (
    (∀ v : Fin n, b (layerIdxEquiv n (⟨0, Nat.zero_lt_succ n⟩, v)) = decide (v = s)) ∧
    (∀ (d : Nat) (hd : d < n) (v : Fin n), b (layerIdxEquiv n (⟨d + 1, Nat.succ_lt_succ hd⟩, v)) =
        (b (layerIdxEquiv n (⟨d, Nat.lt_succ_of_lt hd⟩, v)) ||
          decide (∃ u : Fin n, b (layerIdxEquiv n (⟨d, Nat.lt_succ_of_lt hd⟩, u)) = true ∧ G.adj u v = true))))

/-- The canonical Bellman–Ford transcript always passes `isValidReachTranscript`. -/
theorem reachTranscript_isValid {n : Nat} (G : DiGraph n) (s : Fin n) :
    isValidReachTranscript G s (reachTranscript G s) = true := by
  rw [isValidReachTranscript, decide_eq_true_eq]; refine ⟨fun v => ?_, fun d hd v => ?_⟩
  · simp [reachIn]
  · simp [reachIn]

/-- **Uniqueness of Locally Valid `STCON` Transcripts:** Any candidate `b` passing the local layer-consistency check
equals `reachTranscript G s`. -/
theorem isValidReachTranscript_unique {n : Nat} (G : DiGraph n) (s : Fin n)
    {b : Fin ((n + 1) * n) → Bool} (hb : isValidReachTranscript G s b = true) : b = reachTranscript G s := by
  rw [isValidReachTranscript, decide_eq_true_eq] at hb
  have hlayer : ∀ (d : Nat) (hd : d < n + 1) (v : Fin n), b (layerIdxEquiv n (⟨d, hd⟩, v)) = reachIn G s d v := by
    intro d; induction d with
    | zero => intro _ v; exact hb.1 v
    | succ d ih =>
        intro hd v; have hd' : d < n := Nat.lt_of_succ_lt_succ hd; rw [hb.2 d hd' v, ih (Nat.lt_succ_of_lt hd') v]
        dsimp only [reachIn]; congr 1; refine decide_eq_decide.mpr (exists_congr fun u => ?_)
        rw [ih (Nat.lt_succ_of_lt hd') u]
  funext idx
  have hinv := (layerIdxEquiv n).apply_symm_apply idx; rw [← hinv]; rcases (layerIdxEquiv n).symm idx with ⟨d, v⟩
  rw [reachTranscript_apply]; exact hlayer d.val d.isLt v

/-- **Exact Local-Check Characterization of `STCON` Transcripts:** `b` passes the `O(1)`-pointer local layer verifier
if and only if `b = reachTranscript G s`. -/
theorem isValidReachTranscript_iff {n : Nat} (G : DiGraph n) (s : Fin n) (b : Fin ((n + 1) * n) → Bool) :
    isValidReachTranscript G s b = true ↔ b = reachTranscript G s :=
  ⟨isValidReachTranscript_unique G s, fun h => h ▸ reachTranscript_isValid G s⟩

/-! ## Section 9: Unique-Transcript Zero-Oracle Reconstruction -/

/-- Zero-oracle deterministic search over all representative pairs `p₀ ∈ enumK × enumK`: reconstructs
`candidateFromRep enumK ω N m f p₀`, decodes it to Boolean via `fieldToBool`, and returns the first candidate passing
the local verifier `isValid`. -/
def reconstructUniqueTranscript {K W : Type*} [Field K] [DecidableEq K] [DecidableEq W]
    (enumK : List K) (ω : Kˣ) (N m : Nat) (f : K × K → W) (isValid : (Fin m → Bool) → Bool) : Option (Fin m → Bool) :=
  (enumK.flatMap fun α₀ => enumK.map fun y₀ => (α₀, y₀)).findSome? fun p₀ =>
    match candidateFromRep enumK ω N m f p₀ with
    | none => none
    | some v =>
        match fieldToBool v with
        | none => none
        | some cand => if isValid cand then some cand else none

/-- **Soundness of Zero-Oracle Reconstruction (`reconstructUniqueTranscript_sound`):** Whenever
`reconstructUniqueTranscript` returns `some cand`, `cand` passes `isValid` and therefore equals the unique valid
transcript `bStar` (even without any reduction or sparsity hypothesis). -/
theorem reconstructUniqueTranscript_sound {K W : Type*} [Field K] [DecidableEq K] [DecidableEq W]
    (enumK : List K) (ω : Kˣ) (N m : Nat) (f : K × K → W) (isValid : (Fin m → Bool) → Bool) (bStar : Fin m → Bool)
    (huniq : ∀ b, isValid b = true ↔ b = bStar) {cand : Fin m → Bool}
    (hres : reconstructUniqueTranscript enumK ω N m f isValid = some cand) : cand = bStar := by
  dsimp only [reconstructUniqueTranscript] at hres; obtain ⟨p₀, _, hsome⟩ := List.exists_of_findSome?_eq_some hres
  cases hc : candidateFromRep enumK ω N m f p₀ with
  | none => rw [hc] at hsome; cases hsome
  | some v =>
      rw [hc] at hsome; dsimp only at hsome; cases hb : fieldToBool v with
      | none => rw [hb] at hsome; cases hsome
      | some c =>
          rw [hb] at hsome; dsimp only at hsome; split_ifs at hsome with hv
          · have hce : c = cand := Option.some.inj hsome; exact hce ▸ (huniq c).mp hv

/-- **Unique-Transcript Zero-Oracle Reconstruction Theorem (`reconstruct_unique_valid_transcript`):**
Whenever `isValid` uniquely characterizes `bStar : Fin m → Bool` and `f : K × K → W` many-one
reduces `polyEvalLang (boolToField bStar)` to a set `S` hitting at most `s` positive targets in
`range f` with `s * (m - 1) < |K|` and `m ≤ |Kˣ|`, `reconstructUniqueTranscript` returns
`some bStar` without querying `S`. -/
theorem reconstruct_unique_valid_transcript {K W : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [DecidableEq W] (enumK : List K) (hnd : enumK.Nodup) (hcomp : ∀ x : K, x ∈ enumK)
    (ω : Kˣ) (hω : orderOf ω = Fintype.card Kˣ) {m s : Nat} (hm : m ≤ Fintype.card Kˣ) (bStar : Fin m → Bool)
    (isValid : (Fin m → Bool) → Bool) (huniq : ∀ b, isValid b = true ↔ b = bStar) (f : K × K → W) (S : W → Bool)
    (hred : ∀ p : K × K, polyEvalLang (boolToField (K := K) bStar) p ↔ S (f p) = true)
    (hsparse : ((Finset.univ.image f).filter fun w => S w = true).card ≤ s) (hcard : s * (m - 1) < Fintype.card K) :
    reconstructUniqueTranscript enumK ω (Fintype.card Kˣ) m f isValid = some bStar := by
  obtain ⟨p₀, hp₀⟩ := candidate_list_contains_exact_transcript enumK hnd hcomp ω hω hm
    (boolToField (K := K) bStar) f S hred hsparse hcard
  have hp₀_mem : p₀ ∈ enumK.flatMap fun α₀ => enumK.map fun y₀ => (α₀, y₀) := by
    rw [List.mem_flatMap]; exact ⟨p₀.1, hcomp p₀.1, List.mem_map.mpr ⟨p₀.2, hcomp p₀.2, rfl⟩⟩
  have hp₀_some :
      (match candidateFromRep enumK ω (Fintype.card Kˣ) m f p₀ with
      | none => none
      | some v =>
          match fieldToBool v with
          | none => none
          | some cand => if isValid cand then some cand else none) = some bStar := by
    rw [hp₀]; dsimp only; rw [fieldToBool_boolToField]; have hv : isValid bStar = true := (huniq bStar).mpr rfl
    simp [hv]
  cases hres : reconstructUniqueTranscript enumK ω (Fintype.card Kˣ) m f isValid with
  | none =>
      dsimp only [reconstructUniqueTranscript] at hres; have hnone := List.findSome?_eq_none_iff.mp hres p₀ hp₀_mem
      rw [hp₀_some] at hnone; cases hnone
  | some cand =>
      congr 1; exact reconstructUniqueTranscript_sound enumK ω (Fintype.card Kˣ) m f isValid bStar huniq hres

/-- **Zero-Oracle Reconstruction for `CVP` (`cvp_reconstruct_from_sparse_reduction`):** Given a many-one reduction `f`
from `polyEvalLang (boolToField (evalTranscript C hC x))` to a sparse set `S`, `reconstructUniqueTranscript` recovers
`evalTranscript C hC x` and decides `cvpEval C hC x` exactly without querying `S`. -/
theorem cvp_reconstruct_from_sparse_reduction {K W : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [DecidableEq W] (enumK : List K) (hnd : enumK.Nodup) (hcomp : ∀ x : K, x ∈ enumK)
    (ω : Kˣ) (hω : orderOf ω = Fintype.card Kˣ) {n m s : Nat} (hm : m ≤ Fintype.card Kˣ)
    (C : BoolCircuit n m) (hC : C.WellFormed) (x : Fin n → Bool) (f : K × K → W) (S : W → Bool) (hred : ∀ p : K × K,
      polyEvalLang (boolToField (K := K) (evalTranscript C hC x)) p ↔ S (f p) = true)
    (hsparse : ((Finset.univ.image f).filter fun w => S w = true).card ≤ s) (hcard : s * (m - 1) < Fintype.card K) :
    reconstructUniqueTranscript enumK ω (Fintype.card Kˣ) m f (isValidCircuitTranscript C x) =
      some (evalTranscript C hC x) ∧
    (reconstructUniqueTranscript enumK ω (Fintype.card Kˣ) m f (isValidCircuitTranscript C x)).map
      (fun b => b C.output) = some (cvpEval C hC x) := by
  have hrec := reconstruct_unique_valid_transcript enumK hnd hcomp ω hω hm
    (evalTranscript C hC x) (isValidCircuitTranscript C x)
    (isValidCircuitTranscript_iff C hC x) f S hred hsparse hcard
  exact ⟨hrec, by rw [hrec]; rfl⟩

/-- **Zero-Oracle Reconstruction for `STCON` (`stcon_reconstruct_from_sparse_reduction`):** Given a many-one reduction
`f` from `polyEvalLang (boolToField (reachTranscript G s))` to a sparse set `S`, `reconstructUniqueTranscript`
recovers `reachTranscript G s` and decides `stcon G s t` exactly without querying `S`. -/
theorem stcon_reconstruct_from_sparse_reduction {K W : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [DecidableEq W] (enumK : List K) (hnd : enumK.Nodup) (hcomp : ∀ x : K, x ∈ enumK)
    (ω : Kˣ) (hω : orderOf ω = Fintype.card Kˣ) {n sBound : Nat} (hm : (n + 1) * n ≤ Fintype.card Kˣ)
    (G : DiGraph n) (s t : Fin n) (f : K × K → W) (S : W → Bool) (hred : ∀ p : K × K,
      polyEvalLang (boolToField (K := K) (reachTranscript G s)) p ↔ S (f p) = true)
    (hsparse : ((Finset.univ.image f).filter fun w => S w = true).card ≤ sBound)
    (hcard : sBound * ((n + 1) * n - 1) < Fintype.card K) :
    reconstructUniqueTranscript enumK ω (Fintype.card Kˣ) ((n + 1) * n) f
      (isValidReachTranscript G s) = some (reachTranscript G s) ∧
    (reconstructUniqueTranscript enumK ω (Fintype.card Kˣ) ((n + 1) * n) f
      (isValidReachTranscript G s)).map
      (fun b => b (layerIdxEquiv n (⟨n, Nat.lt_succ_self n⟩, t))) = some (stcon G s t) := by
  have hrec := reconstruct_unique_valid_transcript enumK hnd hcomp ω hω hm
    (reachTranscript G s) (isValidReachTranscript G s) (isValidReachTranscript_iff G s) f S hred hsparse hcard
  refine ⟨hrec, ?_⟩; rw [hrec]; simp [stcon]

/-- Fixed-width little-endian binary bit list of length `w` encoding `v : Nat`. -/
def natToBits (w v : Nat) : List Bool :=
  (List.range w).map fun i => decide ((v / 2 ^ i) % 2 = 1)

/-- Length of `natToBits w v` is `w`. -/
@[simp] theorem natToBits_length (w v : Nat) : (natToBits w v).length = w := by simp [natToBits]

/-- Decodes a little-endian bit slice into `Nat`. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: tl => (if b then 1 else 0) + 2 * bitsToNat tl

/-- Exact modulo-power-of-2 evaluation of `bitsToNat (natToBits w v)`. -/
theorem bitsToNat_natToBits_mod : ∀ (w v : Nat), bitsToNat (natToBits w v) = v % 2 ^ w
  | 0, v => by simp [natToBits, bitsToNat, Nat.mod_one]
  | w + 1, v => by
      have hmap : natToBits (w + 1) v = decide (v % 2 = 1) :: natToBits w (v / 2) := by
        dsimp only [natToBits]; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.pow_zero, Nat.div_one, List.cons.injEq, true_and]; refine List.map_congr_left fun i _ => ?_
        dsimp only [Function.comp_apply]; rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2 (2 ^ i)]
      rw [hmap, bitsToNat, bitsToNat_natToBits_mod w (v / 2)]; have hmod2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      have hdiv : v % 2 ^ (w + 1) = v % 2 + 2 * ((v / 2) % 2 ^ w) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul]
      rcases hmod2 with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Extracting a width-`w` slice from `natToBits W code` at offset `start` shifts by `2 ^ start`. -/
theorem natToBits_drop_take (W code start w : Nat) (h : start + w ≤ W) :
    ((natToBits W code).drop start).take w = natToBits w (code / 2 ^ start) := by
  refine List.ext_getElem (by simp; omega) (fun i hi1 hi2 => ?_)
  simp only [List.getElem_take, List.getElem_drop, natToBits, List.getElem_map, List.getElem_range]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Counts leading `true` bits of a binary word. -/
def countLeadingOnes : List Bool → Nat
  | true :: tl => countLeadingOnes tl + 1
  | _ => 0

/-- Leading ones of `List.replicate k true ++ false :: tl` equal `k`. -/
theorem countLeadingOnes_rep_false (k : Nat) (tl : List Bool) :
    countLeadingOnes (List.replicate k true ++ false :: tl) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, countLeadingOnes, ih]

/-- Leading ones of a word never exceed its length. -/
theorem countLeadingOnes_le_len : ∀ w : List Bool, countLeadingOnes w ≤ w.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: tl => Nat.succ_le_succ (countLeadingOnes_le_len tl)

/-! ## Section 10: Self-Verifiable `CVP` State Transcript & `CorePolyTimeFn` Evaluators -/

section CVPTranscript

open PNP.OracleCircuit (Word lookup)
open PNP.AlogtimeAndBFVP (cvpStep cvpWord)
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_tailW_of core_fst_of
  core_snd core_snd_of core_comp core_pair core_append core_ite core_iteBool core_headBit
  core_isNil_of core_loopBits_bounded)
open PNP.ProofAutomatabilityCore (core_reverse_of)

private theorem core_headBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun u => by
    cases f u with | nil => rfl | cons b _ => cases b <;> rfl

private theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl

private theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u && q u]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun u => by cases p u <;> rfl

private theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u || q u]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun u => by cases p u <;> rfl

private theorem core_splitAt {kFn wFn : Word → Word}
    (hk : CorePolyTimeFn kFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => pairWord ((wFn u).take (kFn u).length) ((wFn u).drop (kFn u).length)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let t := fstWord acc; let r := sndWord acc; if r.isEmpty then acc else pairWord (t ++ [r.headD false]) r.tail
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd; have ht := core_fst_of hacc; have hr := core_snd_of hacc
    exact (core_iteBool (core_isNil_of hr) hacc
      (core_pair (core_append ht (core_headBool hr)) (core_tailW_of hr))).of_eq fun _ => rfl
  rcases hw with ⟨ww⟩
  have hloop := core_loopBits_bounded hk (core_pair (core_const []) ⟨ww⟩) hstep
    (fun u acc => ∃ t r, acc = pairWord t r ∧ t.length + r.length = (wFn u).length)
    (3 * ww.coeff + 2) ww.deg (fun u => ⟨[], wFn u, rfl, Nat.zero_add _⟩) (fun u _ acc ⟨t, r, hacc, hlen⟩ => by
      subst hacc; have h1P : 1 ≤ (u.length + 1) ^ ww.deg := Nat.pow_pos (Nat.succ_pos _); have hwl := ww.len_le u
      refine ⟨by rw [pairWord_length]; nlinarith, ?_⟩
      dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord]; cases hr : r.isEmpty with
      | true => simp only [↓reduceIte]; exact ⟨t, r, rfl, hlen⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; cases r with | nil => simp at hr | cons _ tl =>
          refine ⟨_, tl, rfl, ?_⟩; simp only [List.length_append, List.length_singleton]
          simp only [List.length_cons] at hlen; omega)
  have hfold : ∀ (ks : Word) (n : Nat) (w : Word),
      (ks.foldl (fun a b => step b a w) (pairWord (w.take n) (w.drop n))) =
        pairWord (w.take (n + ks.length)) (w.drop (n + ks.length)) := by
    intro ks; induction ks with
    | nil => intro n w; simp
    | cons hd ks ih =>
        intro n w; rw [List.foldl_cons, List.length_cons]
        have he : step false (pairWord (w.take n) (w.drop n)) w =
            pairWord (w.take (n + 1)) (w.drop (n + 1)) := by
          dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord]
          by_cases hlt : n < w.length
          · rw [List.drop_eq_getElem_cons hlt]
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
              List.tail_cons, List.take_succ_eq_append_getElem hlt]
          · have hge := Nat.le_of_not_lt hlt
            rw [List.drop_eq_nil_of_le hge]; simp only [List.isEmpty_nil, ↓reduceIte,
              List.take_of_length_le hge, List.take_of_length_le (by omega : w.length ≤ n + 1),
              List.drop_eq_nil_of_le (by omega : w.length ≤ n + 1)]
        have hb : ∀ b, step b (pairWord (w.take n) (w.drop n)) w = step false (pairWord (w.take n) (w.drop n)) w :=
          fun _ => rfl
        rw [hb hd, he, ih (n + 1) w, show n + 1 + ks.length = n + (ks.length + 1) by omega]
  exact hloop.of_eq fun u => by simpa using hfold (kFn u) 0 (wFn u)

private theorem core_take {wFn kFn : Word → Word} (hw : CorePolyTimeFn wFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (wFn u).take (kFn u).length) :=
  (core_fst_of (core_splitAt hk hw)).of_eq fun u => by rw [fstWord_pairWord]

private theorem core_drop {wFn kFn : Word → Word} (hw : CorePolyTimeFn wFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (wFn u).drop (kFn u).length) :=
  (core_snd_of (core_splitAt hk hw)).of_eq fun u => by rw [sndWord_pairWord]

private theorem core_cvpStep : CorePolyTimeFn (fun p : Word => cvpStep (fstWord (sndWord p))) := by
  have hacc := core_fst_of core_snd; have hst := core_fst_of hacc
  have hfuel := core_fst_of hst; have hrem := core_snd_of hst; have hvals := core_snd_of hacc
  have hgate := core_fst_of hrem; have hrem' := core_snd_of hrem
  have hop := core_fst_of hgate; have hargs := core_snd_of hgate
  have hb0 := core_headBool hop; have hb1 := core_headBool (core_tailW_of hop)
  have hb2 := core_headBool (core_tailW_of (core_tailW_of hop))
  have hv1 := core_headBool (core_drop hvals (core_fst_of hargs))
  have hv2 := core_headBool (core_drop hvals (core_snd_of hargs))
  have hv := core_iteBool (core_andBool (core_notBool hb0) (core_notBool hb1)) hb2
    (core_iteBool (core_andBool (core_notBool hb0) hb1) (core_notBool hv1)
      (core_iteBool (core_andBool hb0 (core_notBool hb1)) (core_andBool hv1 hv2) (core_orBool hv1 hv2)))
  exact (core_iteBool (core_orBool (core_isNil_of hfuel) (core_isNil_of hrem)) hacc
    (core_pair (core_pair (core_tailW_of hfuel) hrem') (core_append hvals hv))).of_eq fun p => by
      dsimp only [cvpStep]
      cases (fstWord (fstWord (fstWord (sndWord p)))).isEmpty ||
        (sndWord (fstWord (fstWord (sndWord p)))).isEmpty with
      | true => rfl
      | false =>
          cases (fstWord (fstWord (sndWord (fstWord (fstWord (sndWord p)))))).headD false <;>
            cases (fstWord (fstWord (sndWord (fstWord (fstWord (sndWord p)))))).tail.headD false <;> rfl

/-- Unary `k`-prefix padded with `false` to exact length `n` (when `k ≤ n`). -/
def unaryPad (n k : Nat) : Word := List.replicate k true ++ List.replicate (n - k) false

/-- Length of `unaryPad n k` equals `n` whenever `k ≤ n`. -/
theorem unaryPad_length {n k : Nat} (hk : k ≤ n) : (unaryPad n k).length = n := by
  simp only [unaryPad, List.length_append, List.length_replicate]; omega

private def padWordOut (isUnary : Bool) (n : Nat) (w : Word) : Word :=
  if isUnary then unaryPad n (min n w.length) else w.take n ++ List.replicate (n - w.length) false

private theorem core_padWord (isUnary : Bool) {nFn wFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => padWordOut isUnary (nFn u).length (wFn u)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let b := fstWord acc; let rem := fstWord (sndWord acc); let out := sndWord (sndWord acc)
    if b.isEmpty then acc else pairWord b.tail (pairWord rem.tail (out ++
      [if rem.isEmpty then false else if isUnary then true else rem.headD false]))
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd; have hb := core_fst_of hacc
    have hrem := core_fst_of (core_snd_of hacc); have hout := core_snd_of (core_snd_of hacc); cases isUnary with
    | true =>
        have hbit := core_iteBool (core_isNil_of hrem) (core_const [false]) (core_const [true])
        exact (core_iteBool (core_isNil_of hb) hacc
          (core_pair (core_tailW_of hb) (core_pair (core_tailW_of hrem) (core_append hout hbit)))).of_eq fun p => by
            dsimp only [step]
            cases (fstWord (fstWord (sndWord p))).isEmpty <;>
              cases (fstWord (sndWord (fstWord (sndWord p)))).isEmpty <;> rfl
    | false =>
        have hbit := core_iteBool (core_isNil_of hrem) (core_const [false]) (core_headBool hrem)
        exact (core_iteBool (core_isNil_of hb) hacc
          (core_pair (core_tailW_of hb) (core_pair (core_tailW_of hrem) (core_append hout hbit)))).of_eq fun p => by
            dsimp only [step]
            cases (fstWord (fstWord (sndWord p))).isEmpty <;>
              cases (fstWord (sndWord (fstWord (sndWord p)))).isEmpty <;> rfl
  rcases hn with ⟨wn⟩; rcases hw with ⟨ww⟩
  have hloop := core_loopBits_bounded ⟨wn⟩ (core_pair ⟨wn⟩ (core_pair ⟨ww⟩ (core_const []))) hstep
    (fun u acc => ∃ b rem out, acc = pairWord b (pairWord rem out) ∧
      b.length + out.length = (nFn u).length ∧ rem.length ≤ (wFn u).length)
    (6 * wn.coeff + 2 * ww.coeff + 8) (max wn.deg ww.deg)
    (fun u => ⟨nFn u, wFn u, [], rfl, Nat.add_zero _, Nat.le_refl _⟩)
    (fun u _ acc ⟨b, rem, out, hacc, hlen, hrem⟩ => by
      subst hacc; have hnl := wn.len_le u; have hwl := ww.len_le u
      have hpN : (u.length + 1) ^ wn.deg ≤ (u.length + 1) ^ max wn.deg ww.deg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hpW : (u.length + 1) ^ ww.deg ≤ (u.length + 1) ^ max wn.deg ww.deg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have h1P : 1 ≤ (u.length + 1) ^ max wn.deg ww.deg := Nat.pow_pos (Nat.succ_pos _)
      have hn1 := hnl.trans (Nat.mul_le_mul_left _ hpN)
      have hw1 := hrem.trans (hwl.trans (Nat.mul_le_mul_left _ hpW))
      have hbd : (pairWord b (pairWord rem out)).length ≤
          (6 * wn.coeff + 2 * ww.coeff + 8) * (u.length + 1) ^ max wn.deg ww.deg := by
        rw [pairWord_length, pairWord_length]; nlinarith
      refine ⟨hbd, ?_⟩; dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases hb0 : b.isEmpty with
      | true => simp only [↓reduceIte]; exact ⟨b, rem, out, rfl, hlen, hrem⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; cases b with | nil => simp at hb0 | cons _ bt =>
          refine ⟨bt, rem.tail, _, rfl, by simp at hlen ⊢; omega, ?_⟩
          cases rem with
          | nil => simp at hrem ⊢
          | cons _ _ => simp at hrem ⊢; omega)
  have hfold : ∀ (ks b rem out w0 : Word), ks.length ≤ b.length →
      sndWord (sndWord (ks.foldl (fun a c => step c a w0) (pairWord b (pairWord rem out)))) =
        out ++ padWordOut isUnary ks.length rem := by
    intro ks; induction ks with
    | nil => intro b rem out w0 _; simp [padWordOut, unaryPad]
    | cons _ ks ih =>
        intro b rem out w0 hle; cases b with | nil => simp at hle | cons hb bt =>
        rw [List.foldl_cons]
        have hs : step false (pairWord (hb :: bt) (pairWord rem out)) w0 =
            pairWord bt (pairWord rem.tail (out ++
              [if rem.isEmpty then false else if isUnary then true else rem.headD false])) := by
          simp [step]
        rw [hs, ih bt rem.tail _ w0 (by simp at hle; omega)]; simp only [List.length_cons, List.append_assoc]
        congr 1; cases rem with
        | nil => cases isUnary <;> simp [padWordOut, unaryPad, List.replicate_succ]
        | cons r0 rt =>
            cases isUnary
            · simp [padWordOut]
            · simp only [padWordOut, ↓reduceIte, List.length_cons, List.isEmpty_cons,
                Bool.false_eq_true, List.tail_cons, unaryPad]
              rw [show min (ks.length + 1) (rt.length + 1) = min ks.length rt.length + 1 by omega]
              rw [show ks.length + 1 - (min ks.length rt.length + 1) = ks.length - min ks.length rt.length by omega]
              simp only [List.replicate_succ, List.cons_append, List.nil_append]
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    simpa [padWordOut] using hfold (nFn u) (nFn u) (wFn u) [] u le_rfl

private theorem padWordOut_true_eq (n : Nat) (w : Word) : padWordOut true n w = unaryPad n (min n w.length) := rfl

private def cvpRowStep (n : Nat) (acc : Word) : Word :=
  let st := fstWord acc; let rem := sndWord (fstWord st)
  pairWord (cvpStep st) (sndWord acc ++ unaryPad n (min n rem.length))

private def cvpBudStep (u acc : Word) : Word :=
  let bud := fstWord acc; let st := fstWord (sndWord acc); let rows := sndWord (sndWord acc)
  if bud.isEmpty then acc else
    let rem := sndWord (fstWord st)
    pairWord bud.tail (pairWord (cvpStep st) (rows ++ unaryPad u.length (min u.length rem.length)))

/-- Self-verifiable `(u.length + 1) ^ 2`-bit `CVP` state transcript vector for `u : Word`. -/
def cvpTranscriptVec (u : Word) : Word :=
  let init := pairWord (pairWord u u) []
  let rows := sndWord ((u ++ [true]).foldl (fun acc _ => cvpRowStep u.length acc) (pairWord init []))
  let vals := sndWord (u.foldl (fun acc _ => cvpStep acc) init)
  rows ++ (vals.take u.length ++ List.replicate (u.length - vals.length) false) ++ [vals.reverse.headD false]

private theorem cvpFold_inv (u : Word) : ∀ (xs : Word) (fuel rem vals : Word),
    fuel.length + vals.length = u.length → rem.length ≤ u.length →
    let res := xs.foldl (fun acc _ => cvpStep acc) (pairWord (pairWord fuel rem) vals)
    ∃ f' r' v', res = pairWord (pairWord f' r') v' ∧ f'.length + v'.length = u.length ∧
      r'.length ≤ u.length ∧ v'.length ≤ vals.length + xs.length := by
  intro xs; induction xs with
  | nil => intro f r v hfv hr; exact ⟨f, r, v, rfl, hfv, hr, Nat.le_refl _⟩
  | cons _ xs ih =>
      intro f r v hfv hr; rw [List.foldl_cons]
      have hst : ∃ f1 r1 v1, cvpStep (pairWord (pairWord f r) v) = pairWord (pairWord f1 r1) v1 ∧
          f1.length + v1.length = u.length ∧ r1.length ≤ u.length ∧ v1.length ≤ v.length + 1 := by
        dsimp only [cvpStep]; rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        cases hcond : f.isEmpty || r.isEmpty with
        | true => simp only [↓reduceIte]; exact ⟨f, r, v, rfl, hfv, hr, Nat.le_succ _⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hf0 : f.isEmpty = false := by cases hf : f.isEmpty <;> simp [hf] at hcond ⊢
            cases f with | nil => simp at hf0 | cons _ ft =>
            exact ⟨ft, sndWord r, _, rfl, by simp at hfv ⊢; omega, le_trans (sndWord_length_le r) hr, by simp⟩
      obtain ⟨f1, r1, v1, h1, hfv1, hr1, hv1⟩ := hst; rw [h1]
      obtain ⟨f', r', v', h2, hfv', hr', hv'⟩ := ih f1 r1 v1 hfv1 hr1
      exact ⟨f', r', v', h2, hfv', hr', by simp at hv1 hv' ⊢; omega⟩

/-- Exact length `(u.length + 1) * (u.length + 1)` of `cvpTranscriptVec u`. -/
theorem cvpTranscriptVec_length (u : Word) : (cvpTranscriptVec u).length = (u.length + 1) * (u.length + 1) := by
  dsimp only [cvpTranscriptVec]
  have hrows : ∀ (xs : Word) (st rows : Word),
      (∃ f r v, st = pairWord (pairWord f r) v ∧ f.length + v.length = u.length ∧ r.length ≤ u.length) →
      (sndWord (xs.foldl (fun acc _ => cvpRowStep u.length acc) (pairWord st rows))).length =
        rows.length + xs.length * u.length := by
    intro xs; induction xs with
    | nil => intro st rows _; simp
    | cons _ xs ih =>
        intro st rows ⟨f, r, v, hst, hfv, hr⟩; rw [List.foldl_cons]
        have hstep1 : cvpRowStep u.length (pairWord st rows) =
            pairWord (cvpStep st) (rows ++ unaryPad u.length (min u.length r.length)) := by
          dsimp only [cvpRowStep]; rw [fstWord_pairWord, sndWord_pairWord, hst, fstWord_pairWord, sndWord_pairWord]
        obtain ⟨f1, r1, v1, hcvp, hfv1, hr1, _⟩ := cvpFold_inv u [true] f r v hfv hr
        simp only [List.foldl_cons, List.foldl_nil] at hcvp; rw [← hst] at hcvp
        rw [hstep1, ih (cvpStep st) _ ⟨f1, r1, v1, hcvp, hfv1, hr1⟩, List.length_append,
          unaryPad_length (Nat.min_le_left _ _)]
        simp only [List.length_cons]; ring
  have hrLen := hrows (u ++ [true]) (pairWord (pairWord u u) []) [] ⟨u, u, [], rfl, Nat.add_zero _, le_rfl⟩
  simp only [List.length_nil, Nat.zero_add, List.length_append, List.length_singleton] at hrLen
  obtain ⟨_, _, vf, hfin, hfv, _, _⟩ := cvpFold_inv u u u u [] (Nat.add_zero _) le_rfl
  have hval : (sndWord (u.foldl (fun acc _ => cvpStep acc) (pairWord (pairWord u u) []))).length ≤ u.length := by
    rw [hfin, sndWord_pairWord]; omega
  simp only [List.length_append, List.length_replicate, List.length_take, List.length_singleton, hrLen]
  rw [Nat.min_eq_right hval]
  have hadd : (u.length + 1) * u.length +
      ((sndWord (u.foldl (fun acc _ => cvpStep acc) (pairWord (pairWord u u) []))).length +
        (u.length - (sndWord (u.foldl (fun acc _ => cvpStep acc) (pairWord (pairWord u u) []))).length) + 1) =
      (u.length + 1) * (u.length + 1) := by
    rw [Nat.add_sub_of_le hval]; ring
  exact hadd

/-- `cvpTranscriptVec` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_cvpTranscriptVec : CorePolyTimeFn cvpTranscriptVec := by
  have hStep : CorePolyTimeFn
      (fun p => cvpBudStep (sndWord (sndWord p)) (fstWord (sndWord p))) := by
    have hacc := core_fst_of core_snd; have hbud := core_fst_of hacc
    have hst := core_fst_of (core_snd_of hacc); have hrows := core_snd_of (core_snd_of hacc)
    have hrow := core_padWord true (core_snd_of core_snd) (core_snd_of (core_fst_of hst))
    have hcv : CorePolyTimeFn (fun p => cvpStep (fstWord (sndWord (fstWord (sndWord p))))) :=
      (core_comp core_cvpStep (core_pair (core_const []) (core_pair hst (core_const [])))).of_eq
        fun p => by rw [sndWord_pairWord, fstWord_pairWord]
    exact (core_iteBool (core_isNil_of hbud) hacc
      (core_pair (core_tailW_of hbud) (core_pair hcv (core_append hrows hrow)))).of_eq fun p => by
        dsimp only [cvpBudStep]
        by_cases hb : (fstWord (fstWord (sndWord p))).isEmpty = true
        · simp only [hb, ↓reduceIte]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]; rfl
  have hinit : CorePolyTimeFn (fun u => pairWord (u ++ [true]) (pairWord (pairWord (pairWord u u) []) [])) :=
    core_pair (core_append core_id (core_const [true]))
      (core_pair (core_pair (core_pair core_id core_id) (core_const [])) (core_const []))
  have hRowsLoop := core_loopBits_bounded (stepFn := fun _ acc u => cvpBudStep u acc)
    (core_append core_id (core_const [true])) hinit hStep
    (fun u acc => ∃ bud f r v rows, acc = pairWord bud (pairWord (pairWord (pairWord f r) v) rows) ∧
      f.length + v.length = u.length ∧ r.length ≤ u.length ∧ bud.length ≤ u.length + 1 ∧
      bud.length * u.length + rows.length = (u.length + 1) * u.length)
    24 2 (fun u => ⟨u ++ [true], u, u, [], [], rfl, Nat.add_zero _, le_rfl, by simp, by simp⟩)
    (fun u _ acc ⟨bud, f, r, v, rows, hacc, hfv, hr, hbudLe, hbr⟩ => by
      subst hacc
      have hrowsLe : rows.length ≤ (u.length + 1) * u.length := by
        have hle := Nat.le_add_left rows.length (bud.length * u.length); rw [hbr] at hle; exact hle
      have hbd : (pairWord bud (pairWord (pairWord (pairWord f r) v) rows)).length ≤ 24 * (u.length + 1) ^ 2 := by
        rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length]
        have : f.length ≤ u.length := by omega
        have : v.length ≤ u.length := by omega
        nlinarith
      refine ⟨hbd, ?_⟩; dsimp only [cvpBudStep]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]; cases hb : bud.isEmpty with
      | true => simp only [↓reduceIte]; exact ⟨bud, f, r, v, rows, rfl, hfv, hr, hbudLe, hbr⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, sndWord_pairWord, fstWord_pairWord]
          obtain ⟨f1, r1, v1, hcvp, hfv1, hr1, _⟩ := cvpFold_inv u [true] f r v hfv hr
          simp only [List.foldl_cons, List.foldl_nil] at hcvp; rw [hcvp]
          cases bud with | nil => simp at hb | cons _ bt =>
          refine ⟨bt, f1, r1, v1, _, rfl, hfv1, hr1, by simp at hbudLe; omega, ?_⟩
          rw [List.length_append, unaryPad_length (Nat.min_le_left _ _)]
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hbr ⊢; omega)
  have hRowsFold : ∀ (xs bud st rows u : Word), xs.length ≤ bud.length →
      sndWord (sndWord (xs.foldl (fun a _ => cvpBudStep u a) (pairWord bud (pairWord st rows)))) =
        sndWord (xs.foldl (fun a _ => cvpRowStep u.length a) (pairWord st rows)) := by
    intro xs; induction xs with
    | nil => intro bud st rows u _; simp
    | cons _ xs ih =>
        intro bud st rows u hle; cases bud with | nil => simp at hle | cons hb bt =>
        rw [List.foldl_cons, List.foldl_cons]
        have hb1 : cvpBudStep u (pairWord (hb :: bt) (pairWord st rows)) =
            pairWord bt (cvpRowStep u.length (pairWord st rows)) := by
          simp [cvpBudStep, cvpRowStep]
        rw [hb1]; dsimp only [cvpRowStep] at ih ⊢; rw [ih bt _ _ u (by simp at hle; omega)]
  have hRows : CorePolyTimeFn (fun u =>
      sndWord ((u ++ [true]).foldl (fun acc _ => cvpRowStep u.length acc)
        (pairWord (pairWord (pairWord u u) []) []))) :=
    (core_snd_of (core_snd_of hRowsLoop)).of_eq fun u => hRowsFold (u ++ [true]) (u ++ [true]) _ [] u le_rfl
  have hValsLoop := core_loopBits_bounded (stepFn := fun _ acc _ => cvpStep acc) core_id
    (core_pair (core_pair core_id core_id) (core_const [])) core_cvpStep
    (fun u acc => ∃ f r v, acc = pairWord (pairWord f r) v ∧ f.length + v.length = u.length ∧ r.length ≤ u.length)
    6 1 (fun u => ⟨u, u, [], rfl, Nat.add_zero _, le_rfl⟩)
    (fun u _ acc ⟨f, r, v, hacc, hfv, hr⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      obtain ⟨f1, r1, v1, h1, hfv1, hr1, _⟩ := cvpFold_inv u [true] f r v hfv hr
      simpa using ⟨f1, r1, v1, h1, hfv1, hr1⟩)
  have hVals := core_snd_of hValsLoop
  exact (core_append (core_append hRows (core_padWord false core_id hVals))
    (core_headBool (core_reverse_of hVals))).of_eq fun u => by simp [cvpTranscriptVec, padWordOut]

/-- Extract `(fstStart, fstLen, sndStart, sndLen)` of `(u.drop s).take (e - s)`. -/
def parseSlicePair (u : Word) (s e : Nat) : Nat × Nat × Nat × Nat :=
  let k := countLeadingOnes ((u.drop s).take (e - s))
  if s + 2 * k + 1 ≤ e then (s + k + 1, k, s + 2 * k + 1, e - (s + 2 * k + 1)) else (e, 0, e, 0)

private theorem parseUnary_eq_iff : ∀ w : Word,
    (SATCertificate.parseUnary w = none ↔ countLeadingOnes w = w.length) ∧
    (∀ k r, SATCertificate.parseUnary w = some (k, r) ↔
      k = countLeadingOnes w ∧ k < w.length ∧ r = w.drop (k + 1))
  | [] => ⟨by simp [SATCertificate.parseUnary, countLeadingOnes], fun _ _ => by simp [SATCertificate.parseUnary]⟩
  | false :: xs => ⟨by simp [SATCertificate.parseUnary, countLeadingOnes],
      fun k r => by cases k <;> simp [SATCertificate.parseUnary, countLeadingOnes, eq_comm]⟩
  | true :: xs => by
      obtain ⟨hn, hs⟩ := parseUnary_eq_iff xs; refine ⟨?_, fun k r => ?_⟩
      · simp [SATCertificate.parseUnary, countLeadingOnes, hn]
      · cases k with
        | zero => simp [SATCertificate.parseUnary, countLeadingOnes]
        | succ k' =>
            simp only [SATCertificate.parseUnary, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq,
              Nat.add_right_cancel_iff]
            constructor
            · rintro ⟨w1, w2, h, rfl, rfl⟩; obtain ⟨hk, hl, hr⟩ := (hs w1 w2).mp h
              exact ⟨by simp [countLeadingOnes, hk], by simp [hl], by simp [hr]⟩
            · rintro ⟨hk, hl, hr⟩; simp only [countLeadingOnes, Nat.add_right_cancel_iff, List.length_cons,
                Nat.succ_lt_succ_iff, List.drop_succ_cons] at hk hl hr
              exact ⟨k', r, (hs k' r).mpr ⟨hk, hl, hr⟩, rfl, rfl⟩

/-- Exact characterization of `fstWord`/`sndWord` on slice `(u.drop s).take (e - s)` via `parseSlicePair`. -/
theorem parseSlicePair_spec {u : Word} {s e : Nat} (hse : s ≤ e) (heu : e ≤ u.length) :
    let sl := (u.drop s).take (e - s); let res := parseSlicePair u s e; fstWord sl = (u.drop res.1).take res.2.1 ∧
    sndWord sl = (u.drop res.2.2.1).take res.2.2.2 ∧
    s ≤ res.1 ∧ res.1 + res.2.1 ≤ e ∧ s ≤ res.2.2.1 ∧ res.2.2.1 + res.2.2.2 ≤ e ∧
    (sndWord sl).length = res.2.2.2 := by
  dsimp only [parseSlicePair]; set k := countLeadingOnes ((u.drop s).take (e - s)); set sl := (u.drop s).take (e - s)
  have hsl : sl.length = e - s := by simp [sl]; omega
  by_cases hfit : s + 2 * k + 1 ≤ e
  · simp only [hfit, ↓reduceIte]
    obtain ⟨_, hs⟩ := parseUnary_eq_iff sl; have hpu := (hs k (sl.drop (k + 1))).mpr ⟨rfl, by omega, rfl⟩
    have hu : unpairWord sl = some ((sl.drop (k + 1)).take k, sl.drop (2 * k + 1)) := by
      dsimp only [unpairWord]; rw [hpu]; simp only [List.length_drop, hsl]
      simp only [show k ≤ e - s - (k + 1) by omega, ↓reduceIte, List.drop_drop, show k + 1 + k = 2 * k + 1 by omega]
    have hf : fstWord sl = (sl.drop (k + 1)).take k := by simp [fstWord, hu]
    have hsn : sndWord sl = sl.drop (2 * k + 1) := by simp [sndWord, hu]
    rw [hf, hsn]
    have h1 : (sl.drop (k + 1)).take k = (u.drop (s + k + 1)).take k := by
      simp only [sl, List.drop_take, List.drop_drop, List.take_take]
      rw [show s + (k + 1) = s + k + 1 by omega, Nat.min_eq_left (by omega)]
    have h2 : sl.drop (2 * k + 1) = (u.drop (s + 2 * k + 1)).take (e - (s + 2 * k + 1)) := by
      simp only [sl, List.drop_take, List.drop_drop, show s + (2 * k + 1) = s + 2 * k + 1 by omega,
        show e - s - (2 * k + 1) = e - (s + 2 * k + 1) by omega]
    rw [h1, h2]; refine ⟨rfl, rfl, by omega, by omega, by omega, by omega, by simp; omega⟩
  · simp only [hfit, ↓reduceIte]
    have hun : unpairWord sl = none := by
      dsimp only [unpairWord]; cases hpu : SATCertificate.parseUnary sl with
      | none => rfl
      | some kr =>
          obtain ⟨hk, _, hr⟩ := ((parseUnary_eq_iff sl).2 kr.1 kr.2).mp hpu
          dsimp only; rw [hr]; simp only [List.length_drop, hsl]
          have hnot : ¬ kr.1 ≤ e - s - (kr.1 + 1) := by dsimp only [sl] at hk; dsimp only [k, sl] at hfit; omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hf : fstWord sl = [] := by simp [fstWord, hun]
    have hsn : sndWord sl = [] := by simp [sndWord, hun]
    rw [hf, hsn]; exact ⟨by simp, by simp, by omega, by omega, by omega, by omega, rfl⟩

private theorem parseSlicePair_snd_end {u : Word} {s e : Nat} (_hse : s ≤ e) :
    (parseSlicePair u s e).2.2.1 + (parseSlicePair u s e).2.2.2 = e := by
  dsimp only [parseSlicePair]
  by_cases h : s + 2 * countLeadingOnes ((u.drop s).take (e - s)) + 1 ≤ e <;> simp [h]

/-- Count leading `true` bits in row `t` (`0 ≤ t ≤ n`) of a candidate `(n+1)^2`-bit transcript. -/
def cvpRowOnes (n : Nat) (b : Fin ((n + 1) * (n + 1)) → Bool) (t : Nat) (ht : t ≤ n) : Nat :=
  countLeadingOnes ((List.finRange n).map fun j => b ⟨t * n + j.val, by nlinarith [j.isLt]⟩)

/-- Local 1-step `CVP` transition on `(remLen, valsFn)` at step `t` using slice bounds in `u`. -/
def cvpStepLocal (u : Word) (t remLen : Nat) (valsFn : Nat → Bool) : Nat × Bool :=
  if remLen = 0 then (0, false)
  else
    let off := u.length - remLen; let (gS, gL, _, remNextLen) := parseSlicePair u off u.length
    let (opS, opL, aS, aL) := parseSlicePair u gS (gS + gL); let (_, a1L, _, a2L) := parseSlicePair u aS (aS + aL)
    let b0 := decide (0 < opL) && lookup u opS; let b1 := decide (1 < opL) && lookup u (opS + 1)
    let b2 := decide (2 < opL) && lookup u (opS + 2); let v1 := if a1L < t then valsFn a1L else false
    let v2 := if a2L < t then valsFn a2L else false
    let v := if !b0 && !b1 then b2 else if !b0 && b1 then !v1
      else if b0 && !b1 then (v1 && v2) else (v1 || v2)
    (remNextLen, v)

/-- Local logspace-checkable transcript validity predicate for `CVP` on input `u`. -/
def isValidCVPTranscript (u : Word) (b : Fin ((u.length + 1) * (u.length + 1)) → Bool) : Prop :=
  let n := u.length
  (∀ (t : Nat) (ht : t ≤ n) (j : Nat) (hj : j + 1 < n),
    b ⟨t * n + j, by nlinarith⟩ = false → b ⟨t * n + j + 1, by nlinarith⟩ = false) ∧
  (∀ (j : Nat) (hj : j < n), b ⟨j, by nlinarith⟩ = true) ∧
  (∀ (t : Nat) (ht : t < n), let rT := cvpRowOnes n b t (Nat.le_of_lt ht); let rNext := cvpRowOnes n b (t + 1) ht
    (rNext, b ⟨(n + 1) * n + t, by nlinarith⟩) =
      cvpStepLocal u t rT (fun j => if hj : j < n then b ⟨(n + 1) * n + j, by nlinarith⟩ else false)) ∧
  (b ⟨(n + 1) * n + n, by nlinarith⟩ =
    (List.range n).foldl (fun acc t =>
      if ht : t < n then
        if cvpRowOnes n b t (Nat.le_of_lt ht) = 0 then acc else b ⟨(n + 1) * n + t, by nlinarith⟩
      else acc) false)

private theorem countLeadingOnes_unaryPad {n k : Nat} (hk : k ≤ n) : countLeadingOnes (unaryPad n k) = k := by
  induction k generalizing n with
  | zero => cases n <;> simp [unaryPad, countLeadingOnes, List.replicate_succ]
  | succ k ih =>
      cases n with
      | zero => omega
      | succ m =>
          have : unaryPad (m + 1) (k + 1) = true :: unaryPad m k := by simp [unaryPad, List.replicate_succ]
          rw [this, countLeadingOnes, ih (by omega)]

private theorem monotone_list_eq_unaryPad : ∀ xs : Word,
    (∀ j, j + 1 < xs.length → xs[j]! = false → xs[j + 1]! = false) →
    xs = unaryPad xs.length (countLeadingOnes xs)
  | [], _ => rfl
  | true :: tl, hm => by
      have htl := monotone_list_eq_unaryPad tl fun j hj h => by
        simpa using hm (j + 1) (by simp at hj ⊢; omega) (by simpa using h)
      calc true :: tl = true :: unaryPad tl.length (countLeadingOnes tl) := congrArg (true :: ·) htl
        _ = unaryPad (tl.length + 1) (countLeadingOnes tl + 1) := by simp [unaryPad, List.replicate_succ]
  | false :: tl, hm => by
      have hall : ∀ l : Word, (∀ j < l.length, l[j]! = false) → l = List.replicate l.length false := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons b rest ih =>
            intro h; have h0 : b = false := by simpa using h 0 (by simp)
            subst h0; have hrest := ih fun j hj => by simpa using h (j + 1) (by simp; omega)
            rw [hrest]; simp [List.replicate_succ]
      have htl : ∀ j < tl.length, tl[j]! = false := by
        intro j; induction j with
        | zero => intro hj; simpa using hm 0 (by simp; omega) rfl
        | succ j ih => intro hj; exact hm (j + 1) (by simp; omega) (ih (by omega))
      have htlEq := hall tl htl; rw [htlEq]; simp [countLeadingOnes, unaryPad, List.replicate_succ]

private def cvpFoldN (u : Word) (t : Nat) : Word :=
  (List.replicate t true).foldl (fun acc _ => cvpStep acc) (pairWord (pairWord u u) [])

private theorem foldl_const_replicate {α β : Type*} (f : α → α) : ∀ (xs : List β) (init : α),
      xs.foldl (fun a _ => f a) init = (List.replicate xs.length true).foldl (fun a _ => f a) init
  | [], _ => rfl
  | _ :: xs, init => by simp [List.foldl_cons, List.replicate_succ, foldl_const_replicate f xs (f init)]

private theorem cvpFoldN_succ (u : Word) (t : Nat) : cvpFoldN u (t + 1) = cvpStep (cvpFoldN u t) := by
  have hrep : ∀ (k : Nat) (init : Word), (List.replicate (k + 1) true).foldl (fun acc _ => cvpStep acc) init =
        cvpStep ((List.replicate k true).foldl (fun acc _ => cvpStep acc) init) := by
    intro k; induction k with
    | zero => intro init; rfl
    | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons]; exact ih (cvpStep init)
  exact hrep t _

private theorem cvpFoldN_inv (u : Word) : ∀ t ≤ u.length,
    ∃ f r v, cvpFoldN u t = pairWord (pairWord f r) v ∧ f.length + v.length = u.length ∧
      r = u.drop (u.length - r.length) ∧ r.length ≤ u.length ∧ v.length ≤ t ∧
      (0 < r.length → f.length = u.length - t ∧ v.length = t)
  | 0, _ => ⟨u, u, [], rfl, Nat.add_zero _, by simp, le_rfl, le_rfl, fun _ => ⟨by simp, rfl⟩⟩
  | t + 1, ht => by
      obtain ⟨f, r, v, hst, hfv, hrEq, hrLe, hvLe, hact⟩ := cvpFoldN_inv u t (Nat.le_of_succ_le ht)
      rw [cvpFoldN_succ, hst]; dsimp only [cvpStep]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]; cases hr0 : r.isEmpty with
      | true =>
          have hrn : r = [] := List.isEmpty_iff.mp hr0; rw [Bool.or_true]; simp only [↓reduceIte]
          exact ⟨f, r, v, rfl, hfv, hrEq, hrLe, Nat.le_succ_of_le hvLe, fun h => by rw [hrn] at h; cases h⟩
      | false =>
          have hrp : 0 < r.length := by cases r with | nil => simp at hr0 | cons _ _ => simp
          obtain ⟨hfl, hvl⟩ := hact hrp
          have hf_ne : f.isEmpty = false := by cases f with | nil => simp at hfl; omega | cons _ _ => rfl
          rw [hf_ne, Bool.false_or]; simp only [Bool.false_eq_true, ↓reduceIte]; cases f with
          | nil => simp at hf_ne
          | cons _ ft =>
              have hSndEq : sndWord r = u.drop (u.length - (sndWord r).length) := by
                have hsl : r = (u.drop (u.length - r.length)).take (u.length - (u.length - r.length)) := by
                  rw [List.take_of_length_le (by rw [List.length_drop])]; exact hrEq
                have hp := parseSlicePair_spec (u := u) (s := u.length - r.length) (e := u.length) (by omega) le_rfl
                have hEnd := parseSlicePair_snd_end (u := u) (s := u.length - r.length) (e := u.length) (by omega)
                rw [← hsl] at hp; conv_lhs => rw [hp.2.1]
                rw [hp.2.2.2.2.2.2]
                have hStart : (parseSlicePair u (u.length - r.length) u.length).2.2.1 =
                    u.length - (parseSlicePair u (u.length - r.length) u.length).2.2.2 := by omega
                rw [hStart, List.take_of_length_le (by rw [List.length_drop]; omega)]
              exact ⟨ft, sndWord r, _, rfl, by simp at hfv ⊢; omega, hSndEq,
                le_trans (sndWord_length_le r) hrLe, by simp; omega, fun _ => by simp at hfl hvl ⊢; omega⟩

private theorem cvpStepLocal_eq (u : Word) {t : Nat} (_ht : t < u.length)
    {fuel rem vals : Word} (hf_len : fuel.length + vals.length = u.length) (hr_pos : 0 < rem.length)
    (hrem_eq : rem = u.drop (u.length - rem.length)) (hrem_le : rem.length ≤ u.length)
    (hvals_len : vals.length = t) (valsFn : Nat → Bool) (hvf : ∀ j < t, valsFn j = vals[j]!) :
    let st' := cvpStep (pairWord (pairWord fuel rem) vals); let loc := cvpStepLocal u t rem.length valsFn
    ∃ r' v, st' = pairWord (pairWord fuel.tail r') (vals ++ [v]) ∧ r'.length = loc.1 ∧ v = loc.2 ∧
      r' = u.drop (u.length - r'.length) ∧ r'.length ≤ u.length := by
  have hf_ne : fuel.isEmpty = false := by cases fuel with | nil => simp at hf_len; omega | cons _ _ => rfl
  have hr_ne : rem.isEmpty = false := by cases rem with | nil => simp at hr_pos | cons _ _ => rfl
  dsimp only [cvpStep, cvpStepLocal]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hf_ne, hr_ne,
    Bool.false_or, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  simp only [show rem.length ≠ 0 by omega, ↓reduceIte]
  set off := u.length - rem.length
  have hsl0 : rem = (u.drop off).take (u.length - off) := by
    rw [hrem_eq]; exact (List.take_of_length_le (by rw [List.length_drop])).symm
  have hp0 := parseSlicePair_spec (u := u) (s := off) (e := u.length) (by omega) le_rfl
  rw [← hsl0] at hp0; obtain ⟨hGate, hRem', hgS, hgE, hrS, hrE, hRemLen⟩ := hp0
  let gP := parseSlicePair u off u.length
  have hp1 := parseSlicePair_spec (u := u) (s := gP.1) (e := gP.1 + gP.2.1) (Nat.le_add_right _ _) hgE
  simp only [Nat.add_sub_cancel_left] at hp1; rw [← hGate] at hp1; obtain ⟨hOp, hArgs, hopS, hopE, haS, haE, _⟩ := hp1
  let opP := parseSlicePair u gP.1 (gP.1 + gP.2.1); have hopE' : opP.1 + opP.2.1 ≤ u.length := Nat.le_trans hopE hgE
  have haE' : opP.2.2.1 + opP.2.2.2 ≤ u.length := Nat.le_trans haE hgE
  have hp2 := parseSlicePair_spec (u := u) (s := opP.2.2.1) (e := opP.2.2.1 + opP.2.2.2)
    (Nat.le_add_right _ _) haE'
  simp only [Nat.add_sub_cancel_left] at hp2; rw [← hArgs] at hp2; obtain ⟨hA1, hA2, _, ha1E, _, ha2E, _⟩ := hp2
  let aP := parseSlicePair u opP.2.2.1 (opP.2.2.1 + opP.2.2.2)
  have hbLook : ∀ s len i, s + len ≤ u.length →
      (((u.drop s).take len).drop i).headD false = (decide (i < len) && lookup u (s + i)) := by
    intro s len i hsle; by_cases hil : i < len
    · have hdl : ((u.drop s).take len).drop i = u[s + i] :: ((u.drop s).take len).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_take, List.getElem_drop]
      rw [hdl]; simp only [hil, decide_true, Bool.true_and, List.headD_cons, lookup]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    · simp only [hil, decide_false, Bool.false_and]
      rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  have hOp0 := hbLook opP.1 opP.2.1 0 hopE'; have hOp1 := hbLook opP.1 opP.2.1 1 hopE'
  have hOp2 := hbLook opP.1 opP.2.1 2 hopE'
  have hvDrop : ∀ len, (vals.drop len).headD false = if len < t then valsFn len else false := by
    intro len; by_cases hl : len < t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), hvf len hl, List.drop_eq_getElem_cons (by omega),
        List.headD_cons, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), List.drop_eq_nil_of_le (by omega)]; rfl
  have hEnd0 := parseSlicePair_snd_end (u := u) (s := off) (e := u.length) (by omega)
  have ha1E' : aP.1 + aP.2.1 ≤ u.length := Nat.le_trans ha1E haE'
  have ha2E' : aP.2.2.1 + aP.2.2.2 ≤ u.length := Nat.le_trans ha2E haE'
  have hA1Len : (fstWord (sndWord (fstWord rem))).length = aP.2.1 := by
    dsimp only [aP]; rw [hA1, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hA2Len : (sndWord (sndWord (fstWord rem))).length = aP.2.2.2 := by
    dsimp only [aP]; rw [hA2, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  refine ⟨sndWord rem, _, rfl, hRemLen, ?_, ?_, le_trans (sndWord_length_le rem) hrem_le⟩
  · rw [hOp, hA1Len, hA2Len, hvDrop, hvDrop]
    have ht1 : ∀ l : Word, l.tail.headD false = (l.drop 1).headD false := fun l => by cases l <;> rfl
    have ht2 : ∀ l : Word, l.tail.tail.headD false = (l.drop 2).headD false :=
      fun l => by cases l with | nil => rfl | cons _ tl => cases tl <;> rfl
    rw [ht1, ht2]; simp only [List.drop_zero] at hOp0; rw [hOp0, hOp1, hOp2]; rfl
  · have hgEnd : (parseSlicePair u off u.length).2.2.1 + (parseSlicePair u off u.length).2.2.2 = u.length := hEnd0
    conv_lhs => rw [hRem']
    rw [hRemLen, show (parseSlicePair u off u.length).2.2.1 = u.length - (parseSlicePair u off u.length).2.2.2 by omega,
      List.take_of_length_le (by rw [List.length_drop]; omega)]

private def cvpRemLen (u : Word) (t : Nat) : Nat :=
  min u.length (sndWord (fstWord (cvpFoldN u t))).length

private theorem cvpFoldN_vals_ext (u : Word) : ∀ (t₁ t₂ : Nat), t₁ ≤ t₂ → t₂ ≤ u.length →
    ∀ j, j < (sndWord (cvpFoldN u t₁)).length →
      getElem? (sndWord (cvpFoldN u t₂)) j = getElem? (sndWord (cvpFoldN u t₁)) j := by
  intro t₁ t₂ hle ht₂ j hj; induction hle with
  | refl => rfl
  | step hlt ih =>
      rename_i m; obtain ⟨fm, rm, vm, hst, hfv, _, _, hact⟩ := cvpFoldN_inv u m (Nat.le_of_lt ht₂)
      have ihm := ih (Nat.le_of_lt ht₂); rw [cvpFoldN_succ, hst]; dsimp only [cvpStep]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      have hjv : j < vm.length := by
        have hlen_m : (sndWord (cvpFoldN u m)).length = vm.length := by rw [hst, sndWord_pairWord]
        by_contra hge
        have hnone : getElem? (sndWord (cvpFoldN u m)) j = none :=
          List.getElem?_eq_none (by rw [hlen_m]; omega)
        have hsome : getElem? (sndWord (cvpFoldN u t₁)) j = some (getElem (sndWord (cvpFoldN u t₁)) j hj) :=
          List.getElem?_eq_getElem hj
        rw [← ihm, hnone] at hsome; cases hsome
      cases hcond : fm.isEmpty || rm.isEmpty with
      | true => simp only [↓reduceIte, hst, sndWord_pairWord] at ihm ⊢; exact ihm
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
          rw [List.getElem?_append_left (by omega)]; rw [hst, sndWord_pairWord] at ihm; exact ihm

private theorem cvpFoldN_vals_stop (u : Word) : ∀ t ≤ u.length,
    (sndWord (fstWord (cvpFoldN u t))).length = 0 →
    sndWord (cvpFoldN u u.length) = sndWord (cvpFoldN u t) := by
  intro t ht hr0
  have hgen : ∀ k, t ≤ k → k ≤ u.length → cvpFoldN u k = cvpFoldN u t := by
    intro k hle hku; induction hle with
    | refl => rfl
    | step hlt ih =>
        rw [cvpFoldN_succ, ih (Nat.le_of_lt hku)]; obtain ⟨f, r, v, hst, _, _, _, _⟩ := cvpFoldN_inv u t ht
        rw [hst] at hr0 ⊢; rw [fstWord_pairWord, sndWord_pairWord] at hr0
        have hrn : r = [] := List.eq_nil_of_length_eq_zero hr0
        dsimp only [cvpStep]; rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hrn]; simp
  exact congrArg sndWord (hgen u.length ht le_rfl)

private theorem cvpTranscriptVec_lookup (u : Word) : let vf := sndWord (cvpFoldN u u.length)
    (∀ t (_ht : t ≤ u.length) j (_hj : j < u.length),
      lookup (cvpTranscriptVec u) (t * u.length + j) = getElem! (unaryPad u.length (cvpRemLen u t)) j) ∧
    (∀ t (_ht : t < u.length), lookup (cvpTranscriptVec u) ((u.length + 1) * u.length + t) =
        if t < vf.length then vf[t]! else false) ∧
    (lookup (cvpTranscriptVec u) ((u.length + 1) * u.length + u.length) = cvpWord u) := by
  intro vf
  have hRowFold : ∀ (k : Nat), sndWord ((List.replicate k true).foldl (fun acc _ => cvpRowStep u.length acc)
        (pairWord (pairWord (pairWord u u) []) [])) =
        (List.range k).flatMap fun t => unaryPad u.length (cvpRemLen u t) := by
    intro k
    have hgen : ∀ m st rows, st = cvpFoldN u m →
        sndWord ((List.replicate k true).foldl (fun acc _ => cvpRowStep u.length acc) (pairWord st rows)) =
          rows ++ (List.range k).flatMap fun t => unaryPad u.length (cvpRemLen u (m + t)) := by
      induction k with
      | zero => intro m st rows _; simp
      | succ k ih =>
          intro m st rows hst; rw [List.replicate_succ, List.foldl_cons]
          have hs1 : cvpRowStep u.length (pairWord st rows) =
              pairWord (cvpStep st) (rows ++ unaryPad u.length (cvpRemLen u m)) := by
            dsimp only [cvpRowStep, cvpRemLen]; rw [fstWord_pairWord, sndWord_pairWord, hst]
          rw [hs1, ih (m + 1) _ _ (by rw [cvpFoldN_succ, hst]), List.range_succ_eq_map,
            List.flatMap_cons, List.append_assoc, Nat.add_zero]
          congr 2; rw [List.flatMap_map]; congr 1; funext t; rw [show m + 1 + t = m + (t + 1) by omega]
    simpa [cvpFoldN] using hgen 0 (cvpFoldN u 0) [] rfl
  have hVecEq : cvpTranscriptVec u =
      ((List.range (u.length + 1)).flatMap fun t => unaryPad u.length (cvpRemLen u t)) ++
      (vf.take u.length ++ List.replicate (u.length - vf.length) false) ++ [vf.reverse.headD false] := by
    dsimp only [cvpTranscriptVec]
    rw [foldl_const_replicate (cvpRowStep u.length), List.length_append, List.length_singleton, hRowFold]
    have hvf : sndWord (u.foldl (fun acc _ => cvpStep acc) (pairWord (pairWord u u) [])) = vf := by
      dsimp only [vf, cvpFoldN]; rw [foldl_const_replicate]
    rw [hvf]
  have hFlatLen : ∀ m, ((List.range m).flatMap fun t => unaryPad u.length (cvpRemLen u t)).length = m * u.length := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
        dsimp only [cvpRemLen]; rw [unaryPad_length (Nat.min_le_left _ _), Nat.succ_mul]
  have hFlatAt : ∀ m t (ht : t < m) j (hj : j < u.length),
      getElem? ((List.range m).flatMap fun s => unaryPad u.length (cvpRemLen u s)) (t * u.length + j) =
        getElem? (unaryPad u.length (cvpRemLen u t)) j := by
    intro m; induction m with
    | zero => intro t ht; cases ht
    | succ m ih =>
        intro t ht j hj; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        by_cases htm : t < m
        · rw [List.getElem?_append_left (by rw [hFlatLen]; nlinarith), ih t htm j hj]
        · have hte : t = m := by omega
          subst hte
          rw [List.getElem?_append_right (by rw [hFlatLen]; exact Nat.le_add_right _ _),
            hFlatLen, Nat.add_sub_cancel_left]
  obtain ⟨_, _, _, _, _, _, _⟩ := cvpFoldN_inv u u.length le_rfl
  have hvfLen : vf.length ≤ u.length := by
    obtain ⟨f0, _, v0, hst, hfv, _⟩ := cvpFoldN_inv u u.length le_rfl
    change (sndWord (cvpFoldN u u.length)).length ≤ u.length; rw [hst, sndWord_pairWord]; omega
  refine ⟨fun t ht j hj => ?_, fun t ht => ?_, ?_⟩
  · rw [hVecEq]; dsimp only [lookup]
    rw [List.getElem?_append_left (by rw [List.length_append, hFlatLen]; nlinarith),
      List.getElem?_append_left (by rw [hFlatLen]; nlinarith), hFlatAt (u.length + 1) t (Nat.lt_succ_of_le ht) j hj,
      List.getElem!_eq_getElem?_getD]; rfl
  · rw [hVecEq]; dsimp only [lookup]
    have hVLen : (vf.take u.length ++ List.replicate (u.length - vf.length) false).length = u.length := by
      simp [List.length_take]; omega
    rw [List.getElem?_append_left (by rw [List.length_append, hFlatLen, hVLen]; omega),
      List.getElem?_append_right (by rw [hFlatLen]; exact Nat.le_add_right _ _),
      hFlatLen, Nat.add_sub_cancel_left, List.take_of_length_le hvfLen]
    by_cases htv : t < vf.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htv), List.getElem?_append_left htv,
        List.getElem!_eq_getElem?_getD]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htv), List.getElem?_append_right (by omega),
        List.getElem?_replicate, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Option.getD_some]
  · rw [hVecEq]; dsimp only [lookup]
    have hVLen : (vf.take u.length ++ List.replicate (u.length - vf.length) false).length = u.length := by
      simp [List.length_take]; omega
    rw [List.getElem?_append_right (by rw [List.length_append, hFlatLen, hVLen]),
      List.length_append, hFlatLen, hVLen, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]; dsimp only [cvpWord, vf, cvpFoldN]
    rw [← foldl_const_replicate (fun x => cvpStep x) u (pairWord (pairWord u u) [])]

private theorem cvpRowOnes_unaryPad {n k : Nat} (hk : k ≤ n) (b : Fin ((n + 1) * (n + 1)) → Bool)
    (t : Nat) (ht : t ≤ n) (hrow : ∀ j (hj : j < n), b ⟨t * n + j, by nlinarith⟩ = getElem! (unaryPad n k) j) :
    cvpRowOnes n b t ht = k := by
  dsimp only [cvpRowOnes]
  have hmap : ((List.finRange n).map fun j => b ⟨t * n + j.val, by nlinarith [j.isLt]⟩) = unaryPad n k := by
    refine List.ext_getElem (by simp [unaryPad_length hk]) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at hj1 ⊢
    rw [hrow j (by simp at hj1; exact hj1), List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hj2, Option.getD_some]
  rw [hmap]; exact countLeadingOnes_unaryPad hk

private theorem cvpStepLocal_congr (u : Word) (t remLen : Nat) {vf₁ vf₂ : Nat → Bool}
    (h : ∀ j < t, vf₁ j = vf₂ j) : cvpStepLocal u t remLen vf₁ = cvpStepLocal u t remLen vf₂ := by
  dsimp only [cvpStepLocal]; by_cases hr0 : remLen = 0
  · simp [hr0]
  · simp only [hr0, ↓reduceIte, Prod.mk.injEq, true_and]
    have hv : ∀ len, (if len < t then vf₁ len else false) = if len < t then vf₂ len else false := fun len => by
      by_cases hl : len < t <;> simp [hl, h]
    rw [hv, hv]

/-- `cvpTranscriptVec u` satisfies `isValidCVPTranscript u`. -/
theorem cvpTranscriptVec_isValid (u : Word) :
    isValidCVPTranscript u (fun i => lookup (cvpTranscriptVec u) i.val) := by
  obtain ⟨hLookR, hLookV, hLookL⟩ := cvpTranscriptVec_lookup u; set n := u.length; set vf := sndWord (cvpFoldN u n)
  have hRemLe : ∀ t ≤ n, cvpRemLen u t ≤ n := fun t _ => Nat.min_le_left _ _
  have hRowOnes : ∀ t (ht : t ≤ n), cvpRowOnes n (fun i => lookup (cvpTranscriptVec u) i.val) t ht =
      cvpRemLen u t := fun t ht =>
    cvpRowOnes_unaryPad (hRemLe t ht) _ t ht (fun j hj => hLookR t ht j hj)
  have hStepPart : ∀ t (ht : t < n),
      let rT := cvpRowOnes n (fun i => lookup (cvpTranscriptVec u) i.val) t (Nat.le_of_lt ht)
      let rNext := cvpRowOnes n (fun i => lookup (cvpTranscriptVec u) i.val) (t + 1) ht
      (rNext, lookup (cvpTranscriptVec u) ((n + 1) * n + t)) =
        cvpStepLocal u t rT (fun j => if hj : j < n then lookup (cvpTranscriptVec u) ((n + 1) * n + j) else false) := by
    intro t ht; simp only [hRowOnes]
    obtain ⟨ft, rt, vt, hst, hfv, hrtEq, hrtLe, hvtLe, hact⟩ := cvpFoldN_inv u t (Nat.le_of_lt ht)
    have hrT_eq : cvpRemLen u t = rt.length := by
      dsimp [cvpRemLen]; rw [hst, fstWord_pairWord, sndWord_pairWord]; exact min_eq_right hrtLe
    rw [hLookV t ht, hrT_eq]
    by_cases hr0 : rt.length = 0
    · have hvStop : vf = vt := by
        dsimp only [vf]
        exact (cvpFoldN_vals_stop u t (Nat.le_of_lt ht)
          (by rw [hst, fstWord_pairWord, sndWord_pairWord]; exact hr0)).trans
          (by rw [hst, sndWord_pairWord])
      rw [hvStop]
      have hrN0 : cvpRemLen u (t + 1) = 0 := by
        dsimp [cvpRemLen]
        have hst1 : cvpFoldN u (t + 1) = cvpFoldN u t := by
          rw [cvpFoldN_succ, hst]; dsimp only [cvpStep]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
            List.eq_nil_of_length_eq_zero hr0]; simp
        rw [hst1, hst, fstWord_pairWord, sndWord_pairWord, hr0]; simp
      dsimp only [cvpStepLocal]; rw [ite_eq_left_of_eq_true _ _ (eq_true hr0),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrN0]
    · have hrPos : 0 < rt.length := Nat.pos_of_ne_zero hr0
      obtain ⟨_, hvtL⟩ := hact hrPos
      obtain ⟨r', v', hst1, hr'Len, hv'Eq, _, hr'Le⟩ := cvpStepLocal_eq u ht hfv hrPos hrtEq hrtLe hvtL
        (fun j => if hj : j < n then lookup (cvpTranscriptVec u) ((n + 1) * n + j) else false)
        (fun j hj => by
          simp only [show j < n by omega, ↓reduceDIte, hLookV j (by omega)]
          have he := cvpFoldN_vals_ext u t n (Nat.le_of_lt ht) le_rfl j (by rw [hst, sndWord_pairWord]; omega)
          rw [hst, sndWord_pairWord] at he
          have hj_vf : j < vf.length := by
            by_contra hge; have hnone : getElem? vf j = none := List.getElem?_eq_none (by omega)
            have hsome : getElem? vt j = some (getElem vt j (by omega)) := List.getElem?_eq_getElem (by omega)
            rw [← he, hnone] at hsome; cases hsome
          rw [ite_eq_left_of_eq_true _ _ (eq_true hj_vf)]
          dsimp only [vf]; rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, he])
      have hst1' : cvpFoldN u (t + 1) = pairWord (pairWord ft.tail r') (vt ++ [v']) := by
        rw [cvpFoldN_succ, hst, hst1]
      have hrN1 : cvpRemLen u (t + 1) = r'.length := by
        dsimp [cvpRemLen]; rw [hst1', fstWord_pairWord, sndWord_pairWord]; exact min_eq_right hr'Le
      have hvt1_vf : t < vf.length ∧ vf[t]! = v' := by
        have he := cvpFoldN_vals_ext u (t + 1) n ht le_rfl t (by rw [hst1', sndWord_pairWord]; simp [hvtL])
        rw [hst1', sndWord_pairWord] at he
        have hvt1 : getElem? (vt ++ [v']) t = some v' := by
          rw [List.getElem?_append_right (by omega), hvtL, Nat.sub_self]; rfl
        rw [hvt1] at he; have hEqSome : getElem? vf t = some v' := by dsimp only [vf]; exact he
        obtain ⟨ht_vf, _⟩ := List.getElem?_eq_some_iff.mp hEqSome
        exact ⟨ht_vf, by rw [List.getElem!_eq_getElem?_getD, hEqSome]; rfl⟩
      rw [hrN1, hr'Len, ite_eq_left_of_eq_true _ _ (eq_true hvt1_vf.1), hvt1_vf.2, hv'Eq]
  refine ⟨fun t ht j hj h0 => ?_, fun j hj => ?_, hStepPart, ?_⟩
  · dsimp only at h0 ⊢
    rw [hLookR t ht j (by omega)] at h0; rw [Nat.add_assoc, hLookR t ht (j + 1) hj]
    have hk := hRemLe t ht; simp only [unaryPad] at h0 ⊢
    by_cases hlt : j < cvpRemLen u t
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hlt),
        List.getElem?_replicate, ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h0; cases h0
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
        List.getElem?_replicate,
        ite_eq_left_of_eq_true _ _ (eq_true (by simp only [List.length_replicate]; omega))]; rfl
  · rw [show (⟨j, by nlinarith⟩ : Fin ((n + 1) * (n + 1))) = ⟨0 * n + j, by nlinarith⟩ from Fin.ext (by simp)]
    dsimp only; rw [hLookR 0 (Nat.zero_le _) j hj]
    have h0 : cvpRemLen u 0 = n := by dsimp [cvpRemLen, cvpFoldN]; rw [fstWord_pairWord, sndWord_pairWord]; simp [n]
    rw [h0]; simp only [unaryPad, List.getElem!_eq_getElem?_getD, Nat.sub_self, List.replicate_zero,
      List.append_nil, List.getElem?_replicate]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by exact hj))]; rfl
  · dsimp only; rw [hLookL]; dsimp only [cvpWord]
    have hfold_val : ∀ k (hk : k ≤ n), ((List.range k).foldl (fun acc t =>
          if ht : t < n then
            if cvpRowOnes n (fun i => lookup (cvpTranscriptVec u) i.val) t (Nat.le_of_lt ht) = 0 then acc
            else lookup (cvpTranscriptVec u) ((n + 1) * n + t)
          else acc) false) = (sndWord (cvpFoldN u k)).reverse.headD false := by
      intro k; induction k with
      | zero => intro _; simp [cvpFoldN]
      | succ k ih =>
          intro hk
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hk)]
          have hk' : k < n := hk; simp only [hk', ↓reduceDIte]; rw [hRowOnes k (Nat.le_of_lt hk')]
          obtain ⟨fk, rk, vk, hstk, hfv, hrkEq, hrkLe, _, hact⟩ := cvpFoldN_inv u k (Nat.le_of_lt hk')
          have hrK : cvpRemLen u k = rk.length := by
            dsimp [cvpRemLen]; rw [hstk, fstWord_pairWord, sndWord_pairWord]; exact min_eq_right hrkLe
          rw [hrK]
          by_cases hr0 : rk.length = 0
          · have hst1 : cvpFoldN u (k + 1) = cvpFoldN u k := by
              rw [cvpFoldN_succ, hstk]; dsimp only [cvpStep]
              rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                List.eq_nil_of_length_eq_zero hr0]; simp
            rw [ite_eq_left_of_eq_true _ _ (eq_true hr0), hst1]
          · have hrPos : 0 < rk.length := Nat.pos_of_ne_zero hr0
            obtain ⟨_, hvkL⟩ := hact hrPos; rw [ite_eq_right_of_eq_false _ _ (eq_false hr0)]
            have hstp := hStepPart k hk'; simp only [hRowOnes, hrK] at hstp
            have hloc := cvpStepLocal_eq u hk' hfv hrPos hrkEq hrkLe hvkL
              (fun j => if hj : j < n then lookup (cvpTranscriptVec u) ((n + 1) * n + j) else false)
              (fun j hj => by
                have he := cvpFoldN_vals_ext u k n (Nat.le_of_lt hk') le_rfl j (by rw [hstk, sndWord_pairWord]; omega)
                rw [hstk, sndWord_pairWord] at he; simp only [show j < n by omega, ↓reduceDIte, hLookV j (by omega)]
                have hjv : j < vf.length := by
                  have hEqSome : getElem? vf j = some (getElem vk j (by omega)) := by
                    dsimp only [vf]; rw [he, List.getElem?_eq_getElem (by omega)]
                  obtain ⟨hjv', _⟩ := List.getElem?_eq_some_iff.mp hEqSome; exact hjv'
                rw [ite_eq_left_of_eq_true _ _ (eq_true hjv)]
                dsimp only [vf]; rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, he])
            obtain ⟨_, v', hst1, _, hv'Eq, _, _⟩ := hloc
            have hvEq : lookup (cvpTranscriptVec u) ((n + 1) * n + k) = v' := by
              rw [Prod.ext_iff] at hstp; exact hstp.2.trans hv'Eq.symm
            rw [hvEq, cvpFoldN_succ, hstk, hst1, sndWord_pairWord, List.reverse_append]; rfl
    rw [hfold_val n le_rfl]; dsimp [cvpFoldN]; rw [foldl_const_replicate]

private theorem finRange_map_getElem! {α : Type*} [Inhabited α] (n : Nat) (f : Fin n → α) (j : Nat)
    (hj : j < n) : getElem! ((List.finRange n).map f) j = f ⟨j, hj⟩ := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj])]
  simp

/-- Soundness & uniqueness: every `isValidCVPTranscript u b` equals `cvpTranscriptVec u` bit-for-bit, and its final
bit equals `cvpWord u`. -/
theorem isValidCVPTranscript_sound (u : Word) (b : Fin ((u.length + 1) * (u.length + 1)) → Bool)
    (hb : isValidCVPTranscript u b) : (∀ i, b i = lookup (cvpTranscriptVec u) i.val) ∧
      b ⟨(u.length + 1) * u.length + u.length, by nlinarith⟩ = cvpWord u := by
  let cv : Fin ((u.length + 1) * (u.length + 1)) → Bool := fun i => lookup (cvpTranscriptVec u) i.val
  have hcv := cvpTranscriptVec_isValid u; let n := u.length
  have hInd : ∀ t (ht : t ≤ n), cvpRowOnes n b t ht = cvpRowOnes n cv t ht ∧
      ∀ j (hj : j < t), b ⟨(n + 1) * n + j, by nlinarith⟩ = cv ⟨(n + 1) * n + j, by nlinarith⟩ := by
    intro t; induction t with
    | zero =>
        intro ht; refine ⟨?_, fun j hj => by cases hj⟩
        dsimp only [cvpRowOnes]
        have hmap : ((List.finRange n).map fun j => b ⟨0 * n + j.val, by nlinarith [j.isLt]⟩) =
            ((List.finRange n).map fun j => cv ⟨0 * n + j.val, by nlinarith [j.isLt]⟩) :=
          List.map_congr_left fun j _ => by
            rw [show (⟨0 * n + j.val, by nlinarith [j.isLt]⟩ : Fin ((n + 1) * (n + 1))) =
              ⟨j.val, by nlinarith [j.isLt]⟩ from Fin.ext (by simp)]
            exact (hb.2.1 j.val j.isLt).trans (hcv.2.1 j.val j.isLt).symm
        rw [hmap]
    | succ t ih =>
        intro ht; obtain ⟨ihR, ihV⟩ := ih (Nat.le_of_succ_le ht)
        have hStB := hb.2.2.1 t ht; have hStC := hcv.2.2.1 t ht
        have hCon := cvpStepLocal_congr u t (cvpRowOnes n b t (Nat.le_of_lt ht))
          (vf₁ := fun j => if hj : j < n then b ⟨(n + 1) * n + j, by nlinarith⟩ else false)
          (vf₂ := fun j => if hj : j < n then cv ⟨(n + 1) * n + j, by nlinarith⟩ else false)
          (fun j hj => by
            have hjn : j < n := by omega
            simp only [hjn, ↓reduceDIte, ihV j hj])
        dsimp only [n] at hCon ihR; dsimp only at hStB hStC
        rw [hCon] at hStB; rw [ihR] at hStB; rw [← hStC, Prod.mk.injEq] at hStB; refine ⟨hStB.1, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ihV j hlt
        · exact hStB.2
  have hRowEq : ∀ t (ht : t ≤ n) j (hj : j < n), b ⟨t * n + j, by nlinarith⟩ = cv ⟨t * n + j, by nlinarith⟩ := by
    intro t ht j hj; let rb : Word := (List.finRange n).map fun j' => b ⟨t * n + j'.val, by nlinarith [j'.isLt]⟩
    let rc : Word := (List.finRange n).map fun j' => cv ⟨t * n + j'.val, by nlinarith [j'.isLt]⟩
    have hmB := monotone_list_eq_unaryPad rb (fun j' hj' => by
      simp only [rb, List.length_map, List.length_finRange] at hj'
      rw [finRange_map_getElem! n _ j' (by omega), finRange_map_getElem! n _ (j' + 1) hj']
      exact hb.1 t ht j' hj')
    have hmC := monotone_list_eq_unaryPad rc (fun j' hj' => by
      simp only [rc, List.length_map, List.length_finRange] at hj'
      rw [finRange_map_getElem! n _ j' (by omega), finRange_map_getElem! n _ (j' + 1) hj']
      exact hcv.1 t ht j' hj')
    have hEqL : rb = rc := by
      rw [hmB, hmC]; simp only [rb, rc, List.length_map, List.length_finRange]
      have hCB : countLeadingOnes rb = cvpRowOnes n b t ht := rfl
      have hCC : countLeadingOnes rc = cvpRowOnes n cv t ht := rfl; rw [hCB, hCC, (hInd t ht).1]
    have hjR := congrArg (fun l => l[j]!) hEqL
    rw [finRange_map_getElem! n _ j hj, finRange_map_getElem! n _ j hj] at hjR; exact hjR
  have hLastEq : b ⟨(n + 1) * n + n, by nlinarith⟩ = cv ⟨(n + 1) * n + n, by nlinarith⟩ := by
    have hLB := hb.2.2.2; have hLC := hcv.2.2.2; dsimp only [isValidCVPTranscript] at hLB hLC
    have hFoldEq : (List.range n).foldl (fun acc t =>
          if ht : t < n then
            if cvpRowOnes n b t (Nat.le_of_lt ht) = 0 then acc else b ⟨(n + 1) * n + t, by nlinarith⟩
          else acc) false =
        (List.range n).foldl (fun acc t =>
          if ht : t < n then
            if cvpRowOnes n cv t (Nat.le_of_lt ht) = 0 then acc else cv ⟨(n + 1) * n + t, by nlinarith⟩
          else acc) false := by
      congr 1; funext acc t; by_cases ht : t < n
      · simp only [ht, ↓reduceDIte, (hInd t (Nat.le_of_lt ht)).1]
        split_ifs with h0
        · rfl
        · rw [(hInd n le_rfl).2 t ht]
      · simp only [ht, ↓reduceDIte]
    exact (hLB.trans hFoldEq).trans hLC.symm
  have hAll : ∀ i : Fin ((n + 1) * (n + 1)), b i = cv i := by
    intro i
    by_cases h1 : i.val < (n + 1) * n
    · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at h1
      let t := i.val / n; let j := i.val % n
      have hdiv : i.val = t * n + j := by
        calc i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
          _ = t * n + j := by dsimp [t, j]; rw [Nat.mul_comm]
      have ht : t ≤ n := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn0).mpr h1)
      have hj : j < n := Nat.mod_lt i.val hn0; have hi : i = ⟨t * n + j, by nlinarith⟩ := Fin.ext hdiv
      rw [hi]; exact hRowEq t ht j hj
    · by_cases h2 : i.val < (n + 1) * n + n
      · let j := i.val - (n + 1) * n
        have hj : j < n := by omega
        have hlt_j : (n + 1) * n + j < (n + 1) * (n + 1) := by nlinarith
        have hi : i = ⟨(n + 1) * n + j, hlt_j⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hi]; exact (hInd n le_rfl).2 j hj
      · have hi : i = ⟨(n + 1) * n + n, by nlinarith⟩ := Fin.ext (by have := i.isLt; nlinarith)
        rw [hi]; exact hLastEq
  exact ⟨hAll, show b ⟨(n + 1) * n + n, _⟩ = cvpWord u from hLastEq.trans (cvpTranscriptVec_lookup u).2.2⟩

end CVPTranscript

end PNP.CaiSivakumarSparse
