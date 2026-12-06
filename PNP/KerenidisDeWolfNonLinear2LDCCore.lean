/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kerenidis–de Wolf (`2004`) Exponential Lower Bound for Arbitrary (Non-Linear) `2`-Query LDCs

This module formalizes the exponential blocklength lower bound `m ≥ 2^{Ω(η² α² n)}` for
**arbitrary (possibly non-linear) `2`-query Locally Decodable Codes (LDCs)** proved by
Iordanis Kerenidis and Ronald de Wolf (*J. Comput. Syst. Sci.* **69**(3):395–420, 2004,
`doi:10.1016/j.jcss.2004.04.007`; preliminary report `ECCC TR02-059`).

## Related Mechanizations & Scope

Constructively credits external Lean 4 prior art in `https://github.com/cslib-community/cslib-frontier`
(`LocallyDecodable/{Basic,LinearTwoQuery,LowerBound,Matching}.lean`), which formalizes the
linear `2`-query LDC case over `GF(2)`. The present module establishes the strictly stronger
**arbitrary non-linear `2`-query LDC** exponential lower bound via finite density matrices
(`QRAC`), `2`-bit Boolean Fourier decomposition, single-bit Parseval compression, signed
partial-permutation matrix trace moments (non-commutative Khintchine via even-multiplicity tuple
counting), and iterated matrix Cauchy–Schwarz — completely self-contained over `ℚ` with zero
real-analysis or spectral-theorem dependencies.

## Main Components

1. **Arbitrary `2`-Query LDCs & Greedy Matching Extraction (`Section 1`):**
   - `VertexDisjointMatching m`, `maximal_matching_card_ge` (extracting a vertex-disjoint matching
     of size `≥ |E| / (2 Δ)` from any degree-`≤ Δ` `2`-query graph), and `NonLinear2LDC n m`
     requiring **no** linearity of the encoder `encode : (Fin n → Bool) → (Fin m → Bool)` or the
     per-edge binary decoders `decoder i u v : Bool → Bool → Bool`.
   - `bias_iff_prob_ge`: exact equivalence between correlation bias `≥ 2 η · 2^n` and decoding
     success probability `≥ 1/2 + η`.
2. **`2`-Bit Boolean Fourier Split & Single-Bit Parseval Compression (`Section 2`):**
   - `twoBit_fourier_expansion`: exact `{±1}` Fourier decomposition of every `f : Bool → Bool → Bool`.
   - `singleBitCorr_sq_sum_le_one`: Bessel/Parseval inequality `∑_i f̂_j({i})² ≤ 1` for every
     codeword coordinate `j : Fin m`.
   - `singleBitIndices_card_bound`: at most `2 / (η² α)` message indices can be explained by
     single-bit correlations; the remaining `|I₂| ≥ n - 2 / (η² α)` coordinates carry pure
     vertex-disjoint XOR parity correlations of strength `≥ η α m`.
3. **Finite Density Matrices (`QRAC`), Signed Partial Permutations, & Matrix Cauchy–Schwarz (`Section 3`):**
   - `qracDensityMat`: rank-`1` symmetric, PSD, unit-trace `m × m` density matrix `ρ_x = (1/m) w_x w_xᵀ`
     encoding an arbitrary non-linear codeword `C(x)`, together with `1`-query observable advantage
     `qrac_observable_bias_from_matching` (Nayak / Kerenidis–de Wolf reduction).
   - `IsSignedPartialPerm`: closed under matrix multiplication (`isSignedPartialPerm_mul`),
     with uniform trace bound `|M.trace| ≤ m` (`trace_abs_le_of_isSignedPartialPerm`).
   - `quadForm_pow_two_pow_le_trace`: elementary `r`-step Cauchy–Schwarz inequality
     `(wᵀ S w)^{2^r} ≤ (‖w‖²)^{2^r} · Tr(S^{2^r})` for every symmetric `S`.
4. **Even-Multiplicity Tuple Bound & Exponential Lower Bound (`Section 4`):**
   - `evenMultiplicitySeqs_card_le`: injective pair-deletion proof that at most `(2 t)^t k^t`
     sequences in `Fin (2 t) → Fin k` have every symbol occurring evenly often.
   - `signed_matching_sum_trace_moment_le`: exact trace-moment bound
     `E_x[Tr((∑_i (-1)^{x_i} A_i)^{2t})] ≤ m · (2 t k)^t`.
   - `kdw_nonlinear_2ldc_exponential_lb` & `kdw_nonlinear_2ldc_two_pow_lb`:
     `(4 η² α² |I₂|)^t ≤ m · (2 t)^t`, yielding `2^t ≤ m` with `2 t > η² α² n - 2 α`.
5. **Sharpness Witnesses (`Section 5`):**
   - Explicit Hadamard linear `2`-LDC witness matching `m = 2^n` and an explicit provably
     non-linear `2`-LDC witness (`witness_nonlinear_2ldc_strictly_stronger`) showing strictly
     broader applicability than linear `2`-LDC bounds.
-/

set_option autoImplicit false

namespace PNP.KerenidisDeWolfNonLinear2LDCCore

open scoped BigOperators Matrix

/-! ## Section 1: Arbitrary (Non-Linear) `2`-Query LDCs & Greedy Matching Extraction -/

/-- Standard `{+1, -1}` character encoding of a Boolean bit (`false ↦ 1`, `true ↦ -1`). -/
def signRat (b : Bool) : ℚ :=
  if b then -1 else 1

/-- Squaring `signRat b` always equals `1`. -/
theorem signRat_sq (b : Bool) : signRat b ^ 2 = 1 := by
  cases b <;> norm_num [signRat]

/-- Product of `signRat b` with itself is `1`. -/
theorem signRat_mul_self (b : Bool) : signRat b * signRat b = 1 := by
  cases b <;> norm_num [signRat]

/-- Absolute value of `signRat b` equals `1`. -/
theorem abs_signRat (b : Bool) : |signRat b| = 1 := by
  cases b <;> norm_num [signRat]

/-- `signRat` negates under Boolean negation. -/
theorem signRat_not (b : Bool) : signRat (!b) = -signRat b := by
  cases b <;> norm_num [signRat]

/-- `signRat` is multiplicative with respect to Boolean XOR (`xor`). -/
theorem signRat_xor (a b : Bool) : signRat (xor a b) = signRat a * signRat b := by
  cases a <;> cases b <;> norm_num [signRat]

/-- Agreement indicator relation: `signRat a * signRat b = 1` iff `a = b`, and `-1` otherwise. -/
theorem signRat_mul_eq_ite (a b : Bool) :
    signRat a * signRat b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [signRat]

/-- Equivalence between `{±1}` correlation bias `≥ 2 η · 2^n` and decoding probability
`≥ 1/2 + η` over uniform `x : Fin n → Bool`. -/
theorem bias_iff_prob_ge {n : Nat} (f g : (Fin n → Bool) → Bool) (η : ℚ) :
    2 * η * (2 ^ n : ℚ) ≤ ∑ x : Fin n → Bool, signRat (f x) * signRat (g x) ↔
      (1 / 2 + η) * (2 ^ n : ℚ) ≤
        ((Finset.univ.filter fun x : Fin n → Bool => f x = g x).card : ℚ) := by
  have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp
  let S := Finset.univ.filter fun x : Fin n → Bool => f x = g x
  let T := Finset.univ.filter fun x : Fin n → Bool => ¬(f x = g x)
  have hsum :
      ∑ x : Fin n → Bool, signRat (f x) * signRat (g x) =
        2 * (S.card : ℚ) - (2 ^ n : ℚ) := by
    have h1 :
        ∑ x : Fin n → Bool, signRat (f x) * signRat (g x) =
          ∑ x : Fin n → Bool, (if f x = g x then (1 : ℚ) else -1) :=
      Finset.sum_congr rfl fun x _ => signRat_mul_eq_ite (f x) (g x)
    rw [h1]
    have hsplit :
        ∑ x : Fin n → Bool, (if f x = g x then (1 : ℚ) else -1) =
          (S.card : ℚ) - (T.card : ℚ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      simp only [S, T, mul_one, mul_neg]
      ring
    have hadd : S.card + T.card = 2 ^ n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
        (p := fun x : Fin n → Bool => f x = g x)
      simpa [S, T, hcard_univ] using this
    have haddQ : (S.card : ℚ) + (T.card : ℚ) = (2 ^ n : ℚ) := by exact_mod_cast hadd
    linarith
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- A vertex-disjoint matching of directed/ordered non-self edges `(u, v) ∈ Fin m × Fin m`.
Every edge has distinct endpoints, and no vertex appears in more than one edge. -/
structure VertexDisjointMatching (m : Nat) where
  -- Finite set of matched pairs `(u, v)`.
  edges : Finset (Fin m × Fin m)
  -- Every matched pair connects two distinct codeword positions.
  loopless : ∀ e ∈ edges, e.1 ≠ e.2
  -- Distinct edges in the matching share no endpoints.
  disjoint_endpoints : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- Vertices covered by a single pair `(u, v)`. -/
def edgeEndpoints {m : Nat} (e : Fin m × Fin m) : Finset (Fin m) :=
  {e.1, e.2}

/-- Count of edges in `E` incident to a vertex `w : Fin m`. -/
def incidentEdges {m : Nat} (E : Finset (Fin m × Fin m)) (w : Fin m) :
    Finset (Fin m × Fin m) :=
  E.filter fun e => e.1 = w ∨ e.2 = w

/-- **Greedy Matching Extraction (`maximal_matching_card_ge`):**
Given any finite loopless edge set `E : Finset (Fin m × Fin m)` where every vertex `w : Fin m`
has at most `Δ` incident edges, there exists a vertex-disjoint matching `M` with `M.edges ⊆ E`
and `E.card ≤ 2 * Δ * M.edges.card` (Katz–Trevisan smoothness-to-matching step). -/
theorem maximal_matching_card_ge {m Δ : Nat} (E : Finset (Fin m × Fin m))
    (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hdeg : ∀ w : Fin m, (incidentEdges E w).card ≤ Δ) :
    ∃ M : VertexDisjointMatching m, M.edges ⊆ E ∧ E.card ≤ 2 * Δ * M.edges.card := by
  classical
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | h k ih =>
    by_cases hE : E = ∅
    · subst hE
      have hk0 : k = 0 := by simpa using hcard.symm
      exact ⟨⟨∅, by simp, by simp⟩, Finset.empty_subset _, by simp [hk0]⟩
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      let rem := incidentEdges E e₀.1 ∪ incidentEdges E e₀.2
      let E' := E \ rem
      have he₀_rem : e₀ ∈ rem := by
        refine Finset.mem_union_left _ ?_
        exact Finset.mem_filter.mpr ⟨he₀, Or.inl rfl⟩
      have hE'_sub : E' ⊆ E := Finset.sdiff_subset
      have hE'_lt : E'.card < k := by
        rw [← hcard]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hE'_sub, fun heq => ?_⟩
        have : e₀ ∈ E' := heq.symm ▸ he₀
        exact (Finset.mem_sdiff.mp this).2 he₀_rem
      have hrem_le : rem.card ≤ 2 * Δ := by
        calc rem.card ≤ (incidentEdges E e₀.1).card + (incidentEdges E e₀.2).card :=
              Finset.card_union_le _ _
          _ ≤ Δ + Δ := Nat.add_le_add (hdeg e₀.1) (hdeg e₀.2)
          _ = 2 * Δ := by omega
      have hE_le : E.card ≤ E'.card + rem.card := by
        have hsub : E ⊆ E' ∪ rem := by
          intro x hx
          by_cases hxr : x ∈ rem
          · exact Finset.mem_union_right _ hxr
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxr⟩)
        calc E.card ≤ (E' ∪ rem).card := Finset.card_le_card hsub
          _ ≤ E'.card + rem.card := Finset.card_union_le _ _
      have hloop' : ∀ e ∈ E', e.1 ≠ e.2 := fun e he => hloop e (hE'_sub he)
      have hdeg' : ∀ w : Fin m, (incidentEdges E' w).card ≤ Δ := fun w => by
        refine Nat.le_trans (Finset.card_le_card ?_) (hdeg w)
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx', hinc⟩
        exact Finset.mem_filter.mpr ⟨hE'_sub hx', hinc⟩
      obtain ⟨M', hM'sub, hM'card⟩ := ih E'.card hE'_lt E' hloop' hdeg' rfl
      have he₀_not_M' : e₀ ∉ M'.edges := fun hmem =>
        (Finset.mem_sdiff.mp (hM'sub hmem)).2 he₀_rem
      have hdisj_e₀ : ∀ e ∈ M'.edges,
          e₀.1 ≠ e.1 ∧ e₀.1 ≠ e.2 ∧ e₀.2 ≠ e.1 ∧ e₀.2 ≠ e.2 := by
        intro e he
        have heE' := hM'sub he
        have heE := hE'_sub heE'
        have hnotrem := (Finset.mem_sdiff.mp heE').2
        refine ⟨fun h => hnotrem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, Or.inl h.symm⟩)),
          fun h => hnotrem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, Or.inr h.symm⟩)),
          fun h => hnotrem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, Or.inl h.symm⟩)),
          fun h => hnotrem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, Or.inr h.symm⟩))⟩
      let M : VertexDisjointMatching m :=
        { edges := insert e₀ M'.edges
          loopless := fun e he => by
            rcases Finset.mem_insert.mp he with rfl | hmem
            · exact hloop e he₀
            · exact M'.loopless e hmem
          disjoint_endpoints := fun e₁ he₁ e₂ he₂ hne => by
            rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp he₂ with rfl | h2
            · exact absurd rfl hne
            · exact hdisj_e₀ e₂ h2
            · obtain ⟨ha, hb, hc, hd⟩ := hdisj_e₀ e₁ h1
              exact ⟨ha.symm, hc.symm, hb.symm, hd.symm⟩
            · exact M'.disjoint_endpoints e₁ h1 e₂ h2 hne }
      refine ⟨M, Finset.insert_subset he₀ (hM'sub.trans hE'_sub), ?_⟩
      have hMcard : M.edges.card = M'.edges.card + 1 := Finset.card_insert_of_notMem he₀_not_M'
      rw [hMcard, Nat.mul_add, Nat.mul_one]
      omega

/-- **Arbitrary (Non-Linear) `2`-Query Locally Decodable Code (`NonLinear2LDC`):**
An arbitrary binary encoding `encode : (Fin n → Bool) → (Fin m → Bool)` (with NO linearity
assumption) equipped, for each message coordinate `i : Fin n`, with a vertex-disjoint matching
`matching i` of size `≥ α · m` and arbitrary binary local decoders `decoder i u v` achieving
correlation bias `≥ 2 η` (equivalently decoding probability `≥ 1/2 + η`) on every matched pair. -/
structure NonLinear2LDC (n m : Nat) where
  -- Arbitrary (possibly non-linear) encoder mapping `n`-bit messages to `m`-bit codewords.
  encode : (Fin n → Bool) → (Fin m → Bool)
  -- Per-coordinate vertex-disjoint `2`-query matching.
  matching : Fin n → VertexDisjointMatching m
  -- Arbitrary (possibly non-linear) `2`-bit local decoding rule on each queried pair.
  decoder : Fin n → Fin m → Fin m → Bool → Bool → Bool
  -- Matching density `α > 0` (`|M_i| ≥ α m`).
  alpha : ℚ
  -- Decoding advantage `η > 0` (`Pr[dec = x_i] ≥ 1/2 + η`).
  eta : ℚ
  -- Positivity of matching density.
  alpha_pos : 0 < alpha
  -- Positivity of decoding advantage.
  eta_pos : 0 < eta
  -- Each message bit has a matching of size at least `α m`.
  matching_size : ∀ i : Fin n, alpha * (m : ℚ) ≤ ((matching i).edges.card : ℚ)
  -- Every matched pair decodes `x i` with `{±1}` correlation at least `2 η · 2^n`.
  edge_bias : ∀ (i : Fin n), ∀ e ∈ (matching i).edges,
    2 * eta * (2 ^ n : ℚ) ≤
      ∑ x : Fin n → Bool,
        signRat (x i) * signRat (decoder i e.1 e.2 (encode x e.1) (encode x e.2))

/-! ## Section 2: `2`-Bit Boolean Fourier Decomposition & Single-Bit Parseval Compression -/

/-- Constant Fourier coefficient of a `2`-bit Boolean function `f : Bool → Bool → Bool`. -/
def fourierC0 (f : Bool → Bool → Bool) : ℚ :=
  (signRat (f false false) + signRat (f false true) +
    signRat (f true false) + signRat (f true true)) / 4

/-- First-variable Fourier coefficient of `f : Bool → Bool → Bool`. -/
def fourierC1 (f : Bool → Bool → Bool) : ℚ :=
  (signRat (f false false) + signRat (f false true) -
    signRat (f true false) - signRat (f true true)) / 4

/-- Second-variable Fourier coefficient of `f : Bool → Bool → Bool`. -/
def fourierC2 (f : Bool → Bool → Bool) : ℚ :=
  (signRat (f false false) - signRat (f false true) +
    signRat (f true false) - signRat (f true true)) / 4

/-- Parity (degree-`2`) Fourier coefficient of `f : Bool → Bool → Bool`. -/
def fourierC12 (f : Bool → Bool → Bool) : ℚ :=
  (signRat (f false false) - signRat (f false true) -
    signRat (f true false) + signRat (f true true)) / 4

/-- Exact `2`-bit Boolean Fourier identity over `ℚ`. -/
theorem twoBit_fourier_expansion (f : Bool → Bool → Bool) (a b : Bool) :
    signRat (f a b) =
      fourierC0 f + fourierC1 f * signRat a + fourierC2 f * signRat b +
        fourierC12 f * (signRat a * signRat b) := by
  cases a <;> cases b <;>
    simp only [fourierC0, fourierC1, fourierC2, fourierC12, signRat, Bool.false_eq_true, ↓reduceIte] <;>
    ring

/-- Every `2`-bit Boolean Fourier coefficient has absolute value at most `1`. -/
theorem twoBit_fourier_coeff_abs_le_one (f : Bool → Bool → Bool) :
    |fourierC1 f| ≤ 1 ∧ |fourierC2 f| ≤ 1 ∧ |fourierC12 f| ≤ 1 := by
  have hb : ∀ b : Bool, -1 ≤ signRat b ∧ signRat b ≤ 1 := fun b => by
    cases b <;> norm_num [signRat]
  obtain ⟨h00l, h00u⟩ := hb (f false false)
  obtain ⟨h01l, h01u⟩ := hb (f false true)
  obtain ⟨h10l, h10u⟩ := hb (f true false)
  obtain ⟨h11l, h11u⟩ := hb (f true true)
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    dsimp only [fourierC1, fourierC2, fourierC12] <;> linarith

/-- Coordinate flip involution on `Fin n → Bool` at position `i`. -/
def flipCoord {n : Nat} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Flipping coordinate `i` twice is the identity. -/
theorem flipCoord_involutive {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    flipCoord i (flipCoord i x) = x := by
  funext j
  dsimp only [flipCoord]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Mean of `signRat (x i)` over `{0, 1}^n` is `0`. -/
theorem sum_signRat_coord_eq_zero {n : Nat} (i : Fin n) :
    ∑ x : Fin n → Bool, signRat (x i) = 0 := by
  have hneg :
      ∑ x : Fin n → Bool, signRat (x i) = ∑ x : Fin n → Bool, (-signRat (x i)) := by
    refine Fintype.sum_equiv (Equiv.ofBijective (flipCoord i)
      (Function.Involutive.bijective (flipCoord_involutive i))) _ _ fun x => ?_
    simp [flipCoord, signRat_not]
  rw [Finset.sum_neg_distrib] at hneg
  linarith

/-- Distinct Boolean coordinates are orthogonal under uniform summation on `{0, 1}^n`. -/
theorem sum_signRat_coord_mul_eq {n : Nat} (i j : Fin n) :
    ∑ x : Fin n → Bool, signRat (x i) * signRat (x j) = if i = j then (2 ^ n : ℚ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, signRat_mul_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hij, ↓reduceIte]
    have hneg :
        ∑ x : Fin n → Bool, signRat (x i) * signRat (x j) =
          ∑ x : Fin n → Bool, (-(signRat (x i) * signRat (x j))) := by
      refine Fintype.sum_equiv (Equiv.ofBijective (flipCoord i)
        (Function.Involutive.bijective (flipCoord_involutive i))) _ _ fun x => ?_
      have hj : j ≠ i := Ne.symm hij
      simp [flipCoord, hj, signRat_not]
    rw [Finset.sum_neg_distrib] at hneg
    linarith

/-- Single-bit Fourier correlation `E_x[(-1)^{x_i} (-1)^{C(x)_j}]`. -/
def singleBitCorr {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool)) (j : Fin m) (i : Fin n) : ℚ :=
  (∑ x : Fin n → Bool, signRat (x i) * signRat (C x j)) / (2 ^ n : ℚ)

/-- Two-bit parity Fourier correlation `E_x[(-1)^{x_i} (-1)^{C(x)_u ⊕ C(x)_v}]`. -/
def parityBitCorr {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool))
    (u v : Fin m) (i : Fin n) : ℚ :=
  (∑ x : Fin n → Bool, signRat (x i) * (signRat (C x u) * signRat (C x v))) / (2 ^ n : ℚ)

/-- **Single-Bit Bessel / Parseval Inequality (`singleBitCorr_sq_sum_le_one`):**
For every arbitrary Boolean function `C · j : (Fin n → Bool) → Bool`, the sum of squared
degree-`1` Fourier coefficients satisfies `∑_{i : Fin n} (singleBitCorr C j i)^2 ≤ 1`. -/
theorem singleBitCorr_sq_sum_le_one {n m : Nat}
    (C : (Fin n → Bool) → (Fin m → Bool)) (j : Fin m) :
    ∑ i : Fin n, (singleBitCorr C j i) ^ 2 ≤ 1 := by
  have h2pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have h2ne : (2 ^ n : ℚ) ≠ 0 := ne_of_gt h2pos
  have hnonneg :
      0 ≤ ∑ x : Fin n → Bool,
        (signRat (C x j) - ∑ i : Fin n, singleBitCorr C j i * signRat (x i)) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hexpand :
      ∑ x : Fin n → Bool,
        (signRat (C x j) - ∑ i : Fin n, singleBitCorr C j i * signRat (x i)) ^ 2 =
        (2 ^ n : ℚ) - (2 ^ n : ℚ) * ∑ i : Fin n, (singleBitCorr C j i) ^ 2 := by
    have hstep1 :
        ∀ x : Fin n → Bool,
          (signRat (C x j) - ∑ i : Fin n, singleBitCorr C j i * signRat (x i)) ^ 2 =
            1 - 2 * ∑ i : Fin n, singleBitCorr C j i * (signRat (x i) * signRat (C x j)) +
              ∑ i : Fin n, ∑ k : Fin n,
                (singleBitCorr C j i * singleBitCorr C j k) * (signRat (x i) * signRat (x k)) := by
      intro x
      have hsq : signRat (C x j) ^ 2 = 1 := signRat_sq (C x j)
      have hlin :
          signRat (C x j) * (∑ i : Fin n, singleBitCorr C j i * signRat (x i)) =
            ∑ i : Fin n, singleBitCorr C j i * (signRat (x i) * signRat (C x j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hquad :
          (∑ i : Fin n, singleBitCorr C j i * signRat (x i)) ^ 2 =
            ∑ i : Fin n, ∑ k : Fin n,
              (singleBitCorr C j i * singleBitCorr C j k) * (signRat (x i) * signRat (x k)) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      linarith [sub_sq (signRat (C x j)) (∑ i : Fin n, singleBitCorr C j i * signRat (x i))]
    simp_rw [hstep1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hconst : ∑ _x : Fin n → Bool, (1 : ℚ) = (2 ^ n : ℚ) := by
      simp
    have hcross :
        ∑ x : Fin n → Bool,
          2 * ∑ i : Fin n, singleBitCorr C j i * (signRat (x i) * signRat (C x j)) =
          2 * (2 ^ n : ℚ) * ∑ i : Fin n, (singleBitCorr C j i) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner :
          ∀ i : Fin n,
            ∑ x : Fin n → Bool, singleBitCorr C j i * (signRat (x i) * signRat (C x j)) =
              (2 ^ n : ℚ) * (singleBitCorr C j i) ^ 2 := by
        intro i
        rw [← Finset.mul_sum]
        have hdef : ∑ x : Fin n → Bool, signRat (x i) * signRat (C x j) =
            (2 ^ n : ℚ) * singleBitCorr C j i := by
          dsimp only [singleBitCorr]
          field_simp [h2ne]
        rw [hdef]
        ring
      simp_rw [hinner, ← Finset.mul_sum]
      ring
    have hdiag :
        ∑ x : Fin n → Bool,
          ∑ i : Fin n, ∑ k : Fin n,
            (singleBitCorr C j i * singleBitCorr C j k) * (signRat (x i) * signRat (x k)) =
          (2 ^ n : ℚ) * ∑ i : Fin n, (singleBitCorr C j i) ^ 2 := by
      rw [Finset.sum_comm]
      have hinner :
          ∀ i : Fin n,
            ∑ x : Fin n → Bool,
              ∑ k : Fin n,
                (singleBitCorr C j i * singleBitCorr C j k) * (signRat (x i) * signRat (x k)) =
              (2 ^ n : ℚ) * (singleBitCorr C j i) ^ 2 := by
        intro i
        rw [Finset.sum_comm]
        have hterm :
            ∀ k : Fin n,
              ∑ x : Fin n → Bool,
                (singleBitCorr C j i * singleBitCorr C j k) * (signRat (x i) * signRat (x k)) =
                if i = k then (2 ^ n : ℚ) * (singleBitCorr C j i) ^ 2 else 0 := by
          intro k
          rw [← Finset.mul_sum, sum_signRat_coord_mul_eq]
          split_ifs with h
          · subst h; ring
          · ring
        simp_rw [hterm]
        simp
      simp_rw [hinner, ← Finset.mul_sum]
    rw [hconst, hcross, hdiag]
    ring
  rw [hexpand] at hnonneg
  nlinarith

/-- Message coordinates where single-bit correlations along `L.matching i` account for at least
half of the decoding bias `η |M_i|`. -/
noncomputable def singleBitIndices {n m : Nat} (L : NonLinear2LDC n m) : Finset (Fin n) :=
  letI := Classical.decEq (Fin n)
  Finset.univ.filter fun i =>
    L.eta * ((L.matching i).edges.card : ℚ) ≤
      ∑ e ∈ (L.matching i).edges,
        (|singleBitCorr L.encode e.1 i| + |singleBitCorr L.encode e.2 i|)

/-- Message coordinates where pure XOR parity correlations along `L.matching i` account for at
least half of the decoding bias `η |M_i|`. -/
noncomputable def parityIndices {n m : Nat} (L : NonLinear2LDC n m) : Finset (Fin n) :=
  letI := Classical.decEq (Fin n)
  Finset.univ.filter fun i =>
    L.eta * ((L.matching i).edges.card : ℚ) ≤
      ∑ e ∈ (L.matching i).edges, |parityBitCorr L.encode e.1 e.2 i|

/-- Every message coordinate `i : Fin n` lies in either `singleBitIndices L` or `parityIndices L`. -/
theorem mem_singleBitIndices_or_parityIndices {n m : Nat} (L : NonLinear2LDC n m) (i : Fin n) :
    i ∈ singleBitIndices L ∨ i ∈ parityIndices L := by
  have h2pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have h2ne : (2 ^ n : ℚ) ≠ 0 := ne_of_gt h2pos
  have hedge : ∀ e ∈ (L.matching i).edges,
      2 * L.eta ≤
        (|singleBitCorr L.encode e.1 i| + |singleBitCorr L.encode e.2 i|) +
          |parityBitCorr L.encode e.1 e.2 i| := by
    intro e he
    have hb := L.edge_bias i e he
    let f := L.decoder i e.1 e.2
    have hdecomp :
        ∑ x : Fin n → Bool, signRat (x i) * signRat (f (L.encode x e.1) (L.encode x e.2)) =
          (2 ^ n : ℚ) * (fourierC1 f * singleBitCorr L.encode e.1 i +
            fourierC2 f * singleBitCorr L.encode e.2 i +
            fourierC12 f * parityBitCorr L.encode e.1 e.2 i) := by
      have hterm :
          ∀ x : Fin n → Bool,
            signRat (x i) * signRat (f (L.encode x e.1) (L.encode x e.2)) =
              fourierC0 f * signRat (x i) +
              fourierC1 f * (signRat (x i) * signRat (L.encode x e.1)) +
              fourierC2 f * (signRat (x i) * signRat (L.encode x e.2)) +
              fourierC12 f * (signRat (x i) * (signRat (L.encode x e.1) * signRat (L.encode x e.2))) := by
        intro x
        rw [twoBit_fourier_expansion f (L.encode x e.1) (L.encode x e.2)]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_signRat_coord_eq_zero, mul_zero, zero_add]
      dsimp only [singleBitCorr, parityBitCorr]
      field_simp [h2ne]
    rw [hdecomp] at hb
    have hdiv :
        2 * L.eta ≤
          fourierC1 f * singleBitCorr L.encode e.1 i +
          fourierC2 f * singleBitCorr L.encode e.2 i +
          fourierC12 f * parityBitCorr L.encode e.1 e.2 i := by
      nlinarith
    obtain ⟨hc1, hc2, hc12⟩ := twoBit_fourier_coeff_abs_le_one f
    have ha1 : fourierC1 f * singleBitCorr L.encode e.1 i ≤ |singleBitCorr L.encode e.1 i| :=
      calc fourierC1 f * singleBitCorr L.encode e.1 i
          ≤ |fourierC1 f * singleBitCorr L.encode e.1 i| := le_abs_self _
        _ = |fourierC1 f| * |singleBitCorr L.encode e.1 i| := abs_mul _ _
        _ ≤ 1 * |singleBitCorr L.encode e.1 i| :=
            mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
        _ = |singleBitCorr L.encode e.1 i| := one_mul _
    have ha2 : fourierC2 f * singleBitCorr L.encode e.2 i ≤ |singleBitCorr L.encode e.2 i| :=
      calc fourierC2 f * singleBitCorr L.encode e.2 i
          ≤ |fourierC2 f * singleBitCorr L.encode e.2 i| := le_abs_self _
        _ = |fourierC2 f| * |singleBitCorr L.encode e.2 i| := abs_mul _ _
        _ ≤ 1 * |singleBitCorr L.encode e.2 i| :=
            mul_le_mul_of_nonneg_right hc2 (abs_nonneg _)
        _ = |singleBitCorr L.encode e.2 i| := one_mul _
    have ha12 : fourierC12 f * parityBitCorr L.encode e.1 e.2 i ≤
        |parityBitCorr L.encode e.1 e.2 i| :=
      calc fourierC12 f * parityBitCorr L.encode e.1 e.2 i
          ≤ |fourierC12 f * parityBitCorr L.encode e.1 e.2 i| := le_abs_self _
        _ = |fourierC12 f| * |parityBitCorr L.encode e.1 e.2 i| := abs_mul _ _
        _ ≤ 1 * |parityBitCorr L.encode e.1 e.2 i| :=
            mul_le_mul_of_nonneg_right hc12 (abs_nonneg _)
        _ = |parityBitCorr L.encode e.1 e.2 i| := one_mul _
    linarith
  have hsum :
      2 * L.eta * ((L.matching i).edges.card : ℚ) ≤
        (∑ e ∈ (L.matching i).edges,
          (|singleBitCorr L.encode e.1 i| + |singleBitCorr L.encode e.2 i|)) +
        (∑ e ∈ (L.matching i).edges, |parityBitCorr L.encode e.1 e.2 i|) := by
    have h1 := Finset.sum_le_sum hedge
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h1
    linarith
  by_cases hsingle :
      L.eta * ((L.matching i).edges.card : ℚ) ≤
        ∑ e ∈ (L.matching i).edges,
          (|singleBitCorr L.encode e.1 i| + |singleBitCorr L.encode e.2 i|)
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsingle⟩)
  · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
    linarith

/-- Finite Cauchy–Schwarz inequality over `ℚ`: `(∑_{a ∈ s} f a)^2 ≤ |s| * ∑_{a ∈ s} (f a)^2`. -/
theorem sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℚ) * ∑ a ∈ s, (f a) ^ 2 := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp :
      ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        2 * ((s.card : ℚ) * ∑ a ∈ s, (f a) ^ 2 - (∑ a ∈ s, f a) ^ 2) := by
    have hsub : ∀ a b : α, (f a - f b) ^ 2 = f a ^ 2 - 2 * (f a * f b) + f b ^ 2 := fun a b => by
      ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  linarith

/-- Sum of `g u + g v` over a vertex-disjoint matching is bounded by `∑_{j : Fin m} g j`
for every nonnegative `g : Fin m → ℚ`. -/
theorem sum_matching_endpoints_le {m : Nat} (M : VertexDisjointMatching m) (g : Fin m → ℚ)
    (hg : ∀ j : Fin m, 0 ≤ g j) :
    ∑ e ∈ M.edges, (g e.1 + g e.2) ≤ ∑ j : Fin m, g j := by
  classical
  let s1 := M.edges.image Prod.fst
  let s2 := M.edges.image Prod.snd
  have hinj1 : Set.InjOn Prod.fst (M.edges : Set (Fin m × Fin m)) := by
    intro e₁ h1 e₂ h2 heq
    by_contra hne
    exact (M.disjoint_endpoints e₁ h1 e₂ h2 hne).1 heq
  have hinj2 : Set.InjOn Prod.snd (M.edges : Set (Fin m × Fin m)) := by
    intro e₁ h1 e₂ h2 heq
    by_contra hne
    exact (M.disjoint_endpoints e₁ h1 e₂ h2 hne).2.2.2 heq
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨e₂, he₂, h2⟩ := Finset.mem_image.mp hv2
    by_cases heq : e₁ = e₂
    · subst heq; exact M.loopless e₁ he₁ h2.symm
    · exact (M.disjoint_endpoints e₁ he₁ e₂ he₂ heq).2.1 h2.symm
  rw [Finset.sum_add_distrib]
  have hsum1 : ∑ e ∈ M.edges, g e.1 = ∑ j ∈ s1, g j := (Finset.sum_image hinj1).symm
  have hsum2 : ∑ e ∈ M.edges, g e.2 = ∑ j ∈ s2, g j := (Finset.sum_image hinj2).symm
  rw [hsum1, hsum2, ← Finset.sum_union hdisj]
  exact Finset.sum_le_univ_sum_of_nonneg hg

/-- **Single-Bit Compression Bound (`singleBitIndices_card_bound`):**
For every arbitrary `NonLinear2LDC n m` with `1 ≤ m`, at most `2 / (η² α)` message indices can
be explained by single-bit correlations: `|I₁| · η² · α ≤ 2`. -/
theorem singleBitIndices_card_bound {n m : Nat} (hm : 1 ≤ m) (L : NonLinear2LDC n m) :
    ((singleBitIndices L).card : ℚ) * L.eta ^ 2 * L.alpha ≤ 2 := by
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hper_i : ∀ i ∈ singleBitIndices L,
      L.eta ^ 2 * L.alpha * (m : ℚ) / 2 ≤ ∑ j : Fin m, (singleBitCorr L.encode j i) ^ 2 := by
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    have hMsize : L.alpha * (m : ℚ) ≤ ((L.matching i).edges.card : ℚ) := L.matching_size i
    have hMpos : (0 : ℚ) < ((L.matching i).edges.card : ℚ) :=
      lt_of_lt_of_le (mul_pos L.alpha_pos hmQ) hMsize
    have hcs1 := sq_sum_le_card_mul_sum_sq (L.matching i).edges
      (fun e => |singleBitCorr L.encode e.1 i| + |singleBitCorr L.encode e.2 i|)
    have hsq_le :
        (L.eta * ((L.matching i).edges.card : ℚ)) ^ 2 ≤
          ((L.matching i).edges.card : ℚ) *
            ∑ e ∈ (L.matching i).edges,
              (|singleBitCorr L.encode e.1 i| + |singleBitCorr L.encode e.2 i|) ^ 2 := by
      refine le_trans ?_ hcs1
      have hnn : 0 ≤ L.eta * ((L.matching i).edges.card : ℚ) := mul_nonneg (le_of_lt L.eta_pos) (le_of_lt hMpos)
      exact pow_le_pow_left₀ hnn hmem 2
    have h2ab :
        ∑ e ∈ (L.matching i).edges,
          (|singleBitCorr L.encode e.1 i| + |singleBitCorr L.encode e.2 i|) ^ 2 ≤
          2 * ∑ e ∈ (L.matching i).edges,
            ((singleBitCorr L.encode e.1 i) ^ 2 + (singleBitCorr L.encode e.2 i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have h1 : |singleBitCorr L.encode e.1 i| ^ 2 = (singleBitCorr L.encode e.1 i) ^ 2 := sq_abs _
      have h2 : |singleBitCorr L.encode e.2 i| ^ 2 = (singleBitCorr L.encode e.2 i) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|singleBitCorr L.encode e.1 i| - |singleBitCorr L.encode e.2 i|)]
    have hdisj := sum_matching_endpoints_le (L.matching i)
      (fun j => (singleBitCorr L.encode j i) ^ 2) (fun j => sq_nonneg _)
    have hcomb :
        L.eta ^ 2 * ((L.matching i).edges.card : ℚ) ^ 2 ≤
          2 * ((L.matching i).edges.card : ℚ) * ∑ j : Fin m, (singleBitCorr L.encode j i) ^ 2 := by
      nlinarith
    have hdiv : L.eta ^ 2 * ((L.matching i).edges.card : ℚ) / 2 ≤
        ∑ j : Fin m, (singleBitCorr L.encode j i) ^ 2 := by
      nlinarith
    have halpha : L.eta ^ 2 * L.alpha * (m : ℚ) / 2 ≤
        L.eta ^ 2 * ((L.matching i).edges.card : ℚ) / 2 := by
      have he2 : 0 ≤ L.eta ^ 2 := sq_nonneg _
      nlinarith
    exact le_trans halpha hdiv
  have hsum_i :
      ((singleBitIndices L).card : ℚ) * (L.eta ^ 2 * L.alpha * (m : ℚ) / 2) ≤
        ∑ i ∈ singleBitIndices L, ∑ j : Fin m, (singleBitCorr L.encode j i) ^ 2 := by
    have h1 := Finset.sum_le_sum hper_i
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hparseval :
      ∑ i ∈ singleBitIndices L, ∑ j : Fin m, (singleBitCorr L.encode j i) ^ 2 ≤ (m : ℚ) := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin m, ∑ i ∈ singleBitIndices L, (singleBitCorr L.encode j i) ^ 2
        ≤ ∑ j : Fin m, ∑ i : Fin n, (singleBitCorr L.encode j i) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      _ ≤ ∑ _j : Fin m, (1 : ℚ) := Finset.sum_le_sum fun j _ => singleBitCorr_sq_sum_le_one L.encode j
      _ = (m : ℚ) := by simp
  nlinarith

/-- Lower bound on the cardinality of pure-parity message indices `parityIndices L`:
`η² α · n - 2 ≤ η² α · |I₂|`. -/
theorem parityIndices_card_lower_bound {n m : Nat} (hm : 1 ≤ m) (L : NonLinear2LDC n m) :
    L.eta ^ 2 * L.alpha * (n : ℚ) - 2 ≤ L.eta ^ 2 * L.alpha * ((parityIndices L).card : ℚ) := by
  have hunion : (Finset.univ : Finset (Fin n)) ⊆ singleBitIndices L ∪ parityIndices L := fun i _ =>
    Finset.mem_union.mpr (mem_singleBitIndices_or_parityIndices L i)
  have hcard : n ≤ (singleBitIndices L).card + (parityIndices L).card := by
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (singleBitIndices L ∪ parityIndices L).card := Finset.card_le_card hunion
      _ ≤ (singleBitIndices L).card + (parityIndices L).card := Finset.card_union_le _ _
  have hcardQ : (n : ℚ) ≤ ((singleBitIndices L).card : ℚ) + ((parityIndices L).card : ℚ) := by
    exact_mod_cast hcard
  have h1 := singleBitIndices_card_bound hm L
  have hpos : 0 ≤ L.eta ^ 2 * L.alpha := mul_nonneg (sq_nonneg _) (le_of_lt L.alpha_pos)
  nlinarith

/-! ## Section 3: Finite Density Matrices (`QRAC`), Signed Partial Permutations, & Cauchy–Schwarz -/

/-- `{±1}` codeword vector `w_x ∈ ℚ^m` representing `C(x) ∈ {0, 1}^m`. -/
def codewordVec {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) : Fin m → ℚ :=
  fun j => signRat (C x j)

/-- Squared Euclidean norm `∑_j (w j)^2` of a rational vector `w : Fin m → ℚ`. -/
def vecNormSq {m : Nat} (w : Fin m → ℚ) : ℚ :=
  ∑ j : Fin m, (w j) ^ 2

/-- Every `{±1}` codeword vector has squared Euclidean norm equal to `m`. -/
theorem vecNormSq_codewordVec {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) :
    vecNormSq (codewordVec C x) = (m : ℚ) := by
  simp [vecNormSq, codewordVec, signRat_sq]

/-- Quadratic form `wᵀ S w = ∑ u, ∑ v, w u * S u v * w v`. -/
def quadForm {m : Nat} (S : Matrix (Fin m) (Fin m) ℚ) (w : Fin m → ℚ) : ℚ :=
  ∑ u : Fin m, ∑ v : Fin m, w u * S u v * w v

/-- Rank-`1` Quantum Random Access Code (`QRAC`) density matrix `ρ_x = (1 / m) · w_x w_xᵀ`
encoding an arbitrary (non-linear) codeword `C(x)`. -/
def qracDensityMat {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun u v => (codewordVec C x u * codewordVec C x v) / (m : ℚ)

/-- `qracDensityMat C x` is symmetric. -/
theorem qracDensityMat_isSymm {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) : (qracDensityMat C x).IsSymm := by
  ext u v
  simp [Matrix.transpose_apply, qracDensityMat, mul_comm]

/-- `qracDensityMat C x` has unit trace (`Tr(ρ_x) = 1`) whenever `1 ≤ m`. -/
theorem qracDensityMat_trace_eq_one {n m : Nat} (hm : 1 ≤ m)
    (C : (Fin n → Bool) → (Fin m → Bool)) (x : Fin n → Bool) :
    (qracDensityMat C x).trace = 1 := by
  have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
  simp only [Matrix.trace, Matrix.diag, qracDensityMat, Matrix.of_apply, codewordVec,
    signRat_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hmne]

/-- `qracDensityMat C x` is positive semidefinite: `vᵀ ρ_x v ≥ 0` for all `v : Fin m → ℚ`. -/
theorem qracDensityMat_psd {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) (v : Fin m → ℚ) :
    0 ≤ quadForm (qracDensityMat C x) v := by
  have heq :
      quadForm (qracDensityMat C x) v =
        (∑ u : Fin m, v u * codewordVec C x u) ^ 2 / (m : ℚ) := by
    dsimp only [quadForm, qracDensityMat, Matrix.of_apply]
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [heq]
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)

/-- Expectation value `Tr(A ρ_x)` of an observable `A` on the `QRAC` density matrix `ρ_x` equals
`(1 / m) · w_xᵀ A w_x`. -/
theorem trace_mul_qracDensityMat {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) (A : Matrix (Fin m) (Fin m) ℚ) :
    (A * qracDensityMat C x).trace = quadForm A (codewordVec C x) / (m : ℚ) := by
  dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, qracDensityMat, Matrix.of_apply, quadForm]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- **Signed Partial Permutation Matrix (`IsSignedPartialPerm`):**
A matrix `A : Matrix (Fin m) (Fin m) ℚ` whose every row has at most one nonzero entry, and that
entry lies in `{-1, +1}`. Every signed vertex-disjoint matching matrix satisfies this predicate,
it is closed under matrix multiplication, and every such matrix has `|Tr(A)| ≤ m`. -/
def IsSignedPartialPerm {m : Nat} (A : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  ∃ f : Fin m → Option (Fin m × ℚ),
    (∀ u v s, f u = some (v, s) → s = 1 ∨ s = -1) ∧
    (∀ u v, A u v = match f u with
      | some (v', s) => if v = v' then s else 0
      | none => 0)

/-- The identity matrix is a signed partial permutation. -/
theorem isSignedPartialPerm_one (m : Nat) :
    IsSignedPartialPerm (1 : Matrix (Fin m) (Fin m) ℚ) := by
  refine ⟨fun u => some (u, 1), fun _ _ _ h => Or.inl (Prod.mk.inj (Option.some.inj h)).2.symm, ?_⟩
  intro u v
  simp [Matrix.one_apply, eq_comm]

/-- Signed partial permutation matrices are closed under matrix multiplication. -/
theorem isSignedPartialPerm_mul {m : Nat} {A B : Matrix (Fin m) (Fin m) ℚ}
    (hA : IsSignedPartialPerm A) (hB : IsSignedPartialPerm B) :
    IsSignedPartialPerm (A * B) := by
  obtain ⟨f, hf_sign, hf_eq⟩ := hA
  obtain ⟨g, hg_sign, hg_eq⟩ := hB
  let h : Fin m → Option (Fin m × ℚ) := fun u =>
    match f u with
    | none => none
    | some (k, s₁) =>
        match g k with
        | none => none
        | some (v, s₂) => some (v, s₁ * s₂)
  refine ⟨h, ?_, ?_⟩
  · intro u v s hu
    dsimp only [h] at hu
    cases hfu : f u with
    | none => simp [hfu] at hu
    | some p =>
        rcases p with ⟨k, s₁⟩
        simp only [hfu] at hu
        cases hgk : g k with
        | none => simp [hgk] at hu
        | some q =>
            rcases q with ⟨v', s₂⟩
            simp only [hgk, Option.some.injEq, Prod.mk.injEq] at hu
            rcases hf_sign u k s₁ hfu with rfl | rfl <;>
            rcases hg_sign k v' s₂ hgk with rfl | rfl
            · exact Or.inl (by linarith [hu.2])
            · exact Or.inr (by linarith [hu.2])
            · exact Or.inr (by linarith [hu.2])
            · exact Or.inl (by linarith [hu.2])
  · intro u v
    dsimp only [Matrix.mul_apply, h]
    cases hfu : f u with
    | none =>
        simp [hf_eq, hfu]
    | some p =>
        rcases p with ⟨k, s₁⟩
        have hsum :
            ∑ x : Fin m, A u x * B x v = s₁ * B k v := by
          have hterm : ∀ x : Fin m, A u x * B x v = if x = k then s₁ * B k v else 0 := by
            intro x
            rw [hf_eq u x, hfu]
            dsimp only
            split_ifs with hxk
            · subst hxk; rfl
            · ring
          simp_rw [hterm]
          simp
        rw [hsum, hg_eq k v]
        cases hgk : g k with
        | none => simp [hgk]
        | some q =>
            rcases q with ⟨v', s₂⟩
            simp only [hgk]
            split_ifs <;> ring

/-- Every finite list product of signed partial permutations is a signed partial permutation. -/
theorem isSignedPartialPerm_listProd {m : Nat} :
    ∀ (L : List (Matrix (Fin m) (Fin m) ℚ)),
      (∀ A ∈ L, IsSignedPartialPerm A) → IsSignedPartialPerm L.prod
  | [], _ => isSignedPartialPerm_one m
  | A :: As, h => by
      rw [List.prod_cons]
      exact isSignedPartialPerm_mul (h A List.mem_cons_self)
        (isSignedPartialPerm_listProd As fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- Every signed partial permutation matrix `A : Matrix (Fin m) (Fin m) ℚ` satisfies
`|Tr(A)| ≤ m` (and in particular `Tr(A) ≤ m`). -/
theorem trace_abs_le_of_isSignedPartialPerm {m : Nat} {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : IsSignedPartialPerm A) :
    |A.trace| ≤ (m : ℚ) := by
  obtain ⟨f, hf_sign, hf_eq⟩ := hA
  have hdiag : ∀ u : Fin m, |A u u| ≤ 1 := by
    intro u
    rw [hf_eq u u]
    cases hfu : f u with
    | none => norm_num
    | some p =>
        rcases p with ⟨v', s⟩
        simp only
        split_ifs
        · rcases hf_sign u v' s hfu with rfl | rfl <;> norm_num
        · norm_num
  calc |A.trace| = |∑ u : Fin m, A u u| := rfl
    _ ≤ ∑ u : Fin m, |A u u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : Fin m, (1 : ℚ) := Finset.sum_le_sum fun u _ => hdiag u
    _ = (m : ℚ) := by simp

/-- Symmetric signed adjacency matrix attached to a vertex-disjoint matching `M` and edge signs
`sgn : Fin m → Fin m → ℚ` (taking values in `{-1, +1}`). -/
def matchingSignedMat {m : Nat} (M : VertexDisjointMatching m)
    (sgn : Fin m → Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun u v =>
    if (u, v) ∈ M.edges then sgn u v
    else if (v, u) ∈ M.edges then sgn v u
    else 0

/-- `matchingSignedMat M sgn` is symmetric. -/
theorem matchingSignedMat_isSymm {m : Nat} (M : VertexDisjointMatching m)
    (sgn : Fin m → Fin m → ℚ) : (matchingSignedMat M sgn).IsSymm := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, matchingSignedMat, Matrix.of_apply]
  by_cases h1 : (v, u) ∈ M.edges
  · have h2 : (u, v) ∉ M.edges := fun h2 => by
      by_cases heq : (v, u) = (u, v)
      · exact M.loopless (v, u) h1 (Prod.mk.inj heq).1
      · exact (M.disjoint_endpoints (v, u) h1 (u, v) h2 heq).2.1 rfl
    simp [h1, h2]
  · by_cases h2 : (u, v) ∈ M.edges <;> simp [h1, h2]

/-- `matchingSignedMat M sgn` is a signed partial permutation whenever `sgn` takes values in
`{-1, +1}`. -/
theorem matchingSignedMat_isSignedPartialPerm {m : Nat} (M : VertexDisjointMatching m)
    (sgn : Fin m → Fin m → ℚ) (hsgn : ∀ u v, sgn u v = 1 ∨ sgn u v = -1) :
    IsSignedPartialPerm (matchingSignedMat M sgn) := by
  classical
  let f : Fin m → Option (Fin m × ℚ) := fun u =>
    if h : ∃ v : Fin m, (u, v) ∈ M.edges then
      some (Classical.choose h, sgn u (Classical.choose h))
    else if h' : ∃ v : Fin m, (v, u) ∈ M.edges then
      some (Classical.choose h', sgn (Classical.choose h') u)
    else none
  refine ⟨f, ?_, ?_⟩
  · intro u v s hu
    dsimp only [f] at hu
    by_cases h1 : ∃ v : Fin m, (u, v) ∈ M.edges
    · simp only [h1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hu
      rw [← hu.2]; exact hsgn _ _
    · by_cases h2 : ∃ v : Fin m, (v, u) ∈ M.edges
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hu
        rw [← hu.2]; exact hsgn _ _
      · simp [h1, h2] at hu
  · intro u v
    dsimp only [matchingSignedMat, Matrix.of_apply, f]
    by_cases h1 : (u, v) ∈ M.edges
    · have hex : ∃ w : Fin m, (u, w) ∈ M.edges := ⟨v, h1⟩
      have hch : (u, Classical.choose hex) ∈ M.edges := Classical.choose_spec hex
      have hveq : v = Classical.choose hex := by
        by_contra hne
        have hene : (u, v) ≠ (u, Classical.choose hex) := fun h => hne (Prod.mk.inj h).2
        exact (M.disjoint_endpoints (u, v) h1 (u, Classical.choose hex) hch hene).1 rfl
      simp only [h1, ↓reduceIte]
      simp only [hex, ↓reduceDIte, hveq, ↓reduceIte]
    · by_cases h2 : (v, u) ∈ M.edges
      · have hnot1 : ¬ ∃ w : Fin m, (u, w) ∈ M.edges := by
          rintro ⟨w, hw⟩
          have hne_pair : (u, w) ≠ (v, u) := fun h => M.loopless (v, u) h2 (Prod.mk.inj h).1.symm
          exact (M.disjoint_endpoints (u, w) hw (v, u) h2 hne_pair).2.1 rfl
        have hex2 : ∃ w : Fin m, (w, u) ∈ M.edges := ⟨v, h2⟩
        have hch : (Classical.choose hex2, u) ∈ M.edges := Classical.choose_spec hex2
        have hveq : v = Classical.choose hex2 := by
          by_contra hne
          have hene : (v, u) ≠ (Classical.choose hex2, u) := fun h => hne (Prod.mk.inj h).1
          exact (M.disjoint_endpoints (v, u) h2 (Classical.choose hex2, u) hch hene).2.2.2 rfl
        simp only [h1, h2, ↓reduceIte]
        simp only [hnot1, hex2, ↓reduceDIte, hveq, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        by_cases hex1 : ∃ w : Fin m, (u, w) ∈ M.edges
        · have hne : v ≠ Classical.choose hex1 := fun h => h1 (h ▸ Classical.choose_spec hex1)
          simp [hex1, hne]
        · by_cases hex2 : ∃ w : Fin m, (w, u) ∈ M.edges
          · have hne : v ≠ Classical.choose hex2 := fun h => h2 (h ▸ Classical.choose_spec hex2)
            simp [hex1, hex2, hne]
          · simp [hex1, hex2]

/-- Quadratic form of `matchingSignedMat M sgn` on any vector `w` equals twice the signed sum
over edges of `M`. -/
theorem quadForm_matchingSignedMat {m : Nat} (M : VertexDisjointMatching m)
    (sgn : Fin m → Fin m → ℚ) (w : Fin m → ℚ) :
    quadForm (matchingSignedMat M sgn) w =
      2 * ∑ e ∈ M.edges, sgn e.1 e.2 * (w e.1 * w e.2) := by
  dsimp only [quadForm, matchingSignedMat, Matrix.of_apply]
  have hsplit :
      ∀ u v : Fin m,
        w u * (if (u, v) ∈ M.edges then sgn u v
          else if (v, u) ∈ M.edges then sgn v u else 0) * w v =
          (if (u, v) ∈ M.edges then sgn u v * (w u * w v) else 0) +
          (if (v, u) ∈ M.edges then sgn v u * (w v * w u) else 0) := by
    intro u v
    by_cases h1 : (u, v) ∈ M.edges
    · have h2 : (v, u) ∉ M.edges := fun h2 => by
        by_cases heq : (u, v) = (v, u)
        · exact M.loopless (u, v) h1 (Prod.mk.inj heq).1
        · exact (M.disjoint_endpoints (u, v) h1 (v, u) h2 heq).2.1 rfl
      simp only [h1, ↓reduceIte, h2, add_zero]
      ring
    · by_cases h2 : (v, u) ∈ M.edges
      · simp only [h1, ↓reduceIte, h2, zero_add]; ring
      · simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul, add_zero]
  have hstep_sum :
      ∑ u : Fin m, ∑ v : Fin m,
        w u * (if (u, v) ∈ M.edges then sgn u v
          else if (v, u) ∈ M.edges then sgn v u else 0) * w v =
      (∑ u : Fin m, ∑ v : Fin m, (if (u, v) ∈ M.edges then sgn u v * (w u * w v) else 0)) +
      (∑ u : Fin m, ∑ v : Fin m, (if (v, u) ∈ M.edges then sgn v u * (w v * w u) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hsplit u v
  rw [hstep_sum]
  have h1 :
      ∑ u : Fin m, ∑ v : Fin m, (if (u, v) ∈ M.edges then sgn u v * (w u * w v) else 0) =
        ∑ e ∈ M.edges, sgn e.1 e.2 * (w e.1 * w e.2) := by
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp
  have h2 :
      ∑ u : Fin m, ∑ v : Fin m, (if (v, u) ∈ M.edges then sgn v u * (w v * w u) else 0) =
        ∑ e ∈ M.edges, sgn e.1 e.2 * (w e.1 * w e.2) := by
    rw [Finset.sum_comm]
    exact h1
  rw [h1, h2]
  ring

/-- **QRAC `1`-Query Observable Advantage (`qrac_observable_bias_from_matching`):**
For any parity-dominated index `i ∈ parityIndices L`, choosing matching signs `sgn` aligned with
`parityBitCorr L.encode u v i` yields a symmetric observable `A_i` (`IsSignedPartialPerm A_i`)
whose expectation against the `QRAC` density matrix `ρ_x` satisfies
`E_x[(-1)^{x_i} · Tr(A_i ρ_x)] ≥ 2 η α`. -/
theorem qrac_observable_bias_from_matching {n m : Nat} (hm : 1 ≤ m) (L : NonLinear2LDC n m)
    {i : Fin n} (hi : i ∈ parityIndices L) :
    ∃ A : Matrix (Fin m) (Fin m) ℚ,
      A.IsSymm ∧ IsSignedPartialPerm A ∧
      2 * L.eta * L.alpha ≤
        (∑ x : Fin n → Bool, signRat (x i) * (A * qracDensityMat L.encode x).trace) / (2 ^ n : ℚ) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmne : (m : ℚ) ≠ 0 := ne_of_gt hmQ
  have h2pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have h2ne : (2 ^ n : ℚ) ≠ 0 := ne_of_gt h2pos
  let sgn : Fin m → Fin m → ℚ := fun u v =>
    if 0 ≤ parityBitCorr L.encode u v i then 1 else -1
  have hsgn : ∀ u v, sgn u v = 1 ∨ sgn u v = -1 := fun u v => by
    dsimp only [sgn]; split_ifs <;> simp
  let A := matchingSignedMat (L.matching i) sgn
  refine ⟨A, matchingSignedMat_isSymm _ _, matchingSignedMat_isSignedPartialPerm _ _ hsgn, ?_⟩
  have hsum :
      (∑ x : Fin n → Bool, signRat (x i) * (A * qracDensityMat L.encode x).trace) / (2 ^ n : ℚ) =
        (2 / (m : ℚ)) * ∑ e ∈ (L.matching i).edges, |parityBitCorr L.encode e.1 e.2 i| := by
    have hterm :
        ∀ x : Fin n → Bool,
          signRat (x i) * (A * qracDensityMat L.encode x).trace =
            (2 / (m : ℚ)) * ∑ e ∈ (L.matching i).edges,
              sgn e.1 e.2 * (signRat (x i) * (signRat (L.encode x e.1) * signRat (L.encode x e.2))) := by
      intro x
      rw [trace_mul_qracDensityMat, quadForm_matchingSignedMat]
      dsimp only [codewordVec]
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    change sgn e.1 e.2 * parityBitCorr L.encode e.1 e.2 i = |parityBitCorr L.encode e.1 e.2 i|
    dsimp only [sgn]
    split_ifs with hp
    · rw [one_mul, abs_of_nonneg hp]
    · push Not at hp; rw [neg_one_mul, abs_of_neg hp]
  rw [hsum]
  have hmem := (Finset.mem_filter.mp hi).2
  have hMsize := L.matching_size i
  have h1 : L.eta * (L.alpha * (m : ℚ)) ≤
      ∑ e ∈ (L.matching i).edges, |parityBitCorr L.encode e.1 e.2 i| :=
    le_trans (mul_le_mul_of_nonneg_left hMsize (le_of_lt L.eta_pos)) hmem
  have h2 : (2 / (m : ℚ)) * (L.eta * (L.alpha * (m : ℚ))) = 2 * L.eta * L.alpha := by
    field_simp [hmne]
  calc 2 * L.eta * L.alpha = (2 / (m : ℚ)) * (L.eta * (L.alpha * (m : ℚ))) := h2.symm
    _ ≤ (2 / (m : ℚ)) * ∑ e ∈ (L.matching i).edges, |parityBitCorr L.encode e.1 e.2 i| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- One-step symmetric matrix Cauchy–Schwarz: `(wᵀ S w)^2 ≤ ‖w‖² · (wᵀ S² w)`. -/
theorem quadForm_sq_le_normSq_mul_quadForm_sq {m : Nat} {S : Matrix (Fin m) (Fin m) ℚ}
    (hS : S.IsSymm) (w : Fin m → ℚ) :
    (quadForm S w) ^ 2 ≤ vecNormSq w * quadForm (S * S) w := by
  let Sw : Fin m → ℚ := fun u => ∑ v : Fin m, S u v * w v
  have hqf : quadForm S w = ∑ u : Fin m, w u * Sw u := by
    dsimp only [quadForm, Sw]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hqf2 : quadForm (S * S) w = ∑ u : Fin m, (Sw u) ^ 2 := by
    dsimp only [quadForm, Sw, Matrix.mul_apply]
    have h1 :
        ∑ a : Fin m, ∑ b : Fin m, w a * (∑ u : Fin m, S a u * S u b) * w b =
          ∑ u : Fin m, (∑ a : Fin m, w a * S a u) * (∑ b : Fin m, S u b * w b) := by
      have hinner :
          ∀ a b : Fin m,
            w a * (∑ u : Fin m, S a u * S u b) * w b =
              ∑ u : Fin m, (w a * S a u) * (S u b * w b) := by
        intro a b
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hswap :
          ∑ b : Fin m, ∑ a : Fin m, ∑ u : Fin m, (w a * S a u) * (S u b * w b) =
            ∑ u : Fin m, ∑ a : Fin m, ∑ b : Fin m, (w a * S a u) * (S u b * w b) := by
        calc ∑ b : Fin m, ∑ a : Fin m, ∑ u : Fin m, (w a * S a u) * (S u b * w b)
            = ∑ b : Fin m, ∑ u : Fin m, ∑ a : Fin m, (w a * S a u) * (S u b * w b) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u : Fin m, ∑ b : Fin m, ∑ a : Fin m, (w a * S a u) * (S u b * w b) :=
              Finset.sum_comm
          _ = ∑ u : Fin m, ∑ a : Fin m, ∑ b : Fin m, (w a * S a u) * (S u b * w b) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsym : ∑ a : Fin m, w a * S a u = ∑ b : Fin m, S u b * w b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hSau : S a u = S u a := by
        have := congrFun (congrFun hS u) a
        simpa [Matrix.transpose_apply] using this
      rw [hSau, mul_comm]
    rw [hsym, sq]
  rw [hqf, hqf2]
  have hnn : 0 ≤ ∑ u : Fin m, ∑ v : Fin m, (w u * Sw v - w v * Sw u) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have hexp :
      ∑ u : Fin m, ∑ v : Fin m, (w u * Sw v - w v * Sw u) ^ 2 =
        2 * (vecNormSq w * (∑ u : Fin m, (Sw u) ^ 2) - (∑ u : Fin m, w u * Sw u) ^ 2) := by
    have hsub :
        ∀ u v : Fin m,
          (w u * Sw v - w v * Sw u) ^ 2 =
            (w u) ^ 2 * (Sw v) ^ 2 - 2 * ((w u * Sw u) * (w v * Sw v)) + (w v) ^ 2 * (Sw u) ^ 2 :=
      fun u v => by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hL :
        ∑ u : Fin m, (w u) ^ 2 * ∑ v : Fin m, (Sw v) ^ 2 =
          vecNormSq w * ∑ v : Fin m, (Sw v) ^ 2 := by
      rw [← Finset.sum_mul]; rfl
    have hR :
        ∑ u : Fin m, ∑ v : Fin m, (w v) ^ 2 * (Sw u) ^ 2 =
          vecNormSq w * ∑ u : Fin m, (Sw u) ^ 2 := by
      rw [Finset.sum_comm]
      have : ∀ v : Fin m, ∑ u : Fin m, (w v) ^ 2 * (Sw u) ^ 2 = (w v) ^ 2 * ∑ u : Fin m, (Sw u) ^ 2 :=
        fun v => (Finset.mul_sum _ _ _).symm
      simp_rw [this, ← Finset.sum_mul]; rfl
    rw [hL, hR, ← Finset.sum_mul]
    ring
  linarith

/-- Symmetric matrices stay symmetric under arbitrary powers `S ^ k`. -/
theorem isSymm_pow {m : Nat} {S : Matrix (Fin m) (Fin m) ℚ} (hS : S.IsSymm) :
    ∀ k : Nat, (S ^ k).IsSymm
  | 0 => by simp [Matrix.IsSymm]
  | k + 1 => by
      rw [pow_succ]
      have ih := isSymm_pow hS k
      rw [Matrix.IsSymm, Matrix.transpose_mul, ih, hS, ← pow_succ', pow_succ]

/-- For every symmetric matrix `B`, `wᵀ (B * B) w ≤ ‖w‖² · Tr(B * B)`. -/
theorem quadForm_sq_le_normSq_mul_trace_sq {m : Nat} {B : Matrix (Fin m) (Fin m) ℚ}
    (hB : B.IsSymm) (w : Fin m → ℚ) :
    quadForm (B * B) w ≤ vecNormSq w * (B * B).trace := by
  let Bw : Fin m → ℚ := fun u => ∑ v : Fin m, B u v * w v
  have hqf2 : quadForm (B * B) w = ∑ u : Fin m, (Bw u) ^ 2 := by
    dsimp only [quadForm, Bw, Matrix.mul_apply]
    have hinner :
        ∀ a b : Fin m,
          w a * (∑ u : Fin m, B a u * B u b) * w b =
            ∑ u : Fin m, (w a * B a u) * (B u b * w b) := by
      intro a b
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    simp_rw [hinner]
    have hswap :
        ∑ a : Fin m, ∑ b : Fin m, ∑ u : Fin m, (w a * B a u) * (B u b * w b) =
          ∑ u : Fin m, ∑ a : Fin m, ∑ b : Fin m, (w a * B a u) * (B u b * w b) := by
      calc ∑ a : Fin m, ∑ b : Fin m, ∑ u : Fin m, (w a * B a u) * (B u b * w b)
          = ∑ a : Fin m, ∑ u : Fin m, ∑ b : Fin m, (w a * B a u) * (B u b * w b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u : Fin m, ∑ a : Fin m, ∑ b : Fin m, (w a * B a u) * (B u b * w b) :=
            Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsym : ∑ a : Fin m, w a * B a u = ∑ b : Fin m, B u b * w b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hBau : B a u = B u a := by
        have := congrFun (congrFun hB u) a
        simpa [Matrix.transpose_apply] using this
      rw [hBau, mul_comm]
    rw [sq, ← hsym, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsym, Finset.mul_sum]
  have htr : (B * B).trace = ∑ u : Fin m, ∑ v : Fin m, (B u v) ^ 2 := by
    dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    have hBvu : B v u = B u v := by
      have := congrFun (congrFun hB u) v
      simpa [Matrix.transpose_apply] using this
    rw [hBvu, sq]
  rw [hqf2, htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hcs : (∑ v : Fin m, B u v * w v) ^ 2 ≤ (∑ v : Fin m, (w v) ^ 2) * ∑ v : Fin m, (B u v) ^ 2 := by
    have hnn : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, (w a * B u b - w b * B u a) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp :
        ∑ a : Fin m, ∑ b : Fin m, (w a * B u b - w b * B u a) ^ 2 =
          2 * ((∑ a : Fin m, (w a) ^ 2) * (∑ b : Fin m, (B u b) ^ 2) -
            (∑ a : Fin m, B u a * w a) ^ 2) := by
      have hsub :
          ∀ a b : Fin m,
            (w a * B u b - w b * B u a) ^ 2 =
              (w a) ^ 2 * (B u b) ^ 2 - 2 * ((B u a * w a) * (B u b * w b)) + (w b) ^ 2 * (B u a) ^ 2 :=
        fun a b => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ a : Fin m, (w a) ^ 2 * ∑ b : Fin m, (B u b) ^ 2 =
          (∑ a : Fin m, (w a) ^ 2) * ∑ b : Fin m, (B u b) ^ 2 := (Finset.sum_mul _ _ _).symm
      have h2 : ∑ a : Fin m, ∑ b : Fin m, (w b) ^ 2 * (B u a) ^ 2 =
          (∑ b : Fin m, (w b) ^ 2) * ∑ a : Fin m, (B u a) ^ 2 := by
        rw [Finset.sum_comm]
        have : ∀ b : Fin m, ∑ a : Fin m, (w b) ^ 2 * (B u a) ^ 2 =
            (w b) ^ 2 * ∑ a : Fin m, (B u a) ^ 2 := fun b => (Finset.mul_sum _ _ _).symm
        simp_rw [this, ← Finset.sum_mul]
      rw [h1, h2, ← Finset.sum_mul]
      ring
    linarith
  exact hcs

/-- **Iterated Matrix Cauchy–Schwarz (`quadForm_pow_two_pow_le_trace`):**
For every symmetric matrix `S : Matrix (Fin m) (Fin m) ℚ`, every vector `w : Fin m → ℚ`, and
every `r : Nat` with `1 ≤ r`, `(wᵀ S w)^{2^r} ≤ (‖w‖²)^{2^r} · Tr(S^{2^r})`. -/
theorem quadForm_pow_two_pow_le_trace {m : Nat} {S : Matrix (Fin m) (Fin m) ℚ}
    (hS : S.IsSymm) (w : Fin m → ℚ) :
    ∀ r : Nat, 1 ≤ r →
      (quadForm S w) ^ (2 ^ r) ≤ (vecNormSq w) ^ (2 ^ r) * (S ^ (2 ^ r)).trace := by
  have hstep :
      ∀ k : Nat,
        (quadForm S w) ^ (2 ^ (k + 1)) ≤ (vecNormSq w) ^ (2 ^ (k + 1) - 1) * quadForm (S ^ (2 ^ (k + 1))) w := by
    intro k
    induction k with
    | zero =>
        simpa [pow_two] using quadForm_sq_le_normSq_mul_quadForm_sq hS w
    | succ k ih =>
        have h2pow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := by ring
        have hnn_norm : 0 ≤ vecNormSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn_lhs : 0 ≤ (quadForm S w) ^ (2 ^ (k + 1)) := by
          have hev : Even (2 ^ (k + 1)) := by
            rw [pow_succ']; exact even_two_mul (2 ^ k)
          exact Even.pow_nonneg hev _
        have hsq :
            ((quadForm S w) ^ (2 ^ (k + 1))) ^ 2 ≤
              ((vecNormSq w) ^ (2 ^ (k + 1) - 1) * quadForm (S ^ (2 ^ (k + 1))) w) ^ 2 :=
          pow_le_pow_left₀ hnn_lhs ih 2
        have hnext := quadForm_sq_le_normSq_mul_quadForm_sq (isSymm_pow hS (2 ^ (k + 1))) w
        have hpow_mul : S ^ (2 ^ (k + 1)) * S ^ (2 ^ (k + 1)) = S ^ (2 ^ (k + 1 + 1)) := by
          rw [← pow_add, show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 1 + 1) by ring]
        rw [hpow_mul] at hnext
        have hge1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have hexp : 2 * (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 1 + 1) - 1 := by
          have hpow2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
          omega
        calc (quadForm S w) ^ (2 ^ (k + 1 + 1))
            = ((quadForm S w) ^ (2 ^ (k + 1))) ^ 2 := by rw [← pow_mul, h2pow]
          _ ≤ ((vecNormSq w) ^ (2 ^ (k + 1) - 1) * quadForm (S ^ (2 ^ (k + 1))) w) ^ 2 := hsq
          _ = (vecNormSq w) ^ (2 * (2 ^ (k + 1) - 1)) * (quadForm (S ^ (2 ^ (k + 1))) w) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ (k + 1) - 1) 2]
          _ ≤ (vecNormSq w) ^ (2 * (2 ^ (k + 1) - 1)) *
                (vecNormSq w * quadForm (S ^ (2 ^ (k + 1 + 1))) w) :=
              mul_le_mul_of_nonneg_left hnext (pow_nonneg hnn_norm _)
          _ = (vecNormSq w) ^ (2 * (2 ^ (k + 1) - 1) + 1) * quadForm (S ^ (2 ^ (k + 1 + 1))) w := by
              rw [pow_succ]; ring
          _ = (vecNormSq w) ^ (2 ^ (k + 1 + 1) - 1) * quadForm (S ^ (2 ^ (k + 1 + 1))) w := by
              rw [hexp]
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h1 := hstep k
  have hhalf : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
  have hB : S ^ (2 ^ (k + 1)) = S ^ (2 ^ k) * S ^ (2 ^ k) := by
    rw [← pow_add, hhalf]
  have h2 : quadForm (S ^ (2 ^ (k + 1))) w ≤ vecNormSq w * (S ^ (2 ^ (k + 1))).trace := by
    rw [hB]
    exact quadForm_sq_le_normSq_mul_trace_sq (isSymm_pow hS (2 ^ k)) w
  have hnn : 0 ≤ vecNormSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hge1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  calc (quadForm S w) ^ (2 ^ (k + 1))
      ≤ (vecNormSq w) ^ (2 ^ (k + 1) - 1) * quadForm (S ^ (2 ^ (k + 1))) w := h1
    _ ≤ (vecNormSq w) ^ (2 ^ (k + 1) - 1) * (vecNormSq w * (S ^ (2 ^ (k + 1))).trace) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hnn _)
    _ = (vecNormSq w) ^ (2 ^ (k + 1) - 1 + 1) * (S ^ (2 ^ (k + 1))).trace := by rw [pow_succ]; ring
    _ = (vecNormSq w) ^ (2 ^ (k + 1)) * (S ^ (2 ^ (k + 1))).trace := by rw [Nat.sub_add_cancel hge1]

/-- Iterated expectation Cauchy–Schwarz over any nonempty finite type `α`:
`((∑ a, f a) / |α|)^{2^r} ≤ (∑ a, (f a)^{2^r}) / |α|`. -/
theorem avg_pow_two_pow_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) :
    ∀ r : Nat, 1 ≤ r →
      ((∑ a : α, f a) / (Fintype.card α : ℚ)) ^ (2 ^ r) ≤
        (∑ a : α, (f a) ^ (2 ^ r)) / (Fintype.card α : ℚ) := by
  have hcpos : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hbase : ∀ g : α → ℚ,
      ((∑ a : α, g a) / (Fintype.card α : ℚ)) ^ 2 ≤
        (∑ a : α, (g a) ^ 2) / (Fintype.card α : ℚ) := by
    intro g
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset α) g
    simp only [Finset.card_univ] at hcs
    rw [div_pow, div_le_div_iff₀ (pow_pos hcpos 2) hcpos]
    nlinarith
  have hstep : ∀ k : Nat,
      ((∑ a : α, f a) / (Fintype.card α : ℚ)) ^ (2 ^ (k + 1)) ≤
        (∑ a : α, (f a) ^ (2 ^ (k + 1))) / (Fintype.card α : ℚ) := by
    intro k
    induction k with
    | zero => simpa using hbase f
    | succ k ih =>
        have h2pow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := by ring
        have hev : Even (2 ^ (k + 1)) := by rw [pow_succ']; exact even_two_mul (2 ^ k)
        have hnn : 0 ≤ ((∑ a : α, f a) / (Fintype.card α : ℚ)) ^ (2 ^ (k + 1)) :=
          Even.pow_nonneg hev _
        calc ((∑ a : α, f a) / (Fintype.card α : ℚ)) ^ (2 ^ (k + 1 + 1))
            = (((∑ a : α, f a) / (Fintype.card α : ℚ)) ^ (2 ^ (k + 1))) ^ 2 := by
              rw [← pow_mul, h2pow]
          _ ≤ ((∑ a : α, (f a) ^ (2 ^ (k + 1))) / (Fintype.card α : ℚ)) ^ 2 :=
              pow_le_pow_left₀ hnn ih 2
          _ ≤ (∑ a : α, ((f a) ^ (2 ^ (k + 1))) ^ 2) / (Fintype.card α : ℚ) :=
              hbase (fun a => (f a) ^ (2 ^ (k + 1)))
          _ = (∑ a : α, (f a) ^ (2 ^ (k + 1 + 1))) / (Fintype.card α : ℚ) := by
              congr 1; refine Finset.sum_congr rfl fun a _ => ?_
              rw [← pow_mul, h2pow]
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact hstep k

/-! ## Section 4: Even-Multiplicity Tuple Counting, Khintchine Trace Bound, & Exponential LB -/

/-- Set of length-`(2 t)` sequences over `Fin k` in which every symbol `c : Fin k` occurs an
even number of times. -/
def evenMultiplicitySeqs (t k : Nat) : Finset (Fin (2 * t) → Fin k) :=
  Finset.univ.filter fun seq =>
    ∀ c : Fin k, Even (Finset.univ.filter fun a : Fin (2 * t) => seq a = c).card

/-- Auxiliary deletion of positions `0` and `p.succ` from a sequence of length `2 * t + 2`. -/
def deleteZeroAnd {t k : Nat} (p : Fin (2 * t + 1)) (seq : Fin (2 * t + 2) → Fin k) :
    Fin (2 * t) → Fin k :=
  fun i =>
    let idx : Fin (2 * t + 1) := p.succAbove i
    seq idx.succ

/-- Reconstruct a sequence of length `2 * t + 2` from `(c, p, rest)` by placing `c` at
positions `0` and `p.succ` and `rest` on the remaining `2 * t` positions. -/
def insertZeroAnd {t k : Nat} (c : Fin k) (p : Fin (2 * t + 1)) (rest : Fin (2 * t) → Fin k) :
    Fin (2 * t + 2) → Fin k :=
  Fin.cases c (fun j =>
    if h : j = p then c
    else if hlt : j.val < p.val then rest ⟨j.val, by omega⟩
    else rest ⟨j.val - 1, by
      have hne : j.val ≠ p.val := fun hv => h (Fin.ext hv)
      omega⟩)

/-- `deleteZeroAnd` is left-inverted by `insertZeroAnd` whenever `seq 0 = c` and `seq p.succ = c`. -/
theorem insertZeroAnd_deleteZeroAnd {t k : Nat} (p : Fin (2 * t + 1))
    (seq : Fin (2 * t + 2) → Fin k) (hmatch : seq p.succ = seq 0) :
    insertZeroAnd (seq 0) p (deleteZeroAnd p seq) = seq := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [insertZeroAnd]
  · intro i
    dsimp only [insertZeroAnd]
    simp only [Fin.cases_succ]
    by_cases h : i = p
    · subst h; simp [hmatch]
    · simp only [h, ↓reduceDIte, deleteZeroAnd]
      by_cases hlt : i.val < p.val
      · simp only [hlt, ↓reduceDIte]
        congr 1
        ext
        simp only [Fin.val_succ, Fin.succAbove]
        have hlt' : i < p := hlt
        simp [hlt']
      · simp only [hlt, ↓reduceDIte]
        have hne : i.val ≠ p.val := fun hv => h (Fin.ext hv)
        congr 1
        ext
        simp only [Fin.val_succ, Fin.succAbove]
        have hnotlt : ¬ ((⟨i.val - 1, by omega⟩ : Fin (2 * t)).castSucc < p) := by
          simp only [Fin.lt_def, Fin.val_castSucc]; omega
        simp only [hnotlt, ↓reduceIte, Fin.val_succ]
        omega

/-- Deleting two equal positions `0` and `p.succ` preserves even multiplicities. -/
theorem deleteZeroAnd_mem_evenMultiplicitySeqs {t k : Nat} (p : Fin (2 * t + 1))
    (seq : Fin (2 * t + 2) → Fin k)
    (heven : ∀ c : Fin k, Even (Finset.univ.filter fun a : Fin (2 * t + 2) => seq a = c).card)
    (hmatch : seq p.succ = seq 0) :
    deleteZeroAnd p seq ∈ evenMultiplicitySeqs t k := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
  let S_all := Finset.univ.filter fun a : Fin (2 * t + 2) => seq a = c
  let S_del := Finset.univ.filter fun i : Fin (2 * t) => deleteZeroAnd p seq i = c
  let emb : Fin (2 * t) ↪ Fin (2 * t + 2) :=
    ⟨fun i => (p.succAbove i).succ, fun i₁ i₂ h => Fin.succAbove_right_injective (Fin.succ_injective _ h)⟩
  have hmap_eq : S_del.map emb = S_all \ ({0, p.succ} : Finset (Fin (2 * t + 2))) := by
    ext a
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : seq (p.succAbove i).succ = c := (Finset.mem_filter.mp hi).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩, fun h => ?_⟩
      rcases h with h0 | hp
      · exact Fin.succ_ne_zero _ h0
      · exact Fin.succAbove_ne p i (Fin.succ_injective _ hp)
    · rintro ⟨ha, hne⟩
      have ha' : seq a = c := (Finset.mem_filter.mp ha).2
      push Not at hne
      rcases hne with ⟨hne0, hnep⟩
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hne0
      have hjp : j ≠ p := fun h => hnep (congrArg Fin.succ h)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
  have hcard_del : S_del.card = (S_all \ ({0, p.succ} : Finset (Fin (2 * t + 2)))).card := by
    rw [← hmap_eq, Finset.card_map]
  have hne0p : (0 : Fin (2 * t + 2)) ≠ p.succ := (Fin.succ_ne_zero p).symm
  by_cases hc : seq 0 = c
  · have hsub : ({0, p.succ} : Finset (Fin (2 * t + 2))) ⊆ S_all := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch.trans hc⟩
    rw [hcard_del, Finset.card_sdiff_of_subset hsub, Finset.card_pair hne0p]
    obtain ⟨r, hr⟩ := heven c
    have hScard : S_all.card = r + r := hr
    have hge2 : 2 ≤ S_all.card := by
      calc 2 = ({0, p.succ} : Finset (Fin (2 * t + 2))).card := (Finset.card_pair hne0p).symm
        _ ≤ S_all.card := Finset.card_le_card hsub
    exact ⟨r - 1, by omega⟩
  · have hdisj : Disjoint S_all ({0, p.succ} : Finset (Fin (2 * t + 2))) := by
      rw [Finset.disjoint_right]
      intro x hx hmem
      have hseq := (Finset.mem_filter.mp hmem).2
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hc hseq
      · rw [Finset.mem_singleton.mp hx'] at hseq
        exact hc (hmatch.symm.trans hseq)
    rw [hcard_del, Finset.sdiff_eq_self_of_disjoint hdisj]
    exact heven c

/-- **Even-Multiplicity Sequence Counting Bound (`evenMultiplicitySeqs_card_le`):**
At most `(2 t)^t * k^t` sequences `seq : Fin (2 t) → Fin k` have every symbol occurring an even
number of times (proved via injective pair-deletion induction on `t`). -/
theorem evenMultiplicitySeqs_card_le :
    ∀ t k : Nat, (evenMultiplicitySeqs t k).card ≤ (2 * t) ^ t * k ^ t
  | 0, k => by
      have h1 : (evenMultiplicitySeqs 0 k).card ≤ (Finset.univ : Finset (Fin 0 → Fin k)).card :=
        Finset.card_le_univ _
      simpa using h1
  | t + 1, k => by
      classical
      have hex_match :
          ∀ seq ∈ evenMultiplicitySeqs (t + 1) k,
            ∃ p : Fin (2 * t + 1), seq p.succ = seq 0 := by
        intro seq hseq
        have hev := (Finset.mem_filter.mp hseq).2 (seq 0)
        let S := Finset.univ.filter fun a : Fin (2 * (t + 1)) => seq a = seq 0
        have h0mem : (0 : Fin (2 * (t + 1))) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0mem⟩
        obtain ⟨r, hr⟩ := hev
        have hScard : S.card = r + r := hr
        have hge2 : 2 ≤ S.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hex_ne0 : ∃ x ∈ S, x ≠ 0 := by
          by_cases ha0 : a = 0
          · exact ⟨b, hb, fun hb0 => hab (ha0.trans hb0.symm)⟩
          · exact ⟨a, ha, ha0⟩
        obtain ⟨x, hxS, hx0⟩ := hex_ne0
        obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
        exact ⟨p, (Finset.mem_filter.mp hxS).2⟩
      let target := (Finset.univ : Finset (Fin k)) ×ˢ
        ((Finset.univ : Finset (Fin (2 * t + 1))) ×ˢ evenMultiplicitySeqs t k)
      have hcard_le : (evenMultiplicitySeqs (t + 1) k).card ≤ target.card := by
        refine Finset.card_le_card_of_injOn
          (fun seq =>
            if h : ∃ p : Fin (2 * t + 1), seq p.succ = seq 0 then
              (seq 0, Classical.choose h, deleteZeroAnd (Classical.choose h) seq)
            else
              (seq 0, ⟨0, Nat.succ_pos _⟩, deleteZeroAnd ⟨0, Nat.succ_pos _⟩ seq))
          ?_ ?_
        · intro seq hseq
          have hm := hex_match seq hseq
          simp only [Finset.mem_coe, hm, ↓reduceDIte, target, Finset.mem_product, Finset.mem_univ,
            true_and]
          exact deleteZeroAnd_mem_evenMultiplicitySeqs (Classical.choose hm) seq
            (Finset.mem_filter.mp hseq).2 (Classical.choose_spec hm)
        · intro s₁ hs₁ s₂ hs₂ heq
          have hm₁ := hex_match s₁ hs₁
          have hm₂ := hex_match s₂ hs₂
          simp only [hm₁, hm₂, ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨hc, hp, hdel⟩
          have h1 := insertZeroAnd_deleteZeroAnd (Classical.choose hm₁) s₁ (Classical.choose_spec hm₁)
          have h2 := insertZeroAnd_deleteZeroAnd (Classical.choose hm₂) s₂ (Classical.choose_spec hm₂)
          calc s₁ = insertZeroAnd (s₁ 0) (Classical.choose hm₁)
                (deleteZeroAnd (Classical.choose hm₁) s₁) := h1.symm
            _ = insertZeroAnd (s₂ 0) (Classical.choose hm₂)
                (deleteZeroAnd (Classical.choose hm₂) s₂) := by
                congr 1
            _ = s₂ := h2
      have htarg : target.card = k * ((2 * t + 1) * (evenMultiplicitySeqs t k).card) := by
        simp [target, Finset.card_product]
      have ih := evenMultiplicitySeqs_card_le t k
      have hpow_mono : (2 * t) ^ t ≤ (2 * (t + 1)) ^ t :=
        Nat.pow_le_pow_left (by omega) t
      calc (evenMultiplicitySeqs (t + 1) k).card
          ≤ k * ((2 * t + 1) * (evenMultiplicitySeqs t k).card) := by rw [← htarg]; exact hcard_le
        _ ≤ k * ((2 * t + 1) * ((2 * t) ^ t * k ^ t)) :=
            Nat.mul_le_mul_left k (Nat.mul_le_mul_left (2 * t + 1) ih)
        _ ≤ k * ((2 * (t + 1)) * ((2 * (t + 1)) ^ t * k ^ t)) :=
            Nat.mul_le_mul_left k (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hpow_mono))
        _ = (2 * (t + 1)) ^ (t + 1) * k ^ (t + 1) := by rw [pow_succ', pow_succ']; ring

/-- Expectation of a product `∏_{a : Fin L} signRat (x (seq a))` over uniform `x : Fin k → Bool`
equals `2^k` if every `c : Fin k` occurs evenly often in `seq`, and `0` otherwise. -/
theorem sum_prod_signRat_eq {L k : Nat} (seq : Fin L → Fin k) :
    ∑ x : Fin k → Bool, ∏ a : Fin L, signRat (x (seq a)) =
      if ∀ c : Fin k, Even (Finset.univ.filter fun a : Fin L => seq a = c).card
      then (2 ^ k : ℚ) else 0 := by
  have hgroup :
      ∀ x : Fin k → Bool,
        ∏ a : Fin L, signRat (x (seq a)) =
          ∏ c : Fin k, (signRat (x c)) ^ (Finset.univ.filter fun a : Fin L => seq a = c).card := by
    intro x
    have hpart := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := seq) (f := fun a => signRat (x (seq a))) (fun _ _ => Finset.mem_univ _)
    rw [← hpart]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hcongr :
        ∏ a ∈ Finset.univ.filter (fun a : Fin L => seq a = c), signRat (x (seq a)) =
          ∏ _a ∈ Finset.univ.filter (fun a : Fin L => seq a = c), signRat (x c) :=
      Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr, Finset.prod_const]
  simp_rw [hgroup]
  split_ifs with hall
  · have hone : ∀ x : Fin k → Bool,
        ∏ c : Fin k, (signRat (x c)) ^ (Finset.univ.filter fun a : Fin L => seq a = c).card = 1 := by
      intro x
      refine Finset.prod_eq_one fun c _ => ?_
      obtain ⟨r, hr⟩ := hall c
      rw [hr, show r + r = 2 * r by omega, pow_mul, signRat_sq, one_pow]
    simp_rw [hone]
    simp
  · push Not at hall
    obtain ⟨c₀, hc₀⟩ := hall
    have hodd : Odd (Finset.univ.filter fun a : Fin L => seq a = c₀).card :=
      Nat.not_even_iff_odd.mp hc₀
    have hneg :
        ∑ x : Fin k → Bool,
          ∏ c : Fin k, (signRat (x c)) ^ (Finset.univ.filter fun a : Fin L => seq a = c).card =
        ∑ x : Fin k → Bool,
          -(∏ c : Fin k, (signRat (x c)) ^ (Finset.univ.filter fun a : Fin L => seq a = c).card) := by
      refine Fintype.sum_equiv (Equiv.ofBijective (flipCoord c₀)
        (Function.Involutive.bijective (flipCoord_involutive c₀))) _ _ fun x => ?_
      change ∏ c : Fin k, signRat (x c) ^ (Finset.univ.filter fun a : Fin L => seq a = c).card =
        -(∏ c : Fin k, signRat (flipCoord c₀ x c) ^ (Finset.univ.filter fun a : Fin L => seq a = c).card)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
      have hrest :
          ∏ c ∈ Finset.univ.erase c₀,
            signRat (flipCoord c₀ x c) ^ (Finset.univ.filter fun a : Fin L => seq a = c).card =
          ∏ c ∈ Finset.univ.erase c₀,
            signRat (x c) ^ (Finset.univ.filter fun a : Fin L => seq a = c).card := by
        refine Finset.prod_congr rfl fun c hc => ?_
        have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
        simp [flipCoord, hne]
      rw [hrest]
      have hflip : signRat (flipCoord c₀ x c₀) = -signRat (x c₀) := by
        simp [flipCoord, signRat_not]
      rw [hflip, Odd.neg_pow hodd]
      ring
    rw [Finset.sum_neg_distrib] at hneg
    linarith

/-- Expansion of `(∑_{i : Fin k} c_i • A_i) ^ L` as a sum over tuples `seq : Fin L → Fin k`. -/
theorem matrix_sum_pow_expand {m k : Nat} (c : Fin k → ℚ)
    (A : Fin k → Matrix (Fin m) (Fin m) ℚ) :
    ∀ L : Nat,
      (∑ i : Fin k, c i • A i) ^ L =
        ∑ seq : Fin L → Fin k,
          (∏ a : Fin L, c (seq a)) • ((List.ofFn fun a : Fin L => A (seq a)).prod)
  | 0 => by
      simp
  | L + 1 => by
      rw [pow_succ', matrix_sum_pow_expand c A L, Finset.sum_mul]
      have hstep :
          ∀ i : Fin k,
            (c i • A i) *
              ∑ seq : Fin L → Fin k,
                (∏ a : Fin L, c (seq a)) • (List.ofFn fun a : Fin L => A (seq a)).prod =
              ∑ seq : Fin L → Fin k,
                (c i * ∏ a : Fin L, c (seq a)) •
                  (A i * (List.ofFn fun a : Fin L => A (seq a)).prod) := by
        intro i
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun seq _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp_rw [hstep]
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (L + 1) => Fin k).symm _ _ fun p => ?_).symm
      --Wait: match Fin.consEquiv direction cleanly:
      have hhead : ((Fin.consEquiv fun _ : Fin (L + 1) => Fin k).symm p) =
          (p 0, Fin.tail p) := rfl
      rw [hhead]
      have hprod : ∏ a : Fin (L + 1), c (p a) = c (p 0) * ∏ a : Fin L, c (Fin.tail p a) :=
        Fin.prod_univ_succ (fun a => c (p a))
      have hlist : (List.ofFn fun a : Fin (L + 1) => A (p a)).prod =
          A (p 0) * (List.ofFn fun a : Fin L => A (Fin.tail p a)).prod := by
        rw [List.ofFn_succ, List.prod_cons]
        rfl
      rw [hprod, hlist]

/-- **Non-Commutative Khintchine / Trace Moment Bound (`signed_matching_sum_trace_moment_le`):**
For any `k`-indexed family of signed partial permutation matrices `A : Fin k → Matrix (Fin m) (Fin m) ℚ`
and any `t : Nat`, the `2t`-th expected trace moment satisfies
`E_{x ∈ {±1}^k}[Tr((∑_i (-1)^{x_i} A_i)^{2t})] ≤ m · (2 t k)^t`. -/
theorem signed_matching_sum_trace_moment_le {m k : Nat}
    (A : Fin k → Matrix (Fin m) (Fin m) ℚ) (hA : ∀ i : Fin k, IsSignedPartialPerm (A i))
    (t : Nat) :
    (∑ x : Fin k → Bool, ((∑ i : Fin k, signRat (x i) • A i) ^ (2 * t)).trace) / (2 ^ k : ℚ) ≤
      (m : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t := by
  have h2pos : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
  have h2ne : (2 ^ k : ℚ) ≠ 0 := ne_of_gt h2pos
  have hexp :
      ∑ x : Fin k → Bool, ((∑ i : Fin k, signRat (x i) • A i) ^ (2 * t)).trace =
        ∑ seq : Fin (2 * t) → Fin k,
          (∑ x : Fin k → Bool, ∏ a : Fin (2 * t), signRat (x (seq a))) *
            ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace := by
    have hx : ∀ x : Fin k → Bool,
        ((∑ i : Fin k, signRat (x i) • A i) ^ (2 * t)).trace =
          ∑ seq : Fin (2 * t) → Fin k,
            (∏ a : Fin (2 * t), signRat (x (seq a))) *
              ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace := by
      intro x
      rw [matrix_sum_pow_expand (fun i => signRat (x i)) A (2 * t), Matrix.trace_sum]
      refine Finset.sum_congr rfl fun seq _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul]
    simp_rw [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun seq _ => ?_
    rw [← Finset.sum_mul]
  rw [hexp]
  have hfilt :
      ∑ seq : Fin (2 * t) → Fin k,
        (∑ x : Fin k → Bool, ∏ a : Fin (2 * t), signRat (x (seq a))) *
          ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace =
        (2 ^ k : ℚ) * ∑ seq ∈ evenMultiplicitySeqs t k,
          ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace := by
    simp_rw [sum_prod_signRat_eq]
    rw [Finset.mul_sum]
    have hite :
        ∀ seq : Fin (2 * t) → Fin k,
          (if ∀ c : Fin k, Even (Finset.univ.filter fun a : Fin (2 * t) => seq a = c).card
           then (2 ^ k : ℚ) else 0) *
            ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace =
          if seq ∈ evenMultiplicitySeqs t k then
            (2 ^ k : ℚ) * ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace
          else 0 := by
      intro seq
      simp only [evenMultiplicitySeqs, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hfilt, mul_div_cancel_left₀ _ h2ne]
  have htr_le :
      ∀ seq ∈ evenMultiplicitySeqs t k,
        ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace ≤ (m : ℚ) := by
    intro seq _
    have hspp : IsSignedPartialPerm (List.ofFn fun a : Fin (2 * t) => A (seq a)).prod := by
      refine isSignedPartialPerm_listProd _ fun M hM => ?_
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hM
      exact hA (seq a)
    exact le_trans (le_abs_self _) (trace_abs_le_of_isSignedPartialPerm hspp)
  calc ∑ seq ∈ evenMultiplicitySeqs t k,
        ((List.ofFn fun a : Fin (2 * t) => A (seq a)).prod).trace
      ≤ ∑ _seq ∈ evenMultiplicitySeqs t k, (m : ℚ) := Finset.sum_le_sum htr_le
    _ = ((evenMultiplicitySeqs t k).card : ℚ) * (m : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((2 * t) ^ t * k ^ t : Nat) : ℚ) * (m : ℚ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg m)
        exact_mod_cast evenMultiplicitySeqs_card_le t k
    _ = (m : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t := by
        push_cast
        rw [mul_pow]
        ring

/-- **Sub-cube Average Lift:** Replacing a subset of indices `I : Finset (Fin n)` by a
`Fin I.card`-indexed sum preserves the uniform average of any function depending only on `I`. -/
theorem avg_over_subset_coords {n : Nat} (I : Finset (Fin n)) (g : (Fin I.card → Bool) → ℚ) :
    let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    (∑ x : Fin n → Bool, g (fun a => x (e a).1)) / (2 ^ n : ℚ) =
      (∑ y : Fin I.card → Bool, g y) / (2 ^ I.card : ℚ) := by
  classical
  intro e
  let J : Finset (Fin n) := Finset.univ \ I
  let splitEquiv : (Fin n → Bool) ≃ ((Fin I.card → Bool) × (J → Bool)) :=
    { toFun := fun x => (fun a => x (e a).1, fun j => x j.1)
      invFun := fun p i =>
        if h : i ∈ I then p.1 (e.symm ⟨i, h⟩)
        else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
      left_inv := fun x => by
        funext i
        by_cases h : i ∈ I
        · simp [h]
        · simp [h]
      right_inv := fun p => by
        ext a
        · simp [(e a).2]
        · have hnot : a.1 ∉ I := (Finset.mem_sdiff.mp a.2).2
          simp [hnot] }
  have hsum :
      ∑ x : Fin n → Bool, g (fun a => x (e a).1) =
        (2 ^ J.card : ℚ) * ∑ y : Fin I.card → Bool, g y := by
    have h1 := Fintype.sum_equiv splitEquiv (fun x => g (fun a => x (e a).1))
      (fun p : (Fin I.card → Bool) × (J → Bool) => g p.1) (fun _ => rfl)
    rw [h1, Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcard : I.card + J.card = n := by
    have hdisj : Disjoint I J := disjoint_sdiff_self_right
    have hunion : I ∪ J = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
    calc I.card + J.card = (I ∪ J).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [hunion]
      _ = n := Finset.card_fin n
  rw [hsum]
  have hpow : (2 ^ n : ℚ) = (2 ^ I.card : ℚ) * (2 ^ J.card : ℚ) := by
    rw [← pow_add, hcard]
  have hJne : (2 ^ J.card : ℚ) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hJne]

/-- **Flagship Theorem (`kdw_nonlinear_2ldc_exponential_lb`, Kerenidis–de Wolf `2004`):**
For every arbitrary (possibly non-linear) `2`-query LDC `L : NonLinear2LDC n m` (`1 ≤ m`) and
every `r : Nat` (`1 ≤ r`, `t = 2 ^ (r - 1)`), the codeword length `m` satisfies the moment
inequality `(4 η² α² |I₂|)^t ≤ m · (2 t)^t`, where `I₂ = parityIndices L` satisfies
`η² α · n - 2 ≤ η² α · |I₂|`. -/
theorem kdw_nonlinear_2ldc_exponential_lb {n m : Nat} (hm : 1 ≤ m) (L : NonLinear2LDC n m)
    (r : Nat) (hr : 1 ≤ r) :
    let t := 2 ^ (r - 1)
    (4 * L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ)) ^ t ≤
      (m : ℚ) * ((2 * t : Nat) : ℚ) ^ t := by
  classical
  intro t
  set k := (parityIndices L).card
  by_cases hk0 : k = 0
  · have htpos : 0 < t := Nat.two_pow_pos _
    rw [hk0, Nat.cast_zero, mul_zero, zero_pow (Nat.ne_of_gt htpos)]
    positivity
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmne : (m : ℚ) ≠ 0 := ne_of_gt hmQ
  have h2t : 2 * t = 2 ^ r := by
    cases r with
    | zero => omega
    | succ s => simp [t, pow_succ]; ring
  let e : Fin k ≃ parityIndices L := (Fintype.equivFinOfCardEq (Fintype.card_coe (parityIndices L))).symm
  -- Choose the symmetric signed matching matrix `A_a` for each `a : Fin k`
  have hA_ex : ∀ a : Fin k, ∃ A : Matrix (Fin m) (Fin m) ℚ,
      A.IsSymm ∧ IsSignedPartialPerm A ∧
      2 * L.eta * L.alpha ≤
        (∑ x : Fin n → Bool,
          signRat (x (e a).1) * (A * qracDensityMat L.encode x).trace) / (2 ^ n : ℚ) :=
    fun a => qrac_observable_bias_from_matching hm L (e a).2
  let A : Fin k → Matrix (Fin m) (Fin m) ℚ := fun a => Classical.choose (hA_ex a)
  have hA_symm : ∀ a : Fin k, (A a).IsSymm := fun a => (Classical.choose_spec (hA_ex a)).1
  have hA_spp : ∀ a : Fin k, IsSignedPartialPerm (A a) := fun a => (Classical.choose_spec (hA_ex a)).2.1
  have hA_bias : ∀ a : Fin k,
      2 * L.eta * L.alpha ≤
        (∑ x : Fin n → Bool,
          signRat (x (e a).1) * (A a * qracDensityMat L.encode x).trace) / (2 ^ n : ℚ) :=
    fun a => (Classical.choose_spec (hA_ex a)).2.2
  let S : (Fin n → Bool) → Matrix (Fin m) (Fin m) ℚ := fun x =>
    ∑ a : Fin k, signRat (x (e a).1) • A a
  have hS_symm : ∀ x : Fin n → Bool, (S x).IsSymm := by
    intro x
    ext u v
    simp only [S, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun (congrFun (hA_symm a) u) v
    simp only [Matrix.transpose_apply] at this
    rw [this]
  -- Lower bound on E_x[(S x * ρ_x).trace] = E_x[quadForm (S x) (codewordVec x) / m]
  have hlb_mean :
      2 * L.eta * L.alpha * (k : ℚ) ≤
        (∑ x : Fin n → Bool, quadForm (S x) (codewordVec L.encode x) / (m : ℚ)) / (2 ^ n : ℚ) := by
    have hsum_k :
        (k : ℚ) * (2 * L.eta * L.alpha) ≤
          ∑ a : Fin k,
            (∑ x : Fin n → Bool,
              signRat (x (e a).1) * (A a * qracDensityMat L.encode x).trace) / (2 ^ n : ℚ) := by
      calc (k : ℚ) * (2 * L.eta * L.alpha)
          = ∑ _a : Fin k, (2 * L.eta * L.alpha) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hA_bias a
    have hrhs :
        ∑ a : Fin k,
          (∑ x : Fin n → Bool,
            signRat (x (e a).1) * (A a * qracDensityMat L.encode x).trace) / (2 ^ n : ℚ) =
        (∑ x : Fin n → Bool, quadForm (S x) (codewordVec L.encode x) / (m : ℚ)) / (2 ^ n : ℚ) := by
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← trace_mul_qracDensityMat]
      dsimp only [S]
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    linarith
  -- Step 1: Raise mean to power 2^r via iterated expectation Cauchy-Schwarz
  have hnn_lb : 0 ≤ 2 * L.eta * L.alpha * (k : ℚ) := by
    have := L.eta_pos; have := L.alpha_pos; positivity
  have hstep1 :
      (2 * L.eta * L.alpha * (k : ℚ)) ^ (2 ^ r) ≤
        (∑ x : Fin n → Bool, (quadForm (S x) (codewordVec L.encode x) / (m : ℚ)) ^ (2 ^ r)) /
          (2 ^ n : ℚ) := by
    have hpow := pow_le_pow_left₀ hnn_lb hlb_mean (2 ^ r)
    have havg := avg_pow_two_pow_le (fun x => quadForm (S x) (codewordVec L.encode x) / (m : ℚ)) r hr
    have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 ^ n : ℚ) := by
      simp
    rw [hcard] at havg
    exact le_trans hpow havg
  -- Step 2: Pointwise matrix Cauchy-Schwarz eliminates codewordVec completely!
  have hstep2 :
      (∑ x : Fin n → Bool, (quadForm (S x) (codewordVec L.encode x) / (m : ℚ)) ^ (2 ^ r)) /
        (2 ^ n : ℚ) ≤
      (∑ x : Fin n → Bool, ((S x) ^ (2 ^ r)).trace) / (2 ^ n : ℚ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Finset.sum_le_sum fun x _ => ?_
    have hq := quadForm_pow_two_pow_le_trace (hS_symm x) (codewordVec L.encode x) r hr
    rw [vecNormSq_codewordVec] at hq
    rw [div_pow]
    have hm_pow_pos : (0 : ℚ) < (m : ℚ) ^ (2 ^ r) := pow_pos hmQ _
    exact (div_le_iff₀ hm_pow_pos).mpr (by linarith)
  -- Step 3: Project the uniform average onto the `k` coordinates of `parityIndices L` and apply Khintchine
  have hstep3 :
      (∑ x : Fin n → Bool, ((S x) ^ (2 ^ r)).trace) / (2 ^ n : ℚ) ≤
        (m : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t := by
    rw [← h2t]
    have hproj := avg_over_subset_coords (parityIndices L)
      (fun y => ((∑ a : Fin k, signRat (y a) • A a) ^ (2 * t)).trace)
    change (∑ x : Fin n → Bool, ((∑ a : Fin k, signRat (x (e a).1) • A a) ^ (2 * t)).trace) /
        (2 ^ n : ℚ) ≤ _
    rw [hproj]
    exact signed_matching_sum_trace_moment_le A hA_spp t
  -- Combine Steps 1-3 and cancel `k^t > 0`
  have hcomb :
      (2 * L.eta * L.alpha * (k : ℚ)) ^ (2 * t) ≤ (m : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t := by
    calc (2 * L.eta * L.alpha * (k : ℚ)) ^ (2 * t)
        = (2 * L.eta * L.alpha * (k : ℚ)) ^ (2 ^ r) := by rw [h2t]
      _ ≤ (∑ x : Fin n → Bool, ((S x) ^ (2 ^ r)).trace) / (2 ^ n : ℚ) := le_trans hstep1 hstep2
      _ ≤ (m : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t := hstep3
  have hkt_pos : (0 : ℚ) < (k : ℚ) ^ t := pow_pos (by exact_mod_cast hkpos) t
  have hlhs_eq :
      (2 * L.eta * L.alpha * (k : ℚ)) ^ (2 * t) =
        (4 * L.eta ^ 2 * L.alpha ^ 2 * (k : ℚ)) ^ t * (k : ℚ) ^ t := by
    rw [pow_mul, ← mul_pow]
    congr 1
    ring
  have hrhs_eq :
      (m : ℚ) * ((2 * t * k : Nat) : ℚ) ^ t =
        ((m : ℚ) * ((2 * t : Nat) : ℚ) ^ t) * (k : ℚ) ^ t := by
    push_cast
    rw [mul_pow]
    ring
  rw [hlhs_eq, hrhs_eq] at hcomb
  exact le_of_mul_le_mul_right hcomb hkt_pos

/-- **Explicit Exponential Corollary (`kdw_nonlinear_2ldc_two_pow_lb`):**
For every arbitrary (possibly non-linear) `2`-query LDC `L : NonLinear2LDC n m` (`1 ≤ m`) and
every exponent `t = 2 ^ s` satisfying `t ≤ L.eta ^ 2 * L.alpha ^ 2 * |parityIndices L|`,
the codeword length satisfies `2 ^ t ≤ m`. In particular, choosing `s = Nat.log 2 ⌊B⌋` for
`B = L.eta ^ 2 * L.alpha ^ 2 * |parityIndices L| ≥ 1` yields `2 ^ t ≤ m` with
`(t : ℚ) > (L.eta ^ 2 * L.alpha ^ 2 * n - 2 * L.alpha) / 2`. -/
theorem kdw_nonlinear_2ldc_two_pow_lb {n m : Nat} (hm : 1 ≤ m) (L : NonLinear2LDC n m) :
    (∀ s : Nat,
      ((2 ^ s : Nat) : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) →
        2 ^ (2 ^ s) ≤ m) ∧
    (∀ B : Nat, 1 ≤ B →
      (B : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) →
        ∃ t : Nat, B < 2 * t ∧ 2 ^ t ≤ m) := by
  have hmain : ∀ s : Nat,
      ((2 ^ s : Nat) : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) →
        2 ^ (2 ^ s) ≤ m := by
    intro s hs
    have hlb := kdw_nonlinear_2ldc_exponential_lb hm L (s + 1) (Nat.succ_pos s)
    simp only [Nat.add_sub_cancel] at hlb
    set t := 2 ^ s
    have h2t_pos : (0 : ℚ) < ((2 * t : Nat) : ℚ) ^ t := by
      have htpos : 0 < t := Nat.two_pow_pos s
      positivity
    have hge :
        ((2 : ℚ) * ((2 * t : Nat) : ℚ)) ^ t ≤
          (4 * L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ)) ^ t := by
      refine pow_le_pow_left₀ (by positivity) ?_ t
      have hcast : ((2 * t : Nat) : ℚ) = 2 * (t : ℚ) := by push_cast; ring
      rw [hcast]
      linarith
    have hcomb : (2 : ℚ) ^ t * ((2 * t : Nat) : ℚ) ^ t ≤ (m : ℚ) * ((2 * t : Nat) : ℚ) ^ t := by
      rw [← mul_pow]
      exact le_trans hge hlb
    have hrat : (2 : ℚ) ^ t ≤ (m : ℚ) := le_of_mul_le_mul_right hcomb h2t_pos
    exact_mod_cast hrat
  refine ⟨hmain, fun B hB1 hBle => ?_⟩
  let s := Nat.log 2 B
  let t := 2 ^ s
  have htle : t ≤ B := Nat.pow_log_le_self 2 (Nat.ne_of_gt hB1)
  have hB_lt : B < 2 * t := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
    dsimp only [t, s]
    rw [pow_succ'] at hlt
    exact hlt
  have htQ : (t : ℚ) ≤ L.eta ^ 2 * L.alpha ^ 2 * ((parityIndices L).card : ℚ) :=
    le_trans (by exact_mod_cast htle) hBle
  exact ⟨t, hB_lt, hmain s htQ⟩

/-! ## Section 5: Concrete Witnesses — Hadamard Linear `2`-LDC vs. Non-Linear `2`-LDC -/

/-- Standard binary inner product `⟨x, idx⟩ mod 2` for the Hadamard code of length `2 ^ n`. -/
def hadamardEncode (n : Nat) (x : Fin n → Bool) (j : Fin (2 ^ n)) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i && Nat.testBit j.val i.val)) false

/-- Non-linear perturbation of the `3`-bit Hadamard code (`m = 8`): overwrites coordinate `0`
with the non-linear constant-shifted conjunction `!(x 0 && x 1)`, destroying `GF(2)`-linearity
while retaining `3` exact vertex-disjoint `2`-query parity pairs per message bit. -/
def nonLinearHadamard3 (x : Fin 3 → Bool) (j : Fin 8) : Bool :=
  if j.val = 0 then !(x 0 && x 1) else hadamardEncode 3 x j

/-- Every `GF(2)`-linear binary code maps the all-`false` message to the all-`false` codeword. -/
def IsGF2LinearCode {n m : Nat} (C : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∀ x y : Fin n → Bool, ∀ j : Fin m, C (fun i => xor (x i) (y i)) j = xor (C x j) (C y j)

/-- Concrete `decide`-verified witness showing:
1. `hadamardEncode 3` is a `GF(2)`-linear `2`-LDC of length `8 = 2^3` where every pair `(j, j ⊕ 2^i)`
   decodes `x i` with `100%` accuracy (`4` disjoint pairs per coordinate);
2. `nonLinearHadamard3` is **strictly non-linear** (`¬ IsGF2LinearCode nonLinearHadamard3`), yet
   still decodes every bit `x i` with `100%` accuracy on `3` vertex-disjoint pairs avoiding `0`,
   illustrating the strictly greater generality of `NonLinear2LDC` and `kdw_nonlinear_2ldc_two_pow_lb`. -/
theorem witness_nonlinear_2ldc_strictly_stronger :
    (∀ x y : Fin 3 → Bool, ∀ j : Fin 8,
      hadamardEncode 3 (fun i => xor (x i) (y i)) j = xor (hadamardEncode 3 x j) (hadamardEncode 3 y j)) ∧
    (¬ IsGF2LinearCode nonLinearHadamard3) ∧
    (∀ (i : Fin 3) (x : Fin 3 → Bool),
      let step := 2 ^ i.val
      ∀ j : Fin 8, j.val ≠ 0 → (j.val ^^^ step) ≠ 0 →
        xor (nonLinearHadamard3 x j)
          (nonLinearHadamard3 x ⟨j.val ^^^ step, by
            fin_cases i <;> fin_cases j <;> decide⟩) = x i) := by
  refine ⟨by decide, ?_, by decide⟩
  intro hlin
  have h0 := hlin (fun _ => false) (fun _ => false) 0
  revert h0
  decide

end PNP.KerenidisDeWolfNonLinear2LDCCore
