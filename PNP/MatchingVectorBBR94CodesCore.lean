/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBR94Mod6DegreeUpperBound
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching-Vector Codes, `BBR94` `ZMod 6` Escape, Efremenko `3`-Query LDCs, & Prime `ZMod p` Rigidity

This module formalizes Matching-Vector (MV) Locally Decodable Codes and wires them directly to
the Barrington–Beigel–Rudich (`1994`) composite-modulus weak-degree collapse in
`PNP.BBR94Mod6DegreeUpperBound` and the prime-modulus linear degree walls in
`PNP.CompositeModulusPolynomialCore`:

- Klim Efremenko (*SIAM J. Comput.* **41**(6):1402–1419, 2012; *STOC* 2009,
  `doi:10.1137/090772721`) — `3`-query subexponential LDCs over `𝔽_{512}` built from
  `m = 511 = 7 · 73` Matching-Vector families and `3`-sparse `S`-decoding polynomials;
- Zeev Dvir, Parikshit Gopalan, and Sergey Yekhanin (*SIAM J. Comput.* **40**(4):1154–1178,
  2011; *FOCS* 2009, `doi:10.1137/100804322`) — unified Matching-Vector framework,
  `S`-decoding polynomials, `ZMod 6` `4`-query LDCs over `𝔽_7`, and the polynomial rigidity
  wall `k ≤ (D + 1)^{|S|}` over prime moduli `ZMod p`.

## Related Mechanizations & Scope

Constructively credits external Lean 4 prior art in `https://github.com/cslib-community/cslib-frontier`
(`LocallyDecodable/{Basic,LinearTwoQuery,LowerBound,Matching}.lean`). All `ZMod 6` and
`m = 511 = 7 · 73` Matching-Vector families in this module are constructed directly from
`PNP.BBR94Mod6DegreeUpperBound.bbr94Mod6Poly` and `bbr94GeneralPoly`, showing concretely how
composite-modulus weak-representation degree collapse (`O(√n)`) unlocks subexponential `3`-query
and `4`-query LDCs while prime moduli `ZMod p` enforce polynomial family size and exponential
codeword length.

## Main Components

1. **Matching-Vector Families & `S`-Decoding Polynomial `q`-Query LDCs (`Section 1`):**
   - `MVFamily m D k S`, `SDecodingPoly R m γ S`, `mvEncode`, `mvDecodeAt`, exact `q`-query
     local recovery `mv_ldc_decode_exact`, and uniform-marginal smoothness / error resilience
     `mv_ldc_error_resilience`.
2. **`BBR94` `ZMod 6` Superpolynomial MV Family & `4`-Query `𝔽_7` LDC (`Section 2`):**
   - `bbr94Mod6Poly_evalBool_mem_S6`: wires `PNP.BBR94Mod6DegreeUpperBound.bbr94Mod6Poly` to
     `S₆ = {1, 3, 4} ⊆ ZMod 6`.
   - `bbr94MVFamily` & `bbr94Mod6MVFamily`: constructs an explicit `2^h`-vector `S₆`-MV family
     in ambient dimension `mvDimMod6 h ≤ (2 h + 1)^{3 √(2 h)}`.
   - `f7DecodePoly6`: explicit `4`-sparse polynomial `P(X) = 5 + 5 X + X^2 + X^3` over `𝔽_7`
     (`γ = 3`) whose evaluation table on `ZMod 6` is `[5, 0, 6, 0, 0, 5]`, vanishing identically
     on `S₆ = {1, 3, 4}` and yielding a `4`-query subexponential LDC over `𝔽_7`
     (`zmod6_4query_mv_ldc_exact`).
3. **Efremenko `m = 511 = 7 · 73` `3`-Query LDC Over `𝔽_{512}` (`Section 3`):**
   - `GF512 := AdjoinRoot (X^9 + X^4 + 1 : Polynomial (ZMod 2))` with computable bitmask bridge
     (`polyOfBits`, `gf512MulNat`, `gf512PowNat`), proving `gf512Alpha ^ 511 = 1` and verifying
     the explicit `3`-sparse Efremenko `S_{511}`-decoding polynomial (`S_{511} = {1, 147, 365}`,
     exponents `{0, 3, 144}`, normalized `P(1) = 1`, `P(α^s) = 0` for `s ∈ S_{511}`).
   - `bbr94Mod511MVFamily`: wires `PNP.BBR94Mod6DegreeUpperBound.bbr94GeneralPoly [7, 73]` to
     construct the `2^h`-vector `S_{511}`-MV family in dimension `≤ (2 h + 1)^{73 √(2 h)}`,
     producing the Efremenko `3`-query subexponential LDC over `𝔽_{512}`
     (`efremenko_511_3query_mv_ldc_exact`).
4. **Prime `ZMod p` Exponential Rigidity vs. `ZMod 6` Superpolynomial Escape (`Section 4`):**
   - `prime_mv_family_poly_upper_bound`: over every prime `p`, any `MVFamily p D k S` satisfies
     `k ≤ (D + 1) ^ S.card` (polynomial in `D`, forcing exponential codeword length `p^D`).
   - `zmod6_mv_beats_every_poly_of_dim`: for every constant exponent `c : Nat`, for sufficiently
     large `h`, `(mvDimMod6 h + 1) ^ c < 2 ^ h`, sharply separating `ZMod 6` from `ZMod p` and
     bridging directly to `CompositeModulusPolynomialCore.prime_and_primePow_or_degree_walls` and
     `BBR94Mod6DegreeUpperBound.zmod6_smolensky_obstruction_witnesses`.
-/

set_option autoImplicit false

namespace PNP.MatchingVectorBBR94CodesCore

open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open PNP.BBR94Mod6DegreeUpperBound
open scoped BigOperators

/-! ## Section 1: Matching-Vector Families & `S`-Decoding Polynomial `q`-Query LDCs -/

/-- Inner product `∑_{a : Fin D} u a * v a` in `(ZMod m)^D`. -/
def zmodDot {m D : Nat} (u v : Fin D → ZMod m) : ZMod m :=
  ∑ a : Fin D, u a * v a

/-- `zmodDot` is bilinear in its second argument. -/
theorem zmodDot_add_smul {m D : Nat} (u z v : Fin D → ZMod m) (t : ZMod m) :
    zmodDot u (fun a => z a + t * v a) = zmodDot u z + t * zmodDot u v := by
  dsimp only [zmodDot]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Matching-Vector Family (`MVFamily m D k S`):**
Pairs of vectors `u_i, v_i ∈ (ZMod m)^D` (`i : Fin k`) with `⟨u_i, v_i⟩ = 0` and
`⟨u_i, v_j⟩ ∈ S` for all `i ≠ j`, where `0 ∉ S`. -/
structure MVFamily (m D k : Nat) (S : Finset (ZMod m)) where
  -- Left family of `k` vectors in `(ZMod m)^D`.
  u : Fin k → (Fin D → ZMod m)
  -- Right family of `k` query-direction vectors in `(ZMod m)^D`.
  v : Fin k → (Fin D → ZMod m)
  -- Off-diagonal target set excludes `0`.
  zero_not_mem : (0 : ZMod m) ∉ S
  -- Diagonal inner products vanish modulo `m`.
  diag_zero : ∀ i : Fin k, zmodDot (u i) (v i) = 0
  -- Off-diagonal inner products land in `S`.
  off_diag_mem : ∀ i j : Fin k, i ≠ j → zmodDot (u i) (v j) ∈ S

/-- **`S`-Decoding Polynomial (`SDecodingPoly R m γ S`):**
A sparse polynomial `P(X) = ∑_{t ∈ support} coeff t · X^t` over a commutative ring `R` equipped
with an `m`-th root of unity `γ` (`γ^m = 1`), such that `P(γ^0)` is a unit (with explicit
inverse `eval0Inv`) and `P(γ^s) = 0` for every `s ∈ S`. Its query complexity is `support.card`. -/
structure SDecodingPoly (R : Type) [CommRing R] (m : Nat) (γ : R) (S : Finset (ZMod m)) where
  -- Proof that `m ≥ 1` so `ZMod.val` reduces exponents cleanly modulo `m`.
  m_pos : 0 < m
  -- Multiplicative `m`-th root of unity relation `γ^m = 1`.
  gamma_pow_m : γ ^ m = 1
  -- Set of `q = support.card` query offsets in `ZMod m`.
  support : Finset (ZMod m)
  -- Ring coefficient attached to each offset `t`.
  coeff : ZMod m → R
  -- Explicit inverse of the constant-term evaluation `P(1)`.
  eval0Inv : R
  -- `eval0Inv * P(1) = 1`.
  eval0_unit : eval0Inv * (∑ t ∈ support, coeff t) = 1
  -- `P(γ^s) = 0` for every off-diagonal residue `s ∈ S`.
  eval_vanish : ∀ s ∈ S, ∑ t ∈ support, coeff t * γ ^ (t.val * s.val) = 0

/-- Evaluation of an `S`-decoding polynomial `P` at `γ^s`. -/
def SDecodingPoly.evalAt {R : Type} [CommRing R] {m : Nat} {γ : R} {S : Finset (ZMod m)}
    (P : SDecodingPoly R m γ S) (s : ZMod m) : R :=
  ∑ t ∈ P.support, P.coeff t * γ ^ (t.val * s.val)

/-- `P.evalAt 0` equals the sum of coefficients `∑ t ∈ P.support, P.coeff t`. -/
theorem SDecodingPoly.evalAt_zero {R : Type} [CommRing R] {m : Nat} {γ : R} {S : Finset (ZMod m)}
    (P : SDecodingPoly R m γ S) :
    P.evalAt 0 = ∑ t ∈ P.support, P.coeff t := by
  have : NeZero m := ⟨Nat.ne_of_gt P.m_pos⟩
  simp [SDecodingPoly.evalAt]

/-- Raising an `m`-th root of unity `γ` to `a % m` equals raising `γ` to `a`. -/
theorem pow_mod_eq_of_pow_eq_one {R : Type} [CommRing R] {m : Nat} {γ : R}
    (hm : γ ^ m = 1) (a : Nat) : γ ^ (a % m) = γ ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a m]
  rw [pow_add, pow_mul, hm, one_pow, one_mul]

/-- Multiplicative homomorphism identity `γ^{(a + b).val} = γ^{a.val} * γ^{b.val}` when `γ^m = 1`. -/
theorem pow_zmod_add {R : Type} [CommRing R] {m : Nat} (hm : 0 < m) {γ : R}
    (hγ : γ ^ m = 1) (a b : ZMod m) :
    γ ^ (a + b).val = γ ^ a.val * γ ^ b.val := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hγ, pow_add]

/-- Multiplicative power identity `γ^{(t * s).val} = γ^{t.val * s.val}` when `γ^m = 1`. -/
theorem pow_zmod_mul {R : Type} [CommRing R] {m : Nat} (hm : 0 < m) {γ : R}
    (hγ : γ ^ m = 1) (t s : ZMod m) :
    γ ^ (t * s).val = γ ^ (t.val * s.val) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [ZMod.val_mul, pow_mod_eq_of_pow_eq_one hγ]

/-- **Matching-Vector LDC Encoding (`mvEncode`):**
Encodes message `x : Fin k → R` as the function `(Fin D → ZMod m) → R` mapping
`z ↦ ∑_{j : Fin k} x j * γ^{⟨u_j, z⟩}`. -/
def mvEncode {R : Type} [CommRing R] {m D k : Nat} {S : Finset (ZMod m)}
    (MV : MVFamily m D k S) (γ : R) (x : Fin k → R) (z : Fin D → ZMod m) : R :=
  ∑ j : Fin k, x j * γ ^ (zmodDot (MV.u j) z).val

/-- **Matching-Vector `q`-Query Local Decoder (`mvDecodeAt`):**
Recovers message coordinate `x i` from an oracle `y : (Fin D → ZMod m) → R` at random shift `z`
by querying ONLY the `q = P.support.card` points `z + t • v_i` (`t ∈ P.support`). -/
def mvDecodeAt {R : Type} [CommRing R] {m D k : Nat} {S : Finset (ZMod m)}
    (MV : MVFamily m D k S) {γ : R} (P : SDecodingPoly R m γ S)
    (y : (Fin D → ZMod m) → R) (i : Fin k) (z : Fin D → ZMod m) : R :=
  P.eval0Inv * γ ^ (m - (zmodDot (MV.u i) z).val) *
    ∑ t ∈ P.support, P.coeff t * y (fun a => z a + t * MV.v i a)

/-- **Exact `q`-Query Local Decodability (`mv_ldc_decode_exact`):**
For every message `x : Fin k → R`, coordinate `i : Fin k`, and random shift `z : Fin D → ZMod m`,
`mvDecodeAt MV P (mvEncode MV γ x) i z = x i`, using exactly `P.support.card` queries. -/
theorem mv_ldc_decode_exact {R : Type} [CommRing R] {m D k : Nat} {S : Finset (ZMod m)}
    (MV : MVFamily m D k S) {γ : R} (P : SDecodingPoly R m γ S)
    (x : Fin k → R) (i : Fin k) (z : Fin D → ZMod m) :
    mvDecodeAt MV P (mvEncode MV γ x) i z = x i := by
  have : NeZero m := ⟨Nat.ne_of_gt P.m_pos⟩
  dsimp only [mvDecodeAt, mvEncode]
  have hsum :
      ∑ t ∈ P.support, P.coeff t *
        ∑ j : Fin k, x j * γ ^ (zmodDot (MV.u j) (fun a => z a + t * MV.v i a)).val =
      ∑ j : Fin k, x j * γ ^ (zmodDot (MV.u j) z).val *
        P.evalAt (zmodDot (MV.u j) (MV.v i)) := by
    have hinner :
        ∀ t ∈ P.support,
          P.coeff t *
            ∑ j : Fin k, x j * γ ^ (zmodDot (MV.u j) (fun a => z a + t * MV.v i a)).val =
          ∑ j : Fin k, (x j * γ ^ (zmodDot (MV.u j) z).val) *
            (P.coeff t * γ ^ (t.val * (zmodDot (MV.u j) (MV.v i)).val)) := by
      intro t _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zmodDot_add_smul, pow_zmod_add P.m_pos P.gamma_pow_m,
        pow_zmod_mul P.m_pos P.gamma_pow_m]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    rfl
  rw [hsum]
  have hcollapse :
      ∑ j : Fin k, x j * γ ^ (zmodDot (MV.u j) z).val *
        P.evalAt (zmodDot (MV.u j) (MV.v i)) =
      x i * γ ^ (zmodDot (MV.u i) z).val * P.evalAt 0 := by
    have hterm :
        ∀ j : Fin k,
          x j * γ ^ (zmodDot (MV.u j) z).val * P.evalAt (zmodDot (MV.u j) (MV.v i)) =
            if j = i then x i * γ ^ (zmodDot (MV.u i) z).val * P.evalAt 0 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, MV.diag_zero]
      · simp only [hji, ↓reduceIte]
        have hzero : P.evalAt (zmodDot (MV.u j) (MV.v i)) = 0 :=
          P.eval_vanish _ (MV.off_diag_mem j i hji)
        rw [hzero, mul_zero]
    simp_rw [hterm]
    simp
  rw [hcollapse, P.evalAt_zero]
  have hlt : (zmodDot (MV.u i) z).val ≤ m := Nat.le_of_lt (ZMod.val_lt _)
  have hinv_gamma : γ ^ (m - (zmodDot (MV.u i) z).val) * γ ^ (zmodDot (MV.u i) z).val = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hlt, P.gamma_pow_m]
  calc P.eval0Inv * γ ^ (m - (zmodDot (MV.u i) z).val) *
        (x i * γ ^ (zmodDot (MV.u i) z).val * ∑ t ∈ P.support, P.coeff t)
      = x i * (P.eval0Inv * ∑ t ∈ P.support, P.coeff t) *
          (γ ^ (m - (zmodDot (MV.u i) z).val) * γ ^ (zmodDot (MV.u i) z).val) := by ring
    _ = x i * 1 * 1 := by rw [P.eval0_unit, hinv_gamma]
    _ = x i := by ring

/-- Each query shift `z ↦ z + t • v_i` is a bijection on `(Fin D → ZMod m)` (uniform marginal
smoothness). -/
theorem mv_query_shift_bijective {m D : Nat} (v : Fin D → ZMod m) (t : ZMod m) :
    Function.Bijective (fun z : Fin D → ZMod m => fun a => z a + t * v a) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z a => z a - t * v a, ?_, ?_⟩
  · intro z; funext a; ring
  · intro z; funext a; ring

/-- **Adversarial Corruption Resilience (`mv_ldc_error_resilience`):**
If a received word `y` differs from `mvEncode MV γ x` on a corrupted set `B` of coordinates,
then at most `P.support.card * B.card` random shifts `z : Fin D → ZMod m` can fail to decode
`x i` exactly (so `|B| < δ m^D` implies failure probability `< q δ`). -/
theorem mv_ldc_error_resilience {R : Type} [CommRing R] [DecidableEq R]
    {m D k : Nat} {S : Finset (ZMod m)} (hm : 0 < m)
    (MV : MVFamily m D k S) {γ : R} (P : SDecodingPoly R m γ S)
    (x : Fin k → R) (y : (Fin D → ZMod m) → R) (i : Fin k) :
    haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    (Finset.univ.filter fun z : Fin D → ZMod m => mvDecodeAt MV P y i z ≠ x i).card ≤
      P.support.card *
        (Finset.univ.filter fun w : Fin D → ZMod m => y w ≠ mvEncode MV γ x w).card := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let Bad := Finset.univ.filter fun w : Fin D → ZMod m => y w ≠ mvEncode MV γ x w
  let Fail := Finset.univ.filter fun z : Fin D → ZMod m => mvDecodeAt MV P y i z ≠ x i
  have hsub :
      Fail ⊆ P.support.biUnion (fun t =>
        Bad.image fun w => fun a => w a - t * MV.v i a) := by
    intro z hz
    have hneq : mvDecodeAt MV P y i z ≠ x i := (Finset.mem_filter.mp hz).2
    have hex : ∃ t ∈ P.support,
        y (fun a => z a + t * MV.v i a) ≠ mvEncode MV γ x (fun a => z a + t * MV.v i a) := by
      by_contra hall
      push Not at hall
      have heq : mvDecodeAt MV P y i z = mvDecodeAt MV P (mvEncode MV γ x) i z := by
        dsimp only [mvDecodeAt]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hall t ht]
      rw [mv_ldc_decode_exact] at heq
      exact hneq heq
    obtain ⟨t, ht, hbad⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr
      ⟨fun a => z a + t * MV.v i a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩, ?_⟩⟩
    funext a
    ring
  calc Fail.card
      ≤ (P.support.biUnion fun t =>
          Bad.image fun w => fun a => w a - t * MV.v i a).card := Finset.card_le_card hsub
    _ ≤ ∑ t ∈ P.support, (Bad.image fun w => fun a => w a - t * MV.v i a).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ P.support, Bad.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = P.support.card * Bad.card := by simp

/-! ## Section 2: `BBR94` `ZMod 6` Superpolynomial MV Family & `4`-Query `𝔽_7` LDC -/

/-- Canonical `ZMod 6` off-diagonal Matching-Vector target set `S₆ = {1, 3, 4}`. -/
def canonicalS6 : Finset (ZMod 6) :=
  {(1 : ZMod 6), (3 : ZMod 6), (4 : ZMod 6)}

/-- Every element of `ZMod 6` whose projections mod `2` and mod `3` lie in `{0, 1}` belongs to
`{0} ∪ S₆`. -/
theorem zmod6_mem_zero_or_S6_of_crt_binary (z : ZMod 6)
    (h2 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) z = 0 ∨
          ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) z = 1)
    (h3 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) z = 0 ∨
          ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) z = 1) :
    z = 0 ∨ z ∈ canonicalS6 := by
  have _ := h2
  have hzlt : z.val < 6 := ZMod.val_lt z
  have hmod2 : z.val % 2 = 0 ∨ z.val % 2 = 1 := by omega
  have hmod3 : z.val % 3 = 0 ∨ z.val % 3 = 1 := by
    have hc : ((z.val : Nat) : ZMod 3) = ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) z := by
      rw [← map_natCast (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)), ZMod.natCast_zmod_val]
    rcases h3 with h0 | h1
    · rw [h0] at hc
      left; exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff z.val 3).mp hc)
    · rw [h1] at hc
      right
      have hval := congrArg ZMod.val hc
      have h3' : (1 : ZMod 3).val = 1 := by decide
      rw [ZMod.val_natCast, h3'] at hval
      exact hval
  have hcases : z.val = 0 ∨ z.val = 1 ∨ z.val = 3 ∨ z.val = 4 := by omega
  rcases hcases with hv | hv | hv | hv
  · left; rw [← ZMod.natCast_zmod_val z, hv]; rfl
  · right; rw [← ZMod.natCast_zmod_val z, hv]; decide
  · right; rw [← ZMod.natCast_zmod_val z, hv]; decide
  · right; rw [← ZMod.natCast_zmod_val z, hv]; decide

/-- **Direct `BBR94Mod6DegreeUpperBound` Wire-Up (`bbr94Mod6Poly_evalBool_mem_S6`):**
For every `n : Nat` and every nonzero Boolean vector `x : Fin n → Bool`, the BBR94 mod-`6` weak
representing polynomial `bbr94Mod6Poly n` (of degree `≤ 3 √n`) evaluates strictly inside
`canonicalS6 = {1, 3, 4}`, and evaluates to `0` on `fun _ => false`. -/
theorem bbr94Mod6Poly_evalBool_mem_S6 (n : Nat) (x : Fin n → Bool) :
    ((bbr94Mod6Poly n).evalBool (fun _ => false) = 0) ∧
    (x ≠ (fun _ => false) → (bbr94Mod6Poly n).evalBool x ∈ canonicalS6) := by
  have hweak := (bbr94_weakRep_or_mod6_sqrt_deg n).1
  have hzero : (bbr94Mod6Poly n).evalBool (fun _ => false) = 0 :=
    (hweak (fun _ => false)).mpr ((orFin_eq_false_iff _).mpr fun _ => rfl)
  refine ⟨hzero, fun hne => ?_⟩
  cases n with
  | zero => exact absurd (funext fun i => Fin.elim0 i) hne
  | succ n' =>
      let m := n' + 1
      have hm0 : m ≠ 0 := Nat.succ_ne_zero n'
      have hvec2 : (fun i => ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
          (MultilinearPoly.boolVecToRing (R := ZMod 6) x i)) =
          MultilinearPoly.boolVecToRing (R := ZMod 2) x := by
        funext i; dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
        cases x i <;> simp [map_zero, map_one]
      have hvec3 : (fun i => ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
          (MultilinearPoly.boolVecToRing (R := ZMod 6) x i)) =
          MultilinearPoly.boolVecToRing (R := ZMod 3) x := by
        funext i; dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
        cases x i <;> simp [map_zero, map_one]
      have hc2 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) ((bbr94Mod6Poly m).evalBool x) = 0 ∨
          ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) ((bbr94Mod6Poly m).evalBool x) = 1 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have heq : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) ((bbr94Mod6Poly m).evalBool x) =
            (primePowNonDivPoly 2 (Nat.log 2 (Nat.sqrt m) + 1) m).evalBool x := by
          dsimp only [ZModMLPoly.evalBool, bbr94Mod6Poly]
          simp only [hm0, ↓reduceIte, MultilinearPoly.eval_add, MultilinearPoly.eval_smul,
            map_add, map_mul]
          have h32 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (3 : ZMod 6) = 1 := by
            change ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) ((3 : Nat) : ZMod 6) = 1
            rw [map_natCast, Nat.cast_ofNat]; rfl
          have h42 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (4 : ZMod 6) = 0 := by
            change ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) ((4 : Nat) : ZMod 6) = 0
            rw [map_natCast, Nat.cast_ofNat]; rfl
          rw [h32, h42, one_mul, zero_mul, add_zero]
          have hmap := MultilinearPoly.eval_mapRingHom (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2))
            (liftZModPoly 2 6 m (primePowNonDivPoly 2 (Nat.log 2 (Nat.sqrt m) + 1) m))
            (MultilinearPoly.boolVecToRing x)
          rw [mapRingHom_castHom_liftZModPoly (by decide : 0 < 2) (by decide : 2 ∣ 6), hvec2] at hmap
          exact hmap.symm
        rw [heq, primePowNonDivPoly_evalBool]
        split_ifs <;> simp
      have hc3 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) ((bbr94Mod6Poly m).evalBool x) = 0 ∨
          ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) ((bbr94Mod6Poly m).evalBool x) = 1 := by
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have heq : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) ((bbr94Mod6Poly m).evalBool x) =
            (primePowNonDivPoly 3 (Nat.log 3 (Nat.sqrt m) + 1) m).evalBool x := by
          dsimp only [ZModMLPoly.evalBool, bbr94Mod6Poly]
          simp only [hm0, ↓reduceIte, MultilinearPoly.eval_add, MultilinearPoly.eval_smul,
            map_add, map_mul]
          have h33 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (3 : ZMod 6) = 0 := by
            change ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) ((3 : Nat) : ZMod 6) = 0
            rw [map_natCast, Nat.cast_ofNat]; rfl
          have h43 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (4 : ZMod 6) = 1 := by
            change ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) ((4 : Nat) : ZMod 6) = 1
            rw [map_natCast, Nat.cast_ofNat]; rfl
          rw [h33, h43, zero_mul, one_mul, zero_add]
          have hmap := MultilinearPoly.eval_mapRingHom (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3))
            (liftZModPoly 3 6 m (primePowNonDivPoly 3 (Nat.log 3 (Nat.sqrt m) + 1) m))
            (MultilinearPoly.boolVecToRing x)
          rw [mapRingHom_castHom_liftZModPoly (by decide : 0 < 3) (by decide : 3 ∣ 6), hvec3] at hmap
          exact hmap.symm
        rw [heq, primePowNonDivPoly_evalBool]
        split_ifs <;> simp
      rcases zmod6_mem_zero_or_S6_of_crt_binary ((bbr94Mod6Poly m).evalBool x) hc2 hc3 with h0 | hmem
      · exact absurd (funext ((orFin_eq_false_iff x).mp ((hweak x).mp h0))) hne
      · exact hmem

/-- Dual-rail left Boolean encoding `u₀(x) ∈ {0, 1}^{2h}`: `2i ↦ x i`, `2i + 1 ↦ !x i`. -/
def dualRailU {h : Nat} (x : Fin h → Bool) (k : Fin (2 * h)) : Bool :=
  if k.val % 2 = 0 then x ⟨k.val / 2, by omega⟩ else !x ⟨k.val / 2, by omega⟩

/-- Dual-rail right Boolean encoding `v₀(y) ∈ {0, 1}^{2h}`: `2i ↦ !y i`, `2i + 1 ↦ y i`. -/
def dualRailV {h : Nat} (y : Fin h → Bool) (k : Fin (2 * h)) : Bool :=
  if k.val % 2 = 0 then !y ⟨k.val / 2, by omega⟩ else y ⟨k.val / 2, by omega⟩

/-- Coordinatewise conjunction of `dualRailU x` and `dualRailV y` vanishes identically iff `x = y`. -/
theorem dualRail_and_eq_false_iff {h : Nat} (x y : Fin h → Bool) :
    (fun k : Fin (2 * h) => dualRailU x k && dualRailV y k) = (fun _ => false) ↔ x = y := by
  constructor
  · intro heq
    funext i
    have h0 := congrFun heq ⟨2 * i.val, by omega⟩
    have h1 := congrFun heq ⟨2 * i.val + 1, by omega⟩
    have hd0 : (2 * i.val) % 2 = 0 := by omega
    have hd1 : (2 * i.val + 1) % 2 = 1 := by omega
    have hq0 : (2 * i.val) / 2 = i.val := by omega
    have hq1 : (2 * i.val + 1) / 2 = i.val := by omega
    dsimp only [dualRailU, dualRailV] at h0 h1
    simp only [hd0, hd1, ↓reduceIte, Nat.one_ne_zero] at h0 h1
    have hi0 : (⟨(2 * i.val) / 2, by omega⟩ : Fin h) = i := Fin.ext hq0
    have hi1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin h) = i := Fin.ext hq1
    rw [hi0] at h0; rw [hi1] at h1
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at h0 h1 ⊢
  · rintro rfl
    funext k
    dsimp only [dualRailU, dualRailV]
    split_ifs <;> cases x ⟨k.val / 2, by omega⟩ <;> rfl

/-- Finite set of all subsets `T ⊆ Fin n` of cardinality `≤ d` (ambient monomial index set). -/
def lowDegSubsets (n d : Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun T : Finset (Fin n) => T.card ≤ d

/-- Cardinality of `lowDegSubsets n d` is at most `(n + 1) ^ d`. -/
theorem lowDegSubsets_card_le (n d : Nat) : (lowDegSubsets n d).card ≤ (n + 1) ^ d := by
  let f : (Fin d → Option (Fin n)) → Finset (Fin n) := fun seq =>
    Finset.univ.biUnion fun j : Fin d =>
      match seq j with
      | none => ∅
      | some a => {a}
  have hsurj : lowDegSubsets n d ⊆ Finset.univ.image f := by
    intro T hT
    have hcard : T.card ≤ d := (Finset.mem_filter.mp hT).2
    let l : List (Fin n) := T.toList
    have hlen : l.length = T.card := Finset.length_toList T
    let seq : Fin d → Option (Fin n) := fun j =>
      if hj : j.val < l.length then some (l[j.val]'hj) else none
    refine Finset.mem_image.mpr ⟨seq, Finset.mem_univ _, ?_⟩
    ext a
    simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      dsimp only [seq] at hj
      split_ifs at hj with hlt
      · have ha : a = l[j.val]'hlt := Finset.mem_singleton.mp hj
        rw [ha]
        exact Finset.mem_toList.mp (List.getElem_mem hlt)
      · exact absurd hj (Finset.notMem_empty a)
    · intro ha
      have hmem : a ∈ l := Finset.mem_toList.mpr ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      refine ⟨⟨idx, by omega⟩, ?_⟩
      simp [seq, hidx]
  calc (lowDegSubsets n d).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset (Fin d → Option (Fin n))).card := Finset.card_image_le
    _ = (n + 1) ^ d := by simp [Fintype.card_option]

/-- **General Grolmusz–BBR94 Construction (`mvFamilyOfWeakPoly`):**
Any multilinear polynomial `P : ZModMLPoly m (2 * h)` of degree `≤ d` vanishing at `0` and
taking values in `S` (`0 ∉ S`) on all nonzero Boolean inputs yields an explicit
`MVFamily m (lowDegSubsets (2 * h) d).card (2 ^ h) S`. -/
noncomputable def mvFamilyOfWeakPoly {m h d : Nat} {S : Finset (ZMod m)}
    (P : ZModMLPoly m (2 * h)) (hdeg : P.degLe d) (h0not : (0 : ZMod m) ∉ S)
    (hzero : P.evalBool (fun _ => false) = 0)
    (hmem : ∀ z : Fin (2 * h) → Bool, z ≠ (fun _ => false) → P.evalBool z ∈ S) :
    MVFamily m (lowDegSubsets (2 * h) d).card (2 ^ h) S :=
  let eMsg : Fin (2 ^ h) ≃ (Fin h → Bool) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let eDim : Fin (lowDegSubsets (2 * h) d).card ≃ lowDegSubsets (2 * h) d :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (lowDegSubsets (2 * h) d))).symm
  let uFn : Fin (2 ^ h) → Fin (lowDegSubsets (2 * h) d).card → ZMod m := fun i a =>
    P (eDim a).1 * ∏ k ∈ (eDim a).1, MultilinearPoly.boolToRing (R := ZMod m) (dualRailU (eMsg i) k)
  let vFn : Fin (2 ^ h) → Fin (lowDegSubsets (2 * h) d).card → ZMod m := fun j a =>
    ∏ k ∈ (eDim a).1, MultilinearPoly.boolToRing (R := ZMod m) (dualRailV (eMsg j) k)
  have hdot : ∀ i j : Fin (2 ^ h),
      zmodDot (uFn i) (vFn j) =
        P.evalBool (fun k => dualRailU (eMsg i) k && dualRailV (eMsg j) k) := by
    intro i j
    dsimp only [zmodDot, uFn, vFn, ZModMLPoly.evalBool, MultilinearPoly.eval,
      MultilinearPoly.boolVecToRing]
    have hrew :
        ∑ a : Fin (lowDegSubsets (2 * h) d).card,
          (P (eDim a).1 * ∏ k ∈ (eDim a).1, MultilinearPoly.boolToRing (R := ZMod m) (dualRailU (eMsg i) k)) *
          (∏ k ∈ (eDim a).1, MultilinearPoly.boolToRing (R := ZMod m) (dualRailV (eMsg j) k)) =
        ∑ T ∈ lowDegSubsets (2 * h) d,
          P T * ∏ k ∈ T, MultilinearPoly.boolToRing (R := ZMod m) (dualRailU (eMsg i) k && dualRailV (eMsg j) k) := by
      have h1 := Fintype.sum_equiv eDim
        (fun a : Fin (lowDegSubsets (2 * h) d).card =>
          (P (eDim a).1 * ∏ k ∈ (eDim a).1, MultilinearPoly.boolToRing (R := ZMod m) (dualRailU (eMsg i) k)) *
          (∏ k ∈ (eDim a).1, MultilinearPoly.boolToRing (R := ZMod m) (dualRailV (eMsg j) k)))
        (fun T : lowDegSubsets (2 * h) d =>
          P T.1 * ∏ k ∈ T.1, MultilinearPoly.boolToRing (R := ZMod m) (dualRailU (eMsg i) k && dualRailV (eMsg j) k))
        (fun a => by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun k _ => ?_
          cases dualRailU (eMsg i) k <;> cases dualRailV (eMsg j) k <;> simp [MultilinearPoly.boolToRing])
      rw [h1]
      exact Finset.sum_coe_sort (lowDegSubsets (2 * h) d)
        (fun T => P T * ∏ k ∈ T,
          MultilinearPoly.boolToRing (R := ZMod m) (dualRailU (eMsg i) k && dualRailV (eMsg j) k))
    rw [hrew]
    refine (Finset.sum_subset (Finset.subset_univ _) fun T _ hTnot => ?_)
    have hgt : d < T.card := by
      by_contra hle
      exact hTnot (Finset.mem_filter.mpr ⟨Finset.mem_univ T, Nat.le_of_not_gt hle⟩)
    rw [hdeg T hgt, zero_mul]
  { u := uFn
    v := vFn
    zero_not_mem := h0not
    diag_zero := fun i => by
      rw [hdot i i, (dualRail_and_eq_false_iff (eMsg i) (eMsg i)).mpr rfl, hzero]
    off_diag_mem := fun i j hij => by
      rw [hdot i j]
      refine hmem _ fun heq => hij (eMsg.injective ((dualRail_and_eq_false_iff _ _).mp heq)) }

/-- Ambient dimension of the BBR94 `ZMod 6` Matching-Vector family for `2^h` vectors. -/
def mvDimMod6 (h : Nat) : Nat :=
  (lowDegSubsets (2 * h) (3 * Nat.sqrt (2 * h))).card

/-- Subexponential ambient dimension upper bound `mvDimMod6 h ≤ (2 h + 1) ^ (3 √(2 h))`. -/
theorem mvDimMod6_le (h : Nat) : mvDimMod6 h ≤ (2 * h + 1) ^ (3 * Nat.sqrt (2 * h)) :=
  lowDegSubsets_card_le (2 * h) (3 * Nat.sqrt (2 * h))

/-- **Explicit `ZMod 6` Superpolynomial MV Family (`bbr94Mod6MVFamily`):**
Directly constructed from `PNP.BBR94Mod6DegreeUpperBound.bbr94Mod6Poly (2 * h)`. -/
noncomputable def bbr94Mod6MVFamily (h : Nat) : MVFamily 6 (mvDimMod6 h) (2 ^ h) canonicalS6 :=
  mvFamilyOfWeakPoly
    (bbr94Mod6Poly (2 * h))
    ((bbr94Mod6Poly (2 * h)).degLe_of_degree_le (bbr94_weakRep_or_mod6_sqrt_deg (2 * h)).2)
    (by decide)
    (bbr94Mod6Poly_evalBool_mem_S6 (2 * h) (fun _ => false)).1
    (fun z hz => (bbr94Mod6Poly_evalBool_mem_S6 (2 * h) z).2 hz)

/-- Explicit `4`-sparse `S₆`-decoding polynomial `P₆(X) = 5 + 5 X + X^2 + X^3` over `𝔽_7`
(`γ = 3`), whose evaluation vector across `s ∈ ZMod 6` is `[5, 0, 6, 0, 0, 5]`. -/
def f7DecodePoly6 : SDecodingPoly (ZMod 7) 6 (3 : ZMod 7) canonicalS6 where
  m_pos := by decide
  gamma_pow_m := by decide
  support := {(0 : ZMod 6), (1 : ZMod 6), (2 : ZMod 6), (3 : ZMod 6)}
  coeff := fun t =>
    if t = 0 then 5 else if t = 1 then 5 else if t = 2 then 1 else if t = 3 then 1 else 0
  eval0Inv := (3 : ZMod 7)
  eval0_unit := by decide
  eval_vanish := by decide

/-- Concrete `decide`-verified evaluation table `[5, 0, 6, 0, 0, 5]` and sparsity `4` of
`f7DecodePoly6` over `𝔽_7`. -/
theorem witness_zmod6_f7_eval_table :
    f7DecodePoly6.support.card = 4 ∧
    (List.finRange 6).map (fun s : Fin 6 => f7DecodePoly6.evalAt (s.val : ZMod 6)) =
      [(5 : ZMod 7), 0, 6, 0, 0, 5] ∧
    (∀ s ∈ canonicalS6, f7DecodePoly6.evalAt s = 0) := by
  decide

/-- **`ZMod 6` `4`-Query Subexponential MV-LDC Over `𝔽_7` (`zmod6_4query_mv_ldc_exact`):**
Combining `bbr94Mod6MVFamily h` with `f7DecodePoly6` yields a `4`-query linear LDC over `𝔽_7`
encoding `k = 2^h` symbols into `6^{mvDimMod6 h}` symbols (`mvDimMod6 h ≤ (2 h + 1)^{3 √(2 h)}`). -/
theorem zmod6_4query_mv_ldc_exact (h : Nat) (x : Fin (2 ^ h) → ZMod 7)
    (i : Fin (2 ^ h)) (z : Fin (mvDimMod6 h) → ZMod 6) :
    f7DecodePoly6.support.card = 4 ∧
    mvDimMod6 h ≤ (2 * h + 1) ^ (3 * Nat.sqrt (2 * h)) ∧
    mvDecodeAt (bbr94Mod6MVFamily h) f7DecodePoly6
      (mvEncode (bbr94Mod6MVFamily h) (3 : ZMod 7) x) i z = x i :=
  ⟨by decide, mvDimMod6_le h,
   mv_ldc_decode_exact (bbr94Mod6MVFamily h) f7DecodePoly6 x i z⟩

/-! ## Section 3: Efremenko (`2009`/`2012`) `m = 511 = 7 · 73` `3`-Query LDC Over `𝔽_{512}` -/

/-- Primitive polynomial `X^9 + X^4 + 1` over `ZMod 2` defining `𝔽_{512}`. -/
noncomputable def gf512ModPoly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 9 + Polynomial.X ^ 4 + 1

/-- Commutative quotient ring `𝔽_{512} = (ZMod 2)[X] / (X^9 + X^4 + 1)`. -/
abbrev GF512 := AdjoinRoot gf512ModPoly

/-- Primitive `511`-th root of unity `α = X mod (X^9 + X^4 + 1)` in `GF512`. -/
noncomputable def gf512Alpha : GF512 :=
  AdjoinRoot.root gf512ModPoly

/-- Convert the lowest `k` bits of `mask : Nat` into a polynomial over `ZMod 2`. -/
noncomputable def polyOfBits : Nat → Nat → Polynomial (ZMod 2)
  | 0, _ => 0
  | k + 1, mask =>
      (if mask % 2 = 1 then (1 : Polynomial (ZMod 2)) else 0) +
        Polynomial.X * polyOfBits k (mask / 2)

/-- Bitwise XOR distributes over division by `2`. -/
theorem nat_xor_div_two (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_div_two, Nat.testBit_xor]

/-- Bitwise XOR corresponds to addition in `(ZMod 2)[X]` under `polyOfBits`. -/
theorem polyOfBits_xor : ∀ k a b : Nat,
    polyOfBits k (a ^^^ b) = polyOfBits k a + polyOfBits k b
  | 0, _, _ => by simp [polyOfBits]
  | k + 1, a, b => by
      dsimp only [polyOfBits]
      rw [nat_xor_div_two, polyOfBits_xor k (a / 2) (b / 2)]
      have hbit :
          (if (a ^^^ b) % 2 = 1 then (1 : Polynomial (ZMod 2)) else 0) =
            (if a % 2 = 1 then (1 : Polynomial (ZMod 2)) else 0) +
            (if b % 2 = 1 then (1 : Polynomial (ZMod 2)) else 0) := by
        have htb := Nat.testBit_xor a b 0
        simp only [Nat.testBit_zero] at htb
        have htwo : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
          rw [← Polynomial.C_1, ← map_add]
          have : (1 : ZMod 2) + 1 = 0 := by decide
          rw [this, map_zero]
        have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
        · have hab : (a ^^^ b) % 2 = 0 := by
            have hfalse : decide ((a ^^^ b) % 2 = 1) = false := by
              rw [htb, ha0, hb0]; decide
            have hne : (a ^^^ b) % 2 ≠ 1 := of_decide_eq_false hfalse
            omega
          simp [ha0, hb0, hab]
        · have hab : (a ^^^ b) % 2 = 1 := by
            have htrue : decide ((a ^^^ b) % 2 = 1) = true := by
              rw [htb, ha0, hb1]; decide
            exact of_decide_eq_true htrue
          simp [ha0, hb1, hab]
        · have hab : (a ^^^ b) % 2 = 1 := by
            have htrue : decide ((a ^^^ b) % 2 = 1) = true := by
              rw [htb, ha1, hb0]; decide
            exact of_decide_eq_true htrue
          simp [ha1, hb0, hab]
        · have hab : (a ^^^ b) % 2 = 0 := by
            have hfalse : decide ((a ^^^ b) % 2 = 1) = false := by
              rw [htb, ha1, hb1]; decide
            have hne : (a ^^^ b) % 2 ≠ 1 := of_decide_eq_false hfalse
            omega
          simp [ha1, hb1, hab, htwo]
      rw [hbit]
      ring

/-- Single multiplication-by-`X` reduction step modulo `529 = 0b1000010001` (`X^9 + X^4 + 1`). -/
def gf512MulX (a : Nat) : Nat :=
  let s := a * 2
  if 512 ≤ s then s ^^^ 529 else s

/-- `gf512MulX` preserves the `< 512` canonical bitmask invariant. -/
theorem gf512MulX_lt (a : Nat) (ha : a < 512) : gf512MulX a < 512 := by
  dsimp only [gf512MulX]
  split_ifs with h
  · let r := a * 2 - 512
    have hr : r < 512 := by omega
    have heq : (a * 2) ^^^ 529 = r ^^^ 17 := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_xor, Nat.testBit_xor]
      by_cases hi9 : i < 9
      · have h1 : Nat.testBit (a * 2) i = Nat.testBit r i := by
          have ha2 : a * 2 = r + 512 := by omega
          rw [ha2, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hdvd : 2 ^ i ∣ 512 := by
            have : 512 = 2 ^ 9 := by decide
            rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hdvd
          have hqeven : q % 2 = 0 := by
            have h2i : 2 ^ (i + 1) ∣ 512 := by
              have h512 : 512 = 2 ^ 9 := by decide
              rw [h512]; exact Nat.pow_dvd_pow 2 (by omega)
            obtain ⟨q', hq'⟩ := h2i
            have : 2 ^ i * q = 2 ^ i * (2 * q') := by
              rw [← hq, hq', pow_succ, mul_assoc]
            have hqq : q = 2 * q' := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) this
            omega
          rw [hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
          have : (r / 2 ^ i + q) % 2 = (r / 2 ^ i) % 2 := by omega
          simp [this]
        have h2 : Nat.testBit 529 i = Nat.testBit 17 i := by
          interval_cases i <;> decide
        rw [h1, h2]
      · by_cases hi : i = 9
        · subst hi
          have h1 : Nat.testBit (a * 2) 9 = true := by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : a * 2 / 2 ^ 9 = 1 := by omega
            rw [this]; decide
          have h2 : Nat.testBit 529 9 = true := by decide
          have h3 : Nat.testBit r 9 = false := by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : r / 2 ^ 9 = 0 := Nat.div_eq_of_lt (by omega)
            rw [this]; decide
          have h4 : Nat.testBit 17 9 = false := by decide
          rw [h1, h2, h3, h4]; decide
        · have hi10 : 10 ≤ i := by omega
          have hpow : 1024 ≤ 2 ^ i := le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) hi10)
          have hzero : ∀ x : Nat, x < 1024 → Nat.testBit x i = false := fun x hx => by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : x < 2 ^ i)]
            decide
          rw [hzero (a * 2) (by omega), hzero 529 (by decide), hzero r (by omega), hzero 17 (by decide)]
    rw [heq]
    exact Nat.xor_lt_two_pow (n := 9) hr (by decide)
  · omega

/-- Computable `GF(512)` carryless multiplication loop (`k` bits of `b`). -/
def gf512MulLoop : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
      let head := if b % 2 = 1 then a else 0
      head ^^^ gf512MulLoop k (gf512MulX a) (b / 2)

/-- Computable `GF(512)` multiplication on `9`-bit masks (`0 .. 511`). -/
def gf512MulNat (a b : Nat) : Nat :=
  gf512MulLoop 9 a b

/-- Structurally recursive binary exponentiation loop (`k` bits of exponent `e`) in `GF(512)`. -/
def gf512PowLoop : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | k + 1, a, e =>
      let sq := gf512PowLoop k (gf512MulNat a a) (e / 2)
      if e % 2 = 1 then gf512MulNat a sq else sq

/-- Computable `GF(512)` exponentiation on `9`-bit masks (`e < 512`, depth `9`). -/
def gf512PowNat (a e : Nat) : Nat :=
  gf512PowLoop 9 a e

/-- Canonical `m = 511 = 7 · 73` Matching-Vector target set `S_{511} = {1, 147, 365}`. -/
def canonicalS511 : Finset (ZMod 511) :=
  {(1 : ZMod 511), (147 : ZMod 511), (365 : ZMod 511)}

/-- Every element of `ZMod 511` whose projections mod `7` and mod `73` lie in `{0, 1}` belongs to
`{0} ∪ S_{511}`. -/
theorem zmod511_mem_zero_or_S511_of_crt_binary (z : ZMod 511)
    (h7 : ZMod.castHom (by decide : 7 ∣ 511) (ZMod 7) z = 0 ∨
          ZMod.castHom (by decide : 7 ∣ 511) (ZMod 7) z = 1)
    (h73 : ZMod.castHom (by decide : 73 ∣ 511) (ZMod 73) z = 0 ∨
           ZMod.castHom (by decide : 73 ∣ 511) (ZMod 73) z = 1) :
    z = 0 ∨ z ∈ canonicalS511 := by
  have hzlt : z.val < 511 := ZMod.val_lt z
  have hmod7 : z.val % 7 = 0 ∨ z.val % 7 = 1 := by
    have hc : ((z.val : Nat) : ZMod 7) = ZMod.castHom (by decide : 7 ∣ 511) (ZMod 7) z := by
      rw [← map_natCast (ZMod.castHom (by decide : 7 ∣ 511) (ZMod 7)), ZMod.natCast_zmod_val]
    rcases h7 with h0 | h1
    · rw [h0] at hc
      left; exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff z.val 7).mp hc)
    · rw [h1] at hc
      right
      have hval := congrArg ZMod.val hc
      have h7 : (1 : ZMod 7).val = 1 := by decide
      rw [ZMod.val_natCast, h7] at hval
      exact hval
  have hmod73 : z.val % 73 = 0 ∨ z.val % 73 = 1 := by
    have hc : ((z.val : Nat) : ZMod 73) = ZMod.castHom (by decide : 73 ∣ 511) (ZMod 73) z := by
      rw [← map_natCast (ZMod.castHom (by decide : 73 ∣ 511) (ZMod 73)), ZMod.natCast_zmod_val]
    rcases h73 with h0 | h1
    · rw [h0] at hc
      left; exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff z.val 73).mp hc)
    · rw [h1] at hc
      right
      have hval := congrArg ZMod.val hc
      have h73' : (1 : ZMod 73).val = 1 := by decide
      rw [ZMod.val_natCast, h73'] at hval
      exact hval
  have hcases : z.val = 0 ∨ z.val = 1 ∨ z.val = 147 ∨ z.val = 365 := by omega
  rcases hcases with hv | hv | hv | hv
  · left; rw [← ZMod.natCast_zmod_val z, hv]; rfl
  · right; rw [← ZMod.natCast_zmod_val z, hv]; decide
  · right; rw [← ZMod.natCast_zmod_val z, hv]; decide
  · right; rw [← ZMod.natCast_zmod_val z, hv]; decide

/-- `bbr94Mod511Poly n` wires `PNP.BBR94Mod6DegreeUpperBound.bbr94GeneralPoly` directly to the
two primes `[7, 73]` (`7 * 73 = 511`) with square-root exponents. -/
def bbr94Mod511Poly (n : Nat) : ZModMLPoly 511 n :=
  bbr94GeneralPoly [7, 73] (fun p => Nat.log p (Nat.sqrt n) + 1) n

/-- Degree bound and exact `S_{511}` evaluation property of `bbr94Mod511Poly`. -/
theorem bbr94Mod511Poly_spec (n : Nat) :
    (bbr94Mod511Poly n).degLe (73 * (Nat.sqrt n + 1)) ∧
    (bbr94Mod511Poly n).evalBool (fun _ => false) = 0 ∧
    (∀ x : Fin n → Bool, x ≠ (fun _ => false) → (bbr94Mod511Poly n).evalBool x ∈ canonicalS511) := by
  have hnd : ([7, 73] : List Nat).Nodup := by decide
  have hpr : ∀ p ∈ ([7, 73] : List Nat), p.Prime := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · decide
    · decide
  have hdeg : (bbr94Mod511Poly n).degLe (73 * (Nat.sqrt n + 1)) := by
    refine bbr94GeneralPoly_degLe [7, 73] (fun p => Nat.log p (Nat.sqrt n) + 1) n
      (73 * (Nat.sqrt n + 1)) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    by_cases hn0 : Nat.sqrt n = 0
    · rcases hp with rfl | rfl
      · simp [hn0]
      · simp [hn0]
    · rcases hp with rfl | rfl
      · have hle : 7 ^ Nat.log 7 (Nat.sqrt n) ≤ Nat.sqrt n := Nat.pow_log_le_self 7 hn0
        rw [Nat.pow_succ]; omega
      · have hle : 73 ^ Nat.log 73 (Nat.sqrt n) ≤ Nat.sqrt n := Nat.pow_log_le_self 73 hn0
        rw [Nat.pow_succ]; omega
  have hweak : WeakRepMod 511 n (orFin n) (bbr94Mod511Poly n) := by
    have hrad : n < (([7, 73] : List Nat).map fun p => p ^ (Nat.log p (Nat.sqrt n) + 1)).prod := by
      have h7 : Nat.sqrt n < 7 ^ (Nat.log 7 (Nat.sqrt n) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (Nat.sqrt n)
      have h73 : Nat.sqrt n < 73 ^ (Nat.log 73 (Nat.sqrt n) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (Nat.sqrt n)
      have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h1 : Nat.sqrt n + 1 ≤ 7 ^ (Nat.log 7 (Nat.sqrt n) + 1) := h7
      have h2 : Nat.sqrt n + 1 ≤ 73 ^ (Nat.log 73 (Nat.sqrt n) + 1) := h73
      exact lt_of_lt_of_le hsq (Nat.mul_le_mul h1 h2)
    exact bbr94GeneralPoly_weakRep (fun p => Nat.log p (Nat.sqrt n) + 1) n hnd hpr hrad
  refine ⟨hdeg, (hweak (fun _ => false)).mpr ((orFin_eq_false_iff _).mpr fun _ => rfl), fun x hne => ?_⟩
  have hc7 : ZMod.castHom (by decide : 7 ∣ 511) (ZMod 7) ((bbr94Mod511Poly n).evalBool x) = 0 ∨
      ZMod.castHom (by decide : 7 ∣ 511) (ZMod 7) ((bbr94Mod511Poly n).evalBool x) = 1 := by
    have hc := bbr94GeneralPoly_cast_evalBool (ps := [7, 73])
      (fun p => Nat.log p (Nat.sqrt n) + 1) n hnd hpr (q := 7) (by decide) x
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    change ZMod.castHom (by decide : 7 ∣ 511) (ZMod 7) ((bbr94Mod511Poly n).evalBool x) = _ at hc
    rw [hc, primePowNonDivPoly_evalBool]
    split_ifs <;> simp
  have hc73 : ZMod.castHom (by decide : 73 ∣ 511) (ZMod 73) ((bbr94Mod511Poly n).evalBool x) = 0 ∨
      ZMod.castHom (by decide : 73 ∣ 511) (ZMod 73) ((bbr94Mod511Poly n).evalBool x) = 1 := by
    have hc := bbr94GeneralPoly_cast_evalBool (ps := [7, 73])
      (fun p => Nat.log p (Nat.sqrt n) + 1) n hnd hpr (q := 73) (by decide) x
    have : Fact (Nat.Prime 73) := ⟨by decide⟩
    change ZMod.castHom (by decide : 73 ∣ 511) (ZMod 73) ((bbr94Mod511Poly n).evalBool x) = _ at hc
    rw [hc, primePowNonDivPoly_evalBool]
    split_ifs <;> simp
  rcases zmod511_mem_zero_or_S511_of_crt_binary ((bbr94Mod511Poly n).evalBool x) hc7 hc73 with h0 | hmem
  · exact absurd (funext ((orFin_eq_false_iff x).mp ((hweak x).mp h0))) hne
  · exact hmem

/-- Ambient dimension of the Efremenko `m = 511` Matching-Vector family for `2^h` vectors. -/
def mvDimMod511 (h : Nat) : Nat :=
  (lowDegSubsets (2 * h) (73 * (Nat.sqrt (2 * h) + 1))).card

/-- Subexponential ambient dimension upper bound `mvDimMod511 h ≤ (2 h + 1) ^ (73 (√(2 h) + 1))`. -/
theorem mvDimMod511_le (h : Nat) : mvDimMod511 h ≤ (2 * h + 1) ^ (73 * (Nat.sqrt (2 * h) + 1)) :=
  lowDegSubsets_card_le (2 * h) (73 * (Nat.sqrt (2 * h) + 1))

/-- **Efremenko `m = 511` Superpolynomial MV Family (`bbr94Mod511MVFamily`):**
Directly constructed from `bbr94GeneralPoly [7, 73]`. -/
noncomputable def bbr94Mod511MVFamily (h : Nat) : MVFamily 511 (mvDimMod511 h) (2 ^ h) canonicalS511 :=
  mvFamilyOfWeakPoly
    (bbr94Mod511Poly (2 * h))
    (bbr94Mod511Poly_spec (2 * h)).1
    (by decide)
    (bbr94Mod511Poly_spec (2 * h)).2.1
    (bbr94Mod511Poly_spec (2 * h)).2.2

/-- Map a `9`-bit integer mask `a` into `GF512 = AdjoinRoot (X^9 + X^4 + 1)`. -/
noncomputable def gf512OfMask (a : Nat) : GF512 :=
  AdjoinRoot.mk gf512ModPoly (polyOfBits 9 a)

/-- `polyOfBits k 0 = 0`. -/
theorem polyOfBits_zero : ∀ k : Nat, polyOfBits k 0 = 0
  | 0 => rfl
  | k + 1 => by simp [polyOfBits, polyOfBits_zero k]

/-- `polyOfBits (k + 1) (a * 2) = X * polyOfBits k a`. -/
theorem polyOfBits_mul_two (k a : Nat) :
    polyOfBits (k + 1) (a * 2) = Polynomial.X * polyOfBits k a := by
  have hm : (a * 2) % 2 = 0 := by omega
  have hd : (a * 2) / 2 = a := by omega
  simp [polyOfBits, hm, hd]

/-- `polyOfBits 9 a = polyOfBits 10 a` whenever `a < 512`. -/
theorem polyOfBits_nine_eq_ten (a : Nat) (ha : a < 512) :
    polyOfBits 9 a = polyOfBits 10 a := by
  have hzero : ∀ (k n : Nat), n < 2 ^ k → polyOfBits k n = polyOfBits (k + 1) n := by
    intro k
    induction k with
    | zero =>
        intro n hn
        have hn0 : n = 0 := by omega
        subst hn0; simp [polyOfBits]
    | succ k ih =>
        intro n hn
        have hlt : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
        conv_lhs => rw [polyOfBits]
        conv_rhs => rw [polyOfBits]
        rw [ih (n / 2) hlt]
  exact hzero 9 a ha

/-- `polyOfBits 10 529 = X^9 + X^4 + 1 = gf512ModPoly`. -/
theorem polyOfBits_529 : polyOfBits 10 529 = gf512ModPoly := by
  dsimp only [polyOfBits, gf512ModPoly]
  norm_num
  simp only [mul_one, mul_add]
  ring

/-- `gf512OfMask 0 = 0`, `gf512OfMask 1 = 1`, `gf512OfMask 2 = gf512Alpha`. -/
theorem gf512OfMask_constants :
    gf512OfMask 0 = 0 ∧ gf512OfMask 1 = 1 ∧ gf512OfMask 2 = gf512Alpha := by
  refine ⟨?_, ?_, ?_⟩
  · simp [gf512OfMask, polyOfBits_zero]
  · simp [gf512OfMask, polyOfBits]
  · dsimp only [gf512OfMask, gf512Alpha, AdjoinRoot.root]
    have h2 : polyOfBits 9 2 = Polynomial.X := by
      dsimp only [polyOfBits]; norm_num
    rw [h2]

/-- `gf512OfMask (a ^^^ b) = gf512OfMask a + gf512OfMask b`. -/
theorem gf512OfMask_xor (a b : Nat) :
    gf512OfMask (a ^^^ b) = gf512OfMask a + gf512OfMask b := by
  dsimp only [gf512OfMask]
  rw [polyOfBits_xor, map_add]

/-- `gf512MulX` implements exact multiplication by `α` in `GF512`. -/
theorem gf512OfMask_mulX (a : Nat) (ha : a < 512) :
    gf512OfMask (gf512MulX a) = gf512Alpha * gf512OfMask a := by
  dsimp only [gf512OfMask, gf512MulX]
  split_ifs with h
  · have hlt : (a * 2) ^^^ 529 < 512 := by
      have := gf512MulX_lt a ha
      simpa [gf512MulX, h] using this
    rw [polyOfBits_nine_eq_ten _ hlt, polyOfBits_xor, polyOfBits_mul_two, polyOfBits_529,
      map_add, AdjoinRoot.mk_self, add_zero, map_mul]
    rfl
  · rw [polyOfBits_nine_eq_ten _ (by omega), polyOfBits_mul_two, map_mul]
    rfl

/-- `gf512MulLoop` preserves the `< 512` bound. -/
theorem gf512MulLoop_lt : ∀ k a b : Nat, a < 512 → gf512MulLoop k a b < 512
  | 0, _, _, _ => by dsimp only [gf512MulLoop]; omega
  | k + 1, a, b, ha => by
      dsimp only [gf512MulLoop]
      have hrec : gf512MulLoop k (gf512MulX a) (b / 2) < 512 :=
        gf512MulLoop_lt k (gf512MulX a) (b / 2) (gf512MulX_lt a ha)
      have hhead : (if b % 2 = 1 then a else 0) < 512 := by split_ifs <;> omega
      exact Nat.xor_lt_two_pow (n := 9) hhead hrec

/-- `gf512MulLoop` implements exact multiplication in `GF512`. -/
theorem gf512OfMask_mulLoop : ∀ k a b : Nat, a < 512 →
    gf512OfMask (gf512MulLoop k a b) = gf512OfMask a * AdjoinRoot.mk gf512ModPoly (polyOfBits k b)
  | 0, a, b, _ => by simp [gf512MulLoop, polyOfBits, gf512OfMask_constants.1]
  | k + 1, a, b, ha => by
      dsimp only [gf512MulLoop, polyOfBits]
      rw [gf512OfMask_xor, gf512OfMask_mulLoop k (gf512MulX a) (b / 2) (gf512MulX_lt a ha),
        gf512OfMask_mulX a ha, map_add, map_mul]
      have hhead :
          gf512OfMask (if b % 2 = 1 then a else 0) =
            gf512OfMask a * AdjoinRoot.mk gf512ModPoly (if b % 2 = 1 then 1 else 0) := by
        split_ifs
        · simp
        · simp [gf512OfMask_constants.1]
      rw [hhead]
      change gf512OfMask a * AdjoinRoot.mk gf512ModPoly (if b % 2 = 1 then 1 else 0) +
          gf512Alpha * gf512OfMask a * AdjoinRoot.mk gf512ModPoly (polyOfBits k (b / 2)) =
        gf512OfMask a * (AdjoinRoot.mk gf512ModPoly (if b % 2 = 1 then 1 else 0) +
          gf512Alpha * AdjoinRoot.mk gf512ModPoly (polyOfBits k (b / 2)))
      ring

/-- `gf512MulNat` agrees with ring multiplication in `GF512`. -/
theorem gf512OfMask_mul (a b : Nat) (ha : a < 512) :
    gf512OfMask (gf512MulNat a b) = gf512OfMask a * gf512OfMask b :=
  gf512OfMask_mulLoop 9 a b ha

/-- `gf512PowLoop` preserves `< 512` and agrees with powers in `GF512` whenever `e < 2 ^ k`. -/
theorem gf512PowLoop_spec : ∀ (k a e : Nat), a < 512 → e < 2 ^ k →
    gf512PowLoop k a e < 512 ∧ gf512OfMask (gf512PowLoop k a e) = (gf512OfMask a) ^ e
  | 0, a, e, _, he => by
      have he0 : e = 0 := by omega
      subst he0
      exact ⟨by dsimp only [gf512PowLoop]; omega, by simp [gf512PowLoop, gf512OfMask_constants.2.1]⟩
  | k + 1, a, e, ha, he => by
      dsimp only [gf512PowLoop]
      have hsq_lt : gf512MulNat a a < 512 := gf512MulLoop_lt 9 a a ha
      have he2 : e / 2 < 2 ^ k := by rw [pow_succ'] at he; omega
      obtain ⟨hlt, heq⟩ := gf512PowLoop_spec k (gf512MulNat a a) (e / 2) hsq_lt he2
      have hsq_eq : gf512OfMask (gf512PowLoop k (gf512MulNat a a) (e / 2)) =
          (gf512OfMask a) ^ (2 * (e / 2)) := by
        rw [heq, gf512OfMask_mul a a ha, ← sq, ← pow_mul]
      split_ifs with hodd
      · refine ⟨gf512MulLoop_lt 9 a _ ha, ?_⟩
        rw [gf512OfMask_mul a _ ha, hsq_eq, ← pow_succ']
        congr 1; omega
      · refine ⟨hlt, ?_⟩
        rw [hsq_eq]
        congr 1; omega

/-- `gf512PowNat` preserves `< 512` and agrees with powers in `GF512` for all `e < 512`. -/
theorem gf512PowNat_spec (a : Nat) (ha : a < 512) (e : Nat) (he : e < 512) :
    gf512PowNat a e < 512 ∧ gf512OfMask (gf512PowNat a e) = (gf512OfMask a) ^ e :=
  gf512PowLoop_spec 9 a e ha he

/-- `gf512Alpha ^ 511 = 1` in `GF512`. -/
theorem gf512Alpha_pow_511 : gf512Alpha ^ 511 = 1 := by
  have h1 := (gf512PowNat_spec 2 (by decide) 511 (by decide)).2
  have hdec : gf512PowNat 2 511 = 1 := by decide
  rw [hdec, gf512OfMask_constants.2.1, gf512OfMask_constants.2.2] at h1
  exact h1.symm

/-- **Efremenko `3`-Sparse `S_{511}`-Decoding Polynomial Over `𝔽_{512}` (`efremenko511DecodePoly`):**
Supported on the `3` offsets `{0, 3, 144} ⊆ ZMod 511` with normalized coefficients
`c(0) = 393`, `c(3) = 309`, `c(144) = 189` in `𝔽_{512}`, satisfying `P(1) = 1` and
`P(α^s) = 0` for all `s ∈ S_{511} = {1, 147, 365}`. -/
noncomputable def efremenko511DecodePoly :
    SDecodingPoly GF512 511 gf512Alpha canonicalS511 where
  m_pos := by decide
  gamma_pow_m := gf512Alpha_pow_511
  support := {(0 : ZMod 511), (3 : ZMod 511), (144 : ZMod 511)}
  coeff := fun t =>
    if t = 0 then gf512OfMask 393
    else if t = 3 then gf512OfMask 309
    else if t = 144 then gf512OfMask 189
    else 0
  eval0Inv := 1
  eval0_unit := by
    have hsum :
        (∑ t ∈ ({(0 : ZMod 511), (3 : ZMod 511), (144 : ZMod 511)} : Finset (ZMod 511)),
          if t = 0 then gf512OfMask 393
          else if t = 3 then gf512OfMask 309
          else if t = 144 then gf512OfMask 189
          else 0) = gf512OfMask (393 ^^^ (309 ^^^ 189)) := by
      have h03 : (0 : ZMod 511) ≠ 3 := by decide
      have h0144 : (0 : ZMod 511) ≠ 144 := by decide
      have h3144 : (3 : ZMod 511) ≠ 144 := by decide
      rw [Finset.sum_insert (by simp [h03, h0144]),
        Finset.sum_insert (by simp [h3144]), Finset.sum_singleton]
      simp only [↓reduceIte, h03.symm, h0144.symm, h3144.symm]
      rw [← gf512OfMask_xor, ← gf512OfMask_xor]
    rw [one_mul, hsum]
    have hdec : (393 ^^^ (309 ^^^ 189)) = 1 := by decide
    rw [hdec, gf512OfMask_constants.2.1]
  eval_vanish := by
    intro s hs
    have h03 : (0 : ZMod 511) ≠ 3 := by decide
    have h0144 : (0 : ZMod 511) ≠ 144 := by decide
    have h3144 : (3 : ZMod 511) ≠ 144 := by decide
    rw [Finset.sum_insert (by simp [h03, h0144]),
      Finset.sum_insert (by simp [h3144]), Finset.sum_singleton]
    simp only [↓reduceIte, h03.symm, h0144.symm, h3144.symm, ZMod.val_zero, zero_mul, pow_zero,
      mul_one]
    have h3val : ((3 : ZMod 511).val) = 3 := by decide
    have h144val : ((144 : ZMod 511).val) = 144 := by decide
    rw [h3val, h144val]
    have hpow_rw : ∀ e : Nat,
        gf512Alpha ^ e = gf512OfMask (gf512PowNat 2 (e % 511)) := by
      intro e
      rw [← pow_mod_eq_of_pow_eq_one gf512Alpha_pow_511 e, ← gf512OfMask_constants.2.2,
        ← (gf512PowNat_spec 2 (by decide) (e % 511) (by omega)).2]
    rw [hpow_rw (3 * s.val), hpow_rw (144 * s.val),
      ← gf512OfMask_mul 309 _ (by decide), ← gf512OfMask_mul 189 _ (by decide),
      ← gf512OfMask_xor, ← gf512OfMask_xor]
    simp only [canonicalS511, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · have hdec : 393 ^^^ (gf512MulNat 309 (gf512PowNat 2 (3 * (1 : ZMod 511).val % 511)) ^^^
          gf512MulNat 189 (gf512PowNat 2 (144 * (1 : ZMod 511).val % 511))) = 0 := by decide
      rw [hdec, gf512OfMask_constants.1]
    · have hdec : 393 ^^^ (gf512MulNat 309 (gf512PowNat 2 (3 * (147 : ZMod 511).val % 511)) ^^^
          gf512MulNat 189 (gf512PowNat 2 (144 * (147 : ZMod 511).val % 511))) = 0 := by decide
      rw [hdec, gf512OfMask_constants.1]
    · have hdec : 393 ^^^ (gf512MulNat 309 (gf512PowNat 2 (3 * (365 : ZMod 511).val % 511)) ^^^
          gf512MulNat 189 (gf512PowNat 2 (144 * (365 : ZMod 511).val % 511))) = 0 := by decide
      rw [hdec, gf512OfMask_constants.1]

/-- Concrete `decide`-verified Efremenko `m = 511 = 7 · 73` `3`-sparse arithmetic witness over
`𝔽_{512}` (order `511`, primitive divisibility `α^7 ≠ 1 ∧ α^{73} ≠ 1`, exact `3`-term decoding
table on `{0} ∪ S_{511}`). -/
theorem witness_efremenko_511_3sparse :
    (7 * 73 = 511) ∧
    (gf512PowNat 2 511 = 1 ∧ gf512PowNat 2 7 ≠ 1 ∧ gf512PowNat 2 73 ≠ 1) ∧
    ((393 ^^^ 309 ^^^ 189) = 1) ∧
    (∀ s ∈ ([1, 147, 365] : List Nat),
      (393 ^^^ gf512MulNat 309 (gf512PowNat 2 ((3 * s) % 511)) ^^^
        gf512MulNat 189 (gf512PowNat 2 ((144 * s) % 511))) = 0) := by
  decide

/-- **Efremenko `3`-Query Subexponential MV-LDC Over `𝔽_{512}` (`efremenko_511_3query_mv_ldc_exact`):**
Combining `bbr94Mod511MVFamily h` with `efremenko511DecodePoly` yields a `3`-query linear LDC
over `𝔽_{512}` encoding `k = 2^h` symbols into `511^{mvDimMod511 h}` symbols
(`mvDimMod511 h ≤ (2 h + 1)^{73 √(2 h)}`). -/
theorem efremenko_511_3query_mv_ldc_exact (h : Nat) (x : Fin (2 ^ h) → GF512)
    (i : Fin (2 ^ h)) (z : Fin (mvDimMod511 h) → ZMod 511) :
    efremenko511DecodePoly.support.card = 3 ∧
    mvDimMod511 h ≤ (2 * h + 1) ^ (73 * (Nat.sqrt (2 * h) + 1)) ∧
    mvDecodeAt (bbr94Mod511MVFamily h) efremenko511DecodePoly
      (mvEncode (bbr94Mod511MVFamily h) gf512Alpha x) i z = x i :=
  ⟨by decide, mvDimMod511_le h,
   mv_ldc_decode_exact (bbr94Mod511MVFamily h) efremenko511DecodePoly x i z⟩

/-! ## Section 4: Prime `ZMod p` Polynomial Rigidity vs. `ZMod 6` Superpolynomial Escape -/

/-- Finite set of exponent vectors `e : Fin D →₀ Nat` of total degree `≤ d`. -/
noncomputable def lowDegExps (D d : Nat) : Finset (Fin D →₀ Nat) :=
  Finset.univ.image fun seq : Fin d → Option (Fin D) =>
    ∑ j : Fin d, match seq j with | none => 0 | some a => Finsupp.single a 1

/-- Every exponent vector of total degree `≤ d` lies in `lowDegExps D d`. -/
theorem mem_lowDegExps_of_sum_le {D d : Nat} (e : Fin D →₀ Nat)
    (hsum : e.sum (fun _ v => v) ≤ d) :
    e ∈ lowDegExps D d := by
  classical
  have hex : ∀ (m : Nat) (f : Fin D →₀ Nat), f.sum (fun _ v => v) ≤ m →
      ∃ seq : Fin m → Option (Fin D),
        f = ∑ j : Fin m, match seq j with | none => 0 | some a => Finsupp.single a 1 := by
    intro m
    induction m with
    | zero =>
        intro f hf
        refine ⟨Fin.elim0, ?_⟩
        ext a
        have hfa : f a ≤ f.sum (fun _ v => v) := by
          by_cases ha : a ∈ f.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
          · simp [Finsupp.notMem_support_iff.mp ha]
        simp; omega
    | succ m ih =>
        intro f hf
        by_cases hf0 : f = 0
        · subst hf0
          exact ⟨fun _ => none, by simp⟩
        · obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hf0
          have hpos : 0 < f a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
          let f' : Fin D →₀ Nat := f - Finsupp.single a 1
          have hf_eq : f = Finsupp.single a 1 + f' := by
            ext b
            by_cases hba : b = a
            · subst hba; simp [f']; omega
            · have h0 : (Finsupp.single a (1 : Nat)) b = 0 := Finsupp.single_eq_of_ne hba
              simp [f', h0]
          have hsum' : f'.sum (fun _ v => v) ≤ m := by
            have hadd : f.sum (fun _ v => v) =
                (Finsupp.single a 1).sum (fun _ v => v) + f'.sum (fun _ v => v) := by
              rw [hf_eq]
              exact Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            have hs1 : (Finsupp.single a (1 : Nat)).sum (fun _ v => v) = 1 :=
              Finsupp.sum_single_index rfl
            omega
          obtain ⟨seq', hseq'⟩ := ih f' hsum'
          refine ⟨Fin.cons (some a) seq', ?_⟩
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [← hseq', ← hf_eq]
  obtain ⟨seq, rfl⟩ := hex d e hsum
  exact Finset.mem_image.mpr ⟨seq, Finset.mem_univ seq, rfl⟩

/-- Cardinality of `lowDegExps D d` is at most `(D + 1) ^ d`. -/
theorem lowDegExps_card_le (D d : Nat) : (lowDegExps D d).card ≤ (D + 1) ^ d := by
  calc (lowDegExps D d).card
      ≤ (Finset.univ : Finset (Fin d → Option (Fin D))).card := Finset.card_image_le
    _ = (D + 1) ^ d := by simp [Fintype.card_option]

/-- Polynomial `f_i(y) = ∏_{s ∈ S} (⟨u_i, y⟩ - s)` in `MvPolynomial (Fin D) (ZMod p)`. -/
noncomputable def primeMVIndicatorPoly {p D k : Nat} {S : Finset (ZMod p)}
    (MV : MVFamily p D k S) (i : Fin k) : MvPolynomial (Fin D) (ZMod p) :=
  ∏ s ∈ S, ((∑ a : Fin D, MvPolynomial.C (MV.u i a) * MvPolynomial.X a) - MvPolynomial.C s)

/-- Each `primeMVIndicatorPoly MV i` has total degree at most `S.card`. -/
theorem primeMVIndicatorPoly_totalDegree_le {p D k : Nat} {S : Finset (ZMod p)}
    (MV : MVFamily p D k S) (i : Fin k) :
    (primeMVIndicatorPoly MV i).totalDegree ≤ S.card := by
  dsimp only [primeMVIndicatorPoly]
  calc (∏ s ∈ S, ((∑ a : Fin D, MvPolynomial.C (MV.u i a) * MvPolynomial.X a) - MvPolynomial.C s)).totalDegree
      ≤ ∑ s ∈ S, ((∑ a : Fin D, MvPolynomial.C (MV.u i a) * MvPolynomial.X a) - MvPolynomial.C s).totalDegree :=
        MvPolynomial.totalDegree_finsetProd S _
    _ ≤ ∑ _s ∈ S, 1 := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hsub :
            ((∑ a : Fin D, MvPolynomial.C (MV.u i a) * MvPolynomial.X a) - MvPolynomial.C s).totalDegree ≤
              max (∑ a : Fin D, MvPolynomial.C (MV.u i a) * MvPolynomial.X a).totalDegree
                (MvPolynomial.C (-s) : MvPolynomial (Fin D) (ZMod p)).totalDegree := by
          rw [sub_eq_add_neg, ← map_neg]
          exact MvPolynomial.totalDegree_add _ _
        have hlin : (∑ a : Fin D, MvPolynomial.C (MV.u i a) * MvPolynomial.X a).totalDegree ≤ 1 := by
          refine le_trans (MvPolynomial.totalDegree_finsetSum Finset.univ _) ?_
          refine Finset.sup_le fun a _ => ?_
          have hX1 : (MvPolynomial.X a : MvPolynomial (Fin D) (ZMod p)).totalDegree ≤ 1 := by
            rw [MvPolynomial.X]
            refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single a 1) (1 : ZMod p)) ?_
            simp
          calc (MvPolynomial.C (MV.u i a) * MvPolynomial.X a).totalDegree
              ≤ (MvPolynomial.C (MV.u i a)).totalDegree +
                  (MvPolynomial.X a : MvPolynomial (Fin D) (ZMod p)).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ ≤ 0 + 1 := by
                rw [MvPolynomial.totalDegree_C]
                exact Nat.add_le_add_left hX1 0
            _ = 1 := rfl
        have hC : (MvPolynomial.C (-s) : MvPolynomial (Fin D) (ZMod p)).totalDegree = 0 :=
          MvPolynomial.totalDegree_C (-s)
        omega
    _ = S.card := by simp

/-- Evaluation of `primeMVIndicatorPoly MV i` at `MV.v j`: nonzero for `j = i` (over prime `p`),
zero for `j ≠ i`. -/
theorem primeMVIndicatorPoly_eval {p D k : Nat} [Fact p.Prime] {S : Finset (ZMod p)}
    (MV : MVFamily p D k S) (i j : Fin k) :
    (i = j → MvPolynomial.eval (MV.v j) (primeMVIndicatorPoly MV i) ≠ 0) ∧
    (i ≠ j → MvPolynomial.eval (MV.v j) (primeMVIndicatorPoly MV i) = 0) := by
  have hev :
      MvPolynomial.eval (MV.v j) (primeMVIndicatorPoly MV i) =
        ∏ s ∈ S, (zmodDot (MV.u i) (MV.v j) - s) := by
    dsimp only [primeMVIndicatorPoly, zmodDot]
    rw [map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [map_sub, map_sum, map_mul]
  rw [hev]
  constructor
  · rintro rfl
    rw [MV.diag_zero i]
    refine Finset.prod_ne_zero_iff.mpr fun s hs h0 => ?_
    have hs0 : s = 0 := by
      have : -s = 0 := by simpa using h0
      exact neg_eq_zero.mp this
    exact MV.zero_not_mem (hs0 ▸ hs)
  · intro hij
    exact Finset.prod_eq_zero (MV.off_diag_mem i j hij) (sub_self _)

/-- **Prime `ZMod p` Matching-Vector Polynomial Upper Bound (`prime_mv_family_poly_upper_bound`,
Dvir–Gopalan–Yekhanin `2011`):**
For EVERY prime `p`, every `S`-Matching-Vector family of size `k` in `(ZMod p)^D` satisfies
`k ≤ (D + 1) ^ S.card` (polynomial in `D`, forcing exponential codeword length `p^D` for fixed
`|S|`). -/
theorem prime_mv_family_poly_upper_bound {p D k : Nat} [Fact p.Prime] {S : Finset (ZMod p)}
    (MV : MVFamily p D k S) :
    k ≤ (D + 1) ^ S.card := by
  classical
  let V : Submodule (ZMod p) (MvPolynomial (Fin D) (ZMod p)) :=
    Submodule.span (ZMod p)
      ((lowDegExps D S.card).image fun e => MvPolynomial.monomial e (1 : ZMod p) :
        Set (MvPolynomial (Fin D) (ZMod p)))
  have hmemV : ∀ i : Fin k, primeMVIndicatorPoly MV i ∈ V := by
    intro i
    rw [MvPolynomial.as_sum (primeMVIndicatorPoly MV i)]
    refine Submodule.sum_mem V fun e he => ?_
    have hsum_le : e.sum (fun _ v => v) ≤ S.card :=
      le_trans (MvPolynomial.le_totalDegree he) (primeMVIndicatorPoly_totalDegree_le MV i)
    have he_mem : e ∈ lowDegExps D S.card := mem_lowDegExps_of_sum_le e hsum_le
    have hsmul :
        MvPolynomial.monomial e ((primeMVIndicatorPoly MV i).coeff e) =
          ((primeMVIndicatorPoly MV i).coeff e) •
            MvPolynomial.monomial e (1 : ZMod p) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsmul]
    refine Submodule.smul_mem V _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he_mem, rfl⟩)
  let fV : Fin k → V := fun i => ⟨primeMVIndicatorPoly MV i, hmemV i⟩
  have hli : LinearIndependent (ZMod p) fV := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpoly : ∑ j : Fin k, c j • primeMVIndicatorPoly MV j = 0 := by
      have := congrArg Subtype.val hc
      simpa [fV] using this
    have hev := congrArg (MvPolynomial.eval (MV.v i)) hpoly
    simp only [map_sum, map_zero] at hev
    have hev' :
        ∑ j : Fin k, c j * MvPolynomial.eval (MV.v i) (primeMVIndicatorPoly MV j) = 0 := by
      rw [← hev]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul]
      simp [MvPolynomial.algebraMap_eq]
    have hsingle :
        ∑ j : Fin k, c j * MvPolynomial.eval (MV.v i) (primeMVIndicatorPoly MV j) =
          c i * MvPolynomial.eval (MV.v i) (primeMVIndicatorPoly MV i) := by
      refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
      rw [(primeMVIndicatorPoly_eval MV j i).2 hji, mul_zero]
    rw [hsingle] at hev'
    exact (mul_eq_zero.mp hev').resolve_right ((primeMVIndicatorPoly_eval MV i i).1 rfl)
  have hfin_span : Module.finrank (ZMod p) V ≤ (lowDegExps D S.card).card := by
    let gens := (lowDegExps D S.card).image fun e => MvPolynomial.monomial e (1 : ZMod p)
    have h1 := finrank_span_le_card (R := ZMod p) (gens : Set (MvPolynomial (Fin D) (ZMod p)))
    have h2 : (gens : Set (MvPolynomial (Fin D) (ZMod p))).toFinset = gens := by ext x; simp
    rw [h2] at h1
    exact le_trans h1 Finset.card_image_le
  have hcard_le : Fintype.card (Fin k) ≤ Module.finrank (ZMod p) V :=
    hli.fintype_card_le_finrank
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ Module.finrank (ZMod p) V := hcard_le
    _ ≤ (lowDegExps D S.card).card := hfin_span
    _ ≤ (D + 1) ^ S.card := lowDegExps_card_le D S.card

/-- **Asymptotic Superpolynomial Escape (`zmod6_mv_beats_every_poly_of_dim`):**
For every fixed polynomial exponent `c : Nat`, the `ZMod 6` BBR94 Matching-Vector family
`bbr94Mod6MVFamily h` (of size `2 ^ h`) strictly beats `(mvDimMod6 h + 1) ^ c` for sufficiently
large `h` — in sharp contrast to `prime_mv_family_poly_upper_bound` (`k ≤ (D + 1)^|S|`). -/
theorem zmod6_mv_beats_every_poly_of_dim (c : Nat) :
    ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h := by
  let Q₀ := 80 * (c + 1) ^ 2 + 128
  refine ⟨Q₀ ^ 2, fun h hh => ?_⟩
  have hq_ge : Q₀ ≤ Nat.sqrt (2 * h) := by
    have h1 : Q₀ ^ 2 ≤ 2 * h := by omega
    have h2 := Nat.sqrt_le_sqrt h1
    rwa [Nat.pow_two, Nat.sqrt_eq] at h2
  set q := Nat.sqrt (2 * h)
  have h2h_ge : q * q ≤ 2 * h := Nat.sqrt_le (2 * h)
  have h2h_lt : 2 * h < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (2 * h)
  have hdim_le : mvDimMod6 h + 1 ≤ (2 * h + 2) ^ (3 * q + 1) := by
    have h1 : mvDimMod6 h ≤ (2 * h + 1) ^ (3 * q) := mvDimMod6_le h
    have h2 : (2 * h + 1) ^ (3 * q) ≤ (2 * h + 2) ^ (3 * q) :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : (2 * h + 2) ^ (3 * q) + 1 ≤ (2 * h + 2) ^ (3 * q) * (2 * h + 2) := by
      have hpos : 1 ≤ (2 * h + 2) ^ (3 * q) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    rw [pow_succ]
    omega
  let s := q / (8 * (c + 1))
  have hs_ge_16 : 16 ≤ s := by
    have : 16 * (8 * (c + 1)) ≤ Q₀ := by
      dsimp only [Q₀]
      have h1 : 1 ≤ (c + 1) := by omega
      nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hs_ge_9c : 9 * (c + 1) ≤ s := by
    have : 9 * (c + 1) * (8 * (c + 1)) ≤ Q₀ := by
      dsimp only [Q₀]; nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hpow_quad : ∀ m : Nat, 16 ≤ m → m ^ 4 ≤ 2 ^ m := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction d with
    | zero => decide
    | succ d ih =>
        have hstep : (d + 1 + 16) ^ 4 ≤ 2 * (d + 16) ^ 4 := by
          set u := d + 16
          have hu : 16 ≤ u := by omega
          have h1 : (u + 1) ^ 4 = u ^ 4 + 4 * u ^ 3 + 6 * u ^ 2 + 4 * u + 1 := by ring
          have h2 : 4 * u ^ 3 + 6 * u ^ 2 + 4 * u + 1 ≤ u ^ 4 := by
            have h3 : 4 * u ^ 3 + 6 * u ^ 2 + 4 * u + 1 ≤ 5 * u ^ 3 := by
              have hu2 : 6 * u ^ 2 + 4 * u + 1 ≤ u ^ 3 := by
                have : 6 * u ^ 2 + 4 * u + 1 ≤ 7 * u ^ 2 := by nlinarith
                have : 7 * u ^ 2 ≤ u * u ^ 2 := Nat.mul_le_mul_right (u ^ 2) (by omega)
                have : u * u ^ 2 = u ^ 3 := by ring
                omega
              omega
            have h4 : 5 * u ^ 3 ≤ u * u ^ 3 := Nat.mul_le_mul_right (u ^ 3) (by omega)
            have h5 : u * u ^ 3 = u ^ 4 := by ring
            omega
          have h6 : d + 1 + 16 = u + 1 := by omega
          rw [h6]; omega
        have hih := ih (by omega)
        calc (d + 1 + 16) ^ 4 ≤ 2 * (d + 16) ^ 4 := hstep
          _ ≤ 2 * 2 ^ (d + 16) := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (d + 1 + 16) := by
              rw [show d + 1 + 16 = (d + 16) + 1 by omega]; ring
  have h2h2_le : 2 * h + 2 ≤ 2 ^ s := by
    have hq_le_s2 : q + 2 ≤ s * s := by
      have hdiv : 8 * (c + 1) * s + q % (8 * (c + 1)) = q := Nat.div_add_mod q (8 * (c + 1))
      have hmod : q % (8 * (c + 1)) < 8 * (c + 1) := Nat.mod_lt q (by omega)
      have hq_lin : q + 2 ≤ (8 * (c + 1) + 1) * s := by
        have hcs : 8 * (c + 1) + 2 ≤ s := by omega
        have hmul : (8 * (c + 1) + 1) * s = 8 * (c + 1) * s + s := by ring
        omega
      have hcoef : 8 * (c + 1) + 1 ≤ s := by omega
      exact le_trans hq_lin (Nat.mul_le_mul_right s hcoef)
    have hsq : (q + 2) * (q + 2) ≤ s ^ 4 := by
      have h1 := Nat.mul_le_mul hq_le_s2 hq_le_s2
      have h2 : s * s * (s * s) = s ^ 4 := by ring
      omega
    have h2h2_sq : 2 * h + 2 ≤ (q + 2) * (q + 2) := by nlinarith
    exact le_trans h2h2_sq (le_trans hsq (hpow_quad s hs_ge_16))
  have hexp_lt : s * (c * (3 * q + 1)) < h := by
    have hs_mul : 8 * (c + 1) * s ≤ q := Nat.mul_div_le q (8 * (c + 1))
    have hsc : 8 * (s * c) ≤ q := by nlinarith
    have h4q : 3 * q + 1 < 4 * q := by
      have : 16 ≤ q := by dsimp only [Q₀] at hq_ge; omega
      omega
    have h8 : 8 * (s * (c * (3 * q + 1))) < 4 * (q * q) := by
      have : 8 * (s * (c * (3 * q + 1))) = (8 * (s * c)) * (3 * q + 1) := by ring
      nlinarith
    omega
  calc (mvDimMod6 h + 1) ^ c
      ≤ ((2 * h + 2) ^ (3 * q + 1)) ^ c := Nat.pow_le_pow_left hdim_le c
    _ = (2 * h + 2) ^ ((3 * q + 1) * c) := (Nat.pow_mul _ _ _).symm
    _ ≤ (2 ^ s) ^ ((3 * q + 1) * c) := Nat.pow_le_pow_left h2h2_le _
    _ = 2 ^ (s * ((3 * q + 1) * c)) := (Nat.pow_mul _ _ _).symm
    _ = 2 ^ (s * (c * (3 * q + 1))) := by rw [Nat.mul_comm (3 * q + 1) c]
    _ < 2 ^ h := Nat.pow_lt_pow_right (by decide) hexp_lt

/-- **Composite vs. Prime Synthesis (`bbr94_mv_composite_vs_prime_synthesis`):**
Unites:
1. `ZMod 6` `4`-query subexponential MV-LDC over `𝔽_7` (`P(X) = [5, 0, 6, 0, 0, 5]` on `ZMod 6`);
2. Efremenko `m = 511 = 7 · 73` `3`-query subexponential MV-LDC over `𝔽_{512}`;
3. Prime `ZMod p` polynomial MV upper bound (`k ≤ (D + 1)^{|S|}`) vs. `ZMod 6` superpolynomial
   escape (`∀ c, ∃ h₀, ∀ h ≥ h₀, (mvDimMod6 h + 1)^c < 2^h`);
4. Direct wiring to `PNP.CompositeModulusPolynomialCore.prime_and_primePow_or_degree_walls` and
   `PNP.BBR94Mod6DegreeUpperBound.zmod6_smolensky_obstruction_witnesses`. -/
theorem bbr94_mv_composite_vs_prime_synthesis :
    (f7DecodePoly6.support.card = 4 ∧
      (List.finRange 6).map (fun s : Fin 6 => f7DecodePoly6.evalAt (s.val : ZMod 6)) =
        [(5 : ZMod 7), 0, 6, 0, 0, 5]) ∧
    (efremenko511DecodePoly.support.card = 3 ∧
      ∀ h x i z, mvDecodeAt (bbr94Mod511MVFamily h) efremenko511DecodePoly
        (mvEncode (bbr94Mod511MVFamily h) gf512Alpha x) i z = x i) ∧
    ((∀ {p D k : Nat} [Fact p.Prime] {S : Finset (ZMod p)},
        MVFamily p D k S → k ≤ (D + 1) ^ S.card) ∧
      (∀ c : Nat, ∃ h₀ : Nat, ∀ h ≥ h₀, (mvDimMod6 h + 1) ^ c < 2 ^ h)) ∧
    ((∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
        WeakRepMod (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) ∧
      ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0)) :=
  ⟨⟨witness_zmod6_f7_eval_table.1, witness_zmod6_f7_eval_table.2.1⟩,
   ⟨by decide, fun h x i z => (efremenko_511_3query_mv_ldc_exact h x i z).2.2⟩,
   ⟨fun MV => prime_mv_family_poly_upper_bound MV, zmod6_mv_beats_every_poly_of_dim⟩,
   ⟨prime_and_primePow_or_degree_walls.2.2.2, zmod6_smolensky_obstruction_witnesses.1⟩⟩

end PNP.MatchingVectorBBR94CodesCore
