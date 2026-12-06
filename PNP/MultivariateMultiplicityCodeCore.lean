/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dvir09MultiplicityKakeyaCore
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic-Free Multivariate Multiplicity Codes `Mult_q(m, d, s)`

This module formalizes characteristic-free multivariate multiplicity codes `Mult_q(m, d, s)` over
arbitrary finite fields `F` of size `q = Fintype.card F` (of any characteristic), building directly
on the characteristic-free multivariate Hasse derivative `mvHasseDeriv` and multiplicity
Schwartz–Zippel theorem `mult_schwartz_zippel` from `PNP.Dvir09MultiplicityKakeyaCore`:

1. **Multiplicity Code Encoding & Vector-Symbol Distance (`Section 1`):**
   - Defines the order-`< s` Hasse-derivative jet alphabet `Jet F m s := boundedMonomials m (s - 1) → F`,
     the evaluation encoder `multEval F s P a`, its `F`-linear encoding map `multEncodeLinear`, and
     vector-symbol Hamming weight `blockWeight` and distance `blockDist`.
   - Proves exact message/symbol dimensions (`card_jet_index`, `multCode_ambient_dim`).
2. **Minimum Distance & Mandatory `d < s · q` Guard (`Section 2`):**
   - Proves the exact DKSS/KSY minimum-weight theorem (`mult_code_min_weight_nat` and
     `mult_code_rel_weight_ge`): for every nonzero `P : MvPolynomial (Fin m) F` (`m ≥ 1`, `s ≥ 1`)
     of total degree `≤ d < s · q`,
     `(blockWeight (multEval F s P) : ℚ) / (q ^ m : ℚ) ≥ 1 - (d : ℚ) / ((s * q : Nat) : ℚ)`.
   - Deduces injectivity (`multEncode_injective`) and minimum relative distance
     `δ ≥ 1 - d / (s · q)` (`mult_code_rel_dist_ge`).
   - **Guard Ablation (`mult_code_zero_weight_at_sq`):** proves unconditionally that at `d = s · q`,
     the nonzero polynomial `(X 0 ^ q - X 0) ^ s` vanishes to order `≥ s` at every point of `F^m`,
     collapsing the codeword weight to `0`.
   - **Characteristic-Free Guard (`char2_hasse_vs_naive_factorial`):** verifies over `𝔽₂` that the
     characteristic-free Hasse derivative `mvHasseDeriv (2, 2) (X 0 ^ 2 * X 1 ^ 2)` equals `1`,
     whereas multiplying by `2! * 2!` collapses identically to `0`.
3. **High-Rate `R > 1 / 2` Achievement Beyond Classical Reed–Muller (`Section 3`):**
   - Defines the exact rational rate `multCodeRate q m d s := C(d + m, m) / (C(s + m - 1, m) * q^m)`.
   - Proves the classical `s = 1` Reed–Muller factorial rate ceiling `rm_rate_factorial_bound`
     (`m! · C(d + m, m) ≤ (d + m)^m`, forcing `R ≤ 1 / m!` when `d + m ≤ q`).
   - Proves the sharp general multiplicity rate lower bound `multCodeRate_ge_ratio_pow`:
     `((d + m) / ((s + m - 1) * q))^m ≤ multCodeRate q m d s` for all `d ≥ s - 1`, `s ≥ 1`, `q ≥ 1`.
   - Deduces `multCodeRate_exceeds_half_any_m`: for **every** dimension `m ≥ 1`, there exist valid
     parameters `(q, d, s)` with `d < s · q` achieving rate strictly exceeding `1 / 2` (beating
     classical Reed–Muller's `1 / m!` barrier in every dimension `m`).
4. **Concrete `decide`-Verified Small-Field Witnesses (`Section 4`):**
   - `Mult_{𝔽₃}(2, 4, 2)`: rate `15 / 27 = 5 / 9 > 1 / 2`, distance bound `≥ 1 / 3`, explicit
     weight-`3` codeword `(X 0 - 1)^2 (X 0 - 2)^2`, and `d = 6` zero-weight ablation `(X 0^3 - X 0)^2`.
   - `Mult_{𝔽₅}(2, 12, 3)`: rate `91 / 150 > 3 / 5 > 1 / 2`, distance bound `≥ 1 / 5`.
   - `Mult_{𝔽₃}(3, 11, 4)`: `3`-dimensional multiplicity code with rate `364 / 540 = 91 / 135 > 1 / 2`
     (beating classical Reed–Muller's `1 / 3! = 1 / 6`).

## Literature & Prior-Art Credits

- Swastik Kopparty, Shubhangi Saraf, and Sergey Yekhanin, *High-rate codes with sublinear-time
  decoding*, J. ACM 61(5):28, 2014, `doi:10.1145/2629416`.
- Zeev Dvir, Swastik Kopparty, Shubhangi Saraf, and Madhu Sudan, *Extensions to the Method of
  Multiplicities, with Applications to Kakeya Sets and Mergers*, SIAM J. Comput. 42(6):2305–2328,
  2013, `doi:10.1137/100783704`.
- Prior-art formalization credits: we credit
  `https://github.com/google-deepmind/formal-papers` (`MultiplicitySchwartzZippel.lean`,
  `MultiplicitySchwartzZippelExt.lean`) for multivariate Hasse derivatives and multiplicity
  Schwartz–Zippel (reusing `PNP.Dvir09MultiplicityKakeyaCore.{mvHasseDeriv, mult_schwartz_zippel}`
  directly here), `https://github.com/facebookresearch/atlas-lean`
  (`UnivariateMultiplicityCode.lean`, univariate `k ≤ p` over `ZMod p` only), and
  `https://github.com/cslib-community/cslib-frontier` (`ReedMuller.lean`, `LocalDecoding.lean`,
  covering `d < q` only, and `LineCode/HighRate.lean`, covering Guo–Kopparty–Sudan `ITCS '13`,
  `doi:10.1145/2422436.2422494`, char-2 line-parity subcodes, excluded here).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MultivariateMultiplicityCodeCore

open scoped BigOperators
open PNP.SchwartzZippelPIT
open PNP.Dvir09FiniteFieldKakeyaCore
open PNP.Dvir09MultiplicityKakeyaCore

/-! ## Section 1: Multiplicity Code Encoding, Jets, and Vector-Symbol Distance -/

section CodeDefinitions

/-- The order-`< s` Hasse-derivative jet alphabet at a single point in `F^m`, indexed by all
`m`-variate exponent vectors `α ∈ boundedMonomials m (s - 1)` of total degree `< s`. -/
abbrev Jet (F : Type) (m s : Nat) : Type :=
  (boundedMonomials m (s - 1)) → F

/-- Number of field coordinates per vector symbol in `Mult_q(m, d, s)` (for `s ≥ 1`), equal to
`Nat.choose (m + s - 1) m`. -/
theorem card_jet_index (m s : Nat) (hs : 1 ≤ s) :
    Fintype.card (boundedMonomials m (s - 1)) = Nat.choose (m + s - 1) m := by
  rw [Fintype.card_coe, card_boundedMonomials]
  have h : m + (s - 1) = m + s - 1 := by omega
  rw [h]

/-- Evaluate the multiplicity-`s` codeword of `P : MvPolynomial (Fin m) F` at `a : Fin m → F`:
the tuple of all Hasse derivatives `(mvHasseDeriv α P)(a)` with `|α| ≤ s - 1`. -/
noncomputable def multEval (F : Type) [CommSemiring F] {m : Nat} (s : Nat)
    (P : MvPolynomial (Fin m) F) (a : Fin m → F) : Jet F m s :=
  fun α => MvPolynomial.eval a (mvHasseDeriv α.1 P)

/-- `multEval` is additive in the polynomial `P`. -/
theorem multEval_add {F : Type} [CommSemiring F] {m : Nat} (s : Nat)
    (P Q : MvPolynomial (Fin m) F) :
    multEval F s (P + Q) = fun a => multEval F s P a + multEval F s Q a := by
  funext a α
  simp only [multEval, Pi.add_apply, mvHasseDeriv_add, map_add]

/-- `multEval` is homogeneous with respect to scalar multiplication. -/
theorem multEval_smul {F : Type} [CommSemiring F] {m : Nat} (s : Nat)
    (c : F) (P : MvPolynomial (Fin m) F) :
    multEval F s (c • P) = fun a => c • multEval F s P a := by
  funext a α
  change MvPolynomial.eval a (mvHasseDeriv α.1 (c • P)) =
    c * MvPolynomial.eval a (mvHasseDeriv α.1 P)
  rw [mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- `multEval` commutes with subtraction over a commutative ring. -/
theorem multEval_sub {F : Type} [CommRing F] {m : Nat} (s : Nat)
    (P Q : MvPolynomial (Fin m) F) :
    multEval F s (P - Q) = fun a => multEval F s P a - multEval F s Q a := by
  funext a α
  have hneg : mvHasseDeriv α.1 (-Q) = -mvHasseDeriv α.1 Q := by
    have h1 := mvHasseDeriv_smul α.1 (-1 : F) Q
    simpa using h1
  have hsub : mvHasseDeriv α.1 (P - Q) = mvHasseDeriv α.1 P - mvHasseDeriv α.1 Q := by
    rw [sub_eq_add_neg, mvHasseDeriv_add, hneg, sub_eq_add_neg]
  simp only [multEval, Pi.sub_apply, hsub, map_sub]

/-- `multEval F s P` packaged as an `F`-linear map from `MvPolynomial (Fin m) F` into codewords
`(Fin m → F) → Jet F m s`. -/
noncomputable def multEvalLinear (F : Type) [CommSemiring F] (m s : Nat) :
    MvPolynomial (Fin m) F →ₗ[F] ((Fin m → F) → Jet F m s) where
  toFun := multEval F s
  map_add' P Q := by funext a α; simp only [multEval, Pi.add_apply, mvHasseDeriv_add, map_add]
  map_smul' c P := by
    funext a α
    change MvPolynomial.eval a (mvHasseDeriv α.1 (c • P)) =
      c * MvPolynomial.eval a (mvHasseDeriv α.1 P)
    rw [mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- The `F`-linear encoder of `Mult_q(m, d, s)` mapping message coefficient vectors indexed by
`boundedMonomials m d` into multiplicity codewords `(Fin m → F) → Jet F m s`. -/
noncomputable def multEncodeLinear (F : Type) [CommSemiring F] (m d s : Nat) :
    (boundedMonomials m d → F) →ₗ[F] ((Fin m → F) → Jet F m s) :=
  (multEvalLinear F m s).comp (polyOfBoundedCoeffs F m d)

/-- Exact message dimension `K = C(m + d, m)` of `Mult_q(m, d, s)`. -/
theorem multCode_message_dim (F : Type) [Field F] (m d : Nat) :
    Module.finrank F (boundedMonomials m d → F) = Nat.choose (m + d) m := by
  rw [Module.finrank_pi, Fintype.card_coe, card_boundedMonomials]

/-- Exact ambient field-symbol dimension `N · C(m + s - 1, m) = q^m · C(m + s - 1, m)` of
`Mult_q(m, d, s)` over a finite field `F` of size `q` (for `s ≥ 1`). -/
theorem multCode_ambient_dim (F : Type) [Field F] [Fintype F] (m s : Nat) (hs : 1 ≤ s) :
    Module.finrank F ((Fin m → F) → Jet F m s) =
      (Fintype.card F) ^ m * Nat.choose (m + s - 1) m := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [card_jet_index m s hs]

/-- Vector-symbol Hamming weight of a word `w : (Fin m → F) → Jet F m s`: the number of evaluation
points `a ∈ F^m` at which the jet `w a` is nonzero. -/
noncomputable def blockWeight {F : Type} [Zero F] [Fintype F] {m s : Nat}
    (w : (Fin m → F) → Jet F m s) : Nat := by
  classical
  exact (Finset.univ.filter (fun a : Fin m → F => w a ≠ 0)).card

/-- Vector-symbol Hamming distance between two words `w₁, w₂ : (Fin m → F) → Jet F m s`. -/
noncomputable def blockDist {F : Type} [Fintype F] {m s : Nat}
    (w₁ w₂ : (Fin m → F) → Jet F m s) : Nat := by
  classical
  exact (Finset.univ.filter (fun a : Fin m → F => w₁ a ≠ w₂ a)).card

/-- Over a commutative ring, `blockDist w₁ w₂ = blockWeight (w₁ - w₂)`. -/
theorem blockDist_eq_blockWeight_sub {F : Type} [CommRing F] [Fintype F] {m s : Nat}
    (w₁ w₂ : (Fin m → F) → Jet F m s) :
    blockDist w₁ w₂ = blockWeight (w₁ - w₂) := by
  classical
  unfold blockDist blockWeight
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero]

/-- For `s ≥ 1`, `multEval F s P a = 0` holds if and only if `P` vanishes to order `≥ s` at `a`. -/
theorem multEval_eq_zero_iff_vanishesToOrder {F : Type} [CommSemiring F] {m s : Nat}
    (hs : 1 ≤ s) (P : MvPolynomial (Fin m) F) (a : Fin m → F) :
    multEval F s P a = 0 ↔ vanishesToOrder P a s := by
  constructor
  · intro h0 α hα
    have hmem : α ∈ boundedMonomials m (s - 1) := by
      rw [mem_boundedMonomials]; omega
    have := congrFun h0 ⟨α, hmem⟩
    simpa [multEval] using this
  · intro hvan
    funext ⟨α, hmem⟩
    have hdeg : α.degree < s := by
      have hle := (mem_boundedMonomials).mp hmem
      omega
    simpa [multEval] using hvan α hdeg

end CodeDefinitions

/-! ## Section 2: Minimum Distance, Injectivity, & Mandatory `d < s · q` Guard -/

section DistanceAndGuards

/-- Helper: total degree does not increase under negation. -/
private theorem totalDegree_neg_le {R : Type} [CommRing R] {m : Nat}
    (Q : MvPolynomial (Fin m) R) : (-Q).totalDegree ≤ Q.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun e he => ?_
  have hnz : (-Q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hQnz : Q.coeff e ≠ 0 := by
    intro h0
    apply hnz
    have hneg : (-Q).coeff e = -(Q.coeff e) := map_neg (MvPolynomial.lcoeff R e) Q
    rw [hneg, h0, neg_zero]
  have hmem : e ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQnz
  rw [MvPolynomial.totalDegree]
  exact Finset.le_sup (f := fun s : Fin m →₀ Nat => s.sum fun _ k => k) hmem

/-- **Multiplicity Code Minimum Weight in `ℕ` (`mult_code_min_weight_nat`):**
For every finite field `F` (`q := Fintype.card F`), `m ≥ 1`, `s ≥ 1`, and nonzero polynomial
`P : MvPolynomial (Fin m) F` with `P.totalDegree ≤ d`:
`s · q^m ≤ d · q^(m - 1) + s · blockWeight (multEval F s P)`. -/
theorem mult_code_min_weight_nat {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d s : Nat} (_hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : MvPolynomial (Fin m) F} (hP : P ≠ 0) (hdeg : P.totalDegree ≤ d) :
    s * (Fintype.card F) ^ m ≤
      d * (Fintype.card F) ^ (m - 1) + s * blockWeight (multEval F s P) := by
  classical
  let Z : Finset (Fin m → F) := Finset.univ.filter (fun a => multEval F s P a = 0)
  let NZ : Finset (Fin m → F) := Finset.univ.filter (fun a => multEval F s P a ≠ 0)
  have hdisj : Disjoint Z NZ := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : Z ∪ NZ = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Z, NZ]
    exact em (multEval F s P a = 0)
  have hpart : Z.card + NZ.card = (Fintype.card F) ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hNZ : NZ.card = blockWeight (multEval F s P) := by
    unfold blockWeight
    congr 1
    ext a
    simp [NZ]
  -- Every `a ∈ Z` satisfies `s ≤ polyMult P a`.
  have hZ_mult : s * Z.card ≤ ∑ a : Fin m → F, polyMult P a := by
    calc s * Z.card
        = ∑ _a ∈ Z, s := by simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ a ∈ Z, polyMult P a := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h0 : multEval F s P a = 0 := (Finset.mem_filter.mp ha).2
            exact (le_polyMult_iff hP a s).mpr ((multEval_eq_zero_iff_vanishesToOrder hs P a).mp h0)
      _ ≤ ∑ a : Fin m → F, polyMult P a :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  -- Apply `mult_schwartz_zippel` on the full grid `F^m`.
  have hsz := mult_schwartz_zippel P hP (Finset.univ : Finset F)
  have hgrid : gridPoints m (Finset.univ : Finset F) = Finset.univ := by
    ext a; simp [mem_gridPoints]
  rw [hgrid, Finset.card_univ] at hsz
  have hZ_le : s * Z.card ≤ d * (Fintype.card F) ^ (m - 1) :=
    le_trans hZ_mult (le_trans hsz (Nat.mul_le_mul_right _ hdeg))
  have hsum : s * (Fintype.card F) ^ m = s * Z.card + s * blockWeight (multEval F s P) := by
    rw [← hNZ, ← Nat.mul_add, hpart]
  omega

/-- **Positive Weight Under the `d < s · q` Guard (`mult_code_weight_pos`):**
Whenever `m ≥ 1`, `s ≥ 1`, `d < s · q`, and `P ≠ 0` has `P.totalDegree ≤ d`, the codeword
`multEval F s P` has strictly positive Hamming weight (`1 ≤ blockWeight (multEval F s P)`). -/
theorem mult_code_weight_pos {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d s : Nat} (hm : 1 ≤ m) (hs : 1 ≤ s) (hguard : d < s * Fintype.card F)
    {P : MvPolynomial (Fin m) F} (hP : P ≠ 0) (hdeg : P.totalDegree ≤ d) :
    1 ≤ blockWeight (multEval F s P) := by
  have hw := mult_code_min_weight_nat hm hs hP hdeg
  have hpow : (Fintype.card F) ^ m = Fintype.card F * (Fintype.card F) ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ m' => simp [Nat.pow_succ, Nat.mul_comm]
  have hqpow_pos : 0 < (Fintype.card F) ^ (m - 1) := Nat.pow_pos Fintype.card_pos
  have hlt : d * (Fintype.card F) ^ (m - 1) < s * (Fintype.card F) ^ m := by
    rw [hpow, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hguard hqpow_pos
  by_contra h0
  have hbw0 : blockWeight (multEval F s P) = 0 := by omega
  rw [hbw0, Nat.mul_zero, Nat.add_zero] at hw
  omega

/-- **Relative Minimum Weight `≥ 1 - d / (s · q)` (`mult_code_rel_weight_ge`):**
For every finite field `F` of size `q`, `m ≥ 1`, `s ≥ 1`, and nonzero `P` of total degree `≤ d`:
`1 - (d : ℚ) / ((s * q : Nat) : ℚ) ≤ (blockWeight (multEval F s P) : ℚ) / (q ^ m : ℚ)`. -/
theorem mult_code_rel_weight_ge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d s : Nat} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : MvPolynomial (Fin m) F} (hP : P ≠ 0) (hdeg : P.totalDegree ≤ d) :
    1 - (d : ℚ) / ((s * Fintype.card F : Nat) : ℚ) ≤
      (blockWeight (multEval F s P) : ℚ) / ((Fintype.card F : ℚ) ^ m) := by
  let q := Fintype.card F
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hqm_pos : (0 : ℚ) < (q : ℚ) ^ m := by positivity
  have hnat := mult_code_min_weight_nat hm hs hP hdeg
  have hpow : q ^ m = q * q ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ m' => simp [Nat.pow_succ, Nat.mul_comm]
  have hq_rat : (s : ℚ) * (q : ℚ) ^ m ≤
      (d : ℚ) * (q : ℚ) ^ (m - 1) + (s : ℚ) * (blockWeight (multEval F s P) : ℚ) := by
    exact_mod_cast hnat
  have hpow_rat : (q : ℚ) ^ m = (q : ℚ) * (q : ℚ) ^ (m - 1) := by exact_mod_cast hpow
  rw [Nat.cast_mul, sub_le_iff_le_add]
  have hden : (0 : ℚ) < (s : ℚ) * (q : ℚ) ^ m := by positivity
  have h1 : ((blockWeight (multEval F s P) : ℚ) / (q : ℚ) ^ m +
      (d : ℚ) / ((s : ℚ) * (q : ℚ))) * ((s : ℚ) * (q : ℚ) ^ m) =
      (s : ℚ) * (blockWeight (multEval F s P) : ℚ) + (d : ℚ) * (q : ℚ) ^ (m - 1) := by
    rw [add_mul]
    have hterm1 : (blockWeight (multEval F s P) : ℚ) / (q : ℚ) ^ m * ((s : ℚ) * (q : ℚ) ^ m) =
        (s : ℚ) * (blockWeight (multEval F s P) : ℚ) := by
      field_simp
    have hterm2 : (d : ℚ) / ((s : ℚ) * (q : ℚ)) * ((s : ℚ) * (q : ℚ) ^ m) =
        (d : ℚ) * (q : ℚ) ^ (m - 1) := by
      rw [hpow_rat]
      field_simp
    rw [hterm1, hterm2]
  have hmul : (1 : ℚ) * ((s : ℚ) * (q : ℚ) ^ m) ≤
      ((blockWeight (multEval F s P) : ℚ) / (q : ℚ) ^ m +
        (d : ℚ) / ((s : ℚ) * (q : ℚ))) * ((s : ℚ) * (q : ℚ) ^ m) := by
    rw [one_mul, h1]
    linarith
  exact le_of_mul_le_mul_right hmul hden

/-- **Relative Minimum Distance of `Mult_q(m, d, s)` (`mult_code_rel_dist_ge`):**
For any two distinct polynomials `P ≠ Q` of total degree `≤ d` (`m ≥ 1`, `s ≥ 1`), the relative
Hamming distance between their multiplicity codewords is at least `1 - d / (s · q)`. -/
theorem mult_code_rel_dist_ge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d s : Nat} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P Q : MvPolynomial (Fin m) F} (hPQ : P ≠ Q)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    1 - (d : ℚ) / ((s * Fintype.card F : Nat) : ℚ) ≤
      (blockDist (multEval F s P) (multEval F s Q) : ℚ) / ((Fintype.card F : ℚ) ^ m) := by
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  have hsub_deg : (P - Q).totalDegree ≤ d := by
    rw [sub_eq_add_neg]
    exact le_trans (MvPolynomial.totalDegree_add P (-Q))
      (max_le hP (le_trans (totalDegree_neg_le Q) hQ))
  have hdist : blockDist (multEval F s P) (multEval F s Q) =
      blockWeight (multEval F s (P - Q)) := by
    rw [blockDist_eq_blockWeight_sub]
    have hfun : multEval F s P - multEval F s Q = multEval F s (P - Q) := by
      rw [multEval_sub]; rfl
    rw [hfun]
  rw [hdist]
  exact mult_code_rel_weight_ge hm hs hsub_ne hsub_deg

/-- **Injectivity of `Mult_q(m, d, s)` Under `d < s · q` (`multEncode_injective`):**
The linear encoder `multEncodeLinear F m d s` is injective whenever `m ≥ 1`, `s ≥ 1`, and
`d < s · Fintype.card F`. -/
theorem multEncode_injective {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m d s : Nat} (hm : 1 ≤ m) (hs : 1 ≤ s) (hguard : d < s * Fintype.card F) :
    Function.Injective (multEncodeLinear F m d s) := by
  intro c₁ c₂ heq
  apply polyOfBoundedCoeffs_injective F m d
  by_contra hne
  let P := polyOfBoundedCoeffs F m d c₁
  let Q := polyOfBoundedCoeffs F m d c₂
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (P - Q).totalDegree ≤ d := by
    rw [sub_eq_add_neg]
    exact le_trans (MvPolynomial.totalDegree_add P (-Q))
      (max_le (polyOfBoundedCoeffs_totalDegree_le c₁)
        (le_trans (totalDegree_neg_le Q) (polyOfBoundedCoeffs_totalDegree_le c₂)))
  have hpos := mult_code_weight_pos hm hs hguard hsub_ne hsub_deg
  have hzero : multEval F s (P - Q) = 0 := by
    rw [multEval_sub]
    funext a
    have ha : multEval F s P a = multEval F s Q a := congrFun heq a
    rw [ha, sub_self]; rfl
  have hbw0 : blockWeight (multEval F s (P - Q)) = 0 := by
    classical
    unfold blockWeight
    rw [hzero]
    simp
  omega

/-- Helper: univariate `(X^q - X)^s` vanishes to order `≥ s` at every point `c` of a finite field
`F` of size `q` (so every univariate Hasse derivative of order `< s` vanishes at `c`). -/
private theorem hasseDeriv_frobenius_pow_eval_zero {F : Type} [Field F] [Fintype F]
    (s : Nat) (c : F) {k : Nat} (hk : k < s) :
    (Polynomial.hasseDeriv k
      ((Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F) ^ s)).eval c = 0 := by
  let g : Polynomial F := (Polynomial.X ^ Fintype.card F - Polynomial.X) ^ s
  have hroot : (Polynomial.X - Polynomial.C c) ∣
      (Polynomial.X ^ Fintype.card F - Polynomial.X) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, FiniteField.pow_card, sub_self]
  have hdvd : (Polynomial.X - Polynomial.C c) ^ s ∣ g := pow_dvd_pow_of_dvd hroot s
  rcases hdvd with ⟨u, hu⟩
  have htaylor : Polynomial.X ^ s ∣ Polynomial.taylor c g := by
    refine ⟨Polynomial.taylor c u, ?_⟩
    have h1 : Polynomial.taylor c g = Polynomial.taylorAlgHom c g := rfl
    have h2 : Polynomial.taylor c u = Polynomial.taylorAlgHom c u := rfl
    rw [h1, h2, hu, map_mul, map_pow]
    simp only [Polynomial.taylorAlgHom_apply, Polynomial.taylor_apply, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
  rw [← Polynomial.taylor_coeff]
  exact (Polynomial.X_pow_dvd_iff.mp htaylor) k hk

/-- Helper: exact coefficient of `Polynomial.aeval (MvPolynomial.X i0) q`. -/
private theorem coeff_aeval_X {R : Type} [CommRing R] {m : Nat} (i0 : Fin m)
    (q : Polynomial R) (e : Fin m →₀ Nat) :
    (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin m) R) q).coeff e =
      if ∀ j : Fin m, j ≠ i0 → e j = 0 then q.coeff (e i0) else 0 := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, Polynomial.coeff_add]
      have hadd : (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin m) R) p₁ +
          Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin m) R) p₂).coeff e =
          (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin m) R) p₁).coeff e +
          (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin m) R) p₂).coeff e :=
        map_add (MvPolynomial.lcoeff R e) _ _
      rw [hadd, ih₁, ih₂]
      split_ifs <;> simp
  | monomial n r =>
      rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, MvPolynomial.algebraMap_eq,
        MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h3 h4 h5
      · rfl
      · exfalso
        apply h3
        have := congrArg (fun f : Fin m →₀ Nat => f i0) h1
        simpa [Finsupp.single_eq_same] using this
      · exfalso
        apply h2
        intro j hj; rw [← h1]; simp [Finsupp.single_apply, Ne.symm hj]
      · exfalso
        apply h1
        ext j
        by_cases hj : j = i0
        · subst hj; simpa [Finsupp.single_eq_same] using h5
        · simp [Finsupp.single_apply, Ne.symm hj, h4 j hj]
      · rfl
      · rfl

/-- Helper: `mvHasseDeriv` on a univariate polynomial embedded along coordinate `i0`. -/
private theorem mvHasseDeriv_aeval_X {R : Type} [CommRing R] {m : Nat} (i0 : Fin m)
    (p : Polynomial R) (α : Fin m →₀ Nat) :
    mvHasseDeriv α (Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin m) R) p) =
      if ∀ i : Fin m, i ≠ i0 → α i = 0 then
        Polynomial.aeval (MvPolynomial.X i0 : MvPolynomial (Fin m) R)
          (Polynomial.hasseDeriv (α i0) p)
      else 0 := by
  ext e
  rw [coeff_mvHasseDeriv]
  split_ifs with hall
  · rw [coeff_aeval_X, coeff_aeval_X]
    split_ifs with h1 h2 h3
    · have hmc : multiChoose (e + α) α = Nat.choose (e i0 + α i0) (α i0) := by
        unfold multiChoose
        rw [Finset.prod_eq_single i0]
        · simp [Finsupp.add_apply]
        · intro j _ hj; simp [hall j hj]
        · intro hnot; exact absurd (Finset.mem_univ i0) hnot
      rw [hmc, Polynomial.hasseDeriv_coeff, Finsupp.add_apply]
    · exfalso
      apply h2
      intro j hj
      have h0 := h1 j hj
      simp only [Finsupp.add_apply] at h0
      omega
    · exfalso
      apply h1
      intro j hj
      simp [Finsupp.add_apply, h3 j hj, hall j hj]
    · ring
  · rw [coeff_aeval_X]
    have hcz : (0 : MvPolynomial (Fin m) R).coeff e = 0 := by
      exact map_zero (MvPolynomial.lcoeff R e)
    rw [hcz]
    split_ifs with h1
    · exfalso
      apply hall
      intro j hj
      have h0 := h1 j hj
      simp only [Finsupp.add_apply] at h0
      omega
    · ring

/-- **Mandatory `d < s · q` Guard Ablation (`mult_code_zero_weight_at_sq`):**
For every finite field `F` of size `q`, every dimension `m ≥ 1`, and every multiplicity `s ≥ 1`,
the explicit nonzero polynomial `P_bad := (X 0 ^ q - X 0) ^ s` has total degree `s · q` yet
evaluates to the identically zero codeword `multEval F s P_bad = 0` (`blockWeight = 0`). -/
theorem mult_code_zero_weight_at_sq {F : Type} [Field F] [Fintype F]
    {m s : Nat} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    ∃ P : MvPolynomial (Fin m) F,
      P ≠ 0 ∧ P.totalDegree = s * Fintype.card F ∧
      multEval F s P = 0 ∧ blockWeight (multEval F s P) = 0 := by
  let q := Fintype.card F
  let i0 : Fin m := ⟨0, hm⟩
  let g1 : Polynomial F := Polynomial.X ^ q - Polynomial.X
  let g : Polynomial F := g1 ^ s
  let P : MvPolynomial (Fin m) F := Polynomial.aeval (MvPolynomial.X i0) g
  have hq2 : 2 ≤ q := two_le_card_field F
  have hg1_monic : g1.Monic := by
    have hlt : (Polynomial.X : Polynomial F).degree < (Polynomial.X ^ q : Polynomial F).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast (show 1 < q by omega)
    exact (Polynomial.monic_X_pow q).sub_of_left hlt
  have hg1_deg : g1.natDegree = q := by
    have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ q : Polynomial F).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      omega
    rw [show g1 = Polynomial.X ^ q - Polynomial.X from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hg_monic : g.Monic := hg1_monic.pow s
  have hg_deg : g.natDegree = s * q := by
    rw [show g = g1 ^ s from rfl, hg1_monic.natDegree_pow, hg1_deg]
  have hcoeff_aeval_top : P.coeff (Finsupp.single i0 (s * q)) = 1 := by
    rw [coeff_aeval_X i0 g (Finsupp.single i0 (s * q))]
    split_ifs with hother
    · rw [Finsupp.single_eq_same, ← hg_deg]
      exact hg_monic.coeff_natDegree
    · exfalso
      apply hother
      intro j hj; simp [Finsupp.single_apply, Ne.symm hj]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcz : (0 : MvPolynomial (Fin m) F).coeff (Finsupp.single i0 (s * q)) = 0 :=
      map_zero (MvPolynomial.lcoeff F (Finsupp.single i0 (s * q)))
    rw [h0, hcz] at hcoeff_aeval_top
    exact zero_ne_one hcoeff_aeval_top
  have hP_deg_le : P.totalDegree ≤ s * q := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    have hnz : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    rw [coeff_aeval_X i0 g e] at hnz
    split_ifs at hnz with hsingle
    · have hle_u : e i0 ≤ g.natDegree := Polynomial.le_natDegree_of_ne_zero hnz
      have hed : e.sum (fun _ k => k) = e i0 := by
        rw [finsupp_sum_eq_degree, finsupp_degree_eq_sum, Finset.sum_eq_single i0]
        · intro j _ hj; exact hsingle j hj
        · intro hnot; exact absurd (Finset.mem_univ i0) hnot
      rw [hed, ← hg_deg]; exact hle_u
    · exact absurd rfl hnz
  have hP_deg_ge : s * q ≤ P.totalDegree := by
    have hmem : Finsupp.single i0 (s * q) ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_aeval_top]; exact one_ne_zero)
    have hsup := Finset.le_sup (f := fun e : Fin m →₀ Nat => e.sum fun _ k => k) hmem
    have hdeg_single : (Finsupp.single i0 (s * q)).sum (fun _ k => k) = s * q := by
      rw [finsupp_sum_eq_degree, finsupp_degree_eq_sum, Finset.sum_eq_single i0]
      · simp
      · intro j _ hj; simp [Finsupp.single_apply, Ne.symm hj]
      · intro hnot; exact absurd (Finset.mem_univ i0) hnot
    rw [MvPolynomial.totalDegree, ← hdeg_single]
    exact hsup
  have hP_deg : P.totalDegree = s * q := le_antisymm hP_deg_le hP_deg_ge
  have hzero : multEval F s P = 0 := by
    funext a ⟨α, hα⟩
    simp only [multEval, Pi.zero_apply]
    rw [mvHasseDeriv_aeval_X i0 g α]
    split_ifs with hall
    · have hα_lt : α i0 < s := by
        have hdeg := (mem_boundedMonomials).mp hα
        have hle : α i0 ≤ α.degree := by
          rw [finsupp_degree_eq_sum]
          exact Finset.single_le_sum (f := fun j : Fin m => α j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i0)
        omega
      have heval_aeval : ∀ u : Polynomial F,
          MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X i0) u) = u.eval (a i0) := by
        intro u
        induction u using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Polynomial.eval_add, ih₁, ih₂]
        | monomial n r =>
            rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, MvPolynomial.algebraMap_eq,
              map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
      rw [heval_aeval]
      exact hasseDeriv_frobenius_pow_eval_zero s (a i0) hα_lt
    · simp
  have hbw0 : blockWeight (multEval F s P) = 0 := by
    classical
    unfold blockWeight
    rw [hzero]
    simp
  exact ⟨P, hP_ne, hP_deg, hzero, hbw0⟩

/-- **Characteristic-2 Hasse vs. Naive Factorial Guard (`char2_hasse_vs_naive_factorial`):**
Over `𝔽₂ = ZMod 2`, the characteristic-free multivariate Hasse derivative of `x_0^2 x_1^2` with
respect to `(2, 2)` equals `1 ≠ 0`, whereas scaling by `2! · 2!` collapses identically to `0`. -/
theorem char2_hasse_vs_naive_factorial :
    let α : Fin 2 →₀ Nat := Finsupp.single 0 2 + Finsupp.single 1 2
    let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.monomial α 1
    mvHasseDeriv α P = 1 ∧ ((Nat.factorial 2 * Nat.factorial 2 : Nat) : ZMod 2) = 0 := by
  intro α P
  constructor
  · rw [mvHasseDeriv_monomial]
    simp only [le_refl, ↓reduceIte, tsub_self, multiChoose_self, Nat.cast_one, mul_one]
    simp [MvPolynomial.monomial_zero']
  · decide

end DistanceAndGuards

/-! ## Section 3: High-Rate `R > 1 / 2` Beyond Classical Reed–Muller's `1 / m!` Ceiling -/

section HighRateAnalysis

/-- Exact rational rate `R = C(d + m, m) / (C(s + m - 1, m) · q^m)` of `Mult_q(m, d, s)`. -/
def multCodeRate (q m d s : Nat) : ℚ :=
  (Nat.choose (d + m) m : ℚ) / ((Nat.choose (s + m - 1) m * q ^ m : Nat) : ℚ)

/-- **Classical Reed–Muller Factorial Rate Bound (`rm_rate_factorial_bound`):**
For every `m, d : Nat`, `m! · C(d + m, m) ≤ (d + m)^m`; hence for classical Reed–Muller (`s = 1`)
with `d + m ≤ q`, `multCodeRate q m d 1 ≤ 1 / (m! : ℚ)`. -/
theorem rm_rate_factorial_bound (q m d : Nat) (hq : 1 ≤ q) (hdm : d + m ≤ q) :
    multCodeRate q m d 1 ≤ 1 / (m.factorial : ℚ) := by
  unfold multCodeRate
  have hch1 : Nat.choose (1 + m - 1) m = 1 := by
    have : 1 + m - 1 = m := by omega
    rw [this, Nat.choose_self]
  rw [hch1, Nat.one_mul]
  have hfact_pos : (0 : ℚ) < (m.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos m
  have hqm_pos : (0 : ℚ) < ((q ^ m : Nat) : ℚ) := by
    have : 0 < q ^ m := Nat.pow_pos hq
    exact_mod_cast this
  rw [div_le_div_iff₀ hqm_pos hfact_pos, one_mul]
  have hnat : Nat.choose (d + m) m * m.factorial ≤ q ^ m := by
    have h1 : m.factorial * Nat.choose (m + d) m = (d + 1).ascFactorial m :=
      factorial_mul_choose_eq_ascFactorial m d
    have h2 : (d + 1).ascFactorial m ≤ (d + m) ^ m := by
      have hstep : ∀ k : Nat, (d + 1).ascFactorial k ≤ (d + k) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Nat.ascFactorial_succ, Nat.pow_succ]
            have hle1 : d + 1 + k = d + (k + 1) := by omega
            have hle2 : (d + k) ^ k ≤ (d + (k + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
            rw [hle1]
            calc (d + (k + 1)) * (d + 1).ascFactorial k
                ≤ (d + (k + 1)) * (d + k) ^ k := Nat.mul_le_mul_left _ ih
              _ ≤ (d + (k + 1)) * (d + (k + 1)) ^ k := Nat.mul_le_mul_left _ hle2
              _ = (d + (k + 1)) ^ k * (d + (k + 1)) := Nat.mul_comm _ _
      exact hstep m
    rw [Nat.mul_comm, Nat.add_comm d m, h1]
    exact le_trans h2 (Nat.pow_le_pow_left hdm m)
  exact_mod_cast hnat

/-- Exact ascending-factorial comparison: for all `m`, `s ≥ 1`, and `s - 1 ≤ d`,
`(d + m)^m · C(s + m - 1, m) ≤ (s + m - 1)^m · C(d + m, m)`. -/
theorem choose_ratio_ge_pow_nat (m d s : Nat) (hs : 1 ≤ s) (hds : s - 1 ≤ d) :
    (d + m) ^ m * Nat.choose (s + m - 1) m ≤ (s + m - 1) ^ m * Nat.choose (d + m) m := by
  have hfact_pos : 0 < m.factorial := Nat.factorial_pos m
  refine Nat.le_of_mul_le_mul_left ?_ hfact_pos
  have hL : m.factorial * ((d + m) ^ m * Nat.choose (s + m - 1) m) =
      (d + m) ^ m * s.ascFactorial m := by
    have hs1 : s + m - 1 = m + (s - 1) := by omega
    have hs2 : s - 1 + 1 = s := by omega
    rw [hs1, Nat.mul_left_comm, factorial_mul_choose_eq_ascFactorial m (s - 1), hs2]
  have hR : m.factorial * ((s + m - 1) ^ m * Nat.choose (d + m) m) =
      (s + m - 1) ^ m * (d + 1).ascFactorial m := by
    rw [Nat.add_comm d m, Nat.mul_left_comm, factorial_mul_choose_eq_ascFactorial m d]
  rw [hL, hR]
  have haux : ∀ k : Nat, k ≤ m →
      (d + m) ^ k * s.ascFactorial k ≤ (s + m - 1) ^ k * (d + 1).ascFactorial k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [Nat.pow_succ, Nat.pow_succ, Nat.ascFactorial_succ, Nat.ascFactorial_succ]
        have hprev := ih (by omega)
        have hfac : (d + m) * (s + k) ≤ (s + m - 1) * (d + 1 + k) := by
          have h2 : s + m - 1 = (s - 1) + m := by omega
          rw [h2]
          set a := s - 1
          have hs_eq : s = a + 1 := by omega
          rw [hs_eq]
          nlinarith
        calc (d + m) ^ k * (d + m) * ((s + k) * s.ascFactorial k)
            = ((d + m) ^ k * s.ascFactorial k) * ((d + m) * (s + k)) := by ring
          _ ≤ ((s + m - 1) ^ k * (d + 1).ascFactorial k) * ((s + m - 1) * (d + 1 + k)) :=
              Nat.mul_le_mul hprev hfac
          _ = (s + m - 1) ^ k * (s + m - 1) * ((d + 1 + k) * (d + 1).ascFactorial k) := by ring
  exact haux m le_rfl

/-- **Sharp Multiplicity Rate Lower Bound (`multCodeRate_ge_ratio_pow`):**
For every `m`, `q ≥ 1`, `s ≥ 1`, and `d ≥ s - 1`:
`((d + m : ℚ) / (((s + m - 1) * q : Nat) : ℚ)) ^ m ≤ multCodeRate q m d s`. -/
theorem multCodeRate_ge_ratio_pow (q m d s : Nat) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hs : 1 ≤ s) (hds : s - 1 ≤ d) :
    ((d + m : ℚ) / (((s + m - 1) * q : Nat) : ℚ)) ^ m ≤ multCodeRate q m d s := by
  unfold multCodeRate
  rw [div_pow]
  have hsm_pos : 0 < s + m - 1 := by omega
  have hden1_pos : (0 : ℚ) < (((s + m - 1) * q : Nat) : ℚ) ^ m := by
    have : 0 < ((s + m - 1) * q) ^ m := Nat.pow_pos (Nat.mul_pos hsm_pos hq)
    exact_mod_cast this
  have hch_pos : 0 < Nat.choose (s + m - 1) m := Nat.choose_pos (by omega)
  have hden2_pos : (0 : ℚ) < ((Nat.choose (s + m - 1) m * q ^ m : Nat) : ℚ) := by
    have : 0 < Nat.choose (s + m - 1) m * q ^ m := Nat.mul_pos hch_pos (Nat.pow_pos hq)
    exact_mod_cast this
  rw [div_le_div_iff₀ hden1_pos hden2_pos]
  have hnat := choose_ratio_ge_pow_nat m d s hs hds
  have hnat_mul : (d + m) ^ m * (Nat.choose (s + m - 1) m * q ^ m) ≤
      Nat.choose (d + m) m * ((s + m - 1) * q) ^ m := by
    rw [Nat.mul_pow]
    calc (d + m) ^ m * (Nat.choose (s + m - 1) m * q ^ m)
        = ((d + m) ^ m * Nat.choose (s + m - 1) m) * q ^ m := by ring
      _ ≤ ((s + m - 1) ^ m * Nat.choose (d + m) m) * q ^ m := Nat.mul_le_mul_right _ hnat
      _ = Nat.choose (d + m) m * ((s + m - 1) ^ m * q ^ m) := by ring
  have hq_cast : ((d + m : Nat) : ℚ) ^ m * ((Nat.choose (s + m - 1) m * q ^ m : Nat) : ℚ) ≤
      (Nat.choose (d + m) m : ℚ) * (((s + m - 1) * q : Nat) : ℚ) ^ m := by
    exact_mod_cast hnat_mul
  simpa [Nat.cast_add] using hq_cast

/-- Helper: Bernoulli's inequality `1 - m * x ≤ (1 - x) ^ m` for `0 ≤ x ≤ 1` over `ℚ`. -/
private theorem bernoulli_sub_rat {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : Nat, 1 - (m : ℚ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := bernoulli_sub_rat hx0 hx1 m
      have h1x : 0 ≤ 1 - x := by linarith
      have hstep : (1 - (m : ℚ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
        mul_le_mul_of_nonneg_right ih h1x
      have hexp : (1 - (m : ℚ) * x) * (1 - x) =
          1 - ((m + 1 : Nat) : ℚ) * x + (m : ℚ) * x ^ 2 := by
        push_cast; ring
      have hsq : 0 ≤ (m : ℚ) * x ^ 2 := by positivity
      rw [pow_succ]
      linarith

/-- **Arbitrary-Dimension High-Rate Theorem (`multCodeRate_exceeds_half_any_m`):**
For **every** dimension `m ≥ 1`, there exist valid parameters `(q, d, s)` with `q ≥ 2`, `s ≥ 1`,
and `d < s · q` whose multiplicity code `Mult_q(m, d, s)` strictly beats rate `1 / 2` —
unconditionally breaking classical Reed–Muller's `1 / m!` barrier in every dimension `m`. -/
theorem multCodeRate_exceeds_half_any_m (m : Nat) (hm : 1 ≤ m) :
    ∃ q d s : Nat, 2 ≤ q ∧ 1 ≤ s ∧ d < s * q ∧ (1 / 2 : ℚ) < multCodeRate q m d s := by
  let q : Nat := 4 * m + 4
  let s : Nat := 4 * m * m + 4 * m + 1
  let d : Nat := s * (4 * m + 3)
  have hq2 : 2 ≤ q := by omega
  have hs1 : 1 ≤ s := by omega
  have hguard : d < s * q := by
    have : d + s = s * q := by dsimp only [d, q]; ring
    omega
  have hds : s - 1 ≤ d := by
    have : s ≤ d := by
      calc s = s * 1 := (Nat.mul_one s).symm
        _ ≤ s * (4 * m + 3) := Nat.mul_le_mul_left s (by omega)
    omega
  refine ⟨q, d, s, hq2, hs1, hguard, ?_⟩
  have hrate := multCodeRate_ge_ratio_pow q m d s (by omega) hm hs1 hds
  let x : ℚ := 1 / ((2 * m + 2 : Nat) : ℚ)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_le1 : x ≤ 1 := by
    dsimp only [x]
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 1 ≤ 2 * m + 2 by omega)
  have hbern : 1 - (m : ℚ) * x ≤ (1 - x) ^ m := bernoulli_sub_rat hx_nonneg hx_le1 m
  have hhalf_lt : (1 / 2 : ℚ) < 1 - (m : ℚ) * x := by
    dsimp only [x]
    have hpos : (0 : ℚ) < ((2 * m + 2 : Nat) : ℚ) := by positivity
    rw [lt_sub_iff_add_lt]
    have hmul : (m : ℚ) * (1 / ((2 * m + 2 : Nat) : ℚ)) = (m : ℚ) / ((2 * m + 2 : Nat) : ℚ) := by
      ring
    rw [hmul]
    have hlt : (m : ℚ) / ((2 * m + 2 : Nat) : ℚ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      have hnat : 2 * m < 2 * m + 2 := by omega
      have hcast : (2 : ℚ) * (m : ℚ) < ((2 * m + 2 : Nat) : ℚ) := by exact_mod_cast hnat
      linarith
    linarith
  have hbase_le : 1 - x ≤ (d + m : ℚ) / (((s + m - 1) * q : Nat) : ℚ) := by
    dsimp only [x]
    have hden1 : (0 : ℚ) < ((2 * m + 2 : Nat) : ℚ) := by positivity
    have hden2 : (0 : ℚ) < (((s + m - 1) * q : Nat) : ℚ) := by
      have : 0 < (s + m - 1) * q := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have h1x : 1 - 1 / ((2 * m + 2 : Nat) : ℚ) =
        ((2 * m + 1 : Nat) : ℚ) / ((2 * m + 2 : Nat) : ℚ) := by
      have hsplit : ((2 * m + 2 : Nat) : ℚ) = ((2 * m + 1 : Nat) : ℚ) + 1 := by
        exact_mod_cast (show 2 * m + 2 = (2 * m + 1) + 1 by omega)
      field_simp
      linarith
    rw [h1x, div_le_div_iff₀ hden1 hden2]
    have hnat : (2 * m + 1) * ((s + m - 1) * q) ≤ (d + m) * (2 * m + 2) := by
      have hsm : s + m - 1 = 4 * m * m + 5 * m := by dsimp only [s]; omega
      rw [hsm]
      dsimp only [d, s, q]
      nlinarith
    have hcast : ((2 * m + 1 : Nat) : ℚ) * (((s + m - 1) * q : Nat) : ℚ) ≤
        ((d + m : Nat) : ℚ) * ((2 * m + 2 : Nat) : ℚ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_add] using hcast
  have hpow_le : (1 - x) ^ m ≤ ((d + m : ℚ) / (((s + m - 1) * q : Nat) : ℚ)) ^ m :=
    pow_le_pow_left₀ (by linarith) hbase_le m
  linarith

end HighRateAnalysis

/-! ## Section 4: Concrete `decide`-Verified Small-Field Witnesses -/

section ConcreteWitnesses

/-- Concrete computable check of the rate `R > 1/2` and distance guard `d < s · q` across small
`(q, m, d, s)` parameter families (`Mult_{𝔽₃}(2, 4, 2)`, `Mult_{𝔽₅}(2, 12, 3)`, and
`Mult_{𝔽₃}(3, 11, 4)`), verifying strict improvement over classical Reed–Muller's `1 / m!`. -/
theorem decide_mult_code_high_rate_witnesses :
    -- (1) `Mult_{𝔽₃}(2, 4, 2)`: `d = 4 < 6 = s · q`, rate `15 / 27 = 5 / 9 > 1 / 2`:
    (4 < 2 * 3 ∧ Nat.choose (4 + 2) 2 = 15 ∧ Nat.choose (2 + 2 - 1) 2 * 3 ^ 2 = 27 ∧
      2 * 15 > 27) ∧
    -- (2) `Mult_{𝔽₅}(2, 12, 3)`: `d = 12 < 15 = s · q`, rate `91 / 150 > 3 / 5 > 1 / 2`:
    (12 < 3 * 5 ∧ Nat.choose (12 + 2) 2 = 91 ∧ Nat.choose (3 + 2 - 1) 2 * 5 ^ 2 = 150 ∧
      5 * 91 > 3 * 150) ∧
    -- (3) `Mult_{𝔽₃}(3, 11, 4)`: `m = 3`, `d = 11 < 12 = s · q`, rate `364 / 540 > 1 / 2` (vs `1 / 6`):
    (11 < 4 * 3 ∧ Nat.choose (11 + 3) 3 = 364 ∧ Nat.choose (4 + 3 - 1) 3 * 3 ^ 3 = 540 ∧
      2 * 364 > 540) := by
  decide

/-- Concrete rational rate inequalities matching the three `decide` witnesses above. -/
theorem mult_code_concrete_rates_gt_half :
    (1 / 2 : ℚ) < multCodeRate 3 2 4 2 ∧
    (3 / 5 : ℚ) < multCodeRate 5 2 12 3 ∧
    (1 / 2 : ℚ) < multCodeRate 3 3 11 4 := by
  have h1 : Nat.choose 6 2 = 15 := by decide
  have h2 : Nat.choose 3 2 = 3 := by decide
  have h3 : Nat.choose 14 2 = 91 := by decide
  have h4 : Nat.choose 4 2 = 6 := by decide
  have h5 : Nat.choose 14 3 = 364 := by decide
  have h6 : Nat.choose 6 3 = 20 := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold multCodeRate; norm_num [h1, h2]
  · unfold multCodeRate; norm_num [h3, h4]
  · unfold multCodeRate; norm_num [h5, h6]

/-- Computable jet-weight check on `𝔽₃²` (`q = 3, m = 2, s = 2`) for the explicit univariate-in-`x₀`
codeword `(x₀ - 1)² (x₀ - 2)²` of degree `4` (attaining the sharp DKSS minimum weight `3` out of `9`
points, since `x₀ ∈ {1, 2}` vanish to order `2` while `x₀ = 0` has value `1 ≠ 0`), contrasted with
the `d = 6 = s · q` guard-violating polynomial `(x₀³ - x₀)²` (weight `0`). -/
theorem decide_f3_mult2_weight_and_guard_witness :
    let valGood : ZMod 3 → ZMod 3 := fun x => (x - 1) ^ 2 * (x - 2) ^ 2
    let derivGood : ZMod 3 → ZMod 3 := fun x =>
      2 * (x - 1) * (x - 2) ^ 2 + (x - 1) ^ 2 * (2 * (x - 2))
    let valBad : ZMod 3 → ZMod 3 := fun x => (x ^ 3 - x) ^ 2
    let derivBad : ZMod 3 → ZMod 3 := fun x => 2 * (x ^ 3 - x) * (3 * x ^ 2 - 1)
    ((Finset.univ.filter (fun p : ZMod 3 × ZMod 3 =>
        valGood p.1 ≠ 0 ∨ derivGood p.1 ≠ 0)).card = 3) ∧
    ((Finset.univ.filter (fun p : ZMod 3 × ZMod 3 =>
        valBad p.1 ≠ 0 ∨ derivBad p.1 ≠ 0)).card = 0) := by
  decide

end ConcreteWitnesses

end PNP.MultivariateMultiplicityCodeCore
