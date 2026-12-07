/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ag05DivisionFreeHenselAndAlgNWCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Algebraic Hardness ↔ Black-Box PIT Equivalence, Sharpness, and Concrete Witnesses (Agrawal 2005)

This module synthesizes the bidirectional equivalence of Manindra Agrawal, *"Proving Lower Bounds
Via Pseudo-random Generators"*, *25th FSTTCS 2005*, LNCS 3821, pp. 92–105
(`doi:10.1007/11590156_6`), proves explicit quantitative and family-level corollaries, and
establishes sharpness witnesses verified by Lean's kernel `decide` tactic.

1. **Quantitative Bounds and Bidirectional Equivalence (`ag05_algebraic_hardness_pit_equivalence`):**
   - Direction 1 (`HSG ⇒ Hard Multilinear Polynomial`): any hitting set of size `s < 2^n` for
     `Circ(n, d, S)` (`n ≤ d`) yields a nonzero multilinear polynomial `Q` (`deg ≤ n`) vanishing
     on the hitting set and escaping every circuit of size `≤ S`.
   - Direction 2 (`Hard Multilinear Polynomial ⇒ Algebraic NW HSG`): over any characteristic-zero
     field (in particular `ℚ`), any multilinear `f(y_1, ..., y_m)` escaping size
     `ag05HardnessThreshold n m a d sP` turns any combinatorial design `D : AlgNWDesign n t m a`
     into a black-box hitting set of size `(d * m + 1)^t` hitting `Circ(n, d, sP)`.
   - Family-level bidirectional equivalence (`ag05_bidirectional_family_equivalence`) and explicit
     polynomial-overhead verification for `ag05HenselBound`.
2. **Sharpness and Kernel-Verified `decide` Witnesses:**
   - **Characteristic-`p` Separability Barrier:** Proves symbolically that `Q(T, y) = T^p - y`
     and `(T - y)^p` over `ZMod p` have identically zero first Hasse derivative `H_1 Q = 0`,
     explaining why characteristic zero (or separability `H_1 Q ≠ 0`) is necessary for Hensel
     root extraction, accompanied by a concrete `ZMod 2` `decide` witness.
   - **Kernel Vanishing Witness (`s = 3 < 2^2 = 4`) and Boolean-Cube Sharpness (`s = 4`):**
     Exhibits the explicit multilinear polynomial `Q(x_0, x_1) = 1 - x_0 - x_1 + x_0 x_1`
     vanishing on `{(1, 0), (0, 1), (1, 1)} ⊂ ℚ^2` (`eval (0, 0) Q = 1 ≠ 0`, verified by `decide`),
     and proves sharpness at `s = 2^2 = 4`: every multilinear polynomial in `ℚ[x_0, x_1]`
     vanishing on `{0, 1}^2` is identically zero.
   - **Concrete Division-Free Hensel Convergence Witness (`t = 0, 1, 2`):**
     Traces `Q(T, y) = (T - (1 + y + y^2)) * (1 + y * T)` step-by-step from `g_0 = 1` through
     `g_1 = 1 + y + 2y^2 + y^3` to `g_2 = 1 + y + y^2 - y^3 - 2y^4 - 3y^5 - 3y^6 - y^7`,
     verifying `g_t - f ≡ 0 (mod y^{t+1})` and `truncDeg 2 g_2 = f` both by `decide` on exact
     rational coefficient vectors and symbolically via `henselIter`.
   - **Concrete Combinatorial Design Witness (`(n=3, t=3, m=2, a=1)`):**
     Verified by `decide` on the 3-block triangle design `{{0, 1}, {1, 2}, {0, 2}}`.
-/

namespace PNP.Ag05HardnessPITEquivalenceAndSharpnessTheorem

open MvPolynomial
open PNP.Ag05AlgCircuitAndHSGLowerBoundCore
open PNP.Ag05DivisionFreeHenselAndAlgNWCore

/-! ## Section 1: Quantitative Corollaries and Unified Bidirectional Equivalence -/

/-- Canonical `(d * m + 1)^t`-point algebraic Nisan–Wigderson hitting set over a
characteristic-zero field `𝔽`, built on `natGrid 𝔽 (d * m) = {0, 1, ..., d * m}`. -/
noncomputable def algNWCanonicalHSG {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] [DecidableEq 𝔽]
    {n t m a : ℕ} (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (d : ℕ) :
    Fin ((d * m + 1) ^ t) → (Fin n → 𝔽) :=
  let S := natGrid 𝔽 (d * m)
  let hcard : S.card ^ t = (d * m + 1) ^ t := by rw [card_natGrid]
  fun idx => algNWHittingSet D f S (idx.cast hcard.symm)

/-- Direction 2 instantiated on the canonical natural-number grid `{0, 1, ..., d * m}`:
any hard multilinear polynomial `f` produces an explicit `(d * m + 1)^t`-point black-box
hitting set for `Circ(n, d, sP)`. -/
theorem ag05_hard_poly_implies_canonical_nw_hsg
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] [DecidableEq 𝔽] {n t m a d sP : ℕ}
    (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽) (hfml : IsMultilinear f)
    (hhard : ¬∃ C : AlgCircuit 𝔽 m, C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold n m a d sP) :
    IsHittingSet d sP (algNWCanonicalHSG D f d) := by
  intro P hCirc hPne
  set S := natGrid 𝔽 (d * m)
  have hS : d * m < S.card := by
    rw [card_natGrid]; exact Nat.lt_succ_self _
  have hHSG := ag05_hard_poly_implies_alg_nw_hsg D f hfml hhard S hS
  obtain ⟨idx, hidx⟩ := hHSG P hCirc hPne
  have hcard : S.card ^ t = (d * m + 1) ^ t := by rw [card_natGrid]
  refine ⟨idx.cast hcard, ?_⟩
  unfold algNWCanonicalHSG
  simpa using hidx

/-- Explicit polynomial-growth upper bound on `ag05HenselBound m D sQ`:
for all `m, D, sQ : ℕ`, `ag05HenselBound m D sQ` is bounded by an explicit degree-3 polynomial
in `m`, degree-2 in `D`, and linear in `sQ`. -/
theorem ag05HenselBound_poly_upper (m D sQ : ℕ) :
    ag05HenselBound m D sQ ≤
      3 * m + (m + 1 + m * (3 * (m + 1) + sQ * ((D + 1) * (2 * D + 3)) + 2)) *
        ((m + 1) * (2 * m + 3)) + (m + 2) := by
  unfold ag05HenselBound
  dsimp only
  omega

/-- Monotonicity of `ag05HenselBound` in `sQ` and `D`. -/
theorem ag05HenselBound_mono {m D₁ D₂ sQ₁ sQ₂ : ℕ} (hD : D₁ ≤ D₂) (hs : sQ₁ ≤ sQ₂) :
    ag05HenselBound m D₁ sQ₁ ≤ ag05HenselBound m D₂ sQ₂ := by
  unfold ag05HenselBound
  dsimp only
  have hd : (D₁ + 1) * (2 * D₁ + 3) ≤ (D₂ + 1) * (2 * D₂ + 3) :=
    Nat.mul_le_mul (Nat.add_le_add_right hD 1) (by omega)
  have hmul1 : sQ₁ * ((D₁ + 1) * (2 * D₁ + 3)) ≤ sQ₂ * ((D₂ + 1) * (2 * D₂ + 3)) :=
    Nat.mul_le_mul hs hd
  have hmul2 : m * (3 * (m + 1) + sQ₁ * ((D₁ + 1) * (2 * D₁ + 3)) + 2) ≤
      m * (3 * (m + 1) + sQ₂ * ((D₂ + 1) * (2 * D₂ + 3)) + 2) :=
    Nat.mul_le_mul_left m (by omega)
  have hmul3 :
      (m + 1 + m * (3 * (m + 1) + sQ₁ * ((D₁ + 1) * (2 * D₁ + 3)) + 2)) *
          ((m + 1) * (2 * m + 3)) ≤
      (m + 1 + m * (3 * (m + 1) + sQ₂ * ((D₂ + 1) * (2 * D₂ + 3)) + 2)) *
          ((m + 1) * (2 * m + 3)) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Monotonicity of `ag05HardnessThreshold` in `sP`, `d`, `n`, and `a`. -/
theorem ag05HardnessThreshold_mono {n₁ n₂ m a₁ a₂ d₁ d₂ sP₁ sP₂ : ℕ}
    (hn : n₁ ≤ n₂) (ha : a₁ ≤ a₂) (hd : d₁ ≤ d₂) (hs : sP₁ ≤ sP₂) :
    ag05HardnessThreshold n₁ m a₁ d₁ sP₁ ≤ ag05HardnessThreshold n₂ m a₂ d₂ sP₂ := by
  unfold ag05HardnessThreshold
  apply ag05HenselBound_mono
  · exact Nat.mul_le_mul_right _ hd
  · have hpow : 2 ^ a₁ ≤ 2 ^ a₂ := Nat.pow_le_pow_right (by omega) ha
    have hmul : n₁ * (3 * 2 ^ a₁ + 1) ≤ n₂ * (3 * 2 ^ a₂ + 1) :=
      Nat.mul_le_mul hn (by omega)
    omega

/-- **Exponential-Lower-Bound Instantiation of Direction 1 (`ag05_small_hsg_implies_exp_lb`):**
If a hitting set `H` of size `s < 2^n` hits all nonzero `n`-variate polynomials of degree `≤ n`
computed by circuits of size `≤ S` (for instance `S = 2^(n / 4)` when `s = poly(n)`), then
there exists an explicit nonzero multilinear polynomial `Q` (`totalDegree ≤ n`) vanishing on
`H` whose circuit complexity strictly exceeds `S`. -/
theorem ag05_small_hsg_implies_exp_lb {𝔽 : Type*} [Field 𝔽] {n S s : ℕ}
    (H : Fin s → (Fin n → 𝔽)) (hHSG : IsHittingSet n S H) (hs : s < 2 ^ n) :
    ∃ Q : MvPolynomial (Fin n) 𝔽,
      Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
        (∀ i : Fin s, MvPolynomial.eval (H i) Q = 0) ∧
        ∀ C : AlgCircuit 𝔽 n, C.evalPoly = Q → S < C.size := by
  obtain ⟨Q, hQne, hQml, hQdeg, hQvan, hQhard⟩ :=
    ag05_hsg_implies_hard_multilinear_poly H hHSG hs le_rfl
  refine ⟨Q, hQne, hQml, hQdeg, hQvan, ?_⟩
  intro C hCe
  by_contra hle
  exact hQhard ⟨C, hCe, by omega⟩

/-- **Flagship Bidirectional Equivalence Package (`ag05_algebraic_hardness_pit_equivalence`):**
Bundles the complete algebraic hardness ↔ black-box PIT equivalence of Agrawal (2005) over any
characteristic-zero field `𝔽`:
1. **Direction 1 (`HSG ⇒ Hard Multilinear Polynomial`):** Any hitting set of size `s < 2^n` for
   `Circ(n, d, S)` (`n ≤ d`) yields a nonzero multilinear polynomial `Q` vanishing on `H` and
   requiring circuit size `> S`.
2. **Direction 2 (`Hard Multilinear Polynomial ⇒ Algebraic NW HSG`):** Any multilinear
   `f(y_1, ..., y_m)` escaping size `ag05HardnessThreshold n m a d sP` turns any design
   `D : AlgNWDesign n t m a` into an explicit `(d * m + 1)^t`-point black-box hitting set for
   `Circ(n, d, sP)`.
3. **Division-Free Hensel Reconstruction:** Any nonzero annihilating circuit `Q(T, y)` of size
   `≤ sQ` and degree `≤ D` for `f` (`deg f ≤ m`) compiles `f` into an explicit circuit of size
   `≤ ag05HenselBound m D sQ`.
4. **Strassen Homogenization:** Every circuit `C` compiles to a degree-`≤ D` truncated circuit
   of size `≤ C.size * ((D + 1) * (2 * D + 3)) + (D + 2)`. -/
theorem ag05_algebraic_hardness_pit_equivalence
    (𝔽 : Type*) [Field 𝔽] [CharZero 𝔽] [DecidableEq 𝔽] :
    -- (1) Direction 1: Black-box HSG (`s < 2^n`) ⇒ hard multilinear polynomial
    (∀ {n d S s : ℕ} (H : Fin s → (Fin n → 𝔽)),
      IsHittingSet d S H → s < 2 ^ n → n ≤ d →
      ∃ Q : MvPolynomial (Fin n) 𝔽,
        Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
          (∀ i : Fin s, MvPolynomial.eval (H i) Q = 0) ∧
          ¬∃ C : AlgCircuit 𝔽 n, C.evalPoly = Q ∧ C.size ≤ S) ∧
    -- (2) Direction 2: Hard multilinear polynomial ⇒ algebraic NW HSG of size `(d * m + 1)^t`
    (∀ {n t m a d sP : ℕ} (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) 𝔽),
      IsMultilinear f →
      (¬∃ C : AlgCircuit 𝔽 m, C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold n m a d sP) →
      IsHittingSet d sP (algNWCanonicalHSG D f d)) ∧
    -- (3) Division-free Hensel + minimal derivative + shift reconstruction
    (∀ {m D sQ : ℕ} (Q : AlgCircuit 𝔽 (m + 1)) (f : MvPolynomial (Fin m) 𝔽),
      f.totalDegree ≤ m → Q.evalPoly ≠ 0 → Q.evalPoly.totalDegree ≤ D →
      Q.size ≤ sQ → substT f Q.evalPoly = 0 →
      ∃ C : AlgCircuit 𝔽 m, C.evalPoly = f ∧ C.size ≤ ag05HenselBound m D sQ) ∧
    -- (4) Strassen homogeneous component extraction
    (∀ {n : ℕ} (D : ℕ) (C : AlgCircuit 𝔽 n),
      (homogTruncCircuit D C).evalPoly = truncDeg D C.evalPoly ∧
      (homogTruncCircuit D C).size ≤ C.size * ((D + 1) * (2 * D + 3)) + (D + 2)) :=
  ⟨fun H hHSG hs hnd => ag05_hsg_implies_hard_multilinear_poly H hHSG hs hnd,
   fun D f hfml hhard => ag05_hard_poly_implies_canonical_nw_hsg D f hfml hhard,
   fun Q f hfdeg hQne hQdeg hQsize hroot =>
     ag05_nonzero_annihilator_gives_small_circuit Q f hfdeg hQne hQdeg hQsize hroot,
   fun D C => ⟨homogTruncCircuit_evalPoly D C, homogTruncCircuit_size_le D C⟩⟩

/-- **Family-Level Bidirectional Equivalence (`ag05_bidirectional_family_equivalence`):**
Uniform family statement over `ℚ`:
- Any family of hitting sets `(H_n)` of size `s(n) < 2^n` for `Circ(n, d(n), S(n))` (`n ≤ d(n)`)
  yields a family of nonzero multilinear polynomials `(Q_n)` escaping circuit size `S(n)`.
- Conversely, any family of designs `(D_n)` and hard multilinear polynomials `(f_n)` escaping
  `ag05HardnessThreshold` yields a family of explicit `(d(n) * m(n) + 1)^(t(n))`-point hitting
  sets for `Circ(n, d(n), sP(n))`. -/
theorem ag05_bidirectional_family_equivalence :
    (∀ (d S s : ℕ → ℕ) (H : ∀ n, Fin (s n) → (Fin n → ℚ)),
      (∀ n, IsHittingSet (d n) (S n) (H n)) →
      (∀ n, s n < 2 ^ n) →
      (∀ n, n ≤ d n) →
      ∀ n, ∃ Q : MvPolynomial (Fin n) ℚ,
        Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
          (∀ i : Fin (s n), MvPolynomial.eval (H n i) Q = 0) ∧
          ¬∃ C : AlgCircuit ℚ n, C.evalPoly = Q ∧ C.size ≤ S n) ∧
    (∀ (t m a d sP : ℕ → ℕ)
        (D : ∀ n, AlgNWDesign n (t n) (m n) (a n))
        (f : ∀ n, MvPolynomial (Fin (m n)) ℚ),
      (∀ n, IsMultilinear (f n)) →
      (∀ n, ¬∃ C : AlgCircuit ℚ (m n),
        C.evalPoly = f n ∧ C.size ≤ ag05HardnessThreshold n (m n) (a n) (d n) (sP n)) →
      ∀ n, IsHittingSet (d n) (sP n) (algNWCanonicalHSG (D n) (f n) (d n))) :=
  ⟨fun _ _ _ H hHSG hs hnd n =>
     ag05_hsg_implies_hard_multilinear_poly (H n) (hHSG n) (hs n) (hnd n),
   fun _ _ _ _ _ D f hml hhard n =>
     ag05_hard_poly_implies_canonical_nw_hsg (D n) (f n) (hml n) (hhard n)⟩

/-! ## Section 2: Sharpness Witness 1 — Characteristic-`p` Separability Failure (`ZMod p` & `ZMod 2`) -/

/-- Auxiliary lemma: `hasseDerivT 1 (P ^ (k + 1)) = (k + 1) * P ^ k * hasseDerivT 1 P` for every
`P : MvPolynomial (Fin (m + 1)) 𝔽` and `k : ℕ`. -/
theorem hasseDerivT_one_pow {𝔽 : Type*} [CommSemiring 𝔽] {m : ℕ}
    (P : MvPolynomial (Fin (m + 1)) 𝔽) :
    ∀ k : ℕ, hasseDerivT 1 (P ^ (k + 1)) =
      C ((k + 1 : ℕ) : 𝔽) * P ^ k * hasseDerivT 1 P
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, hasseDerivT_mul, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
    simp only [Nat.sub_zero, Nat.sub_self, hasseDerivT_zero]
    rw [hasseDerivT_one_pow P k]
    rw [show ((k + 1 + 1 : ℕ) : 𝔽) = ((k + 1 : ℕ) : 𝔽) + 1 by push_cast; ring, map_add, map_one]
    ring

/-- **Symbolic Characteristic-`p` Separability Failure (`ag05_char_p_hasseDeriv_vanishes`):**
In characteristic `p ≥ 1` (`ZMod p`), the first Hasse derivative of `T^p - y` vanishes
identically (`H_1 (T^p - y) = 0`), and similarly for the root-bearing inseparable polynomial
`(T - y)^p` (`substT y ((T - y)^p) = 0` yet `H_1 ((T - y)^p) = 0`). This demonstrates why
characteristic zero (or separability `H_1 Q ≠ 0`) is essential for Hensel lifting. -/
theorem ag05_char_p_hasseDeriv_vanishes (p : ℕ) (hp : 1 ≤ p) :
    hasseDerivT 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ p - X 1) = 0 ∧
    hasseDerivT 1 (((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) - X 1) ^ p) = 0 ∧
    substT (X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod p))
      (((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) - X 1) ^ p) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hchar : ((k + 1 : ℕ) : ZMod (k + 1)) = 0 := ZMod.natCast_self (k + 1)
  have hpow1 : hasseDerivT 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod (k + 1))) ^ (k + 1)) = 0 := by
    rw [hasseDerivT_one_pow, hchar, map_zero, zero_mul, zero_mul]
  have hsub : hasseDerivT 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod (k + 1))) ^ (k + 1) - X 1) =
      hasseDerivT 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod (k + 1))) ^ (k + 1)) -
        hasseDerivT 1 (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod (k + 1))) := by
    unfold hasseDerivT
    rw [map_sub, Polynomial.coeff_sub]
  have hX1 : hasseDerivT 1 (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod (k + 1))) = 0 := by
    simpa using hasseDerivT_X_succ (𝔽 := ZMod (k + 1)) (m := 1) 1 0
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub, hpow1, hX1, sub_zero]
  · rw [hasseDerivT_one_pow, hchar, map_zero, zero_mul, zero_mul]
  · rw [map_pow, map_sub, substT_X_zero]
    have h1 : substT (X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod (k + 1)))
        (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod (k + 1))) = X (0 : Fin 1) := by
      simpa using substT_X_succ (X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod (k + 1))) 0
    rw [h1, sub_self, zero_pow (Nat.succ_ne_zero k)]

/-- Concrete evaluator for `Q(T, y) = T^2 - y` and its formal `T`-derivative `2 * T` over `ZMod 2`. -/
def char2InsepEval (T y : ZMod 2) : ZMod 2 := T ^ 2 - y

/-- Concrete formal `T`-derivative `2 * T` of `T^2 - y` over `ZMod 2`. -/
def char2InsepDeriv (T _y : ZMod 2) : ZMod 2 := (2 : ZMod 2) * T

/-- Concrete evaluator for `(T - y)^2` over `ZMod 2` (annihilates `f(y) = y` with zero derivative). -/
def char2RootInsepEval (T y : ZMod 2) : ZMod 2 := (T - y) ^ 2

/-- Concrete formal `T`-derivative `2 * (T - y)` of `(T - y)^2` over `ZMod 2`. -/
def char2RootInsepDeriv (T y : ZMod 2) : ZMod 2 := (2 : ZMod 2) * (T - y)

/-- **Kernel `decide` Witness — Characteristic-2 Separability Failure (`ag05_char2_separability_witness_decide`):**
Directly verifies by finite case exhaustion (`decide`) over `ZMod 2` that:
1. `T^2 - y` is nonzero (e.g., at `(0, 1)` it evaluates to `1`), yet its `T`-derivative vanishes
   at every `(T, y) ∈ (ZMod 2)^2`;
2. `(T - y)^2` annihilates `T = y` everywhere (`char2RootInsepEval y y = 0`), is nonzero off the
   diagonal (`char2RootInsepEval 1 0 = 1`), yet its `T`-derivative `2 * (T - y)` vanishes
   identically on `(ZMod 2)^2`. -/
theorem ag05_char2_separability_witness_decide :
    char2InsepEval 0 1 ≠ 0 ∧
    (∀ T y : ZMod 2, char2InsepDeriv T y = 0) ∧
    (∀ y : ZMod 2, char2RootInsepEval y y = 0) ∧
    char2RootInsepEval 1 0 ≠ 0 ∧
    (∀ T y : ZMod 2, char2RootInsepDeriv T y = 0) := by
  decide

/-! ## Section 3: Sharpness Witness 2 — Kernel Vanishing (`s = 3 < 2^2 = 4`) & Cube Sharpness (`s = 4`) -/

/-- Three explicit integer points in `ℤ^2` (embedded in `ℚ^2`): `(1, 0)`, `(0, 1)`, and `(1, 1)`. -/
def witnessPoints3Z : Fin 3 → (Fin 2 → ℤ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]

/-- Three explicit points in `ℚ^2`: `(1, 0)`, `(0, 1)`, and `(1, 1)`. -/
def witnessPoints3 : Fin 3 → (Fin 2 → ℚ) :=
  fun i j => (witnessPoints3Z i j : ℚ)

/-- Concrete integer multilinear evaluator `c₀ + c₁ x₀ + c₂ x₁ + c₃ x₀ x₁` on `ℤ^2`. -/
def evalMultilinear2Z (c₀ c₁ c₂ c₃ : ℤ) (x : Fin 2 → ℤ) : ℤ :=
  c₀ + c₁ * x 0 + c₂ * x 1 + c₃ * (x 0 * x 1)

/-- **Kernel `decide` Witness — Multilinear Kernel Vanishing on `s = 3 < 2^2` Points
(`ag05_kernel_vanishing_witness_decide`):**
The explicit 4-monomial multilinear polynomial `Q(x₀, x₁) = 1 - x₀ - x₁ + x₀ x₁` vanishes at
all 3 points `(1, 0), (0, 1), (1, 1)` of `witnessPoints3Z` and evaluates to `1 ≠ 0` at `(0, 0)`. -/
theorem ag05_kernel_vanishing_witness_decide :
    (∀ i : Fin 3, evalMultilinear2Z 1 (-1) (-1) 1 (witnessPoints3Z i) = 0) ∧
    evalMultilinear2Z 1 (-1) (-1) 1 ![0, 0] = 1 := by
  decide

/-- Symbolic `MvPolynomial (Fin 2) ℚ` counterpart of the 3-point vanishing witness
`Q(x₀, x₁) = 1 - x₀ - x₁ + x₀ x₁`. -/
noncomputable def witnessKernelPoly : MvPolynomial (Fin 2) ℚ :=
  C 1 - X 0 - X 1 + X 0 * X 1

/-- **Symbolic Verification of the 3-Point Kernel Witness (`ag05_kernel_vanishing_witness_poly`):**
`witnessKernelPoly` is nonzero, multilinear, has total degree `≤ 2`, vanishes on all 3 points of
`witnessPoints3`, and therefore cannot be computed by any `AlgCircuit ℚ 2` in any class hit by
`witnessPoints3`. -/
theorem ag05_kernel_vanishing_witness_poly :
    witnessKernelPoly ≠ 0 ∧
    IsMultilinear witnessKernelPoly ∧
    witnessKernelPoly.totalDegree ≤ 2 ∧
    (∀ i : Fin 3, MvPolynomial.eval (witnessPoints3 i) witnessKernelPoly = 0) ∧
    (∀ S : ℕ, IsHittingSet 2 S witnessPoints3 →
      ¬∃ C : AlgCircuit ℚ 2, C.evalPoly = witnessKernelPoly ∧ C.size ≤ S) := by
  have hne : witnessKernelPoly ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℚ)) h0
    simp [witnessKernelPoly] at hev
  have hml : IsMultilinear witnessKernelPoly := by
    have heq : witnessKernelPoly =
        monomial (subsetExp (∅ : Finset (Fin 2))) (1 : ℚ) +
        monomial (subsetExp ({0} : Finset (Fin 2))) (-1 : ℚ) +
        monomial (subsetExp ({1} : Finset (Fin 2))) (-1 : ℚ) +
        monomial (subsetExp ({0, 1} : Finset (Fin 2))) (1 : ℚ) := by
      have h0 : (monomial (subsetExp (∅ : Finset (Fin 2))) (1 : ℚ)) = C 1 := by
        rw [monomial_subsetExp_eq_prod, Finset.prod_empty, map_one]
      have h1 : (monomial (subsetExp ({0} : Finset (Fin 2))) (-1 : ℚ)) = C (-1) * X 0 := by
        rw [← Finset.prod_singleton (f := fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℚ)) 0,
            ← monomial_subsetExp_eq_prod, C_mul_monomial, mul_one]
      have h2 : (monomial (subsetExp ({1} : Finset (Fin 2))) (-1 : ℚ)) = C (-1) * X 1 := by
        rw [← Finset.prod_singleton (f := fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℚ)) 1,
            ← monomial_subsetExp_eq_prod, C_mul_monomial, mul_one]
      have h12 : (monomial (subsetExp ({0, 1} : Finset (Fin 2))) (1 : ℚ)) = X 0 * X 1 := by
        rw [monomial_subsetExp_eq_prod, Finset.prod_pair (by decide)]
      rw [h0, h1, h2, h12]
      unfold witnessKernelPoly
      simp only [map_neg, map_one]
      ring
    apply isMultilinear_of_support_subset
    rw [heq]
    intro d hd
    have hmem : d ∈ ({subsetExp (∅ : Finset (Fin 2)),
        subsetExp ({0} : Finset (Fin 2)),
        subsetExp ({1} : Finset (Fin 2)),
        subsetExp ({0, 1} : Finset (Fin 2))} : Finset (Fin 2 →₀ ℕ)) := by
      have h1 := support_add hd
      rcases Finset.mem_union.mp h1 with h123 | h4
      · rcases Finset.mem_union.mp (support_add h123) with h12 | h3
        · rcases Finset.mem_union.mp (support_add h12) with h1' | h2'
          · have := Finset.mem_singleton.mp (support_monomial_subset h1')
            simp [this]
          · have := Finset.mem_singleton.mp (support_monomial_subset h2')
            simp [this]
        · have := Finset.mem_singleton.mp (support_monomial_subset h3)
          simp [this]
      · have := Finset.mem_singleton.mp (support_monomial_subset h4)
        simp [this]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    unfold multilinearMonomials
    rcases hmem with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hdeg : witnessKernelPoly.totalDegree ≤ 2 := hml.totalDegree_le
  have hvan : ∀ i : Fin 3, MvPolynomial.eval (witnessPoints3 i) witnessKernelPoly = 0 := by
    intro i
    fin_cases i <;> simp [witnessKernelPoly, witnessPoints3, witnessPoints3Z]
  refine ⟨hne, hml, hdeg, hvan, ?_⟩
  intro S hHSG ⟨C, hCe, hCs⟩
  obtain ⟨i, hi⟩ := hHSG witnessKernelPoly ⟨hdeg, C, hCe, hCs⟩ hne
  exact hi (hvan i)

/-- The 4 Boolean-cube points `{0, 1}^2 ⊂ ℚ^2`, demonstrating sharpness of the threshold `s < 2^n`. -/
def boolCube2 : Fin 4 → (Fin 2 → ℚ)
  | 0 => ![0, 0]
  | 1 => ![1, 0]
  | 2 => ![0, 1]
  | 3 => ![1, 1]

/-- **Sharpness at `s = 2^2 = 4` (`ag05_boolean_cube_sharpness_s4`):**
When `s = 2^2 = 4` (violating `s < 2^n`), NO nonzero multilinear polynomial in `ℚ[x_0, x_1]`
vanishes on `boolCube2`: every multilinear polynomial vanishing on `{0, 1}^2` is identically zero. -/
theorem ag05_boolean_cube_sharpness_s4 (P : MvPolynomial (Fin 2) ℚ) (hml : IsMultilinear P)
    (hvan : ∀ i : Fin 4, MvPolynomial.eval (boolCube2 i) P = 0) :
    P = 0 := by
  -- Express `P` in the 4-element multilinear basis and solve the triangular evaluation system.
  let c00 := P.coeff (subsetExp (∅ : Finset (Fin 2)))
  let c10 := P.coeff (subsetExp ({0} : Finset (Fin 2)))
  let c01 := P.coeff (subsetExp ({1} : Finset (Fin 2)))
  let c11 := P.coeff (subsetExp ({0, 1} : Finset (Fin 2)))
  have hdecomp : P = C c00 + C c10 * X 0 + C c01 * X 1 + C c11 * (X 0 * X 1) := by
    ext d
    have hRHS : (C c00 + C c10 * X 0 + C c01 * X 1 + C c11 * (X 0 * X 1) :
        MvPolynomial (Fin 2) ℚ) =
        monomial (subsetExp (∅ : Finset (Fin 2))) c00 +
        monomial (subsetExp ({0} : Finset (Fin 2))) c10 +
        monomial (subsetExp ({1} : Finset (Fin 2))) c01 +
        monomial (subsetExp ({0, 1} : Finset (Fin 2))) c11 := by
      have h0 : (monomial (subsetExp (∅ : Finset (Fin 2))) c00) = C c00 := by
        rw [← mul_one (C c00), ← Finset.prod_empty (f := fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℚ)),
            ← monomial_subsetExp_eq_prod, C_mul_monomial, mul_one]
      have h1 : (monomial (subsetExp ({0} : Finset (Fin 2))) c10) = C c10 * X 0 := by
        rw [← Finset.prod_singleton (f := fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℚ)) 0,
            ← monomial_subsetExp_eq_prod, C_mul_monomial, mul_one]
      have h2 : (monomial (subsetExp ({1} : Finset (Fin 2))) c01) = C c01 * X 1 := by
        rw [← Finset.prod_singleton (f := fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℚ)) 1,
            ← monomial_subsetExp_eq_prod, C_mul_monomial, mul_one]
      have h12 : (monomial (subsetExp ({0, 1} : Finset (Fin 2))) c11) = C c11 * (X 0 * X 1) := by
        rw [← Finset.prod_pair (f := fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℚ)) (by decide),
            ← monomial_subsetExp_eq_prod, C_mul_monomial, mul_one]
      rw [h0, h1, h2, h12]
    rw [hRHS]
    by_cases hd : d ∈ P.support
    · have h0le : d 0 ≤ 1 := hml d hd 0
      have h1le : d 1 ≤ 1 := hml d hd 1
      have hsub_eq : ∀ A : Finset (Fin 2),
          (d 0 = if (0 : Fin 2) ∈ A then 1 else 0) →
          (d 1 = if (1 : Fin 2) ∈ A then 1 else 0) → d = subsetExp A := by
        intro A ha0 ha1; ext i; fin_cases i <;> simp [ha0, ha1]
      have hne01 : subsetExp (∅ : Finset (Fin 2)) ≠ subsetExp ({0} : Finset (Fin 2)) :=
        fun h => by have := subsetExp_injective 2 h; exact (by decide : (∅ : Finset (Fin 2)) ≠ {0}) this
      have hne02 : subsetExp (∅ : Finset (Fin 2)) ≠ subsetExp ({1} : Finset (Fin 2)) :=
        fun h => by have := subsetExp_injective 2 h; exact (by decide : (∅ : Finset (Fin 2)) ≠ {1}) this
      have hne03 : subsetExp (∅ : Finset (Fin 2)) ≠ subsetExp ({0, 1} : Finset (Fin 2)) :=
        fun h => by have := subsetExp_injective 2 h; exact (by decide : (∅ : Finset (Fin 2)) ≠ {0, 1}) this
      have hne12 : subsetExp ({0} : Finset (Fin 2)) ≠ subsetExp ({1} : Finset (Fin 2)) :=
        fun h => by have := subsetExp_injective 2 h; exact (by decide : ({0} : Finset (Fin 2)) ≠ {1}) this
      have hne13 : subsetExp ({0} : Finset (Fin 2)) ≠ subsetExp ({0, 1} : Finset (Fin 2)) :=
        fun h => by have := subsetExp_injective 2 h; exact (by decide : ({0} : Finset (Fin 2)) ≠ {0, 1}) this
      have hne23 : subsetExp ({1} : Finset (Fin 2)) ≠ subsetExp ({0, 1} : Finset (Fin 2)) :=
        fun h => by have := subsetExp_injective 2 h; exact (by decide : ({1} : Finset (Fin 2)) ≠ {0, 1}) this
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0le with h00 | h01 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1le with h10 | h11
      · have hd_eq := hsub_eq ∅ (by simp [h00]) (by simp [h10])
        rw [hd_eq]
        simp [coeff_monomial, c00, hne01.symm, hne02.symm, hne03.symm]
      · have hd_eq := hsub_eq {1} (by simp [h00]) (by simp [h11])
        rw [hd_eq]
        simp [coeff_monomial, c01, hne02, hne12, hne23.symm]
      · have hd_eq := hsub_eq {0} (by simp [h01]) (by simp [h10])
        rw [hd_eq]
        simp [coeff_monomial, c10, hne01, hne12.symm, hne13.symm]
      · have hd_eq := hsub_eq {0, 1} (by simp [h01]) (by simp [h11])
        rw [hd_eq]
        simp [coeff_monomial, c11, hne03, hne13, hne23]
    · have hP0 : P.coeff d = 0 := notMem_support_iff.mp hd
      have hadd3 :
          (monomial (subsetExp (∅ : Finset (Fin 2))) c00 +
            monomial (subsetExp ({0} : Finset (Fin 2))) c10 +
            monomial (subsetExp ({1} : Finset (Fin 2))) c01 +
            monomial (subsetExp ({0, 1} : Finset (Fin 2))) c11).coeff d =
          (monomial (subsetExp (∅ : Finset (Fin 2))) c00).coeff d +
            (monomial (subsetExp ({0} : Finset (Fin 2))) c10).coeff d +
            (monomial (subsetExp ({1} : Finset (Fin 2))) c01).coeff d +
            (monomial (subsetExp ({0, 1} : Finset (Fin 2))) c11).coeff d := by simp
      rw [hadd3, hP0]
      simp only [coeff_monomial, c00, c10, c01, c11]
      split_ifs <;> simp_all
  have hv0 := hvan 0
  have hv1 := hvan 1
  have hv2 := hvan 2
  have hv3 := hvan 3
  rw [hdecomp] at hv0 hv1 hv2 hv3
  simp [boolCube2] at hv0 hv1 hv2 hv3
  have hc00 : c00 = 0 := hv0
  have hc10 : c10 = 0 := by linarith
  have hc01 : c01 = 0 := by linarith
  have hc11 : c11 = 0 := by linarith
  rw [hdecomp, hc00, hc10, hc01, hc11]
  simp

/-! ## Section 4: Sharpness Witness 3 — Concrete Division-Free Hensel Convergence (`t = 0, 1, 2`) -/

/-- Truncated univariate polynomial addition on integer coefficient vectors `Fin 8 → ℤ`. -/
def polyAddZ (a b : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => a i + b i

/-- Truncated univariate polynomial subtraction on integer coefficient vectors `Fin 8 → ℤ`. -/
def polySubZ (a b : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => a i - b i

/-- Truncated univariate polynomial multiplication modulo `y^8` on `Fin 8 → ℤ`. -/
def polyMulZ (a b : Fin 8 → ℤ) : Fin 8 → ℤ := fun k =>
  ∑ j ∈ Finset.range (k.val + 1),
    if hj : j < 8 then
      if hkj : k.val - j < 8 then a ⟨j, hj⟩ * b ⟨k.val - j, hkj⟩ else 0
    else 0

/-- Target polynomial `f(y) = 1 + y + y^2` as a degree-`≤ 7` integer coefficient vector. -/
def witnessTargetVec : Fin 8 → ℤ
  | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0

/-- Indeterminate `y` as a degree-`≤ 7` integer coefficient vector. -/
def witnessYVec : Fin 8 → ℤ
  | 1 => 1 | _ => 0

/-- Constant polynomial `1` as a degree-`≤ 7` integer coefficient vector. -/
def witnessOneVec : Fin 8 → ℤ
  | 0 => 1 | _ => 0

/-- Evaluates the nonlinear annihilator `Q(T, y) = (T - (1 + y + y^2)) * (1 + y * T)` modulo `y^8`. -/
def witnessQEvalVec (g : Fin 8 → ℤ) : Fin 8 → ℤ :=
  polyMulZ (polySubZ g witnessTargetVec) (polyAddZ witnessOneVec (polyMulZ witnessYVec g))

/-- One division-free Hensel step `g_{t+1} = g_t - Q(g_t, y)` (since `c = (∂Q/∂T)(1, 0) = 1`). -/
def witnessHenselStepVec (g : Fin 8 → ℤ) : Fin 8 → ℤ :=
  polySubZ g (witnessQEvalVec g)

/-- Degree-`≤ 2` truncation of a coefficient vector `Fin 8 → ℤ`. -/
def witnessTrunc2Vec (g : Fin 8 → ℤ) : Fin 8 → ℤ :=
  fun i => if i.val ≤ 2 then g i else 0

/-- **Kernel `decide` Witness — Division-Free Hensel Convergence (`ag05_hensel_witness_decide`):**
Verifies step-by-step by `decide` on exact integer polynomial arithmetic (embedding identically
into `ℚ[y]`) that starting from `g_0 = 1`:
1. `g_0 - f` vanishes at degree `< 1` (`mod y^1`),
2. `g_1 = g_0 - Q(g_0, y) = 1 + y + 2 y^2 + y^3` satisfies `g_1 - f ≡ 0 (mod y^2)`,
3. `g_2 = g_1 - Q(g_1, y) = 1 + y + y^2 - y^3 - 2y^4 - 3y^5 - 3y^6 - y^7` satisfies
   `g_2 - f ≡ 0 (mod y^3)`,
4. Degree-`≤ 2` truncation `truncDeg 2 g_2` recovers `f(y) = 1 + y + y^2` identically! -/
theorem ag05_hensel_witness_decide :
    let g0 := witnessOneVec
    let g1 := witnessHenselStepVec g0
    let g2 := witnessHenselStepVec g1
    (∀ i : Fin 8, i.val < 1 → polySubZ g0 witnessTargetVec i = 0) ∧
    (∀ i : Fin 8, i.val < 2 → polySubZ g1 witnessTargetVec i = 0) ∧
    (∀ i : Fin 8, i.val < 3 → polySubZ g2 witnessTargetVec i = 0) ∧
    (∀ i : Fin 8, witnessTrunc2Vec g2 i = witnessTargetVec i) := by
  decide

/-- Symbolic target polynomial `f(y) = 1 + y + y^2` in `MvPolynomial (Fin 1) ℚ`. -/
noncomputable def witnessTargetPoly : MvPolynomial (Fin 1) ℚ :=
  C 1 + X 0 + X 0 ^ 2

/-- Symbolic nonlinear annihilator `Q(T, y) = (T - (1 + y + y^2)) * (1 + y * T)` in
`MvPolynomial (Fin 2) ℚ`. -/
noncomputable def witnessAnnihilatorPoly : MvPolynomial (Fin 2) ℚ :=
  (X 0 - (C 1 + X 1 + X 1 ^ 2)) * (C 1 + X 1 * X 0)

/-- **Symbolic Division-Free Hensel Witness (`ag05_hensel_witness_symbolic`):**
Proves symbolically via `henselIter` and `truncDeg_henselIter_eq` from
`Ag05DivisionFreeHenselAndAlgNWCore` that `witnessAnnihilatorPoly` annihilates
`witnessTargetPoly`, has `(H_1 Q)(f(0), 0) = 1 ≠ 0`, converges modulo `⟨y⟩^{t+1}` at every
step `t`, and recovers `witnessTargetPoly` exactly after `2` steps and degree-`≤ 2` truncation. -/
theorem ag05_hensel_witness_symbolic :
    substT witnessTargetPoly witnessAnnihilatorPoly = 0 ∧
    MvPolynomial.eval 0 (substT witnessTargetPoly (hasseDerivT 1 witnessAnnihilatorPoly)) = 1 ∧
    (∀ t : ℕ, MinDegGe (t + 1) (henselIter witnessAnnihilatorPoly 1 1 t - witnessTargetPoly)) ∧
    truncDeg 2 (henselIter witnessAnnihilatorPoly 1 1 2) = witnessTargetPoly := by
  have h1 : substT witnessTargetPoly (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = X 0 := by
    exact substT_X_succ witnessTargetPoly (0 : Fin 1)
  have hroot : substT witnessTargetPoly witnessAnnihilatorPoly = 0 := by
    unfold witnessAnnihilatorPoly
    simp only [map_mul, map_sub, map_add, map_pow, substT_X_zero, substT_C, h1]
    unfold witnessTargetPoly
    ring
  have hd1 : hasseDerivT 1 witnessAnnihilatorPoly =
      (C 1 + X 1 * X 0) + (X 0 - (C 1 + X 1 + X 1 ^ 2)) * X 1 := by
    unfold witnessAnnihilatorPoly
    rw [hasseDerivT_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add]
    simp only [Nat.sub_zero, Nat.sub_self, hasseDerivT_zero]
    have hX0 : hasseDerivT 1 (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) = 1 := by
      rw [hasseDerivT_X_zero]; simp
    have hX1 : hasseDerivT 1 (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = 0 := by
      simpa using hasseDerivT_X_succ (𝔽 := ℚ) (m := 1) 1 0
    have hC1 : hasseDerivT 1 (C (1 : ℚ) : MvPolynomial (Fin 2) ℚ) = 0 := by
      rw [hasseDerivT_C]; simp
    have hX1sq : hasseDerivT 1 ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2) = 0 := by
      rw [sq, hasseDerivT_mul, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add]
      simp [hasseDerivT_zero, hX1]
    have hA : hasseDerivT 1 (X (0 : Fin 2) - (C (1 : ℚ) + X 1 + X 1 ^ 2)) = 1 := by
      have hsub : hasseDerivT 1 (X (0 : Fin 2) - (C (1 : ℚ) + X 1 + X 1 ^ 2)) =
          hasseDerivT 1 (X (0 : Fin 2)) - hasseDerivT 1 (C (1 : ℚ) + X 1 + X 1 ^ 2) := by
        unfold hasseDerivT; rw [map_sub, Polynomial.coeff_sub]
      rw [hsub, hasseDerivT_add, hasseDerivT_add, hX0, hC1, hX1, hX1sq]
      ring
    have hB : hasseDerivT 1 (C (1 : ℚ) + X (1 : Fin 2) * X 0) = X 1 := by
      rw [hasseDerivT_add, hC1, zero_add, hasseDerivT_mul, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp [hasseDerivT_zero, hX0, hX1]
    rw [hA, hB]
    ring
  have hc : MvPolynomial.eval 0 (substT witnessTargetPoly (hasseDerivT 1 witnessAnnihilatorPoly)) = 1 := by
    rw [hd1]
    simp only [map_add, map_mul, map_sub, map_pow, substT_C, substT_X_zero, h1]
    simp [witnessTargetPoly]
  have hf0 : MvPolynomial.eval 0 witnessTargetPoly = 1 := by
    simp [witnessTargetPoly]
  have hfdeg : witnessTargetPoly.totalDegree ≤ 2 := by
    unfold witnessTargetPoly
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
      · simp
      · refine le_trans (totalDegree_monomial_le (Finsupp.single (0 : Fin 1) 1) (1 : ℚ)) ?_
        simp
    · refine le_trans (totalDegree_pow _ _) ?_
      have h1 : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ).totalDegree ≤ 1 := by
        refine le_trans (totalDegree_monomial_le (Finsupp.single (0 : Fin 1) 1) (1 : ℚ)) ?_
        simp
      omega
  have hconv := henselIter_minDegGe_sub witnessAnnihilatorPoly witnessTargetPoly hroot
    (by rw [hc]; norm_num)
  rw [hf0, hc] at hconv
  refine ⟨hroot, hc, hconv, ?_⟩
  exact truncDeg_eq_of_minDegGe_sub (hconv 2) hfdeg

/-! ## Section 5: Concrete `(3, 3, 2, 1)` Combinatorial Design Witness (`decide`) -/

/-- Concrete `(n=3, t=3, m=2, a=1)` triangle design on `Fin 3`: blocks `{0, 1}`, `{1, 2}`, `{0, 2}`. -/
def triangleDesign : AlgNWDesign 3 3 2 1 where
  sets
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  card_eq i := by fin_cases i <;> decide
  inter_le i j hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- Verification by `decide` that every pair of distinct blocks in `triangleDesign` overlaps
in exactly `1` coordinate. -/
theorem ag05_triangleDesign_witness_decide :
    (∀ i : Fin 3, (triangleDesign.sets i).card = 2) ∧
    (∀ i j : Fin 3, i ≠ j → (triangleDesign.sets i ∩ triangleDesign.sets j).card = 1) := by
  decide

/-! ## Section 6: Universal Multilinear Upper Bound, Matching HSG Size Lower Bound, and Circuit Sharpness -/

/-- Every multilinear `n`-variate polynomial over a commutative semiring `𝔽` is computed by an
explicit algebraic DAG circuit of size at most `n + 3 * 2^n + 1` (via `buildMultilinearOnList`). -/
theorem ag05_universal_multilinear_circuit_upper_bound {𝔽 : Type*} [CommSemiring 𝔽] {n : ℕ}
    (P : MvPolynomial (Fin n) 𝔽) (hml : IsMultilinear P) :
    ∃ C : AlgCircuit 𝔽 n, C.evalPoly = P ∧ C.size ≤ n + 3 * 2 ^ n + 1 := by
  let G₀ := AlgDAG.varDAG 𝔽 n
  let varWires : Fin n → Fin G₀.numGates := fun i => ⟨i.val, i.isLt⟩
  let L : List (Fin n) := List.finRange n
  have hnd : L.Nodup := List.nodup_finRange n
  have hlen : L.length = n := List.length_finRange
  let res := buildMultilinearOnList G₀ varWires L P
  refine ⟨res.dag.toCircuit res.out, ?_, ?_⟩
  · unfold AlgCircuit.evalPoly AlgDAG.toCircuit
    exact buildMultilinearOnList_eval G₀ varWires
      (fun i => AlgDAG.evalWire_varDAG i i.isLt) L hnd P hml
      (fun _ _ i _ => List.mem_finRange i)
  · unfold AlgCircuit.size AlgDAG.toCircuit
    have hnum := buildMultilinearOnList_numGates_le G₀ varWires L P
    have hG0 : G₀.numGates = n := rfl
    rw [hlen, hG0] at hnum
    exact hnum

/-- **Matching Hitting-Set Size Lower Bound (`ag05_hsg_size_lower_bound_ge_two_pow`):**
Any black-box hitting set `H : Fin s → (Fin n → 𝔽)` for `Circ(n, d, S)` with `n ≤ d` and
`n + 3 * 2^n + 1 ≤ S` MUST satisfy `2^n ≤ s`. This matches the `s < 2^n` hypothesis of Direction 1
tightly and proves that hitting sets for all multilinear circuits cannot be compressed below `2^n`. -/
theorem ag05_hsg_size_lower_bound_ge_two_pow {𝔽 : Type*} [Field 𝔽] {n d S s : ℕ}
    (H : Fin s → (Fin n → 𝔽)) (hHSG : IsHittingSet d S H)
    (hnd : n ≤ d) (hS : n + 3 * 2 ^ n + 1 ≤ S) :
    2 ^ n ≤ s := by
  by_contra hlt
  have hs : s < 2 ^ n := by omega
  obtain ⟨Q, _, hQml, _, _, hQhard⟩ :=
    ag05_hsg_implies_hard_multilinear_poly H hHSG hs hnd
  obtain ⟨C, hCe, hCs⟩ := ag05_universal_multilinear_circuit_upper_bound Q hQml
  exact hQhard ⟨C, hCe, le_trans hCs hS⟩

/-- Explicit `3`-gate algebraic circuit computing `X_k - C a` (`k : Fin n`, `a : 𝔽`). -/
def linearHyperplaneCircuit {𝔽 : Type*} [Ring 𝔽] {n : ℕ} (k : Fin n) (a : 𝔽) :
    AlgCircuit 𝔽 n where
  numGates := 3
  gate
    | ⟨0, _⟩ => .var k
    | ⟨1, _⟩ => .const (-a)
    | ⟨2, _⟩ => .add ⟨0, by dsimp; omega⟩ ⟨1, by dsimp; omega⟩
  out := ⟨2, by omega⟩

/-- `linearHyperplaneCircuit k a` has exact size `3`. -/
theorem linearHyperplaneCircuit_size {𝔽 : Type*} [Ring 𝔽] {n : ℕ} (k : Fin n) (a : 𝔽) :
    (linearHyperplaneCircuit k a).size = 3 := rfl

/-- `linearHyperplaneCircuit k a` computes `X k - C a`. -/
theorem linearHyperplaneCircuit_evalPoly {𝔽 : Type*} [CommRing 𝔽] {n : ℕ} (k : Fin n) (a : 𝔽) :
    (linearHyperplaneCircuit k a).evalPoly = X k - C a := by
  let G := (linearHyperplaneCircuit k a).toAlgDAG
  have h0 : G.evalWire 0 (by show 0 < 3; omega) = X k := by rw [AlgDAG.evalWire_eq]; rfl
  have h1 : G.evalWire 1 (by show 1 < 3; omega) = C (-a) := by rw [AlgDAG.evalWire_eq]; rfl
  change G.evalWire 2 (by show 2 < 3; omega) = X k - C a
  rw [AlgDAG.evalWire_eq]
  change G.evalWire 0 (by show 0 < 3; omega) + G.evalWire 1 (by show 1 < 3; omega) = X k - C a
  rw [h0, h1, map_neg, sub_eq_add_neg]

/-- **Hyperplane Non-Hitting Sharpness (`ag05_hyperplane_fails_hitting_set`):**
Any candidate point set `H : Fin s → (Fin n → 𝔽)` whose `k`-th coordinate is constant (`H i k = a`)
cannot be a hitting set for `Circ(n, d, S)` whenever `1 ≤ d` and `3 ≤ S` (over any nontrivial
commutative ring `𝔽`), because the `3`-gate linear circuit `X_k - C a` vanishes on `H`. -/
theorem ag05_hyperplane_fails_hitting_set {𝔽 : Type*} [CommRing 𝔽] [Nontrivial 𝔽]
    {n d S s : ℕ} (H : Fin s → (Fin n → 𝔽)) (k : Fin n) (a : 𝔽)
    (hconst : ∀ i : Fin s, H i k = a) (hd : 1 ≤ d) (hS : 3 ≤ S) :
    ¬IsHittingSet d S H := by
  intro hHSG
  let P : MvPolynomial (Fin n) 𝔽 := X k - C a
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) 𝔽 => p.coeff (Finsupp.single k 1)) h0
    have hcX : (X k : MvPolynomial (Fin n) 𝔽).coeff (Finsupp.single k 1) = 1 := by
      rw [coeff_X]; simp
    have hcC : (C a : MvPolynomial (Fin n) 𝔽).coeff (Finsupp.single k 1) = 0 := by
      rw [coeff_C]
      have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single k 1 := by
        intro heq
        have hk := congrArg (fun d : Fin n →₀ ℕ => d k) heq
        simp at hk
      simp [hne]
    rw [MvPolynomial.coeff_sub, hcX, hcC, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hPdeg : P.totalDegree ≤ d := by
    refine le_trans (totalDegree_sub _ _) ?_
    refine max_le ?_ ?_
    · refine le_trans (totalDegree_monomial_le (Finsupp.single k 1) (1 : 𝔽)) ?_
      simpa using hd
    · simp [totalDegree_C]
  have hCirc : HasAlgCircuit d S P :=
    ⟨hPdeg, linearHyperplaneCircuit k a, linearHyperplaneCircuit_evalPoly k a, by
      rw [linearHyperplaneCircuit_size]; exact hS⟩
  obtain ⟨i, hi⟩ := hHSG P hCirc hPne
  apply hi
  simp [P, hconst i]

/-- Concrete `8`-gate algebraic circuit computing `witnessKernelPoly = (1 - x_0) * (1 - x_1)`
over `ℚ`. -/
def witnessKernelCircuit : AlgCircuit ℚ 2 where
  numGates := 8
  gate
    | ⟨0, _⟩ => .const 1
    | ⟨1, _⟩ => .var 0
    | ⟨2, _⟩ => .scale (-1) ⟨1, by dsimp; omega⟩
    | ⟨3, _⟩ => .add ⟨0, by dsimp; omega⟩ ⟨2, by dsimp; omega⟩
    | ⟨4, _⟩ => .var 1
    | ⟨5, _⟩ => .scale (-1) ⟨4, by dsimp; omega⟩
    | ⟨6, _⟩ => .add ⟨0, by dsimp; omega⟩ ⟨5, by dsimp; omega⟩
    | ⟨7, _⟩ => .mul ⟨3, by dsimp; omega⟩ ⟨6, by dsimp; omega⟩
  out := ⟨7, by omega⟩

/-- `witnessKernelCircuit` has exact size `8`. -/
theorem witnessKernelCircuit_size : witnessKernelCircuit.size = 8 := rfl

/-- `witnessKernelCircuit` computes `witnessKernelPoly = 1 - x_0 - x_1 + x_0 x_1`. -/
theorem witnessKernelCircuit_evalPoly :
    witnessKernelCircuit.evalPoly = witnessKernelPoly := by
  let G := witnessKernelCircuit.toAlgDAG
  have h0 : G.evalWire 0 (by show 0 < 8; omega) = C 1 := by rw [AlgDAG.evalWire_eq]; rfl
  have h1 : G.evalWire 1 (by show 1 < 8; omega) = X 0 := by rw [AlgDAG.evalWire_eq]; rfl
  have h2 : G.evalWire 2 (by show 2 < 8; omega) = C (-1) * X 0 := by
    rw [AlgDAG.evalWire_eq]; change C (-1) * G.evalWire 1 (by show 1 < 8; omega) = _; rw [h1]
  have h3 : G.evalWire 3 (by show 3 < 8; omega) = C 1 + C (-1) * X 0 := by
    rw [AlgDAG.evalWire_eq]
    change G.evalWire 0 (by show 0 < 8; omega) + G.evalWire 2 (by show 2 < 8; omega) = _
    rw [h0, h2]
  have h4 : G.evalWire 4 (by show 4 < 8; omega) = X 1 := by rw [AlgDAG.evalWire_eq]; rfl
  have h5 : G.evalWire 5 (by show 5 < 8; omega) = C (-1) * X 1 := by
    rw [AlgDAG.evalWire_eq]; change C (-1) * G.evalWire 4 (by show 4 < 8; omega) = _; rw [h4]
  have h6 : G.evalWire 6 (by show 6 < 8; omega) = C 1 + C (-1) * X 1 := by
    rw [AlgDAG.evalWire_eq]
    change G.evalWire 0 (by show 0 < 8; omega) + G.evalWire 5 (by show 5 < 8; omega) = _
    rw [h0, h5]
  change G.evalWire 7 (by show 7 < 8; omega) = witnessKernelPoly
  rw [AlgDAG.evalWire_eq]
  change G.evalWire 3 (by show 3 < 8; omega) * G.evalWire 6 (by show 6 < 8; omega) = witnessKernelPoly
  rw [h3, h6]
  unfold witnessKernelPoly
  simp only [map_neg, map_one]
  ring

/-- **Sharp `3` vs `4` Hitting-Set Separation on `ℚ^2` (`ag05_witness3_vs_boolCube2_sharpness`):**
1. The `3`-point set `witnessPoints3` is NOT a hitting set for `Circ(2, 2, 8)` (witnessed by the
   `8`-gate circuit `witnessKernelCircuit`),
2. The `4`-point Boolean cube `boolCube2` DOES hit every nonzero multilinear polynomial in
   `ℚ[x_0, x_1]` (in particular every nonzero multilinear circuit of arbitrary size). -/
theorem ag05_witness3_vs_boolCube2_sharpness :
    ¬IsHittingSet 2 8 witnessPoints3 ∧
    (∀ P : MvPolynomial (Fin 2) ℚ, IsMultilinear P → P ≠ 0 →
      ∃ i : Fin 4, MvPolynomial.eval (boolCube2 i) P ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro hHSG
    exact (ag05_kernel_vanishing_witness_poly.2.2.2.2 8 hHSG)
      ⟨witnessKernelCircuit, witnessKernelCircuit_evalPoly, le_rfl⟩
  · intro P hml hPne
    by_contra hnone
    push Not at hnone
    exact hPne (ag05_boolean_cube_sharpness_s4 P hml hnone)

/-- Concrete `11`-gate algebraic circuit computing the nonlinear annihilator
`witnessAnnihilatorPoly = (T - (1 + y + y^2)) * (1 + y * T)` in `MvPolynomial (Fin 2) ℚ`. -/
def witnessAnnihilatorCircuit : AlgCircuit ℚ 2 where
  numGates := 11
  gate
    | ⟨0, _⟩ => .const 1
    | ⟨1, _⟩ => .var 0
    | ⟨2, _⟩ => .var 1
    | ⟨3, _⟩ => .mul ⟨2, by dsimp; omega⟩ ⟨2, by dsimp; omega⟩
    | ⟨4, _⟩ => .add ⟨0, by dsimp; omega⟩ ⟨2, by dsimp; omega⟩
    | ⟨5, _⟩ => .add ⟨4, by dsimp; omega⟩ ⟨3, by dsimp; omega⟩
    | ⟨6, _⟩ => .scale (-1) ⟨5, by dsimp; omega⟩
    | ⟨7, _⟩ => .add ⟨1, by dsimp; omega⟩ ⟨6, by dsimp; omega⟩
    | ⟨8, _⟩ => .mul ⟨2, by dsimp; omega⟩ ⟨1, by dsimp; omega⟩
    | ⟨9, _⟩ => .add ⟨0, by dsimp; omega⟩ ⟨8, by dsimp; omega⟩
    | ⟨10, _⟩ => .mul ⟨7, by dsimp; omega⟩ ⟨9, by dsimp; omega⟩
  out := ⟨10, by omega⟩

/-- `witnessAnnihilatorCircuit` has exact size `11`. -/
theorem witnessAnnihilatorCircuit_size : witnessAnnihilatorCircuit.size = 11 := rfl

/-- `witnessAnnihilatorCircuit` computes `witnessAnnihilatorPoly`. -/
theorem witnessAnnihilatorCircuit_evalPoly :
    witnessAnnihilatorCircuit.evalPoly = witnessAnnihilatorPoly := by
  let G := witnessAnnihilatorCircuit.toAlgDAG
  have h0 : G.evalWire 0 (by show 0 < 11; omega) = C 1 := by rw [AlgDAG.evalWire_eq]; rfl
  have h1 : G.evalWire 1 (by show 1 < 11; omega) = X 0 := by rw [AlgDAG.evalWire_eq]; rfl
  have h2 : G.evalWire 2 (by show 2 < 11; omega) = X 1 := by rw [AlgDAG.evalWire_eq]; rfl
  have h3 : G.evalWire 3 (by show 3 < 11; omega) = X 1 * X 1 := by
    rw [AlgDAG.evalWire_eq]
    change G.evalWire 2 (by show 2 < 11; omega) * G.evalWire 2 (by show 2 < 11; omega) = _
    rw [h2]
  have h4 : G.evalWire 4 (by show 4 < 11; omega) = C 1 + X 1 := by
    rw [AlgDAG.evalWire_eq]
    change G.evalWire 0 (by show 0 < 11; omega) + G.evalWire 2 (by show 2 < 11; omega) = _
    rw [h0, h2]
  have h5 : G.evalWire 5 (by show 5 < 11; omega) = (C 1 + X 1) + X 1 * X 1 := by
    rw [AlgDAG.evalWire_eq]
    change G.evalWire 4 (by show 4 < 11; omega) + G.evalWire 3 (by show 3 < 11; omega) = _
    rw [h4, h3]
  have h6 : G.evalWire 6 (by show 6 < 11; omega) = C (-1) * ((C 1 + X 1) + X 1 * X 1) := by
    rw [AlgDAG.evalWire_eq]
    change C (-1) * G.evalWire 5 (by show 5 < 11; omega) = _
    rw [h5]
  have h7 : G.evalWire 7 (by show 7 < 11; omega) = X 0 + C (-1) * ((C 1 + X 1) + X 1 * X 1) := by
    rw [AlgDAG.evalWire_eq]
    change G.evalWire 1 (by show 1 < 11; omega) + G.evalWire 6 (by show 6 < 11; omega) = _
    rw [h1, h6]
  have h8 : G.evalWire 8 (by show 8 < 11; omega) = X 1 * X 0 := by
    rw [AlgDAG.evalWire_eq]
    change G.evalWire 2 (by show 2 < 11; omega) * G.evalWire 1 (by show 1 < 11; omega) = _
    rw [h2, h1]
  have h9 : G.evalWire 9 (by show 9 < 11; omega) = C 1 + X 1 * X 0 := by
    rw [AlgDAG.evalWire_eq]
    change G.evalWire 0 (by show 0 < 11; omega) + G.evalWire 8 (by show 8 < 11; omega) = _
    rw [h0, h8]
  change G.evalWire 10 (by show 10 < 11; omega) = witnessAnnihilatorPoly
  rw [AlgDAG.evalWire_eq]
  change G.evalWire 7 (by show 7 < 11; omega) * G.evalWire 9 (by show 9 < 11; omega) =
    witnessAnnihilatorPoly
  rw [h7, h9]
  unfold witnessAnnihilatorPoly
  simp only [map_neg, map_one]
  ring

/-- **End-to-End Concrete Hensel Circuit Extraction (`ag05_concrete_hensel_circuit_extraction`):**
Feeds `witnessAnnihilatorCircuit` (`11` gates) directly into `ag05_division_free_hensel_circuit`
(at degree `2`, `m = 1` shifted by `2` iterations) to produce a verified explicit `AlgCircuit ℚ 1`
computing `f(y) = 1 + y + y^2` with concrete numeric size bound `≤ 592`. -/
theorem ag05_concrete_hensel_circuit_extraction :
    ∃ C : AlgCircuit ℚ 1,
      C.evalPoly = witnessTargetPoly ∧ C.size ≤ 592 := by
  let C := homogTruncCircuit 2 (henselIterCircuit witnessAnnihilatorCircuit 1 1 2)
  refine ⟨C, ?_, ?_⟩
  · dsimp only [C]
    rw [homogTruncCircuit_evalPoly, henselIterCircuit_evalPoly, witnessAnnihilatorCircuit_evalPoly]
    exact ag05_hensel_witness_symbolic.2.2.2
  · dsimp only [C]
    have h1 := homogTruncCircuit_size_le 2 (henselIterCircuit witnessAnnihilatorCircuit 1 1 2)
    have h2 := henselIterCircuit_size_le witnessAnnihilatorCircuit 1 1 2
    rw [witnessAnnihilatorCircuit_size] at h2
    omega

/-! ## Section 7: Closure, Monotonicity, and Design Combinators -/

/-- `HasAlgCircuit` is monotone in both the degree bound `d` and the circuit size bound `S`. -/
theorem hasAlgCircuit_mono {𝔽 : Type*} [CommSemiring 𝔽] {n d₁ d₂ S₁ S₂ : ℕ}
    {P : MvPolynomial (Fin n) 𝔽} (hd : d₁ ≤ d₂) (hS : S₁ ≤ S₂) (h : HasAlgCircuit d₁ S₁ P) :
    HasAlgCircuit d₂ S₂ P :=
  ⟨le_trans h.1 hd, let ⟨C, hCe, hCs⟩ := h.2; ⟨C, hCe, le_trans hCs hS⟩⟩

/-- `IsHittingSet` is antitone in both the degree bound `d` and the circuit size bound `S`. -/
theorem isHittingSet_anti {𝔽 : Type*} [CommSemiring 𝔽] {n s d₁ d₂ S₁ S₂ : ℕ}
    {H : Fin s → (Fin n → 𝔽)} (hd : d₁ ≤ d₂) (hS : S₁ ≤ S₂) (h : IsHittingSet d₂ S₂ H) :
    IsHittingSet d₁ S₁ H :=
  fun P hCirc hPne => h P (hasAlgCircuit_mono hd hS hCirc) hPne

/-- Truncate an `AlgNWDesign n t m a` to its first `n' ≤ n` blocks. -/
def AlgNWDesign.take {n' n t m a : ℕ} (D : AlgNWDesign n t m a) (hn : n' ≤ n) :
    AlgNWDesign n' t m a where
  sets i := D.sets ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  card_eq i := D.card_eq ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  inter_le _ _ hij :=
    D.inter_le _ _ (fun h => hij (Fin.ext (congrArg (fun x : Fin n => x.val) h)))

/-- Weaken the pairwise overlap parameter of an `AlgNWDesign` from `a` to any `a' ≥ a`. -/
def AlgNWDesign.monoInter {n t m a a' : ℕ} (D : AlgNWDesign n t m a) (ha : a ≤ a') :
    AlgNWDesign n t m a' where
  sets := D.sets
  card_eq := D.card_eq
  inter_le i j hij := le_trans (D.inter_le i j hij) ha

/-- Explicit disjoint `(n, n * m, m, 0)`-design partitioning `Fin (n * m)` into `n` disjoint blocks
of size `m` (`a = 0`, zero overlap). -/
def disjointDesign (n m : ℕ) : AlgNWDesign n (n * m) m 0 where
  sets i := Finset.univ.image (fun r : Fin m =>
    ⟨i.val * m + r.val, by
      have hi := i.isLt
      have hr := r.isLt
      have hmul : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
      nlinarith⟩)
  card_eq i := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact Fin.ext (by omega)
  inter_le i j hij := by
    have hempty :
        (Finset.univ.image (fun r : Fin m =>
          (⟨i.val * m + r.val, by
            have hi := i.isLt; have hr := r.isLt
            have hmul : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
            nlinarith⟩ : Fin (n * m))) ∩
         Finset.univ.image (fun r : Fin m =>
          (⟨j.val * m + r.val, by
            have hj := j.isLt; have hr := r.isLt
            have hmul : (j.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m hj
            nlinarith⟩ : Fin (n * m)))) = ∅ := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
      have h1 := congrArg Fin.val hr₁
      have h2 := congrArg Fin.val hr₂
      dsimp only at h1 h2
      have heq : i.val * m + r₁.val = j.val * m + r₂.val := h1.trans h2.symm
      have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.isLt
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hlt1 := r₁.isLt
      have hlt2 := r₂.isLt
      rcases lt_or_gt_of_ne hij_val with hlt | hgt
      · have hle : (i.val + 1) * m ≤ j.val * m := Nat.mul_le_mul_right m hlt
        nlinarith
      · have hle : (j.val + 1) * m ≤ i.val * m := Nat.mul_le_mul_right m hgt
        nlinarith
    rw [hempty, Finset.card_empty]

end PNP.Ag05HardnessPITEquivalenceAndSharpnessTheorem
