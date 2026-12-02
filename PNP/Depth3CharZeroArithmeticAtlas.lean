/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShpilkaWigdersonDepth3CircuitCore
import PNP.SWPartialDerivativeLinearRankCore
import PNP.ShpilkaWigdersonQuadraticDepth3LB
import PNP.PartialDerivativeDepth3BarrierAtlas
import PNP.UnrestrictedHomogDepth4Atlas

/-!
# Depth-3 Characteristic-Zero Arithmetic Circuit Complexity Atlas

This capstone synthesis atlas unifies our mechanization of Amir Shpilka and Avi Wigderson
(*Depth-3 Arithmetic Circuits over Fields of Characteristic Zero*, *Comput. Complex.* **10**(1):1–27,
2001, `doi:10.1007/pl00001609`; conf. *CCC* 1999, `doi:10.1109/ccc.1999.766267`) with the adjacent
homogeneous depth-3, homogenization, and unrestricted depth-4 algebraic complexity modules in `PNP`:

1. **Ben-Or `O(n²)` Upper Bound & Shpilka–Wigderson Affine Partial-Derivative Linear Rank Core
   (`Section 1`, `benOr_and_sw_pd_rank_suite`):**
   - Ben-Or's Lagrange-interpolation `SigmaPiSigma` upper bound for every `esym F n d` over every
     characteristic-zero field `[Field F] [CharZero F]` (`size = n + 1`, bottom product wires
     `n * (n + 1)`, total size `(n + 1)^2`, gate count `(n + 1)^2 + 1`), alongside Newton's
     `O(n)`-size degree-2 construction and exact constant/linear boundary circuits (`d = 0, 1`).
   - Iterative linear-form gate elimination (`sw_circuit_partition_after_elim`) paired with full-rank
     partial-derivative dimension lower bounds (`sw_esym_affine_pdDimEq_lb`,
     `Nat.choose (n - 2 * (n - m)) k ≤ pdDimEq F k (substLinearForm φ (esym F n d))`) and the
     characteristic-zero homogeneous vanishing codimension bound `n + 3 ≤ 3 * (n - m) + 2 * d`
     (`sw_esym_homog_vanish_codim_lb`).
2. **Unconditional `Θ(n²)` Non-Homogeneous `ΣΠΣ` Lower Bounds & Exponential Homogenization Gap
   (`Section 2`, `esym_unrestricted_quadratic_suite`):**
   - Every unrestricted non-homogeneous `ΣΠΣ` circuit over `[Field F] [CharZero F]` computing
     `esym F n d` (`2 ≤ d < n`) requires `d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C`
     (`sw_esym_unrestricted_depth3_lb`), yielding `n ^ 2 ≤ 640 * W(C)` for `d = ⌊n / 2⌋`
     (`sw_esym_half_quadratic_depth3_lb`) and matching Ben-Or's `O(n²)` upper bound
     (`esym_half_depth3_tight_theta_n_sq`).
   - Sharp exponential homogeneous vs. quadratic non-homogeneous depth-3 separation
     (`sw_homog_exp_vs_nonhomog_theta_n_sq`): homogeneous `ΣΠΣ` circuits require `2^{Ω(d)}`
     size whereas non-homogeneous `ΣΠΣ` circuits achieve tight `Θ(d²)`.
3. **Bounded-Bottom-Fan-In `Det_n` / `Perm_n` `Ω(n³ / (b (log S)²))` & Algebraic Circuit Context
   (`Section 3`, `bounded_bottom_det_perm_and_context_suite`):**
   - Over **every** field `[Field F]` (arbitrary characteristic), any `SigmaPiSigma F (n * n)` circuit
     of bottom fan-in at most `b ≥ 1` computing `detPoly F n` or `permPoly F n` satisfies either
     exponential top fan-in `2 ^ (n / 12) ≤ C.size` or super-quadratic bottom wire complexity
     `n ^ 3 ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * W(C)` and unified total-size lower
     bound `n ^ 3 ≤ 22000000 * b * (Nat.log 2 (S + 2)) ^ 2 * (S + 1)` (breaking `Ω(N)` where
     `N = n²` whenever `b = o(n / (log n)²)`).
   - Links directly to the published Nisan–Wigderson homogeneous depth-3 / GKKS / Baur–Strassen /
     Raz multilinear atlas (`nisan_wigderson_depth3_partial_derivative_grand_atlas`) and Kumar–Saraf
     unrestricted homogeneous depth-4 atlas (`unrestricted_homog_depth4_grand_atlas`).
4. **Grand Synthesis Capstone (`Section 4`, `shpilka_wigderson_depth3_char_zero_grand_atlas`):**
   - Conjoins all pillars into a single standalone theorem.

## Scope & Open Frontier
All results in this atlas are unconditional and mechanized with the standard three Lean axioms. Over
unrestricted non-homogeneous `ΣΠΣ` circuits, the quadratic `Ω(n²)` (`Θ(n²)`) characterization proved
here governs `ESym^d_n` over `CharZero` fields, and the super-quadratic `Ω(n³ / (b (log S)²))` lower
bound for `Det_n` and `Perm_n` requires the explicit bottom fan-in bound `HasBottomFanInBound b C`;
breaking the quadratic `Ω(N)` (`Ω(n²)`) barrier for **unbounded-bottom-fan-in** non-homogeneous
`ΣΠΣ` circuits computing `Det_n`, `Perm_n`, or any explicit `N`-variate polynomial remains open and
is not claimed here.
-/

namespace PNP.Depth3CharZeroArithmeticAtlas

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.SWPartialDerivativeLinearRankCore
open PNP.ShpilkaWigdersonQuadraticDepth3LB
open PNP.PartialDerivativeDepth3BarrierAtlas
open PNP.UnrestrictedHomogDepth4Atlas

/-! ## Section 1: Ben-Or `O(n²)` Upper Bound & SW Partial-Derivative Linear Rank Suite -/

/-- **Ben-Or Upper Bound & Shpilka–Wigderson Linear Rank Suite (`benOr_and_sw_pd_rank_suite`):**
1. **Ben-Or's Complete `O(n²)` Non-Homogeneous `ΣΠΣ` Upper Bound:** Over `[Field F] [CharZero F]`,
   every `esym F n d` admits a `SigmaPiSigma F n` circuit of size `n + 1`, bottom wires
   `n * (n + 1)`, total size `(n + 1) ^ 2`, and gate count `(n + 1) ^ 2 + 1`.
2. **Low-Degree Witnesses:** `newtonESym2Circuit` (`3 * (n + 1)` total size for `d = 2`) plus exact
   `d = 0, 1` boundary circuits (`esym0Circuit`, `esym1Circuit`).
3. **Affine Partial-Derivative Rank Core (`sw_esym_affine_pdDimEq_lb`):** Over `[Field F] [CharZero F]`,
   under any affine substitution preserving `m` linearly independent coordinates,
   `Nat.choose (n - 2 * (n - m)) k ≤ pdDimEq F k (substLinearForm φ (esym F n d))`.
4. **Homogeneous Vanishing Codimension Bound (`sw_esym_homog_vanish_codim_lb`):** Over
   `[Field F] [CharZero F]`, vanishing of `esym F n d` (`2 ≤ d ≤ n`) on an `m`-dimensional linear
   subspace forces `n + 3 ≤ 3 * (n - m) + 2 * d`. -/
theorem benOr_and_sw_pd_rank_suite :
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] (n d : Nat),
      ∃ C : SigmaPiSigma F n,
        C.toMvPoly = esym F n d ∧
        C.size = n + 1 ∧
        sigmaPiSigmaBottomProdWires C = n * (n + 1) ∧
        sigmaPiSigmaTotalSize C = (n + 1) ^ 2 ∧
        sigmaPiSigmaGateCount C = (n + 1) ^ 2 + 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] (n : Nat),
      (newtonESym2Circuit F n).toMvPoly = esym F n 2 ∧
      sigmaPiSigmaTotalSize (newtonESym2Circuit F n) = 3 * (n + 1) ∧
      (esym0Circuit F n).toMvPoly = esym F n 0 ∧
      (esym1Circuit F n).toMvPoly = esym F n 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] {n m d k : Nat}
      (freeIdx : Fin m ↪ Fin n) (φ : Fin n → LinearForm F m),
      (∀ j : Fin m, φ (freeIdx j) = varLinearForm F j) →
      n - m ≤ n - d → 2 * k + 2 * (n - m) ≤ d → d ≤ n →
      Nat.choose (n - 2 * (n - m)) k ≤ pdDimEq F k (substLinearForm φ (esym F n d))) ∧
    (∀ (F : Type) [Field F] [CharZero F] {n m d : Nat},
      2 ≤ d → d ≤ n →
      ∀ (freeIdx : Fin m ↪ Fin n) (φ : Fin n → LinearForm F m),
      (∀ j : Fin m, φ (freeIdx j) = varLinearForm F j) →
      substLinearForm (linearFormHomogPart φ) (esym F n d) = 0 →
      n + 3 ≤ 3 * (n - m) + 2 * d) := by
  refine ⟨fun F _ _ _ n d => ?_, fun F _ _ _ n => ?_,
    fun F _ _ _ _ _ _ freeIdx φ hfree hr hkd hdn =>
      sw_esym_affine_pdDimEq_lb freeIdx φ hfree hr hkd hdn,
    fun F _ _ _ _ _ hd hdn freeIdx φ hfree hz =>
      sw_esym_homog_vanish_codim_lb hd hdn freeIdx φ hfree hz⟩
  · obtain ⟨C, h1, h2, h3, h4, h5, _, _⟩ := benOr_esym_complete_ub_charZero F n d
    exact ⟨C, h1, h2, h3, h4, h5⟩
  · have h2 := newtonESym2Circuit_bounds F n
    exact ⟨h2.1, h2.2.2.2, (esym0Circuit_spec F n).1, (esym1Circuit_spec F n).1⟩

/-! ## Section 2: Unconditional `Θ(n²)` `ESym` Depth-3 Complexity & Exponential Gap -/

/-- **Unrestricted `Θ(n²)` `ESym` Depth-3 Lower-Bound & Separation Suite
(`esym_unrestricted_quadratic_suite`):**
1. **Unrestricted `Ω(d (n - d))` Bound:** Over `[Field F] [CharZero F]`, every `SigmaPiSigma F n`
   circuit computing `esym F n d` (`2 ≤ d < n`) satisfies `d * (n - d) ≤ 128 * W(C)` and
   `d * (n - d) ≤ 128 * totalSize(C)`.
2. **Tight `Θ(n²)` Characterization:** Combines `n ^ 2 ≤ 640 * W(C)` for `d = ⌊n / 2⌋` (`n ≥ 4`)
   with Ben-Or's `O(n²)` upper bound.
3. **Homogeneous vs. Non-Homogeneous Separation:** Homogeneous `ΣΠΣ` circuits for `ESym_{2d, d}`
   require super-polynomial `2 ^ (d / 2 - 1)` top fan-in while non-homogeneous `ΣΠΣ` circuits
   have tight `Θ(d²)` size. -/
theorem esym_unrestricted_quadratic_suite :
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {n d : Nat},
      2 ≤ d → d < n → ∀ C : SigmaPiSigma F n, C.toMvPoly = esym F n d →
        d * (n - d) ≤ 128 * sigmaPiSigmaBottomProdWires C ∧
        d * (n - d) ≤ 128 * sigmaPiSigmaTotalSize C) ∧
    type_of% @esym_half_depth3_tight_theta_n_sq ∧
    type_of% @sw_homog_exp_vs_nonhomog_theta_n_sq :=
  ⟨fun _F _ _ _ _ _ hd2 hdn C hC => sw_esym_unrestricted_depth3_lb hd2 hdn C hC,
    esym_half_depth3_tight_theta_n_sq,
    sw_homog_exp_vs_nonhomog_theta_n_sq⟩

/-! ## Section 3: Bounded-Bottom-Fan-In `Det_n` / `Perm_n` & Published Algebraic Context -/

/-- **Bounded-Bottom-Fan-In `Det_n` / `Perm_n` & Cross-Paradigm Context Suite
(`bounded_bottom_det_perm_and_context_suite`):**
1. **Bounded-Bottom-Fan-In `Det_n` & `Perm_n` Dichotomy (`n ≥ 24`, any `[Field F]`):**
   Either `2 ^ (n / 12) ≤ C.size` or
   `n ^ 3 ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 * sigmaPiSigmaBottomProdWires C`.
2. **Unified `Ω(n³ / (b (log S)²))` Total-Size Bound (any `[Field F]`, all `n`, `b ≥ 1`):**
   `n ^ 3 ≤ 22000000 * b * (Nat.log 2 (S + 2)) ^ 2 * (S + 1)` for `S = sigmaPiSigmaTotalSize C`,
   applying identically to both `detPoly F n` and `permPoly F n`.
3. **Published Depth-3 & Depth-4 Context:** Incorporates `nisan_wigderson_depth3_partial_derivative_grand_atlas`
   and `unrestricted_homog_depth4_grand_atlas`. -/
theorem bounded_bottom_det_perm_and_context_suite :
    (∀ (F : Type) [Field F] [DecidableEq F] {n b : Nat},
      1 ≤ b → 24 ≤ n → ∀ C : SigmaPiSigma F (n * n), HasBottomFanInBound b C →
        (C.toMvPoly = detPoly F n ∨ C.toMvPoly = permPoly F n) →
        2 ^ (n / 12) ≤ C.size ∨
          n ^ 3 ≤ 1600 * b * (Nat.log 2 (C.size + 1) + 1) ^ 2 *
            sigmaPiSigmaBottomProdWires C) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n b : Nat},
      1 ≤ b → ∀ C : SigmaPiSigma F (n * n), HasBottomFanInBound b C →
        (C.toMvPoly = detPoly F n ∨ C.toMvPoly = permPoly F n) →
        n ^ 3 ≤ 22000000 * b * (Nat.log 2 (sigmaPiSigmaTotalSize C + 2)) ^ 2 *
          (sigmaPiSigmaTotalSize C + 1)) ∧
    type_of% @nisan_wigderson_depth3_partial_derivative_grand_atlas ∧
    type_of% @unrestricted_homog_depth4_grand_atlas := by
  refine ⟨fun F _ _ _ _ hb hn C hfan ht => ?_, fun F _ _ _ _ hb C hfan ht => ?_,
    nisan_wigderson_depth3_partial_derivative_grand_atlas,
    unrestricted_homog_depth4_grand_atlas⟩
  · rcases ht with hdet | hperm
    · exact detPoly_bounded_bottom_depth3_lb hb hn C hfan hdet
    · exact permPoly_bounded_bottom_depth3_lb hb hn C hfan hperm
  · rcases ht with hdet | hperm
    · exact detPoly_bounded_bottom_totalSize_lb hb C hfan hdet
    · exact permPoly_bounded_bottom_totalSize_lb hb C hfan hperm

/-! ## Section 4: Grand Synthesis Capstone -/

/-- **Shpilka–Wigderson Depth-3 Characteristic-Zero Grand Atlas
(`shpilka_wigderson_depth3_char_zero_grand_atlas`):**
Conjoins all three pillars of our characteristic-zero depth-3 and bounded-bottom-fan-in
arithmetic circuit formalization together with the adjacent Nisan–Wigderson homogeneous depth-3,
GKKS homogenization chasm, Baur–Strassen/Strassen, Raz multilinear, and Kumar–Saraf depth-4
complexity atlases. -/
theorem shpilka_wigderson_depth3_char_zero_grand_atlas :
    type_of% @benOr_and_sw_pd_rank_suite ∧
    type_of% @esym_unrestricted_quadratic_suite ∧
    type_of% @bounded_bottom_det_perm_and_context_suite :=
  ⟨benOr_and_sw_pd_rank_suite,
    esym_unrestricted_quadratic_suite,
    bounded_bottom_det_perm_and_context_suite⟩

end PNP.Depth3CharZeroArithmeticAtlas
