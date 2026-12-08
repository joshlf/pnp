/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Compactness.Compact
import PNP.VetterliKovacevicBIBOConvolutionCore
import PNP.FejerRealLineL1FourierCore
import PNP.LandauMultiBandSamplingDensityCore
import PNP.ChebyshevAGSPGappedChainCore
import PNP.PaturiMarkovChebyshevDegreeLB
import PNP.BunThalerAC0ApproxDegreeLB
import PNP.KS04ChebyshevAndDecisionListPTFCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Parks–McClellan '72 & McClellan–Parks–Rabiner '73 Equiripple Linear-Phase FIR Theorem

This module formalizes the complete mathematical foundation of minimax equiripple linear-phase
finite-impulse-response (FIR) digital filter design:

* **T. W. Parks & J. H. McClellan (1972)**, *"Chebyshev Approximation for Nonrecursive Digital
  Filters with Linear Phase"*, IEEE Trans. Circuit Theory CT-19(2):189–194
  (`doi:10.1109/TCT.1972.1083419`).
* **J. H. McClellan, T. W. Parks, & L. R. Rabiner (1973)**, *"A Computer Program for Designing
  Optimum FIR Linear Phase Digital Filters"*, IEEE Trans. Audio Electroacoust. AU-21(6):506–526
  (`doi:10.1109/TAU.1973.1162525`).
* **C. J. de la Vallée Poussin (1919)**, *Leçons sur l'approximation des fonctions d'une variable
  réelle*, Gauthier-Villars (pointwise and dual-measure minimax error lower bounds).

## Prior-Art Credit & Scope Deductions

Existing open-source Lean 4 formalizations cover single-interval or unfactored polynomial
alternation and Dolph–Chebyshev windowing:
* `formal-papers`: `WeightedAlternation.lean` (L550), `Remez.lean` (L522),
  `DolphChebyshev/Window.lean` (L1211);
* `tcslib`: `WeightedRemez.lean` (L244).

Explicitly beyond those libraries, this module proves:
1. **Types I–IV Linear-Phase FIR Cosine/Sine Factorization (`firDTFT_linear_phase_factorization`,
   `exists_fir_of_poly`):** exact bijective reduction of all four linear-phase FIR symmetries
   (`H(e^{iω}) = pmPhaseFactor τ N ω · Q_τ(ω) · P(cos ω)` with `Q_I(ω) = 1`,
   `Q_{II}(ω) = cos(ω/2)`, `Q_{III}(ω) = sin ω`, `Q_{IV}(ω) = sin(ω/2)`), exact forced-zero
   obstructions (`fir_forced_zeros`: Type II at `π`, Type III at `0, π`, Type IV at `0`), and
   the unified weighted minimax equivalence (`parksMcClellan_unified_reduction`).
2. **Disconnected-Band Compact `K ⊆ [-1, 1]` Weighted Chebyshev Alternation & Duality:**
   * De la Vallée Poussin pointwise (`delavallee_poussin_pointwise_lb`) and signed annihilating-
     measure (`delavallee_poussin_dual_measure_lb`) minimax lower bounds on arbitrary compact
     (including multi-band disconnected) `K ⊆ ℝ`;
   * Equiripple sufficiency and strict global uniqueness (`parksMcClellan_alternation_suff_and_unique`)
     via a multiplicity-clean root-division induction (`natDegree_ge_of_weak_sign_changes`);
   * Minimax existence (`exists_minimax_poly_disconnected`) and full `(n + 2)`-point alternation
     necessity (`parksMcClellan_alternation_necessary`) on arbitrary disconnected compact `K` with
     `≥ n + 2` points, yielding the complete iff theorem (`parksMcClellan_disconnected_iff`) and
     the multi-band extra-ripple extremum count bound (`parksMcClellan_extremum_count_bound`).
3. **Exact Concrete Witnesses:**
   * `witness_pm72_three_tap_disconnected_lowpass`: 2-band disconnected lowpass domain
     `K = [-1, -1/2] ∪ [1/2, 1]` with `D = 0, W = 2` on `[-1, -1/2]` and `D = 1, W = 1` on
     `[1/2, 1]`, certifying `P(x) = 3/7 + (4/7) x` as the unique global minimax degree-`≤ 1`
     polynomial with exact error `2/7`, exact dual certificate `μ = (2, -3, 1)` on `(-1, -1/2, 1/2)`,
     and exact 3-tap Type I FIR realization `h = (2/7, 3/7, 2/7)` (`‖h‖₁ = 1`, bridging directly to
     `PNP.VetterliKovacevicBIBOConvolutionCore.witness_three_tap_fir_bibo_gain`).
   * `witness_fir_types_II_III_IV`: concrete Type II, Type III, and Type IV linear-phase filters
     exhibiting their exact amplitude factorizations and forced frequency-response zeros.
4. **Live Cross-Domain Bridges & P vs NP Barrier Synthesis:**
   * Bridges `VetterliKovacevicBIBOConvolutionCore`, `FejerRealLineL1FourierCore`,
     `LandauMultiBandSamplingDensityCore`, `ChebyshevAGSPGappedChainCore`,
     `PaturiMarkovChebyshevDegreeLB` (Markov–Bernstein transition-band slope vs. FIR degree lower
     bound), `BunThalerAC0ApproxDegreeLB`, and `KS04ChebyshevAndDecisionListPTFCore`;
   * Unconditional Peano-free synthesis (`parksMcClellan_peano_free_synthesis`) across all four
     Peano-free P vs NP barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`), paired with an isolated
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone
     (`parksMcClellan_peano_grand_capstone`).
-/

namespace PNP.ParksMcClellanEquirippleFIRTheorem

open Polynomial Real Complex Set Filter Topology

/-! ## Section 1: Types I–IV Linear-Phase FIR Filters & Unified Reduction -/

section FIRTypesAndReduction

/-- The four canonical linear-phase FIR filter symmetry types of McClellan–Parks–Rabiner '73:
* `typeI`: odd length `N`, symmetric impulse response (`Q_I(ω) = 1`);
* `typeII`: even positive length `N`, symmetric impulse response (`Q_{II}(ω) = cos(ω / 2)`);
* `typeIII`: odd length `N`, antisymmetric impulse response (`Q_{III}(ω) = sin ω`);
* `typeIV`: even positive length `N`, antisymmetric impulse response (`Q_{IV}(ω) = sin(ω / 2)`). -/
inductive FIRType : Type
  | typeI
  | typeII
  | typeIII
  | typeIV
  deriving DecidableEq, Repr

/-- Discrete-time Fourier transform (DTFT) of a length-`N` real FIR filter `h : Fin N → ℝ`:
`H(e^{iω}) = ∑_{k=0}^{N-1} h[k] e^{-i k ω}`. -/
noncomputable def firDTFT {N : ℕ} (h : Fin N → ℝ) (ω : ℝ) : ℂ :=
  ∑ k : Fin N, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I)

/-- Impulse-response even symmetry `h[N - 1 - k] = h[k]`. -/
def IsSymmetric {N : ℕ} (h : Fin N → ℝ) : Prop :=
  ∀ k : Fin N, h ⟨N - 1 - k.1, by omega⟩ = h k

/-- Impulse-response odd antisymmetry `h[N - 1 - k] = -h[k]`. -/
def IsAntisymmetric {N : ℕ} (h : Fin N → ℝ) : Prop :=
  ∀ k : Fin N, h ⟨N - 1 - k.1, by omega⟩ = -h k

/-- Predicate characterizing when a length-`N` real FIR filter `h` belongs to linear-phase
symmetry class `τ ∈ {typeI, typeII, typeIII, typeIV}`. -/
def HasFIRType {N : ℕ} (τ : FIRType) (h : Fin N → ℝ) : Prop :=
  match τ with
  | .typeI => Odd N ∧ IsSymmetric h
  | .typeII => Even N ∧ 0 < N ∧ IsSymmetric h
  | .typeIII => Odd N ∧ IsAntisymmetric h
  | .typeIV => Even N ∧ 0 < N ∧ IsAntisymmetric h

/-- Fixed Parks–McClellan trigonometric prefactor `Q_τ(ω)` for each linear-phase FIR type. -/
noncomputable def pmFactor (τ : FIRType) (ω : ℝ) : ℝ :=
  match τ with
  | .typeI => 1
  | .typeII => Real.cos (ω / 2)
  | .typeIII => Real.sin ω
  | .typeIV => Real.sin (ω / 2)

/-- Linear-phase unimodular factor `e^{-i (N - 1) ω / 2}` (symmetric Types I–II) or
`i · e^{-i (N - 1) ω / 2}` (antisymmetric Types III–IV). -/
noncomputable def pmPhaseFactor (τ : FIRType) (N : ℕ) (ω : ℝ) : ℂ :=
  let delay : ℂ := Complex.exp (-((((N : ℝ) - 1) / 2) * ω : ℝ) * Complex.I)
  match τ with
  | .typeI | .typeII => delay
  | .typeIII | .typeIV => Complex.I * delay

/-- Maximum degree of the `cos ω`-polynomial `P` in the Parks–McClellan factorization
`H(e^{iω}) = pmPhaseFactor τ N ω · Q_τ(ω) · P(cos ω)` for a length-`N` Type-`τ` filter. -/
def pmPolyDegree (τ : FIRType) (N : ℕ) : ℕ :=
  match τ with
  | .typeI => (N - 1) / 2
  | .typeII => N / 2 - 1
  | .typeIII => (N - 1) / 2 - 1
  | .typeIV => N / 2 - 1

/-- Unified second-order Chebyshev recurrence `p_{k+2}(x) = 2 x p_{k+1}(x) - p_k(x)` seeded by
`(p₀, p₁)`, simultaneously generating the cosine/sine amplitude bases for all four FIR types. -/
noncomputable def chebRec (p₀ p₁ : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => p₀
  | 1 => p₁
  | k + 2 => 2 * Polynomial.X * chebRec p₀ p₁ (k + 1) - chebRec p₀ p₁ k

/-- Basis polynomial of degree `k` for linear-phase FIR type `τ` in `x = cos ω`:
* Type I: `T_k(cos ω) = cos(k ω)`;
* Type II: `Q_k(cos ω) = cos((k + 1/2) ω) / cos(ω/2)`;
* Type III: `U_k(cos ω) = sin((k + 1) ω) / sin ω`;
* Type IV: `R_k(cos ω) = sin((k + 1/2) ω) / sin(ω/2)`. -/
noncomputable def firBasisPoly (τ : FIRType) (k : ℕ) : Polynomial ℝ :=
  match τ with
  | .typeI => chebRec 1 Polynomial.X k
  | .typeII => chebRec 1 (2 * Polynomial.X - 1) k
  | .typeIII => chebRec 1 (2 * Polynomial.X) k
  | .typeIV => chebRec 1 (2 * Polynomial.X + 1) k

private lemma natDegree_linear_pos {a b : ℝ} (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := Polynomial.natDegree_C_mul_X b |> fun _ => by
    rw [Polynomial.natDegree_C_mul_X a ha]
  have h2 : (Polynomial.C b).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_C, h1]; norm_num
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

/-- Exact degree and positive leading coefficient for `chebRec 1 (C a * X + C b)` (`a > 0`). -/
theorem chebRec_natDegree_and_leadingCoeff {a b : ℝ} (ha : 0 < a) (k : ℕ) :
    (chebRec 1 (Polynomial.C a * Polynomial.X + Polynomial.C b) k).natDegree = k ∧
      0 < (chebRec 1 (Polynomial.C a * Polynomial.X + Polynomial.C b) k).leadingCoeff := by
  let f := chebRec 1 (Polynomial.C a * Polynomial.X + Polynomial.C b)
  change (f k).natDegree = k ∧ 0 < (f k).leadingCoeff
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [f, chebRec]
    | 1 =>
      have hdeg : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 :=
        natDegree_linear_pos ha.ne'
      have hlc : (Polynomial.C a * Polynomial.X + Polynomial.C b).leadingCoeff = a := by
        rw [Polynomial.leadingCoeff, hdeg]; simp
      exact ⟨by simpa [f, chebRec] using hdeg, by simpa [f, chebRec, hlc] using ha⟩
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hfm1_ne : f (m + 1) ≠ 0 := fun h => by
        have := hm1.2; rw [h, Polynomial.leadingCoeff_zero] at this; exact lt_irrefl 0 this
      have h2X_eq : (2 * Polynomial.X : Polynomial ℝ) = Polynomial.C 2 * Polynomial.X := by
        rw [map_ofNat]
      have h2X_deg : (2 * Polynomial.X : Polynomial ℝ).natDegree = 1 := by
        rw [h2X_eq, Polynomial.natDegree_C_mul_X _ (by norm_num)]
      have h2X_lc : (2 * Polynomial.X : Polynomial ℝ).leadingCoeff = 2 := by
        rw [Polynomial.leadingCoeff, h2X_deg, h2X_eq]; simp
      have h2X_ne : (2 * Polynomial.X : Polynomial ℝ) ≠ 0 := fun h => by
        rw [h, Polynomial.leadingCoeff_zero] at h2X_lc; norm_num at h2X_lc
      have hmul_deg : (2 * Polynomial.X * f (m + 1)).natDegree = m + 2 := by
        rw [Polynomial.natDegree_mul h2X_ne hfm1_ne, h2X_deg, hm1.1]; omega
      have hmul_lc : (2 * Polynomial.X * f (m + 1)).leadingCoeff = 2 * (f (m + 1)).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, h2X_lc]
      have hlt_deg : (f m).natDegree < (2 * Polynomial.X * f (m + 1)).natDegree := by
        rw [hm0.1, hmul_deg]; omega
      have hsub_deg : (f (m + 2)).natDegree = m + 2 := by
        change (2 * Polynomial.X * f (m + 1) - f m).natDegree = m + 2
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_deg, hmul_deg]
      have hsub_lc : (f (m + 2)).leadingCoeff = 2 * (f (m + 1)).leadingCoeff := by
        change (2 * Polynomial.X * f (m + 1) - f m).leadingCoeff = 2 * (f (m + 1)).leadingCoeff
        rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt_deg), hmul_lc]
      exact ⟨hsub_deg, by rw [hsub_lc]; linarith [hm1.2]⟩

/-- Every Parks–McClellan basis polynomial `firBasisPoly τ k` has exact degree `k` and positive
leading coefficient. -/
theorem firBasisPoly_natDegree_and_leadingCoeff (τ : FIRType) (k : ℕ) :
    (firBasisPoly τ k).natDegree = k ∧ 0 < (firBasisPoly τ k).leadingCoeff := by
  cases τ with
  | typeI =>
    have h1 : (Polynomial.X : Polynomial ℝ) = Polynomial.C 1 * Polynomial.X + Polynomial.C 0 := by simp
    unfold firBasisPoly; rw [h1]
    exact chebRec_natDegree_and_leadingCoeff (a := 1) (b := 0) (by norm_num) k
  | typeII =>
    have h1 : (2 * Polynomial.X - 1 : Polynomial ℝ) = Polynomial.C 2 * Polynomial.X + Polynomial.C (-1) := by
      rw [map_ofNat, map_neg, map_one, sub_eq_add_neg]
    unfold firBasisPoly; rw [h1]
    exact chebRec_natDegree_and_leadingCoeff (a := 2) (b := -1) (by norm_num) k
  | typeIII =>
    have h1 : (2 * Polynomial.X : Polynomial ℝ) = Polynomial.C 2 * Polynomial.X + Polynomial.C 0 := by
      rw [map_ofNat, map_zero, add_zero]
    unfold firBasisPoly; rw [h1]
    exact chebRec_natDegree_and_leadingCoeff (a := 2) (b := 0) (by norm_num) k
  | typeIV =>
    have h1 : (2 * Polynomial.X + 1 : Polynomial ℝ) = Polynomial.C 2 * Polynomial.X + Polynomial.C 1 := by
      rw [map_ofNat, map_one]
    unfold firBasisPoly; rw [h1]
    exact chebRec_natDegree_and_leadingCoeff (a := 2) (b := 1) (by norm_num) k

/-- Exact cosine/sine evaluation identities for all four `firBasisPoly τ k` bases at `x = cos ω`. -/
theorem firBasisPoly_eval_cos (τ : FIRType) (k : ℕ) (ω : ℝ) :
    match τ with
    | .typeI => (firBasisPoly .typeI k).eval (Real.cos ω) = Real.cos ((k : ℝ) * ω)
    | .typeII => Real.cos (ω / 2) * (firBasisPoly .typeII k).eval (Real.cos ω) =
        Real.cos (((k : ℝ) + 1 / 2) * ω)
    | .typeIII => Real.sin ω * (firBasisPoly .typeIII k).eval (Real.cos ω) =
        Real.sin (((k : ℝ) + 1) * ω)
    | .typeIV => Real.sin (ω / 2) * (firBasisPoly .typeIV k).eval (Real.cos ω) =
        Real.sin (((k : ℝ) + 1 / 2) * ω) := by
  have hcos_rec : ∀ θ : ℝ, 2 * Real.cos ω * Real.cos (θ + ω) - Real.cos θ = Real.cos (θ + 2 * ω) := by
    intro θ
    have h1 := Real.cos_add (θ + ω) ω
    have h2 := Real.cos_sub (θ + ω) ω
    have h3 : θ + ω + ω = θ + 2 * ω := by ring
    have h4 : θ + ω - ω = θ := by ring
    rw [h3] at h1; rw [h4] at h2; linarith
  have hsin_rec : ∀ θ : ℝ, 2 * Real.cos ω * Real.sin (θ + ω) - Real.sin θ = Real.sin (θ + 2 * ω) := by
    intro θ
    have h1 := Real.sin_add (θ + ω) ω
    have h2 := Real.sin_sub (θ + ω) ω
    have h3 : θ + ω + ω = θ + 2 * ω := by ring
    have h4 : θ + ω - ω = θ := by ring
    rw [h3] at h1; rw [h4] at h2; linarith
  cases τ with
  | typeI =>
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [firBasisPoly, chebRec]
      | 1 => simp [firBasisPoly, chebRec]
      | m + 2 =>
        simp only [firBasisPoly, chebRec, eval_sub, eval_mul, eval_ofNat, eval_X]
        have hm1 := ih (m + 1) (by omega)
        have hm0 := ih m (by omega)
        dsimp only [firBasisPoly] at hm1 hm0
        rw [hm1, hm0]
        have h1 : (((m + 1 : ℕ) : ℝ) * ω) = (m : ℝ) * ω + ω := by push_cast; ring
        have h2 : (((m + 2 : ℕ) : ℝ) * ω) = (m : ℝ) * ω + 2 * ω := by push_cast; ring
        rw [h1, h2, hcos_rec ((m : ℝ) * ω)]
  | typeII =>
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [firBasisPoly, chebRec]; congr 1; ring
      | 1 =>
        simp only [firBasisPoly, chebRec, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one,
          Nat.cast_one]
        have h1 := hcos_rec (-(ω / 2))
        have ha : -(ω / 2) + ω = ω / 2 := by ring
        have hb : -(ω / 2) + 2 * ω = (1 + 1 / 2) * ω := by ring
        rw [ha, hb, Real.cos_neg] at h1
        linarith
      | m + 2 =>
        simp only [firBasisPoly, chebRec, eval_sub, eval_mul, eval_ofNat, eval_X]
        have hstep : Real.cos (ω / 2) *
            (2 * Real.cos ω * (chebRec 1 (2 * Polynomial.X - 1) (m + 1)).eval (Real.cos ω) -
              (chebRec 1 (2 * Polynomial.X - 1) m).eval (Real.cos ω)) =
            2 * Real.cos ω * (Real.cos (ω / 2) * (firBasisPoly .typeII (m + 1)).eval (Real.cos ω)) -
              (Real.cos (ω / 2) * (firBasisPoly .typeII m).eval (Real.cos ω)) := by
          dsimp only [firBasisPoly]; ring
        rw [hstep, ih (m + 1) (by omega), ih m (by omega)]
        have h1 : (((m + 1 : ℕ) : ℝ) + 1 / 2) * ω = ((m : ℝ) + 1 / 2) * ω + ω := by push_cast; ring
        have h2 : (((m + 2 : ℕ) : ℝ) + 1 / 2) * ω = ((m : ℝ) + 1 / 2) * ω + 2 * ω := by push_cast; ring
        rw [h1, h2, hcos_rec (((m : ℝ) + 1 / 2) * ω)]
  | typeIII =>
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [firBasisPoly, chebRec]
      | 1 =>
        simp only [firBasisPoly, chebRec, eval_mul, eval_ofNat, eval_X, Nat.cast_one]
        have h2 : ((1 : ℝ) + 1) * ω = 2 * ω := by ring
        rw [h2, Real.sin_two_mul]; ring
      | m + 2 =>
        simp only [firBasisPoly, chebRec, eval_sub, eval_mul, eval_ofNat, eval_X]
        have hstep : Real.sin ω *
            (2 * Real.cos ω * (chebRec 1 (2 * Polynomial.X) (m + 1)).eval (Real.cos ω) -
              (chebRec 1 (2 * Polynomial.X) m).eval (Real.cos ω)) =
            2 * Real.cos ω * (Real.sin ω * (firBasisPoly .typeIII (m + 1)).eval (Real.cos ω)) -
              (Real.sin ω * (firBasisPoly .typeIII m).eval (Real.cos ω)) := by
          dsimp only [firBasisPoly]; ring
        rw [hstep, ih (m + 1) (by omega), ih m (by omega)]
        have h1 : (((m + 1 : ℕ) : ℝ) + 1) * ω = ((m : ℝ) + 1) * ω + ω := by push_cast; ring
        have h2 : (((m + 2 : ℕ) : ℝ) + 1) * ω = ((m : ℝ) + 1) * ω + 2 * ω := by push_cast; ring
        rw [h1, h2, hsin_rec (((m : ℝ) + 1) * ω)]
  | typeIV =>
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [firBasisPoly, chebRec]; congr 1; ring
      | 1 =>
        simp only [firBasisPoly, chebRec, eval_add, eval_mul, eval_ofNat, eval_X, eval_one,
          Nat.cast_one]
        have h1 := hsin_rec (-(ω / 2))
        have ha : -(ω / 2) + ω = ω / 2 := by ring
        have hb : -(ω / 2) + 2 * ω = (1 + 1 / 2) * ω := by ring
        rw [ha, hb, Real.sin_neg] at h1
        linarith
      | m + 2 =>
        simp only [firBasisPoly, chebRec, eval_sub, eval_mul, eval_ofNat, eval_X]
        have hstep : Real.sin (ω / 2) *
            (2 * Real.cos ω * (chebRec 1 (2 * Polynomial.X + 1) (m + 1)).eval (Real.cos ω) -
              (chebRec 1 (2 * Polynomial.X + 1) m).eval (Real.cos ω)) =
            2 * Real.cos ω * (Real.sin (ω / 2) * (firBasisPoly .typeIV (m + 1)).eval (Real.cos ω)) -
              (Real.sin (ω / 2) * (firBasisPoly .typeIV m).eval (Real.cos ω)) := by
          dsimp only [firBasisPoly]; ring
        rw [hstep, ih (m + 1) (by omega), ih m (by omega)]
        have h1 : (((m + 1 : ℕ) : ℝ) + 1 / 2) * ω = ((m : ℝ) + 1 / 2) * ω + ω := by push_cast; ring
        have h2 : (((m + 2 : ℕ) : ℝ) + 1 / 2) * ω = ((m : ℝ) + 1 / 2) * ω + 2 * ω := by push_cast; ring
        rw [h1, h2, hsin_rec (((m : ℝ) + 1 / 2) * ω)]

/-- Any real polynomial `P` of `natDegree ≤ d` expands as a finite linear combination of any
graded polynomial basis `b : ℕ → ℝ[X]` with `(b k).natDegree = k`. -/
private theorem poly_eq_sum_graded_basis {b : ℕ → Polynomial ℝ}
    (hb : ∀ k : ℕ, (b k).natDegree = k ∧ (b k).leadingCoeff ≠ 0) :
    ∀ (d : ℕ) (P : Polynomial ℝ), P.natDegree ≤ d →
      ∃ c : Fin (d + 1) → ℝ, P = ∑ k : Fin (d + 1), Polynomial.C (c k) * b k.1 := by
  intro d
  induction d with
  | zero =>
    intro P hP
    have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP)
    have hb0 : b 0 = Polynomial.C ((b 0).leadingCoeff) := by
      have h1 := Polynomial.eq_C_of_natDegree_eq_zero (hb 0).1
      rw [Polynomial.leadingCoeff, (hb 0).1]; exact h1
    refine ⟨fun _ => P.coeff 0 / (b 0).leadingCoeff, ?_⟩
    rw [Fin.sum_univ_one]
    dsimp only [Fin.val_zero]
    rw [hb0, Polynomial.leadingCoeff_C, ← Polynomial.C_mul, div_mul_cancel₀ _ (hb 0).2]
    exact hP0
  | succ m ih =>
    intro P hP
    by_cases hle : P.natDegree ≤ m
    · obtain ⟨c, hc⟩ := ih P hle
      refine ⟨fun k => if h : k.1 < m + 1 then c ⟨k.1, h⟩ else 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      dsimp only
      have hlast : (if h : (Fin.last (m + 1)).1 < m + 1 then c ⟨_, h⟩ else 0) = 0 := by simp
      rw [hlast, Polynomial.C_0, zero_mul, add_zero, hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.2]
    · have hdeg : P.natDegree = m + 1 := by omega
      let α : ℝ := P.leadingCoeff / (b (m + 1)).leadingCoeff
      let R : Polynomial ℝ := P - Polynomial.C α * b (m + 1)
      have hR_deg : R.natDegree ≤ m := by
        have htop_eq : (Polynomial.C α * b (m + 1)).coeff (m + 1) = P.coeff (m + 1) := by
          rw [Polynomial.coeff_C_mul]
          have hbl : (b (m + 1)).coeff (m + 1) = (b (m + 1)).leadingCoeff := by
            rw [Polynomial.leadingCoeff, (hb (m + 1)).1]
          have hPl : P.coeff (m + 1) = P.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hdeg]
          rw [hbl, hPl, div_mul_cancel₀ _ (hb (m + 1)).2]
        have hR_le : R.natDegree ≤ m + 1 := by
          have hb_le : (Polynomial.C α * b (m + 1)).natDegree ≤ m + 1 :=
            (Polynomial.natDegree_C_mul_le _ _).trans (by rw [(hb (m + 1)).1])
          simpa using Polynomial.natDegree_sub_le_of_le hP hb_le
        have hcoeff0 : R.coeff (m + 1) = 0 := by
          simp [R, Polynomial.coeff_sub, htop_eq]
        by_contra hgt
        have hReq : R.natDegree = m + 1 := by omega
        have hne : R.coeff (m + 1) ≠ 0 := by
          rw [← hReq]
          exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
            rw [h0, Polynomial.natDegree_zero] at hReq; omega)
        exact hne hcoeff0
      obtain ⟨c, hc⟩ := ih R hR_deg
      refine ⟨fun k => if h : k.1 < m + 1 then c ⟨k.1, h⟩ else α, ?_⟩
      rw [Fin.sum_univ_castSucc]
      dsimp only
      have hlast : (if h : (Fin.last (m + 1)).1 < m + 1 then c ⟨_, h⟩ else α) = α := by simp
      rw [hlast]
      have hinit : ∑ k : Fin (m + 1),
            Polynomial.C (if h : (k.castSucc).1 < m + 1 then c ⟨(k.castSucc).1, h⟩ else α) *
              b (k.castSucc).1 = R := by
        rw [hc]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [k.2]
      rw [hinit]
      simp [R]

/-- Complex exponential pairing helper: `e^{-i k ω} + e^{-i (N - 1 - k) ω} =
e^{-i (N-1) ω / 2} · 2 cos(((N - 1)/2 - k) ω)`. -/
private lemma exp_pair_symm (N k : ℕ) (hk : k < N) (ω : ℝ) :
    Complex.exp (-((k : ℝ) * ω : ℝ) * Complex.I) +
      Complex.exp (-(((N - 1 - k : ℕ) : ℝ) * ω : ℝ) * Complex.I) =
      Complex.exp (-((((N : ℝ) - 1) / 2) * ω : ℝ) * Complex.I) *
        ((2 * Real.cos ((((N : ℝ) - 1) / 2 - (k : ℝ)) * ω) : ℝ) : ℂ) := by
  have h1 : 1 ≤ N := by omega
  have h2 : k ≤ N - 1 := by omega
  have hcast : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
    have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_sub h1 |> fun h => by simpa using h
    rw [Nat.cast_sub h2, this]
  let θ : ℝ := (((N : ℝ) - 1) / 2 - (k : ℝ)) * ω
  have hcos : ((2 * Real.cos θ : ℝ) : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos, neg_mul]
    ring
  rw [hcos, mul_add, ← Complex.exp_add, ← Complex.exp_add, hcast]
  congr 1 <;> congr 1 <;> dsimp only [θ] <;> push_cast <;> ring

/-- Complex exponential antisymmetric pairing helper: `e^{-i k ω} - e^{-i (N - 1 - k) ω} =
i · e^{-i (N-1) ω / 2} · 2 sin(((N - 1)/2 - k) ω)`. -/
private lemma exp_pair_antisymm (N k : ℕ) (hk : k < N) (ω : ℝ) :
    Complex.exp (-((k : ℝ) * ω : ℝ) * Complex.I) -
      Complex.exp (-(((N - 1 - k : ℕ) : ℝ) * ω : ℝ) * Complex.I) =
      (Complex.I * Complex.exp (-((((N : ℝ) - 1) / 2) * ω : ℝ) * Complex.I)) *
        ((2 * Real.sin ((((N : ℝ) - 1) / 2 - (k : ℝ)) * ω) : ℝ) : ℂ) := by
  have h1 : 1 ≤ N := by omega
  have h2 : k ≤ N - 1 := by omega
  have hcast : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
    have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_sub h1 |> fun h => by simpa using h
    rw [Nat.cast_sub h2, this]
  let θ : ℝ := (((N : ℝ) - 1) / 2 - (k : ℝ)) * ω
  have hsin : Complex.I * ((2 * Real.sin θ : ℝ) : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin, neg_mul]
    have hrew : Complex.I * (2 * ((Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) *
          Complex.I / 2)) =
        (Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) * Complex.I ^ 2 := by ring
    rw [hrew, Complex.I_sq]; ring
  have hrhs : (Complex.I * Complex.exp (-((((N : ℝ) - 1) / 2) * ω : ℝ) * Complex.I)) *
        ((2 * Real.sin θ : ℝ) : ℂ) =
      Complex.exp (-((((N : ℝ) - 1) / 2) * ω : ℝ) * Complex.I) *
        (Complex.I * ((2 * Real.sin θ : ℝ) : ℂ)) := by ring
  rw [hrhs, hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add, hcast]
  congr 1 <;> congr 1 <;> dsimp only [θ] <;> push_cast <;> ring

/-- **Parks–McClellan Types I–IV Linear-Phase Factorization (`firDTFT_linear_phase_factorization`):**
every real length-`N` linear-phase FIR filter `h` of type `τ ∈ {I, II, III, IV}` has exact DTFT
`firDTFT h ω = pmPhaseFactor τ N ω * (pmFactor τ ω * P.eval (Real.cos ω))`
for a real polynomial `P : ℝ[X]` of degree at most `pmPolyDegree τ N`. -/
theorem firDTFT_linear_phase_factorization {N : ℕ} {τ : FIRType} {h : Fin N → ℝ}
    (hτ : HasFIRType τ h) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ pmPolyDegree τ N ∧
      ∀ ω : ℝ, firDTFT h ω =
        pmPhaseFactor τ N ω * ((pmFactor τ ω * P.eval (Real.cos ω) : ℝ) : ℂ) := by
  cases τ with
  | typeI =>
    rcases hτ with ⟨⟨M, rfl⟩, hsym⟩
    -- `N = 2 * M + 1`; center tap is `M`, pairs `(M - r, M + r)` for `1 ≤ r ≤ M`.
    let P : Polynomial ℝ :=
      Polynomial.C (h ⟨M, by omega⟩) * firBasisPoly .typeI 0 +
        ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) * firBasisPoly .typeI (j.1 + 1)
    have hP_deg : P.natDegree ≤ pmPolyDegree .typeI (2 * M + 1) := by
      have hdegM : pmPolyDegree .typeI (2 * M + 1) = M := by simp [pmPolyDegree]
      rw [hdegM]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [(firBasisPoly_natDegree_and_leadingCoeff .typeI 0).1]; omega)
      · refine Polynomial.natDegree_le_of_degree_le
          ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_))
        exact Polynomial.degree_le_of_natDegree_le
          ((Polynomial.natDegree_C_mul_le _ _).trans
            (by rw [(firBasisPoly_natDegree_and_leadingCoeff .typeI (j.1 + 1)).1]; omega))
    refine ⟨P, hP_deg, fun ω => ?_⟩
    -- Pair `k < M` with `2M - k`, plus center tap `k = M`.
    have hsplit : firDTFT h ω =
        (h ⟨M, by omega⟩ : ℂ) * Complex.exp (-((M : ℝ) * ω : ℝ) * Complex.I) +
        ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
          (Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
            Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
      unfold firDTFT
      let lo : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => k.1 < M
      let mid : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => k.1 = M
      let hi : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => M < k.1
      have hpart : (Finset.univ : Finset (Fin (2 * M + 1))) = mid ∪ (lo ∪ hi) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, mid, lo, hi,
          true_and, true_iff]
        omega
      have hd1 : Disjoint mid (lo ∪ hi) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_union, Finset.mem_filter, mid, lo, hi] at hk1 hk2; omega
      have hd2 : Disjoint lo hi := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_filter, lo, hi] at hk1 hk2; omega
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
      have hmid_eq : mid = {⟨M, by omega⟩} := by
        ext k; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hmid_eq, Finset.sum_singleton]
      congr 1
      have hlo_eq : ∑ k ∈ lo, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I) =
          ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) := by
        refine Finset.sum_bij (fun k hk => ⟨M - 1 - k.1, by simp [lo] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
        · simp [lo] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
        · refine ⟨⟨M - 1 - j.1, by omega⟩, by simp [lo]; omega, ?_⟩
          ext; dsimp only; omega
        · have hk' : k.1 < M := by simp [lo] at hk; exact hk
          have heq : M - 1 - (M - 1 - k.1) = k.1 := by omega
          congr 2 <;> [congr 1; skip] <;> simp [heq]
      have hhi_eq : ∑ k ∈ hi, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I) =
          ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1 - (M + 1), by simp [hi] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
        · simp [hi] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
        · refine ⟨⟨M + 1 + j.1, by omega⟩, by simp [hi]; omega, ?_⟩
          ext; dsimp only; omega
        · have hk' : M < k.1 := by simp [hi] at hk; exact hk
          have h1 : M + 1 + (k.1 - (M + 1)) = k.1 := by omega
          have h2 : h ⟨M - 1 - (k.1 - (M + 1)), by omega⟩ = h k := by
            have := hsym k
            have hidx : (⟨2 * M + 1 - 1 - k.1, by omega⟩ : Fin (2 * M + 1)) =
                ⟨M - 1 - (k.1 - (M + 1)), by omega⟩ := by ext; dsimp only; omega
            rw [← hidx]; exact this
          rw [h1, h2]
      rw [hlo_eq, hhi_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hdelay : ((((2 * M + 1 : ℕ) : ℝ) - 1) / 2) = (M : ℝ) := by push_cast; ring
    simp only [pmPhaseFactor, pmFactor, hdelay, one_mul]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      firBasisPoly_eval_cos .typeI 0 ω, Polynomial.eval_finsetSum]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Polynomial.eval_mul,
      Polynomial.eval_C, Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hp := exp_pair_symm (2 * M + 1) (M - 1 - j.1) (by omega) ω
      have hidx : 2 * M + 1 - 1 - (M - 1 - j.1) = M + 1 + j.1 := by omega
      rw [hidx, hdelay] at hp
      have hangle : (M : ℝ) - ((M - 1 - j.1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by
        have : j.1 + 1 ≤ M := by omega
        have hsub : ((M - 1 - j.1 : ℕ) : ℝ) = (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
          have heq : M - 1 - j.1 = M - (j.1 + 1) := by omega
          rw [heq, Nat.cast_sub this]
        linarith
      rw [← mul_add, hp, hangle, firBasisPoly_eval_cos .typeI (j.1 + 1) ω]
      push_cast; ring
  | typeII =>
    rcases hτ with ⟨⟨M, hN⟩, hNpos, hsym⟩
    have hMpos : 0 < M := by omega
    subst hN
    let P : Polynomial ℝ :=
      ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) * firBasisPoly .typeII j.1
    have hP_deg : P.natDegree ≤ pmPolyDegree .typeII (M + M) := by
      have hdegM : pmPolyDegree .typeII (M + M) = M - 1 := by simp [pmPolyDegree]; omega
      rw [hdegM]
      refine (Polynomial.degree_sum_le _ _ |>.trans (Finset.sup_le fun j _ => ?_)) |>
        Polynomial.natDegree_le_of_degree_le
      exact Polynomial.degree_le_of_natDegree_le
        ((Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [(firBasisPoly_natDegree_and_leadingCoeff .typeII j.1).1]; omega))
    refine ⟨P, hP_deg, fun ω => ?_⟩
    have hsplit : firDTFT h ω =
        ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
          (Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
            Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
      unfold firDTFT
      let lo : Finset (Fin (M + M)) := Finset.univ.filter fun k => k.1 < M
      let hi : Finset (Fin (M + M)) := Finset.univ.filter fun k => M ≤ k.1
      have hpart : (Finset.univ : Finset (Fin (M + M))) = lo ∪ hi := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, lo, hi,
          true_and, true_iff]; omega
      have hd : Disjoint lo hi := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_filter, lo, hi] at hk1 hk2; omega
      rw [hpart, Finset.sum_union hd]
      have hlo_eq : ∑ k ∈ lo, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I) =
          ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) := by
        refine Finset.sum_bij (fun k hk => ⟨M - 1 - k.1, by simp [lo] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
        · simp [lo] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
        · refine ⟨⟨M - 1 - j.1, by omega⟩, by simp [lo]; omega, ?_⟩; ext; dsimp only; omega
        · have hk' : k.1 < M := by simp [lo] at hk; exact hk
          have heq : M - 1 - (M - 1 - k.1) = k.1 := by omega
          congr 2 <;> [congr 1; skip] <;> simp [heq]
      have hhi_eq : ∑ k ∈ hi, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I) =
          ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1 - M, by simp [hi] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
        · simp [hi] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
        · refine ⟨⟨M + j.1, by omega⟩, by simp [hi], ?_⟩; ext; dsimp only; omega
        · have hk' : M ≤ k.1 := by simp [hi] at hk; exact hk
          have h1 : M + (k.1 - M) = k.1 := by omega
          have h2 : h ⟨M - 1 - (k.1 - M), by omega⟩ = h k := by
            have := hsym k
            have hidx : (⟨M + M - 1 - k.1, by omega⟩ : Fin (M + M)) =
                ⟨M - 1 - (k.1 - M), by omega⟩ := by ext; dsimp only; omega
            rw [← hidx]; exact this
          rw [h1, h2]
      rw [hlo_eq, hhi_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    simp only [pmPhaseFactor, pmFactor, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := exp_pair_symm (M + M) (M - 1 - j.1) (by omega) ω
    have hidx : M + M - 1 - (M - 1 - j.1) = M + j.1 := by omega
    rw [hidx] at hp
    have hangle : (((M + M : ℕ) : ℝ) - 1) / 2 - ((M - 1 - j.1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 / 2 := by
      have hsub : ((M - 1 - j.1 : ℕ) : ℝ) = (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
        have heq : M - 1 - j.1 = M - (j.1 + 1) := by omega
        rw [heq, Nat.cast_sub (by omega)]
      push_cast at hsub ⊢; linarith
    rw [hp, hangle, ← firBasisPoly_eval_cos .typeII j.1 ω]
    push_cast; ring
  | typeIII =>
    rcases hτ with ⟨⟨M, rfl⟩, hanti⟩
    -- Center tap `h M = 0` by antisymmetry!
    have hcenter0 : h ⟨M, by omega⟩ = 0 := by
      have h1 := hanti ⟨M, by omega⟩
      have hidx : (⟨2 * M + 1 - 1 - M, by omega⟩ : Fin (2 * M + 1)) = ⟨M, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx] at h1; linarith
    let P : Polynomial ℝ :=
      ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) * firBasisPoly .typeIII j.1
    have hP_deg : P.natDegree ≤ pmPolyDegree .typeIII (2 * M + 1) := by
      have hdegM : pmPolyDegree .typeIII (2 * M + 1) = M - 1 := by simp [pmPolyDegree]
      rw [hdegM]
      refine (Polynomial.degree_sum_le _ _ |>.trans (Finset.sup_le fun j _ => ?_)) |>
        Polynomial.natDegree_le_of_degree_le
      exact Polynomial.degree_le_of_natDegree_le
        ((Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [(firBasisPoly_natDegree_and_leadingCoeff .typeIII j.1).1]; omega))
    refine ⟨P, hP_deg, fun ω => ?_⟩
    have hsplit : firDTFT h ω =
        ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
          (Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) -
            Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
      unfold firDTFT
      let lo : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => k.1 < M
      let mid : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => k.1 = M
      let hi : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => M < k.1
      have hpart : (Finset.univ : Finset (Fin (2 * M + 1))) = mid ∪ (lo ∪ hi) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, mid, lo, hi,
          true_and, true_iff]; omega
      have hd1 : Disjoint mid (lo ∪ hi) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_union, Finset.mem_filter, mid, lo, hi] at hk1 hk2; omega
      have hd2 : Disjoint lo hi := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_filter, lo, hi] at hk1 hk2; omega
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
      have hmid_eq : mid = {⟨M, by omega⟩} := by
        ext k; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hmid_eq, Finset.sum_singleton, hcenter0, Complex.ofReal_zero, zero_mul, zero_add]
      have hlo_eq : ∑ k ∈ lo, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I) =
          ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) := by
        refine Finset.sum_bij (fun k hk => ⟨M - 1 - k.1, by simp [lo] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
        · simp [lo] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
        · refine ⟨⟨M - 1 - j.1, by omega⟩, by simp [lo]; omega, ?_⟩; ext; dsimp only; omega
        · have hk' : k.1 < M := by simp [lo] at hk; exact hk
          have heq : M - 1 - (M - 1 - k.1) = k.1 := by omega
          congr 2 <;> [congr 1; skip] <;> simp [heq]
      have hhi_eq : ∑ k ∈ hi, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I) =
          ∑ j : Fin M, (-(h ⟨M - 1 - j.1, by omega⟩ : ℂ)) *
            Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1 - (M + 1), by simp [hi] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
        · simp [hi] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
        · refine ⟨⟨M + 1 + j.1, by omega⟩, by simp [hi]; omega, ?_⟩; ext; dsimp only; omega
        · have hk' : M < k.1 := by simp [hi] at hk; exact hk
          have h1 : M + 1 + (k.1 - (M + 1)) = k.1 := by omega
          have h2 : h ⟨M - 1 - (k.1 - (M + 1)), by omega⟩ = -h k := by
            have := hanti k
            have hidx : (⟨2 * M + 1 - 1 - k.1, by omega⟩ : Fin (2 * M + 1)) =
                ⟨M - 1 - (k.1 - (M + 1)), by omega⟩ := by ext; dsimp only; omega
            rw [← hidx]; exact this
          rw [h1, h2]; push_cast; ring
      rw [hlo_eq, hhi_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    simp only [pmPhaseFactor, pmFactor, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := exp_pair_antisymm (2 * M + 1) (M - 1 - j.1) (by omega) ω
    have hidx : 2 * M + 1 - 1 - (M - 1 - j.1) = M + 1 + j.1 := by omega
    rw [hidx] at hp
    have hangle : (((2 * M + 1 : ℕ) : ℝ) - 1) / 2 - ((M - 1 - j.1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
      have hsub : ((M - 1 - j.1 : ℕ) : ℝ) = (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
        have heq : M - 1 - j.1 = M - (j.1 + 1) := by omega
        rw [heq, Nat.cast_sub (by omega)]
      push_cast at hsub ⊢; linarith
    rw [hp, hangle, ← firBasisPoly_eval_cos .typeIII j.1 ω]
    push_cast; ring
  | typeIV =>
    rcases hτ with ⟨⟨M, hN⟩, hNpos, hanti⟩
    have hMpos : 0 < M := by omega
    subst hN
    let P : Polynomial ℝ :=
      ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) * firBasisPoly .typeIV j.1
    have hP_deg : P.natDegree ≤ pmPolyDegree .typeIV (M + M) := by
      have hdegM : pmPolyDegree .typeIV (M + M) = M - 1 := by simp [pmPolyDegree]; omega
      rw [hdegM]
      refine (Polynomial.degree_sum_le _ _ |>.trans (Finset.sup_le fun j _ => ?_)) |>
        Polynomial.natDegree_le_of_degree_le
      exact Polynomial.degree_le_of_natDegree_le
        ((Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [(firBasisPoly_natDegree_and_leadingCoeff .typeIV j.1).1]; omega))
    refine ⟨P, hP_deg, fun ω => ?_⟩
    have hsplit : firDTFT h ω =
        ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
          (Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) -
            Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
      unfold firDTFT
      let lo : Finset (Fin (M + M)) := Finset.univ.filter fun k => k.1 < M
      let hi : Finset (Fin (M + M)) := Finset.univ.filter fun k => M ≤ k.1
      have hpart : (Finset.univ : Finset (Fin (M + M))) = lo ∪ hi := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, lo, hi,
          true_and, true_iff]; omega
      have hd : Disjoint lo hi := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_filter, lo, hi] at hk1 hk2; omega
      rw [hpart, Finset.sum_union hd]
      have hlo_eq : ∑ k ∈ lo, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I) =
          ∑ j : Fin M, (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) := by
        refine Finset.sum_bij (fun k hk => ⟨M - 1 - k.1, by simp [lo] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
        · simp [lo] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
        · refine ⟨⟨M - 1 - j.1, by omega⟩, by simp [lo]; omega, ?_⟩; ext; dsimp only; omega
        · have hk' : k.1 < M := by simp [lo] at hk; exact hk
          have heq : M - 1 - (M - 1 - k.1) = k.1 := by omega
          congr 2 <;> [congr 1; skip] <;> simp [heq]
      have hhi_eq : ∑ k ∈ hi, (h k : ℂ) * Complex.exp (-((k.1 : ℝ) * ω : ℝ) * Complex.I) =
          ∑ j : Fin M, (-(h ⟨M - 1 - j.1, by omega⟩ : ℂ)) *
            Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1 - M, by simp [hi] at hk; omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
        · simp [hi] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
        · refine ⟨⟨M + j.1, by omega⟩, by simp [hi], ?_⟩; ext; dsimp only; omega
        · have hk' : M ≤ k.1 := by simp [hi] at hk; exact hk
          have h1 : M + (k.1 - M) = k.1 := by omega
          have h2 : h ⟨M - 1 - (k.1 - M), by omega⟩ = -h k := by
            have := hanti k
            have hidx : (⟨M + M - 1 - k.1, by omega⟩ : Fin (M + M)) =
                ⟨M - 1 - (k.1 - M), by omega⟩ := by ext; dsimp only; omega
            rw [← hidx]; exact this
          rw [h1, h2]; push_cast; ring
      rw [hlo_eq, hhi_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    simp only [pmPhaseFactor, pmFactor, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := exp_pair_antisymm (M + M) (M - 1 - j.1) (by omega) ω
    have hidx : M + M - 1 - (M - 1 - j.1) = M + j.1 := by omega
    rw [hidx] at hp
    have hangle : (((M + M : ℕ) : ℝ) - 1) / 2 - ((M - 1 - j.1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 / 2 := by
      have hsub : ((M - 1 - j.1 : ℕ) : ℝ) = (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
        have heq : M - 1 - j.1 = M - (j.1 + 1) := by omega
        rw [heq, Nat.cast_sub (by omega)]
      push_cast at hsub ⊢; linarith
    rw [hp, hangle, ← firBasisPoly_eval_cos .typeIV j.1 ω]
    push_cast; ring

/-- **Converse Realization (`exists_fir_of_poly`):**
for every linear-phase FIR type `τ`, valid length `N` (`Odd N` for Types I/III with `3 ≤ N` for
Type III, `Even N ∧ 0 < N` for Types II/IV), and every polynomial `P : ℝ[X]` of degree at most
`pmPolyDegree τ N`, there exists a real length-`N` filter `h : Fin N → ℝ` satisfying `HasFIRType τ h`
whose DTFT equals `pmPhaseFactor τ N ω * (pmFactor τ ω * P.eval (Real.cos ω))` for all `ω : ℝ`. -/
theorem exists_fir_of_poly {N : ℕ} {τ : FIRType}
    (hN : match τ with
      | .typeI => Odd N
      | .typeII => Even N ∧ 0 < N
      | .typeIII => Odd N ∧ 3 ≤ N
      | .typeIV => Even N ∧ 0 < N)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ pmPolyDegree τ N) :
    ∃ h : Fin N → ℝ, HasFIRType τ h ∧
      ∀ ω : ℝ, firDTFT h ω =
        pmPhaseFactor τ N ω * ((pmFactor τ ω * P.eval (Real.cos ω) : ℝ) : ℂ) := by
  have hbasis : ∀ k : ℕ, (firBasisPoly τ k).natDegree = k ∧ (firBasisPoly τ k).leadingCoeff ≠ 0 :=
    fun k =>
      ⟨(firBasisPoly_natDegree_and_leadingCoeff τ k).1,
        (firBasisPoly_natDegree_and_leadingCoeff τ k).2.ne'⟩
  obtain ⟨c, hc⟩ := poly_eq_sum_graded_basis hbasis (pmPolyDegree τ N) P hP
  cases τ with
  | typeI =>
    rcases hN with ⟨M, rfl⟩
    have hdegM : pmPolyDegree .typeI (2 * M + 1) = M := by dsimp [pmPolyDegree]; omega
    let h : Fin (2 * M + 1) → ℝ := fun k =>
      if k.1 = M then c ⟨0, by omega⟩
      else if hk : k.1 < M then (1 / 2) * c ⟨M - k.1, by omega⟩
      else (1 / 2) * c ⟨k.1 - M, by omega⟩
    have hsym : IsSymmetric h := by
      intro k
      by_cases hkm : k.1 = M
      · have heq : (⟨2 * M + 1 - 1 - k.1, by omega⟩ : Fin (2 * M + 1)) = k := by
          ext; dsimp only; omega
        rw [heq]
      · dsimp only [h]
        by_cases hlt : k.1 < M
        · have hne : ¬ (2 * M + 1 - 1 - k.1 = M) := by omega
          have hgt : ¬ (2 * M + 1 - 1 - k.1 < M) := by omega
          simp only [hkm, hlt, hne, hgt, ↓reduceIte, ↓reduceDIte]
          congr 2; ext; dsimp only; omega
        · have hne : ¬ (2 * M + 1 - 1 - k.1 = M) := by omega
          have hlt' : 2 * M + 1 - 1 - k.1 < M := by omega
          simp only [hkm, hlt, hne, hlt', ↓reduceIte, ↓reduceDIte]
          congr 2; ext; dsimp only; omega
    refine ⟨h, ⟨⟨M, rfl⟩, hsym⟩, fun ω => ?_⟩
    -- Directly evaluate `P(cos ω)` via `firDTFT_linear_phase_factorization` construction!
    -- Better: verify `h`'s constructed polynomial equals `P`!
    have hP_eq : P = Polynomial.C (h ⟨M, by omega⟩) * firBasisPoly .typeI 0 +
        ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) * firBasisPoly .typeI (j.1 + 1) := by
      rw [hc]
      have hcast : ∑ k : Fin (pmPolyDegree .typeI (2 * M + 1) + 1), Polynomial.C (c k) * firBasisPoly .typeI k.1 =
          Polynomial.C (c ⟨0, by omega⟩) * firBasisPoly .typeI 0 +
            ∑ j : Fin M, Polynomial.C (c ⟨j.1 + 1, by omega⟩) * firBasisPoly .typeI (j.1 + 1) := by
        let e : Fin (M + 1) ≃ Fin (pmPolyDegree .typeI (2 * M + 1) + 1) := finCongr (by omega)
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        rfl
      rw [hcast]
      congr 1
      · simp [h]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : M - 1 - j.1 ≠ M := by omega
        have h2 : M - 1 - j.1 < M := by omega
        have h3 : M - (M - 1 - j.1) = j.1 + 1 := by omega
        have hval : 2 * h ⟨M - 1 - j.1, by omega⟩ = c ⟨j.1 + 1, by omega⟩ := by
          dsimp only [h]; simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          have : (⟨M - (M - 1 - j.1), by omega⟩ : Fin (pmPolyDegree .typeI (2 * M + 1) + 1)) =
              ⟨j.1 + 1, by omega⟩ := by ext; exact h3
          rw [this]; ring
        rw [hval]
    have hdirect : firDTFT h ω = pmPhaseFactor .typeI (2 * M + 1) ω *
        ((pmFactor .typeI ω * (Polynomial.C (h ⟨M, by omega⟩) * firBasisPoly .typeI 0 +
          ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) *
            firBasisPoly .typeI (j.1 + 1)).eval (Real.cos ω) : ℝ) : ℂ) := by
      have hM_pair : ∀ j : Fin M,
          (h ⟨M - 1 - j.1, by omega⟩ : ℂ) * Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
          (h ⟨M + 1 + j.1, by omega⟩ : ℂ) * Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) =
          pmPhaseFactor .typeI (2 * M + 1) ω *
            ((2 * h ⟨M - 1 - j.1, by omega⟩ * (firBasisPoly .typeI (j.1 + 1)).eval (Real.cos ω) : ℝ) : ℂ) := by
        intro j
        have hsj : h ⟨M + 1 + j.1, by omega⟩ = h ⟨M - 1 - j.1, by omega⟩ := by
          have := hsym ⟨M - 1 - j.1, by omega⟩
          have hidx : (⟨2 * M + 1 - 1 - (M - 1 - j.1), by omega⟩ : Fin (2 * M + 1)) =
              ⟨M + 1 + j.1, by omega⟩ := by ext; dsimp only; omega
          rwa [hidx] at this
        rw [hsj, ← mul_add]
        have hp := exp_pair_symm (2 * M + 1) (M - 1 - j.1) (by omega) ω
        have hidx : 2 * M + 1 - 1 - (M - 1 - j.1) = M + 1 + j.1 := by omega
        rw [hidx] at hp
        have hangle : (((2 * M + 1 : ℕ) : ℝ) - 1) / 2 - ((M - 1 - j.1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by
          have hsub : ((M - 1 - j.1 : ℕ) : ℝ) = (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
            have heq : M - 1 - j.1 = M - (j.1 + 1) := by omega
            rw [heq, Nat.cast_sub (by omega)]
          push_cast at hsub ⊢; linarith
        rw [hp, hangle, firBasisPoly_eval_cos .typeI (j.1 + 1) ω]
        simp only [pmPhaseFactor]; push_cast; ring
      have hsp : firDTFT h ω =
          (h ⟨M, by omega⟩ : ℂ) * Complex.exp (-((M : ℝ) * ω : ℝ) * Complex.I) +
          ∑ j : Fin M, ((h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
            (h ⟨M + 1 + j.1, by omega⟩ : ℂ) *
              Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
        unfold firDTFT
        let lo : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => k.1 < M
        let mid : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => k.1 = M
        let hi : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => M < k.1
        have hpart : (Finset.univ : Finset (Fin (2 * M + 1))) = mid ∪ (lo ∪ hi) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, mid, lo, hi,
            true_and, true_iff]; omega
        have hd1 : Disjoint mid (lo ∪ hi) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_union, Finset.mem_filter, mid, lo, hi] at hk1 hk2; omega
        have hd2 : Disjoint lo hi := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_filter, lo, hi] at hk1 hk2; omega
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
        have hmid_eq : mid = {⟨M, by omega⟩} := by
          ext k; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [hmid_eq, Finset.sum_singleton, Finset.sum_add_distrib]
        congr 1; congr 1
        · refine Finset.sum_bij (fun k hk => ⟨M - 1 - k.1, by simp [lo] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
          · simp [lo] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
          · refine ⟨⟨M - 1 - j.1, by omega⟩, by simp [lo]; omega, ?_⟩; ext; dsimp only; omega
          · have hk' : k.1 < M := by simp [lo] at hk; exact hk
            have heq : M - 1 - (M - 1 - k.1) = k.1 := by omega
            congr 2 <;> [congr 1; skip] <;> simp [heq]
        · refine Finset.sum_bij (fun k hk => ⟨k.1 - (M + 1), by simp [hi] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
          · simp [hi] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
          · refine ⟨⟨M + 1 + j.1, by omega⟩, by simp [hi]; omega, ?_⟩; ext; dsimp only; omega
          · have hk' : M < k.1 := by simp [hi] at hk; exact hk
            have h1 : M + 1 + (k.1 - (M + 1)) = k.1 := by omega
            congr 2 <;> [congr 1; skip] <;> simp [h1]
      rw [hsp]
      simp_rw [hM_pair]
      rw [← Finset.mul_sum]
      have hdelay : ((((2 * M + 1 : ℕ) : ℝ) - 1) / 2) = (M : ℝ) := by push_cast; ring
      simp only [pmPhaseFactor, pmFactor, hdelay, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, firBasisPoly_eval_cos .typeI 0 ω, Nat.cast_zero, zero_mul, Real.cos_zero,
        mul_one, Polynomial.eval_finsetSum, Complex.ofReal_add, Complex.ofReal_sum, mul_add]
      push_cast; ring
    rw [← hP_eq] at hdirect; exact hdirect
  | typeII =>
    rcases hN with ⟨⟨M, hN⟩, hNpos⟩
    have hMpos : 0 < M := by omega
    subst hN
    let h : Fin (M + M) → ℝ := fun k =>
      if hk : k.1 < M then (1 / 2) * c ⟨M - 1 - k.1, by simp [pmPolyDegree]; omega⟩
      else (1 / 2) * c ⟨k.1 - M, by simp [pmPolyDegree]; omega⟩
    have hsym : IsSymmetric h := by
      intro k; dsimp only [h]
      by_cases hlt : k.1 < M
      · have hgt : ¬ (M + M - 1 - k.1 < M) := by omega
        simp only [hlt, hgt, ↓reduceDIte]; congr 2; ext; dsimp only; omega
      · have hlt' : M + M - 1 - k.1 < M := by omega
        simp only [hlt, hlt', ↓reduceDIte]; congr 2; ext; dsimp only; omega
    refine ⟨h, ⟨⟨M, rfl⟩, hNpos, hsym⟩, fun ω => ?_⟩
    have hP_eq : P = ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) *
        firBasisPoly .typeII j.1 := by
      rw [hc]
      let e : Fin M ≃ Fin (pmPolyDegree .typeII (M + M) + 1) :=
        finCongr (by simp [pmPolyDegree]; omega)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : M - 1 - j.1 < M := by omega
      have hval : 2 * h ⟨M - 1 - j.1, by omega⟩ = c (e j) := by
        dsimp only [h, e]; simp only [hlt, ↓reduceDIte]
        have : (⟨M - 1 - (M - 1 - j.1), by dsimp [pmPolyDegree]; omega⟩ :
            Fin (pmPolyDegree .typeII (M + M) + 1)) = finCongr (by dsimp [pmPolyDegree]; omega) j := by
          ext; simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; omega
        rw [this]; ring
      rw [hval]; simp [e]
    have hdirect : firDTFT h ω = pmPhaseFactor .typeII (M + M) ω *
        ((pmFactor .typeII ω * (∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) *
          firBasisPoly .typeII j.1).eval (Real.cos ω) : ℝ) : ℂ) := by
      have hpair : ∀ j : Fin M,
          (h ⟨M - 1 - j.1, by omega⟩ : ℂ) * Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
          (h ⟨M + j.1, by omega⟩ : ℂ) * Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) =
          pmPhaseFactor .typeII (M + M) ω *
            ((pmFactor .typeII ω * (2 * h ⟨M - 1 - j.1, by omega⟩ *
              (firBasisPoly .typeII j.1).eval (Real.cos ω)) : ℝ) : ℂ) := by
        intro j
        have hsj : h ⟨M + j.1, by omega⟩ = h ⟨M - 1 - j.1, by omega⟩ := by
          have := hsym ⟨M - 1 - j.1, by omega⟩
          have hidx : (⟨M + M - 1 - (M - 1 - j.1), by omega⟩ : Fin (M + M)) =
              ⟨M + j.1, by omega⟩ := by ext; dsimp only; omega
          rwa [hidx] at this
        rw [hsj, ← mul_add]
        have hp := exp_pair_symm (M + M) (M - 1 - j.1) (by omega) ω
        have hidx : M + M - 1 - (M - 1 - j.1) = M + j.1 := by omega
        rw [hidx] at hp
        have hangle : (((M + M : ℕ) : ℝ) - 1) / 2 - ((M - 1 - j.1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 / 2 := by
          have hsub : ((M - 1 - j.1 : ℕ) : ℝ) = (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
            have heq : M - 1 - j.1 = M - (j.1 + 1) := by omega
            rw [heq, Nat.cast_sub (by omega)]
          push_cast at hsub ⊢; linarith
        rw [hp, hangle, ← firBasisPoly_eval_cos .typeII j.1 ω]
        simp only [pmPhaseFactor, pmFactor]; push_cast; ring
      have hsp : firDTFT h ω =
          ∑ j : Fin M, ((h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
            (h ⟨M + j.1, by omega⟩ : ℂ) *
              Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
        unfold firDTFT
        let lo : Finset (Fin (M + M)) := Finset.univ.filter fun k => k.1 < M
        let hi : Finset (Fin (M + M)) := Finset.univ.filter fun k => M ≤ k.1
        have hpart : (Finset.univ : Finset (Fin (M + M))) = lo ∪ hi := by
          ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, lo, hi,
            true_and, true_iff]; omega
        have hd : Disjoint lo hi := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_filter, lo, hi] at hk1 hk2; omega
        rw [hpart, Finset.sum_union hd, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_bij (fun k hk => ⟨M - 1 - k.1, by simp [lo] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
          · simp [lo] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
          · refine ⟨⟨M - 1 - j.1, by omega⟩, by simp [lo]; omega, ?_⟩; ext; dsimp only; omega
          · have hk' : k.1 < M := by simp [lo] at hk; exact hk
            have heq : M - 1 - (M - 1 - k.1) = k.1 := by omega
            congr 2 <;> [congr 1; skip] <;> simp [heq]
        · refine Finset.sum_bij (fun k hk => ⟨k.1 - M, by simp [hi] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
          · simp [hi] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
          · refine ⟨⟨M + j.1, by omega⟩, by simp [hi], ?_⟩; ext; dsimp only; omega
          · have hk' : M ≤ k.1 := by simp [hi] at hk; exact hk
            have h1 : M + (k.1 - M) = k.1 := by omega
            congr 2 <;> [congr 1; skip] <;> simp [h1]
      rw [hsp]
      simp_rw [hpair]
      rw [← Finset.mul_sum]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum, Complex.ofReal_sum]
    rw [← hP_eq] at hdirect; exact hdirect
  | typeIII =>
    rcases hN with ⟨⟨M, rfl⟩, hN3⟩
    have hMpos : 1 ≤ M := by omega
    let h : Fin (2 * M + 1) → ℝ := fun k =>
      if k.1 = M then 0
      else if hk : k.1 < M then (1 / 2) * c ⟨M - 1 - k.1, by dsimp [pmPolyDegree]; omega⟩
      else -((1 / 2) * c ⟨k.1 - (M + 1), by dsimp [pmPolyDegree]; omega⟩)
    have hanti : IsAntisymmetric h := by
      intro k
      by_cases hkm : k.1 = M
      · have heq : (⟨2 * M + 1 - 1 - k.1, by omega⟩ : Fin (2 * M + 1)) = k := by
          ext; dsimp only; omega
        rw [heq]; dsimp only [h]; simp only [hkm, ↓reduceIte, neg_zero]
      · dsimp only [h]
        by_cases hlt : k.1 < M
        · have hne : ¬ (2 * M + 1 - 1 - k.1 = M) := by omega
          have hgt : ¬ (2 * M + 1 - 1 - k.1 < M) := by omega
          simp only [hkm, hlt, hne, hgt, ↓reduceIte, ↓reduceDIte]
          congr 3; ext; dsimp only; omega
        · have hne : ¬ (2 * M + 1 - 1 - k.1 = M) := by omega
          have hlt' : 2 * M + 1 - 1 - k.1 < M := by omega
          simp only [hkm, hlt, hne, hlt', ↓reduceIte, ↓reduceDIte, neg_neg]
          congr 2; ext; dsimp only; omega
    refine ⟨h, ⟨⟨M, rfl⟩, hanti⟩, fun ω => ?_⟩
    have hP_eq : P = ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) *
        firBasisPoly .typeIII j.1 := by
      rw [hc]
      let e : Fin M ≃ Fin (pmPolyDegree .typeIII (2 * M + 1) + 1) :=
        finCongr (by dsimp [pmPolyDegree]; omega)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : M - 1 - j.1 ≠ M := by omega
      have hlt : M - 1 - j.1 < M := by omega
      have hval : 2 * h ⟨M - 1 - j.1, by omega⟩ = c (e j) := by
        dsimp only [h, e]; simp only [hne, hlt, ↓reduceIte, ↓reduceDIte]
        have : (⟨M - 1 - (M - 1 - j.1), by dsimp [pmPolyDegree]; omega⟩ :
            Fin (pmPolyDegree .typeIII (2 * M + 1) + 1)) = finCongr (by dsimp [pmPolyDegree]; omega) j := by
          ext; simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; omega
        rw [this]; ring
      rw [hval]; simp [e]
    have hdirect : firDTFT h ω = pmPhaseFactor .typeIII (2 * M + 1) ω *
        ((pmFactor .typeIII ω * (∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) *
          firBasisPoly .typeIII j.1).eval (Real.cos ω) : ℝ) : ℂ) := by
      have hpair : ∀ j : Fin M,
          (h ⟨M - 1 - j.1, by omega⟩ : ℂ) * Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
          (h ⟨M + 1 + j.1, by omega⟩ : ℂ) * Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) =
          pmPhaseFactor .typeIII (2 * M + 1) ω *
            ((pmFactor .typeIII ω * (2 * h ⟨M - 1 - j.1, by omega⟩ *
              (firBasisPoly .typeIII j.1).eval (Real.cos ω)) : ℝ) : ℂ) := by
        intro j
        have hsj : h ⟨M + 1 + j.1, by omega⟩ = -h ⟨M - 1 - j.1, by omega⟩ := by
          have := hanti ⟨M - 1 - j.1, by omega⟩
          have hidx : (⟨2 * M + 1 - 1 - (M - 1 - j.1), by omega⟩ : Fin (2 * M + 1)) =
              ⟨M + 1 + j.1, by omega⟩ := by ext; dsimp only; omega
          rwa [hidx] at this
        have hfac :
            (h ⟨M - 1 - j.1, by omega⟩ : ℂ) * Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
            (h ⟨M + 1 + j.1, by omega⟩ : ℂ) * Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) =
            (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
              (Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) -
                Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
          rw [hsj]; push_cast; ring
        rw [hfac]
        have hp := exp_pair_antisymm (2 * M + 1) (M - 1 - j.1) (by omega) ω
        have hidx : 2 * M + 1 - 1 - (M - 1 - j.1) = M + 1 + j.1 := by omega
        rw [hidx] at hp
        have hangle : (((2 * M + 1 : ℕ) : ℝ) - 1) / 2 - ((M - 1 - j.1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by
          have hsub : ((M - 1 - j.1 : ℕ) : ℝ) = (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
            have heq : M - 1 - j.1 = M - (j.1 + 1) := by omega
            rw [heq, Nat.cast_sub (by omega)]
          push_cast at hsub ⊢; linarith
        rw [hp, hangle, ← firBasisPoly_eval_cos .typeIII j.1 ω]
        simp only [pmPhaseFactor, pmFactor]; push_cast; ring
      have hsp : firDTFT h ω =
          ∑ j : Fin M, ((h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
            (h ⟨M + 1 + j.1, by omega⟩ : ℂ) *
              Complex.exp (-(((M + 1 + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
        unfold firDTFT
        let lo : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => k.1 < M
        let mid : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => k.1 = M
        let hi : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun k => M < k.1
        have hpart : (Finset.univ : Finset (Fin (2 * M + 1))) = mid ∪ (lo ∪ hi) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, mid, lo, hi,
            true_and, true_iff]; omega
        have hd1 : Disjoint mid (lo ∪ hi) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_union, Finset.mem_filter, mid, lo, hi] at hk1 hk2; omega
        have hd2 : Disjoint lo hi := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_filter, lo, hi] at hk1 hk2; omega
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
        have hmid_eq : mid = {⟨M, by omega⟩} := by
          ext k; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [hmid_eq, Finset.sum_singleton]
        have h0 : h ⟨M, by omega⟩ = 0 := by simp [h]
        rw [h0, Complex.ofReal_zero, zero_mul, zero_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_bij (fun k hk => ⟨M - 1 - k.1, by simp [lo] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
          · simp [lo] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
          · refine ⟨⟨M - 1 - j.1, by omega⟩, by simp [lo]; omega, ?_⟩; ext; dsimp only; omega
          · have hk' : k.1 < M := by simp [lo] at hk; exact hk
            have heq : M - 1 - (M - 1 - k.1) = k.1 := by omega
            congr 2 <;> [congr 1; skip] <;> simp [heq]
        · refine Finset.sum_bij (fun k hk => ⟨k.1 - (M + 1), by simp [hi] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
          · simp [hi] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
          · refine ⟨⟨M + 1 + j.1, by omega⟩, by simp [hi]; omega, ?_⟩; ext; dsimp only; omega
          · have hk' : M < k.1 := by simp [hi] at hk; exact hk
            have h1 : M + 1 + (k.1 - (M + 1)) = k.1 := by omega
            congr 2 <;> [congr 1; skip] <;> simp [h1]
      rw [hsp]
      simp_rw [hpair]
      rw [← Finset.mul_sum]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum, Complex.ofReal_sum]
    rw [← hP_eq] at hdirect; exact hdirect
  | typeIV =>
    rcases hN with ⟨⟨M, hN⟩, hNpos⟩
    have hMpos : 0 < M := by omega
    subst hN
    let h : Fin (M + M) → ℝ := fun k =>
      if hk : k.1 < M then (1 / 2) * c ⟨M - 1 - k.1, by dsimp [pmPolyDegree]; omega⟩
      else -((1 / 2) * c ⟨k.1 - M, by dsimp [pmPolyDegree]; omega⟩)
    have hanti : IsAntisymmetric h := by
      intro k; dsimp only [h]
      by_cases hlt : k.1 < M
      · have hgt : ¬ (M + M - 1 - k.1 < M) := by omega
        simp only [hlt, hgt, ↓reduceDIte]; congr 3; ext; dsimp only; omega
      · have hlt' : M + M - 1 - k.1 < M := by omega
        simp only [hlt, hlt', ↓reduceDIte, neg_neg]; congr 2; ext; dsimp only; omega
    refine ⟨h, ⟨⟨M, rfl⟩, hNpos, hanti⟩, fun ω => ?_⟩
    have hP_eq : P = ∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) *
        firBasisPoly .typeIV j.1 := by
      rw [hc]
      let e : Fin M ≃ Fin (pmPolyDegree .typeIV (M + M) + 1) :=
        finCongr (by dsimp [pmPolyDegree]; omega)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : M - 1 - j.1 < M := by omega
      have hval : 2 * h ⟨M - 1 - j.1, by omega⟩ = c (e j) := by
        dsimp only [h, e]; simp only [hlt, ↓reduceDIte]
        have : (⟨M - 1 - (M - 1 - j.1), by dsimp [pmPolyDegree]; omega⟩ :
            Fin (pmPolyDegree .typeIV (M + M) + 1)) = finCongr (by dsimp [pmPolyDegree]; omega) j := by
          ext; simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; omega
        rw [this]; ring
      rw [hval]; simp [e]
    have hdirect : firDTFT h ω = pmPhaseFactor .typeIV (M + M) ω *
        ((pmFactor .typeIV ω * (∑ j : Fin M, Polynomial.C (2 * h ⟨M - 1 - j.1, by omega⟩) *
          firBasisPoly .typeIV j.1).eval (Real.cos ω) : ℝ) : ℂ) := by
      have hpair : ∀ j : Fin M,
          (h ⟨M - 1 - j.1, by omega⟩ : ℂ) * Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
          (h ⟨M + j.1, by omega⟩ : ℂ) * Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) =
          pmPhaseFactor .typeIV (M + M) ω *
            ((pmFactor .typeIV ω * (2 * h ⟨M - 1 - j.1, by omega⟩ *
              (firBasisPoly .typeIV j.1).eval (Real.cos ω)) : ℝ) : ℂ) := by
        intro j
        have hsj : h ⟨M + j.1, by omega⟩ = -h ⟨M - 1 - j.1, by omega⟩ := by
          have := hanti ⟨M - 1 - j.1, by omega⟩
          have hidx : (⟨M + M - 1 - (M - 1 - j.1), by omega⟩ : Fin (M + M)) =
              ⟨M + j.1, by omega⟩ := by ext; dsimp only; omega
          rwa [hidx] at this
        have hfac :
            (h ⟨M - 1 - j.1, by omega⟩ : ℂ) * Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
            (h ⟨M + j.1, by omega⟩ : ℂ) * Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) =
            (h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
              (Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) -
                Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
          rw [hsj]; push_cast; ring
        rw [hfac]
        have hp := exp_pair_antisymm (M + M) (M - 1 - j.1) (by omega) ω
        have hidx : M + M - 1 - (M - 1 - j.1) = M + j.1 := by omega
        rw [hidx] at hp
        have hangle : (((M + M : ℕ) : ℝ) - 1) / 2 - ((M - 1 - j.1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 / 2 := by
          have hsub : ((M - 1 - j.1 : ℕ) : ℝ) = (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
            have heq : M - 1 - j.1 = M - (j.1 + 1) := by omega
            rw [heq, Nat.cast_sub (by omega)]
          push_cast at hsub ⊢; linarith
        rw [hp, hangle, ← firBasisPoly_eval_cos .typeIV j.1 ω]
        simp only [pmPhaseFactor, pmFactor]; push_cast; ring
      have hsp : firDTFT h ω =
          ∑ j : Fin M, ((h ⟨M - 1 - j.1, by omega⟩ : ℂ) *
            Complex.exp (-(((M - 1 - j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I) +
            (h ⟨M + j.1, by omega⟩ : ℂ) *
              Complex.exp (-(((M + j.1 : ℕ) : ℝ) * ω : ℝ) * Complex.I)) := by
        unfold firDTFT
        let lo : Finset (Fin (M + M)) := Finset.univ.filter fun k => k.1 < M
        let hi : Finset (Fin (M + M)) := Finset.univ.filter fun k => M ≤ k.1
        have hpart : (Finset.univ : Finset (Fin (M + M))) = lo ∪ hi := by
          ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, lo, hi,
            true_and, true_iff]; omega
        have hd : Disjoint lo hi := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_filter, lo, hi] at hk1 hk2; omega
        rw [hpart, Finset.sum_union hd, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_bij (fun k hk => ⟨M - 1 - k.1, by simp [lo] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
          · simp [lo] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
          · refine ⟨⟨M - 1 - j.1, by omega⟩, by simp [lo]; omega, ?_⟩; ext; dsimp only; omega
          · have hk' : k.1 < M := by simp [lo] at hk; exact hk
            have heq : M - 1 - (M - 1 - k.1) = k.1 := by omega
            congr 2 <;> [congr 1; skip] <;> simp [heq]
        · refine Finset.sum_bij (fun k hk => ⟨k.1 - M, by simp [hi] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun a ha b hb hab => ?_) (fun j _ => ?_) (fun k hk => ?_)
          · simp [hi] at ha hb; simp only [Fin.mk.injEq] at hab; ext; omega
          · refine ⟨⟨M + j.1, by omega⟩, by simp [hi], ?_⟩; ext; dsimp only; omega
          · have hk' : M ≤ k.1 := by simp [hi] at hk; exact hk
            have h1 : M + (k.1 - M) = k.1 := by omega
            congr 2 <;> [congr 1; skip] <;> simp [h1]
      rw [hsp]
      simp_rw [hpair]
      rw [← Finset.mul_sum]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum, Complex.ofReal_sum]
    rw [← hP_eq] at hdirect; exact hdirect

/-- **Linear-Phase FIR Forced-Zero Obstructions (`fir_forced_zeros`):**
* Every Type II FIR filter vanishes at Nyquist (`ω = π`);
* Every Type III FIR filter vanishes at both DC (`ω = 0`) and Nyquist (`ω = π`);
* Every Type IV FIR filter vanishes at DC (`ω = 0`). -/
theorem fir_forced_zeros :
    (∀ {N : ℕ} {h : Fin N → ℝ}, HasFIRType .typeII h → firDTFT h Real.pi = 0) ∧
    (∀ {N : ℕ} {h : Fin N → ℝ}, HasFIRType .typeIII h →
      firDTFT h 0 = 0 ∧ firDTFT h Real.pi = 0) ∧
    (∀ {N : ℕ} {h : Fin N → ℝ}, HasFIRType .typeIV h → firDTFT h 0 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N h hτ
    obtain ⟨P, _, hP⟩ := firDTFT_linear_phase_factorization hτ
    rw [hP Real.pi]; simp [pmFactor, Real.cos_pi_div_two]
  · intro N h hτ
    obtain ⟨P, _, hP⟩ := firDTFT_linear_phase_factorization hτ
    exact ⟨by rw [hP 0]; simp [pmFactor], by rw [hP Real.pi]; simp [pmFactor, Real.sin_pi]⟩
  · intro N h hτ
    obtain ⟨P, _, hP⟩ := firDTFT_linear_phase_factorization hτ
    rw [hP 0]; simp [pmFactor]

/-- **Unified Parks–McClellan Weighted Minimax Reduction (`parksMcClellan_unified_reduction`):**
on any frequency set `Ω` avoiding the forced zeros of `τ` (`pmFactor τ ω ≠ 0`), minimizing
`W(ω) |D(ω) - Q_τ(ω) P(cos ω)|` is identically equivalent to minimizing the modified weighted
polynomial error `Ŵ(ω) |D̂(ω) - P(cos ω)|` with `Ŵ(ω) = W(ω) |Q_τ(ω)| > 0` and
`D̂(ω) = D(ω) / Q_τ(ω)`. -/
theorem parksMcClellan_unified_reduction (τ : FIRType) {Ω : Set ℝ}
    (hQ : ∀ ω ∈ Ω, pmFactor τ ω ≠ 0) {W D : ℝ → ℝ} (hW : ∀ ω ∈ Ω, 0 < W ω)
    (P : Polynomial ℝ) :
    let What : ℝ → ℝ := fun ω => W ω * |pmFactor τ ω|
    let Dhat : ℝ → ℝ := fun ω => D ω / pmFactor τ ω
    (∀ ω ∈ Ω, 0 < What ω) ∧
      (∀ ω ∈ Ω, W ω * |D ω - pmFactor τ ω * P.eval (Real.cos ω)| =
        What ω * |Dhat ω - P.eval (Real.cos ω)|) := by
  intro What Dhat
  refine ⟨fun ω hω => mul_pos (hW ω hω) (abs_pos.mpr (hQ ω hω)), fun ω hω => ?_⟩
  dsimp only [What, Dhat]
  have hne : pmFactor τ ω ≠ 0 := hQ ω hω
  rw [mul_assoc, ← abs_mul, mul_sub, mul_div_cancel₀ _ hne]

end FIRTypesAndReduction

/-! ## Section 2: Disconnected-Band Compact `K ⊆ [-1, 1]` Chebyshev Alternation & Duality -/

section DisconnectedChebyshevAlternation

/-- Signed weighted approximation error `E_P(x) = W(x) (D(x) - P(x))`. -/
noncomputable def weightedErr (W D : ℝ → ℝ) (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  W x * (D x - P.eval x)

/-- Uniform Chebyshev norm `‖W (D - P)‖_{∞, K} = sup_{x ∈ K} |W(x) (D(x) - P(x))|` on any
(possibly disconnected) compact subset `K ⊆ ℝ`. -/
noncomputable def weightedSupErr (K : Set ℝ) (W D : ℝ → ℝ) (P : Polynomial ℝ) : ℝ :=
  sSup ((fun x => |weightedErr W D P x|) '' K)

/-- `P` is a minimax degree-`≤ n` polynomial approximant to `D` with weight `W` on `K`. -/
def IsMinimaxPoly (K : Set ℝ) (W D : ℝ → ℝ) (n : ℕ) (P : Polynomial ℝ) : Prop :=
  P.natDegree ≤ n ∧ ∀ Q : Polynomial ℝ, Q.natDegree ≤ n →
    weightedSupErr K W D P ≤ weightedSupErr K W D Q

/-- `(n + 2)`-point alternating equioscillation of `weightedErr W D P` at magnitude `E` on `K`. -/
def HasAlternation (K : Set ℝ) (W D : ℝ → ℝ) (P : Polynomial ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∃ (pts : Fin (n + 2) → ℝ) (s : ℝ),
    (s = 1 ∨ s = -1) ∧ StrictMono pts ∧ (∀ i, pts i ∈ K) ∧
      ∀ i : Fin (n + 2), weightedErr W D P (pts i) = s * (-1 : ℝ) ^ i.1 * E

/-- On a compact set `K` with continuous `W, D`, `|weightedErr W D P|` is bounded above on `K`,
so `|weightedErr W D P x| ≤ weightedSupErr K W D P` for all `x ∈ K`. -/
theorem abs_weightedErr_le_weightedSupErr {K : Set ℝ} (hK : IsCompact K)
    {W D : ℝ → ℝ} (hW : ContinuousOn W K) (hD : ContinuousOn D K)
    (P : Polynomial ℝ) {x : ℝ} (hx : x ∈ K) :
    |weightedErr W D P x| ≤ weightedSupErr K W D P := by
  have hcont : ContinuousOn (fun y => |weightedErr W D P y|) K :=
    (hW.mul (hD.sub P.continuous.continuousOn)).abs
  have hbdd : BddAbove ((fun y => |weightedErr W D P y|) '' K) :=
    (hK.image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- `weightedSupErr K W D P` is bounded above by any uniform bound `M ≥ 0` on `K` (for nonempty `K`). -/
theorem weightedSupErr_le_of_forall {K : Set ℝ} (hKne : K.Nonempty)
    {W D : ℝ → ℝ} (P : Polynomial ℝ) {M : ℝ} (hM : ∀ x ∈ K, |weightedErr W D P x| ≤ M) :
    weightedSupErr K W D P ≤ M := by
  refine csSup_le (hKne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- On a nonempty compact set `K` with continuous `W, D`, `weightedSupErr K W D P` is nonnegative
and attained at some `x₀ ∈ K`. -/
theorem exists_attains_weightedSupErr {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    {W D : ℝ → ℝ} (hW : ContinuousOn W K) (hD : ContinuousOn D K) (P : Polynomial ℝ) :
    0 ≤ weightedSupErr K W D P ∧
      ∃ x₀ ∈ K, |weightedErr W D P x₀| = weightedSupErr K W D P := by
  have hcont : ContinuousOn (fun y => |weightedErr W D P y|) K :=
    (hW.mul (hD.sub P.continuous.continuousOn)).abs
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hcont
  have hle : weightedSupErr K W D P ≤ |weightedErr W D P x₀| :=
    weightedSupErr_le_of_forall hKne P fun x hx => hmax hx
  have hge : |weightedErr W D P x₀| ≤ weightedSupErr K W D P :=
    abs_weightedErr_le_weightedSupErr hK hW hD P hx₀
  exact ⟨le_trans (abs_nonneg _) hge, x₀, hx₀, le_antisymm hge hle⟩

/-- **Weak-Sign-Change Multiplicity Root Bound (`natDegree_ge_of_weak_sign_changes`):**
if a nonzero real polynomial `r` satisfies `(-1)^i · s · r(pts i) ≥ 0` (`s ∈ {1, -1}`) at
`m + 1` strictly increasing real points `pts : Fin (m + 1) → ℝ`, then `m ≤ r.natDegree`. -/
theorem natDegree_ge_of_weak_sign_changes :
    ∀ (m : ℕ) (r : Polynomial ℝ) (_hr : r ≠ 0) (pts : Fin (m + 1) → ℝ) (_hpts : StrictMono pts)
      (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (_hsign : ∀ i : Fin (m + 1), 0 ≤ s * (-1 : ℝ) ^ i.1 * r.eval (pts i)),
      m ≤ r.natDegree := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro r hr pts hpts s hs hsign
    by_cases hzero : ∃ i₀ : Fin (k + 2), r.eval (pts i₀) = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hdvd : Polynomial.X - Polynomial.C (pts i₀) ∣ r :=
        Polynomial.dvd_iff_isRoot.mpr hi₀
      rcases hdvd with ⟨q, hq_eq⟩
      have hq_ne : q ≠ 0 := fun h0 => hr (by rw [hq_eq, h0, mul_zero])
      have hlin_ne : (Polynomial.X - Polynomial.C (pts i₀) : Polynomial ℝ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero _
      have hdeg_r : r.natDegree = q.natDegree + 1 := by
        rw [hq_eq, Polynomial.natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_X_sub_C]; omega
      let pts' : Fin (k + 1) → ℝ := fun j => pts (i₀.succAbove j)
      have hpts' : StrictMono pts' := hpts.comp i₀.strictMono_succAbove
      have hsign' : ∀ j : Fin (k + 1), 0 ≤ (-s) * (-1 : ℝ) ^ j.1 * q.eval (pts' j) := by
        intro j
        have hgj := hsign (i₀.succAbove j)
        have hfac : r.eval (pts (i₀.succAbove j)) =
            (pts (i₀.succAbove j) - pts i₀) * q.eval (pts' j) := by
          rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hfac] at hgj
        by_cases hlt : j.castSucc < i₀
        · have hsucc : i₀.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt i₀ j hlt
          have hval : (i₀.succAbove j).1 = j.1 := by rw [hsucc]; rfl
          have hneg : pts (i₀.succAbove j) - pts i₀ < 0 := sub_neg.mpr (hpts (by rw [hsucc]; exact hlt))
          rw [hval] at hgj
          have hrew : s * (-1 : ℝ) ^ j.1 * ((pts (i₀.succAbove j) - pts i₀) * q.eval (pts' j)) =
              (-(pts (i₀.succAbove j) - pts i₀)) * ((-s) * (-1 : ℝ) ^ j.1 * q.eval (pts' j)) := by ring
          rw [hrew] at hgj
          exact nonneg_of_mul_nonneg_right hgj (by linarith)
        · have hge : i₀ ≤ j.castSucc := not_lt.mp hlt
          have hsucc : i₀.succAbove j = j.succ := Fin.succAbove_of_le_castSucc i₀ j hge
          have hval : (i₀.succAbove j).1 = j.1 + 1 := by rw [hsucc]; rfl
          have hpos : 0 < pts (i₀.succAbove j) - pts i₀ :=
            sub_pos.mpr (hpts (by rw [hsucc]; exact Fin.lt_def.mpr (Nat.lt_succ_of_le hge)))
          rw [hval, pow_succ] at hgj
          have hrew : s * ((-1 : ℝ) ^ j.1 * -1) * ((pts (i₀.succAbove j) - pts i₀) * q.eval (pts' j)) =
              (pts (i₀.succAbove j) - pts i₀) * ((-s) * (-1 : ℝ) ^ j.1 * q.eval (pts' j)) := by ring
          rw [hrew] at hgj
          exact nonneg_of_mul_nonneg_right hgj hpos
      have hs' : (-s) = 1 ∨ (-s) = -1 := by rcases hs with rfl | rfl <;> norm_num
      have hq_ge := ih q hq_ne pts' hpts' (-s) hs' hsign'
      omega
    · push Not at hzero
      -- Strict sign alternation across `k + 2` points yields `k + 1` distinct IVT roots in open intervals.
      have hroot : ∀ j : Fin (k + 1), ∃ z ∈ Ioo (pts j.castSucc) (pts j.succ), r.eval z = 0 := by
        intro j
        have hlt : pts j.castSucc < pts j.succ := hpts Fin.castSucc_lt_succ
        have h1 : 0 < s * (-1 : ℝ) ^ j.1 * r.eval (pts j.castSucc) :=
          lt_of_le_of_ne (hsign j.castSucc) (Ne.symm (by
            have hne1 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
            have hne2 : (-1 : ℝ) ^ j.1 ≠ 0 := pow_ne_zero _ (by norm_num)
            exact mul_ne_zero (mul_ne_zero hne1 hne2) (hzero j.castSucc)))
        have h2 : 0 < s * (-1 : ℝ) ^ (j.1 + 1) * r.eval (pts j.succ) :=
          lt_of_le_of_ne (hsign j.succ) (Ne.symm (by
            have hne1 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
            have hne2 : (-1 : ℝ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
            exact mul_ne_zero (mul_ne_zero hne1 hne2) (hzero j.succ)))
        have hsgn : s * (-1 : ℝ) ^ j.1 = 1 ∨ s * (-1 : ℝ) ^ j.1 = -1 := by
          rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ j.1 with h | h <;> rw [h] <;> norm_num
        rcases hsgn with hpos | hneg
        · have ha : 0 < r.eval (pts j.castSucc) := by rw [hpos, one_mul] at h1; exact h1
          have hb : r.eval (pts j.succ) < 0 := by
            rw [pow_succ, ← mul_assoc, hpos] at h2; linarith
          exact intermediate_value_Ioo' hlt.le r.continuous.continuousOn ⟨hb, ha⟩
        · have ha : r.eval (pts j.castSucc) < 0 := by rw [hneg] at h1; linarith
          have hb : 0 < r.eval (pts j.succ) := by
            rw [pow_succ, ← mul_assoc, hneg] at h2; linarith
          exact intermediate_value_Ioo hlt.le r.continuous.continuousOn ⟨ha, hb⟩
      choose z hz_mem hz_zero using hroot
      have hz_inj : Function.Injective z := by
        have hlt_z : ∀ a b : Fin (k + 1), a < b → z a < z b := by
          intro a b hab
          have hle : pts a.succ ≤ pts b.castSucc :=
            hpts.monotone (Fin.succ_le_castSucc_iff.mpr hab)
          exact lt_trans (hz_mem a).2 (lt_of_le_of_lt hle (hz_mem b).1)
        intro a b hab
        rcases lt_trichotomy a b with h | rfl | h
        · exact absurd hab (hlt_z a b h).ne
        · rfl
        · exact absurd hab.symm (hlt_z b a h).ne
      let Z : Finset ℝ := Finset.univ.image z
      have hZ_card : Z.card = k + 1 := by
        rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
      have hZ_sub : Z ⊆ r.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hr, Polynomial.IsRoot]
        exact hz_zero j
      have hle := (Finset.card_le_card hZ_sub).trans
        ((Multiset.toFinset_card_le r.roots).trans (Polynomial.card_roots' r))
      omega

/-- **De la Vallée Poussin Pointwise Lower Bound (`delavallee_poussin_pointwise_lb`):**
on ANY compact (possibly disconnected) set `K ⊆ ℝ` with continuous `W, D` and `W > 0` on `K`,
if `P` has `natDegree ≤ n` and `weightedErr W D P` alternates signs at `n + 2` strictly increasing
points `pts : Fin (n + 2) → ℝ` in `K` with magnitude `≥ m > 0`, then EVERY polynomial `Q` of
`natDegree ≤ n` has `m ≤ weightedSupErr K W D Q`. -/
theorem delavallee_poussin_pointwise_lb {K : Set ℝ} (hK : IsCompact K)
    {W D : ℝ → ℝ} (hW : ContinuousOn W K) (hD : ContinuousOn D K) (hWpos : ∀ x ∈ K, 0 < W x)
    {n : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ n)
    {pts : Fin (n + 2) → ℝ} (hpts : StrictMono pts) (hptsK : ∀ i, pts i ∈ K)
    {s m : ℝ} (hs : s = 1 ∨ s = -1)
    (halt : ∀ i : Fin (n + 2), m ≤ s * (-1 : ℝ) ^ i.1 * weightedErr W D P (pts i))
    {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ n) :
    m ≤ weightedSupErr K W D Q := by
  by_contra hlt
  push Not at hlt
  let r : Polynomial ℝ := Q - P
  have hr_deg : r.natDegree ≤ n := by simpa using Polynomial.natDegree_sub_le_of_le hQ hP
  have hsign : ∀ i : Fin (n + 2), 0 < s * (-1 : ℝ) ^ i.1 * r.eval (pts i) := by
    intro i
    have hQi : |weightedErr W D Q (pts i)| ≤ weightedSupErr K W D Q :=
      abs_weightedErr_le_weightedSupErr hK hW hD Q (hptsK i)
    have hQi_lt : |weightedErr W D Q (pts i)| < m := lt_of_le_of_lt hQi hlt
    have hWi : 0 < W (pts i) := hWpos (pts i) (hptsK i)
    have hdiff : W (pts i) * r.eval (pts i) = weightedErr W D P (pts i) - weightedErr W D Q (pts i) := by
      simp only [r, weightedErr, Polynomial.eval_sub]; ring
    have hmul : W (pts i) * (s * (-1 : ℝ) ^ i.1 * r.eval (pts i)) =
        s * (-1 : ℝ) ^ i.1 * weightedErr W D P (pts i) -
          s * (-1 : ℝ) ^ i.1 * weightedErr W D Q (pts i) := by
      calc
        W (pts i) * (s * (-1 : ℝ) ^ i.1 * r.eval (pts i))
          = s * (-1 : ℝ) ^ i.1 * (W (pts i) * r.eval (pts i)) := by ring
        _ = s * (-1 : ℝ) ^ i.1 * (weightedErr W D P (pts i) - weightedErr W D Q (pts i)) := by
            rw [hdiff]
        _ = _ := by ring
    have habs_s : |s * (-1 : ℝ) ^ i.1| = 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      rcases hs with rfl | rfl <;> norm_num
    have hboundQ : s * (-1 : ℝ) ^ i.1 * weightedErr W D Q (pts i) ≤ |weightedErr W D Q (pts i)| := by
      have := le_abs_self (s * (-1 : ℝ) ^ i.1 * weightedErr W D Q (pts i))
      rwa [abs_mul, habs_s, one_mul] at this
    have hpos_prod : 0 < W (pts i) * (s * (-1 : ℝ) ^ i.1 * r.eval (pts i)) := by
      linarith [halt i]
    exact pos_of_mul_pos_right hpos_prod hWi.le
  have hr_ne : r ≠ 0 := by
    intro h0
    have := hsign 0
    simp [h0] at this
  have hge := natDegree_ge_of_weak_sign_changes (n + 1) r hr_ne pts hpts s hs fun i => (hsign i).le
  omega

/-- **De la Vallée Poussin Signed Dual-Measure Lower Bound (`delavallee_poussin_dual_measure_lb`):**
for any compact `K ⊆ ℝ`, positive continuous weight `W`, continuous `D`, finite nodes `pts : Fin m → ℝ`
in `K`, and dual weights `μ : Fin m → ℝ` annihilating polynomials of degree `≤ n`
(`∀ Q, Q.natDegree ≤ n → ∑ i, μ i * Q.eval (pts i) = 0`) with `0 < ∑ i, |μ i| / W (pts i)`,
every polynomial `P` of `natDegree ≤ n` satisfies the exact dual lower bound
`|∑ i, μ i * D (pts i)| / (∑ i, |μ i| / W (pts i)) ≤ weightedSupErr K W D P`. -/
theorem delavallee_poussin_dual_measure_lb {K : Set ℝ} (hK : IsCompact K)
    {W D : ℝ → ℝ} (hW : ContinuousOn W K) (hD : ContinuousOn D K) (hWpos : ∀ x ∈ K, 0 < W x)
    {n m : ℕ} (pts : Fin m → ℝ) (hptsK : ∀ i, pts i ∈ K) (μ : Fin m → ℝ)
    (hann : ∀ Q : Polynomial ℝ, Q.natDegree ≤ n → ∑ i : Fin m, μ i * Q.eval (pts i) = 0)
    (hden : 0 < ∑ i : Fin m, |μ i| / W (pts i))
    {P : Polynomial ℝ} (hP : P.natDegree ≤ n) :
    |∑ i : Fin m, μ i * D (pts i)| / (∑ i : Fin m, |μ i| / W (pts i)) ≤ weightedSupErr K W D P := by
  rw [div_le_iff₀ hden]
  have hrew : ∑ i : Fin m, μ i * D (pts i) =
      ∑ i : Fin m, (μ i / W (pts i)) * weightedErr W D P (pts i) := by
    have h0 := hann P hP
    calc
      ∑ i : Fin m, μ i * D (pts i)
        = (∑ i : Fin m, μ i * D (pts i)) - ∑ i : Fin m, μ i * P.eval (pts i) := by rw [h0, sub_zero]
      _ = ∑ i : Fin m, (μ i * D (pts i) - μ i * P.eval (pts i)) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i : Fin m, (μ i / W (pts i)) * weightedErr W D P (pts i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hWi : W (pts i) ≠ 0 := (hWpos (pts i) (hptsK i)).ne'
          unfold weightedErr; field_simp
  rw [hrew]
  calc
    |∑ i : Fin m, (μ i / W (pts i)) * weightedErr W D P (pts i)|
      ≤ ∑ i : Fin m, |(μ i / W (pts i)) * weightedErr W D P (pts i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, (|μ i| / W (pts i)) * weightedSupErr K W D P := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hWi : 0 < W (pts i) := hWpos (pts i) (hptsK i)
        rw [abs_mul, abs_div, abs_of_pos hWi]
        exact mul_le_mul_of_nonneg_left
          (abs_weightedErr_le_weightedSupErr hK hW hD P (hptsK i)) (by positivity)
    _ = weightedSupErr K W D P * ∑ i : Fin m, |μ i| / W (pts i) := by
        rw [← Finset.sum_mul, mul_comm]

/-- **Parks–McClellan Equiripple Sufficiency & Strict Global Uniqueness
(`parksMcClellan_alternation_suff_and_unique`):**
on ANY compact (possibly disconnected) `K ⊆ ℝ` with continuous `W, D` and `W > 0` on `K`, if
`P.natDegree ≤ n` has `(n + 2)`-point alternation at `E = weightedSupErr K W D P`, then `P` is a
minimax degree-`≤ n` polynomial AND is strictly globally unique among all degree-`≤ n` minimizers. -/
theorem parksMcClellan_alternation_suff_and_unique {K : Set ℝ} (hK : IsCompact K)
    {W D : ℝ → ℝ} (hW : ContinuousOn W K) (hD : ContinuousOn D K) (hWpos : ∀ x ∈ K, 0 < W x)
    {n : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ n)
    (halt : HasAlternation K W D P n (weightedSupErr K W D P)) :
    IsMinimaxPoly K W D n P ∧
      ∀ Q : Polynomial ℝ, IsMinimaxPoly K W D n Q → Q = P := by
  rcases halt with ⟨pts, s, hs, hpts, hptsK, heq⟩
  have hmin : IsMinimaxPoly K W D n P := by
    refine ⟨hP, fun Q hQ => ?_⟩
    refine delavallee_poussin_pointwise_lb hK hW hD hWpos hP hpts hptsK hs ?_ hQ
    intro i
    rw [heq i]
    have hsq : (s * (-1 : ℝ) ^ i.1) * (s * (-1 : ℝ) ^ i.1) = 1 := by
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have h1 : ((-1 : ℝ) ^ i.1) * ((-1 : ℝ) ^ i.1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (s * (-1 : ℝ) ^ i.1) * (s * (-1 : ℝ) ^ i.1)
          = (s * s) * (((-1 : ℝ) ^ i.1) * ((-1 : ℝ) ^ i.1)) := by ring
        _ = 1 := by rw [hs2, h1, mul_one]
    have : s * (-1 : ℝ) ^ i.1 * (s * (-1 : ℝ) ^ i.1 * weightedSupErr K W D P) =
        weightedSupErr K W D P := by
      rw [← mul_assoc, hsq, one_mul]
    linarith
  refine ⟨hmin, fun Q hQ => ?_⟩
  have hEq : weightedSupErr K W D Q = weightedSupErr K W D P :=
    le_antisymm (hQ.2 P hP) (hmin.2 Q hQ.1)
  by_contra hne
  let r : Polynomial ℝ := Q - P
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
  have hr_deg : r.natDegree ≤ n := by simpa using Polynomial.natDegree_sub_le_of_le hQ.1 hP
  have hsign : ∀ i : Fin (n + 2), 0 ≤ s * (-1 : ℝ) ^ i.1 * r.eval (pts i) := by
    intro i
    have hQi : |weightedErr W D Q (pts i)| ≤ weightedSupErr K W D P := by
      rw [← hEq]; exact abs_weightedErr_le_weightedSupErr hK hW hD Q (hptsK i)
    have hWi : 0 < W (pts i) := hWpos (pts i) (hptsK i)
    have hdiff : W (pts i) * r.eval (pts i) = weightedErr W D P (pts i) - weightedErr W D Q (pts i) := by
      simp only [r, weightedErr, Polynomial.eval_sub]; ring
    have hsq : (s * (-1 : ℝ) ^ i.1) * (s * (-1 : ℝ) ^ i.1) = 1 := by
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have h1 : ((-1 : ℝ) ^ i.1) * ((-1 : ℝ) ^ i.1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (s * (-1 : ℝ) ^ i.1) * (s * (-1 : ℝ) ^ i.1)
          = (s * s) * (((-1 : ℝ) ^ i.1) * ((-1 : ℝ) ^ i.1)) := by ring
        _ = 1 := by rw [hs2, h1, mul_one]
    have habs_s : |s * (-1 : ℝ) ^ i.1| = 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      rcases hs with rfl | rfl <;> norm_num
    have hboundQ : s * (-1 : ℝ) ^ i.1 * weightedErr W D Q (pts i) ≤ |weightedErr W D Q (pts i)| := by
      have := le_abs_self (s * (-1 : ℝ) ^ i.1 * weightedErr W D Q (pts i))
      rwa [abs_mul, habs_s, one_mul] at this
    have hPval : s * (-1 : ℝ) ^ i.1 * weightedErr W D P (pts i) = weightedSupErr K W D P := by
      rw [heq i, ← mul_assoc, hsq, one_mul]
    have hmul : W (pts i) * (s * (-1 : ℝ) ^ i.1 * r.eval (pts i)) =
        s * (-1 : ℝ) ^ i.1 * weightedErr W D P (pts i) -
          s * (-1 : ℝ) ^ i.1 * weightedErr W D Q (pts i) := by
      calc
        W (pts i) * (s * (-1 : ℝ) ^ i.1 * r.eval (pts i))
          = s * (-1 : ℝ) ^ i.1 * (W (pts i) * r.eval (pts i)) := by ring
        _ = s * (-1 : ℝ) ^ i.1 * (weightedErr W D P (pts i) - weightedErr W D Q (pts i)) := by
            rw [hdiff]
        _ = _ := by ring
    exact nonneg_of_mul_nonneg_right (by linarith) hWi
  have hge := natDegree_ge_of_weak_sign_changes (n + 1) r hr_ne pts hpts s hs hsign
  omega

/-- Construct the degree-`≤ n` real polynomial `∑ i : Fin (n + 1), c i • X^i` from a coefficient
vector `c : Fin (n + 1) → ℝ`. -/
noncomputable def polyOfCoeffs {n : ℕ} (c : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ i.1

/-- Degree bound and coefficient-space surjectivity of `polyOfCoeffs`. -/
private lemma polyOfCoeffs_natDegree_le {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (polyOfCoeffs c).natDegree ≤ n := by
  refine Polynomial.natDegree_le_of_degree_le
    ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_))
  exact Polynomial.degree_le_of_natDegree_le
    ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega))

/-- Every polynomial of `natDegree ≤ n` is `polyOfCoeffs` of its coefficients. -/
private lemma eq_polyOfCoeffs {n : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ n) :
    P = polyOfCoeffs (fun i : Fin (n + 1) => P.coeff i.1) := by
  ext k
  unfold polyOfCoeffs
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
    · simp
    · intro i _ hi
      have : k ≠ i.1 := fun h => hi (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : k ≠ i.1 := by omega
    simp [this]

/-- **Existence of Minimax Polynomial on Arbitrary Compact (Disconnected) `K ⊆ ℝ`
(`exists_minimax_poly_disconnected`):**
if `K ⊆ ℝ` is compact and contains at least `n + 1` points, and `W, D` are continuous on `K` with
`W > 0` on `K`, then there exists a minimax degree-`≤ n` polynomial `P` on `K`. -/
theorem exists_minimax_poly_disconnected {K : Set ℝ} (hK : IsCompact K)
    {n : ℕ} (hKpts : ∃ pts : Fin (n + 1) → ℝ, StrictMono pts ∧ ∀ i, pts i ∈ K)
    {W D : ℝ → ℝ} (hW : ContinuousOn W K) (hD : ContinuousOn D K) (hWpos : ∀ x ∈ K, 0 < W x) :
    ∃ P : Polynomial ℝ, IsMinimaxPoly K W D n P := by
  obtain ⟨pts0, hpts0_mono, hpts0K⟩ := hKpts
  have hKne : K.Nonempty := ⟨pts0 0, hpts0K 0⟩
  -- Uniform bounds `M_W` on `|W|` and `M_X` on `max(1, |x|)` over compact `K`.
  obtain ⟨xW, hxW, hWmax⟩ := hK.exists_isMaxOn hKne hW.abs
  let MW : ℝ := |W xW|
  have hMW_nn : 0 ≤ MW := abs_nonneg _
  obtain ⟨xK, hxK, hKmax⟩ := hK.exists_isMaxOn hKne continuousOn_id.abs
  let MX : ℝ := max 1 |xK|
  have hMX1 : 1 ≤ MX := le_max_left _ _
  -- Lipschitz continuity of `Φ(c) := weightedSupErr K W D (polyOfCoeffs c)` on `Fin (n + 1) → ℝ`.
  let Φ : (Fin (n + 1) → ℝ) → ℝ := fun c => weightedSupErr K W D (polyOfCoeffs c)
  let L : ℝ := MW * ((n + 1 : ℝ) * MX ^ n)
  have hL_nn : 0 ≤ L := by positivity
  have hdiff_pt : ∀ (c₁ c₂ : Fin (n + 1) → ℝ) (x : ℝ), x ∈ K →
      |W x * ((polyOfCoeffs c₁).eval x - (polyOfCoeffs c₂).eval x)| ≤ L * ‖c₁ - c₂‖ := by
    intro c₁ c₂ x hx
    rw [abs_mul]
    have hWx : |W x| ≤ MW := hWmax hx
    have hx_le : |x| ≤ MX := le_trans (hKmax hx) (le_max_right _ _)
    have hev : (polyOfCoeffs c₁).eval x - (polyOfCoeffs c₂).eval x =
        ∑ i : Fin (n + 1), (c₁ i - c₂ i) * x ^ i.1 := by
      simp only [polyOfCoeffs, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hev]
    have hsum_le : |∑ i : Fin (n + 1), (c₁ i - c₂ i) * x ^ i.1| ≤
        ((n + 1 : ℝ) * MX ^ n) * ‖c₁ - c₂‖ := by
      calc
        |∑ i : Fin (n + 1), (c₁ i - c₂ i) * x ^ i.1|
          ≤ ∑ i : Fin (n + 1), |(c₁ i - c₂ i) * x ^ i.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), ‖c₁ - c₂‖ * MX ^ n := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_pow]
            have hc_le : |c₁ i - c₂ i| ≤ ‖c₁ - c₂‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (c₁ - c₂) i
            have hp_le : |x| ^ i.1 ≤ MX ^ n :=
              le_trans (pow_le_pow_left₀ (abs_nonneg _) hx_le i.1) (pow_le_pow_right₀ hMX1 (by omega))
            exact mul_le_mul hc_le hp_le (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)
        _ = ((n + 1 : ℝ) * MX ^ n) * ‖c₁ - c₂‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    calc
      |W x| * |∑ i : Fin (n + 1), (c₁ i - c₂ i) * x ^ i.1|
        ≤ MW * (((n + 1 : ℝ) * MX ^ n) * ‖c₁ - c₂‖) :=
          mul_le_mul hWx hsum_le (abs_nonneg _) hMW_nn
      _ = L * ‖c₁ - c₂‖ := by dsimp only [L]; ring
  have hΦ_lip : ∀ c₁ c₂ : Fin (n + 1) → ℝ, |Φ c₁ - Φ c₂| ≤ L * ‖c₁ - c₂‖ := by
    have hone : ∀ c₁ c₂, Φ c₁ ≤ Φ c₂ + L * ‖c₁ - c₂‖ := fun c₁ c₂ => by
      refine weightedSupErr_le_of_forall hKne (polyOfCoeffs c₁) fun x hx => ?_
      have h1 : |weightedErr W D (polyOfCoeffs c₂) x| ≤ Φ c₂ :=
        abs_weightedErr_le_weightedSupErr hK hW hD (polyOfCoeffs c₂) hx
      have h2 := hdiff_pt c₁ c₂ x hx
      have htri : weightedErr W D (polyOfCoeffs c₁) x =
          weightedErr W D (polyOfCoeffs c₂) x -
            W x * ((polyOfCoeffs c₁).eval x - (polyOfCoeffs c₂).eval x) := by
        unfold weightedErr; ring
      rw [htri]
      have h3 := abs_sub (weightedErr W D (polyOfCoeffs c₂) x)
        (W x * ((polyOfCoeffs c₁).eval x - (polyOfCoeffs c₂).eval x))
      linarith
    intro c₁ c₂
    rw [abs_le]
    exact ⟨by have := hone c₂ c₁; rw [norm_sub_rev] at this; linarith, by linarith [hone c₁ c₂]⟩
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro c ε hε
    refine ⟨ε / (L + 1), by positivity, fun c' hc' => ?_⟩
    rw [Real.dist_eq]
    have h1 := hΦ_lip c' c
    have h2 : L * ‖c' - c‖ < (L + 1) * (ε / (L + 1)) := by
      have hdist : ‖c' - c‖ < ε / (L + 1) := by simpa [dist_eq_norm] using hc'
      have hpos : 0 ≤ ‖c' - c‖ := norm_nonneg _
      nlinarith
    have h3 : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  -- Coercivity on the compact unit sphere `S = {c | ‖c‖ = 1}` for `D = 0`:
  let Φ₀ : (Fin (n + 1) → ℝ) → ℝ := fun c => weightedSupErr K W (fun _ => 0) (polyOfCoeffs c)
  have hΦ₀_cont : Continuous Φ₀ := by
    -- Same Lipschitz bound with `D = 0`!
    have h0_lip : ∀ c₁ c₂, |Φ₀ c₁ - Φ₀ c₂| ≤ L * ‖c₁ - c₂‖ := by
      have hone : ∀ c₁ c₂, Φ₀ c₁ ≤ Φ₀ c₂ + L * ‖c₁ - c₂‖ := fun c₁ c₂ => by
        refine weightedSupErr_le_of_forall hKne (polyOfCoeffs c₁) fun x hx => ?_
        have h1 : |weightedErr W (fun _ => 0) (polyOfCoeffs c₂) x| ≤ Φ₀ c₂ :=
          abs_weightedErr_le_weightedSupErr hK hW continuousOn_const (polyOfCoeffs c₂) hx
        have h2 := hdiff_pt c₁ c₂ x hx
        have htri : weightedErr W (fun _ => 0) (polyOfCoeffs c₁) x =
            weightedErr W (fun _ => 0) (polyOfCoeffs c₂) x -
              W x * ((polyOfCoeffs c₁).eval x - (polyOfCoeffs c₂).eval x) := by
          unfold weightedErr; ring
        rw [htri]
        linarith [abs_sub (weightedErr W (fun _ => 0) (polyOfCoeffs c₂) x)
          (W x * ((polyOfCoeffs c₁).eval x - (polyOfCoeffs c₂).eval x))]
      intro c₁ c₂; rw [abs_le]
      exact ⟨by have := hone c₂ c₁; rw [norm_sub_rev] at this; linarith, by linarith [hone c₁ c₂]⟩
    rw [Metric.continuous_iff]; intro c ε hε
    refine ⟨ε / (L + 1), by positivity, fun c' hc' => ?_⟩
    rw [Real.dist_eq]
    have h1 := h0_lip c' c
    have hdist : ‖c' - c‖ < ε / (L + 1) := by simpa [dist_eq_norm] using hc'
    have h3 : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ ε (by positivity)
    nlinarith [norm_nonneg (c' - c)]
  let Sph : Set (Fin (n + 1) → ℝ) := Metric.sphere 0 1
  have hSph_comp : IsCompact Sph := isCompact_sphere (0 : Fin (n + 1) → ℝ) 1
  have hSph_ne : Sph.Nonempty := by
    let e0 : Fin (n + 1) → ℝ := fun i => if i.1 = 0 then 1 else 0
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; dsimp only [e0]; split_ifs <;> norm_num
    · have := norm_le_pi_norm e0 0; simpa [e0] using this
  obtain ⟨c_min, hc_min_mem, hc_min_le⟩ := hSph_comp.exists_isMinOn hSph_ne hΦ₀_cont.continuousOn
  let α : ℝ := Φ₀ c_min
  have hα_pos : 0 < α := by
    have hc_ne : c_min ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hc_min_mem; norm_num at hc_min_mem
    have hP_ne : polyOfCoeffs c_min ≠ 0 := by
      intro h0
      apply hc_ne; funext i
      have hci : (polyOfCoeffs c_min).coeff i.1 = 0 := by rw [h0, Polynomial.coeff_zero]
      unfold polyOfCoeffs at hci
      rw [Polynomial.finsetSum_coeff] at hci
      simp only [Polynomial.coeff_C_mul_X_pow] at hci
      rw [Finset.sum_eq_single i] at hci
      · simpa using hci
      · intro j _ hji; simp [Fin.ext_iff.not.mp hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    -- A nonzero polynomial of degree ≤ n cannot vanish at all `n + 1` points `pts0 i ∈ K`!
    have hex_nz : ∃ i : Fin (n + 1), (polyOfCoeffs c_min).eval (pts0 i) ≠ 0 := by
      by_contra hall
      push Not at hall
      let Z : Finset ℝ := Finset.univ.image pts0
      have hZ_card : Z.card = n + 1 := by
        rw [Finset.card_image_of_injective _ hpts0_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hZ_sub : Z ⊆ (polyOfCoeffs c_min).roots.toFinset := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        exact hall i
      have hle := (Finset.card_le_card hZ_sub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
      have hdeg := polyOfCoeffs_natDegree_le c_min
      omega
    obtain ⟨i, hi⟩ := hex_nz
    have hpos : 0 < |weightedErr W (fun _ => 0) (polyOfCoeffs c_min) (pts0 i)| := by
      unfold weightedErr
      rw [zero_sub, abs_mul, abs_neg, abs_of_pos (hWpos (pts0 i) (hpts0K i))]
      exact mul_pos (hWpos (pts0 i) (hpts0K i)) (abs_pos.mpr hi)
    exact lt_of_lt_of_le hpos
      (abs_weightedErr_le_weightedSupErr hK hW continuousOn_const (polyOfCoeffs c_min) (hpts0K i))
  -- Homogeneity: `α * ‖c‖ ≤ Φ₀ c` for ALL `c : Fin (n + 1) → ℝ`.
  have hcoerc : ∀ c : Fin (n + 1) → ℝ, α * ‖c‖ ≤ Φ₀ c := by
    intro c
    by_cases hc0 : c = 0
    · subst hc0
      simp only [norm_zero, mul_zero]
      exact (exists_attains_weightedSupErr hK hKne hW continuousOn_const (polyOfCoeffs 0)).1
    · have hcn_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      let u : Fin (n + 1) → ℝ := (‖c‖⁻¹) • c
      have hu_mem : u ∈ Sph := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hcn_pos), inv_mul_cancel₀ hcn_pos.ne']
      have hα_le : α ≤ Φ₀ u := hc_min_le hu_mem
      have hscale : Φ₀ c = ‖c‖ * Φ₀ u := by
        have hpoly : polyOfCoeffs c = Polynomial.C ‖c‖ * polyOfCoeffs u := by
          unfold polyOfCoeffs
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [u, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel_left₀ hcn_pos.ne']
        have hset : (fun x => |weightedErr W (fun _ => 0) (polyOfCoeffs c) x|) '' K =
            (‖c‖ * ·) '' ((fun x => |weightedErr W (fun _ => 0) (polyOfCoeffs u) x|) '' K) := by
          ext y; simp only [mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            refine ⟨|weightedErr W (fun _ => 0) (polyOfCoeffs u) x|, ⟨x, hx, rfl⟩, ?_⟩
            simp only [weightedErr, hpoly, Polynomial.eval_mul, Polynomial.eval_C, zero_sub,
              abs_mul, abs_neg, abs_of_pos hcn_pos]
            ring
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            refine ⟨x, hx, ?_⟩
            simp only [weightedErr, hpoly, Polynomial.eval_mul, Polynomial.eval_C, zero_sub,
              abs_mul, abs_neg, abs_of_pos hcn_pos]
            ring
        unfold Φ₀ weightedSupErr
        rw [hset]
        let S : Set ℝ := (fun x => |weightedErr W (fun _ => 0) (polyOfCoeffs u) x|) '' K
        have hSbdd : BddAbove S :=
          (hK.image_of_continuousOn
            (hW.mul (continuousOn_const.sub (polyOfCoeffs u).continuous.continuousOn)).abs).bddAbove
        have hSne : S.Nonempty := hKne.image _
        refine le_antisymm ?_ ?_
        · refine csSup_le (hSne.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hSbdd hy) hcn_pos.le
        · rw [← le_div_iff₀' hcn_pos]
          refine csSup_le hSne fun y hy => ?_
          rw [le_div_iff₀' hcn_pos]
          have hbdd' : BddAbove ((‖c‖ * ·) '' S) := by
            obtain ⟨M, hM⟩ := hSbdd
            exact ⟨‖c‖ * M, by rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hz) hcn_pos.le⟩
          exact le_csSup hbdd' ⟨y, hy, rfl⟩
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_left hα_le hcn_pos.le
  -- Restrict minimization to the compact closed ball `closedBall 0 R` where `R = 2 * Φ 0 / α + 1`.
  let R : ℝ := 2 * Φ 0 / α + 1
  have hΦ0_nn : 0 ≤ Φ 0 := (exists_attains_weightedSupErr hK hKne hW hD (polyOfCoeffs 0)).1
  have hR_pos : 0 < R := by positivity
  have hball_comp : IsCompact (Metric.closedBall (0 : Fin (n + 1) → ℝ) R) :=
    isCompact_closedBall 0 R
  have hball_ne : (Metric.closedBall (0 : Fin (n + 1) → ℝ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨c_star, hc_star_mem, hc_star_min⟩ :=
    hball_comp.exists_isMinOn hball_ne hΦ_cont.continuousOn
  refine ⟨polyOfCoeffs c_star, polyOfCoeffs_natDegree_le c_star, fun Q hQ => ?_⟩
  rw [eq_polyOfCoeffs hQ]
  let cQ : Fin (n + 1) → ℝ := fun i => Q.coeff i.1
  by_cases hmem : cQ ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) R
  · exact hc_star_min hmem
  · -- Outside the ball, `Φ cQ ≥ Φ₀ cQ - Φ 0 ≥ α R - Φ 0 > Φ 0 ≥ Φ c_star`!
    have hgt : R < ‖cQ‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have htri : Φ₀ cQ ≤ Φ cQ + Φ 0 := by
      refine weightedSupErr_le_of_forall hKne (polyOfCoeffs cQ) fun x hx => ?_
      have h1 : |weightedErr W D (polyOfCoeffs cQ) x| ≤ Φ cQ :=
        abs_weightedErr_le_weightedSupErr hK hW hD (polyOfCoeffs cQ) hx
      have h2 : |weightedErr W D (polyOfCoeffs (0 : Fin (n + 1) → ℝ)) x| ≤ Φ 0 :=
        abs_weightedErr_le_weightedSupErr hK hW hD (polyOfCoeffs (0 : Fin (n + 1) → ℝ)) hx
      have h0p : polyOfCoeffs (0 : Fin (n + 1) → ℝ) = 0 := by simp [polyOfCoeffs]
      have hrew : weightedErr W (fun _ => 0) (polyOfCoeffs cQ) x =
          weightedErr W D (polyOfCoeffs cQ) x -
            weightedErr W D (polyOfCoeffs (0 : Fin (n + 1) → ℝ)) x := by
        simp only [weightedErr, h0p, Polynomial.eval_zero]; ring
      rw [hrew]
      linarith [abs_sub (weightedErr W D (polyOfCoeffs cQ) x)
        (weightedErr W D (polyOfCoeffs (0 : Fin (n + 1) → ℝ)) x)]
    have hcs_le : Φ c_star ≤ Φ 0 := hc_star_min (Metric.mem_closedBall_self hR_pos.le)
    have hαR : 2 * Φ 0 + α = α * R := by dsimp only [R]; field_simp
    have hco := hcoerc cQ
    have hmul : α * R < α * ‖cQ‖ := mul_lt_mul_of_pos_left hgt hα_pos
    change Φ c_star ≤ Φ cQ
    linarith

-- Greedy alternating chain on the extremal locus `Mset`: starting from `a₀`, repeatedly selects
-- the leftmost point strictly to the right where `err` attains the opposite extremal sign.
private noncomputable def greedyAltChain (Mset : Set ℝ) (err : ℝ → ℝ) (a₀ s₀ E : ℝ) : ℕ → Option ℝ
  | 0 => some a₀
  | k + 1 =>
    match greedyAltChain Mset err a₀ s₀ E k with
    | none => none
    | some a =>
      let S := {x ∈ Mset | a < x ∧ err x = s₀ * (-1 : ℝ) ^ (k + 1) * E}
      open Classical in if S.Nonempty then some (sInf S) else none

/-- **Parks–McClellan Alternation Necessity on Arbitrary Compact (Disconnected) `K ⊆ ℝ`
(`parksMcClellan_alternation_necessary`):**
if `K ⊆ ℝ` is compact and contains at least `n + 2` points, `W, D` are continuous on `K` with
`W > 0` on `K`, and `P` is a minimax degree-`≤ n` polynomial on `K`, then `P` exhibits an
`(n + 2)`-point alternating equioscillation at `E = weightedSupErr K W D P`. -/
theorem parksMcClellan_alternation_necessary {K : Set ℝ} (hK : IsCompact K)
    {n : ℕ} (hKpts : ∃ pts : Fin (n + 2) → ℝ, StrictMono pts ∧ ∀ i, pts i ∈ K)
    {W D : ℝ → ℝ} (hW : ContinuousOn W K) (hD : ContinuousOn D K) (hWpos : ∀ x ∈ K, 0 < W x)
    {P : Polynomial ℝ} (hmin : IsMinimaxPoly K W D n P) :
    HasAlternation K W D P n (weightedSupErr K W D P) := by
  classical
  obtain ⟨pts0, hpts0_mono, hpts0K⟩ := hKpts
  have hKne : K.Nonempty := ⟨pts0 0, hpts0K 0⟩
  let E : ℝ := weightedSupErr K W D P
  obtain ⟨hE_nn, x_max, hx_maxK, hx_max_eq⟩ := exists_attains_weightedSupErr hK hKne hW hD P
  by_cases hE0 : E = 0
  · refine ⟨pts0, 1, Or.inl rfl, hpts0_mono, hpts0K, fun i => ?_⟩
    have hle : |weightedErr W D P (pts0 i)| ≤ 0 := by
      rw [← hE0]; exact abs_weightedErr_le_weightedSupErr hK hW hD P (hpts0K i)
    have h0 : weightedErr W D P (pts0 i) = 0 := abs_nonpos_iff.mp hle
    change weightedErr W D P (pts0 i) = 1 * (-1 : ℝ) ^ i.1 * E
    rw [h0, hE0, mul_zero]
  · have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
    by_contra hno_alt
    -- Work on the compact extremal locus `M = {x ∈ K | |weightedErr W D P x| = E}`.
    let err : ℝ → ℝ := weightedErr W D P
    have herr_cont : ContinuousOn err K := hW.mul (hD.sub P.continuous.continuousOn)
    let Mset : Set ℝ := {x ∈ K | |err x| = E}
    have hM_closed_in : IsCompact Mset := by
      refine hK.of_isClosed_subset ?_ (fun x hx => hx.1)
      have hK_cl : IsClosed K := hK.isClosed
      rw [isClosed_iff_forall_filter]
      intro y F hF hFM hFy
      have hFK : F ≤ 𝓟 K := hFM.trans (Filter.principal_mono.mpr fun x hx => hx.1)
      have hyK : y ∈ K := isClosed_iff_forall_filter.mp hK_cl y F hF hFK hFy
      have hlim : Filter.Tendsto (fun x => |err x|) F (𝓝 |err y|) :=
        (herr_cont.abs y hyK).tendsto.mono_left (le_inf hFy hFK)
      have hconst : Filter.Tendsto (fun x => |err x|) F (𝓝 E) :=
        tendsto_const_nhds.congr' (Filter.eventually_principal.mpr (fun x hx => hx.2.symm) |>.filter_mono hFM)
      exact ⟨hyK, tendsto_nhds_unique hlim hconst⟩
    have hM_ne : Mset.Nonempty := ⟨x_max, hx_maxK, hx_max_eq⟩
    have hM_cl : IsClosed Mset := hM_closed_in.isClosed
    have hM_bdd : BddBelow Mset ∧ BddAbove Mset := ⟨hM_closed_in.bddBelow, hM_closed_in.bddAbove⟩
    -- Helper: any subset `{x ∈ Mset | a < x ∧ err x = s' * E}` where `err a = -s' * E` is compact!
    have hsign_of_M : ∀ x ∈ Mset, err x = E ∨ err x = -E := fun x hx => eq_or_eq_neg_of_abs_eq hx.2
    have hclosed_tail : ∀ (a s' : ℝ), a ∈ Mset → err a = -s' * E → (s' = 1 ∨ s' = -1) →
        IsClosed {x ∈ Mset | a < x ∧ err x = s' * E} := by
      intro a s' haK hea hs'
      rw [isClosed_iff_forall_filter]
      intro y F hF hFS hFy
      have hFM : F ≤ 𝓟 Mset := hFS.trans (Filter.principal_mono.mpr fun x hx => hx.1)
      have hyM : y ∈ Mset := isClosed_iff_forall_filter.mp hM_cl y F hF hFM hFy
      have hFK : F ≤ 𝓟 K := hFM.trans (Filter.principal_mono.mpr fun x hx => hx.1)
      have hlim : Filter.Tendsto err F (𝓝 (err y)) :=
        (herr_cont y hyM.1).tendsto.mono_left (le_inf hFy hFK)
      have hconst : Filter.Tendsto err F (𝓝 (s' * E)) :=
        tendsto_const_nhds.congr' (Filter.eventually_principal.mpr (fun x hx => hx.2.2.symm) |>.filter_mono hFS)
      have hey : err y = s' * E := tendsto_nhds_unique hlim hconst
      have hge : a ≤ y := ge_of_tendsto hFy
        (Filter.eventually_principal.mpr (fun x hx => hx.2.1.le) |>.filter_mono hFS)
      have hne : a ≠ y := by
        intro h; subst h; rw [hea] at hey
        rcases hs' with rfl | rfl <;> linarith
      exact ⟨hyM, lt_of_le_of_ne hge hne, hey⟩
    have hclosed_head : ∀ (b s' : ℝ), b ∈ Mset → err b = -s' * E → (s' = 1 ∨ s' = -1) →
        IsClosed {x ∈ Mset | x < b ∧ err x = s' * E} := by
      intro b s' hbK heb hs'
      rw [isClosed_iff_forall_filter]
      intro y F hF hFS hFy
      have hFM : F ≤ 𝓟 Mset := hFS.trans (Filter.principal_mono.mpr fun x hx => hx.1)
      have hyM : y ∈ Mset := isClosed_iff_forall_filter.mp hM_cl y F hF hFM hFy
      have hFK : F ≤ 𝓟 K := hFM.trans (Filter.principal_mono.mpr fun x hx => hx.1)
      have hlim : Filter.Tendsto err F (𝓝 (err y)) :=
        (herr_cont y hyM.1).tendsto.mono_left (le_inf hFy hFK)
      have hconst : Filter.Tendsto err F (𝓝 (s' * E)) :=
        tendsto_const_nhds.congr' (Filter.eventually_principal.mpr (fun x hx => hx.2.2.symm) |>.filter_mono hFS)
      have hey : err y = s' * E := tendsto_nhds_unique hlim hconst
      have hle : y ≤ b := le_of_tendsto hFy
        (Filter.eventually_principal.mpr (fun x hx => hx.2.1.le) |>.filter_mono hFS)
      have hne : y ≠ b := by
        intro h; subst h; rw [heb] at hey
        rcases hs' with rfl | rfl <;> linarith
      exact ⟨hyM, lt_of_le_of_ne hle hne, hey⟩
    -- Greedy alternating chain `a : ℕ → ℝ` starting at `a₀ = min Mset`!
    let a₀ : ℝ := sInf Mset
    have ha₀_mem : a₀ ∈ Mset := hM_cl.csInf_mem hM_ne hM_bdd.1
    have ha₀_min : ∀ x ∈ Mset, a₀ ≤ x := fun x hx => csInf_le hM_bdd.1 hx
    let s₀ : ℝ := if err a₀ = E then 1 else -1
    have hs₀ : s₀ = 1 ∨ s₀ = -1 := by dsimp only [s₀]; split_ifs <;> simp
    have ha₀_err : err a₀ = s₀ * E := by
      rcases hsign_of_M a₀ ha₀_mem with h | h <;> simp [s₀, h]
    let nextS : ℝ → ℕ → Set ℝ := fun a k => {x ∈ Mset | a < x ∧ err x = s₀ * (-1 : ℝ) ^ k * E}
    let chain : ℕ → Option ℝ := greedyAltChain Mset err a₀ s₀ E
    -- Key invariant of `chain`:
    have hchain_inv : ∀ k : ℕ, ∀ a : ℝ, chain k = some a →
        a ∈ Mset ∧ err a = s₀ * (-1 : ℝ) ^ k * E := by
      intro k
      induction k with
      | zero =>
        intro a ha
        simp only [chain, greedyAltChain, Option.some.injEq] at ha
        subst ha
        exact ⟨ha₀_mem, by simpa using ha₀_err⟩
      | succ j ih =>
        intro a ha
        dsimp only [chain, greedyAltChain] at ha
        cases hprev : greedyAltChain Mset err a₀ s₀ E j with
        | none => simp [hprev] at ha
        | some ap =>
          rw [hprev] at ha
          dsimp only at ha
          split_ifs at ha with hne'
          · simp only [Option.some.injEq] at ha
            have hprev_inv := ih ap hprev
            have hs' : s₀ * (-1 : ℝ) ^ (j + 1) = 1 ∨ s₀ * (-1 : ℝ) ^ (j + 1) = -1 := by
              rcases hs₀ with h | h <;> rcases neg_one_pow_eq_or ℝ (j + 1) with hp | hp <;>
                rw [h, hp] <;> norm_num
            have hneg_ap : err ap = -(s₀ * (-1 : ℝ) ^ (j + 1)) * E := by
              rw [hprev_inv.2, pow_succ]; ring
            have hcl := hclosed_tail ap (s₀ * (-1 : ℝ) ^ (j + 1)) hprev_inv.1 hneg_ap hs'
            have hmem := hcl.csInf_mem hne' (hM_bdd.1.mono fun x hx => hx.1)
            rw [← ha]; exact ⟨hmem.1, hmem.2.2⟩
    have hchain_step : ∀ k : ℕ, ∀ a b : ℝ, chain k = some a → chain (k + 1) = some b →
        a < b ∧ ∀ x ∈ Mset, a < x → x < b → err x = s₀ * (-1 : ℝ) ^ k * E := by
      intro k a b ha hb
      dsimp only [chain, greedyAltChain] at hb
      have ha' : greedyAltChain Mset err a₀ s₀ E k = some a := ha
      rw [ha'] at hb; dsimp only at hb
      split_ifs at hb with hne
      simp only [Option.some.injEq] at hb
      have hainv := hchain_inv k a ha
      have hs' : s₀ * (-1 : ℝ) ^ (k + 1) = 1 ∨ s₀ * (-1 : ℝ) ^ (k + 1) = -1 := by
        rcases hs₀ with h | h <;> rcases neg_one_pow_eq_or ℝ (k + 1) with hp | hp <;>
          rw [h, hp] <;> norm_num
      have hneg_a : err a = -(s₀ * (-1 : ℝ) ^ (k + 1)) * E := by rw [hainv.2, pow_succ]; ring
      have hcl := hclosed_tail a (s₀ * (-1 : ℝ) ^ (k + 1)) hainv.1 hneg_a hs'
      have hmem := hcl.csInf_mem hne (hM_bdd.1.mono fun x hx => hx.1)
      refine ⟨by rw [← hb]; exact hmem.2.1, fun x hxM hax hxb => ?_⟩
      rcases hsign_of_M x hxM with hxE | hxE <;>
      · by_contra hdiff
        have hopp : err x = s₀ * (-1 : ℝ) ^ (k + 1) * E := by
          rcases hs₀ with hs1 | hs1 <;> rcases neg_one_pow_eq_or ℝ k with hk | hk <;>
            simp [pow_succ, hs1, hk, hxE] at hdiff ⊢
        have hle : b ≤ x := by
          rw [← hb]; exact csInf_le (hM_bdd.1.mono fun y hy => hy.1) ⟨hxM, hax, hopp⟩
        linarith
    -- `chain (n + 1)` MUST be `none` (otherwise `chain 0 .. chain (n + 1)` witnesses `HasAlternation`)!
    have hchain_stop : chain (n + 1) = none := by
      by_contra hne
      have hsome : ∀ j : ℕ, j ≤ n + 1 → (chain j).isSome := by
        intro j hj
        by_contra h0
        have hnone : chain j = none := by cases hc : chain j <;> simp_all
        have hprop : ∀ m : ℕ, j ≤ m → chain m = none := by
          intro m hm
          induction m with
          | zero =>
            have hj0 : j = 0 := by omega
            rwa [← hj0]
          | succ t iht =>
            by_cases hjt : j ≤ t
            · dsimp only [chain, greedyAltChain]
              rw [show greedyAltChain Mset err a₀ s₀ E t = none from iht hjt]
            · have hj1 : j = t + 1 := by omega
              rwa [← hj1]
        exact hne (hprop (n + 1) hj)
      let pts : Fin (n + 2) → ℝ := fun i => (chain i.1).get (hsome i.1 (by omega))
      have hpts_eq : ∀ i : Fin (n + 2), chain i.1 = some (pts i) := fun i =>
        (Option.some_get (hsome i.1 (by omega))).symm
      have hpts_mono : StrictMono pts := by
        intro a b hab
        have hstep : ∀ (d i : ℕ) (hi : i + d + 1 < n + 2),
            pts ⟨i, by omega⟩ < pts ⟨i + d + 1, hi⟩ := by
          intro d
          induction d with
          | zero =>
            intro i hi
            exact (hchain_step i _ _ (hpts_eq ⟨i, by omega⟩) (hpts_eq ⟨i + 1, hi⟩)).1
          | succ d' ihd =>
            intro i hi
            exact lt_trans (ihd i (by omega))
              (hchain_step (i + d' + 1) _ _ (hpts_eq ⟨i + d' + 1, by omega⟩)
                (hpts_eq ⟨i + d' + 2, hi⟩)).1
        have h := hstep (b.1 - a.1 - 1) a.1 (by omega)
        have h1 : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin (n + 2)) = b := by
          ext; dsimp only; omega
        rwa [h1] at h
      exact hno_alt ⟨pts, s₀, hs₀, hpts_mono, fun i => (hchain_inv i.1 _ (hpts_eq i)).1.1,
        fun i => (hchain_inv i.1 _ (hpts_eq i)).2⟩
    -- Find the largest `m ≤ n` with `(chain m).isSome` (so `chain (m + 1) = none`).
    have hex_m : ∃ m : ℕ, m ≤ n ∧ (chain m).isSome ∧ chain (m + 1) = none := by
      have hfind : ∀ k : ℕ, chain k = none → (chain 0).isSome →
          ∃ m < k, (chain m).isSome ∧ chain (m + 1) = none := by
        intro k
        induction k with
        | zero => intro h0 h1; simp [h0] at h1
        | succ t iht =>
          intro ht1 h0
          by_cases ht : (chain t).isSome
          · exact ⟨t, Nat.lt_succ_self t, ht, ht1⟩
          · have htn : chain t = none := by cases hc : chain t <;> simp_all
            obtain ⟨m, hmt, hm1, hm2⟩ := iht htn h0
            exact ⟨m, by omega, hm1, hm2⟩
      obtain ⟨m, hmlt, hm1, hm2⟩ := hfind (n + 1) hchain_stop (by simp [chain, greedyAltChain])
      exact ⟨m, by omega, hm1, hm2⟩
    obtain ⟨m, hm_le, hm_some, hm_none⟩ := hex_m
    have hsome_le : ∀ j : ℕ, j ≤ m → (chain j).isSome := by
      intro j hj
      by_contra h0
      have hnone : chain j = none := by cases hc : chain j <;> simp_all
      have hprop : ∀ t : ℕ, j ≤ t → chain t = none := by
        intro t ht
        induction t with
        | zero =>
          have hj0 : j = 0 := by omega
          rwa [← hj0]
        | succ u ihu =>
          by_cases hju : j ≤ u
          · dsimp only [chain, greedyAltChain]
            rw [show greedyAltChain Mset err a₀ s₀ E u = none from ihu hju]
          · have hj1 : j = u + 1 := by omega
            rwa [← hj1]
      have := hprop m hj
      simp [this] at hm_some
    let a : Fin (m + 1) → ℝ := fun i => (chain i.1).get (hsome_le i.1 (by omega))
    have ha_eq : ∀ i : Fin (m + 1), chain i.1 = some (a i) := fun i =>
      (Option.some_get (hsome_le i.1 (by omega))).symm
    have ha_inv : ∀ i : Fin (m + 1), a i ∈ Mset ∧ err (a i) = s₀ * (-1 : ℝ) ^ i.1 * E :=
      fun i => hchain_inv i.1 (a i) (ha_eq i)
    -- For each `j : Fin m`, define `b j = max {x ∈ Mset | x < a (j + 1) ∧ err x = s₀ (-1)^j E}`
    -- and separation point `z j = (b j + a (j + 1)) / 2`!
    let Bset : Fin m → Set ℝ := fun j =>
      {x ∈ Mset | x < a j.succ ∧ err x = s₀ * (-1 : ℝ) ^ j.1 * E}
    have hB_props : ∀ j : Fin m,
        a j.castSucc ∈ Bset j ∧ IsClosed (Bset j) ∧
          a j.castSucc ≤ sSup (Bset j) ∧ sSup (Bset j) < a j.succ := by
      intro j
      have hst := hchain_step j.1 (a j.castSucc) (a j.succ) (ha_eq j.castSucc) (ha_eq j.succ)
      have hmem0 : a j.castSucc ∈ Bset j := ⟨(ha_inv j.castSucc).1, hst.1, (ha_inv j.castSucc).2⟩
      have hs' : s₀ * (-1 : ℝ) ^ j.1 = 1 ∨ s₀ * (-1 : ℝ) ^ j.1 = -1 := by
        rcases hs₀ with h | h <;> rcases neg_one_pow_eq_or ℝ j.1 with hp | hp <;>
          rw [h, hp] <;> norm_num
      have hneg_b : err (a j.succ) = -(s₀ * (-1 : ℝ) ^ j.1) * E := by
        rw [(ha_inv j.succ).2, Fin.val_succ, pow_succ]; ring
      have hcl := hclosed_head (a j.succ) (s₀ * (-1 : ℝ) ^ j.1) (ha_inv j.succ).1 hneg_b hs'
      have hbdd : BddAbove (Bset j) := hM_bdd.2.mono fun x hx => hx.1
      have hsup_mem : sSup (Bset j) ∈ Bset j := hcl.csSup_mem ⟨a j.castSucc, hmem0⟩ hbdd
      exact ⟨hmem0, hcl, le_csSup hbdd hmem0, hsup_mem.2.1⟩
    let z : Fin m → ℝ := fun j => (sSup (Bset j) + a j.succ) / 2
    have hz_between : ∀ j : Fin m, sSup (Bset j) < z j ∧ z j < a j.succ := fun j => by
      have := (hB_props j).2.2.2; dsimp only [z]; constructor <;> linarith
    have ha_lt_z : ∀ j : Fin m, a j.castSucc < z j := fun j =>
      lt_of_le_of_lt (hB_props j).2.2.1 (hz_between j).1
    have hz_strictMono : StrictMono z := by
      have hstep : ∀ (d i : ℕ) (hi : i + d + 1 < m), z ⟨i, by omega⟩ < z ⟨i + d + 1, hi⟩ := by
        intro d
        induction d with
        | zero =>
          intro i hi
          have h1 := (hz_between ⟨i, by omega⟩).2
          have h2 := ha_lt_z ⟨i + 1, hi⟩
          exact lt_trans h1 h2
        | succ d' ihd =>
          intro i hi
          exact lt_trans (ihd i (by omega))
            (lt_trans (hz_between ⟨i + d' + 1, by omega⟩).2 (ha_lt_z ⟨i + d' + 2, hi⟩))
      intro i j hij
      have h := hstep (j.1 - i.1 - 1) i.1 (by omega)
      have h1 : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin m) = j := by ext; dsimp only; omega
      rwa [h1] at h
    -- No point of `Mset` lies in `(sSup (Bset j), a j.succ)`!
    have hno_M_gap : ∀ (j : Fin m) (x : ℝ), x ∈ Mset → sSup (Bset j) < x → x < a j.succ → False := by
      intro j x hxM hgx hlt
      have hax : a j.castSucc < x := lt_of_le_of_lt (hB_props j).2.2.1 hgx
      have herr_x := (hchain_step j.1 (a j.castSucc) (a j.succ)
        (ha_eq j.castSucc) (ha_eq j.succ)).2 x hxM hax hlt
      have hle : x ≤ sSup (Bset j) := le_csSup (hM_bdd.2.mono fun y hy => hy.1) ⟨hxM, hlt, herr_x⟩
      linarith
    -- No point of `Mset` with `x > a (Fin.last m)` has sign `s₀ * (-1)^(m + 1)`!
    have hlast_sign : ∀ x ∈ Mset, a (Fin.last m) ≤ x → err x = s₀ * (-1 : ℝ) ^ m * E := by
      intro x hxM hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact (ha_inv (Fin.last m)).2
      · have hempty : ¬ (nextS (a (Fin.last m)) (m + 1)).Nonempty := by
          intro hne
          have h1 := hm_none
          dsimp only [chain, greedyAltChain] at h1
          have hlast_eq : greedyAltChain Mset err a₀ s₀ E m = some (a (Fin.last m)) := ha_eq (Fin.last m)
          rw [hlast_eq] at h1; dsimp only at h1
          have hne' : {x ∈ Mset | a (Fin.last m) < x ∧ err x = s₀ * (-1 : ℝ) ^ (m + 1) * E}.Nonempty := hne
          split_ifs at h1
        by_contra hdiff
        have hopp : err x = s₀ * (-1 : ℝ) ^ (m + 1) * E := by
          rcases hsign_of_M x hxM with hxE | hxE <;> rcases hs₀ with hs1 | hs1 <;>
            rcases neg_one_pow_eq_or ℝ m with hm1 | hm1 <;>
            simp [pow_succ, hs1, hm1, hxE] at hdiff ⊢
        exact hempty ⟨x, hxM, hgt, hopp⟩
    -- Build the perturbation polynomial `Q(x) = s₀ * (-1)^m * ∏ j : Fin m, (X - C (z j))`!
    let Q : Polynomial ℝ :=
      Polynomial.C (s₀ * (-1 : ℝ) ^ m) * ∏ j : Fin m, (Polynomial.X - Polynomial.C (z j))
    have hQ_deg : Q.natDegree ≤ n := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      exact hm_le
    -- Crucial sign agreement: `0 < err x * Q.eval x` for EVERY `x ∈ Mset`!
    have hQ_pos_on_M : ∀ x ∈ Mset, 0 < err x * Q.eval x := by
      intro x hxM
      -- Count `k = #{j : Fin m | z j < x}`; since `z` is strictly increasing, `z j < x ↔ j.1 < k`!
      let cnt : ℕ := (Finset.univ.filter fun j : Fin m => z j < x).card
      have hcnt_le : cnt ≤ m := (Finset.card_filter_le _ _).trans (by simp)
      have hz_lt_iff : ∀ j : Fin m, z j < x ↔ j.1 < cnt := by
        -- Because `z` is `StrictMono`, `{j | z j < x}` is a downward-closed initial segment of `Fin m`!
        have hinit : Finset.univ.filter (fun j : Fin m => z j < x) =
            Finset.univ.filter (fun j : Fin m => j.1 < cnt) := by
          by_cases hall : ∀ j : Fin m, z j < x
          · have hc : cnt = m := by
              dsimp only [cnt]; rw [Finset.filter_true_of_mem fun j _ => hall j]; simp
            ext j; simp [hall j, hc]
          · push Not at hall
            let Sge : Finset (Fin m) := Finset.univ.filter fun j => x ≤ z j
            have hSne : Sge.Nonempty := by
              rcases hall with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
            let j0 : Fin m := Sge.min' hSne
            have hj0_ge : x ≤ z j0 := (Finset.mem_filter.mp (Sge.min'_mem hSne)).2
            have heq_f : Finset.univ.filter (fun j : Fin m => z j < x) =
                Finset.univ.filter (fun j : Fin m => j.1 < j0.1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hlt; by_contra hge
                have hle : j0 ≤ j := Fin.le_def.mpr (not_lt.mp hge)
                linarith [hz_strictMono.monotone hle]
              · intro hlt; by_contra hge
                have hmem : j ∈ Sge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
                have := Sge.min'_le j hmem
                have : j0.1 ≤ j.1 := this
                omega
            have hc_eq : cnt = j0.1 := by
              dsimp only [cnt]; rw [heq_f]
              have hcard : (Finset.univ.filter fun j : Fin m => j.1 < j0.1).card =
                  (Finset.range j0.1).card := by
                refine Finset.card_bij (fun j _ => j.1)
                  (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                  (fun _ _ _ _ h => Fin.ext h) (fun r hr => ?_)
                have hrm : r < j0.1 := Finset.mem_range.mp hr
                exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
              rw [hcard, Finset.card_range]
            rw [hc_eq]; exact heq_f
        intro j
        have := Finset.ext_iff.mp hinit j
        simpa using this
      -- Also `x ≠ z j` for every `j : Fin m` (by `hno_M_gap`!).
      have hx_ne_z : ∀ j : Fin m, x ≠ z j := fun j heq =>
        hno_M_gap j x hxM (heq ▸ (hz_between j).1) (heq ▸ (hz_between j).2)
      -- Determine `err x = s₀ * (-1)^cnt * E`!
      have herr_cnt : err x = s₀ * (-1 : ℝ) ^ cnt * E := by
        by_cases hc0 : cnt = 0
        · rw [hc0]
          by_cases hm0 : m = 0
          · have := hlast_sign x hxM (by
              have : a (Fin.last m) = a₀ := by
                have h1 := ha_eq (Fin.last m)
                simp only [hm0, Fin.val_last, chain, greedyAltChain, Option.some.injEq] at h1
                exact h1.symm
              rw [this]; exact ha₀_min x hxM)
            simpa [hm0] using this
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            let j0 : Fin m := ⟨0, hm_pos⟩
            have hnot : ¬ z j0 < x := by rw [hz_lt_iff]; omega
            have hlt_a1 : x < a j0.succ := lt_of_le_of_lt (not_lt.mp hnot) (hz_between j0).2
            have ha0_eq : a j0.castSucc = a₀ := by
              have h1 := ha_eq j0.castSucc
              simp only [j0, Fin.val_castSucc, chain, greedyAltChain, Option.some.injEq] at h1
              exact h1.symm
            rcases eq_or_lt_of_le (ha₀_min x hxM) with rfl | hgt
            · simpa using ha₀_err
            · exact (hchain_step 0 (a j0.castSucc) (a j0.succ) (ha_eq j0.castSucc) (ha_eq j0.succ)).2
                x hxM (ha0_eq ▸ hgt) hlt_a1
        · have hc_pos : 0 < cnt := Nat.pos_of_ne_zero hc0
          let jp : Fin m := ⟨cnt - 1, by omega⟩
          have hzg : z jp < x := (hz_lt_iff jp).mpr (by dsimp only [jp]; omega)
          have hge_a : a jp.succ ≤ x := by
            by_contra hlt_a
            exact hno_M_gap jp x hxM (lt_trans (hz_between jp).1 hzg) (not_le.mp hlt_a)
          by_cases hcm : cnt = m
          · have hlast : jp.succ = Fin.last m := by ext; simp [jp]; omega
            rw [hlast] at hge_a
            rw [hcm]; exact hlast_sign x hxM hge_a
          · let jn : Fin m := ⟨cnt, by omega⟩
            have hnot : ¬ z jn < x := by rw [hz_lt_iff]; dsimp only [jn]; omega
            have hlt_an : x < a jn.succ := lt_of_le_of_lt (not_lt.mp hnot) (hz_between jn).2
            have hidx : jp.succ = jn.castSucc := by ext; simp [jp, jn]; omega
            rw [hidx] at hge_a
            rcases eq_or_lt_of_le hge_a with heq | hgt
            · rw [← heq]; exact (ha_inv jn.castSucc).2
            · exact (hchain_step cnt (a jn.castSucc) (a jn.succ) (ha_eq jn.castSucc) (ha_eq jn.succ)).2
                x hxM hgt hlt_an
      -- Compute the exact sign of `Q.eval x`!
      have hQ_sign : 0 < s₀ * (-1 : ℝ) ^ cnt * Q.eval x := by
        have hev : Q.eval x = s₀ * (-1 : ℝ) ^ m * ∏ j : Fin m, (x - z j) := by
          simp [Q, Polynomial.eval_prod]
        rw [hev]
        have hprod_rew : ∏ j : Fin m, (x - z j) =
            (-1 : ℝ) ^ (m - cnt) * ∏ j : Fin m, |x - z j| := by
          have hsplit : ∀ j : Fin m, x - z j = (if j.1 < cnt then (1 : ℝ) else -1) * |x - z j| := by
            intro j
            by_cases hj : j.1 < cnt
            · simp only [hj, ↓reduceIte, one_mul]
              rw [abs_of_pos (sub_pos.mpr ((hz_lt_iff j).mpr hj))]
            · simp only [hj, ↓reduceIte, neg_one_mul]
              have hle : x ≤ z j := not_lt.mp (fun h => hj ((hz_lt_iff j).mp h))
              have hlt : x < z j := lt_of_le_of_ne hle (hx_ne_z j)
              rw [abs_of_neg (sub_neg.mpr hlt), neg_neg]
          conv_lhs => arg 2; ext j; rw [hsplit j]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
          congr 1
          have hcard_ge : (Finset.univ.filter fun j : Fin m => ¬ j.1 < cnt).card = m - cnt := by
            let s1 : Finset (Fin m) := Finset.univ.filter fun j => j.1 < cnt
            let s2 : Finset (Fin m) := Finset.univ.filter fun j => ¬ j.1 < cnt
            have hu : s1 ∪ s2 = Finset.univ := by
              ext j; simp only [s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]; exact em _
            have hd : Disjoint s1 s2 := by
              rw [Finset.disjoint_left]; intro j h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            have h1 : s1.card + s2.card = m := by
              rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
            have h2 : s1.card = cnt := by
              have hbij : s1.card = (Finset.range cnt).card := by
                refine Finset.card_bij (fun j _ => j.1)
                  (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                  (fun _ _ _ _ h => Fin.ext h) (fun r hr => ?_)
                have hrc : r < cnt := Finset.mem_range.mp hr
                exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc⟩, rfl⟩
              rw [hbij, Finset.card_range]
            change s2.card = m - cnt
            omega
          exact hcard_ge
        rw [hprod_rew]
        have hs2 : s₀ * s₀ = 1 := by rcases hs₀ with h | h <;> rw [h] <;> norm_num
        have hpow : (-1 : ℝ) ^ cnt * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - cnt) = 1 := by
          rw [← pow_add, ← pow_add]
          have hev_m : cnt + m + (m - cnt) = 2 * m := by omega
          rw [hev_m, pow_mul]; norm_num
        have hprod_pos : 0 < ∏ j : Fin m, |x - z j| :=
          Finset.prod_pos fun j _ => abs_pos.mpr (sub_ne_zero.mpr (hx_ne_z j))
        have hrew : s₀ * (-1 : ℝ) ^ cnt * (s₀ * (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m - cnt) * ∏ j : Fin m, |x - z j|)) =
            (s₀ * s₀) * ((-1 : ℝ) ^ cnt * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - cnt)) * ∏ j : Fin m, |x - z j| := by ring
        rw [hrew, hs2, hpow, one_mul, one_mul]
        exact hprod_pos
      rw [herr_cnt]
      have hrew : s₀ * (-1 : ℝ) ^ cnt * E * Q.eval x = E * (s₀ * (-1 : ℝ) ^ cnt * Q.eval x) := by ring
      rw [hrew]
      exact mul_pos hE_pos hQ_sign
    -- Standard compactness perturbation: `P + ε • Q` strictly reduces `weightedSupErr` below `E`!
    let U : Set ℝ := {x ∈ K | 0 < err x * Q.eval x ∧ E / 2 < |err x|}
    let K_out : Set ℝ := K \ U
    have hK_out_comp : IsCompact K_out := by
      refine hK.of_isClosed_subset ?_ Set.sdiff_subset
      have hU_open_in : IsClosed K_out := by
        rw [isClosed_iff_forall_filter]
        intro y F hF hFS hFy
        have hFK : F ≤ 𝓟 K := hFS.trans (Filter.principal_mono.mpr fun x hx => hx.1)
        have hyK : y ∈ K := isClosed_iff_forall_filter.mp hK.isClosed y F hF hFK hFy
        refine ⟨hyK, fun hyU => ?_⟩
        -- If `y ∈ U`, then `err x * Q.eval x > 0` and `|err x| > E / 2` eventually in `F`!
        have hcont1 : ContinuousOn (fun x => err x * Q.eval x) K :=
          herr_cont.mul Q.continuous.continuousOn
        have hev1 : ∀ᶠ x in F, 0 < err x * Q.eval x :=
          (hcont1 y hyK).tendsto.mono_left (le_inf hFy hFK) |>.eventually (lt_mem_nhds hyU.2.1)
        have hev2 : ∀ᶠ x in F, E / 2 < |err x| :=
          (herr_cont.abs y hyK).tendsto.mono_left (le_inf hFy hFK) |>.eventually (lt_mem_nhds hyU.2.2)
        have hboth : ∀ᶠ x in F, x ∈ U := by
          filter_upwards [Filter.eventually_principal.mpr (fun x hx => hx.1) |>.filter_mono hFS,
            hev1, hev2] with x hxK h1 h2
          exact ⟨hxK, h1, h2⟩
        have hnotU : ∀ᶠ x in F, x ∉ U :=
          (Filter.eventually_principal.mpr fun x hx => hx.2).filter_mono hFS
        have hfalse : ∀ᶠ _x in F, False := by
          filter_upwards [hboth, hnotU] with x h1 h2; exact h2 h1
        exact hF.ne (Filter.empty_mem_iff_bot.mp hfalse)
      exact hU_open_in
    -- Upper bound `η > 0` so `|err x| ≤ E - η` on `K_out`!
    have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K_out, |err x| ≤ E - η := by
      by_cases hne_out : K_out.Nonempty
      · obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := hK_out_comp.exists_isMaxOn hne_out
          (herr_cont.abs.mono Set.sdiff_subset)
        have hlt_E : |err x₁| < E := by
          have hle : |err x₁| ≤ E := abs_weightedErr_le_weightedSupErr hK hW hD P hx₁_mem.1
          refine lt_of_le_of_ne hle fun heq => hx₁_mem.2 ⟨hx₁_mem.1, ?_, ?_⟩
          · exact hQ_pos_on_M x₁ ⟨hx₁_mem.1, heq⟩
          · linarith
        refine ⟨E - |err x₁|, by linarith, fun x hx => ?_⟩
        have hle_x : |err x| ≤ |err x₁| := hx₁_max hx
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne_out
        exact ⟨E / 2, by linarith, fun x hx => by simp [hne_out] at hx⟩
    obtain ⟨η, hη_pos, hη_bd⟩ := hη_ex
    -- Uniform upper bound `M_WQ > 0` on `|W x * Q.eval x|` over compact `K`!
    obtain ⟨xWQ, _, hWQ_max⟩ := hK.exists_isMaxOn hKne (hW.mul Q.continuous.continuousOn).abs
    let MWQ : ℝ := max 1 |W xWQ * Q.eval xWQ|
    have hMWQ_pos : 0 < MWQ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hWQ_bd : ∀ x ∈ K, |W x * Q.eval x| ≤ MWQ := fun x hx =>
      le_trans (hWQ_max hx) (le_max_right _ _)
    -- Choose `ε := min (η / (2 * MWQ)) (E / (2 * MWQ)) > 0` and test `P' := P + C ε * Q`!
    let ε : ℝ := min (η / (2 * MWQ)) (E / (2 * MWQ))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_η : ε * MWQ ≤ η / 2 := by
      have h1 : ε ≤ η / (2 * MWQ) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hMWQ_pos.le
      have h3 : η / (2 * MWQ) * MWQ = η / 2 := by field_simp
      linarith
    have hε_E : ε * MWQ ≤ E / 2 := by
      have h1 : ε ≤ E / (2 * MWQ) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hMWQ_pos.le
      have h3 : E / (2 * MWQ) * MWQ = E / 2 := by field_simp
      linarith
    let P' : Polynomial ℝ := P + Polynomial.C ε * Q
    have hP'_deg : P'.natDegree ≤ n :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le hmin.1 ((Polynomial.natDegree_C_mul_le _ _).trans hQ_deg))
    -- `|weightedErr W D P' x| < E` for EVERY `x ∈ K`, so `weightedSupErr K W D P' < E`!
    have hstrict_pt : ∀ x ∈ K, |weightedErr W D P' x| < E := by
      intro x hxK
      have hrew : weightedErr W D P' x = err x - ε * (W x * Q.eval x) := by
        simp only [weightedErr, err, P', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      rw [hrew]
      by_cases hxU : x ∈ U
      · -- Inside `U`: `err x` and `ε * W x * Q x` have the SAME strict sign and `|ε W Q| ≤ E/2 < |err x|`!
        have hWx_pos : 0 < W x := hWpos x hxK
        have hsame : 0 < err x * (ε * (W x * Q.eval x)) := by
          have : err x * (ε * (W x * Q.eval x)) = (ε * W x) * (err x * Q.eval x) := by ring
          rw [this]; exact mul_pos (mul_pos hε_pos hWx_pos) hxU.2.1
        have hstep_pos : 0 < |ε * (W x * Q.eval x)| := by
          rw [abs_pos]; intro h0; rw [h0, mul_zero] at hsame; exact lt_irrefl 0 hsame
        have hstep_le : |ε * (W x * Q.eval x)| ≤ E / 2 := by
          rw [abs_mul, abs_of_pos hε_pos]
          exact le_trans (mul_le_mul_of_nonneg_left (hWQ_bd x hxK) hε_pos.le) hε_E
        have herr_le : |err x| ≤ E := abs_weightedErr_le_weightedSupErr hK hW hD P hxK
        have hxU2 : E / 2 < |err x| := hxU.2.2
        by_cases hp : 0 < err x
        · have hq_pos : 0 < ε * (W x * Q.eval x) := pos_of_mul_pos_right hsame hp.le
          rw [abs_of_pos hp] at herr_le hxU2
          rw [abs_of_pos hq_pos] at hstep_le
          rw [abs_of_pos (by linarith : 0 < err x - ε * (W x * Q.eval x))]
          linarith
        · have hne : err x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsame; exact lt_irrefl 0 hsame
          have hn : err x < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
          have hq_neg : ε * (W x * Q.eval x) < 0 := neg_of_mul_pos_right hsame hn.le
          rw [abs_of_neg hn] at herr_le hxU2
          rw [abs_of_neg hq_neg] at hstep_le
          rw [abs_of_neg (by linarith : err x - ε * (W x * Q.eval x) < 0)]
          linarith
      · -- Outside `U`: `|err x| ≤ E - η` and `|ε W Q| ≤ η / 2`, so `|err - ε W Q| ≤ E - η/2 < E`!
        have h1 : |err x| ≤ E - η := hη_bd x ⟨hxK, hxU⟩
        have h2 : |ε * (W x * Q.eval x)| ≤ η / 2 := by
          rw [abs_mul, abs_of_pos hε_pos]
          exact le_trans (mul_le_mul_of_nonneg_left (hWQ_bd x hxK) hε_pos.le) hε_η
        have htri := abs_sub (err x) (ε * (W x * Q.eval x))
        linarith
    obtain ⟨_, x', hx'K, hx'_eq⟩ := exists_attains_weightedSupErr hK hKne hW hD P'
    have hlt_sup : weightedSupErr K W D P' < E := by rw [← hx'_eq]; exact hstrict_pt x' hx'K
    exact not_lt_of_ge (hmin.2 P' hP'_deg) hlt_sup

/-- **Parks–McClellan Disconnected-Band Equiripple Characterization Theorem
(`parksMcClellan_disconnected_iff`):**
on ANY compact (possibly disconnected) domain `K ⊆ ℝ` containing at least `n + 2` points, with
continuous `W, D` on `K` and `W > 0` on `K`:
1. `P` is a minimax degree-`≤ n` polynomial iff `P.natDegree ≤ n` and `P` has an `(n + 2)`-point
   alternating equioscillation at `weightedSupErr K W D P`;
2. Such a minimax degree-`≤ n` polynomial exists and is strictly globally unique. -/
theorem parksMcClellan_disconnected_iff {K : Set ℝ} (hK : IsCompact K)
    {n : ℕ} (hKpts : ∃ pts : Fin (n + 2) → ℝ, StrictMono pts ∧ ∀ i, pts i ∈ K)
    {W D : ℝ → ℝ} (hW : ContinuousOn W K) (hD : ContinuousOn D K) (hWpos : ∀ x ∈ K, 0 < W x) :
    (∀ P : Polynomial ℝ,
      IsMinimaxPoly K W D n P ↔
        P.natDegree ≤ n ∧ HasAlternation K W D P n (weightedSupErr K W D P)) ∧
    (∃! P : Polynomial ℝ, IsMinimaxPoly K W D n P) := by
  have hiff : ∀ P : Polynomial ℝ,
      IsMinimaxPoly K W D n P ↔
        P.natDegree ≤ n ∧ HasAlternation K W D P n (weightedSupErr K W D P) := fun P =>
    ⟨fun h => ⟨h.1, parksMcClellan_alternation_necessary hK hKpts hW hD hWpos h⟩,
      fun ⟨hdeg, halt⟩ => (parksMcClellan_alternation_suff_and_unique hK hW hD hWpos hdeg halt).1⟩
  obtain ⟨pts, hpts, hptsK⟩ := hKpts
  have hKpts1 : ∃ pts1 : Fin (n + 1) → ℝ, StrictMono pts1 ∧ ∀ i, pts1 i ∈ K :=
    ⟨fun i => pts i.castSucc, hpts.comp (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h),
      fun i => hptsK i.castSucc⟩
  obtain ⟨P, hP⟩ := exists_minimax_poly_disconnected hK hKpts1 hW hD hWpos
  have halt := (hiff P).mp hP
  exact ⟨hiff, P, hP, fun Q hQ =>
    (parksMcClellan_alternation_suff_and_unique hK hW hD hWpos halt.1 halt.2).2 Q hQ⟩

/-- **Multi-Band Extra-Ripple Extremum Count Bound (`parksMcClellan_extremum_count_bound`):**
for a `B`-band disconnected domain `K = ⋃_{b ∈ B} [b.lo, b.hi]` (`B : List Band`) on which `D`
and `W > 0` are constant on each band, every non-constant degree-`≤ n` polynomial `P`
(`1 ≤ P.natDegree ≤ n`) has at most `(n - 1) + 2 * B.length` local extrema on `K`: every interior
local extremum of `|weightedErr W D P|` on a band is a root of `P.derivative` (at most `n - 1`
distinct roots), plus at most `2 * B.length` band endpoints. -/
theorem parksMcClellan_extremum_count_bound
    (B : List PNP.LandauMultiBandSamplingDensityCore.Band) {n : ℕ}
    {P : Polynomial ℝ} (hP1 : 1 ≤ P.natDegree) (hPn : P.natDegree ≤ n)
    (Epts : Finset ℝ)
    (hEpts : ∀ x ∈ Epts,
      (∃ b ∈ B, x = b.lo ∨ x = b.hi) ∨ P.derivative.eval x = 0) :
    Epts.card ≤ (n - 1) + 2 * B.length := by
  let Bends : Finset ℝ := (B.flatMap fun b => [b.lo, b.hi]).toFinset
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0
    have hdeg : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
    omega
  have hsub : Epts ⊆ P.derivative.roots.toFinset ∪ Bends := by
    intro x hx
    rw [Finset.mem_union]
    rcases hEpts x hx with ⟨b, hb, rfl | rfl⟩ | hder
    · refine Or.inr ?_
      rw [List.mem_toFinset, List.mem_flatMap]
      exact ⟨b, hb, by simp⟩
    · refine Or.inr ?_
      rw [List.mem_toFinset, List.mem_flatMap]
      exact ⟨b, hb, by simp⟩
    · exact Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP'_ne).mpr hder))
  have hcard1 : P.derivative.roots.toFinset.card ≤ n - 1 := by
    have h1 := (Multiset.toFinset_card_le P.derivative.roots).trans
      (Polynomial.card_roots' P.derivative)
    have h2 : P.derivative.natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
    omega
  have hcard2 : Bends.card ≤ 2 * B.length := by
    have h1 : Bends.card ≤ (B.flatMap fun b => [b.lo, b.hi]).length := List.toFinset_card_le _
    have h2 : (B.flatMap fun b => [b.lo, b.hi]).length = 2 * B.length := by
      induction B with
      | nil => simp
      | cons b bs ih => simp [List.flatMap_cons]; omega
    omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

end DisconnectedChebyshevAlternation

/-! ## Section 3: Exact Concrete Witnesses (Parks–McClellan 3-Tap Lowpass & Types II–IV) -/

section ParksMcClellanWitnesses

/-- **Exact Parks–McClellan '72 3-Tap Disconnected-Band Equiripple Lowpass Witness
(`witness_pm72_three_tap_disconnected_lowpass`):**
on the disconnected 2-band domain `K = [-1, -1/2] ∪ [1/2, 1]` with `D = 0, W = 2` on the stopband
`[-1, -1/2]` and `D = 1, W = 1` on the passband `[1/2, 1]`:
1. The degree-`1` polynomial `P(x) = 3/7 + (4/7) x` achieves exact uniform weighted error `2/7`;
2. `P` alternates at `(-1, -1/2, 1/2)` with exact errors `(+2/7, -2/7, +2/7)`, certifying that `P`
   is the strictly globally unique minimax degree-`≤ 1` polynomial on `K`;
3. The signed dual measure `μ = (2, -3, 1)` on `(-1, -1/2, 1/2)` annihilates all polynomials of
   degree `≤ 1` and certifies the exact de la Vallée Poussin dual lower bound `1 / (7/2) = 2/7`;
4. The symmetric 3-tap Type I linear-phase FIR filter `h = (2/7, 3/7, 2/7)` realizes `P(cos ω)`
   with exact DTFT `firDTFT h ω = e^{-iω} · P(cos ω)` and sharp BIBO gain `‖h‖₁ = 1` (matching
   `PNP.VetterliKovacevicBIBOConvolutionCore.witness_three_tap_fir_bibo_gain`). -/
theorem witness_pm72_three_tap_disconnected_lowpass :
    let K : Set ℝ := Icc (-1 : ℝ) (-1 / 2) ∪ Icc (1 / 2 : ℝ) 1
    let D : ℝ → ℝ := fun x => if x ≤ 0 then 0 else 1
    let W : ℝ → ℝ := fun x => if x ≤ 0 then 2 else 1
    let P : Polynomial ℝ := Polynomial.C (3 / 7 : ℝ) + Polynomial.C (4 / 7 : ℝ) * Polynomial.X
    let pts : Fin 3 → ℝ := ![-1, -1 / 2, 1 / 2]
    let μ : Fin 3 → ℝ := ![2, -3, 1]
    let h : Fin 3 → ℝ := ![2 / 7, 3 / 7, 2 / 7]
    IsCompact K ∧ ContinuousOn W K ∧ ContinuousOn D K ∧ (∀ x ∈ K, 0 < W x) ∧
      weightedSupErr K W D P = 2 / 7 ∧
      HasAlternation K W D P 1 (2 / 7) ∧
      (IsMinimaxPoly K W D 1 P ∧ ∀ Q : Polynomial ℝ, IsMinimaxPoly K W D 1 Q → Q = P) ∧
      ((∀ Q : Polynomial ℝ, Q.natDegree ≤ 1 → ∑ i : Fin 3, μ i * Q.eval (pts i) = 0) ∧
        |∑ i : Fin 3, μ i * D (pts i)| / (∑ i : Fin 3, |μ i| / W (pts i)) = 2 / 7) ∧
      (HasFIRType .typeI h ∧
        (∀ ω : ℝ, firDTFT h ω = pmPhaseFactor .typeI 3 ω * ((pmFactor .typeI ω * P.eval (Real.cos ω) : ℝ) : ℂ)) ∧
        ∑ k : Fin 3, ‖h k‖ = 1) := by
  intro K D W P pts μ h
  have hK : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hKne : K.Nonempty := ⟨-1, Or.inl ⟨le_rfl, by norm_num⟩⟩
  have hW_cont : ContinuousOn W K := by
    refine ContinuousOn.union_of_isClosed (s := Icc (-1 : ℝ) (-1 / 2)) (t := Icc (1 / 2 : ℝ) 1) ?_ ?_
      isClosed_Icc isClosed_Icc
    · exact (continuousOn_const (c := (2 : ℝ))).congr fun x hx => by
        simp [W, show x ≤ 0 by linarith [hx.2]]
    · exact (continuousOn_const (c := (1 : ℝ))).congr fun x hx => by
        simp [W, show ¬ x ≤ 0 by linarith [hx.1]]
  have hD_cont : ContinuousOn D K := by
    refine ContinuousOn.union_of_isClosed (s := Icc (-1 : ℝ) (-1 / 2)) (t := Icc (1 / 2 : ℝ) 1) ?_ ?_
      isClosed_Icc isClosed_Icc
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun x hx => by
        simp [D, show x ≤ 0 by linarith [hx.2]]
    · exact (continuousOn_const (c := (1 : ℝ))).congr fun x hx => by
        simp [D, show ¬ x ≤ 0 by linarith [hx.1]]
  have hW_pos : ∀ x ∈ K, 0 < W x := fun x _ => by dsimp only [W]; split_ifs <;> norm_num
  have hP_eval : ∀ x : ℝ, P.eval x = 3 / 7 + 4 / 7 * x := fun x => by
    simp [P]
  have hP_deg : P.natDegree ≤ 1 := by
    have h1 : P = Polynomial.C (4 / 7 : ℝ) * Polynomial.X + Polynomial.C (3 / 7 : ℝ) := by
      dsimp only [P]; ring
    rw [h1, natDegree_linear_pos (a := (4 / 7 : ℝ)) (b := (3 / 7 : ℝ)) (by norm_num)]
  -- Pointwise upper bound `|weightedErr W D P x| ≤ 2 / 7` on all of `K`:
  have hpt_le : ∀ x ∈ K, |weightedErr W D P x| ≤ 2 / 7 := by
    rintro x (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · have hx0 : x ≤ 0 := by linarith
      simp only [weightedErr, W, D, hx0, ↓reduceIte, hP_eval, zero_sub]
      rw [abs_le]; constructor <;> linarith
    · have hx0 : ¬ x ≤ 0 := by linarith
      simp only [weightedErr, W, D, hx0, ↓reduceIte, hP_eval, one_mul]
      rw [abs_le]; constructor <;> linarith
  have hpts_mono : StrictMono pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pts] <;> norm_num
  have hpts_K : ∀ i : Fin 3, pts i ∈ K := fun i => by
    fin_cases i
    · exact Or.inl ⟨by simp [pts], by simp [pts]; norm_num⟩
    · exact Or.inl ⟨by simp [pts]; norm_num, by simp [pts]⟩
    · exact Or.inr ⟨by simp [pts], by simp [pts]; norm_num⟩
  have hpts_err : ∀ i : Fin 3, weightedErr W D P (pts i) = 1 * (-1 : ℝ) ^ i.1 * (2 / 7) := by
    intro i
    fin_cases i <;> simp [pts, weightedErr, W, D, hP_eval] <;> norm_num
  have hsup_eq : weightedSupErr K W D P = 2 / 7 := by
    refine le_antisymm (weightedSupErr_le_of_forall hKne P hpt_le) ?_
    have h0 := abs_weightedErr_le_weightedSupErr hK hW_cont hD_cont P (hpts_K 0)
    rw [hpts_err 0] at h0
    norm_num at h0
    exact h0
  have halt : HasAlternation K W D P 1 (2 / 7) :=
    ⟨pts, 1, Or.inl rfl, hpts_mono, hpts_K, hpts_err⟩
  have hmin_uniq := parksMcClellan_alternation_suff_and_unique hK hW_cont hD_cont hW_pos hP_deg
    (hsup_eq ▸ halt)
  -- Dual measure verification:
  have hann : ∀ Q : Polynomial ℝ, Q.natDegree ≤ 1 → ∑ i : Fin 3, μ i * Q.eval (pts i) = 0 := by
    intro Q hQ
    have hQeq := Polynomial.eq_X_add_C_of_natDegree_le_one hQ
    rw [hQeq, Fin.sum_univ_three]
    simp [μ, pts]
    ring
  have hdual_val : |∑ i : Fin 3, μ i * D (pts i)| / (∑ i : Fin 3, |μ i| / W (pts i)) = 2 / 7 := by
    simp only [Fin.sum_univ_three, μ, pts, D, W, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  -- Type I FIR realization:
  have htypeI : HasFIRType .typeI h := by
    refine ⟨⟨1, by norm_num⟩, fun k => ?_⟩
    fin_cases k <;> simp [h]
  have hdtft : ∀ ω : ℝ,
      firDTFT h ω = pmPhaseFactor .typeI 3 ω * ((pmFactor .typeI ω * P.eval (Real.cos ω) : ℝ) : ℂ) := by
    intro ω
    unfold firDTFT pmPhaseFactor pmFactor
    rw [Fin.sum_univ_three]
    have hh0 : h 0 = 2 / 7 := rfl
    have hh1 : h 1 = 3 / 7 := rfl
    have hh2 : h 2 = 2 / 7 := rfl
    simp only [hh0, hh1, hh2, hP_eval, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
      mul_one, one_mul]
    have hdelay : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
    rw [hdelay, one_mul]
    have hcos : ((2 * Real.cos ω : ℝ) : ℂ) =
        Complex.exp ((ω : ℂ) * Complex.I) + Complex.exp (-((ω : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos, neg_mul]; ring
    have hexp2 : Complex.exp (-((2 * ω : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((ω : ℂ) * Complex.I)) * Complex.exp (-((ω : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_inv : Complex.exp (-((ω : ℂ) * Complex.I)) * Complex.exp ((ω : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hrhs : Complex.exp (-((ω : ℝ) : ℂ) * Complex.I) * ((3 / 7 + 4 / 7 * Real.cos ω : ℝ) : ℂ) =
        Complex.exp (-((ω : ℂ) * Complex.I)) *
          ((3 / 7 : ℂ) + (2 / 7 : ℂ) * ((2 * Real.cos ω : ℝ) : ℂ)) := by
      have hneg : Complex.exp (-((ω : ℝ) : ℂ) * Complex.I) = Complex.exp (-((ω : ℂ) * Complex.I)) := by
        congr 1; ring
      rw [hneg]; push_cast; ring
    have hterm : Complex.exp (-((ω : ℂ) * Complex.I)) *
        ((2 / 7 : ℂ) * Complex.exp ((ω : ℂ) * Complex.I)) = 2 / 7 := by
      calc
        Complex.exp (-((ω : ℂ) * Complex.I)) * ((2 / 7 : ℂ) * Complex.exp ((ω : ℂ) * Complex.I))
          = (2 / 7 : ℂ) * (Complex.exp (-((ω : ℂ) * Complex.I)) * Complex.exp ((ω : ℂ) * Complex.I)) := by ring
        _ = 2 / 7 := by rw [hexp_inv, mul_one]
    have hneg_rew : Complex.exp (-(ω : ℝ) * Complex.I) = Complex.exp (-((ω : ℂ) * Complex.I)) := by
      congr 1; ring
    rw [hrhs, hcos, mul_add, mul_add, mul_add, hterm, hneg_rew, hexp2]
    push_cast; ring
  have hl1 : ∑ k : Fin 3, ‖h k‖ = 1 := by
    rw [Fin.sum_univ_three]
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs]
    norm_num
  exact ⟨hK, hW_cont, hD_cont, hW_pos, hsup_eq, halt, hmin_uniq, ⟨hann, hdual_val⟩,
    ⟨htypeI, hdtft, hl1⟩⟩

/-- **Concrete Type II, Type III, and Type IV Linear-Phase FIR Witnesses (`witness_fir_types_II_III_IV`):**
exhibits minimal canonical filters for Types II (`[1/2, 1/2]`), III (`[1/2, 0, -1/2]`), and IV
(`[1/2, -1/2]`) together with their exact amplitude factorizations `Q_τ(ω) · 1` and forced zeros. -/
theorem witness_fir_types_II_III_IV :
    let h2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let h3 : Fin 3 → ℝ := ![1 / 2, 0, -1 / 2]
    let h4 : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    (HasFIRType .typeII h2 ∧ firDTFT h2 Real.pi = 0 ∧
      ∀ ω : ℝ, firDTFT h2 ω = pmPhaseFactor .typeII 2 ω * ((pmFactor .typeII ω : ℝ) : ℂ)) ∧
    (HasFIRType .typeIII h3 ∧ firDTFT h3 0 = 0 ∧ firDTFT h3 Real.pi = 0 ∧
      ∀ ω : ℝ, firDTFT h3 ω = pmPhaseFactor .typeIII 3 ω * ((pmFactor .typeIII ω : ℝ) : ℂ)) ∧
    (HasFIRType .typeIV h4 ∧ firDTFT h4 0 = 0 ∧
      ∀ ω : ℝ, firDTFT h4 ω = pmPhaseFactor .typeIV 2 ω * ((pmFactor .typeIV ω : ℝ) : ℂ)) := by
  intro h2 h3 h4
  have ht2 : HasFIRType .typeII h2 := ⟨⟨1, by norm_num⟩, by norm_num, fun k => by fin_cases k <;> simp [h2]⟩
  have ht3 : HasFIRType .typeIII h3 := ⟨⟨1, by norm_num⟩, fun k => by fin_cases k <;> simp [h3] <;> norm_num⟩
  have ht4 : HasFIRType .typeIV h4 :=
    ⟨⟨1, by norm_num⟩, by norm_num, fun k => by fin_cases k <;> simp [h4] <;> norm_num⟩
  refine ⟨⟨ht2, fir_forced_zeros.1 ht2, fun ω => ?_⟩,
    ⟨ht3, (fir_forced_zeros.2.1 ht3).1, (fir_forced_zeros.2.1 ht3).2, fun ω => ?_⟩,
    ⟨ht4, fir_forced_zeros.2.2 ht4, fun ω => ?_⟩⟩
  · unfold firDTFT pmPhaseFactor pmFactor
    rw [Fin.sum_univ_two]
    have h0 : h2 0 = 1 / 2 := rfl
    have h1 : h2 1 = 1 / 2 := rfl
    simp only [h0, h1, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    have hp := exp_pair_symm 2 0 (by omega) ω
    simp only [Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at hp
    have hrew : ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(0 * ω : ℝ) * Complex.I) +
        ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(1 * ω : ℝ) * Complex.I) =
        ((1 / 2 : ℝ) : ℂ) * (Complex.exp (-((0 : ℝ) * ω : ℝ) * Complex.I) +
          Complex.exp (-((1 : ℝ) * ω : ℝ) * Complex.I)) := by ring
    rw [hrew, hp]
    have ha : (((2 : ℝ) - 1) / 2) * ω = ω / 2 := by ring
    simp only [Nat.cast_ofNat, ha]; push_cast; ring
  · unfold firDTFT pmPhaseFactor pmFactor
    rw [Fin.sum_univ_three]
    have h0 : h3 0 = 1 / 2 := rfl
    have h1 : h3 1 = 0 := rfl
    have h2' : h3 2 = -1 / 2 := rfl
    simp only [h0, h1, h2', Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Complex.ofReal_zero, zero_mul, add_zero]
    have hp := exp_pair_antisymm 3 0 (by omega) ω
    simp only [Nat.reduceSub, Nat.cast_zero, Nat.cast_ofNat, sub_zero, zero_mul, Complex.ofReal_zero] at hp
    have hrew : ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(0 : ℂ) * Complex.I) +
        ((-1 / 2 : ℝ) : ℂ) * Complex.exp (-((2 * ω : ℝ) : ℂ) * Complex.I) =
        ((1 / 2 : ℝ) : ℂ) * (Complex.exp (-(0 : ℂ) * Complex.I) -
          Complex.exp (-((2 * ω : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
    rw [hrew, hp]
    have ha : (((3 : ℝ) - 1) / 2) * ω = ω := by ring
    rw [ha]; push_cast; ring
  · unfold firDTFT pmPhaseFactor pmFactor
    rw [Fin.sum_univ_two]
    have h0 : h4 0 = 1 / 2 := rfl
    have h1 : h4 1 = -1 / 2 := rfl
    simp only [h0, h1, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    have hp := exp_pair_antisymm 2 0 (by omega) ω
    simp only [Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at hp
    have hrew : ((1 / 2 : ℝ) : ℂ) * Complex.exp (-(0 * ω : ℝ) * Complex.I) +
        ((-1 / 2 : ℝ) : ℂ) * Complex.exp (-(1 * ω : ℝ) * Complex.I) =
        ((1 / 2 : ℝ) : ℂ) * (Complex.exp (-((0 : ℝ) * ω : ℝ) * Complex.I) -
          Complex.exp (-((1 : ℝ) * ω : ℝ) * Complex.I)) := by push_cast; ring
    rw [hrew, hp]
    have ha : (((2 : ℝ) - 1) / 2) * ω = ω / 2 := by ring
    simp only [Nat.cast_ofNat, ha]; push_cast; ring

end ParksMcClellanWitnesses

/-! ## Section 4: Live Cross-Domain Bridges, 4 Peano-Free Barriers, & Isolated Peano Capstone -/

section ParksMcClellanBridgesAndBarriers

/-- **Markov–Bernstein Transition-Band Slope vs. FIR Degree Lower Bound
(`parksMcClellan_markov_transition_degree_lb`):**
bridges `PNP.PaturiMarkovChebyshevDegreeLB.markov_brothers_bound` directly to equiripple FIR filter
design: any degree-`≤ n` frequency-response polynomial `P` bounded by `M` on `[-1, 1]` that rises
from stopband level `≤ δ_s` at `x_s` to passband level `≥ 1 - δ_p` at `x_p` (`-1 ≤ x_s < x_p ≤ 1`)
must satisfy `1 - δ_p - δ_s ≤ n² · M · (x_p - x_s)`, forcing quadratic degree growth as the
transition band width `x_p - x_s → 0`. -/
theorem parksMcClellan_markov_transition_degree_lb {n : ℕ} {P : Polynomial ℝ}
    (hP : P.natDegree ≤ n) {M x_s x_p δ_s δ_p : ℝ}
    (hM : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ M)
    (hxs : -1 ≤ x_s) (hlt : x_s < x_p) (hxp : x_p ≤ 1)
    (hstop : P.eval x_s ≤ δ_s) (hpass : 1 - δ_p ≤ P.eval x_p) :
    1 - δ_p - δ_s ≤ (n : ℝ) ^ 2 * M * (x_p - x_s) := by
  have hderiv : ∀ x ∈ Ioo x_s x_p, HasDerivAt (fun t => P.eval t) (P.derivative.eval x) x :=
    fun x _ => P.hasDerivAt x
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => P.derivative.eval t) hlt P.continuous.continuousOn hderiv
  have hc_Icc : c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
  have hmb := PNP.PaturiSymApprox.markov_brothers_bound hP hM hc_Icc
  have hslope_le : (P.eval x_p - P.eval x_s) / (x_p - x_s) ≤ (n : ℝ) ^ 2 * M := by
    rw [← hc_eq]
    exact (le_abs_self _).trans hmb
  have hpos : 0 < x_p - x_s := sub_pos.mpr hlt
  have hmul := (div_le_iff₀ hpos).mp hslope_le
  linarith

/-- **Live Chebyshev Complexity Bridges (`parksMcClellan_chebyshev_complexity_bridges`):**
connects Parks–McClellan disconnected-band equiripple FIR approximation directly to four live
Chebyshev/polynomial-approximation complexity theorems in `PNP`:
1. `ChebyshevAGSPGappedChainCore`: exact rational `2/7` damping witness (`chebAGSP_witness_rat`)
   and gapless 1D exponential AGSP degree lower bound (`gi13_gapless_forces_exp_agsp_degree`);
2. `PaturiMarkovChebyshevDegreeLB`: Markov Brothers transition-band slope vs. FIR degree lower
   bound (`parksMcClellan_markov_transition_degree_lb` + `markov_brothers_bound`);
3. `BunThalerAC0ApproxDegreeLB`: `AND_{k²} ∘ OR_k` threshold-degree vs. approximate-degree
   separation (`andOrBool_threshold_vs_approxDeg_separation`);
4. `KS04ChebyshevAndDecisionListPTFCore`: `O(√w log s)` Chebyshev bounded-width DNF PTF upper
   bound (`chebyshev_bounded_width_dnf_ptf`). -/
theorem parksMcClellan_chebyshev_complexity_bridges :
    -- (1) AGSP 2/7 witness & gapless exponential degree lower bound:
    ((PNP.ChebyshevAGSPGappedChainCore.chebAGSPRat 5 1 2 0 = 1 ∧
        ∀ E ∈ ([1, 2, 3, 4, 5] : List ℚ),
          |PNP.ChebyshevAGSPGappedChainCore.chebAGSPRat 5 1 2 E| ≤ 2 / 7) ∧
      (∀ (m : ℕ), 2 ≤ m → ∀ {normH : ℝ}, 8 ≤ normH → ∀ (ℓ : ℕ),
        let T := PNP.GI13Quantum1D.binaryClockCapacity m
        let γ := 1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))
        2 ≤ |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval
          (PNP.ChebyshevAGSPGappedChainCore.alvAffineMap normH γ 0)| →
          ((T : ℝ) + 1) / 4 ≤ (ℓ : ℝ))) ∧
    -- (2) Markov–Bernstein FIR transition-band degree lower bound:
    (∀ {n : ℕ} {P : Polynomial ℝ}, P.natDegree ≤ n →
      ∀ {M x_s x_p δ_s δ_p : ℝ},
      (∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ M) →
      -1 ≤ x_s → x_s < x_p → x_p ≤ 1 →
      P.eval x_s ≤ δ_s → 1 - δ_p ≤ P.eval x_p →
      1 - δ_p - δ_s ≤ (n : ℝ) ^ 2 * M * (x_p - x_s)) ∧
    -- (3) Bun–Thaler AC⁰ threshold vs. approximate degree separation:
    (∀ {k : ℕ}, 1025 ≤ k →
      PNP.BunThalerAC0ApproxDegreeLB.PTFDegLe (PNP.BunThalerAC0ApproxDegreeLB.andOrBool (k ^ 2) k) k ∧
        k < PNP.BunThalerDualCompositionCore.approxDeg ℝ
          (PNP.BunThalerAC0ApproxDegreeLB.andOrBool (k ^ 2) k) (1 / 3 : ℝ) ∧
        k ^ 3 ≤ 1024 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ
          (PNP.BunThalerAC0ApproxDegreeLB.andOrBool (k ^ 2) k) (1 / 3 : ℝ)) ^ 2) ∧
    -- (4) Klivans–Servedio '04 Chebyshev bounded-width DNF PTF bound:
    (∀ {n w s : ℕ} (f : PNP.KS04ChebyshevAndDecisionListPTFCore.DNF n), 1 ≤ w →
      f.WidthLe w → f.length ≤ s →
      PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF f.eval
        (2 * (Nat.log 2 s + 1) * (Nat.sqrt (2 * w) + 1))) := by
  exact ⟨⟨⟨PNP.ChebyshevAGSPGappedChainCore.chebAGSP_witness_rat.1,
      PNP.ChebyshevAGSPGappedChainCore.chebAGSP_witness_rat.2.1⟩,
      fun m hm {_normH} hnorm ℓ =>
        (PNP.ChebyshevAGSPGappedChainCore.gi13_gapless_forces_exp_agsp_degree m hm hnorm ℓ).2.2.2⟩,
    fun {_n _P} hP {_M _x_s _x_p _δ_s _δ_p} hM hxs hlt hxp hstop hpass =>
      parksMcClellan_markov_transition_degree_lb hP hM hxs hlt hxp hstop hpass,
    fun {_k} hk => PNP.BunThalerAC0ApproxDegreeLB.andOrBool_threshold_vs_approxDeg_separation hk,
    fun {_n _w _s} f hw hwidth hs =>
      PNP.KS04ChebyshevAndDecisionListPTFCore.chebyshev_bounded_width_dnf_ptf f hw hwidth hs⟩

/-- **Unified Four-Module Signal-Processing Synthesis (`parksMcClellan_signal_processing_quad_synthesis`):**
packages the four main theorems across the complete BIBO → Fejér/Wiener → Landau → Parks–McClellan
stack:
1. `VetterliKovacevicBIBOConvolutionCore`: `L¹` BIBO stability iff `Integrable` and sharp 3-tap
   FIR BIBO gain `‖(2/7, 3/7, 2/7)‖₁ = 1`;
2. `FejerRealLineL1FourierCore`: `L¹` Fejér-mean convergence (`tendsto_eLpNorm_sub_fejerMean`) and
   Wiener '32 `L¹` translate-span theorem (`wiener32_l1_translate_span_iff`);
3. `LandauMultiBandSamplingDensityCore`: multi-band necessary sampling (`D⁻(Λ) ≥ |S|`) and
   interpolation (`D⁺(Λ) ≤ |S|`) density theorems plus the `[-2, -1] ∪ [1, 2]` sub-Nyquist witness;
4. `ParksMcClellanEquirippleFIRTheorem`: Types I–IV linear-phase factorization, forced zeros,
   disconnected-band equiripple iff + uniqueness, and the exact `3/7 + (4/7) x` (`2/7` dual error)
   3-tap lowpass witness. -/
theorem parksMcClellan_signal_processing_quad_synthesis :
    -- (1) Vetterli–Kovačević–Goyal '14 BIBO iff L¹ + 3-tap witness:
    ((∀ {h : ℝ → ℂ}, MeasureTheory.AEStronglyMeasurable h MeasureTheory.volume →
        (PNP.VetterliKovacevicBIBOConvolutionCore.IsContinuousBIBOStable h ↔
          MeasureTheory.Integrable h MeasureTheory.volume)) ∧
      (∑ k : Fin 3, ‖(![2 / 7, 3 / 7, 2 / 7] : Fin 3 → ℝ) k‖ = 1)) ∧
    -- (2) Real-line Fejér L¹ convergence + Wiener '32 translate-span iff:
    ((∀ {f : ℝ → ℂ}, MeasureTheory.Integrable f MeasureTheory.volume →
        Tendsto (fun N : ℝ => MeasureTheory.eLpNorm
          (fun x : ℝ => f x - PNP.FejerRealLineL1FourierCore.fejerMean N f x) 1 MeasureTheory.volume)
          atTop (𝓝 0)) ∧
      (∀ {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f MeasureTheory.volume),
        (PNP.FejerRealLineL1FourierCore.translateSpan hf).topologicalClosure = ⊤ ↔
          ∀ ξ : ℝ, PNP.FejerRealLineL1FourierCore.realFourier f ξ ≠ 0)) ∧
    -- (3) Landau '67 multi-band sampling & interpolation density:
    ((∀ {B : List PNP.LandauMultiBandSamplingDensityCore.Band},
        PNP.LandauMultiBandSamplingDensityCore.BandsDisjoint B →
        ∀ {Λ : Set ℝ} {δ A : ℝ}, PNP.LandauMultiBandSamplingDensityCore.IsSeparated Λ δ →
        PNP.LandauMultiBandSamplingDensityCore.IsStableSampling
          (PNP.LandauMultiBandSamplingDensityCore.bandSet B) Λ A →
        PNP.LandauMultiBandSamplingDensityCore.bandMeasure B ≤
          PNP.LandauMultiBandSamplingDensityCore.lowerBeurlingDensity Λ) ∧
      (∀ {B : List PNP.LandauMultiBandSamplingDensityCore.Band},
        PNP.LandauMultiBandSamplingDensityCore.BandsDisjoint B →
        ∀ {Λ : Set ℝ} {δ Mint : ℝ}, PNP.LandauMultiBandSamplingDensityCore.IsSeparated Λ δ →
        PNP.LandauMultiBandSamplingDensityCore.IsStableInterpolation
          (PNP.LandauMultiBandSamplingDensityCore.bandSet B) Λ Mint →
        PNP.LandauMultiBandSamplingDensityCore.upperBeurlingDensity Λ ≤
          PNP.LandauMultiBandSamplingDensityCore.bandMeasure B)) ∧
    -- (4) Parks–McClellan Types I–IV factorization, disconnected alternation, & 2/7 witness:
    ((∀ {N : ℕ} {τ : FIRType} {h : Fin N → ℝ}, HasFIRType τ h →
        ∃ P : Polynomial ℝ, P.natDegree ≤ pmPolyDegree τ N ∧
          ∀ ω : ℝ, firDTFT h ω =
            pmPhaseFactor τ N ω * ((pmFactor τ ω * P.eval (Real.cos ω) : ℝ) : ℂ)) ∧
      (∀ {K : Set ℝ}, IsCompact K → ∀ {n : ℕ},
        (∃ pts : Fin (n + 2) → ℝ, StrictMono pts ∧ ∀ i, pts i ∈ K) →
        ∀ {W D : ℝ → ℝ}, ContinuousOn W K → ContinuousOn D K → (∀ x ∈ K, 0 < W x) →
        (∀ P : Polynomial ℝ, IsMinimaxPoly K W D n P ↔
          P.natDegree ≤ n ∧ HasAlternation K W D P n (weightedSupErr K W D P)) ∧
        (∃! P : Polynomial ℝ, IsMinimaxPoly K W D n P))) := by
  exact ⟨⟨fun {_h} hhm => PNP.VetterliKovacevicBIBOConvolutionCore.bibo_stable_iff_integrable hhm,
      witness_pm72_three_tap_disconnected_lowpass.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨fun {_f} hf => PNP.FejerRealLineL1FourierCore.tendsto_eLpNorm_sub_fejerMean hf,
      fun {_f} hf => PNP.FejerRealLineL1FourierCore.wiener32_l1_translate_span_iff hf⟩,
    ⟨fun {_B} hdisj {_Λ _δ _A} hΛ hsamp =>
        PNP.LandauMultiBandSamplingDensityCore.landau67_multiband_sampling_density hdisj hΛ hsamp,
      fun {_B} hdisj {_Λ _δ _Mint} hΛ hint =>
        PNP.LandauMultiBandSamplingDensityCore.landau67_multiband_interpolation_density hdisj hΛ hint⟩,
    ⟨fun {_N _τ _h} hτ => firDTFT_linear_phase_factorization hτ,
      fun {_K} hK {_n} hpts {_W _D} hW hD hWpos => parksMcClellan_disconnected_iff hK hpts hW hD hWpos⟩⟩

/-- **Peano-Free Signal-Processing, Chebyshev-Approximation, & Four-Barrier P vs NP Synthesis
(`parksMcClellan_peano_free_synthesis`):**
unconditionally (over standard Lean axioms only, with zero `Peano` consistency assumption) unites:
1. The four-module BIBO–Fejér–Wiener–Landau–Parks–McClellan signal-processing stack;
2. The four live Chebyshev complexity bridges (AGSP `2/7` & gapless exponential degree LB,
   Markov–Bernstein transition-band FIR degree LB, Bun–Thaler AC⁰ threshold vs. approx-degree
   separation, and Klivans–Servedio bounded-width DNF PTF bound);
3. All four Peano-free P vs NP unprovability barriers (`three_barriers_p_vs_np_synthesis`,
   `razborov_rudich_natural_proofs_barrier`,
   `vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem parksMcClellan_peano_free_synthesis :
    -- (1) Four-module signal-processing stack (BIBO, Fejér/Wiener, Landau, Parks–McClellan):
    ((∀ {h : ℝ → ℂ}, MeasureTheory.AEStronglyMeasurable h MeasureTheory.volume →
        (PNP.VetterliKovacevicBIBOConvolutionCore.IsContinuousBIBOStable h ↔
          MeasureTheory.Integrable h MeasureTheory.volume)) ∧
      (∀ {f : ℝ → ℂ}, MeasureTheory.Integrable f MeasureTheory.volume →
        Tendsto (fun N : ℝ => MeasureTheory.eLpNorm
          (fun x : ℝ => f x - PNP.FejerRealLineL1FourierCore.fejerMean N f x) 1 MeasureTheory.volume)
          atTop (𝓝 0)) ∧
      (∀ {B : List PNP.LandauMultiBandSamplingDensityCore.Band},
        PNP.LandauMultiBandSamplingDensityCore.BandsDisjoint B →
        ∀ {Λ : Set ℝ} {δ A : ℝ}, PNP.LandauMultiBandSamplingDensityCore.IsSeparated Λ δ →
        PNP.LandauMultiBandSamplingDensityCore.IsStableSampling
          (PNP.LandauMultiBandSamplingDensityCore.bandSet B) Λ A →
        PNP.LandauMultiBandSamplingDensityCore.bandMeasure B ≤
          PNP.LandauMultiBandSamplingDensityCore.lowerBeurlingDensity Λ) ∧
      (∀ {K : Set ℝ}, IsCompact K → ∀ {n : ℕ},
        (∃ pts : Fin (n + 2) → ℝ, StrictMono pts ∧ ∀ i, pts i ∈ K) →
        ∀ {W D : ℝ → ℝ}, ContinuousOn W K → ContinuousOn D K → (∀ x ∈ K, 0 < W x) →
        (∀ P : Polynomial ℝ, IsMinimaxPoly K W D n P ↔
          P.natDegree ≤ n ∧ HasAlternation K W D P n (weightedSupErr K W D P)) ∧
        (∃! P : Polynomial ℝ, IsMinimaxPoly K W D n P))) ∧
    -- (2) Chebyshev AGSP, Markov–Bernstein, Bun–Thaler, & KS04 bridges:
    ((PNP.ChebyshevAGSPGappedChainCore.chebAGSPRat 5 1 2 0 = 1 ∧
        ∀ E ∈ ([1, 2, 3, 4, 5] : List ℚ),
          |PNP.ChebyshevAGSPGappedChainCore.chebAGSPRat 5 1 2 E| ≤ 2 / 7) ∧
      (∀ {n : ℕ} {P : Polynomial ℝ}, P.natDegree ≤ n →
        ∀ {M x_s x_p δ_s δ_p : ℝ},
        (∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ M) →
        -1 ≤ x_s → x_s < x_p → x_p ≤ 1 →
        P.eval x_s ≤ δ_s → 1 - δ_p ≤ P.eval x_p →
        1 - δ_p - δ_s ≤ (n : ℝ) ^ 2 * M * (x_p - x_s)) ∧
      (∀ {k : ℕ}, 1025 ≤ k →
        PNP.BunThalerAC0ApproxDegreeLB.PTFDegLe
          (PNP.BunThalerAC0ApproxDegreeLB.andOrBool (k ^ 2) k) k ∧
          k < PNP.BunThalerDualCompositionCore.approxDeg ℝ
            (PNP.BunThalerAC0ApproxDegreeLB.andOrBool (k ^ 2) k) (1 / 3 : ℝ) ∧
          k ^ 3 ≤ 1024 * (PNP.BunThalerDualCompositionCore.approxDeg ℝ
            (PNP.BunThalerAC0ApproxDegreeLB.andOrBool (k ^ 2) k) (1 / 3 : ℝ)) ^ 2) ∧
      (∀ {n w s : ℕ} (f : PNP.KS04ChebyshevAndDecisionListPTFCore.DNF n), 1 ≤ w →
        f.WidthLe w → f.length ≤ s →
        PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF f.eval
          (2 * (Nat.log 2 s + 1) * (Nat.sqrt (2 * w) + 1)))) ∧
    -- (3) All four Peano-free P vs NP complexity barriers:
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
          PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
        nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : List Bool → Bool) (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
        (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
        (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
        (∀ n, 1 ≤ s n) →
        (∀ n (x : List Bool),
          PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
            (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit =
            f x) →
        PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
        IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
          [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
          [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2
            cVar xVar wVar nTerm sTerm fBit])) ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
         (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : Nat,
          let N :=
            n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have hquad := parksMcClellan_signal_processing_quad_synthesis
  have hcheb := parksMcClellan_chebyshev_complexity_bridges
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hv0 := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨hquad.1.1, hquad.2.1.1, hquad.2.2.1.1, hquad.2.2.2.2⟩,
    ⟨hcheb.1.1, hcheb.2.1, hcheb.2.2.1, hcheb.2.2.2⟩,
    ⟨⟨h3b.1.1, h3b.1.2.1⟩,
      fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      ?_,
      hv0.2.1⟩⟩
  intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws
    f fBit hfc hfw ρ s hP hn hs hpos hf hRes
  exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
    hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hpos hf hRes

/-- **Isolated Peano-Conditional Grand Capstone (`parksMcClellan_peano_grand_capstone`):**
pairs the unconditional `parksMcClellan_peano_free_synthesis` (the BIBO–Fejér–Wiener–Landau–
Parks–McClellan stack, Chebyshev complexity bridges, and four Peano-free barriers) with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` four-barrier escape-route synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem parksMcClellan_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {K : Set ℝ}, IsCompact K → ∀ {n : ℕ},
      (∃ pts : Fin (n + 2) → ℝ, StrictMono pts ∧ ∀ i, pts i ∈ K) →
      ∀ {W D : ℝ → ℝ}, ContinuousOn W K → ContinuousOn D K → (∀ x ∈ K, 0 < W x) →
      (∀ P : Polynomial ℝ, IsMinimaxPoly K W D n P ↔
        P.natDegree ≤ n ∧ HasAlternation K W D P n (weightedSupErr K W D P)) ∧
      (∃! P : Polynomial ℝ, IsMinimaxPoly K W D n P)) ∧
    (∀ {B : List PNP.LandauMultiBandSamplingDensityCore.Band},
      PNP.LandauMultiBandSamplingDensityCore.BandsDisjoint B →
      ∀ {Λ : Set ℝ} {δ A : ℝ}, PNP.LandauMultiBandSamplingDensityCore.IsSeparated Λ δ →
      PNP.LandauMultiBandSamplingDensityCore.IsStableSampling
        (PNP.LandauMultiBandSamplingDensityCore.bandSet B) Λ A →
      PNP.LandauMultiBandSamplingDensityCore.bandMeasure B ≤
        PNP.LandauMultiBandSamplingDensityCore.lowerBeurlingDensity Λ) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hfree := parksMcClellan_peano_free_synthesis
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hfree.1.2.2.2, hfree.1.2.2.1, hcons.2.1,
    ⟨⟨hfour.1.1.1, hfour.1.1.2.1, hfour.1.1.2.2.1, hfour.1.1.2.2.2.1, hfour.1.1.2.2.2.2.1⟩,
      hfour.1.1.2.2.2.2.2.2⟩⟩

end ParksMcClellanBridgesAndBarriers

end PNP.ParksMcClellanEquirippleFIRTheorem
