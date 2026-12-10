/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AKLLR79GraphRandomWalkCore
import PNP.Borodin77DepthSpaceCore
import PNP.MRSV19SpectralApproxAndZigZagCore
import PNP.MRSV19IrregularDerandSquaringCore

/-!
# MRSV '19 Small-Space Random Walk Powers, Conductance, and Matrix Polynomials

Formalizes Sections 4 and 5.1 of Jack Murtagh, Omer Reingold, Aaron Sidford, and Salil Vadhan,
*Deterministic Approximation of Random Walks in Small Space*, *APPROX/RANDOM 2019* (LIPIcs Vol.
145, Art. 42, pp. 42:1–42:22, `doi:10.4230/LIPIcs.APPROX-RANDOM.2019.42`; full version
`arXiv:1903.06361`), including verified repairs for `[MRSV19-E2]`, `[MRSV19-E3]`, `[MRSV19-P2-2]`,
and `[MRSV19-P2-3]`:

1. **Repaired Lemma 4.3 (`[MRSV19-E2]`):**
   - MSB-to-LSB binary prefix decomposition `binPrefix r i = r / 2 ^ (Nat.log2 r - i)` with
     bit length `bitLen r = Nat.log2 r + 1`.
   - Exact `(2 * i + 1) * ε` induction (`lemma4_3_pow_approx`) for symmetric PSD contractions
     `A, B` satisfying `I - A ≈_ε I - B` and `I - B ≈_ε I - A` with `2 * bitLen r * ε ≤ 1`,
     yielding `I - A^r ≈_{(2 * bitLen r - 1) * ε} I - B^r` (hence `2 * bitLen r * ε`), repairing
     the published `2 * i * ε` base-case failure at `i = 0`, together with an explicit negative
     control (`mrsv19_e2_published_base_case_failure`).

2. **Lemma 4.4 — PSD Base Graph `G₀` (`lemma44Graph`, `lemma4_4_psd_base_graph`):**
   - For any irregular multigraph `G : UndirGraph n` with `HasPosDeg G` and precision `1 / invEps0`,
     constructs `G₀ = lazyStepGraph (4 * invEps0) (G ⓢ_{H₀} G)` with `M₀` symmetric PSD,
     uniform degree scaling `G₀.deg v = ((4 * invEps0 + 1) * 2 * c₀) * G.deg v`, and
     `I - M₀ ≈_{1 / invEps0} I - M^2`.

3. **Repaired Algorithm 4.1 & Lemma 4.5 (`[MRSV19-E3]`):**
   - Explicit `r = 0` (`selfLoopGraph G`, error `0`) and `r = 1` (`G`, error `0`) guards fixing
     the published `r = 1` division-by-zero (`z = 0`).
   - Recursive scaled-graph builder `alg41Iter` over `z = Nat.log2 r ≥ 1` rounds using uniform
     expanders from Repaired Theorem 3.3 (`λ ≤ μ = ε / (32 * z)`).
   - Repaired spectral approximation proof (`lemma4_5_alg41_spectralApprox`) via the exact
     `(13 / 32) * ε` midpoint (repairing the false published `ε / 8 + ε / 4 + ε² / 32 ≤ ε / 3`
     claim, witnessed by `mrsv19_e3_published_third_bound_false`) and final odd-`r` bound
     `(461 / 1024) * ε < ε`.

4. **Clocked `Type 0` `SpaceMachine` Bit-Budget (`Lemma 4.6`, `Theorem 1.4`):**
   - Symbolic logarithm bounds on the degree multiplier `K` and total dart count
     `totalDarts G_z = K * totalDarts G`, proving `log₂(totalDarts G_z + 1)` is bounded by an
     explicit closed-form `O(log N + (log r) * log(1 / ε) + (log r) * log log r)` expression.
   - Genuine input-reading `Type 0` `Borodin77DepthSpaceCore.SpaceMachine n`
     (`mrsv19ConductanceThresholdMachine`) that enumerates every dart of `G_z`, queries at most one
     bit of the subset indicator `x : Fin n → Bool` per step, accumulates exact integer volume
     `K * d_S` and internal dart count `insideDarts G_z S` with **zero `Real.sqrt`**, decides the
     rational conductance threshold `q * (K * d_S - insideDarts G_z S) ≤ p * (K * d_S)`, and
     satisfies the exact MRSV '19 space bound (`theorem1_4_small_space_walk_approx`).

5. **Rational `sqrt`-Free Conductance (`Theorem 1.2`, `[MRSV19-P2-2]`) & Random Walk Matrix
   Polynomials (`Corollary 5.2`, `[MRSV19-P2-3]`):**
   - Exact `D^{1/2}` cancellation identity `approxConductance_eq_quadForm` proving multiplicative
     `(1 ± ε)` conductance approximation (`theorem1_2_conductance_approx`) directly from integer
     dart counts with zero floating-point or square-root arithmetic.
   - Spectral approximation of convex random walk matrix polynomials `L_α(G) = I - ∑ α_k M^{k+1}`
     (`corollary5_2_rw_matrix_poly`), cleanly excluding the external entry-arithmetic black-box and
     the Section 5.2 randomized Laplacian solver corollary for zero external black-boxes.
-/

namespace PNP.MRSV19SmallSpaceWalkPowerTheorem

open scoped Matrix BigOperators
open PNP.AKLLR79GraphRandomWalkCore
open PNP.Borodin77DepthSpaceCore
open PNP.HPV24SpectralINWLowerBoundCore
open PNP.INW94SpectralExpanderCore
open PNP.RV05DerandomizedSquaringCore
open PNP.MRSV19SpectralApproxAndZigZagCore
open PNP.MRSV19IrregularDerandSquaringCore

/-! ## Section 1: Binary Prefixes & Repaired Lemma 4.3 (`[MRSV19-E2]`) -/

section Lemma43

/-- Binary bit length `ℓ(r) := Nat.log2 r + 1` of a positive integer `r`. -/
def bitLen (r : Nat) : Nat :=
  Nat.log2 r + 1

/-- MSB-to-LSB binary prefix `r_i := r / 2 ^ (Nat.log2 r - i)` of `r` after `i` steps
(`i ∈ {0, ..., Nat.log2 r}`). -/
def binPrefix (r i : Nat) : Nat :=
  r / 2 ^ (Nat.log2 r - i)

/-- For every `r ≥ 1`, `bitLen r ≥ 1`. -/
theorem bitLen_pos (r : Nat) : 1 ≤ bitLen r := by
  unfold bitLen; omega

/-- For `r ≥ 1`, the initial MSB prefix `binPrefix r 0` equals `1`. -/
theorem binPrefix_zero {r : Nat} (hr : 1 ≤ r) : binPrefix r 0 = 1 := by
  unfold binPrefix
  rw [Nat.sub_zero]
  have hr0 : r ≠ 0 := by omega
  have hlo : 2 ^ Nat.log2 r ≤ r := Nat.log2_self_le hr0
  have hhi : r < 2 * 2 ^ Nat.log2 r := by
    have h := (Nat.log2_lt hr0).mp (Nat.lt_succ_self (Nat.log2 r))
    rw [Nat.pow_succ'] at h
    exact h
  have hpos : 0 < 2 ^ Nat.log2 r := Nat.pow_pos (by decide : 0 < 2)
  have hge1 : 1 ≤ r / 2 ^ Nat.log2 r := Nat.div_pos hlo hpos
  have hlt2 : r / 2 ^ Nat.log2 r < 2 := Nat.div_lt_of_lt_mul (by linarith)
  omega

/-- The final binary prefix `binPrefix r (Nat.log2 r)` equals `r`. -/
theorem binPrefix_last (r : Nat) : binPrefix r (Nat.log2 r) = r := by
  unfold binPrefix
  simp

/-- One-bit recurrence: for `i < Nat.log2 r`, `binPrefix r (i + 1) = 2 * binPrefix r i + bit`
where `bit = binPrefix r (i + 1) % 2 ∈ {0, 1}`. -/
theorem binPrefix_succ {r i : Nat} (hi : i < Nat.log2 r) :
    binPrefix r (i + 1) = 2 * binPrefix r i + binPrefix r (i + 1) % 2 := by
  unfold binPrefix
  have hsub : Nat.log2 r - i = (Nat.log2 r - (i + 1)) + 1 := by omega
  have hdiv : r / 2 ^ (Nat.log2 r - i) = (r / 2 ^ (Nat.log2 r - (i + 1))) / 2 := by
    rw [hsub, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hdiv]
  exact (Nat.div_add_mod (r / 2 ^ (Nat.log2 r - (i + 1))) 2).symm

/-- For `r ≥ 2`, `Nat.log2 (r / 2) + 1 = Nat.log2 r`. -/
theorem log2_div_two_succ {r : Nat} (hr : 2 ≤ r) : Nat.log2 (r / 2) + 1 = Nat.log2 r := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have hr2 : 1 ≤ r / 2 := by omega
  have hlo : 2 ^ Nat.log 2 (r / 2) ≤ r / 2 := Nat.pow_log_le_self 2 (by omega)
  have hhi : r / 2 < 2 ^ (Nat.log 2 (r / 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlo' : 2 ^ (Nat.log 2 (r / 2) + 1) ≤ r := by
    rw [Nat.pow_succ]; omega
  have hhi' : r < 2 ^ (Nat.log 2 (r / 2) + 2) := by
    rw [Nat.pow_succ]; omega
  have h1 : Nat.log 2 (r / 2) + 1 ≤ Nat.log 2 r :=
    Nat.le_log_of_pow_le (by decide) hlo'
  have h2 : Nat.log 2 r < Nat.log 2 (r / 2) + 2 :=
    Nat.log_lt_of_lt_pow (by omega) hhi'
  omega

/-- For `r ≥ 2`, `bitLen (r / 2) = Nat.log2 r`. -/
theorem bitLen_div_two {r : Nat} (hr : 2 ≤ r) : bitLen (r / 2) = Nat.log2 r :=
  log2_div_two_succ hr

/-- For `r ≥ 2` and `i ≤ Nat.log2 r - 1`, `binPrefix r i = binPrefix (r / 2) i`. -/
theorem binPrefix_eq_div_two {r i : Nat} (hr : 2 ≤ r) (hi : i ≤ Nat.log2 r - 1) :
    binPrefix r i = binPrefix (r / 2) i := by
  unfold binPrefix
  have hz := log2_div_two_succ hr
  have hsub : Nat.log2 r - i = (Nat.log2 (r / 2) - i) + 1 := by omega
  rw [hsub, Nat.pow_succ', ← Nat.div_div_eq_div_mul]

/-- For `r ≥ 2`, `binPrefix r (Nat.log2 r - 1) = r / 2`. -/
theorem binPrefix_pred_last {r : Nat} (hr : 2 ≤ r) :
    binPrefix r (Nat.log2 r - 1) = r / 2 := by
  rw [binPrefix_eq_div_two hr (Nat.le_refl _)]
  have hz : Nat.log2 (r / 2) = Nat.log2 r - 1 := by
    have h := log2_div_two_succ hr; omega
  rw [← hz, binPrefix_last]

/-- **`[MRSV19-E2]` Negative Control Witness:**
The published Lemma 4.3 inductive hypothesis `2 * i * ε` evaluates to `0` at the base case `i = 0`,
which is strictly smaller than the given `ε`-approximation `I - A ≈_ε I - B` for every `ε > 0`. -/
theorem mrsv19_e2_published_base_case_failure {ε : ℝ} (hε : 0 < ε) :
    2 * (0 : ℝ) * ε < ε ∧ (2 * (0 : ℝ) + 1) * ε = ε := by
  constructor <;> linarith

/-- **Repaired Lemma 4.3 (MRSV '19, `[MRSV19-E2]` — Exact `(2 * bitLen r - 1) * ε` Power Bound):**
Let `r ≥ 1` have bit length `ℓ = bitLen r = Nat.log2 r + 1`, and let `A, B` be symmetric PSD
contractions (`0 ≼ A, B` and `‖A‖, ‖B‖ ≤ 1`) satisfying both `I - A ≈_ε I - B` and
`I - B ≈_ε I - A` with `0 ≤ ε` and `2 * (bitLen r : ℝ) * ε ≤ 1`.
Then `I - A ^ r ≈_{(2 * (bitLen r : ℝ) - 1) * ε} I - B ^ r` (and hence `≈_{2 * bitLen r * ε}`). -/
theorem lemma4_3_pow_approx_tight {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : Nat} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_ub : 2 * (bitLen r : ℝ) * ε ≤ 1)
    {A B : Matrix ι ι ℝ}
    (hApsd : IsSymmPSD A) (hBpsd : IsSymmPSD B)
    (hAnorm : ∀ v : ι → ℝ, quadForm (A * A) v ≤ quadForm 1 v)
    (hBnorm : ∀ v : ι → ℝ, quadForm (B * B) v ≤ quadForm 1 v)
    (hAB : SpectralApprox ε (1 - A) (1 - B))
    (hBA : SpectralApprox ε (1 - B) (1 - A)) :
    SpectralApprox ((2 * (bitLen r : ℝ) - 1) * ε) (1 - A ^ r) (1 - B ^ r) := by
  have hbit_ge1 : (1 : ℝ) ≤ (bitLen r : ℝ) := by exact_mod_cast bitLen_pos r
  have hε_half : ε ≤ (1 : ℝ) / 2 := by nlinarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  -- Repaired induction on `i ≤ Nat.log2 r`: `I - A^{r_i} ≈_{(2*i+1)*ε} I - B^{r_i}`
  have hind : ∀ i : Nat, i ≤ Nat.log2 r →
      SpectralApprox ((2 * (i : ℝ) + 1) * ε)
        (1 - A ^ (binPrefix r i)) (1 - B ^ (binPrefix r i)) := by
    intro i
    induction i with
    | zero =>
        intro _
        rw [binPrefix_zero hr, pow_one, pow_one]
        simpa using hAB
    | succ i ih =>
        intro hi_le
        have hi_lt : i < Nat.log2 r := by omega
        have hih := ih (by omega)
        set a := binPrefix r i
        set δ : ℝ := (2 * (i : ℝ) + 1) * ε
        have hδ0 : 0 ≤ δ := by positivity
        -- Step 1: Squaring via Lemma 4.1 gives `I - A^{2a} ≈_δ I - B^{2a}`
        have hAa_symm : (A ^ a).IsSymm := isSymm_pow hApsd.1 a
        have hBa_psd : IsSymmPSD (B ^ a) := isSymmPSD_pow_of_isSymmPSD hBpsd a
        have hAa_norm := contraction_pow hApsd.1 hAnorm a
        have hBa_norm := contraction_pow hBpsd.1 hBnorm a
        have hsq : SpectralApprox δ (1 - A ^ (2 * a)) (1 - B ^ (2 * a)) := by
          have h := lemma4_1_sq_approx_of_contraction hδ0 hAa_symm hBa_psd hAa_norm hBa_norm hih
          have hA2 : (A ^ a) ^ 2 = A ^ (2 * a) := by rw [← pow_mul, Nat.mul_comm]
          have hB2 : (B ^ a) ^ 2 = B ^ (2 * a) := by rw [← pow_mul, Nat.mul_comm]
          rwa [hA2, hB2] at h
        have hrec := binPrefix_succ hi_lt
        have hmod : binPrefix r (i + 1) % 2 = 0 ∨ binPrefix r (i + 1) % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · -- Even bit: `r_{i+1} = 2 * a`, error stays `δ ≤ (2*(i+1)+1)*ε`
          rw [hrec, h0, Nat.add_zero]
          have hB2a_psd : ∀ v, 0 ≤ quadForm (1 - B ^ (2 * a)) v :=
            (contraction_imp_one_sub_and_add_psd (isSymm_pow hBpsd.1 (2 * a))
              (contraction_pow hBpsd.1 hBnorm (2 * a))).1.2
          refine spectralApprox_mono ?_ hB2a_psd hsq
          push_cast
          linarith
        · -- Odd bit: `r_{i+1} = 2 * a + 1`
          rw [hrec, h1]
          set S : Matrix ι ι ℝ := ((2 : ℝ)⁻¹) • (A ^ (2 * a) * B + B * A ^ (2 * a))
          -- (a) Lemma 4.2: `I - S ≈_δ I - B^{2a+1}`
          have hS_B : SpectralApprox δ (1 - S) (1 - B ^ (2 * a + 1)) :=
            lemma4_2_pow_even_step hδ0 (isSymm_pow hApsd.1 (2 * a)) hBpsd.1 hBnorm a hsq
          -- (b) Lemma 4.2 on `B ≈_ε A`: `I - S ≈_ε I - A^{2a+1}`
          have hS_A : SpectralApprox ε (1 - S) (1 - A ^ (2 * a + 1)) := by
            have h := lemma4_2_step_pow_even hε0 hBpsd.1 hApsd hAnorm a hBA
            have hcomm_S : B * A ^ (2 * a) + A ^ (2 * a) * B =
                A ^ (2 * a) * B + B * A ^ (2 * a) := add_comm _ _
            rwa [hcomm_S] at h
          have hA2a1_psd : ∀ v, 0 ≤ quadForm (1 - A ^ (2 * a + 1)) v :=
            (contraction_imp_one_sub_and_add_psd (isSymm_pow hApsd.1 (2 * a + 1))
              (contraction_pow hApsd.1 hAnorm (2 * a + 1))).1.2
          have hB2a1_psd : ∀ v, 0 ≤ quadForm (1 - B ^ (2 * a + 1)) v :=
            (contraction_imp_one_sub_and_add_psd (isSymm_pow hBpsd.1 (2 * a + 1))
              (contraction_pow hBpsd.1 hBnorm (2 * a + 1))).1.2
          -- (c) Symmetry (Prop 2.2 Part 1): `I - A^{2a+1} ≈_{ε/(1-ε)} I - S`
          have hA_S : SpectralApprox (ε / (1 - ε)) (1 - A ^ (2 * a + 1)) (1 - S) :=
            prop2_2_symm hε0 (by linarith) hA2a1_psd hS_A
          -- (d) Transitivity (Prop 2.2 Part 2) + exact `(2*i+3)*ε ≤ 1` algebra
          have hchain := prop2_2_trans (div_nonneg hε0 h1mε_pos.le) hδ0 hA2a1_psd hB2a1_psd hA_S hS_B
          refine spectralApprox_mono ?_ hB2a1_psd hchain
          -- Prove `ε/(1-ε) + δ + (ε/(1-ε))*δ ≤ (2*(i+1)+1)*ε`
          have hi_bound : 2 * (i : ℝ) + 3 ≤ 2 * (bitLen r : ℝ) := by
            have hnat : 2 * i + 3 ≤ 2 * bitLen r := by unfold bitLen; omega
            exact_mod_cast hnat
          have hkey : (2 * (i : ℝ) + 3) * ε ≤ 1 := by nlinarith
          have hnum : ε + δ * ε ≤ 2 * ε * (1 - ε) := by
            dsimp only [δ]
            nlinarith
          have hdiv_le : (ε + δ * ε) / (1 - ε) ≤ 2 * ε :=
            (div_le_iff₀ h1mε_pos).mpr hnum
          have hlhs : ε / (1 - ε) + δ + ε / (1 - ε) * δ = δ + (ε + δ * ε) / (1 - ε) := by
            field_simp [h1mε_pos.ne']
            ring
          rw [hlhs]
          push_cast
          dsimp only [δ] at hdiv_le ⊢
          linarith
  have hfinal := hind (Nat.log2 r) (Nat.le_refl _)
  rw [binPrefix_last] at hfinal
  have hcoeff : (2 * (Nat.log2 r : ℝ) + 1) * ε = (2 * (bitLen r : ℝ) - 1) * ε := by
    unfold bitLen; push_cast; ring
  rwa [hcoeff] at hfinal

/-- **Lemma 4.3 (Published `2 * bitLen r * ε` Statement, Repaired Proof):**
Immediate monotonic consequence of `lemma4_3_pow_approx_tight`. -/
theorem lemma4_3_pow_approx {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : Nat} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_ub : 2 * (bitLen r : ℝ) * ε ≤ 1)
    {A B : Matrix ι ι ℝ}
    (hApsd : IsSymmPSD A) (hBpsd : IsSymmPSD B)
    (hAnorm : ∀ v : ι → ℝ, quadForm (A * A) v ≤ quadForm 1 v)
    (hBnorm : ∀ v : ι → ℝ, quadForm (B * B) v ≤ quadForm 1 v)
    (hAB : SpectralApprox ε (1 - A) (1 - B))
    (hBA : SpectralApprox ε (1 - B) (1 - A)) :
    SpectralApprox (2 * (bitLen r : ℝ) * ε) (1 - A ^ r) (1 - B ^ r) := by
  have htight := lemma4_3_pow_approx_tight hr hε0 hε_ub hApsd hBpsd hAnorm hBnorm hAB hBA
  have hBr_psd : ∀ v, 0 ≤ quadForm (1 - B ^ r) v :=
    (contraction_imp_one_sub_and_add_psd (isSymm_pow hBpsd.1 r)
      (contraction_pow hBpsd.1 hBnorm r)).1.2
  refine spectralApprox_mono ?_ hBr_psd htight
  linarith

end Lemma43

/-! ## Section 2: Lemma 4.4 — Constructing the PSD Base Graph `G₀` -/

section Lemma44

/-- Uniform expander degree used by `lemma44Graph` for precision `1 / invEps0`:
`c₀ = (2 ^ 201) ^ (expanderPowExp (4 * invEps0))`. -/
def lemma44ExpDeg (invEps0 : Nat) : Nat :=
  (2 ^ 201) ^ (expanderPowExp (4 * invEps0))

/-- Degree multiplier of `lemma44Graph G invEps0`: `K₀ = (4 * invEps0 + 1) * (2 * c₀)`. -/
def lemma44DegMult (invEps0 : Nat) : Nat :=
  (4 * invEps0 + 1) * (2 * lemma44ExpDeg invEps0)

/-- `lemma44ExpDeg invEps0` is strictly positive for all `invEps0`. -/
theorem lemma44ExpDeg_pos (invEps0 : Nat) : 0 < lemma44ExpDeg invEps0 :=
  Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))

/-- `lemma44DegMult invEps0` is strictly positive for all `invEps0`. -/
theorem lemma44DegMult_pos (invEps0 : Nat) : 0 < lemma44DegMult invEps0 :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide : 0 < 2) (lemma44ExpDeg_pos invEps0))

/-- **Explicit Construction of `G₀` (Lemma 4.4 of MRSV '19):**
Given `G : UndirGraph n` with `HasPosDeg G` and `invEps0 ≥ 1`, sets `t = 4 * invEps0`, takes the
uniform all-size expander family `H₀` from Repaired Theorem 3.3 with `λ ≤ 1 / t`, forms
`Gtilde = G ⓢ_{H₀} G`, and applies `lazyStepGraph t Gtilde` so that `M₀ = (t * Mtilde + I) / (t + 1)`
is PSD and `I - M₀ ≈_{1 / invEps0} I - M^2`. -/
noncomputable def lemma44Graph {n : Nat} (G : UndirGraph n) (invEps0 : Nat)
    (hpos : HasPosDeg G) : UndirGraph n :=
  let H₀ : (d : Nat) → (1 ≤ d) → PortGraph d (lemma44ExpDeg invEps0) :=
    fun d hd => allSizeExpander d hd (expanderPowExp (4 * invEps0))
  let Gtilde := derandProd G G (fun _ => rfl) H₀ hpos
  lazyStepGraph (4 * invEps0) Gtilde

/-- Exact vertex-degree scaling of `lemma44Graph G invEps0`:
`∀ v, (lemma44Graph G invEps0 hpos).deg v = lemma44DegMult invEps0 * G.deg v`. -/
theorem lemma44Graph_deg {n : Nat} (G : UndirGraph n) (invEps0 : Nat)
    (hpos : HasPosDeg G) (v : Fin n) :
    (lemma44Graph G invEps0 hpos).deg v = lemma44DegMult invEps0 * G.deg v := by
  dsimp only [lemma44Graph, lemma44DegMult, lazyStepGraph, derandProd]
  change (4 * invEps0 + 1) * (2 * lemma44ExpDeg invEps0 * G.deg v) =
    (4 * invEps0 + 1) * (2 * lemma44ExpDeg invEps0) * G.deg v
  ring

/-- `lemma44Graph` preserves `HasPosDeg`. -/
theorem lemma44Graph_hasPosDeg {n : Nat} (G : UndirGraph n) (invEps0 : Nat)
    (hpos : HasPosDeg G) : HasPosDeg (lemma44Graph G invEps0 hpos) := fun v => by
  rw [lemma44Graph_deg]
  exact Nat.mul_pos (lemma44DegMult_pos invEps0) (hpos v)

/-- Spectral bound for the uniform all-size expander family at exponent `expanderPowExp invLam`. -/
theorem allSizeExpander_invLam_isSpectral {invLam : Nat} (hinv : 1 ≤ invLam)
    (d : Nat) (hd : 1 ≤ d) :
    IsSpectral (portGraphToLabelled (allSizeExpander d hd (expanderPowExp invLam)))
      ((1 : ℝ) / (invLam : ℝ)) := by
  have hspec := allSizeExpander_isSpectral d hd (expanderPowExp invLam)
  refine isSpectral_mono hspec ?_
  have hcube : ((11 : ℝ) / 16) ^ 3 ≤ (1 : ℝ) / 2 := by norm_num
  have hpow1 : ((11 : ℝ) / 16) ^ (3 * Nat.clog 2 invLam) ≤
      ((1 : ℝ) / 2) ^ Nat.clog 2 invLam := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hcube _
  have hceil : (invLam : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 invLam := by
    exact_mod_cast (pow2Ceil_bounds hinv).1
  have hinv_pos : (0 : ℝ) < (invLam : ℝ) := Nat.cast_pos.mpr hinv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 invLam := by positivity
  have hpow2 : ((1 : ℝ) / 2) ^ Nat.clog 2 invLam ≤ (1 : ℝ) / (invLam : ℝ) := by
    rw [one_div, inv_pow, one_div]
    exact (inv_le_inv₀ h2pos hinv_pos).mpr hceil
  exact hpow1.trans hpow2

/-- **Lemma 4.4 (MRSV '19 — PSD Base Graph `G₀`):**
For every `G : UndirGraph n` with `HasPosDeg G` and every `invEps0 ≥ 1`,
`G₀ = lemma44Graph G invEps0 hpos` satisfies:
1. `normWalkMat G₀` is symmetric PSD (`IsSymmPSD (normWalkMat G₀)`),
2. `HasPosDeg G₀` with exact degree scaling `G₀.deg v = lemma44DegMult invEps0 * G.deg v`,
3. `SpectralApprox (1 / invEps0) (normLap G₀) (1 - (normWalkMat G) ^ 2)`. -/
theorem lemma4_4_psd_base_graph {n : Nat} (G : UndirGraph n) {invEps0 : Nat}
    (hinv0 : 1 ≤ invEps0) (hpos : HasPosDeg G) :
    IsSymmPSD (normWalkMat (lemma44Graph G invEps0 hpos)) ∧
    HasPosDeg (lemma44Graph G invEps0 hpos) ∧
    SpectralApprox ((1 : ℝ) / (invEps0 : ℝ))
      (normLap (lemma44Graph G invEps0 hpos))
      (1 - (normWalkMat G) ^ 2) := by
  let t : Nat := 4 * invEps0
  have ht_ge1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_ge1
  have ht1_pos : (0 : ℝ) < ((t + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  set δ : ℝ := (1 : ℝ) / (t : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have htδ : (t : ℝ) * δ = 1 := mul_one_div_cancel ht_pos.ne'
  let H₀ : (d : Nat) → (1 ≤ d) → PortGraph d (lemma44ExpDeg invEps0) :=
    fun d hd => allSizeExpander d hd (expanderPowExp t)
  let Gtilde := derandProd G G (fun _ => rfl) H₀ hpos
  have hpos_tilde : HasPosDeg Gtilde := fun v => by
    change 0 < 2 * lemma44ExpDeg invEps0 * G.deg v
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (lemma44ExpDeg_pos invEps0)) (hpos v)
  have hH₀ : ∀ (d : Nat) (hd : 1 ≤ d), IsSpectral (portGraphToLabelled (H₀ d hd)) δ :=
    fun d hd => allSizeExpander_invLam_isSpectral ht_ge1 d hd
  have htilde_approx : SpectralApprox δ (normLap Gtilde) (1 - (normWalkMat G) ^ 2) :=
    theorem3_2_derandSquare_spectralApprox (lemma44ExpDeg_pos invEps0) G H₀ hpos hδ0 hH₀
  have hM0_eq : normWalkMat (lemma44Graph G invEps0 hpos) =
      ((t : ℝ) / ((t + 1 : Nat) : ℝ)) • normWalkMat Gtilde +
      ((1 : ℝ) / ((t + 1 : Nat) : ℝ)) • 1 :=
    lazyStepGraph_normWalkMat t hpos_tilde
  have hL0_eq : normLap (lemma44Graph G invEps0 hpos) =
      ((t : ℝ) / ((t + 1 : Nat) : ℝ)) • normLap Gtilde := by
    unfold normLap
    rw [hM0_eq]
    ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    push_cast
    have ht1' : ((t : ℝ) + 1) ≠ 0 := by linarith
    field_simp [ht1']
    ring
  refine ⟨⟨normWalkMat_isSymm _, fun v => ?_⟩, lemma44Graph_hasPosDeg G invEps0 hpos, ?_⟩
  · -- Part 1: `M₀` is PSD
    rw [hM0_eq, quadForm_add, quadForm_smul, quadForm_smul]
    have hupper := (htilde_approx v).2
    have hM2_psd : 0 ≤ quadForm ((normWalkMat G) ^ 2) v :=
      (isSymmPSD_pow_even (normWalkMat_isSymm G) 1).2 v
    unfold normLap at hupper
    rw [quadForm_sub, quadForm_sub] at hupper
    have hMt_lb : -δ * quadForm 1 v ≤ quadForm (normWalkMat Gtilde) v := by nlinarith
    have hnum : 0 ≤ (t : ℝ) * quadForm (normWalkMat Gtilde) v + quadForm 1 v := by
      have h1 : (t : ℝ) * (-δ * quadForm 1 v) ≤ (t : ℝ) * quadForm (normWalkMat Gtilde) v :=
        mul_le_mul_of_nonneg_left hMt_lb ht_pos.le
      have h2 : (t : ℝ) * (-δ * quadForm 1 v) = -quadForm 1 v := by
        calc (t : ℝ) * (-δ * quadForm 1 v)
            = -(((t : ℝ) * δ) * quadForm 1 v) := by ring
          _ = -quadForm 1 v := by rw [htδ, one_mul]
      linarith
    have hdiv : 0 ≤ ((t : ℝ) * quadForm (normWalkMat Gtilde) v + quadForm 1 v) /
        ((t + 1 : Nat) : ℝ) := div_nonneg hnum ht1_pos.le
    calc (0 : ℝ)
        ≤ ((t : ℝ) * quadForm (normWalkMat Gtilde) v + quadForm 1 v) / ((t + 1 : Nat) : ℝ) := hdiv
      _ = (t : ℝ) / ((t + 1 : Nat) : ℝ) * quadForm (normWalkMat Gtilde) v +
          1 / ((t + 1 : Nat) : ℝ) * quadForm 1 v := by ring
  · -- Part 3: `I - M₀ ≈_{1/invEps0} I - M^2`
    intro v
    rw [hL0_eq, quadForm_smul]
    obtain ⟨hlo, hhi⟩ := htilde_approx v
    have hq_nonneg : 0 ≤ quadForm (1 - (normWalkMat G) ^ 2) v :=
      (one_sub_normWalkMat_pow_isSymmPSD hpos 2).2 v
    have hratio : (t : ℝ) / ((t + 1 : Nat) : ℝ) = (1 : ℝ) / (1 + δ) := by
      dsimp only [δ]
      push_cast
      have ht1' : (t : ℝ) + 1 ≠ 0 := by linarith
      field_simp [ht_pos.ne', ht1']
    rw [hratio]
    have h1pδ : 0 < 1 + δ := by linarith
    have hinv_pos : (0 : ℝ) < (invEps0 : ℝ) := Nat.cast_pos.mpr hinv0
    have h2δ_le : 2 * δ ≤ (1 : ℝ) / (invEps0 : ℝ) := by
      dsimp only [δ, t]
      push_cast
      field_simp [hinv_pos.ne']
      linarith
    have hlb_coeff : 1 - (1 : ℝ) / (invEps0 : ℝ) ≤ (1 - δ) / (1 + δ) := by
      have hstep : 1 - 2 * δ ≤ (1 - δ) / (1 + δ) := by
        rw [le_div_iff₀ h1pδ]
        nlinarith
      linarith
    constructor
    · calc (1 - (1 : ℝ) / (invEps0 : ℝ)) * quadForm (1 - (normWalkMat G) ^ 2) v
          ≤ ((1 - δ) / (1 + δ)) * quadForm (1 - (normWalkMat G) ^ 2) v :=
              mul_le_mul_of_nonneg_right hlb_coeff hq_nonneg
        _ = (1 : ℝ) / (1 + δ) * ((1 - δ) * quadForm (1 - (normWalkMat G) ^ 2) v) := by ring
        _ ≤ (1 : ℝ) / (1 + δ) * quadForm (normLap Gtilde) v :=
              mul_le_mul_of_nonneg_left hlo (by positivity)
    · calc (1 : ℝ) / (1 + δ) * quadForm (normLap Gtilde) v
          ≤ (1 : ℝ) / (1 + δ) * ((1 + δ) * quadForm (1 - (normWalkMat G) ^ 2) v) :=
              mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = quadForm (1 - (normWalkMat G) ^ 2) v := by field_simp [h1pδ.ne']
        _ ≤ (1 + (1 : ℝ) / (invEps0 : ℝ)) * quadForm (1 - (normWalkMat G) ^ 2) v := by
              nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hinv_pos.le]

end Lemma44

/-! ## Section 3: Repaired Algorithm 4.1 & Repaired Lemma 4.5 (`[MRSV19-E3]`) -/

section Algorithm41

/-- A graph `graph : UndirGraph n` together with an exact positive uniform degree multiplier
`mult` relative to a base graph `base : UndirGraph n`. -/
structure ScaledGraph {n : Nat} (base : UndirGraph n) where
  -- Underlying undirected multigraph on `Fin n`.
  graph : UndirGraph n
  -- Uniform positive degree multiplier relative to `base`.
  mult : Nat
  -- Positivity proof for `mult`.
  mult_pos : 0 < mult
  -- Exact vertex-wise degree scaling `graph.deg v = mult * base.deg v`.
  deg_eq : ∀ v : Fin n, graph.deg v = mult * base.deg v

/-- `ScaledGraph.graph` inherits `HasPosDeg` from `base`. -/
theorem ScaledGraph.hasPosDeg {n : Nat} {base : UndirGraph n} (hpos : HasPosDeg base)
    (S : ScaledGraph base) : HasPosDeg S.graph := fun v => by
  rw [S.deg_eq v]
  exact Nat.mul_pos S.mult_pos (hpos v)

/-- Uniform expander degree used in the Algorithm 4.1 squaring/plus-one loop for parameters
`(z, invEps)` (`invMu = 32 * z * invEps`). -/
def alg41ExpDeg (z invEps : Nat) : Nat :=
  (2 ^ 201) ^ (expanderPowExp (32 * z * invEps))

/-- `alg41ExpDeg z invEps` is strictly positive. -/
theorem alg41ExpDeg_pos (z invEps : Nat) : 0 < alg41ExpDeg z invEps :=
  Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))

/-- One iteration of Algorithm 4.1 on a `ScaledGraph G₀`: always squares via `derandProd`, and
when `bit = true` performs an additional plus-one step via `derandProdProp` against `G₀`. -/
noncomputable def alg41Step {n c : Nat} (hc : 0 < c) {G₀ : UndirGraph n} (hpos0 : HasPosDeg G₀)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (S : ScaledGraph G₀) (bit : Bool) :
    ScaledGraph G₀ :=
  let hposS : HasPosDeg S.graph := S.hasPosDeg hpos0
  let Gds : UndirGraph n := derandProd S.graph S.graph (fun _ => rfl) H hposS
  have hdeg_ds : ∀ v : Fin n, Gds.deg v = (2 * c * S.mult) * G₀.deg v := fun v => by
    change 2 * c * S.graph.deg v = (2 * c * S.mult) * G₀.deg v
    rw [S.deg_eq v, ← Nat.mul_assoc]
  have hmult_ds : 0 < 2 * c * S.mult :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hc) S.mult_pos
  if bit then
    have hpos_ds : HasPosDeg Gds := fun v => by
      rw [hdeg_ds v]; exact Nat.mul_pos hmult_ds (hpos0 v)
    let Gnext : UndirGraph n := derandProdProp Gds G₀ hdeg_ds H hpos_ds
    { graph := Gnext
      mult := 2 * c * (2 * c * S.mult)
      mult_pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hc) hmult_ds
      deg_eq := fun v => by
        change 2 * c * Gds.deg v = 2 * c * (2 * c * S.mult) * G₀.deg v
        rw [hdeg_ds v, ← Nat.mul_assoc] }
  else
    { graph := Gds
      mult := 2 * c * S.mult
      mult_pos := hmult_ds
      deg_eq := hdeg_ds }

/-- Recursive Algorithm 4.1 loop producing `G_i` (`ScaledGraph G₀`) for `i = 0, ..., z - 1`. -/
noncomputable def alg41Iter {n c : Nat} (hc : 0 < c) {G₀ : UndirGraph n} (hpos0 : HasPosDeg G₀)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (r : Nat) : Nat → ScaledGraph G₀
  | 0 =>
      { graph := G₀
        mult := 1
        mult_pos := Nat.one_pos
        deg_eq := fun _ => (Nat.one_mul _).symm }
  | i + 1 =>
      alg41Step hc hpos0 H (alg41Iter hc hpos0 H r i) (decide (binPrefix r (i + 1) % 2 = 1))

/-- Standalone spectral approximation invariant for `alg41Iter` polymorphic over any uniform
expander degree `c > 0` (keeps `2 ^ 201` completely abstract during `whnf`). -/
theorem alg41Iter_spectralApprox {n c : Nat} (hc : 0 < c) {G₀ : UndirGraph n}
    (hpos0 : HasPosDeg G₀) (hM0_psd : IsSymmPSD (normWalkMat G₀))
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c)
    {r : Nat} (hr2 : 2 ≤ r) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hH : ∀ (d : Nat) (hd : 1 ≤ d), IsSpectral (portGraphToLabelled (H d hd)) μ)
    (hμ_ub : μ ≤ (1 : ℝ) / 32)
    (h4μz : 4 * μ * (Nat.log2 r : ℝ) ≤ (1 : ℝ) / 8) :
    ∀ i : Nat, i ≤ Nat.log2 r - 1 →
      SpectralApprox (4 * μ * (i : ℝ))
        (normLap (alg41Iter hc hpos0 H r i).graph)
        (1 - (normWalkMat G₀) ^ (binPrefix r i)) := by
  have hM0_norm : ∀ v, quadForm (normWalkMat G₀ * normWalkMat G₀) v ≤ quadForm 1 v :=
    normWalkMat_contraction hpos0
  intro i
  induction i with
  | zero =>
      intro _
      rw [binPrefix_zero (by omega), pow_one]
      simp only [Nat.cast_zero, mul_zero, alg41Iter]
      exact spectralApprox_refl _
  | succ i ih =>
      intro hi_le
      have hi_lt : i < Nat.log2 r := by omega
      have hih := ih (by omega)
      set S := alg41Iter hc hpos0 H r i
      set a := binPrefix r i
      have h4μi_ub : 4 * μ * (i : ℝ) ≤ (1 : ℝ) / 8 := by
        have hi_le_z : (i : ℝ) ≤ (Nat.log2 r : ℝ) := by exact_mod_cast hi_lt.le
        nlinarith
      have h4μi_nonneg : 0 ≤ 4 * μ * (i : ℝ) := by positivity
      have hposS : HasPosDeg S.graph := S.hasPosDeg hpos0
      let Gds := derandProd S.graph S.graph (fun _ => rfl) H hposS
      have hdeg_ds : ∀ v : Fin n, Gds.deg v = (2 * c * S.mult) * G₀.deg v := fun v => by
        change 2 * c * S.graph.deg v = (2 * c * S.mult) * G₀.deg v
        rw [S.deg_eq v, ← Nat.mul_assoc]
      have hmult_ds : 0 < 2 * c * S.mult :=
        Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hc) S.mult_pos
      have hpos_ds : HasPosDeg Gds := fun v => by
        rw [hdeg_ds v]; exact Nat.mul_pos hmult_ds (hpos0 v)
      have hds_1 : SpectralApprox μ (normLap Gds) (1 - (normWalkMat S.graph) ^ 2) :=
        theorem3_2_derandSquare_spectralApprox hc S.graph H hposS hμ0 hH
      have hds_2 : SpectralApprox (4 * μ * (i : ℝ))
          (1 - (normWalkMat S.graph) ^ 2) (1 - (normWalkMat G₀) ^ (2 * a)) := by
        have h := lemma4_1_sq_approx_of_contraction h4μi_nonneg
          (normWalkMat_isSymm S.graph)
          (isSymmPSD_pow_of_isSymmPSD hM0_psd a)
          (normWalkMat_contraction hposS)
          (contraction_pow hM0_psd.1 hM0_norm a)
          hih
        have hpow : ((normWalkMat G₀) ^ a) ^ 2 = (normWalkMat G₀) ^ (2 * a) := by
          rw [← pow_mul, Nat.mul_comm]
        rwa [hpow] at h
      have hGds_psd : ∀ v, 0 ≤ quadForm (normLap Gds) v := (normLap_isSymmPSD hpos_ds).2
      have hM02a_psd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G₀) ^ (2 * a)) v :=
        (one_sub_normWalkMat_pow_isSymmPSD hpos0 (2 * a)).2
      have hds_tot := prop2_2_trans hμ0 h4μi_nonneg hGds_psd hM02a_psd hds_1 hds_2
      set η : ℝ := μ + 4 * μ * (i : ℝ) + μ * (4 * μ * (i : ℝ))
      have hη0 : 0 ≤ η := by positivity
      have hrec := binPrefix_succ hi_lt
      change SpectralApprox (4 * μ * ((i + 1 : Nat) : ℝ))
        (normLap (alg41Step hc hpos0 H S (decide (binPrefix r (i + 1) % 2 = 1))).graph)
        (1 - (normWalkMat G₀) ^ (binPrefix r (i + 1)))
      have hmod : binPrefix r (i + 1) % 2 = 0 ∨ binPrefix r (i + 1) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hdec : decide (binPrefix r (i + 1) % 2 = 1) = false := by simp [h0]
        rw [hdec, hrec, h0, Nat.add_zero]
        dsimp only [alg41Step]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine spectralApprox_mono ?_ hM02a_psd hds_tot
        push_cast
        nlinarith
      · have hdec : decide (binPrefix r (i + 1) % 2 = 1) = true := by simp [h1]
        rw [hdec, hrec, h1]
        dsimp only [alg41Step]
        simp only [↓reduceIte]
        have hstep1 := theorem3_2_derandProdProp_spectralApprox hc hmult_ds Gds G₀ hdeg_ds H
          hpos_ds hμ0 hH
        have hstep2 : SpectralApprox η
            (1 - ((2 : ℝ)⁻¹) • (normWalkMat Gds * normWalkMat G₀ +
              normWalkMat G₀ * normWalkMat Gds))
            (1 - (normWalkMat G₀) ^ (2 * a + 1)) :=
          lemma4_2_pow_even_step hη0 (normWalkMat_isSymm Gds) hM0_psd.1 hM0_norm a hds_tot
        have hM02a1_psd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G₀) ^ (2 * a + 1)) v :=
          (one_sub_normWalkMat_pow_isSymmPSD hpos0 (2 * a + 1)).2
        have hpos_next : HasPosDeg (derandProdProp Gds G₀ hdeg_ds H hpos_ds) := fun v => by
          change 0 < 2 * c * Gds.deg v
          exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hc) (hpos_ds v)
        have hnext_psd : ∀ v, 0 ≤ quadForm (normLap (derandProdProp Gds G₀ hdeg_ds H hpos_ds)) v :=
          (normLap_isSymmPSD hpos_next).2
        have hchain := prop2_2_trans hμ0 hη0 hnext_psd hM02a1_psd hstep1 hstep2
        refine spectralApprox_mono ?_ hM02a1_psd hchain
        push_cast
        dsimp only [η]
        nlinarith

/-- Upper bound on the degree multiplier after `i` iterations of `alg41Iter`:
`mult ≤ (2 * c) ^ (2 * i)`. -/
theorem alg41Iter_mult_le {n c : Nat} (hc : 0 < c) {G₀ : UndirGraph n} (hpos0 : HasPosDeg G₀)
    (H : (d : Nat) → (1 ≤ d) → PortGraph d c) (r : Nat) :
    ∀ i : Nat, (alg41Iter hc hpos0 H r i).mult ≤ (2 * c) ^ (2 * i)
  | 0 => by simp [alg41Iter]
  | i + 1 => by
      have ih := alg41Iter_mult_le hc hpos0 H r i
      have h2c : 1 ≤ 2 * c := by omega
      dsimp only [alg41Iter, alg41Step]
      split_ifs
      · calc 2 * c * (2 * c * (alg41Iter hc hpos0 H r i).mult)
            ≤ 2 * c * (2 * c * (2 * c) ^ (2 * i)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
          _ = (2 * c) ^ (2 * (i + 1)) := by
                have h : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
                rw [h, Nat.pow_succ', Nat.pow_succ']
      · calc 2 * c * (alg41Iter hc hpos0 H r i).mult
            ≤ 2 * c * (2 * c * (alg41Iter hc hpos0 H r i).mult) := by
                have h1 : (alg41Iter hc hpos0 H r i).mult ≤ 2 * c * (alg41Iter hc hpos0 H r i).mult :=
                  Nat.le_mul_of_pos_left _ (by omega)
                exact Nat.mul_le_mul_left _ h1
          _ ≤ 2 * c * (2 * c * (2 * c) ^ (2 * i)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
          _ = (2 * c) ^ (2 * (i + 1)) := by
                have h : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
                rw [h, Nat.pow_succ', Nat.pow_succ']

/-- **Repaired Algorithm 4.1 (`[MRSV19-E3]` — Explicit `r ∈ {0, 1}` Guard):**
Given `G : UndirGraph n` with `HasPosDeg G`, step count `r : Nat`, and inverse precision
`invEps : Nat` (`1 ≤ invEps`), returns a `ScaledGraph G` whose normalized Laplacian
`1 / invEps`-spectrally approximates `1 - M^r`.
- For `r = 0`, returns `selfLoopGraph G` (`mult = 1`, exact error `0`).
- For `r = 1`, returns `G` (`mult = 1`, exact error `0`, avoiding the published `z = 0` div-by-zero).
- For `r ≥ 2`, sets `z = Nat.log2 r ≥ 1`, builds `G₀` at precision `1 / (16 * z * invEps)`, runs
  `z - 1` iterations of `alg41Iter` with expander `H` of `λ ≤ 1 / (32 * z * invEps)`, and applies
  one final plus-one step against `G` if `r % 2 = 1`. -/
noncomputable def alg41ScaledGraph {n : Nat} (G : UndirGraph n) (r invEps : Nat)
    (hpos : HasPosDeg G) : ScaledGraph G :=
  if _hr0 : r = 0 then
    { graph := selfLoopGraph G
      mult := 1
      mult_pos := Nat.one_pos
      deg_eq := fun v => (Nat.one_mul _).symm }
  else if _hr1 : r = 1 then
    { graph := G
      mult := 1
      mult_pos := Nat.one_pos
      deg_eq := fun v => (Nat.one_mul _).symm }
  else
    let z := Nat.log2 r
    let c := alg41ExpDeg z invEps
    let hc : 0 < c := alg41ExpDeg_pos z invEps
    let H : (d : Nat) → (1 ≤ d) → PortGraph d c :=
      fun d hd => allSizeExpander d hd (expanderPowExp (32 * z * invEps))
    let G₀ := lemma44Graph G (16 * z * invEps) hpos
    let hpos0 : HasPosDeg G₀ := lemma44Graph_hasPosDeg G (16 * z * invEps) hpos
    let K₀ := lemma44DegMult (16 * z * invEps)
    let hK₀_pos : 0 < K₀ := lemma44DegMult_pos (16 * z * invEps)
    let Sprev := alg41Iter hc hpos0 H r (z - 1)
    have hdeg_prev : ∀ v : Fin n, Sprev.graph.deg v = (Sprev.mult * K₀) * G.deg v := fun v => by
      rw [Sprev.deg_eq v, lemma44Graph_deg, ← Nat.mul_assoc]
    have hmult_prev : 0 < Sprev.mult * K₀ := Nat.mul_pos Sprev.mult_pos hK₀_pos
    if r % 2 = 0 then
      { graph := Sprev.graph
        mult := Sprev.mult * K₀
        mult_pos := hmult_prev
        deg_eq := hdeg_prev }
    else
      have hpos_prev : HasPosDeg Sprev.graph := fun v => by
        rw [hdeg_prev v]; exact Nat.mul_pos hmult_prev (hpos v)
      let Gz := derandProdProp Sprev.graph G hdeg_prev H hpos_prev
      { graph := Gz
        mult := 2 * c * (Sprev.mult * K₀)
        mult_pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hc) hmult_prev
        deg_eq := fun v => by
          change 2 * c * Sprev.graph.deg v = 2 * c * (Sprev.mult * K₀) * G.deg v
          rw [hdeg_prev v, ← Nat.mul_assoc] }

/-- Output graph `G_z` of Repaired Algorithm 4.1. -/
noncomputable def alg41Graph {n : Nat} (G : UndirGraph n) (r invEps : Nat)
    (hpos : HasPosDeg G) : UndirGraph n :=
  (alg41ScaledGraph G r invEps hpos).graph

/-- Uniform degree multiplier `K` of Repaired Algorithm 4.1 (`∀ v, G_z.deg v = K * G.deg v`). -/
noncomputable def alg41Mult {n : Nat} (G : UndirGraph n) (r invEps : Nat)
    (hpos : HasPosDeg G) : Nat :=
  (alg41ScaledGraph G r invEps hpos).mult

/-- Upper bound on the degree multiplier `alg41Mult` of Repaired Algorithm 4.1:
for `r ≥ 2`, `alg41Mult ≤ lemma44DegMult (16 * z * invEps) * (2 * alg41ExpDeg z invEps) ^ (2 * z)`. -/
theorem alg41Mult_le {n : Nat} (G : UndirGraph n) {r invEps : Nat} (hr : 2 ≤ r)
    (hpos : HasPosDeg G) :
    alg41Mult G r invEps hpos ≤
      lemma44DegMult (16 * Nat.log2 r * invEps) *
        (2 * alg41ExpDeg (Nat.log2 r) invEps) ^ (2 * Nat.log2 r) := by
  have hr0 : r ≠ 0 := by omega
  have hr1 : r ≠ 1 := by omega
  unfold alg41Mult alg41ScaledGraph
  simp only [hr0, hr1, ↓reduceDIte]
  set z := Nat.log2 r
  have hz : 1 ≤ z := by
    have h := bitLen_div_two hr
    unfold bitLen at h; omega
  set c := alg41ExpDeg z invEps
  have hc : 0 < c := alg41ExpDeg_pos z invEps
  have h2c : 1 ≤ 2 * c := by omega
  set K₀ := lemma44DegMult (16 * z * invEps)
  have hiter := alg41Iter_mult_le hc (lemma44Graph_hasPosDeg G (16 * z * invEps) hpos)
    (fun d hd => allSizeExpander d hd (expanderPowExp (32 * z * invEps))) r (z - 1)
  have hpow_le1 : (2 * c) ^ (2 * (z - 1)) ≤ (2 * c) ^ (2 * z) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_le2 : 2 * c * (2 * c) ^ (2 * (z - 1)) ≤ (2 * c) ^ (2 * z) := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  split_ifs
  · dsimp only
    calc (alg41Iter hc _ _ r (z - 1)).mult * K₀
        = K₀ * (alg41Iter hc _ _ r (z - 1)).mult := Nat.mul_comm _ _
      _ ≤ K₀ * (2 * c) ^ (2 * (z - 1)) := Nat.mul_le_mul_left _ hiter
      _ ≤ K₀ * (2 * c) ^ (2 * z) := Nat.mul_le_mul_left _ hpow_le1
  · dsimp only
    calc 2 * c * ((alg41Iter hc _ _ r (z - 1)).mult * K₀)
        = K₀ * (2 * c * (alg41Iter hc _ _ r (z - 1)).mult) := by ring
      _ ≤ K₀ * (2 * c * (2 * c) ^ (2 * (z - 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hiter)
      _ ≤ K₀ * (2 * c) ^ (2 * z) := Nat.mul_le_mul_left _ hpow_le2

/-- **`[MRSV19-E3]` Negative Control Witness:**
The published Lemma 4.5 midpoint inequality `ε / 8 + ε / 4 + ε ^ 2 / 32 ≤ ε / 3` is FALSE for every
`ε > 0` (since `1 / 8 + 1 / 4 = 3 / 8 > 1 / 3`), while our repaired midpoint is `(13 / 32) * ε`
and the final odd-`r` bound is `(461 / 1024) * ε < ε`. -/
theorem mrsv19_e3_published_third_bound_false {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 3 < ε / 8 + ε / 4 + ε ^ 2 / 32 ∧
    ε / 8 + ε / 4 + ε ^ 2 / 32 ≤ (13 : ℝ) / 32 * ε ∧
    ε / 32 + (13 : ℝ) / 32 * ε + (ε / 32) * ((13 : ℝ) / 32 * ε) ≤ (461 : ℝ) / 1024 * ε ∧
    (461 : ℝ) / 1024 * ε < ε := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Repaired Lemma 4.5 (MRSV '19, `[MRSV19-E3]` — Spectral Approximation of Algorithm 4.1):**
For every `G : UndirGraph n` with `HasPosDeg G`, EVERY `r : Nat` (including `r = 0` and `r = 1`),
and every `invEps ≥ 1`, letting `ε := 1 / (invEps : ℝ) ∈ (0, 1]`, the output graph
`G_z = alg41Graph G r invEps hpos` satisfies
`SpectralApprox ((461 / 1024) * ε) (normLap G_z) (1 - (normWalkMat G) ^ r)`
(and hence `SpectralApprox ε (normLap G_z) (1 - (normWalkMat G) ^ r)`). -/
theorem lemma4_5_alg41_spectralApprox_tight {n : Nat} (G : UndirGraph n) (r : Nat)
    {invEps : Nat} (hinv : 1 ≤ invEps) (hpos : HasPosDeg G) :
    SpectralApprox ((461 : ℝ) / 1024 * ((1 : ℝ) / (invEps : ℝ)))
      (normLap (alg41Graph G r invEps hpos))
      (1 - (normWalkMat G) ^ r) := by
  set ε : ℝ := (1 : ℝ) / (invEps : ℝ)
  have hinv_pos : (0 : ℝ) < (invEps : ℝ) := Nat.cast_pos.mpr hinv
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one hinv_pos]
    exact_mod_cast hinv
  have h461_nonneg : 0 ≤ (461 : ℝ) / 1024 * ε := by positivity
  have hMr_psd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G) ^ r) v :=
    (one_sub_normWalkMat_pow_isSymmPSD hpos r).2
  by_cases hr0 : r = 0
  · subst hr0
    have hGz : alg41Graph G 0 invEps hpos = selfLoopGraph G := by
      unfold alg41Graph alg41ScaledGraph; simp
    rw [hGz]
    have hL : normLap (selfLoopGraph G) = 1 - (normWalkMat G) ^ 0 := by
      unfold normLap; rw [selfLoopGraph_normWalkMat hpos, pow_zero]
    rw [hL]
    exact spectralApprox_mono h461_nonneg hMr_psd (spectralApprox_refl _)
  · by_cases hr1 : r = 1
    · subst hr1
      have hGz : alg41Graph G 1 invEps hpos = G := by
        unfold alg41Graph alg41ScaledGraph; simp
      rw [hGz]
      have hL : normLap G = 1 - (normWalkMat G) ^ 1 := by
        unfold normLap; rw [pow_one]
      rw [hL]
      exact spectralApprox_mono h461_nonneg hMr_psd (spectralApprox_refl _)
    · -- Main case: `r ≥ 2`
      have hr2 : 2 ≤ r := by omega
      set z : Nat := Nat.log2 r
      have hz_ge1 : 1 ≤ z := by
        have h := bitLen_div_two hr2
        unfold bitLen at h; omega
      have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz_ge1
      let c : Nat := alg41ExpDeg z invEps
      have hc : 0 < c := alg41ExpDeg_pos z invEps
      let H : (d : Nat) → (1 ≤ d) → PortGraph d c :=
        fun d hd => allSizeExpander d hd (expanderPowExp (32 * z * invEps))
      set μ : ℝ := ε / (32 * (z : ℝ))
      have hμ0 : 0 ≤ μ := by positivity
      have hμ_eq : μ = (1 : ℝ) / ((32 * z * invEps : Nat) : ℝ) := by
        dsimp only [μ, ε]; push_cast; field_simp [hz_pos.ne', hinv_pos.ne']
      have hH : ∀ (d : Nat) (hd : 1 ≤ d), IsSpectral (portGraphToLabelled (H d hd)) μ := by
        intro d hd
        rw [hμ_eq]
        exact allSizeExpander_invLam_isSpectral (by nlinarith) d hd
      let G₀ : UndirGraph n := lemma44Graph G (16 * z * invEps) hpos
      have hinv0_ge1 : 1 ≤ 16 * z * invEps := by nlinarith
      obtain ⟨hM0_psd, hpos0, hG0_approx⟩ := lemma4_4_psd_base_graph G hinv0_ge1 hpos
      have hM0_norm : ∀ v, quadForm (normWalkMat G₀ * normWalkMat G₀) v ≤ quadForm 1 v :=
        normWalkMat_contraction hpos0
      have hμ_ub : μ ≤ (1 : ℝ) / 32 := by
        dsimp only [μ]
        rw [div_le_iff₀ (by positivity)]
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
        nlinarith
      have h4μz : 4 * μ * (Nat.log2 r : ℝ) ≤ (1 : ℝ) / 8 := by
        have hz_ne : (Nat.log2 r : ℝ) ≠ 0 := hz_pos.ne'
        dsimp only [μ, z]
        have h1 : 4 * (ε / (32 * (Nat.log2 r : ℝ))) * (Nat.log2 r : ℝ) = ε / 8 := by
          field_simp [hz_ne]; ring
        rw [h1]
        linarith
      -- Step 1: Loop invariant via standalone `alg41Iter_spectralApprox`
      have hloop := alg41Iter_spectralApprox hc hpos0 hM0_psd H hr2 hμ0 hH hμ_ub h4μz
      -- Instantiate loop at `i = z - 1`: `I - M_{z-1} ≈_{ε/8} I - M₀^{r/2}`
      let Sprev := alg41Iter hc hpos0 H r (z - 1)
      have hSprev_M0 : SpectralApprox (ε / 8)
          (normLap Sprev.graph) (1 - (normWalkMat G₀) ^ (r / 2)) := by
        have h := hloop (z - 1) (Nat.le_refl _)
        rw [binPrefix_pred_last hr2] at h
        have hM0r2_psd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G₀) ^ (r / 2)) v :=
          (one_sub_normWalkMat_pow_isSymmPSD hpos0 (r / 2)).2
        refine spectralApprox_mono ?_ hM0r2_psd h
        have hzm1 : ((z - 1 : Nat) : ℝ) ≤ (z : ℝ) := by exact_mod_cast Nat.sub_le z 1
        dsimp only [μ]
        have h1 : 4 * (ε / (32 * (z : ℝ))) * ((z - 1 : Nat) : ℝ) =
            (ε / 8) * (((z - 1 : Nat) : ℝ) / (z : ℝ)) := by
          field_simp [hz_pos.ne']; ring
        rw [h1]
        have hdiv1 : ((z - 1 : Nat) : ℝ) / (z : ℝ) ≤ 1 := (div_le_one hz_pos).mpr hzm1
        nlinarith
      -- Step 2: Apply Repaired Lemma 4.3 to `(M₀, M^2)` at exponent `r / 2` with `ε' = ε / (8 * z)`
      have hε16_eq : (1 : ℝ) / ((16 * z * invEps : Nat) : ℝ) = ε / (16 * (z : ℝ)) := by
        dsimp only [ε]; push_cast; field_simp [hz_pos.ne', hinv_pos.ne']
      rw [hε16_eq] at hG0_approx
      have hM2_psd : IsSymmPSD ((normWalkMat G) ^ 2) := isSymmPSD_pow_even (normWalkMat_isSymm G) 1
      have hM2_norm : ∀ v, quadForm ((normWalkMat G) ^ 2 * (normWalkMat G) ^ 2) v ≤ quadForm 1 v :=
        contraction_pow (normWalkMat_isSymm G) (normWalkMat_contraction hpos) 2
      have h1mM2_psd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G) ^ 2) v :=
        (one_sub_normWalkMat_pow_isSymmPSD hpos 2).2
      have h1mM0_psd : ∀ v, 0 ≤ quadForm (1 - normWalkMat G₀) v := (normLap_isSymmPSD hpos0).2
      have hε16_lt1 : ε / (16 * (z : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
        nlinarith
      have hG0_fwd : SpectralApprox (ε / (8 * (z : ℝ))) (1 - normWalkMat G₀)
          (1 - (normWalkMat G) ^ 2) :=
        spectralApprox_mono (by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith) h1mM2_psd hG0_approx
      have hG0_rev : SpectralApprox (ε / (8 * (z : ℝ))) (1 - (normWalkMat G) ^ 2)
          (1 - normWalkMat G₀) := by
        have hsym := prop2_2_symm (by positivity) hε16_lt1 h1mM2_psd hG0_approx
        refine spectralApprox_mono ?_ h1mM0_psd hsym
        have hden : 0 < 1 - ε / (16 * (z : ℝ)) := by linarith
        rw [div_le_iff₀ hden]
        have h1 : (1 : ℝ) / 2 ≤ 1 - ε / (16 * (z : ℝ)) := by
          have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
          have h2 : ε / (16 * (z : ℝ)) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          linarith
        calc ε / (16 * (z : ℝ))
            = (ε / (8 * (z : ℝ))) * ((1 : ℝ) / 2) := by ring
          _ ≤ (ε / (8 * (z : ℝ))) * (1 - ε / (16 * (z : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      have hM0_M2_pow : SpectralApprox (ε / 4)
          (1 - (normWalkMat G₀) ^ (r / 2))
          (1 - (normWalkMat G) ^ (2 * (r / 2))) := by
        have hr2_ge1 : 1 ≤ r / 2 := by omega
        have hbl : bitLen (r / 2) = z := bitLen_div_two hr2
        have hbound : 2 * (bitLen (r / 2) : ℝ) * (ε / (8 * (z : ℝ))) ≤ 1 := by
          rw [hbl]
          have heq : 2 * (z : ℝ) * (ε / (8 * (z : ℝ))) = ε / 4 := by
            field_simp [hz_pos.ne']; ring
          rw [heq]
          linarith
        have h43 := lemma4_3_pow_approx hr2_ge1 (by positivity) hbound hM0_psd hM2_psd
          hM0_norm hM2_norm hG0_fwd hG0_rev
        rw [hbl] at h43
        have heq : 2 * (z : ℝ) * (ε / (8 * (z : ℝ))) = ε / 4 := by
          field_simp [hz_pos.ne']; ring
        have hpow : ((normWalkMat G) ^ 2) ^ (r / 2) = (normWalkMat G) ^ (2 * (r / 2)) :=
          (pow_mul (normWalkMat G) 2 (r / 2)).symm
        rwa [heq, hpow] at h43
      -- Step 3: Exact `[MRSV19-E3]` midpoint `(13 / 32) * ε` via Prop 2.2 Part 2
      have hSprev_psd : ∀ v, 0 ≤ quadForm (normLap Sprev.graph) v :=
        (normLap_isSymmPSD (Sprev.hasPosDeg hpos0)).2
      have hM2r2_psd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G) ^ (2 * (r / 2))) v :=
        (one_sub_normWalkMat_pow_isSymmPSD hpos (2 * (r / 2))).2
      have hmid_approx : SpectralApprox ((13 : ℝ) / 32 * ε)
          (normLap Sprev.graph) (1 - (normWalkMat G) ^ (2 * (r / 2))) := by
        have hchain := prop2_2_trans (by positivity) (by positivity) hSprev_psd hM2r2_psd
          hSprev_M0 hM0_M2_pow
        refine spectralApprox_mono ?_ hM2r2_psd hchain
        nlinarith
      -- Step 4: Final even / odd parity step
      unfold alg41Graph alg41ScaledGraph
      simp only [hr0, hr1, ↓reduceDIte]
      by_cases hpar : r % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have hr_even : 2 * (r / 2) = r := by omega
        rw [hr_even] at hmid_approx
        refine spectralApprox_mono ?_ hMr_psd hmid_approx
        linarith
      · simp only [hpar, ↓reduceIte]
        have hr_odd : 2 * (r / 2) + 1 = r := by omega
        let K₀ := lemma44DegMult (16 * z * invEps)
        have hK₀_pos : 0 < K₀ := lemma44DegMult_pos (16 * z * invEps)
        have hdeg_prev : ∀ v : Fin n, Sprev.graph.deg v = (Sprev.mult * K₀) * G.deg v := fun v => by
          rw [Sprev.deg_eq v, lemma44Graph_deg, ← Nat.mul_assoc]
        have hmult_prev : 0 < Sprev.mult * K₀ := Nat.mul_pos Sprev.mult_pos hK₀_pos
        have hpos_prev : HasPosDeg Sprev.graph := fun v => by
          rw [hdeg_prev v]; exact Nat.mul_pos hmult_prev (hpos v)
        have hfinal1 := theorem3_2_derandProdProp_spectralApprox hc hmult_prev Sprev.graph G
          hdeg_prev H hpos_prev hμ0 hH
        have hfinal2 : SpectralApprox ((13 : ℝ) / 32 * ε)
            (1 - ((2 : ℝ)⁻¹) • (normWalkMat Sprev.graph * normWalkMat G +
              normWalkMat G * normWalkMat Sprev.graph))
            (1 - (normWalkMat G) ^ r) := by
          rw [← hr_odd]
          exact lemma4_2_pow_even_step (by positivity) (normWalkMat_isSymm Sprev.graph)
            (normWalkMat_isSymm G) (normWalkMat_contraction hpos) (r / 2) hmid_approx
        have hpos_fin : HasPosDeg (derandProdProp Sprev.graph G hdeg_prev H hpos_prev) := fun v => by
          change 0 < 2 * c * Sprev.graph.deg v
          exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hc) (hpos_prev v)
        have hfin_psd : ∀ v, 0 ≤ quadForm (normLap (derandProdProp Sprev.graph G hdeg_prev H hpos_prev)) v :=
          (normLap_isSymmPSD hpos_fin).2
        have hchain := prop2_2_trans hμ0 (by positivity) hfin_psd hMr_psd hfinal1 hfinal2
        refine spectralApprox_mono ?_ hMr_psd hchain
        have hμ_le : μ ≤ ε / 32 := by
          dsimp only [μ]
          have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h13 : (13 : ℝ) / 32 * ε ≤ 13 / 32 := by nlinarith
        nlinarith

/-- **Repaired Lemma 4.5 (`ε`-Form):**
For every `G` with `HasPosDeg G`, every `r : Nat`, and every `invEps ≥ 1`,
`normLap (alg41Graph G r invEps hpos)` is a `(1 / invEps)`-spectral approximation to `1 - M^r`. -/
theorem lemma4_5_alg41_spectralApprox {n : Nat} (G : UndirGraph n) (r : Nat)
    {invEps : Nat} (hinv : 1 ≤ invEps) (hpos : HasPosDeg G) :
    SpectralApprox ((1 : ℝ) / (invEps : ℝ))
      (normLap (alg41Graph G r invEps hpos))
      (1 - (normWalkMat G) ^ r) := by
  have htight := lemma4_5_alg41_spectralApprox_tight G r hinv hpos
  have hMr_psd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G) ^ r) v :=
    (one_sub_normWalkMat_pow_isSymmPSD hpos r).2
  refine spectralApprox_mono ?_ hMr_psd htight
  have hpos_eps : (0 : ℝ) < (1 : ℝ) / (invEps : ℝ) := by
    have : (0 : ℝ) < (invEps : ℝ) := Nat.cast_pos.mpr hinv
    positivity
  linarith

end Algorithm41

/-! ## Section 4: Exact Space Bit-Budget & Clocked `Type 0` `SpaceMachine` (`Lemma 4.6`, `Theorem 1.4`) -/

section SpaceMachineAndBitBudget

/-- Total number of directed darts `∑ v, G.deg v` in an irregular multigraph `G : UndirGraph n`. -/
def totalDarts {n : Nat} (G : UndirGraph n) : Nat :=
  ∑ v : Fin n, G.deg v

/-- If `∀ v, Gtilde.deg v = K * G.deg v`, then `totalDarts Gtilde = K * totalDarts G`. -/
theorem totalDarts_scaled {n : Nat} {G Gtilde : UndirGraph n} {K : Nat}
    (hdeg : ∀ v : Fin n, Gtilde.deg v = K * G.deg v) :
    totalDarts Gtilde = K * totalDarts G := by
  unfold totalDarts
  simp_rw [hdeg, ← Finset.mul_sum]

/-- `Fintype.card (Dart G) = totalDarts G`. -/
theorem card_dart_eq_totalDarts {n : Nat} (G : UndirGraph n) :
    Fintype.card (Dart G) = totalDarts G := by
  unfold Dart totalDarts
  simp [Fintype.card_sigma]

/-- Canonical dart enumeration `Dart G ≃ Fin (totalDarts G)`. -/
noncomputable def dartEquivFin {n : Nat} (G : UndirGraph n) : Dart G ≃ Fin (totalDarts G) :=
  Fintype.equivFinOfCardEq (card_dart_eq_totalDarts G)

/-- Logarithmic bound for a product: `Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1`. -/
theorem log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      have h1 : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
      have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have hprod : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
              Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 2 ^ ((Nat.log2 a + 1) + (Nat.log2 b + 1)) := (Nat.pow_add 2 _ _).symm
          _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by congr 1; omega
      have hlt := (Nat.log2_lt hab).mpr hprod
      omega

/-- Exact logarithm of a power of 2: `Nat.log2 (2 ^ k) = k`. -/
theorem log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_pow (by decide : 1 < 2) k

/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- Upper bound `Nat.clog 2 m ≤ Nat.log2 m + 1` for all `m : Nat`. -/
theorem clog2_le_log2_succ (m : Nat) : Nat.clog 2 m ≤ Nat.log2 m + 1 := by
  by_cases hm : m = 0
  · subst hm; decide
  · have hlt : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hm).mp (Nat.lt_succ_self _)
    exact Nat.clog_le_of_le_pow hlt.le

/-- `Nat.log2 (a + 1) ≤ Nat.log2 a + 1` for all `a : Nat`. -/
theorem log2_succ_le (a : Nat) : Nat.log2 (a + 1) ≤ Nat.log2 a + 1 := by
  by_cases ha : a = 0
  · subst ha; decide
  · have h : a + 1 ≤ 2 * a := by omega
    calc Nat.log2 (a + 1) ≤ Nat.log2 (2 * a) := log2_mono h
      _ = Nat.log2 a + 1 := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.mul_comm]
          exact Nat.log_mul_base (by decide : 1 < 2) ha

/-- Explicit `O(log N + (log r) * log(1 / ε) + (log r) * log log r)` space-bit budget formula
for MRSV '19 Algorithm 4.1 and conductance threshold machines (Lemma 4.6 & Theorem 1.4). -/
def mrsv19SpaceBits (N r invEps : Nat) : Nat :=
  3 * Nat.log2 (N + 2) +
    36000 * (Nat.log2 r + 1) * (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 r + 2) + 1) + 50000

/-- Symbolic log bound on `alg41Mult G r invEps hpos`:
`Nat.log2 (alg41Mult G r invEps hpos) ≤ 11500 * (log r + 1) * (log(invEps + 2) + log(log r + 2) + 1) + 12000`. -/
theorem log2_alg41Mult_le {n : Nat} (G : UndirGraph n) (r invEps : Nat) (hpos : HasPosDeg G) :
    Nat.log2 (alg41Mult G r invEps hpos) ≤
      11500 * (Nat.log2 r + 1) * (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 r + 2) + 1) +
        12000 := by
  by_cases hr2 : 2 ≤ r
  · set z := Nat.log2 r
    have hmult := alg41Mult_le G (invEps := invEps) hr2 hpos
    have hlog_mult :
        Nat.log2 (alg41Mult G r invEps hpos) ≤
          Nat.log2 (lemma44DegMult (16 * z * invEps)) +
            Nat.log2 ((2 * alg41ExpDeg z invEps) ^ (2 * z)) + 1 :=
      (log2_mono hmult).trans (log2_mul_le _ _)
    -- Exact power-of-2 reduction for `(2 * alg41ExpDeg z invEps) ^ (2 * z)`
    have hpow_alg : (2 * alg41ExpDeg z invEps) ^ (2 * z) =
        2 ^ (2 * z * (1 + 201 * expanderPowExp (32 * z * invEps))) := by
      unfold alg41ExpDeg
      rw [← Nat.pow_mul, ← Nat.pow_succ', ← Nat.pow_mul, Nat.mul_comm _ (2 * z)]
      congr 1; simp only [Nat.succ_eq_add_one]; ring
    have hlog_alg :
        Nat.log2 ((2 * alg41ExpDeg z invEps) ^ (2 * z)) =
          2 * z * (1 + 201 * expanderPowExp (32 * z * invEps)) := by
      rw [hpow_alg, log2_two_pow]
    -- Exact power-of-2 reduction for `lemma44DegMult (16 * z * invEps)`
    set m0 := 16 * z * invEps
    have hpow_l44 : 2 * lemma44ExpDeg m0 = 2 ^ (1 + 201 * expanderPowExp (4 * m0)) := by
      unfold lemma44ExpDeg
      rw [← Nat.pow_mul, ← Nat.pow_succ']
      congr 1; simp only [Nat.succ_eq_add_one]; ring
    have hlog_l44 :
        Nat.log2 (lemma44DegMult m0) ≤
          Nat.log2 (4 * m0 + 1) + (1 + 201 * expanderPowExp (4 * m0)) + 1 := by
      unfold lemma44DegMult
      calc Nat.log2 ((4 * m0 + 1) * (2 * lemma44ExpDeg m0))
          ≤ Nat.log2 (4 * m0 + 1) + Nat.log2 (2 * lemma44ExpDeg m0) + 1 := log2_mul_le _ _
        _ = Nat.log2 (4 * m0 + 1) + (1 + 201 * expanderPowExp (4 * m0)) + 1 := by
              rw [hpow_l44, log2_two_pow]
    -- Bound `Nat.log2 (64 * z * invEps)` and `Nat.log2 (32 * z * invEps)`
    have hlog_64 : Nat.log2 (64 * z * invEps) ≤ Nat.log2 (z + 2) + Nat.log2 (invEps + 2) + 8 := by
      have hle : 64 * z * invEps ≤ 64 * ((z + 2) * (invEps + 2)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 64 (Nat.mul_le_mul (by omega) (by omega))
      calc Nat.log2 (64 * z * invEps)
          ≤ Nat.log2 (64 * ((z + 2) * (invEps + 2))) := log2_mono hle
        _ ≤ Nat.log2 64 + Nat.log2 ((z + 2) * (invEps + 2)) + 1 := log2_mul_le _ _
        _ ≤ 6 + (Nat.log2 (z + 2) + Nat.log2 (invEps + 2) + 1) + 1 := by
            have h64 : Nat.log2 64 = 6 := by decide
            have hprod := log2_mul_le (z + 2) (invEps + 2)
            omega
        _ = Nat.log2 (z + 2) + Nat.log2 (invEps + 2) + 8 := by omega
    have hlog_32 : Nat.log2 (32 * z * invEps) ≤ Nat.log2 (z + 2) + Nat.log2 (invEps + 2) + 8 := by
      have hle : 32 * z * invEps ≤ 64 * z * invEps := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
      exact (log2_mono hle).trans hlog_64
    have h4m0 : 4 * m0 = 64 * z * invEps := by dsimp only [m0]; ring
    have hclog_64 : Nat.clog 2 (4 * m0) ≤ Nat.log2 (z + 2) + Nat.log2 (invEps + 2) + 9 := by
      rw [h4m0]
      exact (clog2_le_log2_succ _).trans (by omega)
    have hclog_32 : Nat.clog 2 (32 * z * invEps) ≤ Nat.log2 (z + 2) + Nat.log2 (invEps + 2) + 9 :=
      (clog2_le_log2_succ _).trans (by omega)
    have hlog_4m0_succ : Nat.log2 (4 * m0 + 1) ≤ Nat.log2 (z + 2) + Nat.log2 (invEps + 2) + 9 := by
      rw [h4m0]
      exact (log2_succ_le _).trans (by omega)
    set L : Nat := Nat.log2 (invEps + 2) + Nat.log2 (z + 2) + 1
    have hclog_64' : Nat.clog 2 (4 * m0) ≤ L + 8 := by dsimp only [L]; omega
    have hclog_32' : Nat.clog 2 (32 * z * invEps) ≤ L + 8 := by dsimp only [L]; omega
    have h4m0' : Nat.log2 (4 * m0 + 1) ≤ L + 8 := by dsimp only [L]; omega
    have hE64 : expanderPowExp (4 * m0) ≤ 3 * (L + 8) := by
      unfold expanderPowExp; omega
    have hE32 : expanderPowExp (32 * z * invEps) ≤ 3 * (L + 8) := by
      unfold expanderPowExp; omega
    have hterm1 : Nat.log2 (lemma44DegMult m0) ≤ 604 * L + 4834 := by
      have := hlog_l44
      omega
    have hterm2 : Nat.log2 ((2 * alg41ExpDeg z invEps) ^ (2 * z)) ≤ 1206 * z * L + 9650 * z := by
      rw [hlog_alg]
      have hinner : 1 + 201 * expanderPowExp (32 * z * invEps) ≤ 603 * L + 4825 := by omega
      calc 2 * z * (1 + 201 * expanderPowExp (32 * z * invEps))
          ≤ 2 * z * (603 * L + 4825) := Nat.mul_le_mul_left _ hinner
        _ = 1206 * z * L + 9650 * z := by ring
    have hL_ge1 : 1 ≤ L := by dsimp only [L]; omega
    have hcombine :
        604 * L + 4834 + (1206 * z * L + 9650 * z) + 1 ≤
          11500 * (z + 1) * L + 12000 := by
      have hzL : z ≤ z * L := Nat.le_mul_of_pos_right z hL_ge1
      have h1206 : 1206 * z * L = 1206 * (z * L) := Nat.mul_assoc 1206 z L
      have hmul : 11500 * (z + 1) * L = 11500 * (z * L) + 11500 * L := by ring
      rw [h1206, hmul]
      omega
    exact hlog_mult.trans (by omega)
  · -- `r = 0` or `r = 1`: `alg41Mult = 1`, `Nat.log2 1 = 0`
    have hm1 : alg41Mult G r invEps hpos = 1 := by
      unfold alg41Mult alg41ScaledGraph
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hr1 : r = 1 := by omega
        simp [hr1]
    rw [hm1]
    have h0 : Nat.log2 1 = 0 := by decide
    rw [h0]
    omega

/-- State-space equivalence `((Fin (D + 1) × Fin (D + 1) × Fin (D + 1) × Bool) ⊕ Bool) ≃ Fin (2 * (D + 1) ^ 3 + 2)`
for the deterministic conductance-threshold `SpaceMachine`. -/
def condStateEquiv (D : Nat) :
    ((Fin (D + 1) × Fin (D + 1) × Fin (D + 1) × Bool) ⊕ Bool) ≃
      Fin (2 * (D + 1) * (D + 1) * (D + 1) + 2) :=
  let B := D + 1
  let eLeft : (Fin B × Fin B × Fin B × Bool) ≃ Fin (2 * B * B * B) :=
    ((Equiv.refl (Fin B)).prodCongr
      ((Equiv.refl (Fin B)).prodCongr
        ((Equiv.refl (Fin B)).prodCongr boolFin2Equiv))).trans <|
      ((Equiv.refl (Fin B)).prodCongr
        ((Equiv.refl (Fin B)).prodCongr (pairFinEquiv B 2))).trans <|
        ((Equiv.refl (Fin B)).prodCongr (pairFinEquiv B (B * 2))).trans <|
          (pairFinEquiv B (B * (B * 2))).trans (finCongr (by ring))
  (eLeft.sumCongr boolFin2Equiv).trans finSumFinEquiv

/-- Configuration-count bound `2 * (D + 1)^3 + 2 ≤ 2 ^ (3 * (Nat.log2 (D + 1) + 1) + 3)`. -/
theorem condState_card_le_pow (D : Nat) :
    2 * (D + 1) * (D + 1) * (D + 1) + 2 ≤ 2 ^ (3 * (Nat.log2 (D + 1) + 1) + 3) := by
  set L := 2 ^ (Nat.log2 (D + 1) + 1)
  have hD_lt : D + 1 < L := (Nat.log2_lt (Nat.succ_ne_zero D)).mp (Nat.lt_succ_self _)
  have hL_ge2 : 2 ≤ L := by
    have h1 : 1 ≤ Nat.log2 (D + 1) + 1 := Nat.succ_pos _
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (Nat.log2 (D + 1) + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) h1
  have hpow : 2 ^ (3 * (Nat.log2 (D + 1) + 1) + 3) = 8 * L * L * L := by
    rw [Nat.pow_add, Nat.mul_comm 3, Nat.pow_mul]
    have h23 : 2 ^ 3 = 8 := by decide
    rw [h23]
    change L ^ 3 * 8 = 8 * L * L * L
    ring
  rw [hpow]
  have hcube : (D + 1) * (D + 1) * (D + 1) ≤ L * L * L :=
    Nat.mul_le_mul (Nat.mul_le_mul hD_lt.le hD_lt.le) hD_lt.le
  have hL3_ge1 : 1 ≤ L * L * L := by nlinarith
  nlinarith

/-- **Genuine Input-Reading `Type 0` `SpaceMachine` for `sqrt`-Free Conductance Thresholding
(`Theorem 1.2` & `Theorem 1.4` of MRSV '19, `[MRSV19-P2-2]`):**
Given an undirected multigraph `Gtilde : UndirGraph n` (with `D = totalDarts Gtilde`) and rational
threshold `p / q` (`p q : Nat`), deterministically scans every dart `d` of `Gtilde` in order
`0, ..., D - 1`, branching on at most one bit of the subset indicator `x : Fin n → Bool` per step:
- Phase `false`: queries `x d.1`; if `false`, advances `idx → idx + 1`, else moves to phase `true`.
- Phase `true`: queries `x (Gtilde.rot d).1`; increments `vol` (and `cnt` if `true`), then advances
  `idx → idx + 1` in phase `false`.
- At `idx = D`: accepts iff `0 < vol ∧ q * (vol - cnt) ≤ p * vol`, using ONLY integer arithmetic
  (zero `Real.sqrt`) and `space = 3 * (Nat.log2 (D + 1) + 1) + 3`. -/
noncomputable def mrsv19ConductanceThresholdMachine {n : Nat} (Gtilde : UndirGraph n)
    (p q : Nat) : SpaceMachine n :=
  let D := totalDarts Gtilde
  let e : Dart Gtilde ≃ Fin D := dartEquivFin Gtilde
  let enc := condStateEquiv D
  { numConfigs := 2 * (D + 1) * (D + 1) * (D + 1) + 2
    space := 3 * (Nat.log2 (D + 1) + 1) + 3
    configs_le := condState_card_le_pow D
    start := enc (.inl (⟨0, Nat.succ_pos D⟩, ⟨0, Nat.succ_pos D⟩, ⟨0, Nat.succ_pos D⟩, false))
    accept := enc (.inr true)
    trans := fun u =>
      match enc.symm u with
      | .inr _ => .unconditional u
      | .inl (idx, vol, cnt, phase) =>
          if h : idx.1 < D then
            let d := e.symm ⟨idx.1, h⟩
            let idx' : Fin (D + 1) := ⟨idx.1 + 1, by omega⟩
            let vol' : Fin (D + 1) := ⟨min (vol.1 + 1) D, by omega⟩
            let cnt' : Fin (D + 1) := ⟨min (cnt.1 + 1) D, by omega⟩
            if phase then
              .branch (Gtilde.rot d).1
                (enc (.inl (idx', vol', cnt, false)))
                (enc (.inl (idx', vol', cnt', false)))
            else
              .branch d.1
                (enc (.inl (idx', vol, cnt, false)))
                (enc (.inl (idx, vol, cnt, true)))
          else
            if 0 < vol.1 ∧ q * (vol.1 - cnt.1) ≤ p * vol.1 then
              .unconditional (enc (.inr true))
            else
              .unconditional (enc (.inr false)) }

/-- Subset of vertices selected by a Boolean indicator `x : Fin n → Bool`. -/
def subsetOfIndicator {n : Nat} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => x v = true

/-- Number of darts of `Gtilde` with both endpoints inside `S` (`[MRSV19-P2-2]`). -/
def insideDarts {n : Nat} (Gtilde : UndirGraph n) (S : Finset (Fin n)) : Nat :=
  (Finset.univ.filter fun d : Dart Gtilde => d.1 ∈ S ∧ (Gtilde.rot d).1 ∈ S).card

/-- Volume of a vertex subset `S` in `G`: `d_S = ∑ v ∈ S, G.deg v`. -/
def volG {n : Nat} (G : UndirGraph n) (S : Finset (Fin n)) : Nat :=
  ∑ v ∈ S, G.deg v

/-- Exact dart-count characterization of `volG Gtilde S`: equals the number of darts leaving `S`. -/
theorem card_darts_from_subset {n : Nat} (Gtilde : UndirGraph n) (S : Finset (Fin n)) :
    (Finset.univ.filter fun d : Dart Gtilde => d.1 ∈ S).card = volG Gtilde S := by
  unfold volG
  have h1 :
      (Finset.univ.filter fun d : Dart Gtilde => d.1 ∈ S).card =
        ∑ v : Fin n, if v ∈ S then Gtilde.deg v else 0 := by
    have hsum : ∑ d : Dart Gtilde, (if d.1 ∈ S then 1 else 0) =
        ∑ v : Fin n, if v ∈ S then Gtilde.deg v else 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ S <;> simp [hv]
    simpa [Finset.sum_boole] using hsum
  rw [h1, ← Finset.sum_filter]
  congr 1; ext v; simp

/-- **Exact Acceptance Soundness & Completeness of `mrsv19ConductanceThresholdMachine`:**
On any subset indicator `x : Fin n → Bool` (`S = subsetOfIndicator x`), the `Type 0` `SpaceMachine`
accepts if and only if `0 < volG Gtilde S` and
`q * (volG Gtilde S - insideDarts Gtilde S) ≤ p * volG Gtilde S`. -/
theorem mrsv19ConductanceThresholdMachine_accepts_iff {n : Nat} (Gtilde : UndirGraph n)
    (p q : Nat) (x : Fin n → Bool) :
    (mrsv19ConductanceThresholdMachine Gtilde p q).accepts x ↔
      0 < volG Gtilde (subsetOfIndicator x) ∧
      q * (volG Gtilde (subsetOfIndicator x) - insideDarts Gtilde (subsetOfIndicator x)) ≤
        p * volG Gtilde (subsetOfIndicator x) := by
  set M := mrsv19ConductanceThresholdMachine Gtilde p q
  set D := totalDarts Gtilde
  set e : Dart Gtilde ≃ Fin D := dartEquivFin Gtilde
  set enc := condStateEquiv D
  let volP : Nat → Nat := fun k =>
    (Finset.univ.filter fun i : Fin D => i.1 < k ∧ x (e.symm i).1 = true).card
  let cntP : Nat → Nat := fun k =>
    (Finset.univ.filter fun i : Fin D =>
      i.1 < k ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true).card
  have hvol_le : ∀ k : Nat, k ≤ D → volP k ≤ k := fun k hk => by
    have hsub : (Finset.univ.filter fun i : Fin D => i.1 < k ∧ x (e.symm i).1 = true) ⊆
        (Finset.univ.filter fun i : Fin D => i.1 < k) := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    have hcard : (Finset.univ.filter fun i : Fin D => i.1 < k).card = k := by
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      |> fun h => h.trans (Finset.card_fin k)
    exact (Finset.card_le_card hsub).trans_eq hcard
  have hcnt_le : ∀ k : Nat, k ≤ D → cntP k ≤ k := fun k hk => by
    have hsub : (Finset.univ.filter fun i : Fin D =>
          i.1 < k ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true) ⊆
        (Finset.univ.filter fun i : Fin D => i.1 < k ∧ x (e.symm i).1 = true) := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
    exact (Finset.card_le_card hsub).trans (hvol_le k hk)
  -- Step formulas for `M.step x`
  have hstep_false : ∀ (idx vol cnt : Fin (D + 1)) (h : idx.1 < D),
      M.step x (enc (.inl (idx, vol, cnt, false))) =
        if x (e.symm ⟨idx.1, h⟩).1 = true then
          enc (.inl (idx, vol, cnt, true))
        else
          enc (.inl (⟨idx.1 + 1, by omega⟩, vol, cnt, false)) := by
    intro idx vol cnt h
    dsimp only [M, SpaceMachine.step, mrsv19ConductanceThresholdMachine, enc, e, D]
    rw [Equiv.symm_apply_apply]
    change idx.1 < totalDarts Gtilde at h
    simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, DetTransition.step]
  have hstep_true : ∀ (idx vol cnt : Fin (D + 1)) (h : idx.1 < D),
      M.step x (enc (.inl (idx, vol, cnt, true))) =
        if x (Gtilde.rot (e.symm ⟨idx.1, h⟩)).1 = true then
          enc (.inl (⟨idx.1 + 1, by omega⟩, ⟨min (vol.1 + 1) D, by omega⟩,
            ⟨min (cnt.1 + 1) D, by omega⟩, false))
        else
          enc (.inl (⟨idx.1 + 1, by omega⟩, ⟨min (vol.1 + 1) D, by omega⟩, cnt, false)) := by
    intro idx vol cnt h
    dsimp only [M, SpaceMachine.step, mrsv19ConductanceThresholdMachine, enc, e, D]
    rw [Equiv.symm_apply_apply]
    change idx.1 < totalDarts Gtilde at h
    simp only [h, ↓reduceDIte, ↓reduceIte, DetTransition.step]
  have hstep_done : ∀ (vol cnt : Fin (D + 1)),
      M.step x (enc (.inl (⟨D, Nat.lt_succ_self D⟩, vol, cnt, false))) =
        if 0 < vol.1 ∧ q * (vol.1 - cnt.1) ≤ p * vol.1 then
          enc (.inr true)
        else
          enc (.inr false) := by
    intro vol cnt
    dsimp only [M, SpaceMachine.step, mrsv19ConductanceThresholdMachine, enc, D]
    rw [Equiv.symm_apply_apply]
    have hnot : ¬ (totalDarts Gtilde < totalDarts Gtilde) := Nat.lt_irrefl _
    simp only [hnot, ↓reduceDIte]
    split_ifs <;> rfl
  have hstep_halt : ∀ (b : Bool), M.step x (enc (.inr b)) = enc (.inr b) := by
    intro b
    dsimp only [M, SpaceMachine.step, mrsv19ConductanceThresholdMachine, enc, D]
    rw [Equiv.symm_apply_apply]
    rfl
  -- Prefix recurrence for `volP` and `cntP`
  have hvol_succ : ∀ (k : Nat) (hk : k < D),
      volP (k + 1) = volP k + if x (e.symm ⟨k, hk⟩).1 = true then 1 else 0 := by
    intro k hk
    dsimp only [volP]
    have hsplit :
        (Finset.univ.filter fun i : Fin D => i.1 < k + 1 ∧ x (e.symm i).1 = true) =
        (Finset.univ.filter fun i : Fin D => i.1 < k ∧ x (e.symm i).1 = true) ∪
        (Finset.univ.filter fun i : Fin D => i.1 = k ∧ x (e.symm i).1 = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hx⟩
        by_cases h : i.1 < k
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨by omega, hx⟩
      · rintro (⟨hlt, hx⟩ | ⟨heq, hx⟩) <;> exact ⟨by omega, hx⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin D => i.1 < k ∧ x (e.symm i).1 = true)
        (Finset.univ.filter fun i : Fin D => i.1 = k ∧ x (e.symm i).1 = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    by_cases hx : x (e.symm ⟨k, hk⟩).1 = true
    · simp only [hx]
      have hsing : (Finset.univ.filter fun i : Fin D => i.1 = k ∧ x (e.symm i).1 = true) =
          {⟨k, hk⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨heq, _⟩; exact Fin.ext heq
        · rintro rfl; exact ⟨rfl, hx⟩
      rw [hsing, Finset.card_singleton]
      rfl
    · simp only [hx]
      refine (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h => ?_)).trans rfl
      have hi : i = ⟨k, hk⟩ := Fin.ext h.1
      rw [hi] at h
      exact hx h.2
  have hcnt_succ : ∀ (k : Nat) (hk : k < D),
      cntP (k + 1) = cntP k +
        if x (e.symm ⟨k, hk⟩).1 = true ∧ x (Gtilde.rot (e.symm ⟨k, hk⟩)).1 = true then 1 else 0 := by
    intro k hk
    dsimp only [cntP]
    have hsplit :
        (Finset.univ.filter fun i : Fin D =>
            i.1 < k + 1 ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true) =
        (Finset.univ.filter fun i : Fin D =>
            i.1 < k ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true) ∪
        (Finset.univ.filter fun i : Fin D =>
            i.1 = k ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hx1, hx2⟩
        by_cases h : i.1 < k
        · exact Or.inl ⟨h, hx1, hx2⟩
        · exact Or.inr ⟨by omega, hx1, hx2⟩
      · rintro (⟨hlt, hx1, hx2⟩ | ⟨heq, hx1, hx2⟩) <;> exact ⟨by omega, hx1, hx2⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin D =>
            i.1 < k ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true)
        (Finset.univ.filter fun i : Fin D =>
            i.1 = k ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    congr 1
    by_cases hx : x (e.symm ⟨k, hk⟩).1 = true ∧ x (Gtilde.rot (e.symm ⟨k, hk⟩)).1 = true
    · have hsing : (Finset.univ.filter fun i : Fin D =>
            i.1 = k ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true) =
          {⟨k, hk⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨heq, _⟩; exact Fin.ext heq
        · rintro rfl; exact ⟨rfl, hx.1, hx.2⟩
      rw [hsing, Finset.card_singleton]
      simp [hx.1, hx.2]
    · have hempty : (Finset.univ.filter fun i : Fin D =>
            i.1 = k ∧ x (e.symm i).1 = true ∧ x (Gtilde.rot (e.symm i)).1 = true).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h => ?_)
        have hi : i = ⟨k, hk⟩ := Fin.ext h.1
        rw [hi] at h
        exact hx ⟨h.2.1, h.2.2⟩
      rw [hempty]
      simp [hx]
  -- Trajectory invariant: for every `k ≤ D`, there exists `t_k` reaching `(k, volP k, cntP k, false)`
  -- without ever hitting `M.accept` before or at `t_k`.
  have htraj : ∀ k : Nat, (hk : k ≤ D) →
      ∃ t : Nat,
        M.run x t = enc (.inl (⟨k, by omega⟩, ⟨volP k, by have := hvol_le k hk; omega⟩,
          ⟨cntP k, by have := hcnt_le k hk; omega⟩, false)) ∧
        ∀ s : Nat, s ≤ t → M.run x s ≠ M.accept := by
    intro k
    induction k with
    | zero =>
        intro _
        have hv0 : volP 0 = 0 := by
          dsimp only [volP]
          exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
        have hc0 : cntP 0 = 0 := by
          dsimp only [cntP]
          exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
        refine ⟨0, ?_, fun s hs => ?_⟩
        · change enc (.inl (⟨0, Nat.succ_pos D⟩, ⟨0, Nat.succ_pos D⟩, ⟨0, Nat.succ_pos D⟩, false)) =
            enc (.inl (⟨0, Nat.succ_pos D⟩, ⟨volP 0, _⟩, ⟨cntP 0, _⟩, false))
          congr 1; congr 1
          exact Prod.ext rfl (Prod.ext (Fin.ext hv0.symm) (Prod.ext (Fin.ext hc0.symm) rfl))
        · have hs0 : s = 0 := by omega
          subst hs0
          intro heq
          have hinj := enc.injective heq
          cases hinj
    | succ k ih =>
        intro hk_le
        have hk_lt : k < D := by omega
        obtain ⟨t, ht_eq, ht_no⟩ := ih (by omega)
        have hvl := hvol_le k (by omega)
        have hcl := hcnt_le k (by omega)
        have hrun_step : ∀ u : Nat, M.run x (u + 1) = M.step x (M.run x u) := fun u => by
          unfold SpaceMachine.run
          rw [SpaceMachine.runFrom_add]
          rfl
        by_cases hx1 : x (e.symm ⟨k, hk_lt⟩).1 = true
        · -- 2 steps: `t → t + 1` (phase `true`), `t + 1 → t + 2` (phase `false`)
          have h1 : M.run x (t + 1) =
              enc (.inl (⟨k, by omega⟩, ⟨volP k, by omega⟩, ⟨cntP k, by omega⟩, true)) := by
            rw [hrun_step, ht_eq, hstep_false _ _ _ hk_lt]; simp only [hx1, ite_true]; rfl
          have h2 : M.run x (t + 2) =
              enc (.inl (⟨k + 1, by omega⟩, ⟨volP (k + 1), by have := hvol_le (k + 1) hk_le; omega⟩,
                ⟨cntP (k + 1), by have := hcnt_le (k + 1) hk_le; omega⟩, false)) := by
            rw [hrun_step, h1, hstep_true _ _ _ hk_lt]
            have hv1 : volP (k + 1) = volP k + 1 := by
              rw [hvol_succ k hk_lt]; simp only [hx1, ite_true]
            have hminv : min (volP k + 1) D = volP (k + 1) := by
              rw [hv1]; exact Nat.min_eq_left (by omega)
            by_cases hx2 : x (Gtilde.rot (e.symm ⟨k, hk_lt⟩)).1 = true
            · simp only [hx2, ite_true]
              have hc1 : cntP (k + 1) = cntP k + 1 := by
                rw [hcnt_succ k hk_lt]; simp only [hx1, hx2, and_self, ite_true]
              have hminc : min (cntP k + 1) D = cntP (k + 1) := by
                rw [hc1]; exact Nat.min_eq_left (by omega)
              congr 1; congr 1
              exact Prod.ext rfl (Prod.ext (Fin.ext hminv) (Prod.ext (Fin.ext hminc) rfl))
            · have hx2f : x (Gtilde.rot (e.symm ⟨k, hk_lt⟩)).1 = false := Bool.eq_false_iff.mpr hx2
              simp only [hx2f, Bool.false_eq_true, ite_false]
              have hc1 : cntP (k + 1) = cntP k := by
                rw [hcnt_succ k hk_lt]
                simp only [hx2f, Bool.false_eq_true, and_false, ite_false, Nat.add_zero]
              congr 1; congr 1
              exact Prod.ext rfl (Prod.ext (Fin.ext hminv) (Prod.ext (Fin.ext hc1.symm) rfl))
          refine ⟨t + 2, h2, fun s hs => ?_⟩
          by_cases hst : s ≤ t
          · exact ht_no s hst
          · by_cases hs1 : s = t + 1
            · subst hs1; rw [h1]; intro heq; cases enc.injective heq
            · have hs2 : s = t + 2 := by omega
              subst hs2; rw [h2]; intro heq; cases enc.injective heq
        · -- 1 step: `t → t + 1` (phase `false`)
          have hx1f : x (e.symm ⟨k, hk_lt⟩).1 = false := Bool.eq_false_iff.mpr hx1
          have h1 : M.run x (t + 1) =
              enc (.inl (⟨k + 1, by omega⟩, ⟨volP (k + 1), by have := hvol_le (k + 1) hk_le; omega⟩,
                ⟨cntP (k + 1), by have := hcnt_le (k + 1) hk_le; omega⟩, false)) := by
            rw [hrun_step, ht_eq, hstep_false _ _ _ hk_lt]
            simp only [hx1f, Bool.false_eq_true, ite_false]
            have hv1 : volP (k + 1) = volP k := by
              rw [hvol_succ k hk_lt]
              simp only [hx1f, Bool.false_eq_true, ite_false, Nat.add_zero]
            have hc1 : cntP (k + 1) = cntP k := by
              rw [hcnt_succ k hk_lt]
              simp only [hx1f, Bool.false_eq_true, false_and, ite_false, Nat.add_zero]
            congr 1; congr 1
            exact Prod.ext rfl (Prod.ext (Fin.ext hv1.symm) (Prod.ext (Fin.ext hc1.symm) rfl))
          refine ⟨t + 1, h1, fun s hs => ?_⟩
          by_cases hst : s ≤ t
          · exact ht_no s hst
          · have hs1 : s = t + 1 := by omega
            subst hs1; rw [h1]; intro heq; cases enc.injective heq
  -- Match `volP D = volG Gtilde (subsetOfIndicator x)` and `cntP D = insideDarts Gtilde (subsetOfIndicator x)`
  have hvolD : volP D = volG Gtilde (subsetOfIndicator x) := by
    rw [← card_darts_from_subset]
    dsimp only [volP]
    refine Finset.card_bij (fun i _ => e.symm i) ?_ (fun i₁ _ i₂ _ h => e.symm.injective h) ?_
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
    · intro d hd
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).2).2
      refine ⟨e d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e d).isLt, ?_⟩, e.symm_apply_apply d⟩
      simpa [e.symm_apply_apply] using h
  have hcntD : cntP D = insideDarts Gtilde (subsetOfIndicator x) := by
    unfold insideDarts
    dsimp only [cntP]
    refine Finset.card_bij (fun i _ => e.symm i) ?_ (fun i₁ _ i₂ _ h => e.symm.injective h) ?_
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2⟩⟩
    · intro d hd
      have h := (Finset.mem_filter.mp hd).2
      have h1 := (Finset.mem_filter.mp h.1).2
      have h2 := (Finset.mem_filter.mp h.2).2
      refine ⟨e d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e d).isLt, ?_, ?_⟩,
        e.symm_apply_apply d⟩
      · simpa [e.symm_apply_apply] using h1
      · simpa [e.symm_apply_apply] using h2
  obtain ⟨tD, htD_eq, htD_no⟩ := htraj D (Nat.le_refl D)
  have hrun_step : ∀ u : Nat, M.run x (u + 1) = M.step x (M.run x u) := fun u => by
    unfold SpaceMachine.run
    rw [SpaceMachine.runFrom_add]
    rfl
  have hfinal_step :
      M.run x (tD + 1) =
        if 0 < volP D ∧ q * (volP D - cntP D) ≤ p * volP D then
          enc (.inr true)
        else
          enc (.inr false) := by
    rw [hrun_step, htD_eq, hstep_done]
  rw [← hvolD, ← hcntD]
  constructor
  · rintro ⟨t, ht⟩
    by_contra hneg
    simp only [hneg, ↓reduceIte] at hfinal_step
    have hstay : ∀ k : Nat, M.run x (tD + 1 + k) = enc (.inr false) := by
      intro k
      induction k with
      | zero => simpa using hfinal_step
      | succ k ih =>
          rw [← Nat.add_assoc, hrun_step, ih, hstep_halt]
    by_cases hle : t ≤ tD
    · exact htD_no t hle ht
    · have hge : t = tD + 1 + (t - (tD + 1)) := by omega
      rw [hge, hstay] at ht
      have hinj := enc.injective ht
      cases hinj
  · intro hcond
    simp only [hcond] at hfinal_step
    exact ⟨tD + 1, hfinal_step⟩

/-- **Space Bound for `mrsv19ConductanceThresholdMachine` on `alg41Graph` (Lemma 4.6):**
The genuine `Type 0` `SpaceMachine` running on `alg41Graph G r invEps hpos` uses space strictly
within `O(log N + (log r) * log(1 / ε) + (log r) * log log r)` with explicit Nat constants. -/
theorem mrsv19ConductanceThresholdMachine_space_le {n : Nat} (G : UndirGraph n)
    (r invEps p q : Nat) (hpos : HasPosDeg G) :
    (mrsv19ConductanceThresholdMachine (alg41Graph G r invEps hpos) p q).space ≤
      3 * Nat.log2 (totalDarts G + 2) +
        36000 * (Nat.log2 r + 1) * (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 r + 2) + 1) +
        50000 := by
  dsimp only [mrsv19ConductanceThresholdMachine]
  have htot : totalDarts (alg41Graph G r invEps hpos) =
      alg41Mult G r invEps hpos * totalDarts G :=
    totalDarts_scaled (alg41ScaledGraph G r invEps hpos).deg_eq
  rw [htot]
  have h1 : Nat.log2 (alg41Mult G r invEps hpos * totalDarts G + 1) ≤
      Nat.log2 (alg41Mult G r invEps hpos * totalDarts G) + 1 := log2_succ_le _
  have h2 : Nat.log2 (alg41Mult G r invEps hpos * totalDarts G) ≤
      Nat.log2 (alg41Mult G r invEps hpos) + Nat.log2 (totalDarts G) + 1 := log2_mul_le _ _
  have h3 : Nat.log2 (totalDarts G) ≤ Nat.log2 (totalDarts G + 2) := log2_mono (by omega)
  have h4 := log2_alg41Mult_le G r invEps hpos
  set P := (Nat.log2 r + 1) * (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 r + 2) + 1)
  have h4' : Nat.log2 (alg41Mult G r invEps hpos) ≤ 11500 * P + 12000 := by
    simpa [P, Nat.mul_assoc] using h4
  have hrhs :
      36000 * (Nat.log2 r + 1) * (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 r + 2) + 1) =
        36000 * P := by dsimp only [P]; rw [Nat.mul_assoc]
  rw [hrhs]
  omega

/-- **Theorem 1.4 (MRSV '19 — Deterministic Small-Space Spectral Approximation of Random Walk
Powers):**
For every undirected multigraph `G : UndirGraph n` with `HasPosDeg G`, every walk length `r : Nat`,
and every `ε ∈ (0, 1)`, there exists a uniform positive degree multiplier `K` and an explicit
multigraph `G_z : UndirGraph n` (`∀ v, G_z.deg v = K * G.deg v`, `HasPosDeg G_z`) such that:
1. `SpectralApprox ε (normLap G_z) (1 - (normWalkMat G) ^ r)`,
2. For every rational threshold `p / q`, `mrsv19ConductanceThresholdMachine G_z p q` is a genuine
   `Type 0` `SpaceMachine n` with space bounded by
   `3 * log(N + 2) + 36000 * (log r + 1) * (log(⌈1 / ε⌉ + 3) + log(log r + 2) + 1) + 50000`
   (i.e. `O(log N + (log r) * log(1 / ε) + (log r) * log log r)`). -/
theorem theorem1_4_small_space_walk_approx {n : Nat} (G : UndirGraph n) (r : Nat)
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) (hpos : HasPosDeg G) :
    ∃ (K : Nat) (Gz : UndirGraph n),
      0 < K ∧
      (∀ v : Fin n, Gz.deg v = K * G.deg v) ∧
      HasPosDeg Gz ∧
      SpectralApprox ε (normLap Gz) (1 - (normWalkMat G) ^ r) ∧
      ∀ (p q : Nat),
        (mrsv19ConductanceThresholdMachine Gz p q).space ≤
          3 * Nat.log2 (totalDarts G + 2) +
            36000 * (Nat.log2 r + 1) *
              (Nat.log2 (Nat.ceil ((1 : ℝ) / ε) + 3) + Nat.log2 (Nat.log2 r + 2) + 1) + 50000 := by
  let invEps : Nat := Nat.ceil ((1 : ℝ) / ε) + 1
  have hinv : 1 ≤ invEps := by omega
  have hinv_pos : (0 : ℝ) < (invEps : ℝ) := Nat.cast_pos.mpr hinv
  have hinv_le : (1 : ℝ) / (invEps : ℝ) ≤ ε := by
    have hceil : (1 : ℝ) / ε ≤ (invEps : ℝ) := by
      have h1 : (1 : ℝ) / ε ≤ (Nat.ceil ((1 : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((1 : ℝ) / ε) : ℝ) ≤ (invEps : ℝ) := by
        exact_mod_cast (show Nat.ceil ((1 : ℝ) / ε) ≤ invEps by omega)
      exact h1.trans h2
    rw [div_le_iff₀ hinv_pos]
    have hmul := (div_le_iff₀ hε0).mp hceil
    linarith
  let S := alg41ScaledGraph G r invEps hpos
  refine ⟨S.mult, S.graph, S.mult_pos, S.deg_eq, S.hasPosDeg hpos, ?_, fun p q => ?_⟩
  · have h45 := lemma4_5_alg41_spectralApprox G r hinv hpos
    have hMr_psd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G) ^ r) v :=
      (one_sub_normWalkMat_pow_isSymmPSD hpos r).2
    exact spectralApprox_mono hinv_le hMr_psd h45
  · have hsp := mrsv19ConductanceThresholdMachine_space_le G r invEps p q hpos
    have heq : invEps + 2 = Nat.ceil ((1 : ℝ) / ε) + 3 := by dsimp only [invEps]
    rwa [heq] at hsp

end SpaceMachineAndBitBudget

/-! ## Section 5: `sqrt`-Free Conductance (`Theorem 1.2`) & Matrix Polynomials (`Corollary 5.2`) -/

section ConductanceAndMatrixPolynomials

/-- Degree-square-root indicator vector `(sqrtInd G S) v = √(G.deg v)` for `v ∈ S` and `0`
otherwise (used purely analytically; cancels completely in `approxConductance`). -/
noncomputable def sqrtInd {n : Nat} (G : UndirGraph n) (S : Finset (Fin n)) : Fin n → ℝ :=
  fun v => if v ∈ S then √(G.deg v : ℝ) else 0

/-- Exact norm-squared of `sqrtInd G S`: `vᵀ I v = volG G S`. -/
theorem quadForm_one_sqrtInd {n : Nat} (G : UndirGraph n) (S : Finset (Fin n)) :
    quadForm 1 (sqrtInd G S) = (volG G S : ℝ) := by
  rw [quadForm_one]
  unfold sqrtInd volG
  have hterm : ∀ v : Fin n, (if v ∈ S then √(G.deg v : ℝ) else 0) ^ 2 =
      if v ∈ S then (G.deg v : ℝ) else 0 := fun v => by
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte, Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp [hv]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  push_cast
  rfl

/-- **Exact `r`-Step Random Walk Conductance (`Φ_r(S)` of Theorem 1.2, MRSV '19):**
probability that an `r`-step random walk starting from the stationary distribution conditioned on
`S` leaves `S`, expressed via `transMat G`:
`conductance G r S = 1 - (∑ u ∈ S, ∑ w ∈ S, ((transMat G) ^ r u w) * G.deg w) / volG G S`. -/
noncomputable def conductance {n : Nat} (G : UndirGraph n) (r : Nat) (S : Finset (Fin n)) : ℝ :=
  1 - (∑ u ∈ S, ∑ w ∈ S, ((transMat G) ^ r) u w * (G.deg w : ℝ)) / (volG G S : ℝ)

/-- Exact quadratic-form identity for `r`-step conductance:
`conductance G r S = quadForm (1 - (normWalkMat G) ^ r) (sqrtInd G S) / volG G S`. -/
theorem conductance_eq_quadForm {n : Nat} {G : UndirGraph n} (hpos : HasPosDeg G) (r : Nat)
    {S : Finset (Fin n)} (hvol : 0 < volG G S) :
    conductance G r S =
      quadForm (1 - (normWalkMat G) ^ r) (sqrtInd G S) / (volG G S : ℝ) := by
  have hvol_pos : (0 : ℝ) < (volG G S : ℝ) := Nat.cast_pos.mpr hvol
  rw [quadForm_sub, quadForm_one_sqrtInd, sub_div, div_self hvol_pos.ne']
  unfold conductance
  congr 2
  rw [normWalkMat_pow_eq_conj_transMat_pow hpos r]
  unfold quadForm bilinForm degInvSqrtMat degSqrtMat sqrtInd
  have hmul_entry : ∀ u w : Fin n,
      (Matrix.diagonal (fun v => (√(G.deg v : ℝ))⁻¹) * (transMat G) ^ r *
        Matrix.diagonal (fun v => √(G.deg v : ℝ))) u w =
      (√(G.deg u : ℝ))⁻¹ * (((transMat G) ^ r) u w) * √(G.deg w : ℝ) := fun u w => by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp_rw [hmul_entry]
  have houter : ∀ u : Fin n,
      (∑ w : Fin n,
        (if u ∈ S then √(G.deg u : ℝ) else 0) *
          ((√(G.deg u : ℝ))⁻¹ * (transMat G ^ r) u w * √(G.deg w : ℝ)) *
          (if w ∈ S then √(G.deg w : ℝ) else 0)) =
      if u ∈ S then ∑ w ∈ S, (transMat G ^ r) u w * (G.deg w : ℝ) else 0 := by
    intro u
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      have hsu : √(G.deg u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos u))).ne'
      have hinner : ∀ w : Fin n,
          √(G.deg u : ℝ) * ((√(G.deg u : ℝ))⁻¹ * (transMat G ^ r) u w * √(G.deg w : ℝ)) *
            (if w ∈ S then √(G.deg w : ℝ) else 0) =
          if w ∈ S then (transMat G ^ r) u w * (G.deg w : ℝ) else 0 := by
        intro w
        by_cases hw : w ∈ S
        · simp only [hw, ↓reduceIte]
          have hsqw : √(G.deg w : ℝ) * √(G.deg w : ℝ) = (G.deg w : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg _)
          calc √(G.deg u : ℝ) * ((√(G.deg u : ℝ))⁻¹ * (transMat G ^ r) u w * √(G.deg w : ℝ)) *
                √(G.deg w : ℝ)
              = (√(G.deg u : ℝ) * (√(G.deg u : ℝ))⁻¹) * (transMat G ^ r) u w *
                  (√(G.deg w : ℝ) * √(G.deg w : ℝ)) := by ring
            _ = 1 * (transMat G ^ r) u w * (G.deg w : ℝ) := by
                  rw [mul_inv_cancel₀ hsu, hsqw]
            _ = (transMat G ^ r) u w * (G.deg w : ℝ) := by ring
        · simp [hw]
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp [hu]
  simp_rw [houter]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **`sqrt`-Free Rational Approximate Conductance (`[MRSV19-P2-2]`):**
`approxConductance Gtilde K G S = 1 - (insideDarts Gtilde S) / (K * volG G S)`, computed purely
from exact integer dart counts with zero square roots. -/
noncomputable def approxConductance {n : Nat} (Gtilde : UndirGraph n) (K : Nat)
    (G : UndirGraph n) (S : Finset (Fin n)) : ℝ :=
  1 - (insideDarts Gtilde S : ℝ) / ((K * volG G S : Nat) : ℝ)

/-- Exact identity relating `insideDarts Gtilde S` to the sum of `adjMat Gtilde u w` over `S × S`. -/
theorem insideDarts_eq_sum_adjMat {n : Nat} (Gtilde : UndirGraph n) (S : Finset (Fin n)) :
    (insideDarts Gtilde S : ℝ) = ∑ u ∈ S, ∑ w ∈ S, adjMat Gtilde u w := by
  unfold insideDarts adjMat
  norm_cast
  have h1 :
      (Finset.univ.filter fun d : Dart Gtilde => d.1 ∈ S ∧ (Gtilde.rot d).1 ∈ S).card =
        ∑ u : Fin n, ∑ p : Fin (Gtilde.deg u),
          if u ∈ S ∧ (Gtilde.rot ⟨u, p⟩).1 ∈ S then 1 else 0 := by
    rw [← Fintype.sum_sigma (fun d : Dart Gtilde => if d.1 ∈ S ∧ (Gtilde.rot d).1 ∈ S then 1 else 0),
      Finset.sum_boole]
    simp
  rw [h1]
  have houter : ∀ u : Fin n,
      (∑ p : Fin (Gtilde.deg u), if u ∈ S ∧ (Gtilde.rot ⟨u, p⟩).1 ∈ S then 1 else 0) =
      if u ∈ S then ∑ w ∈ S, (Finset.univ.filter fun p : Fin (Gtilde.deg u) =>
        (Gtilde.rot ⟨u, p⟩).1 = w).card else 0 := by
    intro u
    by_cases hu : u ∈ S
    · simp only [hu, true_and, ↓reduceIte]
      have hpart :
          ∑ w ∈ S, (Finset.univ.filter fun p : Fin (Gtilde.deg u) =>
            (Gtilde.rot ⟨u, p⟩).1 = w).card =
          (Finset.univ.filter fun p : Fin (Gtilde.deg u) => (Gtilde.rot ⟨u, p⟩).1 ∈ S).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro w₁ _ w₂ _ hne
          exact Finset.disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
      rw [hpart, Finset.sum_boole]
      simp
    · simp [hu]
  simp_rw [houter]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Exact `D^{1/2}` Cancellation Identity (`[MRSV19-P2-2]`):**
When `∀ v, Gtilde.deg v = K * G.deg v` (`0 < K`) and `0 < volG G S`, the `sqrt`-free rational
quantity `approxConductance Gtilde K G S` equals the normalized Laplacian Rayleigh quotient
`quadForm (normLap Gtilde) (sqrtInd G S) / volG G S`. -/
theorem approxConductance_eq_quadForm {n : Nat} {G Gtilde : UndirGraph n} {K : Nat}
    (hK : 0 < K) (hdeg : ∀ v : Fin n, Gtilde.deg v = K * G.deg v) (hpos : HasPosDeg G)
    {S : Finset (Fin n)} (hvol : 0 < volG G S) :
    approxConductance Gtilde K G S =
      quadForm (normLap Gtilde) (sqrtInd G S) / (volG G S : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hvol_pos : (0 : ℝ) < (volG G S : ℝ) := Nat.cast_pos.mpr hvol
  unfold normLap approxConductance
  rw [quadForm_sub, quadForm_one_sqrtInd, sub_div, div_self hvol_pos.ne']
  congr 1
  rw [insideDarts_eq_sum_adjMat, Nat.cast_mul, div_mul_eq_div_div, Finset.sum_div]
  have hq :
      quadForm (normWalkMat Gtilde) (sqrtInd G S) =
        ∑ u ∈ S, (∑ w ∈ S, adjMat Gtilde u w) / (K : ℝ) := by
    unfold quadForm bilinForm sqrtInd
    have houter : ∀ u : Fin n,
        (∑ w : Fin n,
          (if u ∈ S then √(G.deg u : ℝ) else 0) * normWalkMat Gtilde u w *
            (if w ∈ S then √(G.deg w : ℝ) else 0)) =
        if u ∈ S then (∑ w ∈ S, adjMat Gtilde u w) / (K : ℝ) else 0 := by
      intro u
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte]
        have hsu : √(G.deg u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos u))).ne'
        have hsqK : √(K : ℝ) * √(K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
        have hinner : ∀ w : Fin n,
            √(G.deg u : ℝ) * normWalkMat Gtilde u w * (if w ∈ S then √(G.deg w : ℝ) else 0) =
            if w ∈ S then adjMat Gtilde u w / (K : ℝ) else 0 := by
          intro w
          by_cases hw : w ∈ S
          · simp only [hw, ↓reduceIte, normWalkMat_apply, hdeg]
            have hsv : √(G.deg w : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hpos w))).ne'
            push_cast
            rw [Real.sqrt_mul hK_pos.le, Real.sqrt_mul hK_pos.le]
            have hden :
                √(K : ℝ) * √(G.deg u : ℝ) * (√(K : ℝ) * √(G.deg w : ℝ)) =
                (K : ℝ) * (√(G.deg u : ℝ) * √(G.deg w : ℝ)) := by
              linear_combination (√(G.deg u : ℝ) * √(G.deg w : ℝ)) * hsqK
            rw [hden]
            field_simp [hK_pos.ne', hsu, hsv]
          · simp [hw]
        simp_rw [hinner]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_div]
      · simp [hu]
    simp_rw [houter]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hq]

/-- Exact equivalence between the integer threshold accepted by `mrsv19ConductanceThresholdMachine`
and the rational inequality `approxConductance Gtilde K G S ≤ p / q`. -/
theorem approxConductance_le_iff_int_threshold {n : Nat} {G Gtilde : UndirGraph n} {K p q : Nat}
    (hK : 0 < K) (hq : 0 < q) (hdeg : ∀ v : Fin n, Gtilde.deg v = K * G.deg v)
    (S : Finset (Fin n)) (hvol : 0 < volG G S) :
    approxConductance Gtilde K G S ≤ (p : ℝ) / (q : ℝ) ↔
      q * (volG Gtilde S - insideDarts Gtilde S) ≤ p * volG Gtilde S := by
  have hvol_eq : volG Gtilde S = K * volG G S := by
    unfold volG; simp_rw [hdeg, ← Finset.mul_sum]
  have hcnt_le : insideDarts Gtilde S ≤ volG Gtilde S := by
    rw [← card_darts_from_subset]
    refine Finset.card_le_card (fun d hd => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact hd.1
  have hKvol_pos : (0 : ℝ) < ((K * volG G S : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hK hvol)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold approxConductance
  rw [hvol_eq]
  have hsub : 1 - (insideDarts Gtilde S : ℝ) / ((K * volG G S : Nat) : ℝ) =
      (((K * volG G S - insideDarts Gtilde S : Nat) : ℝ)) / ((K * volG G S : Nat) : ℝ) := by
    have hle : insideDarts Gtilde S ≤ K * volG G S := by rwa [← hvol_eq]
    rw [Nat.cast_sub hle, sub_div, div_self hKvol_pos.ne']
  rw [hsub, div_le_div_iff₀ hKvol_pos hq_pos]
  have hnat :
      (((K * volG G S - insideDarts Gtilde S : Nat) : ℝ)) * (q : ℝ) ≤
        (p : ℝ) * ((K * volG G S : Nat) : ℝ) ↔
      q * (K * volG G S - insideDarts Gtilde S) ≤ p * (K * volG G S) := by
    have hcomm :
        (((K * volG G S - insideDarts Gtilde S : Nat) : ℝ)) * (q : ℝ) =
          ((q * (K * volG G S - insideDarts Gtilde S) : Nat) : ℝ) := by
      push_cast; ring
    have hrhs : (p : ℝ) * ((K * volG G S : Nat) : ℝ) = ((p * (K * volG G S) : Nat) : ℝ) := by
      push_cast; ring
    rw [hcomm, hrhs, Nat.cast_le]
  exact hnat

/-- **Theorem 1.2 (MRSV '19 — Deterministic Small-Space `r`-Step Conductance Approximation,
`sqrt`-Free `[MRSV19-P2-2]`):**
For every `G : UndirGraph n` with `HasPosDeg G`, every `r : Nat`, and every `ε ∈ (0, 1)`, there
exists an explicit multigraph `G_z` (`∀ v, G_z.deg v = K * G.deg v`, `0 < K`) such that:
1. For EVERY vertex subset `S` with `0 < volG G S`, the `sqrt`-free rational quantity
   `approxConductance G_z K G S` satisfies
   `(1 - ε) * conductance G r S ≤ approxConductance G_z K G S ≤ (1 + ε) * conductance G r S`.
2. For EVERY rational threshold `p / q` (`0 < q`), the genuine `Type 0` `SpaceMachine n`
   `M = mrsv19ConductanceThresholdMachine G_z p q` accepts `x : Fin n → Bool` iff
   `0 < volG G (subsetOfIndicator x) ∧ approxConductance G_z K G (subsetOfIndicator x) ≤ p / q`,
   using space `O(log N + (log r) * log(1 / ε) + (log r) * log log r)`. -/
theorem theorem1_2_conductance_approx {n : Nat} (G : UndirGraph n) (r : Nat)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hpos : HasPosDeg G) :
    ∃ (K : Nat) (Gz : UndirGraph n),
      0 < K ∧
      (∀ v : Fin n, Gz.deg v = K * G.deg v) ∧
      (∀ (S : Finset (Fin n)), 0 < volG G S →
        (1 - ε) * conductance G r S ≤ approxConductance Gz K G S ∧
        approxConductance Gz K G S ≤ (1 + ε) * conductance G r S) ∧
      (∀ (p q : Nat), 0 < q →
        (∀ x : Fin n → Bool,
          (mrsv19ConductanceThresholdMachine Gz p q).accepts x ↔
            0 < volG G (subsetOfIndicator x) ∧
            approxConductance Gz K G (subsetOfIndicator x) ≤ (p : ℝ) / (q : ℝ)) ∧
        (mrsv19ConductanceThresholdMachine Gz p q).space ≤
          3 * Nat.log2 (totalDarts G + 2) +
            36000 * (Nat.log2 r + 1) *
              (Nat.log2 (Nat.ceil ((1 : ℝ) / ε) + 3) + Nat.log2 (Nat.log2 r + 2) + 1) + 50000) := by
  obtain ⟨K, Gz, hK, hdeg, _hposGz, hspec, hsp⟩ :=
    theorem1_4_small_space_walk_approx G r hε0 hε1 hpos
  refine ⟨K, Gz, hK, hdeg, fun S hvol => ?_, fun p q hq => ⟨fun x => ?_, hsp p q⟩⟩
  · rw [conductance_eq_quadForm hpos r hvol, approxConductance_eq_quadForm hK hdeg hpos hvol]
    have hvol_pos : (0 : ℝ) < (volG G S : ℝ) := Nat.cast_pos.mpr hvol
    obtain ⟨hlo, hhi⟩ := hspec (sqrtInd G S)
    constructor
    · rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hvol_pos).mpr hlo
    · rw [← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hvol_pos).mpr hhi
  · rw [mrsv19ConductanceThresholdMachine_accepts_iff]
    set S := subsetOfIndicator x
    have hvol_eq : volG Gz S = K * volG G S := by
      unfold volG; simp_rw [hdeg, ← Finset.mul_sum]
    have hvol_pos_iff : 0 < volG Gz S ↔ 0 < volG G S := by
      rw [hvol_eq]
      exact ⟨fun h => Nat.pos_of_mul_pos_left h, fun h => Nat.mul_pos hK h⟩
    constructor
    · rintro ⟨hv, hthr⟩
      have hvG := hvol_pos_iff.mp hv
      exact ⟨hvG, (approxConductance_le_iff_int_threshold hK hq hdeg S hvG).mpr hthr⟩
    · rintro ⟨hvG, hle⟩
      exact ⟨hvol_pos_iff.mpr hvG, (approxConductance_le_iff_int_threshold hK hq hdeg S hvG).mp hle⟩

/-- **Random Walk Matrix Polynomial (`L_α(G) = I - ∑_{k=0}^{ℓ-1} α_k M^{k+1}`, Corollary 5.2,
`[MRSV19-P2-3]`):**
Normalized Laplacian of a convex combination of random walk powers `M^1, ..., M^ℓ`. -/
noncomputable def rwMatrixPoly {n ℓ : Nat} (G : UndirGraph n) (α : Fin ℓ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - ∑ k : Fin ℓ, α k • (normWalkMat G) ^ (k.1 + 1)

/-- Decomposition `L_α(G) = ∑ k, α_k • (I - M^{k+1})` whenever `∑ k, α_k = 1`. -/
theorem rwMatrixPoly_eq_sum {n ℓ : Nat} (G : UndirGraph n) {α : Fin ℓ → ℝ}
    (hsum : ∑ k : Fin ℓ, α k = 1) :
    rwMatrixPoly G α = ∑ k : Fin ℓ, α k • (1 - (normWalkMat G) ^ (k.1 + 1)) := by
  unfold rwMatrixPoly
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]

/-- **Corollary 5.2 (MRSV '19, `[MRSV19-P2-3]` — Small-Space Spectral Approximation of Random Walk
Matrix Polynomials):**
For every `G : UndirGraph n` with `HasPosDeg G`, degree bound `ℓ : Nat`, convex weights
`α : Fin ℓ → ℝ` (`∀ k, 0 ≤ α k` and `∑ k, α k = 1`), and `ε ∈ (0, 1)`, there exists a family of
graphs `G_k : UndirGraph n` (`k : Fin ℓ`) such that:
1. Their weighted normalized Laplacian `∑ k, α k • normLap (G_k)` is an `ε`-spectral approximation
   to `rwMatrixPoly G α = I - ∑ k, α k • M^{k+1}` (3-line consequence of Proposition 2.2 Part 4 +
   Theorem 1.4, with zero external entry-arithmetic black-boxes).
2. Every component `G_k` satisfies the `O(log N + (log ℓ) * log(1 / ε) + (log ℓ) * log log ℓ)`
   `SpaceMachine` space bound (since `k.1 + 1 ≤ ℓ`). -/
theorem corollary5_2_rw_matrix_poly {n ℓ : Nat} (G : UndirGraph n) {α : Fin ℓ → ℝ}
    (hα_nonneg : ∀ k : Fin ℓ, 0 ≤ α k) (hα_sum : ∑ k : Fin ℓ, α k = 1)
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) (hpos : HasPosDeg G) :
    ∃ (Ks : Fin ℓ → Nat) (Gs : Fin ℓ → UndirGraph n),
      (∀ k : Fin ℓ, 0 < Ks k ∧ ∀ v : Fin n, (Gs k).deg v = Ks k * G.deg v) ∧
      SpectralApprox ε (∑ k : Fin ℓ, α k • normLap (Gs k)) (rwMatrixPoly G α) ∧
      ∀ (k : Fin ℓ) (p q : Nat),
        (mrsv19ConductanceThresholdMachine (Gs k) p q).space ≤
          3 * Nat.log2 (totalDarts G + 2) +
            36000 * (Nat.log2 ℓ + 1) *
              (Nat.log2 (Nat.ceil ((1 : ℝ) / ε) + 3) + Nat.log2 (Nat.log2 ℓ + 2) + 1) + 50000 := by
  let invEps : Nat := Nat.ceil ((1 : ℝ) / ε) + 1
  have hinv : 1 ≤ invEps := by omega
  have hinv_pos : (0 : ℝ) < (invEps : ℝ) := Nat.cast_pos.mpr hinv
  have hinv_le : (1 : ℝ) / (invEps : ℝ) ≤ ε := by
    have hceil : (1 : ℝ) / ε ≤ (invEps : ℝ) := by
      have h1 : (1 : ℝ) / ε ≤ (Nat.ceil ((1 : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((1 : ℝ) / ε) : ℝ) ≤ (invEps : ℝ) := by
        exact_mod_cast (show Nat.ceil ((1 : ℝ) / ε) ≤ invEps by omega)
      exact h1.trans h2
    rw [div_le_iff₀ hinv_pos]
    have hmul := (div_le_iff₀ hε0).mp hceil
    linarith
  let Ks : Fin ℓ → Nat := fun k => alg41Mult G (k.1 + 1) invEps hpos
  let Gs : Fin ℓ → UndirGraph n := fun k => alg41Graph G (k.1 + 1) invEps hpos
  refine ⟨Ks, Gs, fun k => ⟨(alg41ScaledGraph G (k.1 + 1) invEps hpos).mult_pos,
      (alg41ScaledGraph G (k.1 + 1) invEps hpos).deg_eq⟩, ?_, fun k p q => ?_⟩
  · rw [rwMatrixPoly_eq_sum G hα_sum]
    refine prop2_2_finset_sum_smul Finset.univ α
      (fun k => normLap (Gs k))
      (fun k => 1 - (normWalkMat G) ^ (k.1 + 1))
      (fun k _ => hα_nonneg k) (fun k _ => ?_)
    have h45 := lemma4_5_alg41_spectralApprox G (k.1 + 1) hinv hpos
    have hpsd : ∀ v, 0 ≤ quadForm (1 - (normWalkMat G) ^ (k.1 + 1)) v :=
      (one_sub_normWalkMat_pow_isSymmPSD hpos (k.1 + 1)).2
    exact spectralApprox_mono hinv_le hpsd h45
  · have hsp := mrsv19ConductanceThresholdMachine_space_le G (k.1 + 1) invEps p q hpos
    have hk_le : k.1 + 1 ≤ ℓ := k.isLt
    have hlog_le : Nat.log2 (k.1 + 1) ≤ Nat.log2 ℓ := log2_mono hk_le
    have hloglog_le : Nat.log2 (Nat.log2 (k.1 + 1) + 2) ≤ Nat.log2 (Nat.log2 ℓ + 2) :=
      log2_mono (by omega)
    have hmul_le :
        (Nat.log2 (k.1 + 1) + 1) *
            (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 (k.1 + 1) + 2) + 1) ≤
          (Nat.log2 ℓ + 1) * (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 ℓ + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h36 :
        36000 * (Nat.log2 (k.1 + 1) + 1) *
            (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 (k.1 + 1) + 2) + 1) ≤
          36000 * (Nat.log2 ℓ + 1) * (Nat.log2 (invEps + 2) + Nat.log2 (Nat.log2 ℓ + 2) + 1) := by
      rw [Nat.mul_assoc 36000, Nat.mul_assoc 36000]
      exact Nat.mul_le_mul_left 36000 hmul_le
    have hstep := hsp.trans (Nat.add_le_add_right (Nat.add_le_add_left h36 _) 50000)
    have heq : invEps + 2 = Nat.ceil ((1 : ℝ) / ε) + 3 := rfl
    rwa [heq] at hstep

end ConductanceAndMatrixPolynomials

end PNP.MRSV19SmallSpaceWalkPowerTheorem
