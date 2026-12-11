/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AGORS20TiltedProductSomewhereExtCore
import PNP.GUV09CondenserAndExtractorTheorem
import PNP.Trev01NWExtractorTheorem

/-!
# Hamming-Ball Conditioning & Optimal `1 / ε²` Strong-Extractor Lower Bound (`AGORS '20`)

This module formalizes the Hamming-ball strong-extractor lower bound (`Theorem 4`) and zero-Stirling
Inverse Chernoff tail bound (`Lemma 2`) from Divesh Aggarwal, Siyao Guo, Maciej Obremski,
João Ribeiro, and Noah Stephens-Davidowitz (*"Extractor Lower Bounds, Revisited"*,
**APPROX/RANDOM 2020**, LIPIcs Vol. 176, Art. 1,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.1`, and full-proof **ECCC TR19-173**,
`https://eccc.weizmann.ac.il/report/2019/173/`):

1. **Hamming Distance & Exact Ball Volume (`Section 1`):**
   - `hammingDistBool a z`, `hammingBall t z`, and `hammingBallVol D t = ∑ j ≤ t, Nat.choose D j`.
   - Proves `(hammingBall t z).card = hammingBallVol D t` (`hammingBall_card_eq_vol`) by mapping
     `a ↦ {j | a j ≠ z j}` onto `powersetCard j Finset.univ`.
2. **Inlined Zero-Stirling Inverse Chernoff Bound (`Lemma 2`, `Section 2`):**
   - `agors20_inverse_chernoff_lemma2` (`[AGORS20-E5]`): for all `D : ℕ` and `γ : ℝ` with
     `0 < γ ≤ 1 / 2` and `6 ≤ γ² D` (so `D ≥ 24`), setting `t = ⌊(1 - γ) D / 2⌋`, proves
     `(hammingBallVol D t : ℝ) / 2 ^ D ≥ exp(-(9 / 2) * γ² * D)` without Stirling's formula,
     combining:
     - elementary central-binomial lower bound `4 ^ D ≤ 4 * D * Nat.choose D (D / 2) ^ 2`
       (`four_pow_le_four_mul_choose_half_sq`),
     - exact telescoping ratio `(r + 1) / (D - r) = (1 - u_r) / (1 + u_r)` with
       `u_r = (D - 2 r - 1) / (D + 1) ∈ [0, 3 / 4]`,
     - elementary concave calculus bound `(1 - x) / (1 + x) ≥ exp(-(7 / 2) x)` on `[0, 3 / 4]`,
     - and `s = ⌊√D / 6⌋ + 1` uniform terms near radius `t` (`29 / 12 < 9 / 2` margin).
3. **Hamming-Ball Averaging, `L₁` Bias, & `RT00` Strong-Extractor Bound (`Theorem 4`, `Section 3`):**
   - `hammingBall_averaging_lemma5` (`Lemma 5`): finds `z*` with
     `A(B_t(z*)) ≥ hammingBallVol D t / 2^D ≥ 2^{-g}`, producing an `(n, k)`-source `X` with
     `Ext(X) = P^{z*, t}` via `agors20_conditioning_lemma`.
   - `hammingBallCondDist_avg_tvDist_ge` (`Lemma 6`): proves directly for arbitrary center `z*`
     that `(∑ i, Δ(P_i; U₁)) ≥ D / 2 - t` using `sgnBool (z* i) * sgnBool (a i) = 1 - 2 * 1_{a_i ≠ z*_i}`.
   - `agors20_theorem4_rt00_strong_extractor_lb` (`Theorem 4`): for every `(k, ε)`-strong extractor
     with `k ≤ n`, `n - k ≥ 39`, and `ε < 1 / 2`, proves `0 < ε` and
     `D ≥ (ln 2 / 18) * (n - k) / ε²`.
4. **Live Upgrades of `GUV09` and `Trev01` Seed-Length Lower Bounds (`Section 4`):**
   - Bridges `GUV09CondenserAndExtractorTheorem.IsStrongExtractor` and
     `Trev01ReconstructionLemmaCore.IsStrongExtractor` (`1` or `r ≥ 1` output bits, `D = 2 ^ d`
     seeds) to `AGORS20.IsStrongExtractor`, establishing
     `2 ^ d ≥ (ln 2 / 18) * (n - k) / ε²` (`guv09_strong_extractor_rt00_seed_upgrade` and
     `trev01_strong_extractor_rt00_seed_upgrade`), adding the sharp `1 / ε²` dependence to
     `rtz_strong_extractor_seed_lower_bound` and `rts_seed_length_lower_bound`.
-/

set_option autoImplicit false

namespace PNP.AGORS20HammingBallStrongExtCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore hiding Dist
open PNP.AGORS20TiltedProductSomewhereExtCore

local notation "NZDist" => NisanZuckermanExtractorCore.Dist

/-! ## Section 1: Hamming Distance, Hamming Balls, & Exact Volume -/

section HammingGeometry

/-- Hamming distance between Boolean vectors `a, z : Fin D → Bool`. -/
def hammingDistBool {D : Nat} (a z : Fin D → Bool) : Nat :=
  (Finset.univ.filter fun j : Fin D => a j ≠ z j).card

/-- Hamming distance is symmetric. -/
theorem hammingDistBool_comm {D : Nat} (a z : Fin D → Bool) :
    hammingDistBool a z = hammingDistBool z a := by
  unfold hammingDistBool
  congr 1
  ext j
  simp [ne_comm]

/-- Hamming distance from a vector to itself is `0`. -/
@[simp] theorem hammingDistBool_self {D : Nat} (z : Fin D → Bool) :
    hammingDistBool z z = 0 := by
  simp [hammingDistBool]

/-- Hamming distance is at most `D`. -/
theorem hammingDistBool_le {D : Nat} (a z : Fin D → Bool) :
    hammingDistBool a z ≤ D := by
  unfold hammingDistBool
  calc
    (Finset.univ.filter fun j : Fin D => a j ≠ z j).card
        ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_filter_le _ _
    _ = D := by simp

/-- Closed Hamming ball `B_t(z)` of radius `t` centered at `z : Fin D → Bool`. -/
def hammingBall {D : Nat} (t : Nat) (z : Fin D → Bool) : Finset (Fin D → Bool) :=
  Finset.univ.filter fun a : Fin D → Bool => hammingDistBool a z ≤ t

/-- Membership characterization for `hammingBall`. -/
@[simp] theorem mem_hammingBall {D : Nat} {t : Nat} {z a : Fin D → Bool} :
    a ∈ hammingBall t z ↔ hammingDistBool a z ≤ t := by
  simp [hammingBall]

/-- Symmetry of membership: `a ∈ hammingBall t z ↔ z ∈ hammingBall t a`. -/
theorem mem_hammingBall_comm {D : Nat} (t : Nat) (a z : Fin D → Bool) :
    a ∈ hammingBall t z ↔ z ∈ hammingBall t a := by
  simp [mem_hammingBall, hammingDistBool_comm]

/-- Center `z` always lies in `hammingBall t z`. -/
theorem center_mem_hammingBall {D : Nat} (t : Nat) (z : Fin D → Bool) :
    z ∈ hammingBall t z := by
  simp [mem_hammingBall]

/-- Every Hamming ball `hammingBall t z` is nonempty. -/
theorem hammingBall_nonempty {D : Nat} (t : Nat) (z : Fin D → Bool) :
    (hammingBall t z).Nonempty :=
  ⟨z, center_mem_hammingBall t z⟩

/-- Hamming ball volume `V_t(D) = ∑_{j = 0}^{t} C(D, j)`. -/
def hammingBallVol (D t : Nat) : Nat :=
  ∑ j ∈ Finset.range (t + 1), Nat.choose D j

/-- Number of vectors at exact Hamming distance `j` from `z` equals `Nat.choose D j`. -/
theorem card_hammingSphere {D : Nat} (j : Nat) (z : Fin D → Bool) :
    (Finset.univ.filter fun a : Fin D → Bool => hammingDistBool a z = j).card = Nat.choose D j := by
  have hchoose : Nat.choose D j = ((Finset.univ : Finset (Fin D)).powersetCard j).card := by
    simp [Finset.card_powersetCard]
  rw [hchoose]
  refine Finset.card_bij
    (fun a _ => Finset.univ.filter fun i : Fin D => a i ≠ z i) ?_ ?_ ?_
  · intro a ha
    have hcard : (Finset.univ.filter fun i : Fin D => a i ≠ z i).card = j :=
      (Finset.mem_filter.mp ha).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
  · intro a₁ _ a₂ _ heq
    funext i
    have hiff : (a₁ i ≠ z i) ↔ (a₂ i ≠ z i) := by
      have hm := Finset.ext_iff.mp heq i
      simpa using hm
    cases hz : z i <;> cases h1 : a₁ i <;> cases h2 : a₂ i <;> simp_all
  · intro S hS
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    let a : Fin D → Bool := fun i => if i ∈ S then !z i else z i
    have hfilt : (Finset.univ.filter fun i : Fin D => a i ≠ z i) = S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi]
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, hfilt⟩
    unfold hammingDistBool
    rw [hfilt, hScard]

/-- Exact cardinality formula `(hammingBall t z).card = hammingBallVol D t`. -/
theorem hammingBall_card_eq_vol {D : Nat} (t : Nat) (z : Fin D → Bool) :
    (hammingBall t z).card = hammingBallVol D t := by
  have hpart : (hammingBall t z).card =
      ∑ j ∈ Finset.range (t + 1),
        (Finset.univ.filter fun a : Fin D → Bool => hammingDistBool a z = j).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun a : Fin D → Bool => hammingDistBool a z)
      (s := hammingBall t z) (t := Finset.range (t + 1))
      (fun a ha => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_hammingBall.mp ha)))
    rw [h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    ext a
    have hjle : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hammingBall]
    exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨heq ▸ hjle, heq⟩⟩
  rw [hpart]
  unfold hammingBallVol
  refine Finset.sum_congr rfl fun j _ => card_hammingSphere j z

/-- Volume `hammingBallVol D t` is strictly positive for all `D, t`. -/
theorem hammingBallVol_pos (D t : Nat) : 0 < hammingBallVol D t := by
  have h1 := hammingBall_card_eq_vol (D := D) t (fun _ => false)
  rw [← h1]
  exact Finset.card_pos.mpr (hammingBall_nonempty t (fun _ => false))

/-- Volume is bounded above by `2 ^ D`. -/
theorem hammingBallVol_le_two_pow (D t : Nat) : hammingBallVol D t ≤ 2 ^ D := by
  rw [← hammingBall_card_eq_vol t (fun _ => false)]
  calc
    (hammingBall t (fun _ => false)).card ≤ (Finset.univ : Finset (Fin D → Bool)).card :=
      Finset.card_filter_le _ _
    _ = 2 ^ D := by simp

end HammingGeometry

/-! ## Section 2: Inlined Zero-Stirling Inverse Chernoff Bound (`Lemma 2`, `[AGORS20-E5]`) -/

section InverseChernoff

/-- Twice-half binomial recurrence: `(M + 1) * C(2 M + 2, M + 1) = 2 * (2 M + 1) * C(2 M, M)`. -/
private lemma succ_mul_choose_two_succ (M : Nat) :
    (M + 1) * Nat.choose (2 * M + 2) (M + 1) = 2 * (2 * M + 1) * Nat.choose (2 * M) M := by
  have h1 : (2 * M + 2) * Nat.choose (2 * M + 1) M =
      Nat.choose (2 * M + 2) (M + 1) * (M + 1) := by
    simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (2 * M + 1) M
  have h2 : (2 * M + 1) * Nat.choose (2 * M) M =
      Nat.choose (2 * M + 1) (M + 1) * (M + 1) :=
    Nat.add_one_mul_choose_eq (2 * M) M
  have hsymm : Nat.choose (2 * M + 1) (M + 1) = Nat.choose (2 * M + 1) M := by
    have h := Nat.choose_symm (show M + 1 ≤ 2 * M + 1 by omega)
    rw [show 2 * M + 1 - (M + 1) = M by omega] at h
    exact h.symm
  rw [hsymm] at h2
  have hmul : (M + 1) * ((M + 1) * Nat.choose (2 * M + 2) (M + 1)) =
      (M + 1) * (2 * (2 * M + 1) * Nat.choose (2 * M) M) := by
    calc
      (M + 1) * ((M + 1) * Nat.choose (2 * M + 2) (M + 1))
          = (M + 1) * (Nat.choose (2 * M + 2) (M + 1) * (M + 1)) := by ring
      _ = (M + 1) * ((2 * M + 2) * Nat.choose (2 * M + 1) M) := by rw [← h1]
      _ = (2 * M + 2) * (Nat.choose (2 * M + 1) M * (M + 1)) := by ring
      _ = (2 * M + 2) * ((2 * M + 1) * Nat.choose (2 * M) M) := by rw [← h2]
      _ = (M + 1) * (2 * (2 * M + 1) * Nat.choose (2 * M) M) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos M) hmul

/-- Central-binomial squared bound for even `2 M` (`M ≥ 1`): `4 ^ (2 M) ≤ 4 M * C(2 M, M)^2`. -/
private lemma four_pow_two_mul_le : ∀ M : Nat, 1 ≤ M →
    4 ^ (2 * M) ≤ 4 * M * (Nat.choose (2 * M) M) ^ 2
  | 0, h => by omega
  | 1, _ => by norm_num
  | M + 2, _ => by
      have ih := four_pow_two_mul_le (M + 1) (by omega)
      set N := M + 1
      have hrec : (N + 1) * Nat.choose (2 * N + 2) (N + 1) = 2 * (2 * N + 1) * Nat.choose (2 * N) N :=
        succ_mul_choose_two_succ N
      have hscaled : 4 ^ (2 * N + 2) * (N + 1) ^ 2 ≤
          (4 * (N + 1) * (Nat.choose (2 * N + 2) (N + 1)) ^ 2) * (N + 1) ^ 2 := by
        have hpow : 4 ^ (2 * N + 2) * (N + 1) ^ 2 = 16 * (N + 1) ^ 2 * 4 ^ (2 * N) := by
          rw [Nat.pow_add]; ring
        have hstep : 16 * (N + 1) ^ 2 * 4 ^ (2 * N) ≤
            16 * (N + 1) ^ 2 * (4 * N * (Nat.choose (2 * N) N) ^ 2) :=
          Nat.mul_le_mul_left _ ih
        have h4n : 4 * N * (N + 1) ≤ (2 * N + 1) ^ 2 := by nlinarith
        have hcmp_exact : 16 * (N + 1) ^ 2 * (4 * N * (Nat.choose (2 * N) N) ^ 2) ≤
            (4 * (N + 1) * (Nat.choose (2 * N + 2) (N + 1)) ^ 2) * (N + 1) ^ 2 := by
          have hrhs : (4 * (N + 1) * (Nat.choose (2 * N + 2) (N + 1)) ^ 2) * (N + 1) ^ 2 =
              4 * (N + 1) * ((N + 1) * Nat.choose (2 * N + 2) (N + 1)) ^ 2 := by ring
          rw [hrhs, hrec]
          have h16 : 4 * (N + 1) * (2 * (2 * N + 1) * Nat.choose (2 * N) N) ^ 2 =
              (16 * (N + 1) * (2 * N + 1) ^ 2) * (Nat.choose (2 * N) N) ^ 2 := by ring
          rw [h16]
          have hleft : 16 * (N + 1) ^ 2 * (4 * N * (Nat.choose (2 * N) N) ^ 2) =
              (16 * (N + 1) * (4 * N * (N + 1))) * (Nat.choose (2 * N) N) ^ 2 := by ring
          rw [hleft]
          nlinarith
        exact le_trans (le_trans (le_of_eq hpow) hstep) hcmp_exact
      have hpos : 0 < (N + 1) ^ 2 := by positivity
      have hres := Nat.le_of_mul_le_mul_right hscaled hpos
      simpa [N, show 2 * (M + 2) = 2 * (M + 1) + 2 by omega, Nat.add_assoc] using hres

/-- Elementary zero-Stirling central-binomial bound for every `D ≥ 1`:
`4 ^ D ≤ 4 * D * (Nat.choose D (D / 2)) ^ 2`. -/
theorem four_pow_le_four_mul_choose_half_sq {D : Nat} (hD : 1 ≤ D) :
    4 ^ D ≤ 4 * D * (Nat.choose D (D / 2)) ^ 2 := by
  rcases Nat.even_or_odd D with ⟨M, rfl⟩ | ⟨M, rfl⟩
  · have hM : 1 ≤ M := by omega
    have h1 := four_pow_two_mul_le M hM
    have hhalf : (M + M) / 2 = M := by omega
    have h2 : 2 * M = M + M := by omega
    rw [hhalf, ← h2]
    nlinarith
  · by_cases hM0 : M = 0
    · subst hM0; norm_num
    · have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have ih := four_pow_two_mul_le M hM
      have hhalf : (2 * M + 1) / 2 = M := by omega
      rw [hhalf]
      have hrel : (M + 1) * Nat.choose (2 * M + 1) M = (2 * M + 1) * Nat.choose (2 * M) M := by
        have h := Nat.add_one_mul_choose_eq (2 * M) M
        have hsym : Nat.choose (2 * M + 1) (M + 1) = Nat.choose (2 * M + 1) M := by
          have hs := Nat.choose_symm (show M + 1 ≤ 2 * M + 1 by omega)
          rw [show 2 * M + 1 - (M + 1) = M by omega] at hs
          exact hs.symm
        rw [hsym] at h
        linarith
      have hscaled : 4 ^ (2 * M + 1) * (M + 1) ^ 2 ≤
          (4 * (2 * M + 1) * (Nat.choose (2 * M + 1) M) ^ 2) * (M + 1) ^ 2 := by
        have hrhs : (4 * (2 * M + 1) * (Nat.choose (2 * M + 1) M) ^ 2) * (M + 1) ^ 2 =
            4 * (2 * M + 1) * ((M + 1) * Nat.choose (2 * M + 1) M) ^ 2 := by ring
        rw [hrhs, hrel]
        have hpow : 4 ^ (2 * M + 1) * (M + 1) ^ 2 = 4 * (M + 1) ^ 2 * 4 ^ (2 * M) := by
          rw [Nat.pow_succ]; ring
        have h1 : 4 * (M + 1) ^ 2 * 4 ^ (2 * M) ≤
            4 * (M + 1) ^ 2 * (4 * M * (Nat.choose (2 * M) M) ^ 2) := Nat.mul_le_mul_left _ ih
        have hpoly : 4 * M * (M + 1) ^ 2 ≤ (2 * M + 1) ^ 3 := by nlinarith
        calc
          4 ^ (2 * M + 1) * (M + 1) ^ 2 = 4 * (M + 1) ^ 2 * 4 ^ (2 * M) := hpow
          _ ≤ 4 * (M + 1) ^ 2 * (4 * M * (Nat.choose (2 * M) M) ^ 2) := h1
          _ = 4 * (4 * M * (M + 1) ^ 2) * (Nat.choose (2 * M) M) ^ 2 := by ring
          _ ≤ 4 * (2 * M + 1) ^ 3 * (Nat.choose (2 * M) M) ^ 2 := by nlinarith
          _ = 4 * (2 * M + 1) * ((2 * M + 1) * Nat.choose (2 * M) M) ^ 2 := by ring
      have hpos : 0 < (M + 1) ^ 2 := by positivity
      exact Nat.le_of_mul_le_mul_right hscaled hpos

/-- Real form of `four_pow_le_four_mul_choose_half_sq`:
`1 / (2 * Real.sqrt D) ≤ (Nat.choose D (D / 2) : ℝ) / (2 : ℝ) ^ D`. -/
theorem choose_half_div_two_pow_ge {D : Nat} (hD : 1 ≤ D) :
    1 / (2 * Real.sqrt (D : ℝ)) ≤ (Nat.choose D (D / 2) : ℝ) / (2 : ℝ) ^ D := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hden_pos : 0 < 2 * Real.sqrt (D : ℝ) := by positivity
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  rw [div_le_div_iff₀ hden_pos h2pow_pos]
  have hnat : (4 : ℝ) ^ D ≤ 4 * (D : ℝ) * ((Nat.choose D (D / 2) : ℝ)) ^ 2 := by
    exact_mod_cast four_pow_le_four_mul_choose_half_sq hD
  have h4pow : ((2 : ℝ) ^ D) ^ 2 = (4 : ℝ) ^ D := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hrhs_sq : (2 * Real.sqrt (D : ℝ) * (Nat.choose D (D / 2) : ℝ)) ^ 2 =
      4 * (D : ℝ) * (Nat.choose D (D / 2) : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hD_pos)]
    norm_num
  have hsq : ((2 : ℝ) ^ D) ^ 2 ≤ (2 * Real.sqrt (D : ℝ) * (Nat.choose D (D / 2) : ℝ)) ^ 2 := by
    linarith
  have hle : (2 : ℝ) ^ D ≤ 2 * Real.sqrt (D : ℝ) * (Nat.choose D (D / 2) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hlt2 : (2 * Real.sqrt (D : ℝ) * (Nat.choose D (D / 2) : ℝ)) ^ 2 < ((2 : ℝ) ^ D) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith
  linarith

private lemma choose_mul_sub_eq_choose_succ (D m : Nat) (hm : m < D) :
    Nat.choose D m * (D - m) = Nat.choose D (m + 1) * (m + 1) := by
  have h1 : D = (D - 1) + 1 := by omega
  have hrel1 := Nat.add_one_mul_choose_eq (D - 1) m
  have hrel2 : D * Nat.choose (D - 1) m = Nat.choose D (m + 1) * (m + 1) := by
    simpa [← h1] using hrel1
  have hrel3 := Nat.add_one_mul_choose_eq (D - 1) (D - 1 - m)
  have hsub1 : D - 1 - m + 1 = D - m := by omega
  have hsym1 : Nat.choose (D - 1) (D - 1 - m) = Nat.choose (D - 1) m :=
    Nat.choose_symm (show m ≤ D - 1 by omega)
  have hsym2 : Nat.choose D (D - m) = Nat.choose D m :=
    Nat.choose_symm (show m ≤ D by omega)
  rw [← h1] at hrel3
  rw [hsub1, hsym1, hsym2] at hrel3
  rw [← hrel2]
  have hleft : D * Nat.choose (D - 1) m = Nat.choose D m * (D - m) := by
    simpa [← h1] using hrel3
  exact hleft.symm

/-- Exact binomial monotonicity on `[0, D / 2]`: for `i ≤ j ≤ D / 2`,
`Nat.choose D i ≤ Nat.choose D j`. -/
theorem choose_mono_le_half (D : Nat) : ∀ {i j : Nat}, i ≤ j → j ≤ D / 2 →
    Nat.choose D i ≤ Nat.choose D j := by
  intro i j hij hj
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
      have hstep : Nat.choose D m ≤ Nat.choose D (m + 1) := by
        have hsucc := choose_mul_sub_eq_choose_succ D m (by omega)
        have hcmp : m + 1 ≤ D - m := by omega
        have hm1 : 0 < m + 1 := Nat.succ_pos m
        have hmul : Nat.choose D m * (m + 1) ≤ Nat.choose D (m + 1) * (m + 1) := by
          calc
            Nat.choose D m * (m + 1) ≤ Nat.choose D m * (D - m) := Nat.mul_le_mul_left _ hcmp
            _ = Nat.choose D (m + 1) * (m + 1) := hsucc
        exact Nat.le_of_mul_le_mul_right hmul hm1
      exact le_trans (ih (by omega)) hstep

/-- Exact rational/real binomial step ratio identity for `r < D`:
`(Nat.choose D r : ℝ) = (Nat.choose D (r + 1) : ℝ) * ((r + 1 : ℝ) / (D - r : ℝ))`. -/
private lemma choose_ratio_step_real {D r : Nat} (hr : r < D) :
    (Nat.choose D r : ℝ) =
      (Nat.choose D (r + 1) : ℝ) * (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ)) := by
  have hrel := choose_mul_sub_eq_choose_succ D r hr
  have hrelR : (Nat.choose D r : ℝ) * ((D - r : ℕ) : ℝ) =
      (Nat.choose D (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hrel
  have hDr_pos : (0 : ℝ) < ((D - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_div_assoc, eq_div_iff (ne_of_gt hDr_pos)]
  exact hrelR

/-- Telescoping binomial ratio over `[i, M]` (`i ≤ M ≤ D`):
`(Nat.choose D i : ℝ) = (Nat.choose D M : ℝ) * ∏ r ∈ Finset.Ico i M, ((r + 1 : ℝ) / (D - r))`. -/
private lemma choose_eq_choose_mul_prod_Ico (D i M : Nat) (hi : i ≤ M) (hM : M ≤ D) :
    (Nat.choose D i : ℝ) =
      (Nat.choose D M : ℝ) *
        ∏ r ∈ Finset.Ico i M, (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ)) := by
  induction hi with
  | refl => simp
  | @step m hm ih =>
      have him : i ≤ m := hm
      rw [Finset.prod_Ico_succ_top him]
      have hstep := choose_ratio_step_real (by omega : m < D)
      have hprev := ih (by omega)
      calc
        (Nat.choose D i : ℝ)
            = (Nat.choose D m : ℝ) * ∏ r ∈ Finset.Ico i m, (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ)) := hprev
        _ = ((Nat.choose D (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) / ((D - m : ℕ) : ℝ))) *
              ∏ r ∈ Finset.Ico i m, (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ)) := by rw [← hstep]
        _ = (Nat.choose D (m + 1) : ℝ) *
              ((∏ r ∈ Finset.Ico i m, (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ))) *
                (((m + 1 : ℕ) : ℝ) / ((D - m : ℕ) : ℝ))) := by ring

/-- Exact algebraic identity converting binomial step ratios `(r + 1) / (D - r)` to `(1 - u) / (1 + u)`
for `u = (D - 2 * r - 1 : ℝ) / (D + 1)`. -/
private lemma choose_step_ratio_eq_one_sub_div_one_add {D r : Nat} (hr : 2 * r < D) :
    let u : ℝ := ((D : ℝ) - 2 * (r : ℝ) - 1) / ((D : ℝ) + 1)
    (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ)) = (1 - u) / (1 + u) := by
  intro u
  have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
  have hDr : ((D - r : ℕ) : ℝ) = (D : ℝ) - (r : ℝ) := by
    have hle : r ≤ D := by omega
    rw [Nat.cast_sub hle]
  have hDr_ne : (D : ℝ) - (r : ℝ) ≠ 0 := by
    have hrR : 2 * (r : ℝ) < (D : ℝ) := by exact_mod_cast hr
    linarith
  have h1pu_eq : 1 + u = (2 * ((D : ℝ) - (r : ℝ))) / ((D : ℝ) + 1) := by
    dsimp only [u]
    field_simp [hD1]
    ring
  have h1mu_eq : 1 - u = (2 * ((r : ℝ) + 1)) / ((D : ℝ) + 1) := by
    dsimp only [u]
    field_simp [hD1]
    ring
  rw [hDr, h1mu_eq, h1pu_eq]
  push_cast
  field_simp [hD1, hDr_ne]

/-- Elementary calculus inequality: on `[0, 3 / 4]`,
`Real.exp (-(7 / 2 : ℝ) * x) ≤ (1 - x) / (1 + x)` (proved via `f'(x) = (3 - 7 x²) / (2(1 - x²))`,
split at `√(3 / 7)`, and `exp 1 ≥ 5 / 2` giving `exp(21 / 8) > 7`). -/
theorem exp_neg_seven_halves_le_one_sub_div_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 4) :
    Real.exp (-(7 / 2 : ℝ) * x) ≤ (1 - x) / (1 + x) := by
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  have hquo_pos : 0 < (1 - x) / (1 + x) := div_pos h1mx_pos h1px_pos
  rw [← Real.exp_log hquo_pos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (ne_of_gt h1mx_pos) (ne_of_gt h1px_pos)]
  let f : ℝ → ℝ := fun y => Real.log (1 - y) - Real.log (1 + y) + 7 / 2 * y
  let f' : ℝ → ℝ := fun y => (3 - 7 * y ^ 2) / (2 * (1 - y ^ 2))
  have hf_deriv : ∀ y ∈ Set.Icc (0 : ℝ) (3 / 4), HasDerivAt f (f' y) y := by
    intro y hy
    have hmy : 1 - y ≠ 0 := by linarith [hy.2]
    have hpy : 1 + y ≠ 0 := by linarith [hy.1]
    have hd_my : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
    have hd_log1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - y)) y := by
      simpa using hd_my.log hmy
    have hd_py : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
    have hd_log2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + y)) y := by
      simpa using hd_py.log hpy
    have hd_lin : HasDerivAt (fun t : ℝ => 7 / 2 * t) (7 / 2) y := by
      simpa using (hasDerivAt_id y).const_mul (7 / 2 : ℝ)
    have htot := (hd_log1.sub hd_log2).add hd_lin
    have hsq : 1 - y ^ 2 ≠ 0 := by
      have : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
      rw [this]
      exact mul_ne_zero hmy hpy
    have hval : -1 / (1 - y) - 1 / (1 + y) + 7 / 2 = f' y := by
      dsimp only [f']
      field_simp [hmy, hpy, hsq]
      ring
    convert htot using 1
    exact hval.symm
  let x₀ : ℝ := Real.sqrt (3 / 7)
  have hx₀_pos : 0 ≤ x₀ := Real.sqrt_nonneg _
  have hx₀_sq : x₀ ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  have hx₀_le : x₀ ≤ 3 / 4 := by
    have hsq : x₀ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [hx₀_sq]; norm_num
    nlinarith [sq_nonneg (3 / 4 - x₀)]
  have hgoal : 0 ≤ f x := by
    by_cases hx_le : x ≤ x₀
    · have hmono : MonotoneOn f (Set.Icc 0 x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀) ?_ ?_ ?_
        · intro y hy
          exact (hf_deriv y ⟨hy.1, le_trans hy.2 hx₀_le⟩).continuousAt.continuousWithinAt
        · intro y hy
          have hy' : y ∈ Set.Icc (0 : ℝ) x₀ := interior_subset hy
          exact (hf_deriv y ⟨hy'.1, le_trans hy'.2 hx₀_le⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' : y ∈ Set.Icc (0 : ℝ) x₀ := interior_subset hy
          rw [(hf_deriv y ⟨hy'.1, le_trans hy'.2 hx₀_le⟩).deriv]
          dsimp only [f']
          have hnum : 0 ≤ 3 - 7 * y ^ 2 := by
            have hy_sq : y ^ 2 ≤ x₀ ^ 2 := sq_le_sq' (by linarith [hy'.1, hx₀_pos]) hy'.2
            linarith
          have hden : 0 < 2 * (1 - y ^ 2) := by
            have hy1 : y < 1 := by linarith [le_trans hy'.2 hx₀_le]
            nlinarith [hy'.1]
          exact div_nonneg hnum (le_of_lt hden)
      have hf0 : f 0 = 0 := by simp [f]
      rw [← hf0]
      exact hmono ⟨le_rfl, hx₀_pos⟩ ⟨hx0, hx_le⟩ hx0
    · have hx_ge : x₀ ≤ x := le_of_not_ge hx_le
      have hanti : AntitoneOn f (Set.Icc x₀ (3 / 4)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ (3 / 4)) ?_ ?_ ?_
        · intro y hy
          exact (hf_deriv y ⟨le_trans hx₀_pos hy.1, hy.2⟩).continuousAt.continuousWithinAt
        · intro y hy
          have hy' : y ∈ Set.Icc x₀ (3 / 4) := interior_subset hy
          exact (hf_deriv y ⟨le_trans hx₀_pos hy'.1, hy'.2⟩).differentiableAt.differentiableWithinAt
        · intro y hy
          have hy' : y ∈ Set.Icc x₀ (3 / 4) := interior_subset hy
          rw [(hf_deriv y ⟨le_trans hx₀_pos hy'.1, hy'.2⟩).deriv]
          dsimp only [f']
          have hnum : 3 - 7 * y ^ 2 ≤ 0 := by
            have hy_sq : x₀ ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [hx₀_pos, hy'.1]) hy'.1
            linarith
          have hden : 0 < 2 * (1 - y ^ 2) := by
            have hy0 : 0 ≤ y := le_trans hx₀_pos hy'.1
            nlinarith [hy'.2]
          exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
      have hf_end : 0 ≤ f (3 / 4) := by
        dsimp only [f]
        have he1_ge : (5 : ℝ) / 2 ≤ Real.exp 1 := by
          have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at hsum
          norm_num at hsum
          linarith
        have h7_lt : (7 : ℝ) ≤ Real.exp (21 / 8) := by
          have h8 : (7 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 21 := by
            have hpow : ((5 : ℝ) / 2) ^ 21 ≤ (Real.exp 1) ^ 21 :=
              pow_le_pow_left₀ (by norm_num) he1_ge 21
            have h57 : (7 : ℝ) ^ 8 ≤ ((5 : ℝ) / 2) ^ 21 := by norm_num
            exact le_trans h57 hpow
          have he8 : (Real.exp (21 / 8)) ^ 8 = (Real.exp 1) ^ 21 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            congr 1; norm_num
          rw [← he8] at h8
          by_contra hlt
          push Not at hlt
          have hlt8 : (Real.exp (21 / 8)) ^ 8 < (7 : ℝ) ^ 8 :=
            pow_lt_pow_left₀ hlt (le_of_lt (Real.exp_pos _)) (by norm_num)
          linarith
        have hlog7 : Real.log 7 ≤ 21 / 8 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          exact h7_lt
        have hdiff : Real.log (1 - (3 / 4 : ℝ)) - Real.log (1 + (3 / 4 : ℝ)) = -Real.log 7 := by
          rw [show (1 - (3 / 4 : ℝ)) = (1 : ℝ) / 4 by norm_num,
              show (1 + (3 / 4 : ℝ)) = (7 : ℝ) / 4 by norm_num,
              ← Real.log_div (by norm_num) (by norm_num),
              show ((1 : ℝ) / 4) / ((7 : ℝ) / 4) = (7 : ℝ)⁻¹ by norm_num,
              Real.log_inv]
        linarith
      exact le_trans hf_end (hanti ⟨hx_ge, hx1⟩ ⟨hx₀_le, le_rfl⟩ hx1)
  dsimp only [f] at hgoal
  linarith

/-- Helper sum identity: `∑ j ∈ Finset.range K, 2 * (j + 1) = K * (K + 1)`. -/
private lemma sum_two_mul_succ_range : ∀ K : Nat,
    ∑ j ∈ Finset.range K, 2 * (j + 1) = K * (K + 1)
  | 0 => by simp
  | K + 1 => by
      rw [Finset.sum_range_succ, sum_two_mul_succ_range K]
      ring

/-- Upper bound `4 * Nat.sqrt D ≤ D` for all `D ≥ 16`. -/
private lemma four_mul_sqrt_le {D : Nat} (hD : 16 ≤ D) : 4 * Nat.sqrt D ≤ D := by
  have hsq : (4 * Nat.sqrt D) ^ 2 ≤ D ^ 2 := by
    have hs := Nat.sqrt_le D
    calc
      (4 * Nat.sqrt D) ^ 2 = 16 * (Nat.sqrt D * Nat.sqrt D) := by ring
      _ ≤ 16 * D := Nat.mul_le_mul_left 16 hs
      _ ≤ D * D := Nat.mul_le_mul_right D hD
      _ = D ^ 2 := by ring
  nlinarith

/-- **`Lemma 2` (Zero-Stirling Inverse Chernoff Bound, `[AGORS20-E5]`):**
For all `D : ℕ` and `γ : ℝ` with `0 < γ ≤ 1 / 2` and `6 ≤ γ² * D` (which implies `D ≥ 24`),
setting `t = Nat.floor ((1 - γ) * D / 2)`,
`exp(-(9 / 2) * γ² * D) ≤ (hammingBallVol D t : ℝ) / 2 ^ D`. -/
theorem agors20_inverse_chernoff_lemma2 (D : Nat) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hDγ : 6 ≤ γ ^ 2 * (D : ℝ)) :
    let t := Nat.floor ((1 - γ) * (D : ℝ) / 2)
    Real.exp (-(9 / 2 : ℝ) * γ ^ 2 * (D : ℝ)) ≤ (hammingBallVol D t : ℝ) / (2 : ℝ) ^ D := by
  intro t
  have hγsq_le : γ ^ 2 ≤ 1 / 4 := by nlinarith
  have hD_ge24_R : (24 : ℝ) ≤ (D : ℝ) := by nlinarith
  have hD_ge24 : 24 ≤ D := by exact_mod_cast hD_ge24_R
  have hD_pos : 1 ≤ D := by omega
  have hD_posR : (0 : ℝ) < (D : ℝ) := by linarith
  have hγD_ge12 : 12 ≤ γ * (D : ℝ) := by
    have hmul : 6 ≤ (1 / 2 : ℝ) * (γ * (D : ℝ)) := by nlinarith
    linarith
  let M : Nat := D / 2
  have hM_eq : 2 * M ≤ D ∧ D ≤ 2 * M + 1 := ⟨by omega, by omega⟩
  have hM_le_D : M ≤ D := by omega
  have h1mg_pos : 0 < (1 - γ) * (D : ℝ) / 2 := by nlinarith
  have ht_lt_add : (1 - γ) * (D : ℝ) / 2 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht_le_real : (t : ℝ) ≤ (1 - γ) * (D : ℝ) / 2 := Nat.floor_le (le_of_lt h1mg_pos)
  have ht_lt_M : t < M := by
    have ht_le_sub : (t : ℝ) ≤ (D : ℝ) / 2 - 6 := by nlinarith
    have hM_ge : (D : ℝ) / 2 - 1 / 2 ≤ (M : ℝ) := by
      have h2m : D ≤ 2 * M + 1 := hM_eq.2
      have h2mR : (D : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast h2m
      linarith
    have hltR : (t : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast hltR
  let s : Nat := Nat.sqrt D / 6 + 1
  have hs_pos : 1 ≤ s := by omega
  have hsqrt_le : 4 * Nat.sqrt D ≤ D := four_mul_sqrt_le (by omega)
  have hs_le_t1 : s ≤ t + 1 := by
    have h1 : (D : ℝ) / 4 ≤ (1 - γ) * (D : ℝ) / 2 := by nlinarith
    have h2 : (D : ℝ) / 4 < (t : ℝ) + 1 := lt_of_le_of_lt h1 ht_lt_add
    have h3 : (s : ℝ) ≤ (Nat.sqrt D : ℝ) / 6 + 1 := by
      have hdiv : 6 * (Nat.sqrt D / 6) ≤ Nat.sqrt D := Nat.mul_div_le _ _
      have hdivR : 6 * ((Nat.sqrt D / 6 : ℕ) : ℝ) ≤ (Nat.sqrt D : ℝ) := by exact_mod_cast hdiv
      dsimp only [s]
      push_cast
      linarith
    have hsqrtR : (Nat.sqrt D : ℝ) ≤ (D : ℝ) / 4 := by
      have h4R : 4 * (Nat.sqrt D : ℝ) ≤ (D : ℝ) := by exact_mod_cast hsqrt_le
      linarith
    have hs_lt : (s : ℝ) < (t : ℝ) + 1 := by linarith
    exact Nat.le_of_lt (by exact_mod_cast hs_lt)
  have h6s_le_γD : 6 * (s : ℝ) ≤ γ * (D : ℝ) := by
    have h6s_nat : 6 * s ≤ Nat.sqrt D + 6 := by
      have hdiv : 6 * (Nat.sqrt D / 6) ≤ Nat.sqrt D := Nat.mul_div_le _ _
      dsimp only [s]
      omega
    have hsq_step : (Nat.sqrt D + 6 : ℝ) ^ 2 ≤ 6 * (D : ℝ) := by
      have hsqrt_sq : (Nat.sqrt D : ℝ) ^ 2 ≤ (D : ℝ) := by
        have hs : Nat.sqrt D * Nat.sqrt D ≤ D := Nat.sqrt_le D
        have hsR : (Nat.sqrt D : ℝ) * (Nat.sqrt D : ℝ) ≤ (D : ℝ) := by exact_mod_cast hs
        linarith [show (Nat.sqrt D : ℝ) ^ 2 = (Nat.sqrt D : ℝ) * (Nat.sqrt D : ℝ) by ring]
      have h4R : 4 * (Nat.sqrt D : ℝ) ≤ (D : ℝ) := by exact_mod_cast hsqrt_le
      nlinarith
    have h6sR : (6 * (s : ℝ)) ≤ (Nat.sqrt D : ℝ) + 6 := by exact_mod_cast h6s_nat
    have hsq : (6 * (s : ℝ)) ^ 2 ≤ (γ * (D : ℝ)) ^ 2 := by
      calc
        (6 * (s : ℝ)) ^ 2 ≤ ((Nat.sqrt D : ℝ) + 6) ^ 2 := pow_le_pow_left₀ (by positivity) h6sR 2
        _ ≤ 6 * (D : ℝ) := hsq_step
        _ ≤ (γ ^ 2 * (D : ℝ)) * (D : ℝ) := mul_le_mul_of_nonneg_right hDγ (le_of_lt hD_posR)
        _ = (γ * (D : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg (γ * (D : ℝ) - 6 * (s : ℝ))]
  let i : Nat := t + 1 - s
  have hi_le_t : i ≤ t := by omega
  have hi_lt_M : i < M := lt_of_le_of_lt hi_le_t ht_lt_M
  have hi_le_M : i ≤ M := le_of_lt hi_lt_M
  -- Step 1: lower bound `hammingBallVol D t` by `s` terms each `≥ Nat.choose D i`.
  have hvol_ge : s * Nat.choose D i ≤ hammingBallVol D t := by
    have hsub : Finset.Icc i t ⊆ Finset.range (t + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    have hcard_icc : (Finset.Icc i t).card = s := by
      rw [Nat.card_Icc]
      omega
    calc
      s * Nat.choose D i = ∑ _j ∈ Finset.Icc i t, Nat.choose D i := by
            rw [Finset.sum_const, smul_eq_mul, hcard_icc]
      _ ≤ ∑ j ∈ Finset.Icc i t, Nat.choose D j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj1 := (Finset.mem_Icc.mp hj).1
            have hj2 := (Finset.mem_Icc.mp hj).2
            exact choose_mono_le_half D hj1 (le_trans hj2 (le_of_lt ht_lt_M))
      _ ≤ ∑ j ∈ Finset.range (t + 1), Nat.choose D j :=
            Finset.sum_le_sum_of_subset hsub
  have hvol_geR : ((s : ℝ) * (Nat.choose D i : ℝ)) / (2 : ℝ) ^ D ≤
      (hammingBallVol D t : ℝ) / (2 : ℝ) ^ D :=
    div_le_div_of_nonneg_right (by exact_mod_cast hvol_ge) (by positivity)
  -- Step 2: expand `Nat.choose D i / Nat.choose D M` via telescoping ratios.
  have htele := choose_eq_choose_mul_prod_Ico D i M hi_le_M hM_le_D
  let u : Nat → ℝ := fun r => ((D : ℝ) - 2 * (r : ℝ) - 1) / ((D : ℝ) + 1)
  have hu_bounds : ∀ r ∈ Finset.Ico i M, 0 ≤ u r ∧ u r ≤ 3 / 4 := by
    intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hir, hrM⟩
    have h2r : 2 * r < D := by omega
    have hu0 : 0 ≤ u r := by
      dsimp only [u]
      have hrR : 2 * (r : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ D by omega)
      exact div_nonneg (by linarith) (by positivity)
    have hu34 : u r ≤ 3 / 4 := by
      dsimp only [u]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (D : ℝ) + 1)]
      have hiR : (1 - γ) * (D : ℝ) / 2 - (s : ℝ) < (i : ℝ) := by
        have his : (i : ℝ) + (s : ℝ) = (t : ℝ) + 1 := by exact_mod_cast (show i + s = t + 1 by omega)
        linarith
      have hrR : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hir
      have h2s : 2 * (s : ℝ) ≤ γ * (D : ℝ) / 3 := by linarith
      have hγD_half : γ * (D : ℝ) ≤ (D : ℝ) / 2 := by nlinarith
      linarith
    exact ⟨hu0, hu34⟩
  have hprod_ge : Real.exp (-(7 / 2 : ℝ) * ∑ r ∈ Finset.Ico i M, u r) ≤
      ∏ r ∈ Finset.Ico i M, (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun r _ => le_of_lt (Real.exp_pos _)) fun r hr => ?_
    have hrM : r < M := (Finset.mem_Ico.mp hr).2
    have h2r : 2 * r < D := by omega
    rw [choose_step_ratio_eq_one_sub_div_one_add h2r]
    exact exp_neg_seven_halves_le_one_sub_div_one_add (hu_bounds r hr).1 (hu_bounds r hr).2
  -- Step 3: bound `∑ r ∈ Finset.Ico i M, u r ≤ (1 / 2) * γ² * D`.
  let K : Nat := M - i
  have hsum_u_le : ∑ r ∈ Finset.Ico i M, u r ≤ (1 / 2 : ℝ) * γ ^ 2 * (D : ℝ) := by
    have hterm_le : ∀ r ∈ Finset.Ico i M, u r ≤ 2 * ((M - r : ℕ) : ℝ) / (D : ℝ) := by
      intro r hr
      have hrM : r < M := (Finset.mem_Ico.mp hr).2
      have h2r : 2 * r < D := by omega
      have hnum0 : 0 ≤ (D : ℝ) - 2 * (r : ℝ) - 1 := by
        have hrR : 2 * (r : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ D by omega)
        linarith
      have hden : (D : ℝ) ≤ (D : ℝ) + 1 := by linarith
      have h1 : u r ≤ ((D : ℝ) - 2 * (r : ℝ) - 1) / (D : ℝ) :=
        div_le_div_of_nonneg_left hnum0 hD_posR hden
      have h2 : (D : ℝ) - 2 * (r : ℝ) - 1 ≤ 2 * ((M - r : ℕ) : ℝ) := by
        have hmr : r ≤ M := le_of_lt hrM
        rw [Nat.cast_sub hmr]
        have h2m1 : (D : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hM_eq.2
        linarith
      exact le_trans h1 (div_le_div_of_nonneg_right h2 (le_of_lt hD_posR))
    have hsum_nat : ∑ r ∈ Finset.Ico i M, 2 * (M - r) = K * (K + 1) := by
      have hbij : ∑ r ∈ Finset.Ico i M, 2 * (M - r) = ∑ j ∈ Finset.range K, 2 * (j + 1) := by
        refine Finset.sum_bij (fun r _ => M - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_Ico.mp hr with ⟨hir, hrM⟩
          exact Finset.mem_range.mpr (by omega)
        · intro r₁ hr₁ r₂ hr₂ heq
          rcases Finset.mem_Ico.mp hr₁ with ⟨_, hr1⟩
          rcases Finset.mem_Ico.mp hr₂ with ⟨_, hr2⟩
          omega
        · intro j hj
          have hjK : j < K := Finset.mem_range.mp hj
          refine ⟨M - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr
          rcases Finset.mem_Ico.mp hr with ⟨_, hrM⟩
          congr 1; omega
      rw [hbij, sum_two_mul_succ_range K]
    have hsum_le1 : ∑ r ∈ Finset.Ico i M, u r ≤ ((K * (K + 1) : ℕ) : ℝ) / (D : ℝ) := by
      calc
        ∑ r ∈ Finset.Ico i M, u r
            ≤ ∑ r ∈ Finset.Ico i M, 2 * ((M - r : ℕ) : ℝ) / (D : ℝ) :=
              Finset.sum_le_sum hterm_le
        _ = ((∑ r ∈ Finset.Ico i M, 2 * (M - r) : ℕ) : ℝ) / (D : ℝ) := by
              rw [← Finset.sum_div]
              push_cast
              rfl
        _ = ((K * (K + 1) : ℕ) : ℝ) / (D : ℝ) := by rw [hsum_nat]
    have hK_le : (K : ℝ) ≤ 2 / 3 * (γ * (D : ℝ)) := by
      have hK_eq : (K : ℝ) = (M : ℝ) - (i : ℝ) := by exact_mod_cast (rfl : K = M - i)
      have hM_leR : (M : ℝ) ≤ (D : ℝ) / 2 := by
        have : 2 * (M : ℝ) ≤ (D : ℝ) := by exact_mod_cast hM_eq.1
        linarith
      have hiR : (1 - γ) * (D : ℝ) / 2 - (s : ℝ) < (i : ℝ) := by
        have his : (i : ℝ) + (s : ℝ) = (t : ℝ) + 1 := by exact_mod_cast (show i + s = t + 1 by omega)
        linarith
      linarith
    have hK1_le : (K : ℝ) + 1 ≤ 3 / 4 * (γ * (D : ℝ)) := by linarith
    have hmul_le : ((K * (K + 1) : ℕ) : ℝ) ≤ 1 / 2 * (γ * (D : ℝ)) ^ 2 := by
      push_cast
      calc
        (K : ℝ) * ((K : ℝ) + 1)
            ≤ (2 / 3 * (γ * (D : ℝ))) * (3 / 4 * (γ * (D : ℝ))) :=
              mul_le_mul hK_le hK1_le (by positivity) (by positivity)
        _ = 1 / 2 * (γ * (D : ℝ)) ^ 2 := by ring
    calc
      ∑ r ∈ Finset.Ico i M, u r ≤ ((K * (K + 1) : ℕ) : ℝ) / (D : ℝ) := hsum_le1
      _ ≤ (1 / 2 * (γ * (D : ℝ)) ^ 2) / (D : ℝ) := div_le_div_of_nonneg_right hmul_le (le_of_lt hD_posR)
      _ = 1 / 2 * γ ^ 2 * (D : ℝ) := by
            have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD_posR
            field_simp [hDne]
  have hprod_ge2 : Real.exp (-(7 / 4 : ℝ) * γ ^ 2 * (D : ℝ)) ≤
      ∏ r ∈ Finset.Ico i M, (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ)) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hprod_ge
    linarith
  -- Step 4: combine `(s / (2 √D)) ≥ 1 / 12 ≥ exp(-4) ≥ exp(-(2/3) γ² D)` with central binomial.
  have hs_div_ge : (1 : ℝ) / 12 ≤ (s : ℝ) / (2 * Real.sqrt (D : ℝ)) := by
    have hsqrt_lt : Real.sqrt (D : ℝ) < (Nat.sqrt D : ℝ) + 1 := by
      have hnat : D < (Nat.sqrt D + 1) ^ 2 := by
        simpa [Nat.pow_two] using Nat.lt_succ_sqrt D
      have hR : (D : ℝ) < ((Nat.sqrt D : ℝ) + 1) ^ 2 := by exact_mod_cast hnat
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Nat.sqrt D : ℝ) + 1)]
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg D) hR
    have hsqrt_le6s : Real.sqrt (D : ℝ) ≤ 6 * (s : ℝ) := by
      have hnat : Nat.sqrt D + 1 ≤ 6 * s := by
        have hlt : Nat.sqrt D < 6 * s := by
          dsimp only [s]
          omega
        omega
      have hR : (Nat.sqrt D : ℝ) + 1 ≤ 6 * (s : ℝ) := by exact_mod_cast hnat
      linarith
    have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_posR
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) (by positivity)]
    linarith
  have hexp_12 : Real.exp (-(2 / 3 : ℝ) * γ ^ 2 * (D : ℝ)) ≤ (1 : ℝ) / 12 := by
    have h4le : (4 : ℝ) ≤ 2 / 3 * γ ^ 2 * (D : ℝ) := by linarith
    have hexp4 : (12 : ℝ) ≤ Real.exp 4 := by
      have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h2lt (by norm_num) (by norm_num)
      have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      norm_num at hpow
      linarith
    have hexp_inv : Real.exp (-4 : ℝ) ≤ (1 : ℝ) / 12 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp4
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_inv
  have hmid : (s : ℝ) * ((Nat.choose D i : ℝ) / (2 : ℝ) ^ D) =
      ((s : ℝ) / (2 * Real.sqrt (D : ℝ))) *
        ((2 * Real.sqrt (D : ℝ)) * ((Nat.choose D M : ℝ) / (2 : ℝ) ^ D)) *
        (∏ r ∈ Finset.Ico i M, (((r + 1 : ℕ) : ℝ) / ((D - r : ℕ) : ℝ))) := by
    have hsqrt_ne : Real.sqrt (D : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_posR)
    rw [htele]
    field_simp [hsqrt_ne]
  have h2sqrt_ge : 1 ≤ 2 * Real.sqrt (D : ℝ) * ((Nat.choose D M : ℝ) / (2 : ℝ) ^ D) := by
    have h1 := choose_half_div_two_pow_ge hD_pos
    have hpos : 0 < 2 * Real.sqrt (D : ℝ) := by positivity
    calc
      1 = (2 * Real.sqrt (D : ℝ)) * (1 / (2 * Real.sqrt (D : ℝ))) := by
            field_simp [ne_of_gt hpos]
      _ ≤ 2 * Real.sqrt (D : ℝ) * ((Nat.choose D M : ℝ) / (2 : ℝ) ^ D) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
  have hcomb : Real.exp (-(2 / 3 : ℝ) * γ ^ 2 * (D : ℝ)) * Real.exp (-(7 / 4 : ℝ) * γ ^ 2 * (D : ℝ)) ≤
      ((s : ℝ) * (Nat.choose D i : ℝ)) / (2 : ℝ) ^ D := by
    have hfac1 : Real.exp (-(2 / 3 : ℝ) * γ ^ 2 * (D : ℝ)) ≤
        ((s : ℝ) / (2 * Real.sqrt (D : ℝ))) *
          ((2 * Real.sqrt (D : ℝ)) * ((Nat.choose D M : ℝ) / (2 : ℝ) ^ D)) := by
      calc
        Real.exp (-(2 / 3 : ℝ) * γ ^ 2 * (D : ℝ))
            ≤ (s : ℝ) / (2 * Real.sqrt (D : ℝ)) := le_trans hexp_12 hs_div_ge
        _ ≤ ((s : ℝ) / (2 * Real.sqrt (D : ℝ))) *
              ((2 * Real.sqrt (D : ℝ)) * ((Nat.choose D M : ℝ) / (2 : ℝ) ^ D)) :=
              le_mul_of_one_le_right (by positivity) h2sqrt_ge
    rw [mul_div_assoc]
    rw [hmid]
    refine mul_le_mul hfac1 hprod_ge2 (by positivity) (by positivity)
  have hexp_final : Real.exp (-(9 / 2 : ℝ) * γ ^ 2 * (D : ℝ)) ≤
      Real.exp (-(2 / 3 : ℝ) * γ ^ 2 * (D : ℝ)) * Real.exp (-(7 / 4 : ℝ) * γ ^ 2 * (D : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ γ ^ 2 * (D : ℝ) := by positivity
    linarith
  exact le_trans hexp_final (le_trans hcomb hvol_geR)

end InverseChernoff

/-! ## Section 3: Hamming-Ball Averaging, `L₁` Bias, & `RT00` Strong-Extractor Bound (`Theorem 4`) -/

section HammingBallStrongExt

/-- Exact double-counting identity over Hamming ball centers `z : Fin D → Bool`:
`∑ z, ∑ a ∈ hammingBall t z, A.p a = hammingBallVol D t`. -/
theorem sum_hammingBall_measure {D : Nat} (A : NZDist (Fin D → Bool)) (t : Nat) :
    (∑ z : Fin D → Bool, ∑ a ∈ hammingBall t z, A.p a) = (hammingBallVol D t : ℚ) := by
  have h1 : ∀ z : Fin D → Bool,
      (∑ a ∈ hammingBall t z, A.p a) =
        ∑ a : Fin D → Bool, if a ∈ hammingBall t z then A.p a else 0 := by
    intro z
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc
    ∑ a : Fin D → Bool, ∑ z : Fin D → Bool, (if a ∈ hammingBall t z then A.p a else 0)
        = ∑ a : Fin D → Bool, A.p a * (hammingBallVol D t : ℚ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hcomm : ∀ z : Fin D → Bool, (if a ∈ hammingBall t z then A.p a else 0) =
              if z ∈ hammingBall t a then A.p a else 0 := fun z => by
            by_cases ha : a ∈ hammingBall t z
            · have hz : z ∈ hammingBall t a := (mem_hammingBall_comm t a z).mp ha
              simp [ha, hz]
            · have hz : z ∉ hammingBall t a := fun h' => ha ((mem_hammingBall_comm t a z).mpr h')
              simp [ha, hz]
          simp_rw [hcomm]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, hammingBall_card_eq_vol, mul_comm]
    _ = (∑ a : Fin D → Bool, A.p a) * (hammingBallVol D t : ℚ) := (Finset.sum_mul _ _ _).symm
    _ = (hammingBallVol D t : ℚ) := by rw [A.sum_one, one_mul]

/-- **`Lemma 5` (`exists_center_hammingBall_measure_ge`):**
For every `A : Dist (Fin D → Bool)` and radius `t : ℕ`, there exists a center `z*` whose
Hamming ball `hammingBall t z*` has `A`-measure at least `hammingBallVol D t / 2 ^ D` (`> 0`). -/
theorem exists_center_hammingBall_measure_ge {D : Nat} (A : NZDist (Fin D → Bool)) (t : Nat) :
    ∃ zStar : Fin D → Bool,
      (hammingBallVol D t : ℚ) / (2 : ℚ) ^ D ≤ ∑ a ∈ hammingBall t zStar, A.p a ∧
        0 < ∑ a ∈ hammingBall t zStar, A.p a := by
  obtain ⟨zStar, _, hzMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin D → Bool))
    (fun z => ∑ a ∈ hammingBall t z, A.p a) Finset.univ_nonempty
  have hsum : (hammingBallVol D t : ℚ) ≤
      (2 : ℚ) ^ D * ∑ a ∈ hammingBall t zStar, A.p a := by
    calc
      (hammingBallVol D t : ℚ)
          = ∑ z : Fin D → Bool, ∑ a ∈ hammingBall t z, A.p a := (sum_hammingBall_measure A t).symm
      _ ≤ ∑ _z : Fin D → Bool, ∑ a ∈ hammingBall t zStar, A.p a :=
            Finset.sum_le_sum fun z _ => hzMax z (Finset.mem_univ z)
      _ = (2 : ℚ) ^ D * ∑ a ∈ hammingBall t zStar, A.p a := by
            simp [Finset.sum_const]
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ D := by positivity
  have hle : (hammingBallVol D t : ℚ) / (2 : ℚ) ^ D ≤ ∑ a ∈ hammingBall t zStar, A.p a :=
    (div_le_iff₀ h2pos).mpr (by linarith)
  have hvol_pos : (0 : ℚ) < (hammingBallVol D t : ℚ) / (2 : ℚ) ^ D := by
    have hv : 0 < hammingBallVol D t := hammingBallVol_pos D t
    positivity
  exact ⟨zStar, hle, lt_of_lt_of_le hvol_pos hle⟩

/-- Conditional distribution `P^{z*, t}` restricted to `hammingBall t z*`. -/
def hammingBallCondDist {D : Nat} (A : NZDist (Fin D → Bool)) (t : Nat)
    (zStar : Fin D → Bool) (hpos : 0 < ∑ a ∈ hammingBall t zStar, A.p a) :
    NZDist (Fin D → Bool) where
  p a := (if a ∈ hammingBall t zStar then A.p a else 0) / ∑ b ∈ hammingBall t zStar, A.p b
  nonneg a := by
    refine div_nonneg ?_ (le_of_lt hpos)
    split_ifs
    · exact A.nonneg a
    · exact le_rfl
  sum_one := by
    rw [← Finset.sum_div, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact div_self (ne_of_gt hpos)

/-- If `((2 : ℚ)^g)⁻¹ ≤ A(B_t(z*))`, then `P^{z*, t}(a) ≤ 2^g * A(a)` for all `a`. -/
theorem hammingBallCondDist_ratio_le {D g : Nat} (A : NZDist (Fin D → Bool)) (t : Nat)
    (zStar : Fin D → Bool) (hpos : 0 < ∑ a ∈ hammingBall t zStar, A.p a)
    (hge : ((2 : ℚ) ^ g)⁻¹ ≤ ∑ a ∈ hammingBall t zStar, A.p a) :
    ∀ a : Fin D → Bool,
      (hammingBallCondDist A t zStar hpos).p a ≤ (2 : ℚ) ^ g * A.p a := by
  intro a
  dsimp only [hammingBallCondDist]
  have hnum : (if a ∈ hammingBall t zStar then A.p a else 0) ≤ A.p a := by
    split_ifs
    · exact le_rfl
    · exact A.nonneg a
  have hinv_le : (∑ b ∈ hammingBall t zStar, A.p b)⁻¹ ≤ (2 : ℚ) ^ g := by
    have h2pos : (0 : ℚ) < ((2 : ℚ) ^ g)⁻¹ := by positivity
    simpa [inv_inv] using (inv_anti₀ h2pos hge)
  rw [div_eq_mul_inv]
  calc
    (if a ∈ hammingBall t zStar then A.p a else 0) * (∑ b ∈ hammingBall t zStar, A.p b)⁻¹
        ≤ A.p a * (∑ b ∈ hammingBall t zStar, A.p b)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (le_of_lt hpos))
    _ ≤ A.p a * (2 : ℚ) ^ g := mul_le_mul_of_nonneg_left hinv_le (A.nonneg a)
    _ = (2 : ℚ) ^ g * A.p a := mul_comm _ _

/-- Pointwise character-product identity relating coordinate signs to Hamming distance from `z*`:
`∑ i, sgnBool (z* i) * sgnBool (a i) = D - 2 * hammingDistBool a z*`. -/
private lemma sum_sgnBool_mul_eq_sub_two_hamming {D : Nat} (zStar a : Fin D → Bool) :
    (∑ i : Fin D, sgnBool (zStar i) * sgnBool (a i)) =
      (D : ℚ) - 2 * (hammingDistBool a zStar : ℚ) := by
  have hterm : ∀ i : Fin D,
      sgnBool (zStar i) * sgnBool (a i) = 1 - 2 * (if a i ≠ zStar i then (1 : ℚ) else 0) := by
    intro i
    cases zStar i <;> cases a i <;> norm_num [sgnBool]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_filter]
  unfold hammingDistBool
  simp [Finset.sum_const, nsmul_eq_mul]

/-- **`Lemma 6` (`hammingBallCondDist_avg_tvDist_ge`):**
For ANY `A`, `t`, and center `z*` with `0 < A(B_t(z*))`, the conditioned ball distribution `P = P^{z*, t}`
satisfies `(D : ℚ) / 2 - (t : ℚ) ≤ ∑ i : Fin D, tvDist (mapDist (fun a => a i) P) (unifDist Bool)`. -/
theorem hammingBallCondDist_avg_tvDist_ge {D : Nat} (A : NZDist (Fin D → Bool)) (t : Nat)
    (zStar : Fin D → Bool) (hpos : 0 < ∑ a ∈ hammingBall t zStar, A.p a) :
    (D : ℚ) / 2 - (t : ℚ) ≤
      ∑ i : Fin D, tvDist (mapDist (fun a => a i) (hammingBallCondDist A t zStar hpos)) (unifDist Bool) := by
  let P := hammingBallCondDist A t zStar hpos
  have h1 : ∀ i : Fin D,
      (1 / 2 : ℚ) * (sgnBool (zStar i) * expect P (fun a => sgnBool (a i))) ≤
        tvDist (mapDist (fun a => a i) P) (unifDist Bool) := by
    intro i
    rw [tvDist_bool_unif_eq_abs_expect_sgn, expect_mapDist]
    have habs : sgnBool (zStar i) * expect P (fun a => sgnBool (a i)) ≤
        |expect P (fun a => sgnBool (a i))| := by
      cases zStar i
      · simp only [sgnBool, Bool.false_eq_true, ↓reduceIte, one_mul]
        exact le_abs_self _
      · simp only [sgnBool, ↓reduceIte, neg_one_mul]
        exact neg_le_abs _
    linarith
  have hsum1 : (1 / 2 : ℚ) *
      ∑ i : Fin D, sgnBool (zStar i) * expect P (fun a => sgnBool (a i)) ≤
      ∑ i : Fin D, tvDist (mapDist (fun a => a i) P) (unifDist Bool) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h1 i
  have hswap : (∑ i : Fin D, sgnBool (zStar i) * expect P (fun a => sgnBool (a i))) =
      expect P (fun a => (D : ℚ) - 2 * (hammingDistBool a zStar : ℚ)) := by
    unfold expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_sgnBool_mul_eq_sub_two_hamming zStar a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hexp_ge : (D : ℚ) - 2 * (t : ℚ) ≤
      expect P (fun a => (D : ℚ) - 2 * (hammingDistBool a zStar : ℚ)) := by
    calc
      (D : ℚ) - 2 * (t : ℚ) = ∑ a : Fin D → Bool, P.p a * ((D : ℚ) - 2 * (t : ℚ)) := by
            rw [← Finset.sum_mul, P.sum_one, one_mul]
      _ ≤ expect P (fun a => (D : ℚ) - 2 * (hammingDistBool a zStar : ℚ)) := by
            unfold expect
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases ha : a ∈ hammingBall t zStar
            · have hd : hammingDistBool a zStar ≤ t := mem_hammingBall.mp ha
              have hdR : (hammingDistBool a zStar : ℚ) ≤ (t : ℚ) := by exact_mod_cast hd
              exact mul_le_mul_of_nonneg_left (by linarith) (P.nonneg a)
            · have hp0 : P.p a = 0 := by
                dsimp only [P, hammingBallCondDist]
                split_ifs
                simp
              simp [hp0]
  linarith

/-- Every `(k, ε)`-strong extractor is a `(k, ε)`-somewhere extractor (pigeonhole over `Fin D`). -/
theorem IsStrongExtractor.toIsSomewhereExtractor {n D : Nat}
    {Ext : (Fin n → Bool) → Fin D → Bool} {k : Nat} {ε : ℚ}
    (hstrong : IsStrongExtractor Ext k ε) :
    IsSomewhereExtractor Ext k ε := by
  intro X hX
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hstrong.1
  have havg := hstrong.2 X hX
  by_contra hnone
  push Not at hnone
  have : Nonempty (Fin D) := ⟨⟨0, hstrong.1⟩⟩
  have hlt : ∑ _i : Fin D, ε < ∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hnone i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  linarith

/-- Elementary real bound `9 / 13 ≤ Real.log 2` (`(2.7182818286) ^ 9 < 2 ^ 13`). -/
theorem nine_div_thirteen_le_log_two : (9 : ℝ) / 13 ≤ Real.log 2 := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp9 : Real.exp 9 < (2 : ℝ) ^ 13 := by
    have hpow : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (Real.exp 1) ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h2 : (2.7182818286 : ℝ) ^ 9 < (2 : ℝ) ^ 13 := by norm_num
    exact lt_trans h1 h2
  have hlog : (9 : ℝ) < 13 * Real.log 2 := by
    calc
      (9 : ℝ) = Real.log (Real.exp 9) := (Real.log_exp 9).symm
      _ < Real.log ((2 : ℝ) ^ 13) := Real.log_lt_log (Real.exp_pos 9) hexp9
      _ = 13 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith

/-- **`Theorem 4` (`agors20_theorem4_rt00_strong_extractor_lb`):**
Every `(k, ε)`-strong extractor `Ext : (Fin n → Bool) → Fin D → Bool` with `k ≤ n`,
`39 ≤ n - k`, and `ε < 1 / 2` satisfies `0 < ε` and
`D ≥ (Real.log 2 / 18) * (n - k) / ε ^ 2` (matching Radhakrishnan–Ta-Shma `1 / ε²`). -/
theorem agors20_theorem4_rt00_strong_extractor_lb {n D k : Nat} {ε : ℚ}
    (hk : k ≤ n) (hg39 : 39 ≤ n - k) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → Fin D → Bool)
    (hExt : IsStrongExtractor Ext k ε) :
    0 < ε ∧ (Real.log 2 / 18) * ((n - k : ℕ) : ℝ) / ((ε : ℝ) ^ 2) ≤ (D : ℝ) := by
  let g := n - k
  have hg39R : (39 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg39
  have hsome : IsSomewhereExtractor Ext k ε := IsStrongExtractor.toIsSomewhereExtractor hExt
  have hg_lt_D : g < D := somewhereExtractor_seed_gt_gap hk hε Ext hsome
  have hg_lt_DR : (g : ℝ) < (D : ℝ) := by exact_mod_cast hg_lt_D
  have hD_pos : 0 < D := hExt.1
  have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let γ : ℝ := Real.sqrt (2 * (g : ℝ) * Real.log 2 / (9 * (D : ℝ)))
  have hγ_sq : γ ^ 2 = 2 * (g : ℝ) * Real.log 2 / (9 * (D : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  have hγ_le_half : γ ≤ 1 / 2 := by
    have hsq_le : γ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [hγ_sq]
      have h1 : 2 * (g : ℝ) * Real.log 2 < 2 * (D : ℝ) * 1 :=
        mul_lt_mul' (by linarith) real_log_two_lt_one (le_of_lt hlog2_pos) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith
    nlinarith [sq_nonneg (1 / 2 - γ)]
  have hγD_ge6 : 6 ≤ γ ^ 2 * (D : ℝ) := by
    rw [hγ_sq]
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD_posR
    have hsimp : 2 * (g : ℝ) * Real.log 2 / (9 * (D : ℝ)) * (D : ℝ) =
        2 * (g : ℝ) * Real.log 2 / 9 := by
      field_simp [hDne]
    rw [hsimp]
    have h913 := nine_div_thirteen_le_log_two
    nlinarith
  let t : Nat := Nat.floor ((1 - γ) * (D : ℝ) / 2)
  have hchernoff := agors20_inverse_chernoff_lemma2 D hγ_pos hγ_le_half hγD_ge6
  dsimp only at hchernoff
  have hexp_eq_inv : Real.exp (-(9 / 2 : ℝ) * γ ^ 2 * (D : ℝ)) = ((2 : ℝ) ^ g)⁻¹ := by
    have harg : -(9 / 2 : ℝ) * γ ^ 2 * (D : ℝ) = -((g : ℝ) * Real.log 2) := by
      rw [hγ_sq]
      have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD_posR
      field_simp [hDne]
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hvol_real : ((2 : ℝ) ^ g)⁻¹ ≤ (hammingBallVol D t : ℝ) / (2 : ℝ) ^ D := by
    rw [← hexp_eq_inv]
    exact hchernoff
  have hvol_rat : ((2 : ℚ) ^ g)⁻¹ ≤ (hammingBallVol D t : ℚ) / (2 : ℚ) ^ D := by
    have hq : ((((2 : ℚ) ^ g)⁻¹ : ℚ) : ℝ) ≤ (((hammingBallVol D t : ℚ) / (2 : ℚ) ^ D : ℚ) : ℝ) := by
      push_cast
      exact hvol_real
    exact_mod_cast hq
  let A := unifPushforward (fun x : Fin n → Bool => Ext x)
  obtain ⟨zStar, hz_ge, _⟩ := exists_center_hammingBall_measure_ge A t
  have hA_ge : ((2 : ℚ) ^ g)⁻¹ ≤ ∑ a ∈ hammingBall t zStar, A.p a :=
    le_trans hvol_rat hz_ge
  have hA_pos : 0 < ∑ a ∈ hammingBall t zStar, A.p a :=
    lt_of_lt_of_le (by positivity) hA_ge
  let P := hammingBallCondDist A t zStar hA_pos
  have hratio : ∀ a : Fin D → Bool, P.p a ≤ (2 : ℚ) ^ g * A.p a :=
    hammingBallCondDist_ratio_le A t zStar hA_pos hA_ge
  obtain ⟨X, hX, hmap⟩ := agors20_conditioning_lemma hk (fun x => Ext x) P hratio
  have havg_ext : ∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool) ≤ ε * (D : ℚ) :=
    hExt.2 X hX
  have havg_eq :
      (∑ i : Fin D, tvDist (seedOutDist Ext X i) (unifDist Bool)) =
        ∑ i : Fin D, tvDist (mapDist (fun a => a i) P) (unifDist Bool) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmap_i : seedOutDist Ext X i = mapDist (fun a => a i) P := by
      unfold seedOutDist
      rw [← hmap, mapDist_comp]
    rw [hmap_i]
  have havg_ge := hammingBallCondDist_avg_tvDist_ge A t zStar hA_pos
  change (D : ℚ) / 2 - (t : ℚ) ≤ ∑ i : Fin D, tvDist (mapDist (fun a => a i) P) (unifDist Bool) at havg_ge
  have hDt_le_ε : (D : ℚ) / 2 - (t : ℚ) ≤ ε * (D : ℚ) := by linarith
  have hDt_le_εR : (D : ℝ) / 2 - (t : ℝ) ≤ (ε : ℝ) * (D : ℝ) := by
    have hq : (((D : ℚ) / 2 - (t : ℚ) : ℚ) : ℝ) ≤ ((ε * (D : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hDt_le_ε
    push_cast at hq
    exact hq
  have ht_le : (t : ℝ) ≤ (1 - γ) * (D : ℝ) / 2 :=
    Nat.floor_le (by nlinarith : 0 ≤ (1 - γ) * (D : ℝ) / 2)
  have hγD_le_εD : (γ / 2) * (D : ℝ) ≤ (ε : ℝ) * (D : ℝ) := by linarith
  have hγ_half_le_ε : γ / 2 ≤ (ε : ℝ) := le_of_mul_le_mul_right hγD_le_εD hD_posR
  have hε_posR : (0 : ℝ) < (ε : ℝ) := lt_of_lt_of_le (by positivity) hγ_half_le_ε
  have hε_posQ : 0 < ε := by exact_mod_cast hε_posR
  refine ⟨hε_posQ, ?_⟩
  have hsq : (γ / 2) ^ 2 ≤ (ε : ℝ) ^ 2 := by nlinarith
  have hsq_eq : (γ / 2) ^ 2 = (Real.log 2 / 18) * (g : ℝ) / (D : ℝ) := by
    rw [div_pow, hγ_sq]
    ring
  rw [hsq_eq] at hsq
  have h1 : (Real.log 2 / 18) * (g : ℝ) ≤ (ε : ℝ) ^ 2 * (D : ℝ) :=
    (div_le_iff₀ hD_posR).mp hsq
  rw [div_le_iff₀ (sq_pos_of_pos hε_posR)]
  linarith

end HammingBallStrongExt

/-! ## Section 4: Live Bridges & Upgrades for `GUV09` and `Trev01` (`RT00` `1 / ε²` Bound) -/

section LiveBridges

/-- Exact identity expressing `GUV09.IsStrongExtractor` on a 1-bit extractor in terms of the
sum of single-seed Boolean total-variation distances:
`tvDist (strongExtOutput Ext X) (unifDist ((Fin d → Bool) × Bool)) = (2^d)⁻¹ * ∑ s, tvDist (seedOutDist s) U₁`. -/
private theorem guv09_strongExtOutput_bool_tvDist {n d : Nat}
    (Ext : (Fin n → Bool) → (Fin d → Bool) → Bool) (X : NZDist (Fin n → Bool)) :
    tvDist (GUV09CondenserAndExtractorTheorem.strongExtOutput Ext X)
        (unifDist ((Fin d → Bool) × Bool)) =
      ((2 : ℚ) ^ d)⁻¹ *
        ∑ s : Fin d → Bool,
          tvDist (seedOutDist (fun x (i : Fin (2 ^ d)) =>
            Ext x ((Trev01WeakDesignAndECCCore.bitsEquivFin d).symm i)) X
              (Trev01WeakDesignAndECCCore.bitsEquivFin d s)) (unifDist Bool) := by
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  have h2ne : (2 : ℚ) ^ d ≠ 0 := ne_of_gt h2pos
  have hpt : ∀ (s : Fin d → Bool) (b : Bool),
      (GUV09CondenserAndExtractorTheorem.strongExtOutput Ext X).p (s, b) =
        ((2 : ℚ) ^ d)⁻¹ *
          (seedOutDist (fun x i => Ext x ((Trev01WeakDesignAndECCCore.bitsEquivFin d).symm i)) X
            (Trev01WeakDesignAndECCCore.bitsEquivFin d s)).p b := by
    intro s b
    unfold GUV09CondenserAndExtractorTheorem.strongExtOutput seedOutDist mapDist prodDist unifDist
    dsimp only
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin n → Bool,
        (∑ s' : Fin d → Bool,
          if (s', Ext x s') = (s, b) then X.p x * (Fintype.card (Fin d → Bool) : ℚ)⁻¹ else 0) =
          if Ext x s = b then X.p x * ((2 : ℚ) ^ d)⁻¹ else 0 := by
      intro x
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hne
        have : (s', Ext x s') ≠ (s, b) := fun h => hne (congrArg Prod.fst h)
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ s) hmem
    simp_rw [hinner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.symm_apply_apply]
    split_ifs <;> ring
  have hupt : ∀ (s : Fin d → Bool) (b : Bool),
      (unifDist ((Fin d → Bool) × Bool)).p (s, b) =
        ((2 : ℚ) ^ d)⁻¹ * (unifDist Bool).p b := by
    intro s b
    simp only [unifDist_apply, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    push_cast
    rw [mul_inv]
  unfold tvDist l1Dist
  rw [Fintype.sum_prod_type]
  have hsum :
      (∑ s : Fin d → Bool, ∑ b : Bool,
        |(GUV09CondenserAndExtractorTheorem.strongExtOutput Ext X).p (s, b) -
          (unifDist ((Fin d → Bool) × Bool)).p (s, b)|) =
      ((2 : ℚ) ^ d)⁻¹ *
        ∑ s : Fin d → Bool, ∑ b : Bool,
          |(seedOutDist (fun x i => Ext x ((Trev01WeakDesignAndECCCore.bitsEquivFin d).symm i)) X
            (Trev01WeakDesignAndECCCore.bitsEquivFin d s)).p b - (unifDist Bool).p b| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hpt s b, hupt s b, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr h2pos)]
  rw [hsum, ← mul_assoc]
  symm
  simp_rw [← Finset.mul_sum]
  ring

/-- Bridge from `GUV09CondenserAndExtractorTheorem.IsStrongExtractor` (`r ≥ 1` output bits,
`Fin d → Bool` seed) to `AGORS20.IsStrongExtractor` over `Fin (2 ^ d)` seeds and `Bool` output. -/
theorem guv09_isStrongExtractor_to_agors20 {n d r k : Nat} {ε : ℚ}
    (hr : 1 ≤ r)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin r → Bool))
    (hExt : GUV09CondenserAndExtractorTheorem.IsStrongExtractor Ext k ε) :
    IsStrongExtractor
      (fun x (i : Fin (2 ^ d)) =>
        Ext x ((Trev01WeakDesignAndECCCore.bitsEquivFin d).symm i) ⟨0, hr⟩) k ε := by
  refine ⟨by positivity, fun X hX => ?_⟩
  let e := Trev01WeakDesignAndECCCore.bitsEquivFin d
  let Ext1 : (Fin n → Bool) → (Fin d → Bool) → Bool := fun x s => Ext x s ⟨0, hr⟩
  let ExtSeed : (Fin n → Bool) → Fin (2 ^ d) → Bool := fun x i => Ext x (e.symm i) ⟨0, hr⟩
  have hproj_dist :
      GUV09CondenserAndExtractorTheorem.strongExtOutput Ext1 X =
        mapDist (fun p : (Fin d → Bool) × (Fin r → Bool) => (p.1, p.2 ⟨0, hr⟩))
          (GUV09CondenserAndExtractorTheorem.strongExtOutput Ext X) := by
    unfold GUV09CondenserAndExtractorTheorem.strongExtOutput
    rw [mapDist_comp]
  have hproj_unif :
      unifDist ((Fin d → Bool) × Bool) =
        mapDist (fun p : (Fin d → Bool) × (Fin r → Bool) => (p.1, p.2 ⟨0, hr⟩))
          (unifDist ((Fin d → Bool) × (Fin r → Bool))) := by
    symm
    refine mapDist_unif_of_regular _ (2 ^ (r - 1)) fun ⟨s₀, b₀⟩ => ?_
    let filt := Finset.univ.filter
      (fun p : (Fin d → Bool) × (Fin r → Bool) => (p.1, p.2 ⟨0, hr⟩) = (s₀, b₀))
    let rest := Finset.univ.filter (fun y : Fin r → Bool => y ⟨0, hr⟩ = b₀)
    have hbij : filt.card = rest.card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd hp'⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 = s₀ := congrArg Prod.fst (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = s₀ := congrArg Prod.fst (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (h1.trans h2.symm) heq
      · intro y hy
        refine ⟨(s₀, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact Prod.ext rfl (Finset.mem_filter.mp hy).2
    rw [hbij]
    let subFin : (Fin r → Bool) ≃ Bool × (Fin (r - 1) → Bool) :=
      { toFun := fun y => (y ⟨0, hr⟩, fun j => y ⟨j.1 + 1, by omega⟩)
        invFun := fun p j => if hj : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
        left_inv := fun y => by
          funext j
          by_cases hj : j.1 = 0
          · have h0 : j = ⟨0, hr⟩ := Fin.ext hj
            simp [h0]
          · have hval : (j.1 - 1) + 1 = j.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)
            have hj' : (⟨(j.1 - 1) + 1, by have := j.isLt; omega⟩ : Fin r) = j := Fin.ext hval
            simp [hj, hj']
        right_inv := fun p => by
          ext j
          · simp
          · simp }
    have hrest_bij : rest.card = (Finset.univ : Finset (Fin (r - 1) → Bool)).card := by
      refine Finset.card_bij (fun y _ => (subFin y).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : y₁ ⟨0, hr⟩ = b₀ := (Finset.mem_filter.mp hy₁).2
        have h2 : y₂ ⟨0, hr⟩ = b₀ := (Finset.mem_filter.mp hy₂).2
        have hpair : subFin y₁ = subFin y₂ := Prod.ext (h1.trans h2.symm) heq
        exact subFin.injective hpair
      · intro tail _
        refine ⟨subFin.symm (b₀, tail), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change (subFin (subFin.symm (b₀, tail))).1 = b₀
          rw [Equiv.apply_symm_apply]
        · exact congrArg Prod.snd (Equiv.apply_symm_apply subFin (b₀, tail))
    rw [hrest_bij]
    simp
  have htv_bit : tvDist (GUV09CondenserAndExtractorTheorem.strongExtOutput Ext1 X)
      (unifDist ((Fin d → Bool) × Bool)) ≤ ε := by
    rw [hproj_dist, hproj_unif]
    exact le_trans (tvDist_mapDist_le _ _ _) (hExt X hX)
  rw [guv09_strongExtOutput_bool_tvDist] at htv_bit
  have hsum_equiv :
      (∑ i : Fin (2 ^ d), tvDist (seedOutDist ExtSeed X i) (unifDist Bool)) =
        ∑ s : Fin d → Bool,
          tvDist (seedOutDist ExtSeed X (e s)) (unifDist Bool) := by
    exact (Equiv.sum_comp e _).symm
  have hsum_cast : (∑ i : Fin (2 ^ d), tvDist (seedOutDist ExtSeed X i) (unifDist Bool)) ≤
      ε * (2 ^ d : ℚ) := by
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
    rw [hsum_equiv]
    have hmul := mul_le_mul_of_nonneg_left htv_bit (le_of_lt h2pos)
    have h2ne : (2 : ℚ) ^ d ≠ 0 := ne_of_gt h2pos
    have hlhs : (2 : ℚ) ^ d * (((2 : ℚ) ^ d)⁻¹ *
        ∑ s : Fin d → Bool, tvDist (seedOutDist ExtSeed X (e s)) (unifDist Bool)) =
        ∑ s : Fin d → Bool, tvDist (seedOutDist ExtSeed X (e s)) (unifDist Bool) := by
      field_simp [h2ne]
    linarith
  simpa [Nat.cast_pow, Nat.cast_ofNat] using hsum_cast

/-- **Upgrade of `GUV09CondenserAndExtractorTheorem.rtz_strong_extractor_seed_lower_bound`:**
Every strong `(k, ε)`-extractor `Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin r → Bool)` with
`k ≤ n`, `39 ≤ n - k`, `1 ≤ r`, and `ε < 1 / 2` satisfies `0 < ε` and
`2 ^ d ≥ (Real.log 2 / 18) * (n - k) / ε ^ 2` (adding the sharp `1 / ε²` dependence). -/
theorem guv09_strong_extractor_rt00_seed_upgrade {n d r k : Nat} {ε : ℚ}
    (hk : k ≤ n) (hg39 : 39 ≤ n - k) (hr : 1 ≤ r) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin r → Bool))
    (hExt : GUV09CondenserAndExtractorTheorem.IsStrongExtractor Ext k ε) :
    0 < ε ∧ (Real.log 2 / 18) * ((n - k : ℕ) : ℝ) / ((ε : ℝ) ^ 2) ≤ (2 : ℝ) ^ d := by
  have hExtA := guv09_isStrongExtractor_to_agors20 hr Ext hExt
  have hlb := agors20_theorem4_rt00_strong_extractor_lb hk hg39 hε _ hExtA
  refine ⟨hlb.1, ?_⟩
  simpa [Nat.cast_pow, Nat.cast_ofNat] using hlb.2

/-- **Upgrade of `Trev01NWExtractorTheorem.rts_seed_length_lower_bound` (`1 / ε²` for Strong
Extractors):**
For `Trev01ReconstructionLemmaCore.IsStrongExtractor n d r k ε Ext` (`k ≤ n`, `39 ≤ n - k`,
`1 ≤ r`, `ε < 1 / 2`), proves `0 < ε` and `2 ^ d ≥ (Real.log 2 / 18) * (n - k) / ε ^ 2`. -/
theorem trev01_strong_extractor_rt00_seed_upgrade {n d r k : Nat} {ε : ℚ}
    (hk : k ≤ n) (hg39 : 39 ≤ n - k) (hr : 1 ≤ r) (hε : ε < 1 / 2)
    (Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin r → Bool))
    (hExt : Trev01ReconstructionLemmaCore.IsStrongExtractor n d r k ε Ext) :
    0 < ε ∧ (Real.log 2 / 18) * ((n - k : ℕ) : ℝ) / ((ε : ℝ) ^ 2) ≤ (2 : ℝ) ^ d := by
  have hguv : GUV09CondenserAndExtractorTheorem.IsStrongExtractor Ext k ε := fun X hX => by
    have h1 := hExt X hX
    have heq : GUV09CondenserAndExtractorTheorem.strongExtOutput Ext X =
        Trev01ReconstructionLemmaCore.strongExtDist Ext X := rfl
    rwa [heq]
  exact guv09_strong_extractor_rt00_seed_upgrade hk hg39 hr hε Ext hguv

end LiveBridges

end PNP.AGORS20HammingBallStrongExtCore
