/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BB14ChebyshevAdmissibleCore
import PNP.BB14SingleOverlapConvolutionCore
import PNP.DFKO07BoundedFourierTailCore
import PNP.GKKRWHypercontractivityKKLCore

/-!
# Total `L₁` Influence Bounds (`Thm 4.1`, `Thm 1.2`) and Graph Cut-Deviation (`Thm 1.4` / `7.2`)

This module completes the main theorems of Artūrs Bačkurs and Mohammad Bavarian,
*"On the Sum of `L₁` Influences"*, *29th IEEE Conference on Computational Complexity (CCC 2014)*,
pp. 132–143 (`https://doi.org/10.1109/CCC.2014.21`; `arXiv:1302.4625v4`,
`https://arxiv.org/abs/1302.4625`, `https://doi.org/10.48550/arXiv.1302.4625`; *ECCC TR13-039*,
`https://eccc.weizmann.ac.il/report/2013/039/`).

## Main Results and Exact Paper Repairs

1. **Random-Subset Proxy `I_p(f)`, `Fact 4.9`, and Homogeneous `Theorem 4.1`:**
   - `subsetWeight`, `bb14Ip` (`Definition 4.5`–`4.6`), `bb14_fact4_9`, `bb14_lem4_8_homogeneous`,
     and `bb14_thm4_1_homogeneous`: for every exact homogeneous degree-`d` function (`∀ R, f̂(R) ≠ 0
     → |R| = d`, repairing BB14 Section 4's `|R| ≤ d` typo and Lemma 4.8's "minimize" typo),
     `Inf(f) ≤ e · d² · ‖f‖_∞` (and `Inf(f) = 0` at `d = 0`).
2. **Noise Operator `T_ρ`, `Lemma 6.1`, and General Cubic `Theorem 1.2`:**
   - `noiseOp`, `linfNorm_noiseOp_le_of_mem_Icc`, `linfNorm_noiseOp_le_of_one_lt`,
     `bb14_lem6_1_noise_lower` (fixing the `1_{S' ∩ R = ∅}` typo), and `bb14_thm1_2_general`:
     choosing explicit `p = 1 / (2 d²)` avoids division by `1 - p = 0` at `c = d = 1` and yields
     `Inf(f) ≤ 2 e⁴ · d³ · ‖f‖_∞` for every degree-`≤ d` function `f : {0, 1}^n → ℝ`.
3. **Zero-Hölder Khintchine Inequality and Disjoint-Coordinate Flip:**
   - `bb14_khintchine_l1_lb` proves `𝔼[|∑_{j ∈ A} x_j|] ≥ √(|A| / 3)` via two elementary
     applications of Cauchy–Schwarz (`𝔼[Z²]² ≤ 𝔼[|Z|] 𝔼[|Z|³]` and `𝔼[|Z|³]² ≤ 𝔼[Z²] 𝔼[Z⁴]`)
     and exact moments `𝔼[Z²] = m`, `𝔼[Z⁴] = 3 m² - 2 m` (discharging BB14's CLT invocation with
     zero Hölder or asymptotic black boxes).
4. **Erdős–Goldberg–Pach–Spencer Graph Cut-Deviation (`Theorem 1.4` / `Theorem 7.2`):**
   - `cutPoly`, `bb14_lem7_3_cutPoly_eq`, `cutPoly_isHomogeneous_two`, and
     `bb14_thm7_2_cut_deviation` (guarded with `n ≥ 2` and repaired degree-split
     `max(|N(i)|, |N^c(i)|) ≥ (n - 1) / 2 ≥ n / 4`):
     `D_{ρ_G}(G) ≥ (1 / (8 e √12)) · min(ρ_G, 1 - ρ_G) · n · √n`.
   - Includes the odd-`n = 3` witness `bb14_thm7_2_odd3_max_deg_refutation` (`max = 1 < 3/2`) and
     the complete `K_k ⊔ K_k` one-sided optimality family `bb14_disjClique_oneSided_optimality`
     (with exact evaluations at `K_3 ⊔ K_3` and `K_4 ⊔ K_4`).
-/

set_option autoImplicit false

namespace PNP.BB14L1InfluenceAndCutDeviationTheorem

open Finset Polynomial Polynomial.Chebyshev
open PNP.BB14ChebyshevAdmissibleCore
open PNP.BB14SingleOverlapConvolutionCore
open PNP.GKKRWHypercontractivityKKLCore (sgn wt chi sgn_false sgn_true sgn_mul_self sgn_not
  chi_symm chi_zero_left chi_mul_self abs_chi_le_one)
open PNP.DFKO07BoundedFourierTailCore (unifExpect fourierHat HasDegreeLe fourier_inversion
  fourierHat_eq_iff fourierHat_sum_chi unifExpect_const unifExpect_add unifExpect_sub
  unifExpect_mul_const unifExpect_sum unifExpect_nonneg unifExpect_mono abs_unifExpect_le
  unifExpect_le_const unifExpect_comp_equiv unifExpect_mul_sq_le chi_update)

/-! ## Section 1: `p`-Random Subsets, `I_p(f)`, `Fact 4.9`, and Homogeneous `Theorem 4.1` -/

/-- The support subset `{i : Fin n | r i = true}` of a character index `r : Fin n → Bool`. -/
def charSupport {n : ℕ} (r : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => r i = true)

/-- The cardinality of `charSupport r` equals the Hamming weight `wt r`. -/
theorem card_charSupport {n : ℕ} (r : Fin n → Bool) : (charSupport r).card = wt r := by
  unfold charSupport wt
  rw [Finset.card_filter]

/-- Product-measure probability weight `p^{|U|} (1 - p)^{|A| - |U|}` on subsets `U ⊆ A`. -/
def powersetWeight {n : ℕ} (A : Finset (Fin n)) (p : ℝ) (U : Finset (Fin n)) : ℝ :=
  p ^ U.card * (1 - p) ^ (A.card - U.card)

/-- BB14 Definition 4.5: probability `Pr_{S ←_p [n]}[S = U] = p^{|U|} (1 - p)^{n - |U|}`. -/
def subsetWeight {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  p ^ S.card * (1 - p) ^ (n - S.card)

/-- `subsetWeight p S` equals `powersetWeight Finset.univ p S`. -/
theorem subsetWeight_eq_powersetWeight {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    subsetWeight p S = powersetWeight (Finset.univ : Finset (Fin n)) p S := by
  simp [subsetWeight, powersetWeight]

/-- For `p ∈ [0, 1]`, `powersetWeight A p U ≥ 0`. -/
theorem powersetWeight_nonneg {n : ℕ} (A : Finset (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Fin n)) : 0 ≤ powersetWeight A p U :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- For `p ∈ [0, 1]`, `subsetWeight p S ≥ 0`. -/
theorem subsetWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) :
    0 ≤ subsetWeight p S :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- Normalization of the `p`-random subset distribution on any finite ground set `A`. -/
theorem sum_powersetWeight {n : ℕ} (A : Finset (Fin n)) (p : ℝ) :
    ∑ U ∈ A.powerset, powersetWeight A p U = 1 := by
  induction A using Finset.induction_on with
  | empty =>
      simp [powersetWeight]
  | @insert a s ha ih =>
      rw [Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
        have haU : a ∈ insert a V := Finset.mem_insert_self a V
        exact ha ((Finset.mem_powerset.mp hU1) haU)
      rw [Finset.sum_union hdisj]
      have hcard_ins : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have h1 : ∑ U ∈ s.powerset, powersetWeight (insert a s) p U =
          (1 - p) * ∑ U ∈ s.powerset, powersetWeight s p U := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun U hU => ?_)
        have hle : U.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
        have hsub : s.card + 1 - U.card = (s.card - U.card) + 1 := by omega
        unfold powersetWeight
        rw [hcard_ins, hsub, pow_succ]
        ring
      have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset (Fin n))) := by
        intro U hU V hV heq
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
        have h1' := congrArg (fun T => T.erase a) heq
        rwa [Finset.erase_insert haU, Finset.erase_insert haV] at h1'
      have h2 : ∑ U ∈ s.powerset.image (insert a), powersetWeight (insert a s) p U =
          p * ∑ U ∈ s.powerset, powersetWeight s p U := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun U hU => ?_)
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        have hcardU : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem haU
        have hsub : s.card + 1 - (U.card + 1) = s.card - U.card := by omega
        unfold powersetWeight
        rw [hcard_ins, hcardU, hsub, pow_succ]
        ring
      rw [h1, h2, ih]
      ring

/-- Normalization on `[n]`: `∑_{S ⊆ [n]} p^{|S|} (1 - p)^{n - |S|} = 1`. -/
theorem sum_subsetWeight {n : ℕ} (p : ℝ) :
    ∑ S : Finset (Fin n), subsetWeight p S = 1 := by
  have heq : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.univ : Finset (Fin n)).powerset := by
    ext S; simp
  rw [heq]
  simp_rw [subsetWeight_eq_powersetWeight]
  exact sum_powersetWeight Finset.univ p

/-- Exact disjointness probability (BB14 Eq. (6)): for `B ⊆ A`,
`Pr_{U ←_p A}[U ∩ B = ∅] = (1 - p)^{|B|}`. -/
theorem sum_powersetWeight_disjoint {n : ℕ} {A B : Finset (Fin n)} (hBA : B ⊆ A) (p : ℝ) :
    ∑ U ∈ A.powerset, (if Disjoint U B then powersetWeight A p U else 0) = (1 - p) ^ B.card := by
  have hfilt : A.powerset.filter (fun U => Disjoint U B) = (A \ B).powerset := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hUA, hdisj⟩ x hx
      exact Finset.mem_sdiff.mpr ⟨hUA hx, Finset.disjoint_left.mp hdisj hx⟩
    · intro hU
      refine ⟨fun x hx => (Finset.mem_sdiff.mp (hU hx)).1, Finset.disjoint_left.mpr (fun x hx => ?_)⟩
      exact (Finset.mem_sdiff.mp (hU hx)).2
  rw [← Finset.sum_filter, hfilt]
  have hcardA : A.card = (A \ B).card + B.card := by
    have := Finset.card_sdiff_add_card_eq_card hBA
    omega
  have hfactor : ∑ U ∈ (A \ B).powerset, powersetWeight A p U =
      (1 - p) ^ B.card * ∑ U ∈ (A \ B).powerset, powersetWeight (A \ B) p U := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun U hU => ?_)
    have hle : U.card ≤ (A \ B).card := Finset.card_le_card (Finset.mem_powerset.mp hU)
    have hsub : A.card - U.card = ((A \ B).card - U.card) + B.card := by omega
    unfold powersetWeight
    rw [hsub, pow_add]
    ring
  rw [hfactor, sum_powersetWeight, mul_one]

/-- BB14 Definition 4.6: the random-subset influence proxy
`I_p(f) = 𝔼_{S ←_p [n]}[∑_{i ∈ S} Inf_i(M_S^{=1} f)]`. -/
noncomputable def bb14Ip {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), subsetWeight p S * ∑ i ∈ S, coordL1Inf i (singleOverlap S f)

/-- Right-hand side of BB14 Eq. (5) / Eq. (11): for `p ∈ [0, 1]` and `HasDegreeLe d f`,
`I_p(f) ≤ d · ‖f‖_∞`. -/
theorem bb14Ip_le_deg_mul_linfNorm {n d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hf : HasDegreeLe d f) :
    bb14Ip p f ≤ (d : ℝ) * linfNorm f := by
  unfold bb14Ip
  calc
    ∑ S : Finset (Fin n), subsetWeight p S * ∑ i ∈ S, coordL1Inf i (singleOverlap S f)
        ≤ ∑ S : Finset (Fin n), subsetWeight p S * ((d : ℝ) * linfNorm f) := by
          refine Finset.sum_le_sum (fun S _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (subsetWeight_nonneg hp0 hp1 S)
          exact le_trans (sum_coordL1Inf_singleOverlap_le_linfNorm S f)
            (bb14_prop4_3_singleOverlap_linf hf S)
    _ = (∑ S : Finset (Fin n), subsetWeight p S) * ((d : ℝ) * linfNorm f) :=
          (Finset.sum_mul _ _ _).symm
    _ = (d : ℝ) * linfNorm f := by rw [sum_subsetWeight, one_mul]

/-- **BB14 Fact 4.9:** For `i ∈ S`,
`Inf_i(M_S^{=1} f) = 𝔼_x[|∑_{R : R ∩ S = {i}} f̂(R) χ_R(x)|]`. -/
theorem bb14_fact4_9 {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (f : (Fin n → Bool) → ℝ) :
    coordL1Inf i (singleOverlap S f) =
      unifExpect (fun x =>
        |∑ r : Fin n → Bool, if overlapSet S r = {i} then fourierHat f r * chi r x else 0|) := by
  unfold coordL1Inf l1Norm
  congr 1
  funext x
  congr 1
  rw [discreteDeriv_singleOverlap hi f x]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs <;> simp

/-- Conditioning identity for `I_p(f)`:
`I_p(f) = p · ∑_i 𝔼_{S' ←_p [n] \ {i}}[Inf_i(M_{S' ∪ {i}}^{=1} f)]`. -/
theorem bb14Ip_eq_p_mul_sum_erase {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) :
    bb14Ip p f =
      p * ∑ i : Fin n, ∑ S' ∈ (Finset.univ.erase i).powerset,
        powersetWeight (Finset.univ.erase i) p S' * coordL1Inf i (singleOverlap (insert i S') f) := by
  unfold bb14Ip
  have hswap : ∑ S : Finset (Fin n), subsetWeight p S * ∑ i ∈ S, coordL1Inf i (singleOverlap S f) =
      ∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then subsetWeight p S * coordL1Inf i (singleOverlap S f) else 0 := by
    have h1 : ∀ S : Finset (Fin n),
        subsetWeight p S * ∑ i ∈ S, coordL1Inf i (singleOverlap S f) =
          ∑ i : Fin n, if i ∈ S then subsetWeight p S * coordL1Inf i (singleOverlap S f) else 0 := by
      intro S
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S) =
      (Finset.univ.erase i).powerset.image (insert i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
    constructor
    · intro hiS
      refine ⟨S.erase i, ?_, Finset.insert_erase hiS⟩
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    · rintro ⟨S', _, rfl⟩
      exact Finset.mem_insert_self i S'
  have hinj : Set.InjOn (insert i) (((Finset.univ.erase i).powerset : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) := by
    intro U hU V hV heq
    have hiU : i ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hU h)).1 rfl
    have hiV : i ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
    have h1 := congrArg (fun T => T.erase i) heq
    rwa [Finset.erase_insert hiU, Finset.erase_insert hiV] at h1
  rw [hfilt, Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun S' hS' => ?_)
  have hiS' : i ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS' h)).1 rfl
  have hcard1 : (insert i S').card = S'.card + 1 := Finset.card_insert_of_notMem hiS'
  have hcard2 : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsub : n - (S'.card + 1) = (n - 1) - S'.card := by omega
  unfold subsetWeight powersetWeight
  rw [hcard1, hcard2, hsub, pow_succ]
  ring

/-- Unified triangle-inequality lower bound on `I_p(f)` for every `p ∈ [0, 1]` and arbitrary `f`:
`p · ∑_i 𝔼_x[|∑_{r : r i = true} f̂(r) (1 - p)^{|r| - 1} χ_r(x)|] ≤ I_p(f)`. -/
theorem bb14Ip_ge_p_mul_weighted_sum {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    p * ∑ i : Fin n, unifExpect (fun x =>
        |∑ r : Fin n → Bool,
          if r i = true then fourierHat f r * (1 - p) ^ (wt r - 1) * chi r x else 0|) ≤
      bb14Ip p f := by
  rw [bb14Ip_eq_p_mul_sum_erase]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) hp0
  have hrew : ∑ S' ∈ (Finset.univ.erase i).powerset,
        powersetWeight (Finset.univ.erase i) p S' * coordL1Inf i (singleOverlap (insert i S') f) =
      unifExpect (fun x =>
        ∑ S' ∈ (Finset.univ.erase i).powerset,
          powersetWeight (Finset.univ.erase i) p S' *
            |∑ r : Fin n → Bool,
              if overlapSet (insert i S') r = {i} then fourierHat f r * chi r x else 0|) := by
    rw [unifExpect_sum]
    refine Finset.sum_congr rfl (fun S' _ => ?_)
    rw [bb14_fact4_9 (Finset.mem_insert_self i S') f, unifExpect_mul_const]
  rw [hrew]
  refine unifExpect_mono (fun x => ?_)
  -- Push the nonnegative weights `powersetWeight` inside `|...|` via the triangle inequality.
  have htri : |∑ S' ∈ (Finset.univ.erase i).powerset,
        powersetWeight (Finset.univ.erase i) p S' *
          ∑ r : Fin n → Bool,
            if overlapSet (insert i S') r = {i} then fourierHat f r * chi r x else 0| ≤
      ∑ S' ∈ (Finset.univ.erase i).powerset,
        powersetWeight (Finset.univ.erase i) p S' *
          |∑ r : Fin n → Bool,
            if overlapSet (insert i S') r = {i} then fourierHat f r * chi r x else 0| := by
    calc
      |∑ S' ∈ (Finset.univ.erase i).powerset,
            powersetWeight (Finset.univ.erase i) p S' *
              ∑ r : Fin n → Bool,
                if overlapSet (insert i S') r = {i} then fourierHat f r * chi r x else 0|
          ≤ ∑ S' ∈ (Finset.univ.erase i).powerset,
              |powersetWeight (Finset.univ.erase i) p S' *
                ∑ r : Fin n → Bool,
                  if overlapSet (insert i S') r = {i} then fourierHat f r * chi r x else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
            refine Finset.sum_congr rfl (fun S' _ => ?_)
            rw [abs_mul, abs_of_nonneg (powersetWeight_nonneg _ hp0 hp1 S')]
  refine le_trans (le_of_eq ?_) htri
  congr 1
  -- Swap `∑ S'` and `∑ r` and evaluate `Pr_{S'}[S' ∩ (R \ {i}) = ∅] = (1 - p)^{|R| - 1}`.
  have hswap : ∑ S' ∈ (Finset.univ.erase i).powerset,
        powersetWeight (Finset.univ.erase i) p S' *
          (∑ r : Fin n → Bool,
            if overlapSet (insert i S') r = {i} then fourierHat f r * chi r x else 0) =
      ∑ r : Fin n → Bool,
        ∑ S' ∈ (Finset.univ.erase i).powerset,
          powersetWeight (Finset.univ.erase i) p S' *
            (if overlapSet (insert i S') r = {i} then fourierHat f r * chi r x else 0) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases hri : r i = true
  · simp only [hri, ↓reduceIte]
    have hiff : ∀ S' ∈ (Finset.univ.erase i).powerset,
        overlapSet (insert i S') r = {i} ↔ Disjoint S' ((charSupport r).erase i) := by
      intro S' hS'
      have hiS' : i ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS' h)).1 rfl
      constructor
      · intro hset
        rw [Finset.disjoint_left]
        intro j hjS' hjR
        have hjne : j ≠ i := (Finset.mem_erase.mp hjR).1
        have hrj : r j = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hjR).2).2
        have hmem : j ∈ overlapSet (insert i S') r :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hjS', hrj⟩
        rw [hset] at hmem
        exact hjne (Finset.mem_singleton.mp hmem)
      · intro hdisj
        ext j
        simp only [overlapSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hjS', hrj⟩
          · rfl
          · exfalso
            have hjne : j ≠ i := fun h => hiS' (h ▸ hjS')
            have hjR : j ∈ (charSupport r).erase i :=
              Finset.mem_erase.mpr ⟨hjne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩⟩
            exact Finset.disjoint_left.mp hdisj hjS' hjR
        · rintro rfl
          exact ⟨Or.inl rfl, hri⟩
    have hfactor : ∑ S' ∈ (Finset.univ.erase i).powerset,
          powersetWeight (Finset.univ.erase i) p S' *
            (if overlapSet (insert i S') r = {i} then fourierHat f r * chi r x else 0) =
        (∑ S' ∈ (Finset.univ.erase i).powerset,
          if Disjoint S' ((charSupport r).erase i)
          then powersetWeight (Finset.univ.erase i) p S' else 0) *
          (fourierHat f r * chi r x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun S' hS' => ?_)
      simp only [hiff S' hS']
      split_ifs <;> ring
    have hsub : (charSupport r).erase i ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    have hcard : ((charSupport r).erase i).card = wt r - 1 := by
      have hiR : i ∈ charSupport r := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩
      rw [Finset.card_erase_of_mem hiR, card_charSupport]
    rw [hfactor, sum_powersetWeight_disjoint hsub p, hcard]
    ring
  · simp only [hri]
    refine (Finset.sum_eq_zero (fun S' _ => ?_)).symm
    have hne : overlapSet (insert i S') r ≠ {i} := by
      intro hset
      have hmem : i ∈ overlapSet (insert i S') r := by rw [hset]; simp
      exact hri (Finset.mem_filter.mp hmem).2
    simp [hne]

/-- Exact homogeneity predicate (repairing BB14 Section 4's `|R| ≤ d` typo):
every nonzero Fourier coefficient `f̂(r) ≠ 0` has exact Hamming weight `wt r = d`. -/
def IsHomogeneous {n : ℕ} (d : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ r : Fin n → Bool, fourierHat f r ≠ 0 → wt r = d

/-- Every homogeneous degree-`d` function has Fourier degree at most `d`. -/
theorem isHomogeneous_hasDegreeLe {n d : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsHomogeneous d f) :
    HasDegreeLe d f := by
  intro r hr
  by_contra hne
  have := hf r hne
  omega

/-- **BB14 Lemma 4.8 (repaired for exact homogeneous `d ≥ 1`):**
`p (1 - p)^{d - 1} Inf(f) ≤ I_p(f)` for every `p ∈ [0, 1]`. -/
theorem bb14_lem4_8_homogeneous {n d : ℕ} (_hd : 1 ≤ d) {f : (Fin n → Bool) → ℝ}
    (hf : IsHomogeneous d f) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (1 - p) ^ (d - 1) * totalL1Inf f ≤ bb14Ip p f := by
  have hbase := bb14Ip_ge_p_mul_weighted_sum hp0 hp1 f
  have h1mp : 0 ≤ (1 - p) ^ (d - 1) := pow_nonneg (by linarith) _
  have hrew : p * ∑ i : Fin n, unifExpect (fun x =>
        |∑ r : Fin n → Bool,
          if r i = true then fourierHat f r * (1 - p) ^ (wt r - 1) * chi r x else 0|) =
      p * (1 - p) ^ (d - 1) * totalL1Inf f := by
    rw [mul_assoc]
    congr 1
    unfold totalL1Inf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold coordL1Inf l1Norm
    rw [← unifExpect_mul_const]
    congr 1
    funext x
    rw [discreteDeriv_eq_fourier_sum]
    have hinner : ∑ r : Fin n → Bool,
          (if r i = true then fourierHat f r * (1 - p) ^ (wt r - 1) * chi r x else 0) =
        (1 - p) ^ (d - 1) *
          ∑ r : Fin n → Bool, (if r i = true then fourierHat f r else 0) * chi r x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hri : r i = true
      · by_cases hfr : fourierHat f r = 0
        · simp [hri, hfr]
        · have hwt : wt r = d := hf r hfr
          simp only [hri, ↓reduceIte, hwt]
          ring
      · simp [hri]
    rw [hinner, abs_mul, abs_of_nonneg h1mp]
  rwa [hrew] at hbase

/-- Elementary lower bound `(1 - 1 / d)^{d - 1} ≥ exp (-1)` for every `d ≥ 1`
(maximizing `p (1 - p)^{d - 1}` at `p = 1 / d`, fixing BB14's "minimize" typo). -/
theorem exp_neg_one_le_one_sub_inv_pow {d : ℕ} (hd : 1 ≤ d) :
    Real.exp (-1) ≤ (1 - 1 / (d : ℝ)) ^ (d - 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.cast_one, div_one, sub_self, Nat.sub_self, pow_zero]
    have h1 : Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
    rwa [Real.exp_zero] at h1
  · set m : ℕ := d - 1
    have hm1 : 1 ≤ m := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : (d : ℝ) = (m : ℝ) + 1 := by
      dsimp only [m]; rw [Nat.cast_sub hd]; norm_num
    have hbase : 1 - 1 / (d : ℝ) = ((m : ℝ) / ((m : ℝ) + 1)) := by
      rw [hcast]; field_simp [ne_of_gt hmpos, show (m : ℝ) + 1 ≠ 0 by linarith]; ring
    have hrecip : (((m : ℝ) + 1) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have hstep : ((m : ℝ) + 1) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        have hrew : ((m : ℝ) + 1) / (m : ℝ) = 1 / (m : ℝ) + 1 := by
          field_simp [ne_of_gt hmpos]; ring
        rw [hrew]
        exact Real.add_one_le_exp (1 / (m : ℝ))
      calc
        (((m : ℝ) + 1) / (m : ℝ)) ^ m
            ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hstep m
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp 1 := by congr 1; field_simp [ne_of_gt hmpos]
    have hpow_pos : 0 < ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by positivity
    have hprod : ((m : ℝ) / ((m : ℝ) + 1)) ^ m * (((m : ℝ) + 1) / (m : ℝ)) ^ m = 1 := by
      rw [← mul_pow]
      have : (m : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (m : ℝ)) = 1 := by
        field_simp [ne_of_gt hmpos, show (m : ℝ) + 1 ≠ 0 by linarith]
      rw [this, one_pow]
    rw [hbase, Real.exp_neg]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [inv_le_iff_one_le_mul₀ hexp_pos]
    have hle : 1 ≤ Real.exp 1 * ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
      calc
        (1 : ℝ) = (((m : ℝ) + 1) / (m : ℝ)) ^ m * ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
              linarith
        _ ≤ Real.exp 1 * ((m : ℝ) / ((m : ℝ) + 1)) ^ m :=
              mul_le_mul_of_nonneg_right hrecip (le_of_lt hpow_pos)
    rw [mul_comm]
    exact hle

/-- **BB14 Theorem 4.1 (`d = 0` case):** Every homogeneous degree-`0` function has `Inf(f) = 0`. -/
theorem bb14_thm4_1_deg_zero {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsHomogeneous 0 f) :
    totalL1Inf f = 0 :=
  totalL1Inf_eq_zero_of_deg_zero (isHomogeneous_hasDegreeLe hf)

/-- **BB14 Theorem 4.1 (homogeneous quadratic bound):**
For every exact homogeneous degree-`d` function `f : {0, 1}^n → ℝ` (`d : ℕ`),
`Inf(f) ≤ e · d² · ‖f‖_∞`. -/
theorem bb14_thm4_1_homogeneous {n d : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsHomogeneous d f) :
    totalL1Inf f ≤ Real.exp 1 * (d : ℝ) ^ 2 * linfNorm f := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rw [bb14_thm4_1_deg_zero hf]; simp
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hdpos
    have hdposR : (0 : ℝ) < (d : ℝ) := by linarith
    set p : ℝ := 1 / (d : ℝ)
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := div_le_one_of_le₀ hd1 (le_of_lt hdposR)
    have hlb := bb14_lem4_8_homogeneous hdpos hf hp0 hp1
    have hub := bb14Ip_le_deg_mul_linfNorm hp0 hp1 (isHomogeneous_hasDegreeLe hf)
    have hexp := exp_neg_one_le_one_sub_inv_pow hdpos
    have hcomb : (1 / (d : ℝ)) * Real.exp (-1) * totalL1Inf f ≤ (d : ℝ) * linfNorm f := by
      have h1 : (1 / (d : ℝ)) * Real.exp (-1) * totalL1Inf f ≤
          p * (1 - p) ^ (d - 1) * totalL1Inf f := by
        refine mul_le_mul_of_nonneg_right ?_ (totalL1Inf_nonneg f)
        exact mul_le_mul_of_nonneg_left hexp hp0
      exact le_trans h1 (le_trans hlb hub)
    have hmul : (Real.exp 1 * (d : ℝ)) * ((1 / (d : ℝ)) * Real.exp (-1) * totalL1Inf f) ≤
        (Real.exp 1 * (d : ℝ)) * ((d : ℝ) * linfNorm f) :=
      mul_le_mul_of_nonneg_left hcomb (by positivity)
    have hL : (Real.exp 1 * (d : ℝ)) * ((1 / (d : ℝ)) * Real.exp (-1) * totalL1Inf f) =
        totalL1Inf f := by
      have he1 : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        (Real.exp 1 * (d : ℝ)) * ((1 / (d : ℝ)) * Real.exp (-1) * totalL1Inf f)
            = (Real.exp 1 * Real.exp (-1)) * ((d : ℝ) * (1 / (d : ℝ))) * totalL1Inf f := by ring
        _ = 1 * 1 * totalL1Inf f := by rw [he1, mul_one_div_cancel (ne_of_gt hdposR)]
        _ = totalL1Inf f := by ring
    have hR : (Real.exp 1 * (d : ℝ)) * ((d : ℝ) * linfNorm f) =
        Real.exp 1 * (d : ℝ) ^ 2 * linfNorm f := by ring
    linarith

/-! ## Section 2: Noise Operator `T_ρ`, `Lemma 6.1`, and General Cubic `Theorem 1.2` -/

/-- BB14 Definition 3.1: the noise operator `T_ρ f(x) = ∑_R f̂(R) ρ^{|R|} χ_R(x)`. -/
noncomputable def noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ r : Fin n → Bool, fourierHat f r * ρ ^ wt r * chi r x

/-- Exact Fourier coefficients of `T_ρ f`: `(T_ρ f)^(r) = f̂(r) · ρ^{|r|}`. -/
theorem fourierHat_noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (r : Fin n → Bool) :
    fourierHat (noiseOp ρ f) r = fourierHat f r * ρ ^ wt r :=
  fourierHat_sum_chi (fun t => fourierHat f t * ρ ^ wt t) r

/-- The noise operator preserves Fourier degree bounds. -/
theorem noiseOp_hasDegreeLe {n d : ℕ} (ρ : ℝ) {f : (Fin n → Bool) → ℝ} (hf : HasDegreeLe d f) :
    HasDegreeLe d (noiseOp ρ f) := by
  intro r hr
  rw [fourierHat_noiseOp, hf r hr, zero_mul]

/-- Convolution representation of `T_ρ`: `f ⋆ prodKernel (fun _ => ρ) = T_ρ f`. -/
theorem conv_prodKernel_const_eq_noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) :
    conv f (prodKernel (fun _ => ρ)) = noiseOp ρ f := by
  rw [← fourierHat_eq_iff]
  intro r
  rw [fourierHat_conv, fourierHat_prodKernel, fourierHat_noiseOp]
  congr 1
  have hprod : (∏ i : Fin n, if r i then ρ else 1) = ρ ^ wt r := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    unfold wt
    rw [Finset.card_filter]
  exact hprod

/-- `L∞` contraction of `T_ρ` for `ρ ∈ [-1, 1]` (BB14 Section 3, p. 5):
`‖T_ρ f‖_∞ ≤ ‖f‖_∞`. -/
theorem linfNorm_noiseOp_le_of_mem_Icc {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f : (Fin n → Bool) → ℝ) :
    linfNorm (noiseOp ρ f) ≤ linfNorm f := by
  rw [← conv_prodKernel_const_eq_noiseOp]
  have habs : ∀ _ : Fin n, |ρ| ≤ 1 := fun _ => abs_le.mpr (Set.mem_Icc.mp hρ)
  have h1 := linfNorm_conv_le f (prodKernel (fun _ => ρ))
  rwa [l1Norm_prodKernel habs, one_mul] at h1

/-- Univariate degree-`≤ d` polynomial `P_{f,x}(ρ) = ∑_{|r| ≤ d} (f̂(r) χ_r(x)) ρ^{|r|}`
representing `T_ρ f(x)` as a polynomial in `ρ`. -/
noncomputable def noisePoly {n : ℕ} (d : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ[X] :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n → Bool => wt r ≤ d),
    Polynomial.C (fourierHat f r * chi r x) * Polynomial.X ^ wt r

/-- `noisePoly d f x` has degree at most `d`. -/
theorem natDegree_noisePoly_le {n : ℕ} (d : ℕ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (noisePoly d f x).natDegree ≤ d := by
  unfold noisePoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun r hr => ?_⟩
  have hwt : wt r ≤ d := (Finset.mem_filter.mp hr).2
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hwt

/-- For `HasDegreeLe d f`, `(noisePoly d f x).eval ρ = T_ρ f(x)`. -/
theorem eval_noisePoly_eq_noiseOp {n d : ℕ} {f : (Fin n → Bool) → ℝ} (hf : HasDegreeLe d f)
    (x : Fin n → Bool) (ρ : ℝ) :
    (noisePoly d f x).eval ρ = noiseOp ρ f x := by
  unfold noisePoly noiseOp
  rw [Polynomial.eval_finsetSum]
  symm
  rw [← Finset.sum_subset (Finset.filter_subset (fun r : Fin n → Bool => wt r ≤ d) Finset.univ)]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    ring
  · intro r _ hnot
    have hlt : d < wt r := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    rw [hf r hlt]
    simp

/-- Chebyshev extrapolation for the noise operator (BB14 Section 6 + Lemma 6.2):
for `HasDegreeLe d f` and `ρ > 1`, `‖T_ρ f‖_∞ ≤ T_d(ρ) · ‖f‖_∞`. -/
theorem linfNorm_noiseOp_le_of_one_lt {n d : ℕ} {f : (Fin n → Bool) → ℝ} (hf : HasDegreeLe d f)
    {ρ : ℝ} (hρ : 1 < ρ) :
    linfNorm (noiseOp ρ f) ≤ (T ℝ (d : ℤ)).eval ρ * linfNorm f := by
  refine linfNorm_le_of_forall_abs_le (fun x => ?_)
  rw [← eval_noisePoly_eq_noiseOp hf x ρ]
  refine bb14_rivlin_poly_bound_ivt (natDegree_noisePoly_le d f x) (linfNorm_nonneg f) ?_ hρ
  intro t ht
  rw [eval_noisePoly_eq_noiseOp hf x t]
  exact le_trans (abs_le_linfNorm _ x) (linfNorm_noiseOp_le_of_mem_Icc ht f)

/-- **BB14 Lemma 6.1 (fixing `1_{S' ∩ R = ∅}` typo):**
For every `f : {0, 1}^n → ℝ` and `0 ≤ p < 1`,
`(p / (1 - p)) Inf(f) ≤ I_p(T_{(1 - p)⁻¹} f)` (and hence `p Inf(f) ≤ I_p(T_{(1 - p)⁻¹} f)`). -/
theorem bb14_lem6_1_noise_lower {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (f : (Fin n → Bool) → ℝ) :
    (p / (1 - p)) * totalL1Inf f ≤ bb14Ip p (noiseOp (1 - p)⁻¹ f) ∧
      p * totalL1Inf f ≤ bb14Ip p (noiseOp (1 - p)⁻¹ f) := by
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1mp_ne : 1 - p ≠ 0 := ne_of_gt h1mp_pos
  have hbase := bb14Ip_ge_p_mul_weighted_sum hp0 (le_of_lt hp1) (noiseOp (1 - p)⁻¹ f)
  have hrew : p * ∑ i : Fin n, unifExpect (fun x =>
        |∑ r : Fin n → Bool,
          if r i = true
          then fourierHat (noiseOp (1 - p)⁻¹ f) r * (1 - p) ^ (wt r - 1) * chi r x
          else 0|) =
      (p / (1 - p)) * totalL1Inf f := by
    have hdiv : p / (1 - p) = p * (1 - p)⁻¹ := div_eq_mul_inv p (1 - p)
    rw [hdiv, mul_assoc]
    congr 1
    unfold totalL1Inf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold coordL1Inf l1Norm
    rw [← unifExpect_mul_const]
    congr 1
    funext x
    rw [discreteDeriv_eq_fourier_sum]
    have hinner : ∑ r : Fin n → Bool,
          (if r i = true
           then fourierHat (noiseOp (1 - p)⁻¹ f) r * (1 - p) ^ (wt r - 1) * chi r x
           else 0) =
        (1 - p)⁻¹ *
          ∑ r : Fin n → Bool, (if r i = true then fourierHat f r else 0) * chi r x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hri : r i = true
      · have hwt_pos : 1 ≤ wt r := by
          rw [← card_charSupport]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hri⟩⟩
        have hwt_eq : wt r = (wt r - 1) + 1 := by omega
        have hcancel : ((1 - p)⁻¹) ^ wt r * (1 - p) ^ (wt r - 1) = (1 - p)⁻¹ := by
          conv_lhs => rw [hwt_eq]
          have hsub : wt r - 1 + 1 - 1 = wt r - 1 := by omega
          rw [hsub, pow_succ, mul_assoc, mul_comm (1 - p)⁻¹, ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ h1mp_ne, one_pow, one_mul]
        simp only [hri, ↓reduceIte, fourierHat_noiseOp]
        calc
          fourierHat f r * (1 - p)⁻¹ ^ wt r * (1 - p) ^ (wt r - 1) * chi r x
              = fourierHat f r * ((1 - p)⁻¹ ^ wt r * (1 - p) ^ (wt r - 1)) * chi r x := by ring
          _ = fourierHat f r * (1 - p)⁻¹ * chi r x := by rw [hcancel]
          _ = (1 - p)⁻¹ * (fourierHat f r * chi r x) := by ring
      · simp [hri]
    rw [hinner, abs_mul, abs_of_pos (inv_pos.mpr h1mp_pos)]
  have hstrong : (p / (1 - p)) * totalL1Inf f ≤ bb14Ip p (noiseOp (1 - p)⁻¹ f) := by
    rwa [hrew] at hbase
  have hp_le : p ≤ p / (1 - p) := by
    rw [le_div_iff₀ h1mp_pos]
    nlinarith
  exact ⟨hstrong, le_trans (mul_le_mul_of_nonneg_right hp_le (totalL1Inf_nonneg f)) hstrong⟩

/-- **BB14 Theorem 1.2 (general cubic bound with explicit `p = 1 / (2 d²)` repair):**
For every `d : ℕ` and every function `f : {0, 1}^n → ℝ` of Fourier degree at most `d`,
`Inf(f) ≤ 2 e⁴ · d³ · ‖f‖_∞`. -/
theorem bb14_thm1_2_general {n d : ℕ} {f : (Fin n → Bool) → ℝ} (hf : HasDegreeLe d f) :
    totalL1Inf f ≤ 2 * Real.exp 4 * (d : ℝ) ^ 3 * linfNorm f := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rw [totalL1Inf_eq_zero_of_deg_zero hf]; simp
  · have hparam := bb14_eval_T_inv_one_sub_half_deg_sq hdpos
    dsimp only at hparam
    rcases hparam with ⟨hp_pos, hp_le, hinv_gt1, hT_le, _⟩
    set p : ℝ := 1 / (2 * (d : ℝ) ^ 2)
    have hp_lt1 : p < 1 := by linarith
    have hlb := (bb14_lem6_1_noise_lower (le_of_lt hp_pos) hp_lt1 f).2
    have hub1 := bb14Ip_le_deg_mul_linfNorm (le_of_lt hp_pos) (le_of_lt hp_lt1)
      (noiseOp_hasDegreeLe (1 - p)⁻¹ hf)
    have hub2 := linfNorm_noiseOp_le_of_one_lt hf hinv_gt1
    have hchain : p * totalL1Inf f ≤ (d : ℝ) * (Real.exp 4 * linfNorm f) := by
      calc
        p * totalL1Inf f ≤ bb14Ip p (noiseOp (1 - p)⁻¹ f) := hlb
        _ ≤ (d : ℝ) * linfNorm (noiseOp (1 - p)⁻¹ f) := hub1
        _ ≤ (d : ℝ) * ((T ℝ (d : ℤ)).eval (1 - p)⁻¹ * linfNorm f) :=
              mul_le_mul_of_nonneg_left hub2 (Nat.cast_nonneg d)
        _ ≤ (d : ℝ) * (Real.exp 4 * linfNorm f) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hT_le (linfNorm_nonneg f)) (Nat.cast_nonneg d)
    have hdposR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
    have hmul := mul_le_mul_of_nonneg_left hchain (show (0 : ℝ) ≤ 2 * (d : ℝ) ^ 2 by positivity)
    have hL : (2 * (d : ℝ) ^ 2) * (p * totalL1Inf f) = totalL1Inf f := by
      dsimp only [p]
      field_simp [ne_of_gt hdposR]
    have hR : (2 * (d : ℝ) ^ 2) * ((d : ℝ) * (Real.exp 4 * linfNorm f)) =
        2 * Real.exp 4 * (d : ℝ) ^ 3 * linfNorm f := by ring
    linarith

/-! ## Section 3: Zero-Hölder Khintchine Inequality and Disjoint-Coordinate Flip -/

/-- Rademacher sum `Z_A(x) = ∑_{j ∈ A} x_j` over a subset of coordinates `A ⊆ [n]`. -/
def rademacherSum {n : ℕ} (A : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∑ j ∈ A, sgn (x j)

/-- Flipping coordinate `a` leaves `rademacherSum A` invariant whenever `a ∉ A`. -/
theorem unifExpect_mul_sgn_eq_zero_of_notMem {n : ℕ} {a : Fin n} {g : (Fin n → Bool) → ℝ}
    (hg : ∀ x : Fin n → Bool, g (Function.update x a (!x a)) = g x) :
    unifExpect (fun x => g x * sgn (x a)) = 0 := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x => Function.update x a (!x a)
      invFun := fun x => Function.update x a (!x a)
      left_inv := fun x => by funext j; by_cases hj : j = a <;> simp [hj]
      right_inv := fun x => by funext j; by_cases hj : j = a <;> simp [hj] }
  have hneg : unifExpect (fun x => g x * sgn (x a)) = -unifExpect (fun x => g x * sgn (x a)) := by
    conv_lhs => rw [← unifExpect_comp_equiv flip]
    rw [← DFKO07BoundedFourierTailCore.unifExpect_neg]
    congr 1
    funext x
    simp only [flip, Equiv.coe_fn_mk, hg x, Function.update_self, sgn_not]
    ring
  linarith

/-- Exact second and fourth moments of a Rademacher sum `Z_A = ∑_{j ∈ A} x_j`:
`𝔼[Z_A²] = |A|` and `𝔼[Z_A⁴] = 3 |A|² - 2 |A|`. -/
theorem rademacherSum_moments_two_four {n : ℕ} (A : Finset (Fin n)) :
    unifExpect (fun x => rademacherSum A x ^ 2) = (A.card : ℝ) ∧
      unifExpect (fun x => rademacherSum A x ^ 4) =
        3 * (A.card : ℝ) ^ 2 - 2 * (A.card : ℝ) := by
  induction A using Finset.induction_on with
  | empty =>
      have h0 : ∀ k : ℕ, k ≠ 0 → unifExpect (fun x : Fin n → Bool => rademacherSum ∅ x ^ k) = 0 := by
        intro k hk
        simp only [rademacherSum, Finset.sum_empty, zero_pow hk]
        exact unifExpect_const 0
      exact ⟨by simpa using h0 2 (by norm_num), by simpa using h0 4 (by norm_num)⟩
  | @insert a s ha ih =>
      rcases ih with ⟨ih2, ih4⟩
      have hinv : ∀ x : Fin n → Bool,
          rademacherSum s (Function.update x a (!x a)) = rademacherSum s x := by
        intro x
        unfold rademacherSum
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        simp [Function.update_of_ne hja]
      have hstep : ∀ x : Fin n → Bool,
          rademacherSum (insert a s) x = rademacherSum s x + sgn (x a) := by
        intro x
        unfold rademacherSum
        rw [Finset.sum_insert ha, add_comm]
      have hodd1 : unifExpect (fun x => rademacherSum s x * sgn (x a)) = 0 :=
        unifExpect_mul_sgn_eq_zero_of_notMem hinv
      have hodd3 : unifExpect (fun x => rademacherSum s x ^ 3 * sgn (x a)) = 0 :=
        unifExpect_mul_sgn_eq_zero_of_notMem (fun x => by rw [hinv x])
      have hsq1 : ∀ x : Fin n → Bool, sgn (x a) ^ 2 = 1 := fun x => by
        rw [sq, sgn_mul_self]
      have h2 : unifExpect (fun x => rademacherSum (insert a s) x ^ 2) =
          ((insert a s).card : ℝ) := by
        have hexp : (fun x => rademacherSum (insert a s) x ^ 2) =
            fun x => rademacherSum s x ^ 2 + (2 * (rademacherSum s x * sgn (x a)) + 1) := by
          funext x
          rw [hstep x]
          have h1 := hsq1 x
          nlinarith
        rw [hexp, unifExpect_add, unifExpect_add, unifExpect_mul_const, unifExpect_const,
          ih2, hodd1, Finset.card_insert_of_notMem ha]
        push_cast
        ring
      have h4 : unifExpect (fun x => rademacherSum (insert a s) x ^ 4) =
          3 * ((insert a s).card : ℝ) ^ 2 - 2 * ((insert a s).card : ℝ) := by
        have hexp : (fun x => rademacherSum (insert a s) x ^ 4) =
            fun x => rademacherSum s x ^ 4 +
              (4 * (rademacherSum s x ^ 3 * sgn (x a)) +
                (6 * rademacherSum s x ^ 2 +
                  (4 * (rademacherSum s x * sgn (x a)) + 1))) := by
          funext x
          rw [hstep x]
          have h1 := hsq1 x
          have h1' : sgn (x a) ^ 3 = sgn (x a) := by
            calc
              sgn (x a) ^ 3 = sgn (x a) ^ 2 * sgn (x a) := by ring
              _ = 1 * sgn (x a) := by rw [h1]
              _ = sgn (x a) := one_mul _
          have h1'' : sgn (x a) ^ 4 = 1 := by
            calc
              sgn (x a) ^ 4 = (sgn (x a) ^ 2) ^ 2 := by ring
              _ = 1 ^ 2 := by rw [h1]
              _ = 1 := one_pow 2
          calc
            (rademacherSum s x + sgn (x a)) ^ 4
                = rademacherSum s x ^ 4 + 4 * rademacherSum s x ^ 3 * sgn (x a) +
                  6 * rademacherSum s x ^ 2 * sgn (x a) ^ 2 +
                  4 * rademacherSum s x * sgn (x a) ^ 3 + sgn (x a) ^ 4 := by ring
            _ = rademacherSum s x ^ 4 +
                  (4 * (rademacherSum s x ^ 3 * sgn (x a)) +
                    (6 * rademacherSum s x ^ 2 +
                      (4 * (rademacherSum s x * sgn (x a)) + 1))) := by
                rw [h1, h1', h1'']; ring
        rw [hexp, unifExpect_add, unifExpect_add, unifExpect_add, unifExpect_add,
          unifExpect_mul_const, unifExpect_mul_const, unifExpect_mul_const, unifExpect_const,
          ih4, ih2, hodd3, hodd1, Finset.card_insert_of_notMem ha]
        push_cast
        ring
      exact ⟨h2, h4⟩

/-- **Zero-Hölder Khintchine Inequality (via two Cauchy–Schwarz steps, discharging BB14's CLT):**
For every coordinate subset `A ⊆ [n]`, `√(|A| / 3) ≤ 𝔼_x[|∑_{j ∈ A} x_j|]`. -/
theorem bb14_khintchine_l1_lb {n : ℕ} (A : Finset (Fin n)) :
    Real.sqrt ((A.card : ℝ) / 3) ≤ unifExpect (fun x => |rademacherSum A x|) := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hmpos
  · rw [h0]
    simp only [Nat.cast_zero, zero_div, Real.sqrt_zero]
    exact unifExpect_nonneg (fun _ => abs_nonneg _)
  · set Z : (Fin n → Bool) → ℝ := rademacherSum A
    have hm := rademacherSum_moments_two_four A
    set E1 : ℝ := unifExpect (fun x => |Z x|)
    set E2 : ℝ := unifExpect (fun x => Z x ^ 2)
    set E3 : ℝ := unifExpect (fun x => |Z x| ^ 3)
    set E4 : ℝ := unifExpect (fun x => Z x ^ 4)
    have hE1_nn : 0 ≤ E1 := unifExpect_nonneg (fun _ => abs_nonneg _)
    have hE2_eq : E2 = (A.card : ℝ) := hm.1
    have hE2_pos : 0 < E2 := by rw [hE2_eq]; exact Nat.cast_pos.mpr hmpos
    have hE4_le : E4 ≤ 3 * E2 ^ 2 := by
      have h1 : E4 = 3 * (A.card : ℝ) ^ 2 - 2 * (A.card : ℝ) := hm.2
      rw [hE2_eq]
      have : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      linarith
    -- Cauchy–Schwarz 1: `E2² ≤ E1 · E3`.
    have hcs1 : E2 ^ 2 ≤ E1 * E3 := by
      have h := unifExpect_mul_sq_le (fun x => Real.sqrt |Z x|)
        (fun x => |Z x| * Real.sqrt |Z x|)
      have hL : unifExpect (fun x => Real.sqrt |Z x| * (|Z x| * Real.sqrt |Z x|)) = E2 := by
        congr 1; funext x
        have hs : Real.sqrt |Z x| * Real.sqrt |Z x| = |Z x| := Real.mul_self_sqrt (abs_nonneg _)
        calc
          Real.sqrt |Z x| * (|Z x| * Real.sqrt |Z x|)
              = |Z x| * (Real.sqrt |Z x| * Real.sqrt |Z x|) := by ring
          _ = |Z x| * |Z x| := by rw [hs]
          _ = Z x ^ 2 := by rw [← sq, sq_abs]
      have hR1 : unifExpect (fun x => Real.sqrt |Z x| ^ 2) = E1 := by
        congr 1; funext x; exact Real.sq_sqrt (abs_nonneg _)
      have hR2 : unifExpect (fun x => (|Z x| * Real.sqrt |Z x|) ^ 2) = E3 := by
        congr 1; funext x
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
        ring
      rwa [hL, hR1, hR2] at h
    -- Cauchy–Schwarz 2: `E3² ≤ E2 · E4`.
    have hcs2 : E3 ^ 2 ≤ E2 * E4 := by
      have h := unifExpect_mul_sq_le (fun x => |Z x|) (fun x => Z x ^ 2)
      have hL : unifExpect (fun x => |Z x| * Z x ^ 2) = E3 := by
        congr 1; funext x; rw [← sq_abs (Z x)]; ring
      have hR1 : unifExpect (fun x => |Z x| ^ 2) = E2 := by
        congr 1; funext x; exact sq_abs (Z x)
      have hR2 : unifExpect (fun x => (Z x ^ 2) ^ 2) = E4 := by
        congr 1; funext x; ring
      rwa [hL, hR1, hR2] at h
    -- Combine: `E2⁴ ≤ E1² · E3² ≤ E1² · E2 · E4 ≤ 3 E1² · E2³`, so `E2 / 3 ≤ E1²`.
    have hcomb : E2 ^ 4 ≤ 3 * E1 ^ 2 * E2 ^ 3 := by
      have hsq : (E2 ^ 2) ^ 2 ≤ (E1 * E3) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      have hstep : E1 ^ 2 * E3 ^ 2 ≤ E1 ^ 2 * (E2 * E4) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg E1)
      have hstep2 : E1 ^ 2 * (E2 * E4) ≤ E1 ^ 2 * (E2 * (3 * E2 ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hE4_le (le_of_lt hE2_pos)) (sq_nonneg E1)
      calc
        E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (E1 * E3) ^ 2 := hsq
        _ = E1 ^ 2 * E3 ^ 2 := mul_pow E1 E3 2
        _ ≤ E1 ^ 2 * (E2 * E4) := hstep
        _ ≤ E1 ^ 2 * (E2 * (3 * E2 ^ 2)) := hstep2
        _ = 3 * E1 ^ 2 * E2 ^ 3 := by ring
    have hdiv : E2 / 3 ≤ E1 ^ 2 := by
      have hE2_3 : 0 < E2 ^ 3 := pow_pos hE2_pos 3
      have hle : E2 ≤ 3 * E1 ^ 2 := by nlinarith
      linarith
    rw [← hE2_eq]
    calc
      Real.sqrt (E2 / 3) ≤ Real.sqrt (E1 ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = E1 := Real.sqrt_sq hE1_nn

/-- Disjoint-coordinate flip lower bound (discharging BB14's conditional Jensen step in 5 lines):
for disjoint `A, B ⊆ [n]` and any real `a, b`,
`|b| · 𝔼[|Z_B|] ≤ 𝔼[|a Z_A - b Z_B|]` and `|a| · 𝔼[|Z_A|] ≤ 𝔼[|a Z_A - b Z_B|]`. -/
theorem unifExpect_abs_linear_disjoint_ge {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (a b : ℝ) :
    |b| * unifExpect (fun x => |rademacherSum B x|) ≤
        unifExpect (fun x => |a * rademacherSum A x - b * rademacherSum B x|) ∧
      |a| * unifExpect (fun x => |rademacherSum A x|) ≤
        unifExpect (fun x => |a * rademacherSum A x - b * rademacherSum B x|) := by
  have hflip : ∀ (U V : Finset (Fin n)), Disjoint U V → ∀ (u v : ℝ),
      |v| * unifExpect (fun x => |rademacherSum V x|) ≤
        unifExpect (fun x => |u * rademacherSum U x - v * rademacherSum V x|) := by
    intro U V hUV u v
    let flipU : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x j => if j ∈ U then !x j else x j
        invFun := fun x j => if j ∈ U then !x j else x j
        left_inv := fun x => by funext j; by_cases hj : j ∈ U <;> simp [hj]
        right_inv := fun x => by funext j; by_cases hj : j ∈ U <;> simp [hj] }
    have hU_neg : ∀ x, rademacherSum U (flipU x) = -rademacherSum U x := by
      intro x
      unfold rademacherSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      simp [flipU, hj, sgn_not]
    have hV_eq : ∀ x, rademacherSum V (flipU x) = rademacherSum V x := by
      intro x
      unfold rademacherSum
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjU : j ∉ U := Finset.disjoint_right.mp hUV hj
      simp [flipU, hjU]
    have hpt : ∀ x : Fin n → Bool,
        2 * (|v| * |rademacherSum V x|) ≤
          |u * rademacherSum U x - v * rademacherSum V x| +
            |u * rademacherSum U (flipU x) - v * rademacherSum V (flipU x)| := by
      intro x
      rw [hU_neg x, hV_eq x]
      have htri := abs_add_le (u * rademacherSum U x - v * rademacherSum V x)
        (u * (-rademacherSum U x) - v * rademacherSum V x)
      have hsimp : (u * rademacherSum U x - v * rademacherSum V x) +
          (u * (-rademacherSum U x) - v * rademacherSum V x) =
          -(2 * (v * rademacherSum V x)) := by ring
      rw [hsimp, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      exact htri
    have hexp := unifExpect_mono hpt
    rw [unifExpect_mul_const, unifExpect_mul_const, unifExpect_add,
      unifExpect_comp_equiv flipU
        (fun x => |u * rademacherSum U x - v * rademacherSum V x|)] at hexp
    linarith
  refine ⟨hflip A B hdisj a b, ?_⟩
  have hsym := hflip B A hdisj.symm b a
  have heq : (fun x => |b * rademacherSum B x - a * rademacherSum A x|) =
      fun x => |a * rademacherSum A x - b * rademacherSum B x| := by
    funext x
    rw [← abs_neg]
    congr 1
    ring
  rwa [heq] at hsym

/-! ## Section 4: Graph Cut-Deviation (`Theorem 1.4` / `Theorem 7.2`) and `K_k ⊔ K_k` Sharpness -/

/-- Canonical set of unordered vertex pairs `{(i, j) | i < j}` on `Fin n`. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- Twice the number of ordered pairs `i < j` equals `n (n - 1)`. -/
theorem two_mul_card_orderedPairs (n : ℕ) :
    2 * (orderedPairs n).card = n * (n - 1) := by
  have hlt_gt : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 > p.2)).card =
      (orderedPairs n).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hne : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card =
      (orderedPairs n).card + (Finset.univ.filter (fun p : Fin n × Fin n => p.1 > p.2)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
  have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
    have hbij : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ p.1
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (by rw [← h1, ← h2, h])
      · intro i _
        exact ⟨(i, i), by simp, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have htot : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card +
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n * n := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv : Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) ∪
          Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) = Finset.univ := by
        ext p; simp [em']
      rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hmul : n * (n - 1) + n = n * n := by
    cases n with
    | zero => simp
    | succ m =>
        have : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
        simpa using this
  omega

/-- Number of undirected edges `|E|` of a finite graph `G` on `Fin n`. -/
def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ((orderedPairs n).filter (fun p => G.Adj p.1 p.2)).card

/-- Edge density `ρ_G = |E| / C(n, 2)` of a graph `G` on `Fin n`. -/
noncomputable def edgeDensity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (edgeCount G : ℝ) / ((orderedPairs n).card : ℝ)

/-- For `n ≥ 2`, `0 < (orderedPairs n).card` and `edgeDensity G ∈ [0, 1]`. -/
theorem edgeDensity_mem_Icc {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    0 < (orderedPairs n).card ∧ edgeDensity G ∈ Set.Icc (0 : ℝ) 1 := by
  have h2 := two_mul_card_orderedPairs n
  have hpos : 0 < (orderedPairs n).card := by
    have : 2 ≤ n * (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      nlinarith
    omega
  refine ⟨hpos, Set.mem_Icc.mpr ⟨by unfold edgeDensity; positivity, ?_⟩⟩
  unfold edgeDensity edgeCount
  rw [div_le_one (Nat.cast_pos.mpr hpos)]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Number of edges `|E(S, S^c)|` crossing the cut `(S, S^c)`. -/
def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((orderedPairs n).filter (fun p =>
    G.Adj p.1 p.2 ∧ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))).card

/-- Signed cut discrepancy `|E(S, S^c)| - p |S| |S^c|`. -/
def cutDiscrepancy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (cutEdges G S : ℝ) - p * (S.card : ℝ) * ((n - S.card : ℕ) : ℝ)

/-- BB14 Definition 7.1: maximal two-sided cut-deviation
`D_p(G) = max_{S ⊆ V} ||E(S, S^c)| - p |S| |S^c||`. -/
noncomputable def cutDeviation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) => |cutDiscrepancy G p S|)

/-- Maximal one-sided cut-deviation `max_{S ⊆ V} (|E(S, S^c)| - p |S| |S^c|)`. -/
noncomputable def oneSidedCutDeviation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) => cutDiscrepancy G p S)

/-- BB14 Lemma 7.3 quadratic cut-discrepancy polynomial `g_p(x)`. -/
noncomputable def cutPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : ℝ)
    (x : Fin n → Bool) : ℝ :=
  ((edgeCount G : ℝ) / 2 - p * ((orderedPairs n).card : ℝ) / 2) +
    (p / 2) * (∑ q ∈ orderedPairs n, sgn (x q.1) * sgn (x q.2)) -
    (1 / 2) * (∑ q ∈ (orderedPairs n).filter (fun q => G.Adj q.1 q.2), sgn (x q.1) * sgn (x q.2))

/-- Bijection between subsets `S ⊆ Fin n` and hypercube assignments `x_S` (`i ∈ S ↔ x_S i = false`). -/
def cutEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun := fun S i => decide (i ∉ S)
  invFun := fun x => Finset.univ.filter (fun i => x i = false)
  left_inv := fun S => by ext i; simp
  right_inv := fun x => by funext i; cases h : x i <;> simp [h]

/-- Exact pair-crossing count identity for any predicate `P` on `orderedPairs n`:
`∑_{q ∈ pairs, P q} (1 - sgn(x_S q.1) sgn(x_S q.2)) / 2` equals the number of crossing pairs
satisfying `P`. -/
theorem sum_pair_cross_eq_card {n : ℕ} (Q : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :
    (Q.card : ℝ) / 2 - (1 / 2) * (∑ q ∈ Q, sgn (cutEquiv n S q.1) * sgn (cutEquiv n S q.2)) =
      ((Q.filter (fun q => (q.1 ∈ S ∧ q.2 ∉ S) ∨ (q.2 ∈ S ∧ q.1 ∉ S))).card : ℝ) := by
  have hterm : ∀ q ∈ Q,
      (1 - sgn (cutEquiv n S q.1) * sgn (cutEquiv n S q.2)) / 2 =
        if (q.1 ∈ S ∧ q.2 ∉ S) ∨ (q.2 ∈ S ∧ q.1 ∉ S) then (1 : ℝ) else 0 := by
    intro q _
    unfold cutEquiv
    by_cases h1 : q.1 ∈ S <;> by_cases h2 : q.2 ∈ S <;> simp [h1, h2]
  have hsum : ∑ q ∈ Q, (1 - sgn (cutEquiv n S q.1) * sgn (cutEquiv n S q.2)) / 2 =
      ((Q.filter (fun q => (q.1 ∈ S ∧ q.2 ∉ S) ∨ (q.2 ∈ S ∧ q.1 ∉ S))).card : ℝ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  rw [← hsum]
  simp_rw [sub_div]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hdiv : ∀ q : Fin n × Fin n,
      (1 / 2 : ℝ) * (sgn (cutEquiv n S q.1) * sgn (cutEquiv n S q.2)) =
        sgn (cutEquiv n S q.1) * sgn (cutEquiv n S q.2) / 2 := fun _ => by ring
  simp_rw [hdiv]
  ring

/-- The number of crossing unordered pairs `(i, j)` (`i < j`) for `S ⊆ Fin n` equals
`|S| · (n - |S|)`. -/
theorem card_crossing_orderedPairs {n : ℕ} (S : Finset (Fin n)) :
    ((orderedPairs n).filter (fun q => (q.1 ∈ S ∧ q.2 ∉ S) ∨ (q.2 ∈ S ∧ q.1 ∉ S))).card =
      S.card * (n - S.card) := by
  have hcompl : Sᶜ.card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  rw [← hcompl, ← Finset.card_product]
  refine Finset.card_bij
    (fun q _ => if q.1 ∈ S then (q.1, q.2) else (q.2, q.1)) ?_ ?_ ?_
  · intro q hq
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq.2 with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · simp [h1, h2]
    · simp [h1, h2]
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    by_cases h1 : q₁.1 ∈ S <;> by_cases h2 : q₂.1 ∈ S
    · simp only [h1, h2, ↓reduceIte] at heq; exact heq
    · exfalso
      simp only [h1, h2, ↓reduceIte] at heq
      have hq1 : q₁.1 < q₁.2 := hq₁.1
      have hq2 : q₂.1 < q₂.2 := hq₂.1
      have ha : q₁.1 = q₂.2 := congrArg Prod.fst heq
      have hb : q₁.2 = q₂.1 := congrArg Prod.snd heq
      exact lt_asymm (ha ▸ hq2) (hb ▸ hq1)
    · exfalso
      simp only [h1, h2, ↓reduceIte] at heq
      have hq1 : q₁.1 < q₁.2 := hq₁.1
      have hq2 : q₂.1 < q₂.2 := hq₂.1
      have ha : q₁.2 = q₂.1 := congrArg Prod.fst heq
      have hb : q₁.1 = q₂.2 := congrArg Prod.snd heq
      exact lt_asymm (ha ▸ hq1) (hb ▸ hq2)
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hp2' : p.2 ∉ S := Finset.mem_compl.mp hp2
    have hne : p.1 ≠ p.2 := fun h => hp2' (h ▸ hp1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(p.1, p.2), ?_, by simp [hp1]⟩
      simp [orderedPairs, hlt, hp1, hp2']
    · refine ⟨(p.2, p.1), ?_, by simp [hp2']⟩
      simp [orderedPairs, hgt, hp1, hp2']

/-- **BB14 Lemma 7.3:** Evaluating `cutPoly G p` at `x_S = cutEquiv n S` yields exact cut
discrepancy `|E(S, S^c)| - p |S| |S^c|`. -/
theorem bb14_lem7_3_cutPoly_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : ℝ)
    (S : Finset (Fin n)) :
    cutPoly G p (cutEquiv n S) = cutDiscrepancy G p S := by
  have hedge := sum_pair_cross_eq_card ((orderedPairs n).filter (fun q => G.Adj q.1 q.2)) S
  have hpair := sum_pair_cross_eq_card (orderedPairs n) S
  have hfilt_eq : ((orderedPairs n).filter (fun q => G.Adj q.1 q.2)).filter
        (fun q => (q.1 ∈ S ∧ q.2 ∉ S) ∨ (q.2 ∈ S ∧ q.1 ∉ S)) =
      (orderedPairs n).filter
        (fun q => G.Adj q.1 q.2 ∧ ((q.1 ∈ S ∧ q.2 ∉ S) ∨ (q.2 ∈ S ∧ q.1 ∉ S))) := by
    ext q; simp [and_assoc]
  rw [hfilt_eq] at hedge
  rw [card_crossing_orderedPairs S] at hpair
  unfold cutPoly cutDiscrepancy edgeCount cutEdges
  push_cast at hpair
  have hR : (((orderedPairs n).filter (fun p =>
        G.Adj p.1 p.2 ∧ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))).card : ℝ) -
      p * (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) =
      (((orderedPairs n).filter (fun p =>
        G.Adj p.1 p.2 ∧ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))).card : ℝ) -
      p * ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ)) := by ring
  rw [hR, ← hedge, ← hpair]
  ring

/-- `‖cutPoly G p‖_∞ = D_p(G)` for every graph `G` and parameter `p`. -/
theorem linfNorm_cutPoly_eq_cutDeviation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℝ) :
    linfNorm (cutPoly G p) = cutDeviation G p := by
  apply le_antisymm
  · refine linfNorm_le_of_forall_abs_le (fun x => ?_)
    have hx : x = cutEquiv n ((cutEquiv n).symm x) := ((cutEquiv n).apply_symm_apply x).symm
    rw [hx, bb14_lem7_3_cutPoly_eq]
    exact Finset.le_sup' (fun S => |cutDiscrepancy G p S|) (Finset.mem_univ _)
  · refine Finset.sup'_le Finset.univ_nonempty _ (fun S _ => ?_)
    rw [← bb14_lem7_3_cutPoly_eq G p S]
    exact abs_le_linfNorm _ _

/-- Degree-2 character indicator vector for an unordered pair `(i, j)` (`i ≠ j`). -/
def pairCharVec {n : ℕ} (i j : Fin n) : Fin n → Bool :=
  fun k => decide (k = i ∨ k = j)

/-- For `i ≠ j`, `chi (pairCharVec i j) x = sgn (x i) * sgn (x j)` and `wt (pairCharVec i j) = 2`. -/
theorem chi_and_wt_pairCharVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    chi (pairCharVec i j) x = sgn (x i) * sgn (x j) ∧ wt (pairCharVec i j) = 2 := by
  constructor
  · unfold chi pairCharVec
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hj]
    have hrest : ∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j,
        sgn (decide (k = i ∨ k = j) && x k) = 1 := by
      refine Finset.prod_eq_one (fun k hk => ?_)
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hrest, mul_one]
    simp
  · unfold wt pairCharVec
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj]
    have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j,
        (if decide (k = i ∨ k = j) = true then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hrest]
    simp

/-- At `p = edgeDensity G` (`n ≥ 2`), the constant term of `cutPoly` cancels identically,
so `cutPoly G (edgeDensity G)` is **exact homogeneous of degree `2`**. -/
theorem cutPoly_isHomogeneous_two {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsHomogeneous 2 (cutPoly G (edgeDensity G)) := by
  have hpos := (edgeDensity_mem_Icc hn G).1
  have hconst_zero : (edgeCount G : ℝ) / 2 - edgeDensity G * ((orderedPairs n).card : ℝ) / 2 = 0 := by
    unfold edgeDensity
    have hne : ((orderedPairs n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
    field_simp [hne]
    ring
  intro r hr
  -- Rewrite `cutPoly G (edgeDensity G)` as a sum of degree-2 characters.
  have hcoeff_eq : fourierHat (cutPoly G (edgeDensity G)) r =
      ∑ q ∈ orderedPairs n,
        ((if G.Adj q.1 q.2 then (edgeDensity G - 1) / 2 else edgeDensity G / 2) *
          fourierHat (chi (pairCharVec q.1 q.2)) r) := by
    have hfun : cutPoly G (edgeDensity G) = fun x =>
        ∑ q ∈ orderedPairs n,
          (if G.Adj q.1 q.2 then (edgeDensity G - 1) / 2 else edgeDensity G / 2) *
            chi (pairCharVec q.1 q.2) x := by
      funext x
      unfold cutPoly
      rw [hconst_zero, zero_add]
      have hsub : (edgeDensity G / 2) * (∑ q ∈ orderedPairs n, sgn (x q.1) * sgn (x q.2)) -
            (1 / 2) * (∑ q ∈ (orderedPairs n).filter (fun q => G.Adj q.1 q.2),
              sgn (x q.1) * sgn (x q.2)) =
          ∑ q ∈ orderedPairs n,
            (if G.Adj q.1 q.2 then (edgeDensity G - 1) / 2 else edgeDensity G / 2) *
              (sgn (x q.1) * sgn (x q.2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        split_ifs <;> ring
      rw [hsub]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have hne : q.1 ≠ q.2 := ne_of_lt (Finset.mem_filter.mp hq).2
      rw [(chi_and_wt_pairCharVec hne x).1]
    rw [hfun]
    unfold fourierHat
    simp_rw [Finset.sum_mul]
    rw [unifExpect_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp_rw [mul_assoc]
    rw [unifExpect_mul_const]
  rw [hcoeff_eq] at hr
  have hex : ∃ q ∈ orderedPairs n,
      (if G.Adj q.1 q.2 then (edgeDensity G - 1) / 2 else edgeDensity G / 2) *
        fourierHat (chi (pairCharVec q.1 q.2)) r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hr (Finset.sum_eq_zero hall)
  rcases hex with ⟨q, hq, hqne⟩
  have hchi_ne : fourierHat (chi (pairCharVec q.1 q.2)) r ≠ 0 := right_ne_zero_of_mul hqne
  rw [DFKO07BoundedFourierTailCore.fourierHat_chi] at hchi_ne
  have heq : pairCharVec q.1 q.2 = r := by
    by_contra hneq
    simp [hneq] at hchi_ne
  rw [← heq]
  exact (chi_and_wt_pairCharVec (ne_of_lt (Finset.mem_filter.mp hq).2) (fun _ => false)).2

/-- Neighbor set `N_G(i) = {j : Fin n | G.Adj i j}` of vertex `i`. -/
def nbrFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    Finset (Fin n) :=
  (Finset.univ.erase i).filter (fun j => G.Adj i j)

/-- Non-neighbor set `N_G^c(i) = {j ≠ i | ¬ G.Adj i j}` of vertex `i`. -/
def nonNbrFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    Finset (Fin n) :=
  (Finset.univ.erase i).filter (fun j => ¬ G.Adj i j)

/-- `nbrFinset G i` and `nonNbrFinset G i` are disjoint and their cardinalities sum to `n - 1`. -/
theorem nbr_nonNbr_partition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    Disjoint (nbrFinset G i) (nonNbrFinset G i) ∧
      (nbrFinset G i).card + (nonNbrFinset G i).card = n - 1 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
  · unfold nbrFinset nonNbrFinset
    have hunion : (Finset.univ.erase i).filter (fun j => G.Adj i j) ∪
        (Finset.univ.erase i).filter (fun j => ¬ G.Adj i j) = Finset.univ.erase i := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((Finset.univ.erase i).filter (fun j => G.Adj i j))
        ((Finset.univ.erase i).filter (fun j => ¬ G.Adj i j)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Exact formula for `|B_i (cutPoly G p) x|` (BB14 Eq. (12)):
`|B_i g_p(x)| = |(p / 2) ∑_{j ∈ nonNbr i} x_j - ((1 - p) / 2) ∑_{j ∈ nbr i} x_j|`. -/
theorem abs_discreteDeriv_cutPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℝ) (i : Fin n) (x : Fin n → Bool) :
    |discreteDeriv i (cutPoly G p) x| =
      |(p / 2) * rademacherSum (nonNbrFinset G i) x -
        ((1 - p) / 2) * rademacherSum (nbrFinset G i) x| := by
  have hderiv : discreteDeriv i (cutPoly G p) x =
      sgn (x i) * ((p / 2) * rademacherSum (nonNbrFinset G i) x -
        ((1 - p) / 2) * rademacherSum (nbrFinset G i) x) := by
    unfold discreteDeriv cutPoly
    have hdiff_pair : ∀ (Q : Finset (Fin n × Fin n)),
        (∑ q ∈ Q, sgn (x q.1) * sgn (x q.2)) -
          (∑ q ∈ Q, sgn (Function.update x i (!x i) q.1) *
            sgn (Function.update x i (!x i) q.2)) =
        ∑ q ∈ Q,
          if q.1 = i ∧ q.2 ≠ i then 2 * sgn (x i) * sgn (x q.2)
          else if q.2 = i ∧ q.1 ≠ i then 2 * sgn (x i) * sgn (x q.1)
          else 0 := by
      intro Q
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      by_cases h1 : q.1 = i <;> by_cases h2 : q.2 = i
      · rw [h1, h2]; simp [sgn_not]
      · rw [h1]; simp [h2, sgn_not]; ring
      · rw [h2]; simp [h1, sgn_not]; ring
      · simp [h1, h2]
    have hsum_erase : ∀ (P : Fin n → Fin n → Prop)
        [DecidablePred (fun q : Fin n × Fin n => P q.1 q.2)]
        [DecidablePred (fun j : Fin n => P i j)]
        (hsym : ∀ u v, P u v → P v u),
        ∑ q ∈ (orderedPairs n).filter (fun q => P q.1 q.2),
          (if q.1 = i ∧ q.2 ≠ i then 2 * sgn (x i) * sgn (x q.2)
           else if q.2 = i ∧ q.1 ≠ i then 2 * sgn (x i) * sgn (x q.1)
           else 0) =
        2 * sgn (x i) * ∑ j ∈ (Finset.univ.erase i).filter (fun j => P i j), sgn (x j) := by
      intro P _ _ hsym
      rw [Finset.mul_sum]
      have hsplit : ∑ q ∈ (orderedPairs n).filter (fun q => P q.1 q.2),
            (if q.1 = i ∧ q.2 ≠ i then 2 * sgn (x i) * sgn (x q.2)
             else if q.2 = i ∧ q.1 ≠ i then 2 * sgn (x i) * sgn (x q.1)
             else 0) =
          ∑ q ∈ ((orderedPairs n).filter (fun q => P q.1 q.2)).filter
              (fun q => q.1 = i ∨ q.2 = i),
            2 * sgn (x i) * sgn (x (if q.1 = i then q.2 else q.1)) := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have hne : q.1 ≠ q.2 := ne_of_lt hlt
        by_cases h1 : q.1 = i
        · have h2 : q.2 ≠ i := fun h => hne (h1.trans h.symm)
          simp [h1, h2]
        · by_cases h2 : q.2 = i
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hsplit]
      refine Finset.sum_bij (fun q _ => if q.1 = i then q.2 else q.1) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq.2 with h1 | h2
        · simp only [h1, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt (h1 ▸ hq.1.1), Finset.mem_univ _⟩,
            h1 ▸ hq.1.2⟩
        · have hne : q.1 ≠ i := h2 ▸ ne_of_lt hq.1.1
          simp only [hne, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
            h2 ▸ hsym q.1 q.2 hq.1.2⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        by_cases h1 : q₁.1 = i <;> by_cases h2 : q₂.1 = i
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Prod.ext (h1.trans h2.symm) heq
        · exfalso
          simp only [h1, h2, ↓reduceIte] at heq
          have hq22 : q₂.2 = i := hq₂.2.resolve_left h2
          exact lt_asymm (h1 ▸ hq₁.1.1) (hq22 ▸ heq ▸ hq₂.1.1)
        · exfalso
          simp only [h1, h2, ↓reduceIte] at heq
          have hq12 : q₁.2 = i := hq₁.2.resolve_left h1
          exact lt_asymm (h2 ▸ hq₂.1.1) (hq12 ▸ heq ▸ hq₁.1.1)
        · simp only [h1, h2, ↓reduceIte] at heq
          have hq12 : q₁.2 = i := hq₁.2.resolve_left h1
          have hq22 : q₂.2 = i := hq₂.2.resolve_left h2
          exact Prod.ext heq (hq12.trans hq22.symm)
      · intro j hj
        have hje := Finset.mem_erase.mp (Finset.mem_filter.mp hj).1
        have hjP : P i j := (Finset.mem_filter.mp hj).2
        rcases lt_or_gt_of_ne hje.1 with hlt | hgt
        · refine ⟨(j, i), ?_, by simp [hje.1]⟩
          simp [orderedPairs, hlt, hsym i j hjP]
        · refine ⟨(i, j), ?_, by simp⟩
          simp [orderedPairs, hgt, hjP]
      · intro q _; rfl
    have hP1 := hsum_erase (fun _ _ => True) (fun _ _ _ => trivial)
    have hP2 := hsum_erase G.Adj (fun _ _ h => G.adj_symm h)
    have hpair_diff : (∑ q ∈ orderedPairs n, sgn (x q.1) * sgn (x q.2)) -
          (∑ q ∈ orderedPairs n, sgn (Function.update x i (!x i) q.1) *
            sgn (Function.update x i (!x i) q.2)) =
        2 * sgn (x i) * (rademacherSum (nbrFinset G i) x + rademacherSum (nonNbrFinset G i) x) := by
      have h1 := hdiff_pair (orderedPairs n)
      have hfilt_true : (orderedPairs n).filter (fun _ => True) = orderedPairs n := by simp
      have hfilt_er : (Finset.univ.erase i).filter (fun _ => True) = Finset.univ.erase i := by simp
      rw [hfilt_true, hfilt_er] at hP1
      rw [h1, hP1]
      congr 1
      unfold rademacherSum nbrFinset nonNbrFinset
      rw [Finset.sum_filter_add_sum_filter_not]
    have hedge_diff : (∑ q ∈ (orderedPairs n).filter (fun q => G.Adj q.1 q.2),
            sgn (x q.1) * sgn (x q.2)) -
          (∑ q ∈ (orderedPairs n).filter (fun q => G.Adj q.1 q.2),
            sgn (Function.update x i (!x i) q.1) * sgn (Function.update x i (!x i) q.2)) =
        2 * sgn (x i) * rademacherSum (nbrFinset G i) x := by
      rw [hdiff_pair, hP2]
      rfl
    have hcomb : ((edgeCount G : ℝ) / 2 - p * ((orderedPairs n).card : ℝ) / 2 +
          p / 2 * ∑ q ∈ orderedPairs n, sgn (x q.1) * sgn (x q.2) -
          1 / 2 * ∑ q ∈ (orderedPairs n).filter (fun q => G.Adj q.1 q.2),
            sgn (x q.1) * sgn (x q.2) -
        ((edgeCount G : ℝ) / 2 - p * ((orderedPairs n).card : ℝ) / 2 +
          p / 2 * ∑ q ∈ orderedPairs n,
            sgn (Function.update x i (!x i) q.1) * sgn (Function.update x i (!x i) q.2) -
          1 / 2 * ∑ q ∈ (orderedPairs n).filter (fun q => G.Adj q.1 q.2),
            sgn (Function.update x i (!x i) q.1) * sgn (Function.update x i (!x i) q.2))) / 2 =
        (p / 2 * ((∑ q ∈ orderedPairs n, sgn (x q.1) * sgn (x q.2)) -
            (∑ q ∈ orderedPairs n,
              sgn (Function.update x i (!x i) q.1) * sgn (Function.update x i (!x i) q.2))) -
          1 / 2 * ((∑ q ∈ (orderedPairs n).filter (fun q => G.Adj q.1 q.2),
              sgn (x q.1) * sgn (x q.2)) -
            (∑ q ∈ (orderedPairs n).filter (fun q => G.Adj q.1 q.2),
              sgn (Function.update x i (!x i) q.1) * sgn (Function.update x i (!x i) q.2)))) / 2 := by
      ring
    rw [hcomb, hpair_diff, hedge_diff]
    ring
  rw [hderiv, abs_mul]
  have hs : |sgn (x i)| = 1 := by cases x i <;> simp
  rw [hs, one_mul]

/-- **BB14 Theorem 1.4 / Theorem 7.2 (Erdős–Goldberg–Pach–Spencer cut-deviation, repaired for
all `n ≥ 2` and odd `n`):** For every graph `G` on `n ≥ 2` vertices with edge density `ρ = ρ_G`,
`D_ρ(G) ≥ (1 / (8 e √6)) · min(ρ, 1 - ρ) · n · √(n - 1)` and
`D_ρ(G) ≥ (1 / (8 e √12)) · min(ρ, 1 - ρ) · n · √n`. -/
theorem bb14_thm7_2_cut_deviation {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    let ρ : ℝ := edgeDensity G
    (1 / (8 * Real.exp 1 * Real.sqrt 6)) * min ρ (1 - ρ) * (n : ℝ) * Real.sqrt ((n : ℝ) - 1) ≤
        cutDeviation G ρ ∧
      (1 / (8 * Real.exp 1 * Real.sqrt 12)) * min ρ (1 - ρ) * (n : ℝ) * Real.sqrt (n : ℝ) ≤
        cutDeviation G ρ := by
  intro ρ
  have hρ_mem := (edgeDensity_mem_Icc hn G).2
  have hρ0 : 0 ≤ ρ := (Set.mem_Icc.mp hρ_mem).1
  have hρ1 : ρ ≤ 1 := (Set.mem_Icc.mp hρ_mem).2
  have hmin_nn : 0 ≤ min ρ (1 - ρ) := le_min hρ0 (by linarith)
  -- Per-vertex lower bound on `Inf_i(g_ρ)` via disjoint-flip + zero-Hölder Khintchine.
  have hv_lb : ∀ i : Fin n,
      (min ρ (1 - ρ) / 2) * Real.sqrt (((n : ℝ) - 1) / 6) ≤ coordL1Inf i (cutPoly G ρ) := by
    intro i
    have hpart := nbr_nonNbr_partition G i
    unfold coordL1Inf l1Norm
    simp_rw [abs_discreteDeriv_cutPoly]
    have hflips := unifExpect_abs_linear_disjoint_ge hpart.1.symm (ρ / 2) ((1 - ρ) / 2)
    have hsumR : ((nbrFinset G i).card : ℝ) + ((nonNbrFinset G i).card : ℝ) = (n : ℝ) - 1 := by
      have hc : ((nbrFinset G i).card + (nonNbrFinset G i).card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hpart.2
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at hc
      norm_num at hc
      linarith
    rcases le_total ((nbrFinset G i).card : ℝ) ((nonNbrFinset G i).card : ℝ) with hle | hge
    · have hbig : ((n : ℝ) - 1) / 2 ≤ ((nonNbrFinset G i).card : ℝ) := by linarith
      have hk := bb14_khintchine_l1_lb (nonNbrFinset G i)
      have hsqrt : Real.sqrt (((n : ℝ) - 1) / 6) ≤
          Real.sqrt (((nonNbrFinset G i).card : ℝ) / 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have habs : |ρ / 2| = ρ / 2 := abs_of_nonneg (by linarith)
      calc
        (min ρ (1 - ρ) / 2) * Real.sqrt (((n : ℝ) - 1) / 6)
            ≤ (ρ / 2) * Real.sqrt (((nonNbrFinset G i).card : ℝ) / 3) := by
              refine mul_le_mul (by linarith [min_le_left ρ (1 - ρ)]) hsqrt
                (Real.sqrt_nonneg _) (by linarith)
        _ ≤ |ρ / 2| * unifExpect (fun x => |rademacherSum (nonNbrFinset G i) x|) := by
              rw [habs]
              exact mul_le_mul_of_nonneg_left hk (by linarith)
        _ ≤ unifExpect (fun x =>
              |(ρ / 2) * rademacherSum (nonNbrFinset G i) x -
                ((1 - ρ) / 2) * rademacherSum (nbrFinset G i) x|) := hflips.2
    · have hbig : ((n : ℝ) - 1) / 2 ≤ ((nbrFinset G i).card : ℝ) := by linarith
      have hk := bb14_khintchine_l1_lb (nbrFinset G i)
      have hsqrt : Real.sqrt (((n : ℝ) - 1) / 6) ≤
          Real.sqrt (((nbrFinset G i).card : ℝ) / 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have habs : |(1 - ρ) / 2| = (1 - ρ) / 2 := abs_of_nonneg (by linarith)
      calc
        (min ρ (1 - ρ) / 2) * Real.sqrt (((n : ℝ) - 1) / 6)
            ≤ ((1 - ρ) / 2) * Real.sqrt (((nbrFinset G i).card : ℝ) / 3) := by
              refine mul_le_mul (by linarith [min_le_right ρ (1 - ρ)]) hsqrt
                (Real.sqrt_nonneg _) (by linarith)
        _ ≤ |(1 - ρ) / 2| * unifExpect (fun x => |rademacherSum (nbrFinset G i) x|) := by
              rw [habs]
              exact mul_le_mul_of_nonneg_left hk (by linarith)
        _ ≤ unifExpect (fun x =>
              |(ρ / 2) * rademacherSum (nonNbrFinset G i) x -
                ((1 - ρ) / 2) * rademacherSum (nbrFinset G i) x|) := hflips.1
  -- Sum over all `n` vertices and apply Homogeneous Theorem 4.1 (`d = 2`).
  have htot_lb : (n : ℝ) * ((min ρ (1 - ρ) / 2) * Real.sqrt (((n : ℝ) - 1) / 6)) ≤
      totalL1Inf (cutPoly G ρ) := by
    unfold totalL1Inf
    calc
      (n : ℝ) * ((min ρ (1 - ρ) / 2) * Real.sqrt (((n : ℝ) - 1) / 6))
          = ∑ _i : Fin n, ((min ρ (1 - ρ) / 2) * Real.sqrt (((n : ℝ) - 1) / 6)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, coordL1Inf i (cutPoly G ρ) := Finset.sum_le_sum (fun i _ => hv_lb i)
  have htot_ub : totalL1Inf (cutPoly G ρ) ≤ 4 * Real.exp 1 * cutDeviation G ρ := by
    have h41 := bb14_thm4_1_homogeneous (cutPoly_isHomogeneous_two hn G)
    rw [linfNorm_cutPoly_eq_cutDeviation] at h41
    have : Real.exp 1 * ((2 : ℕ) : ℝ) ^ 2 * cutDeviation G ρ =
        4 * Real.exp 1 * cutDeviation G ρ := by push_cast; ring
    linarith
  have hsqrt6 : Real.sqrt (((n : ℝ) - 1) / 6) = Real.sqrt ((n : ℝ) - 1) / Real.sqrt 6 :=
    Real.sqrt_div (by have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith) 6
  have hbound1 : (1 / (8 * Real.exp 1 * Real.sqrt 6)) * min ρ (1 - ρ) * (n : ℝ) *
      Real.sqrt ((n : ℝ) - 1) ≤ cutDeviation G ρ := by
    have hcomb := le_trans htot_lb htot_ub
    rw [hsqrt6] at hcomb
    have hpos : 0 < 8 * Real.exp 1 * Real.sqrt 6 := by positivity
    rw [one_div]
    have hrew : (8 * Real.exp 1 * Real.sqrt 6)⁻¹ * min ρ (1 - ρ) * (n : ℝ) *
          Real.sqrt ((n : ℝ) - 1) =
        ((n : ℝ) * ((min ρ (1 - ρ) / 2) * (Real.sqrt ((n : ℝ) - 1) / Real.sqrt 6))) /
          (4 * Real.exp 1) := by
      have hs6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [hs6, he]
      ring
    rw [hrew, div_le_iff₀ (by positivity)]
    linarith
  have hbound2 : (1 / (8 * Real.exp 1 * Real.sqrt 12)) * min ρ (1 - ρ) * (n : ℝ) *
      Real.sqrt (n : ℝ) ≤ cutDeviation G ρ := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hratio : Real.sqrt (n : ℝ) / Real.sqrt 12 ≤ Real.sqrt ((n : ℝ) - 1) / Real.sqrt 6 := by
      rw [← Real.sqrt_div (by linarith), ← Real.sqrt_div (by linarith)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 : (1 / (8 * Real.exp 1 * Real.sqrt 12)) * min ρ (1 - ρ) * (n : ℝ) *
          Real.sqrt (n : ℝ) ≤
        (1 / (8 * Real.exp 1 * Real.sqrt 6)) * min ρ (1 - ρ) * (n : ℝ) *
          Real.sqrt ((n : ℝ) - 1) := by
      have hL : (1 / (8 * Real.exp 1 * Real.sqrt 12)) * min ρ (1 - ρ) * (n : ℝ) *
            Real.sqrt (n : ℝ) =
          (min ρ (1 - ρ) * (n : ℝ) / (8 * Real.exp 1)) * (Real.sqrt (n : ℝ) / Real.sqrt 12) := by
        ring
      have hR : (1 / (8 * Real.exp 1 * Real.sqrt 6)) * min ρ (1 - ρ) * (n : ℝ) *
            Real.sqrt ((n : ℝ) - 1) =
          (min ρ (1 - ρ) * (n : ℝ) / (8 * Real.exp 1)) *
            (Real.sqrt ((n : ℝ) - 1) / Real.sqrt 6) := by
        ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    exact le_trans h1 hbound1
  exact ⟨hbound1, hbound2⟩

/-- Explicit `3`-vertex graph (`K_2 ⊔ K_1`: edge `0 ~ 1`, isolated vertex `2`) witnessing that
BB14's unguarded `max(|N(i)|, |N^c(i)|) ≥ n / 2` fails at odd `n = 3`. -/
def odd3WitnessGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

/-- Decidability instance for `odd3WitnessGraph`. -/
instance : DecidableRel odd3WitnessGraph.Adj := fun u v => by
  unfold odd3WitnessGraph; infer_instance

/-- **Refutation witness for BB14's `≥ n / 2` odd-`n` slip:** In `odd3WitnessGraph` (`n = 3`),
vertex `0` has `|N(0)| = 1` and `|N^c(0)| = 1`, so `max(|N(0)|, |N^c(0)|) = 1 < 3 / 2`. -/
theorem bb14_thm7_2_odd3_max_deg_refutation :
    (nbrFinset odd3WitnessGraph 0).card = 1 ∧
      (nonNbrFinset odd3WitnessGraph 0).card = 1 ∧
      (max (nbrFinset odd3WitnessGraph 0).card (nonNbrFinset odd3WitnessGraph 0).card : ℝ) <
        (3 : ℝ) / 2 := by
  have h1 : (nbrFinset odd3WitnessGraph 0).card = 1 := by decide
  have h2 : (nonNbrFinset odd3WitnessGraph 0).card = 1 := by decide
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Disjoint union of two `k`-cliques `K_k ⊔ K_k` (complement of `K_{k, k}`) on `Fin (2 * k)`,
demonstrating one-sided optimality of BB14 Theorem 7.2 (p. 14). -/
def disjCliqueGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := u ≠ v ∧ (u.1 < k ↔ v.1 < k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidability instance for `disjCliqueGraph k`. -/
instance (k : ℕ) : DecidableRel (disjCliqueGraph k).Adj := fun u v => by
  unfold disjCliqueGraph; infer_instance

/-- Left clique vertex set `{0, ..., k - 1} ⊆ Fin (2 * k)`. -/
def leftClique (k : ℕ) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun u => u.1 < k)

/-- Right clique vertex set `{k, ..., 2k - 1} ⊆ Fin (2 * k)`. -/
def rightClique (k : ℕ) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun u => ¬ u.1 < k)

/-- Exact cardinalities of `leftClique k` and `rightClique k` are both `k`. -/
theorem card_left_right_clique (k : ℕ) :
    (leftClique k).card = k ∧ (rightClique k).card = k := by
  have hL : (leftClique k).card = k := by
    have hbij : (leftClique k).card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun u hu => (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Fin k)) ?_ ?_ ?_
      · intro u _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (fun x : Fin k => x.1) h)
      · intro i _
        exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have htot : (leftClique k).card + (rightClique k).card = 2 * k := by
    unfold leftClique rightClique
    have hunion : Finset.univ.filter (fun u : Fin (2 * k) => u.1 < k) ∪
        Finset.univ.filter (fun u : Fin (2 * k) => ¬ u.1 < k) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ.filter (fun u : Fin (2 * k) => u.1 < k))
        (Finset.univ.filter (fun u : Fin (2 * k) => ¬ u.1 < k)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  exact ⟨hL, by omega⟩

/-- Exact edge count of `K_k ⊔ K_k` is `k (k - 1)`. -/
theorem edgeCount_disjClique (k : ℕ) :
    edgeCount (disjCliqueGraph k) = k * (k - 1) := by
  have hsplit : (orderedPairs (2 * k)).filter (fun p => (disjCliqueGraph k).Adj p.1 p.2) =
      ((orderedPairs (2 * k)).filter (fun p => p.1.1 < k ∧ p.2.1 < k)) ∪
        ((orderedPairs (2 * k)).filter (fun p => ¬ p.1.1 < k ∧ ¬ p.2.1 < k)) := by
    ext p
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (p.1 < p.2 ∧ (p.1 ≠ p.2 ∧ (p.1.1 < k ↔ p.2.1 < k))) ↔
      (p.1 < p.2 ∧ p.1.1 < k ∧ p.2.1 < k) ∨ (p.1 < p.2 ∧ ¬ p.1.1 < k ∧ ¬ p.2.1 < k)
    constructor
    · rintro ⟨hlt, _, hiff⟩
      by_cases h1 : p.1.1 < k
      · exact Or.inl ⟨hlt, h1, hiff.mp h1⟩
      · exact Or.inr ⟨hlt, h1, fun h2 => h1 (hiff.mpr h2)⟩
    · rintro (⟨hlt, h1, h2⟩ | ⟨hlt, h1, h2⟩)
      · exact ⟨hlt, ne_of_lt hlt, ⟨fun _ => h2, fun _ => h1⟩⟩
      · exact ⟨hlt, ne_of_lt hlt, ⟨fun h => absurd h h1, fun h => absurd h h2⟩⟩
  have hdisj : Disjoint
      ((orderedPairs (2 * k)).filter (fun p => p.1.1 < k ∧ p.2.1 < k))
      ((orderedPairs (2 * k)).filter (fun p => ¬ p.1.1 < k ∧ ¬ p.2.1 < k)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hleft : ((orderedPairs (2 * k)).filter (fun p => p.1.1 < k ∧ p.2.1 < k)).card =
      (orderedPairs k).card := by
    refine Finset.card_bij
      (fun p hp => (⟨p.1.1, (Finset.mem_filter.mp hp).2.1⟩,
        ⟨p.2.1, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.1
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Fin.ext (congrArg (fun x => x.1.1) h)) (Fin.ext (congrArg (fun x => x.2.1) h))
    · intro q hq
      have hlt : q.1.1 < q.2.1 := (Finset.mem_filter.mp hq).2
      refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, rfl⟩
      simp [orderedPairs, hlt, q.1.2, q.2.2]
  have hright : ((orderedPairs (2 * k)).filter (fun p => ¬ p.1.1 < k ∧ ¬ p.2.1 < k)).card =
      (orderedPairs k).card := by
    refine Finset.card_bij
      (fun p hp => (⟨p.1.1 - k, by omega⟩, ⟨p.2.1 - k, by omega⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hlt : p.1.1 < p.2.1 := hp.1
      have h1 : k ≤ p.1.1 := Nat.le_of_not_lt hp.2.1
      change p.1.1 - k < p.2.1 - k
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂
      have h11 : k ≤ p₁.1.1 := Nat.le_of_not_lt hp₁.2.1
      have h12 : k ≤ p₁.2.1 := Nat.le_of_not_lt hp₁.2.2
      have h21 : k ≤ p₂.1.1 := Nat.le_of_not_lt hp₂.2.1
      have h22 : k ≤ p₂.2.1 := Nat.le_of_not_lt hp₂.2.2
      have ha : p₁.1.1 - k = p₂.1.1 - k := congrArg (fun x => x.1.1) h
      have hb : p₁.2.1 - k = p₂.2.1 - k := congrArg (fun x => x.2.1) h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      have hlt : q.1.1 < q.2.1 := (Finset.mem_filter.mp hq).2
      refine ⟨(⟨q.1.1 + k, by omega⟩, ⟨q.2.1 + k, by omega⟩), ?_, ?_⟩
      · simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by change q.1.1 + k < q.2.1 + k; omega, by omega, by omega⟩
      · ext <;> simp
  unfold edgeCount
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hleft, hright, ← two_mul,
    two_mul_card_orderedPairs k]

/-- Exact cut-edge formula for any cut `S` of `K_k ⊔ K_k`:
`cutEdges (disjCliqueGraph k) S = a (k - a) + b (k - b)` where `a = |S ∩ L|` and `b = |S ∩ R|`. -/
theorem cutEdges_disjClique (k : ℕ) (S : Finset (Fin (2 * k))) :
    let a := (S ∩ leftClique k).card
    let b := (S ∩ rightClique k).card
    cutEdges (disjCliqueGraph k) S = a * (k - a) + b * (k - b) := by
  intro a b
  have hpart : S.card = a + b := by
    have hunion : S = (S ∩ leftClique k) ∪ (S ∩ rightClique k) := by
      ext u
      simp only [leftClique, rightClique, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (S ∩ leftClique k) (S ∩ rightClique k) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      have h1' := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      exact h2' h1'
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  have ha_le : a ≤ k := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := leftClique k))
    rwa [(card_left_right_clique k).1] at this
  have hb_le : b ≤ k := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := rightClique k))
    rwa [(card_left_right_clique k).2] at this
  have hsplit : (orderedPairs (2 * k)).filter (fun p => (disjCliqueGraph k).Adj p.1 p.2 ∧
        ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S))) =
      ((orderedPairs (2 * k)).filter (fun p => p.1.1 < k ∧ p.2.1 < k ∧
        ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))) ∪
      ((orderedPairs (2 * k)).filter (fun p => ¬ p.1.1 < k ∧ ¬ p.2.1 < k ∧
        ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))) := by
    ext p
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (p.1 < p.2 ∧ (p.1 ≠ p.2 ∧ (p.1.1 < k ↔ p.2.1 < k)) ∧
        ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S))) ↔
      (p.1 < p.2 ∧ p.1.1 < k ∧ p.2.1 < k ∧ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S))) ∨
      (p.1 < p.2 ∧ ¬ p.1.1 < k ∧ ¬ p.2.1 < k ∧ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))
    constructor
    · rintro ⟨hlt, ⟨_, hiff⟩, hcross⟩
      by_cases h1 : p.1.1 < k
      · exact Or.inl ⟨hlt, h1, hiff.mp h1, hcross⟩
      · exact Or.inr ⟨hlt, h1, fun h2 => h1 (hiff.mpr h2), hcross⟩
    · rintro (⟨hlt, h1, h2, hcross⟩ | ⟨hlt, h1, h2, hcross⟩)
      · exact ⟨hlt, ⟨ne_of_lt hlt, ⟨fun _ => h2, fun _ => h1⟩⟩, hcross⟩
      · exact ⟨hlt, ⟨ne_of_lt hlt, ⟨fun h => absurd h h1, fun h => absurd h h2⟩⟩, hcross⟩
  have hdisj : Disjoint
      ((orderedPairs (2 * k)).filter (fun p => p.1.1 < k ∧ p.2.1 < k ∧
        ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S))))
      ((orderedPairs (2 * k)).filter (fun p => ¬ p.1.1 < k ∧ ¬ p.2.1 < k ∧
        ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hSL : ((orderedPairs (2 * k)).filter (fun p => p.1.1 < k ∧ p.2.1 < k ∧
        ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))).card = a * (k - a) := by
    let SL : Finset (Fin k) := Finset.univ.filter (fun i => (⟨i.1, by omega⟩ : Fin (2 * k)) ∈ S)
    have hSL_card : SL.card = a := by
      refine Finset.card_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (2 * k))) ?_ ?_ ?_
      · intro i hi
        have hiS := (Finset.mem_filter.mp hi).2
        exact Finset.mem_inter.mpr ⟨hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin (2 * k) => x.1) h)
      · intro u hu
        have huS := (Finset.mem_inter.mp hu).1
        have huL := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        exact ⟨⟨u.1, huL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩, Fin.ext rfl⟩
    rw [← hSL_card, ← card_crossing_orderedPairs SL]
    refine Finset.card_bij
      (fun p hp => (⟨p.1.1, (Finset.mem_filter.mp hp).2.1⟩,
        ⟨p.2.1, (Finset.mem_filter.mp hp).2.2.1⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, SL] at hp ⊢
      exact ⟨hp.1, hp.2.2.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Fin.ext (congrArg (fun x => x.1.1) h)) (Fin.ext (congrArg (fun x => x.2.1) h))
    · intro q hq
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, SL] at hq
      refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, rfl⟩
      simp [orderedPairs, hq.1, q.1.2, q.2.2, hq.2]
  have hSR : ((orderedPairs (2 * k)).filter (fun p => ¬ p.1.1 < k ∧ ¬ p.2.1 < k ∧
        ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)))).card = b * (k - b) := by
    let SR : Finset (Fin k) :=
      Finset.univ.filter (fun i => (⟨i.1 + k, by omega⟩ : Fin (2 * k)) ∈ S)
    have hSR_card : SR.card = b := by
      refine Finset.card_bij (fun i _ => (⟨i.1 + k, by omega⟩ : Fin (2 * k))) ?_ ?_ ?_
      · intro i hi
        have hiS := (Finset.mem_filter.mp hi).2
        refine Finset.mem_inter.mpr ⟨hiS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        dsimp only; omega
      · intro i₁ _ i₂ _ h
        have hv : i₁.1 + k = i₂.1 + k := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro u hu
        have huS := (Finset.mem_inter.mp hu).1
        have huR : ¬ u.1 < k := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        refine ⟨⟨u.1 - k, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : (⟨u.1 - k + k, by omega⟩ : Fin (2 * k)) = u := Fin.ext (by dsimp; omega)
        rwa [heq]
    rw [← hSR_card, ← card_crossing_orderedPairs SR]
    refine Finset.card_bij
      (fun p hp => (⟨p.1.1 - k, by omega⟩, ⟨p.2.1 - k, by omega⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, SR] at hp ⊢
      have h1 : k ≤ p.1.1 := Nat.le_of_not_lt hp.2.1
      have h2 : k ≤ p.2.1 := Nat.le_of_not_lt hp.2.2.1
      have he1 : (⟨p.1.1 - k + k, by omega⟩ : Fin (2 * k)) = p.1 := Fin.ext (by dsimp; omega)
      have he2 : (⟨p.2.1 - k + k, by omega⟩ : Fin (2 * k)) = p.2 := Fin.ext (by dsimp; omega)
      refine ⟨by change p.1.1 - k < p.2.1 - k; omega, ?_⟩
      simpa [he1, he2] using hp.2.2.2
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂
      have h11 : k ≤ p₁.1.1 := Nat.le_of_not_lt hp₁.2.1
      have h12 : k ≤ p₁.2.1 := Nat.le_of_not_lt hp₁.2.2.1
      have h21 : k ≤ p₂.1.1 := Nat.le_of_not_lt hp₂.2.1
      have h22 : k ≤ p₂.2.1 := Nat.le_of_not_lt hp₂.2.2.1
      have ha : p₁.1.1 - k = p₂.1.1 - k := congrArg (fun x => x.1.1) h
      have hb : p₁.2.1 - k = p₂.2.1 - k := congrArg (fun x => x.2.1) h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, SR] at hq
      have hlt : q.1.1 < q.2.1 := hq.1
      refine ⟨(⟨q.1.1 + k, by omega⟩, ⟨q.2.1 + k, by omega⟩), ?_, ?_⟩
      · simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by change q.1.1 + k < q.2.1 + k; omega, by omega, by omega, hq.2⟩
      · ext <;> simp
  unfold cutEdges
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hSL, hSR]

/-- **One-Sided Optimality Family (`K_k ⊔ K_k`, BB14 p. 14):**
For every `k ≥ 1`, `G = disjCliqueGraph k` on `n = 2k` vertices has density `ρ = (k - 1) / (2k - 1)`,
one-sided cut-deviation at most `k² / (4k - 2) = O(n)`, and two-sided cut-deviation at least
`k² (k - 1) / (2k - 1) = Θ(n²)` (witnessed by `S = leftClique k`). -/
theorem bb14_disjClique_oneSided_optimality {k : ℕ} (hk : 1 ≤ k) :
    let G := disjCliqueGraph k
    let ρ := edgeDensity G
    ρ = ((k - 1 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ) ∧
      oneSidedCutDeviation G ρ ≤ (k : ℝ) ^ 2 / (2 * (2 * (k : ℝ) - 1)) ∧
      ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) / (2 * (k : ℝ) - 1) ≤ cutDeviation G ρ := by
  intro G ρ
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hpairs : (orderedPairs (2 * k)).card = k * (2 * k - 1) := by
    have h2 := two_mul_card_orderedPairs (2 * k)
    have hmul : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
    omega
  have hρ_eq : ρ = ((k - 1 : ℕ) : ℝ) / ((2 * k - 1 : ℕ) : ℝ) := by
    dsimp only [ρ, G]
    unfold edgeDensity
    rw [edgeCount_disjClique k, hpairs]
    push_cast
    field_simp [ne_of_gt hkpos]
  have hρ_real : ρ = ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) := by
    rw [hρ_eq, Nat.cast_sub hk, Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast; norm_num
  have hdisc_formula : ∀ S : Finset (Fin (2 * k)),
      let a : ℝ := ((S ∩ leftClique k).card : ℝ)
      let b : ℝ := ((S ∩ rightClique k).card : ℝ)
      (2 * (k : ℝ) - 1) * cutDiscrepancy G ρ S =
        a * ((k : ℝ) - a) + b * ((k : ℝ) - b) - ((k : ℝ) - 1) * (a - b) ^ 2 := by
    intro S a b
    have hce := cutEdges_disjClique k S
    have hpart : S.card = (S ∩ leftClique k).card + (S ∩ rightClique k).card := by
      have hunion : S = (S ∩ leftClique k) ∪ (S ∩ rightClique k) := by
        ext u
        simp only [leftClique, rightClique, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint (S ∩ leftClique k) (S ∩ rightClique k) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have ha_le : (S ∩ leftClique k).card ≤ k := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := leftClique k))
      rwa [(card_left_right_clique k).1] at this
    have hb_le : (S ∩ rightClique k).card ≤ k := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := rightClique k))
      rwa [(card_left_right_clique k).2] at this
    have hS_le : S.card ≤ 2 * k := by omega
    unfold cutDiscrepancy
    rw [hce, hρ_real]
    have hcast_ce : (((S ∩ leftClique k).card * (k - (S ∩ leftClique k).card) +
        (S ∩ rightClique k).card * (k - (S ∩ rightClique k).card) : ℕ) : ℝ) =
        a * ((k : ℝ) - a) + b * ((k : ℝ) - b) := by
      push_cast [a, b, Nat.cast_sub ha_le, Nat.cast_sub hb_le]
      ring
    have hcast_S : (S.card : ℝ) = a + b := by
      rw [hpart]; push_cast [a, b]; rfl
    have hcast_Sc : ((2 * k - S.card : ℕ) : ℝ) = 2 * (k : ℝ) - (a + b) := by
      rw [Nat.cast_sub hS_le, hcast_S]; push_cast; ring
    rw [hcast_ce, hcast_S, hcast_Sc]
    field_simp [ne_of_gt h2k1_pos]
    ring
  have hone : oneSidedCutDeviation G ρ ≤ (k : ℝ) ^ 2 / (2 * (2 * (k : ℝ) - 1)) := by
    refine Finset.sup'_le Finset.univ_nonempty _ (fun S _ => ?_)
    have hf := hdisc_formula S
    dsimp only at hf
    set a : ℝ := ((S ∩ leftClique k).card : ℝ)
    set b : ℝ := ((S ∩ rightClique k).card : ℝ)
    have ha_bnd : a * ((k : ℝ) - a) ≤ (k : ℝ) ^ 2 / 4 := by
      have : (2 * a - (k : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have hb_bnd : b * ((k : ℝ) - b) ≤ (k : ℝ) ^ 2 / 4 := by
      have : (2 * b - (k : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have hdiff_nn : 0 ≤ ((k : ℝ) - 1) * (a - b) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hmul : (2 * (k : ℝ) - 1) * cutDiscrepancy G ρ S ≤ (k : ℝ) ^ 2 / 2 := by linarith
    rw [le_div_iff₀ (by linarith)]
    linarith
  have htwo : ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) / (2 * (k : ℝ) - 1) ≤ cutDeviation G ρ := by
    have hf := hdisc_formula (leftClique k)
    dsimp only at hf
    have hLL : (leftClique k ∩ leftClique k).card = k := by
      rw [Finset.inter_self, (card_left_right_clique k).1]
    have hLR : (leftClique k ∩ rightClique k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      exact h2 h1
    rw [hLL, hLR] at hf
    simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero, sub_self, mul_zero, zero_sub] at hf
    have hval : cutDiscrepancy G ρ (leftClique k) =
        -((k : ℝ) ^ 2 * ((k : ℝ) - 1)) / (2 * (k : ℝ) - 1) := by
      rw [eq_div_iff (ne_of_gt h2k1_pos)]
      linarith
    have habs : |cutDiscrepancy G ρ (leftClique k)| =
        ((k : ℝ) ^ 2 * ((k : ℝ) - 1)) / (2 * (k : ℝ) - 1) := by
      rw [hval, neg_div, abs_neg, abs_of_nonneg]
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (le_of_lt h2k1_pos)
    rw [← habs]
    exact Finset.le_sup' (fun S => |cutDiscrepancy G ρ S|) (Finset.mem_univ (leftClique k))
  exact ⟨hρ_eq, hone, htwo⟩

/-- Concrete sharpness values for `K_3 ⊔ K_3` (`≤ 9/10` vs. `≥ 18/5`) and `K_4 ⊔ K_4`
(`≤ 8/7` vs. `≥ 48/7`). -/
theorem bb14_disjClique_k3_k4_concrete :
    (oneSidedCutDeviation (disjCliqueGraph 3) (edgeDensity (disjCliqueGraph 3)) ≤ (9 : ℝ) / 10 ∧
      (18 : ℝ) / 5 ≤ cutDeviation (disjCliqueGraph 3) (edgeDensity (disjCliqueGraph 3))) ∧
    (oneSidedCutDeviation (disjCliqueGraph 4) (edgeDensity (disjCliqueGraph 4)) ≤ (8 : ℝ) / 7 ∧
      (48 : ℝ) / 7 ≤ cutDeviation (disjCliqueGraph 4) (edgeDensity (disjCliqueGraph 4))) := by
  have h3 := bb14_disjClique_oneSided_optimality (k := 3) (by omega)
  have h4 := bb14_disjClique_oneSided_optimality (k := 4) (by omega)
  dsimp only at h3 h4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : ((3 : ℕ) : ℝ) ^ 2 / (2 * (2 * ((3 : ℕ) : ℝ) - 1)) = 9 / 10 := by norm_num
    linarith [h3.2.1]
  · have : ((3 : ℕ) : ℝ) ^ 2 * (((3 : ℕ) : ℝ) - 1) / (2 * ((3 : ℕ) : ℝ) - 1) = 18 / 5 := by
      norm_num
    linarith [h3.2.2]
  · have : ((4 : ℕ) : ℝ) ^ 2 / (2 * (2 * ((4 : ℕ) : ℝ) - 1)) = 8 / 7 := by norm_num
    linarith [h4.2.1]
  · have : ((4 : ℕ) : ℝ) ^ 2 * (((4 : ℕ) : ℝ) - 1) / (2 * ((4 : ℕ) : ℝ) - 1) = 48 / 7 := by
      norm_num
    linarith [h4.2.2]

end PNP.BB14L1InfluenceAndCutDeviationTheorem
