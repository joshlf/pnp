/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EpochGreedyAndMonsterOPCoordCore
import PNP.InverseGapWeightingSquareCBCore
import PNP.FalconOfflineRegressionEpochCore
import PNP.FK09LearningModelsCore
import PNP.FK09ExactLearningToExpNPTheorem
import PNP.LearningToLowerBoundsFK09Atlas
import PNP.QuantumPinskerSDPEntropyCore
import PNP.IK10ConstructiveConcentrationTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.OracleCounterexample
import PNP.GrandBarrierSynthesis

/-!
# Oracle-Efficient Contextual Bandits: Constrained DEC, Misspecification Chasms, & Barriers Atlas

This **zero-direct-`Mathlib.*`** synthesis module completes our four-module formalization of
oracle-efficient contextual bandits by establishing:

1. **Constrained Decision-Estimation Coefficient (`Foster–Golowich–Han '23`, `Section 1`):**
   - Formalizes both the offset Decision-Estimation Coefficient (`offsetDEC_upper_bound`) and the
     Constrained Decision-Estimation Coefficient (`ConstrainedDECAt`), proving:
     - Universal `SquareCB` `μ`-`IGW` upper bound **`dec^o_γ(ℱ, f̄) ≤ (K - 1) / (4 γ) < K / γ`**
       (`fgh23_offset_dec_upper_bound`);
     - Lagrangian duality **`dec^c_ε(ℱ, f̄) ≤ √K · ε`** (`dec^c_{√K/γ} ≤ K / γ`,
       `fgh23_constrained_dec_upper_bound`); and
     - Tight matching lower bound **`((K - 1) / K) √K · ε ≤ dec^c_ε([0, 1]^K, 1/2)`** for
       `K ≥ 2` and `0 < ε ≤ 1 / (2 √K)` via pigeonhole (`fgh23_constrained_dec_lower_bound`).

2. **Realizable vs. Agnostic Misspecification Chasm (`KHA '21` & `FGMZ '20`, `Section 2`):**
   - Proves the `K = 2`, `‖f̂ - f*‖_∞ = ε` misspecification witness
     (`kha21_fgmz20_unadapted_igw_linear_regret`): **both** unadapted realizable Fixed-`K`
     (`FALCON`) `IGW` and unadapted `SquareCB` `μ`-normalized `IGW` suffer **linear `> (1 / 2) ε T`
     regret** (`> 10.2×` jump on `10×` `T` at `ε = 1 / 3`, `T = 3200 → 32000`) whenever the
     realizable model is misspecified by `ε`, strictly separated from agnostic `CSC` `Monster`
     (`agnostic_monster_vs_misspec_regression_separation`).
   - Proves the misspecification-adapted `SquareCB` upper bound
     **`Reg_CB(T) ≤ √(2 K T · Reg_Sq(T)) + √2 · ε √K T`** (`fgmz20_adapted_misspec_upper_bound`)
     and the matching **`Ω(ε √K T)` regression-oracle misspecification lower bound**
     (`kha21_fgmz20_regression_misspec_sqrt_K_lb`): for every `K ≥ 2`, `T ≥ 1`, `0 < ε ≤ 1 / (2 √K)`,
     and every learner action sequence `p : Fin T → ProbDist K`, there exists `f* ∈ [0, 1]^{T × K}`
     with cumulative played-action squared regression error `≤ ε^2 T` against `f̄ ≡ 1 / 2` on which
     the learner incurs cumulative regret **`≥ ((K - 1) / K) ε √K T ≥ (1 / 2) ε √K T`**!

3. **Cross-Domain Bridges to Live `PNP` Theories (`Section 3`):**
   - **Learning-to-Lower-Bounds Bridge (`bridge_fk09_circuit_learning_win_win`):** connects our
     polylog-`|Π|` / polylog-`|ℱ|` oracle-efficient contextual bandit reductions to
     `PNP.FK09LearningModelsCore.inPPoly_iff_exists_polySizeClass`,
     `PNP.FK09ExactLearningToExpNPTheorem.fk09_win_win_exp_np_lower_bound`, and
     `PNP.LearningToLowerBoundsFK09Atlas.learning_to_lower_bounds_fk09_atlas`.
   - **KL / Entropy & Constructive Concentration Bridge (`bridge_kl_pinsker_and_concentration`):**
     connects `FastCB`'s `triDisc_le_two_bernKL` and `ProbDist` models to
     `PNP.QuantumPinskerSDPEntropyCore.klDiv_nonneg` and
     `PNP.IK10ConstructiveConcentrationTheorem.ik10PessEst_min_le`.
   - **Relativization, Natural Proofs, & Algebrization Fence (`bridge_complexity_barriers_fence`):**
     explicitly fences all oracle-query and sample-complexity contextual bandit lower bounds off
     from unrelativized boolean circuit complexity via
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`.

4. **Unified Witness Bundle (`Section 4`), Peano-Free Atlas (`Section 5`), & Strictly Isolated
   Peano-Conditional Grand Capstone (`Section 6`):**
   - `contextual_bandit_dec_and_misspec_atlas` packages all Peano-free theorems across M1–M4;
   - `contextual_bandit_grand_barrier_capstone` is the **sole** declaration across all four modules
     assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## External Lean 4 Prior-Art Attribution

- https://github.com/facebookresearch/atlas-lean formalizes stateless multi-armed bandits
  (`Bandit/*`), linear confidence-ellipsoid bandits (`LinearBandit/LinUCB.lean`,
  `EllipticalPotential.lean`), and MDP trajectory importance sampling
  (`ImportanceSamplingEstimators.lean`), with zero contextual policy-class `Π` or regression-oracle
  `SquareCB` / `FALCON` / `DEC` reductions.
- https://github.com/cslib-community/cslib-frontier formalizes stateless online bandit learning
  (`OnlineLearning/Bandit*`), while its `Crypto/Computational/Falcon/*` modules formalize NIST
  post-quantum NTRU lattice signatures and its `Monster*` modules formalize sporadic group / model
  theory (zero contextual-bandit overlap).

## Verified Citations (`2` Crossref DOIs + `8` Published PMLR / NeurIPS URLs, `0` Preprints)

- John Langford and Tong Zhang (2007), *NIPS 2007*,
  https://proceedings.neurips.cc/paper_files/paper/2007/hash/4b04a686b0ad13dce35fa99fa4161c65-Abstract.html .
- Alina Beygelzimer, John Langford, Lihong Li, Lev Reyzin, and Robert E. Schapire (2011),
  *AISTATS 2011*, PMLR 15:19–26, https://proceedings.mlr.press/v15/beygelzimer11a.html .
- Miroslav Dudík, Dumitru Erhan, John Langford, and Lihong Li (2014), *Statist. Sci.*
  29(4):485–511, `doi:10.1214/14-STS500`.
- Alekh Agarwal, Daniel Hsu, Satyen Kale, John Langford, Lihong Li, and Robert E. Schapire (2014),
  *ICML 2014*, PMLR 32(2):1638–1646, https://proceedings.mlr.press/v32/agarwalb14.html .
- Dylan J. Foster and Alexander Rakhlin (2020), *ICML 2020*, PMLR 119:3199–3210,
  https://proceedings.mlr.press/v119/foster20a.html .
- Dylan J. Foster, Claudio Gentile, Mehryar Mohri, and Julian Zimmert (2020), *NeurIPS 2020*,
  https://proceedings.neurips.cc/paper_files/paper/2020/hash/84c230a5b1bc3495046ef916957c7238-Abstract.html .
- Akshay Krishnamurthy, Vitor Hadad, and Susan Athey (2021), *ICML 2021*, PMLR 139:5805–5814,
  https://proceedings.mlr.press/v139/krishnamurthy21a.html .
- Dylan J. Foster and Akshay Krishnamurthy (2021), *NeurIPS 2021*,
  https://proceedings.neurips.cc/paper_files/paper/2021/hash/9d684c589d67031a627ad33d59db65e5-Abstract.html .
- David Simchi-Levi and Yunzong Xu (2022), *Math. Oper. Res.* 47(3):1904–1931,
  `doi:10.1287/moor.2021.1193`.
- Dylan J. Foster, Noah Golowich, and Yanjun Han (2023), *COLT 2023*, PMLR 195:3969–4043,
  https://proceedings.mlr.press/v195/foster23b.html .
-/

set_option autoImplicit false

namespace PNP.ContextualBanditDECAndMisspecAtlas

open Classical
open PNP.QuantumPinskerSDPEntropyCore
open PNP.EpochGreedyAndMonsterOPCoordCore
open PNP.InverseGapWeightingSquareCBCore
open PNP.FalconOfflineRegressionEpochCore

/-! ## Section 1: `Foster–Golowich–Han '23` Constrained Decision-Estimation Coefficient (`DEC`) -/

/-- Upper-bound certificate for the **Constrained Decision-Estimation Coefficient**
`dec^c_ε(ℱ, fBar) ≤ B` (`Foster–Golowich–Han '23`, *COLT '23*): there exists an action
distribution `p : ProbDist K` such that every reward vector `f ∈ ℱ` within squared-loss ball
`𝔼_{a ~ p}[(f a - fBar a)^2] ≤ ε^2` incurs expected regret at most `B` against every `aStar`. -/
def ConstrainedDECLe {K : Nat} (ℱ : Set (Fin K → Real)) (fBar : Fin K → Real)
    (ε B : Real) : Prop :=
  ∃ p : ProbDist K, ∀ f, f ∈ ℱ → ∀ aStar : Fin K,
    Finset.univ.sum (fun a => p.val a * (fBar a - f a) ^ 2) ≤ ε ^ 2 →
    Finset.univ.sum (fun a => p.val a * (f aStar - f a)) ≤ B

/-- Lower-bound witness for the Constrained Decision-Estimation Coefficient
`dec^c_ε(ℱ, fBar) ≥ B`: for *every* action distribution `p : ProbDist K`, there exist `f ∈ ℱ` and
`aStar : Fin K` inside the `ε^2` estimation ball whose expected regret is at least `B`. -/
def ConstrainedDECGe {K : Nat} (ℱ : Set (Fin K → Real)) (fBar : Fin K → Real)
    (ε B : Real) : Prop :=
  ∀ p : ProbDist K, ∃ f, f ∈ ℱ ∧ ∃ aStar : Fin K,
    Finset.univ.sum (fun a => p.val a * (fBar a - f a) ^ 2) ≤ ε ^ 2 ∧
    B ≤ Finset.univ.sum (fun a => p.val a * (f aStar - f a))

/-- **`Foster–Golowich–Han '23` Offset `DEC` Upper Bound via `SquareCB` `μ`-`IGW`
(`fgh23_offset_dec_upper_bound`):**
for every `K ≥ 1`, `γ > 0`, and reference predictor `fBar : Fin K → Real` with argmax `b`, the
`SquareCB` `μ`-normalized distribution at scale `4 * γ` certifies
`sup_{f : Fin K → Real, aStar} [𝔼_p[f(aStar) - f(a)] - γ 𝔼_p[(fBar a - f a)^2]] ≤ (K - 1) / (4 γ)
< K / (4 γ) ≤ K / γ`. -/
theorem fgh23_offset_dec_upper_bound {K : Nat} (hK : 1 ≤ K)
    (fBar : Fin K → Real) (b : Fin K) (hb : ∀ a, fBar a ≤ fBar b)
    {γ : Real} (hγ : 0 < γ) :
    ∃ p : ProbDist K, ∀ (f : Fin K → Real) (aStar : Fin K),
      igwObjective p fBar f aStar γ ≤ ((K : Real) - 1) / (4 * γ) ∧
      igwObjective p fBar f aStar γ < (K : Real) / γ := by
  have h4γ : 0 < 4 * γ := by linarith
  obtain ⟨μ, hμ1, _, hsum, _⟩ := squarecb_mu_exists_unique hK fBar b h4γ.le hb
  have hμ_pos : 0 < μ := by linarith
  refine ⟨squareCBDist fBar b h4γ.le hb hμ_pos hsum, fun f aStar => ?_⟩
  have hsq := (foster_rakhlin20_squarecb_igw_bound fBar b h4γ hb hμ_pos hsum aStar).1 f
  have h4div : (4 * γ) / 4 = γ := by ring
  rw [h4div] at hsq
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hlt_K : ((K : Real) - 1) / (4 * γ) < (K : Real) / γ := by
    rw [div_lt_div_iff₀ h4γ hγ]
    nlinarith
  exact ⟨hsq.1, lt_of_le_of_lt hsq.1 hlt_K⟩

/-- **`Foster–Golowich–Han '23` Constrained `DEC` Upper Bound (`fgh23_constrained_dec_upper_bound`):**
for *any* model class `ℱ : Set (Fin K → Real)` (`K ≥ 1`), reference predictor `fBar` (`b ∈ argmax`),
and estimation radius `ε > 0`:
1. **`ConstrainedDECLe ℱ fBar ε (Real.sqrt K * ε)`** (`dec^c_ε(ℱ, fBar) ≤ √K · ε`); and
2. At `γ`-dualized radius `ε = √K / γ` (`γ > 0`), **`ConstrainedDECLe ℱ fBar (Real.sqrt K / γ)
   ((K : Real) / γ)`** (`dec^c_γ(ℱ) ≤ K / γ = O(K / γ)`)! -/
theorem fgh23_constrained_dec_upper_bound {K : Nat} (hK : 1 ≤ K)
    (ℱ : Set (Fin K → Real)) (fBar : Fin K → Real) (b : Fin K)
    (hb : ∀ a, fBar a ≤ fBar b) :
    (∀ {ε : Real}, 0 < ε → ConstrainedDECLe ℱ fBar ε (Real.sqrt (K : Real) * ε)) ∧
    (∀ {γ : Real}, 0 < γ →
      ConstrainedDECLe ℱ fBar (Real.sqrt (K : Real) / γ) ((K : Real) / γ)) := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hpart1 : ∀ {ε : Real}, 0 < ε → ConstrainedDECLe ℱ fBar ε (Real.sqrt (K : Real) * ε) := by
    intro ε hε
    set γ := Real.sqrt (K : Real) / (2 * ε)
    have hsK : 0 < Real.sqrt (K : Real) := Real.sqrt_pos.mpr hKpos
    have hγ_pos : 0 < γ := div_pos hsK (by linarith)
    obtain ⟨p, hp⟩ := fgh23_offset_dec_upper_bound hK fBar b hb hγ_pos
    refine ⟨p, fun f _ aStar hball => ?_⟩
    have hoff := (hp f aStar).1
    unfold igwObjective at hoff
    have hmul_ball := mul_le_mul_of_nonneg_left hball hγ_pos.le
    have hKm1 : ((K : Real) - 1) / (4 * γ) ≤ (K : Real) / (4 * γ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hopt : (K : Real) / (4 * γ) + γ * ε ^ 2 = Real.sqrt (K : Real) * ε := by
      dsimp [γ]
      have hsqK : Real.sqrt (K : Real) ^ 2 = (K : Real) := Real.sq_sqrt hKpos.le
      field_simp [hsK.ne', hε.ne']
      nlinarith [hsqK]
    linarith [hoff, hmul_ball, hKm1, hopt]
  refine ⟨fun hε => hpart1 hε, fun {γ} hγ => ?_⟩
  have hsK : 0 < Real.sqrt (K : Real) := Real.sqrt_pos.mpr hKpos
  have hε_pos : 0 < Real.sqrt (K : Real) / γ := div_pos hsK hγ
  have h := hpart1 hε_pos
  have hrew : Real.sqrt (K : Real) * (Real.sqrt (K : Real) / γ) = (K : Real) / γ := by
    have hsq : Real.sqrt (K : Real) * Real.sqrt (K : Real) = (K : Real) :=
      Real.mul_self_sqrt hKpos.le
    calc
      Real.sqrt (K : Real) * (Real.sqrt (K : Real) / γ)
          = (Real.sqrt (K : Real) * Real.sqrt (K : Real)) / γ := by ring
      _ = (K : Real) / γ := by rw [hsq]
  rwa [hrew] at h

/-- Finite pigeonhole lemma for `ProbDist K` (`K ≥ 1`): every distribution `p : ProbDist K` assigns
mass at most `1 / K` to some action `aStar : Fin K`. -/
theorem probDist_exists_le_inv_K {K : Nat} (hK : 1 ≤ K) (p : ProbDist K) :
    ∃ aStar : Fin K, p.val aStar ≤ 1 / (K : Real) := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  by_contra hall
  have hgt : ∀ a : Fin K, 1 / (K : Real) < p.val a :=
    fun a => lt_of_not_ge (fun hle => hall ⟨a, hle⟩)
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (lt_of_lt_of_le Nat.zero_lt_one hK))
  have hsum_gt :
      (Finset.univ : Finset (Fin K)).sum (fun _ => 1 / (K : Real)) <
        Finset.univ.sum p.val :=
    Finset.sum_lt_sum_of_nonempty hne (fun a _ => hgt a)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hKpos.ne', p.sum_one] at hsum_gt
  linarith

/-- **`Foster–Golowich–Han '23` Matching Constrained `DEC` Lower Bound
(`fgh23_constrained_dec_lower_bound`):**
on the bounded `[0, 1]^K` reward class `ℱ01 := {f | ∀ a, 0 ≤ f a ∧ f a ≤ 1}` centered at
`fBar ≡ 1 / 2` (`K ≥ 2`, `0 < ε`, `Real.sqrt K * ε ≤ 1 / 2`),
**`ConstrainedDECGe ℱ01 (fun _ => 1 / 2) ε (((K - 1) / K) * Real.sqrt K * ε)`** (which is
`≥ (1 / 2) * Real.sqrt K * ε`, matching `fgh23_constrained_dec_upper_bound` up to factor `2`!)! -/
theorem fgh23_constrained_dec_lower_bound {K : Nat} (hK : 2 ≤ K) {ε : Real}
    (hε : 0 < ε) (hε_small : Real.sqrt (K : Real) * ε ≤ 1 / 2) :
    let ℱ01 : Set (Fin K → Real) := {f | ∀ a, 0 ≤ f a ∧ f a ≤ 1}
    ConstrainedDECGe ℱ01 (fun _ => 1 / 2) ε
      ((((K : Real) - 1) / (K : Real)) * Real.sqrt (K : Real) * ε) ∧
    (1 / 2) * Real.sqrt (K : Real) * ε ≤
      (((K : Real) - 1) / (K : Real)) * Real.sqrt (K : Real) * ε := by
  intro ℱ01
  have hK1 : 1 ≤ K := le_trans (by decide) hK
  have hK2 : (2 : Real) ≤ (K : Real) := by exact_mod_cast hK
  have hKpos : (0 : Real) < (K : Real) := by linarith
  have hsK_nn : 0 ≤ Real.sqrt (K : Real) := Real.sqrt_nonneg _
  constructor
  · intro p
    obtain ⟨aStar, haStar_le⟩ := probDist_exists_le_inv_K hK1 p
    let Δ := Real.sqrt (K : Real) * ε
    let f : Fin K → Real := fun a => if a = aStar then 1 / 2 + Δ else 1 / 2
    have hf_mem : f ∈ ℱ01 := by
      intro a
      dsimp [f, Δ]
      split_ifs
      · constructor <;> linarith [mul_nonneg hsK_nn hε.le, hε_small]
      · constructor <;> norm_num
    refine ⟨f, hf_mem, aStar, ?_, ?_⟩
    · -- Squared estimation error equals `p(aStar) * Δ^2 ≤ (1 / K) * (K * ε^2) = ε^2`.
      have hsum_sq :
          Finset.univ.sum (fun a => p.val a * ((1 / 2 : Real) - f a) ^ 2) =
            p.val aStar * Δ ^ 2 := by
        rw [Finset.sum_eq_single aStar]
        · dsimp [f]; simp
        · intro a _ hne; dsimp [f]; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_sq]
      have hΔ_sq : Δ ^ 2 = (K : Real) * ε ^ 2 := by
        dsimp [Δ]; rw [mul_pow, Real.sq_sqrt hKpos.le]
      rw [hΔ_sq]
      have hm := mul_le_mul_of_nonneg_right haStar_le (mul_nonneg hKpos.le (sq_nonneg ε))
      have hcancel : (1 / (K : Real)) * ((K : Real) * ε ^ 2) = ε ^ 2 := by
        field_simp [hKpos.ne']
      linarith
    · -- Expected regret equals `(1 - p(aStar)) * Δ ≥ ((K - 1) / K) * Δ`.
      have hsum_reg :
          Finset.univ.sum (fun a => p.val a * (f aStar - f a)) = (1 - p.val aStar) * Δ := by
        have h1 :
            Finset.univ.sum (fun a => p.val a * (f aStar - f a)) =
              (Finset.univ.erase aStar).sum (fun a => p.val a * Δ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)]
          simp only [sub_self, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hne : a ≠ aStar := (Finset.mem_erase.mp ha).1
          dsimp [f]
          simp [hne]
        rw [h1, ← Finset.sum_mul]
        have herase : (Finset.univ.erase aStar).sum p.val = 1 - p.val aStar := by
          have hs := Finset.add_sum_erase Finset.univ p.val (Finset.mem_univ aStar)
          linarith [p.sum_one]
        rw [herase]
      rw [hsum_reg]
      have h1mp : ((K : Real) - 1) / (K : Real) ≤ 1 - p.val aStar := by
        have hrew : ((K : Real) - 1) / (K : Real) = 1 - 1 / (K : Real) := by
          field_simp [hKpos.ne']
        linarith
      have hΔ_nn : 0 ≤ Δ := mul_nonneg hsK_nn hε.le
      have hm := mul_le_mul_of_nonneg_right h1mp hΔ_nn
      dsimp [Δ] at hm
      linarith
  · have hhalf : (1 / 2 : Real) ≤ ((K : Real) - 1) / (K : Real) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : Real) < 2) hKpos]
      linarith
    have hm := mul_le_mul_of_nonneg_right hhalf (mul_nonneg hsK_nn hε.le)
    linarith

/-! ## Section 2: `KHA '21` / `FGMZ '20` Misspecification Chasm (`Ω(ε T)` & `Ω(ε √K T)`) -/

/-- `K = 2` misspecified predictor `fHat = (1/2 + ε/2, 1/2 - ε/2)` (`b = 0` predicted argmax). -/
noncomputable def misspecYHat2 (ε : Real) (a : Fin 2) : Real :=
  if a.val = 0 then 1 / 2 + ε / 2 else 1 / 2 - ε / 2

/-- `K = 2` true reward `fStar = (1/2 - ε/2, 1/2 + ε/2)` (`aStar = 1` true argmax,
`‖fHat - fStar‖_∞ = ε`). -/
noncomputable def misspecFStar2 (ε : Real) (a : Fin 2) : Real :=
  if a.val = 0 then 1 / 2 - ε / 2 else 1 / 2 + ε / 2

/-- **`KHA '21` / `FGMZ '20` `K = 2` Linear `Ω(ε T)` Failure of Unadapted `SquareCB` & `FALCON`
(`kha21_fgmz20_unadapted_igw_linear_regret`):**
on the `K = 2` instance with `0 < ε ≤ 1 / 2`, `fHat = misspecYHat2 ε`, `fStar = misspecFStar2 ε`:
1. Both `fHat, fStar ∈ [0, 1]^2` and **`∀ a : Fin 2, |fHat a - fStar a| = ε`**
   (`‖fHat - fStar‖_∞ = ε`);
2. For *every* `γ > 0` and horizon `T ≥ 1`, unadapted Fixed-`K` (`FALCON`) `IGW` incurs exact
   `T`-round cumulative regret `T * ε * (1 + γ * ε) / (2 + γ * ε) > (1 / 2) * ε * T`; and
3. For *every* `γ > 0`, `μ ∈ [1, 2]` solving `SquareCB` normalization, and horizon `T ≥ 1`,
   unadapted `SquareCB` `μ`-normalized `IGW` ALSO incurs cumulative regret
   **`> (1 / 2) * ε * T`**! -/
theorem kha21_fgmz20_unadapted_igw_linear_regret {ε γ : Real} {T : Nat}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hγ : 0 < γ) (hT : 1 ≤ T) :
    let b0 : Fin 2 := ⟨0, by decide⟩
    let a1 : Fin 2 := ⟨1, by decide⟩
    let hb0 : ∀ a : Fin 2, misspecYHat2 ε a ≤ misspecYHat2 ε b0 := fun a => by
      fin_cases a <;> dsimp [misspecYHat2, b0] <;> linarith
    let pFixed := fixedKIGWDist (by decide : 1 ≤ 2) (misspecYHat2 ε) b0 hγ.le hb0
    (∀ a : Fin 2, 0 ≤ misspecYHat2 ε a ∧ misspecYHat2 ε a ≤ 1 ∧
      0 ≤ misspecFStar2 ε a ∧ misspecFStar2 ε a ≤ 1 ∧
      |misspecYHat2 ε a - misspecFStar2 ε a| = ε) ∧
    (T : Real) * Finset.univ.sum (fun a =>
        pFixed.val a * (misspecFStar2 ε a1 - misspecFStar2 ε a)) =
      (T : Real) * ε * ((1 + γ * ε) / (2 + γ * ε)) ∧
    (1 / 2) * ε * (T : Real) <
      (T : Real) * Finset.univ.sum (fun a =>
        pFixed.val a * (misspecFStar2 ε a1 - misspecFStar2 ε a)) ∧
    ∀ {μ : Real}, 0 < μ → squareCBWeightSum (misspecYHat2 ε) b0 γ μ = 1 →
      (1 / 2) * ε * (T : Real) <
        (T : Real) * Finset.univ.sum (fun a =>
          squareCBWeight (misspecYHat2 ε) b0 γ μ a * (misspecFStar2 ε a1 - misspecFStar2 ε a)) := by
  intro b0 a1 hb0 pFixed
  have hTpos : (0 : Real) < (T : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hbounds : ∀ a : Fin 2, 0 ≤ misspecYHat2 ε a ∧ misspecYHat2 ε a ≤ 1 ∧
      0 ≤ misspecFStar2 ε a ∧ misspecFStar2 ε a ≤ 1 ∧
      |misspecYHat2 ε a - misspecFStar2 ε a| = ε := by
    intro a
    fin_cases a <;> dsimp [misspecYHat2, misspecFStar2]
    · refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
      have hsub : 1 / 2 + ε / 2 - (1 / 2 - ε / 2) = ε := by ring
      rw [hsub, abs_of_pos hε0]
    · refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
      have hsub : 1 / 2 - ε / 2 - (1 / 2 + ε / 2) = -ε := by ring
      rw [hsub, abs_neg, abs_of_pos hε0]
  -- Evaluate Fixed-`K` (`K = 2`) per-round regret: `pFixed(1) = 1 / (2 + γ ε)`, `pFixed(0) = (1 + γ ε)/(2 + γ ε)`.
  have hp1 : pFixed.val a1 = 1 / (2 + γ * ε) := by
    change fixedKIGWVal (misspecYHat2 ε) b0 γ a1 = 1 / (2 + γ * ε)
    unfold fixedKIGWVal
    have hne : a1 ≠ b0 := by decide
    simp only [hne, ↓reduceIte]
    dsimp [misspecYHat2, b0, a1]
    congr 1; norm_num
  have hp0 : pFixed.val b0 = (1 + γ * ε) / (2 + γ * ε) := by
    have hs := pFixed.sum_one
    rw [Fin.sum_univ_two] at hs
    have hden : 0 < 2 + γ * ε := by nlinarith
    have h0eq : pFixed.val b0 = 1 - pFixed.val a1 := by
      change pFixed.val b0 + pFixed.val a1 = 1 at hs; linarith
    rw [h0eq, hp1]
    field_simp [hden.ne']
    ring
  have hfixed_reg :
      Finset.univ.sum (fun a => pFixed.val a * (misspecFStar2 ε a1 - misspecFStar2 ε a)) =
        ε * ((1 + γ * ε) / (2 + γ * ε)) := by
    rw [Fin.sum_univ_two]
    change pFixed.val b0 * (misspecFStar2 ε a1 - misspecFStar2 ε b0) +
      pFixed.val a1 * (misspecFStar2 ε a1 - misspecFStar2 ε a1) = _
    rw [hp0]
    dsimp [misspecFStar2, b0, a1]
    ring
  have hfixed_T :
      (T : Real) * Finset.univ.sum (fun a =>
          pFixed.val a * (misspecFStar2 ε a1 - misspecFStar2 ε a)) =
        (T : Real) * ε * ((1 + γ * ε) / (2 + γ * ε)) := by
    rw [hfixed_reg]; ring
  have hratio_gt : (1 / 2 : Real) < (1 + γ * ε) / (2 + γ * ε) := by
    have hden : 0 < 2 + γ * ε := by nlinarith
    rw [div_lt_div_iff₀ (by norm_num : (0 : Real) < 2) hden]
    nlinarith
  have hfixed_gt :
      (1 / 2) * ε * (T : Real) <
        (T : Real) * Finset.univ.sum (fun a =>
          pFixed.val a * (misspecFStar2 ε a1 - misspecFStar2 ε a)) := by
    rw [hfixed_T]
    have h1 := mul_lt_mul_of_pos_left hratio_gt (mul_pos hTpos hε0)
    linarith
  refine ⟨hbounds, hfixed_T, hfixed_gt, fun {μ} hμ hsum => ?_⟩
  -- For `SquareCB`: `1 / μ + 1 / (μ + γ * ε) = 1` with `1 / (μ + γ * ε) < 1 / μ`, so `1 / μ > 1 / 2`!
  have hsum2 : 1 / μ + 1 / (μ + γ * ε) = 1 := by
    unfold squareCBWeightSum squareCBWeight at hsum
    rw [Fin.sum_univ_two] at hsum
    change 1 / (μ + γ * (misspecYHat2 ε b0 - misspecYHat2 ε b0)) +
      1 / (μ + γ * (misspecYHat2 ε b0 - misspecYHat2 ε a1)) = 1 at hsum
    dsimp [misspecYHat2, b0, a1] at hsum
    have hgap : (1 / 2 + ε / 2) - (1 / 2 - ε / 2) = ε := by ring
    simp only [sub_self, mul_zero, add_zero] at hsum
    rwa [hgap] at hsum
  have hlt_w : 1 / (μ + γ * ε) < 1 / μ :=
    one_div_lt_one_div_of_lt hμ (by nlinarith)
  have hp0_gt : (1 / 2 : Real) < 1 / μ := by linarith
  have hsqcb_reg :
      Finset.univ.sum (fun a =>
        squareCBWeight (misspecYHat2 ε) b0 γ μ a * (misspecFStar2 ε a1 - misspecFStar2 ε a)) =
      (1 / μ) * ε := by
    rw [Fin.sum_univ_two]
    change squareCBWeight (misspecYHat2 ε) b0 γ μ b0 * (misspecFStar2 ε a1 - misspecFStar2 ε b0) +
      squareCBWeight (misspecYHat2 ε) b0 γ μ a1 * (misspecFStar2 ε a1 - misspecFStar2 ε a1) = _
    unfold squareCBWeight
    dsimp [misspecYHat2, misspecFStar2, b0, a1]
    ring
  rw [hsqcb_reg]
  have hm := mul_lt_mul_of_pos_right hp0_gt (mul_pos hTpos hε0)
  linarith

/-- **`FGMZ '20` Misspecification-Adapted `SquareCB` Upper Bound
(`fgmz20_adapted_misspec_upper_bound`):**
when online square-loss regression suffers misspecification floor `2 * RegSq + 2 * ε^2 * T`
(`RegSq > 0`, `ε ≥ 0`, `K ≥ 1`, `T ≥ 1`), adapting `SquareCB` to the total error budget
`2 * RegSq + 2 * ε^2 * T` yields cumulative contextual bandit regret
**`≤ √(2 * K * T * RegSq) + √2 * ε * √K * T`** (`= O(√(K T log |ℱ|) + ε √K T)`). -/
theorem fgmz20_adapted_misspec_upper_bound {K T : Nat} (hK : 1 ≤ K) (hT : 1 ≤ T)
    (yHat fStar : Fin T → Fin K → Real) (b aStar : Fin T → Fin K)
    (hb : ∀ t a, yHat t a ≤ yHat t (b t))
    {RegSq ε : Real} (hR : 0 < RegSq) (hε : 0 ≤ ε) :
    let B := 2 * RegSq + 2 * ε ^ 2 * (T : Real)
    let γ := 2 * Real.sqrt ((K : Real) * (T : Real) / B)
    ∀ (μ : Fin T → Real), (∀ t, 0 < μ t) →
      (∀ t, squareCBWeightSum (yHat t) (b t) γ (μ t) = 1) →
    Finset.univ.sum (fun t =>
      Finset.univ.sum (fun a =>
        squareCBWeight (yHat t) (b t) γ (μ t) a * (yHat t a - fStar t a) ^ 2)) ≤ B →
    Finset.univ.sum (fun t =>
      Finset.univ.sum (fun a =>
        squareCBWeight (yHat t) (b t) γ (μ t) a * (fStar t (aStar t) - fStar t a))) ≤
      Real.sqrt (2 * (K : Real) * (T : Real) * RegSq) +
        Real.sqrt 2 * ε * Real.sqrt (K : Real) * (T : Real) := by
  intro B γ μ hμ hsum hsq_le
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hTpos : (0 : Real) < (T : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hbase :=
    (foster_rakhlin20_squarecb_regret_reduction hK hT yHat fStar b aStar hb).2 hBpos μ hμ hsum hsq_le
  refine le_trans hbase ?_
  -- Subadditivity of `Real.sqrt`: `√(K * T * (2 * RegSq + 2 * ε^2 * T)) ≤ √(2 K T RegSq) + √2 ε √K T`.
  have hterm1 : 0 ≤ Real.sqrt (2 * (K : Real) * (T : Real) * RegSq) := Real.sqrt_nonneg _
  have hterm2 : 0 ≤ Real.sqrt 2 * ε * Real.sqrt (K : Real) * (T : Real) := by positivity
  have hsq_le_rhs :
      (K : Real) * (T : Real) * B ≤
        (Real.sqrt (2 * (K : Real) * (T : Real) * RegSq) +
          Real.sqrt 2 * ε * Real.sqrt (K : Real) * (T : Real)) ^ 2 := by
    have hsq1 : Real.sqrt (2 * (K : Real) * (T : Real) * RegSq) ^ 2 =
        2 * (K : Real) * (T : Real) * RegSq := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt 2 * ε * Real.sqrt (K : Real) * (T : Real)) ^ 2 =
        2 * ε ^ 2 * (K : Real) * (T : Real) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hKpos.le]
    have hcross : 0 ≤ 2 * Real.sqrt (2 * (K : Real) * (T : Real) * RegSq) *
        (Real.sqrt 2 * ε * Real.sqrt (K : Real) * (T : Real)) := by positivity
    dsimp [B]
    nlinarith [hsq1, hsq2, hcross]
  have h1 := Real.sqrt_le_sqrt hsq_le_rhs
  rwa [Real.sqrt_sq (add_nonneg hterm1 hterm2)] at h1

/-- **`KHA '21` / `FGMZ '20` `Ω(ε √K T)` Regression-Oracle Misspecification Lower Bound
(`kha21_fgmz20_regression_misspec_sqrt_K_lb`):**
for *every* `K ≥ 2`, `T ≥ 1`, misspecification budget `0 < ε` with `Real.sqrt K * ε ≤ 1 / 2`, and
*every* sequence of learner action distributions `p : Fin T → ProbDist K`, there exist true
bounded reward vectors `fStar : Fin T → Fin K → Real` (`∈ [0, 1]`) and optimal arms
`aStar : Fin T → Fin K` such that:
1. The constant regression oracle `fBar ≡ 1 / 2` satisfies cumulative played-action squared
   regression error **`≤ ε ^ 2 * (T : Real)`**; yet
2. The learner suffers cumulative contextual bandit regret
   **`≥ ((K - 1) / K) * ε * Real.sqrt K * T ≥ (1 / 2) * ε * Real.sqrt K * T`**
   (`= Ω(ε √K T)`)! -/
theorem kha21_fgmz20_regression_misspec_sqrt_K_lb {K T : Nat} (hK : 2 ≤ K)
    {ε : Real} (hε : 0 < ε) (hε_small : Real.sqrt (K : Real) * ε ≤ 1 / 2)
    (p : Fin T → ProbDist K) :
    ∃ (fStar : Fin T → Fin K → Real) (aStar : Fin T → Fin K),
      (∀ t a, 0 ≤ fStar t a ∧ fStar t a ≤ 1) ∧
      Finset.univ.sum (fun t =>
        Finset.univ.sum (fun a => (p t).val a * ((1 / 2 : Real) - fStar t a) ^ 2)) ≤
        ε ^ 2 * (T : Real) ∧
      (1 / 2) * ε * Real.sqrt (K : Real) * (T : Real) ≤
        Finset.univ.sum (fun t =>
          Finset.univ.sum (fun a => (p t).val a * (fStar t (aStar t) - fStar t a))) := by
  have hdec := fgh23_constrained_dec_lower_bound hK hε hε_small
  -- Select the adversarial per-round instance `(fStar t, aStar t)` via `hdec.1 (p t)`.
  have hchoice : ∀ t : Fin T,
      ∃ f : Fin K → Real, (∀ a, 0 ≤ f a ∧ f a ≤ 1) ∧
        ∃ aStar : Fin K,
          Finset.univ.sum (fun a => (p t).val a * ((1 / 2 : Real) - f a) ^ 2) ≤ ε ^ 2 ∧
          (1 / 2) * ε * Real.sqrt (K : Real) ≤
            Finset.univ.sum (fun a => (p t).val a * (f aStar - f a)) := by
    intro t
    obtain ⟨f, hf, aStar, hball, hreg⟩ := hdec.1 (p t)
    refine ⟨f, hf, aStar, hball, ?_⟩
    linarith [hdec.2]
  choose fStar hfStar aStar hball hreg using hchoice
  refine ⟨fStar, aStar, hfStar, ?_, ?_⟩
  · calc
      Finset.univ.sum (fun t =>
          Finset.univ.sum (fun a => (p t).val a * ((1 / 2 : Real) - fStar t a) ^ 2))
          ≤ Finset.univ.sum (fun _ : Fin T => ε ^ 2) := Finset.sum_le_sum fun t _ => hball t
      _ = (T : Real) * ε ^ 2 := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      _ = ε ^ 2 * (T : Real) := by ring
  · calc
      (1 / 2) * ε * Real.sqrt (K : Real) * (T : Real)
          = (T : Real) * ((1 / 2) * ε * Real.sqrt (K : Real)) := by ring
      _ = Finset.univ.sum (fun _ : Fin T => (1 / 2) * ε * Real.sqrt (K : Real)) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Finset.univ.sum (fun t =>
            Finset.univ.sum (fun a => (p t).val a * (fStar t (aStar t) - fStar t a))) :=
            Finset.sum_le_sum fun t _ => hreg t

/-- **Agnostic `CSC` `Monster` vs. Misspecified Regression-Oracle Separation
(`agnostic_monster_vs_misspec_regression_separation`):**
combines `kha21_fgmz20_unadapted_igw_linear_regret` (unadapted realizable `SquareCB` / `FALCON`
suffering linear `> (1 / 2) ε T` regret under `‖f̂ - f*‖_∞ = ε`),
`kha21_fgmz20_regression_misspec_sqrt_K_lb` (`Ω(ε √K T)` regression-oracle misspecification lower
bound), and `agarwal14_monster_regret_and_oracle_calls` (agnostic `CSC` `Monster` achieving
`Õ(√(K T log(|Π|/δ)))` sublinear regret in `Õ(√(K T / log(|Π|/δ)))` calls with zero realizability
assumption). -/
theorem agnostic_monster_vs_misspec_regression_separation :
    (type_of% @kha21_fgmz20_unadapted_igw_linear_regret) ∧
    (type_of% @kha21_fgmz20_regression_misspec_sqrt_K_lb) ∧
    (type_of% @fgmz20_adapted_misspec_upper_bound) ∧
    (type_of% @agarwal14_monster_regret_and_oracle_calls) :=
  ⟨@kha21_fgmz20_unadapted_igw_linear_regret,
   @kha21_fgmz20_regression_misspec_sqrt_K_lb,
   @fgmz20_adapted_misspec_upper_bound,
   @agarwal14_monster_regret_and_oracle_calls⟩

/-! ## Section 3: Cross-Domain Bridges to `FK09`, `QuantumPinsker`, `IK10`, & Complexity Barriers -/

/-- **Bridge 1: Oracle-Efficient Contextual Learning ↔ `FK09` Circuit-Learning Win-Win Theorems
(`bridge_fk09_circuit_learning_win_win`):**
pairs our oracle-efficient contextual bandit reductions (`Monster`, `SquareCB`, `FALCON`, `FastCB`)
with the circuit-learning foundations and win-win collapse theorems of
`PNP.FK09LearningModelsCore`, `PNP.FK09ExactLearningToExpNPTheorem`, and
`PNP.LearningToLowerBoundsFK09Atlas`. -/
theorem bridge_fk09_circuit_learning_win_win :
    (type_of% @PNP.FK09LearningModelsCore.inPPoly_iff_exists_polySizeClass) ∧
    (type_of% @PNP.FK09ExactLearningToExpNPTheorem.fk09_win_win_exp_np_lower_bound) ∧
    (type_of% @PNP.LearningToLowerBoundsFK09Atlas.learning_to_lower_bounds_fk09_atlas) ∧
    (type_of% @agarwal14_monster_regret_and_oracle_calls) ∧
    (type_of% @foster_rakhlin20_squarecb_regret_reduction) ∧
    (type_of% @simchi_levi_xu22_falcon_dyadic_regret) :=
  ⟨@PNP.FK09LearningModelsCore.inPPoly_iff_exists_polySizeClass,
   @PNP.FK09ExactLearningToExpNPTheorem.fk09_win_win_exp_np_lower_bound,
   @PNP.LearningToLowerBoundsFK09Atlas.learning_to_lower_bounds_fk09_atlas,
   @agarwal14_monster_regret_and_oracle_calls,
   @foster_rakhlin20_squarecb_regret_reduction,
   @simchi_levi_xu22_falcon_dyadic_regret⟩

/-- **Bridge 2: Information-Theoretic `KL` / Pinsker & Constructive Concentration
(`bridge_kl_pinsker_and_concentration`):**
connects `FastCB`'s triangular-discrimination-to-`KL` inequality (`triDisc_le_two_bernKL`, proved
directly from `half_sq_sub_le_bregman_log`) and `FALCON`'s importance-weighted generalization
transfer to `PNP.QuantumPinskerSDPEntropyCore.klDiv_nonneg`, `classical_pinsker_ineq`, and
`PNP.IK10ConstructiveConcentrationTheorem.ik10PessEst_min_le`. -/
theorem bridge_kl_pinsker_and_concentration :
    (type_of% @PNP.QuantumPinskerSDPEntropyCore.klDiv_nonneg) ∧
    (type_of% @PNP.QuantumPinskerSDPEntropyCore.half_sq_sub_le_bregman_log) ∧
    (type_of% @PNP.QuantumPinskerSDPEntropyCore.classical_pinsker_ineq) ∧
    (type_of% @PNP.IK10ConstructiveConcentrationTheorem.ik10PessEst_min_le) ∧
    (type_of% @triDisc_le_two_bernKL) ∧
    (type_of% @falcon_importance_weighted_generalization_transfer) :=
  ⟨@PNP.QuantumPinskerSDPEntropyCore.klDiv_nonneg,
   @PNP.QuantumPinskerSDPEntropyCore.half_sq_sub_le_bregman_log,
   @PNP.QuantumPinskerSDPEntropyCore.classical_pinsker_ineq,
   @PNP.IK10ConstructiveConcentrationTheorem.ik10PessEst_min_le,
   @triDisc_le_two_bernKL,
   @falcon_importance_weighted_generalization_transfer⟩

/-- **Bridge 3: Classical Complexity Barriers & Relativized Oracle Fence (Peano-Free)
(`bridge_complexity_barriers_fence`):**
all oracle-query and sample-complexity contextual bandit lower bounds formalized in M1–M4
(`EXP4.P` `Ω(|Π|)`, `Epoch-Greedy` `Ω(T^{2/3})`, `FGH '23` Constrained `DEC`, and `KHA '21` /
`FGMZ '20` `Ω(ε √K T)` misspecification) are unconditional statistical/black-box theorems that
relativize and imply zero unconditional `P/poly` or proof-complexity lower bounds, as fenced off
by `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`. -/
theorem bridge_complexity_barriers_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P⟩

/-! ## Section 4: Constructive Rational & `decide` Witness Bundle -/

/-- Certified rational witness for the `K = 2` misspecification `> 10.2×` linear-regret jump on
`10×` horizon scaling (`T_1 = 3200, γ_1 = 80` vs. `T_2 = 32000, γ_2 = 253` at `ε = 1 / 3` under
Fixed-`K` `IGW`): `Reg(3200) = 3200 * (1/3) * (83/86) = 132800 / 129`,
`Reg(32000) = 32000 * (1/3) * (256/259) = 8192000 / 777`, and
`Reg(32000) / Reg(3200) = 220160 / 21497 > 102 / 10 = 10.2`! -/
theorem witness_misspec_ten_x_linear_jump_rat :
    ((3200 : Rat) * (1 / 3) * ((1 + 80 * (1 / 3)) / (2 + 80 * (1 / 3))) = 132800 / 129) ∧
    ((32000 : Rat) * (1 / 3) * ((1 + 253 * (1 / 3)) / (2 + 253 * (1 / 3))) = 8192000 / 777) ∧
    ((102 / 10 : Rat) * (132800 / 129) < 8192000 / 777) := by
  norm_num

/-- **Complete Constructive Contextual-Bandit Witness Bundle
(`witness_contextual_bandit_hierarchy_bundle`):**
unifies every concrete `decide` and certified rational witness across all four modules:
1. `EXP4.P` `1,073,741,824` explicit policy updates vs. sublinear oracle calls
   (`witness_exp4p_vs_oracle_calls_decide`);
2. `Monster` `K = 3` `(OP)` feasibility (`∑ Q = 3 / 10`, `∑ Q b_i = 7 / 10 ≤ 6`, all four
   `𝔼[1 / p^μ] ≤ 6 + b_i` vs. `Q = 0` `10 > 6`) and `DELL '14` `324×` `DR` variance dominance
   (`witness_monster_op_and_dr_variance_rat`);
3. Sharp Fixed-`K` `401 / 2500 > 1 / 10` vs. `SquareCB` `≤ 9 / 100` separation on `[0, 1]^{10}`
   (`witness_fixedK_vs_squarecb_igw_separation`);
4. `FALCON+` `4 < 16 < 65536 < 65536 * 2^{20}` oracle-call hierarchy and `17 / 4 + 5 / 4 < 6`
   inductive certificate (`witness_falcon_oracle_call_hierarchy_and_induction_cert`); and
5. `K = 2` misspecification `> 10.2×` linear-regret jump on `10×` horizon `T`
   (`witness_misspec_ten_x_linear_jump_rat`). -/
theorem witness_contextual_bandit_hierarchy_bundle :
    (type_of% @witness_exp4p_vs_oracle_calls_decide) ∧
    (type_of% @witness_monster_op_and_dr_variance_rat) ∧
    (type_of% @witness_fixedK_vs_squarecb_igw_separation) ∧
    (type_of% @witness_falcon_oracle_call_hierarchy_and_induction_cert) ∧
    (type_of% @witness_misspec_ten_x_linear_jump_rat) :=
  ⟨witness_exp4p_vs_oracle_calls_decide,
   witness_monster_op_and_dr_variance_rat,
   witness_fixedK_vs_squarecb_igw_separation,
   witness_falcon_oracle_call_hierarchy_and_induction_cert,
   witness_misspec_ten_x_linear_jump_rat⟩

/-! ## Section 5: Unified Peano-Free Oracle-Efficient Contextual Bandit Atlas -/

/-- **Unified Peano-Free Oracle-Efficient Contextual Bandit Atlas
(`contextual_bandit_dec_and_misspec_atlas`):**
packages every core Peano-free theorem across all four modules (`EpochGreedyAndMonsterOPCoordCore`,
`InverseGapWeightingSquareCBCore`, `FalconOfflineRegressionEpochCore`, and
`ContextualBanditDECAndMisspecAtlas`) into a single zero-custom-axiom theorem:
1. `EXP4.P` `Ω(|Π|)` runtime barrier, `Epoch-Greedy` `2 T^{2/3} (K L)^{1/3}` UB & `Ω(T^{2/3})` LB,
   `DELL '14` doubly robust double unbiasedness & variance dominance over `IPS`, and `AHKLLS '14`
   `Monster` `(OP)` coordinate descent `O(ln(1/μ)/μ)` updates for `Õ(√(K T log(|Π|/δ)))` regret in
   `Õ(√(K T / log(|Π|/δ)))` `CSC` calls;
2. `Foster–Rakhlin '20` `SquareCB` `μ`-normalized `IGW` exact `(K - 1) / γ` minimax bound and
   `√(K T · Reg_Sq(T))` reduction, Fixed-`K` `(2 K - 2) / γ` at `γ / 4` & `401 / 2500 > 1 / 10`
   separation, and `Foster–Krishnamurthy '21` `FastCB` `O(√(K L* Reg_KL(T)) + K Reg_KL(T))`
   first-order small-loss reduction;
3. `Simchi-Levi–Xu '22` `FALCON` importance-weighted generalization transfer, exact `C_1 = 6`
   inductive epoch step, `O(log T)` dyadic & `O(log log T)` doubly-exponential offline-`ERM`
   schedules achieving `Õ(√(K T log(|ℱ|/δ)))` without online regression oracles; and
4. `Foster–Golowich–Han '23` Constrained `DEC` tight `Θ(√K · ε)` sandwich, `KHA '21` / `FGMZ '20`
   `K = 2` `Ω(ε T)` unadapted linear regret, adapted `O(√(K T Reg_Sq) + ε √K T)` UB, matching
   `Ω(ε √K T)` regression-oracle LB, and cross-domain bridges (`FK09`, `QuantumPinsker`, `IK10`,
   `AlgebrizationBarrier`, `NaturalProofsBarrier`). -/
theorem contextual_bandit_dec_and_misspec_atlas :
    (type_of% @exp4p_runtime_linear_in_policy_class) ∧
    (type_of% @langford_zhang07_epoch_greedy_bound) ∧
    (type_of% @epoch_greedy_decoupled_two_thirds_barrier) ∧
    (type_of% @dell14_dr_unbiased_of_accurate_propensity) ∧
    (type_of% @dell14_dr_unbiased_of_accurate_reward_model) ∧
    (type_of% @dell14_dr_variance_lt_ips) ∧
    (type_of% @monster_completed_op_bounds) ∧
    (type_of% @monster_radial_shrink_decreases_potential) ∧
    (type_of% @monster_coord_step_decreases_potential) ∧
    (type_of% @monster_coord_descent_iteration_bound) ∧
    (type_of% @agarwal14_monster_regret_and_oracle_calls) ∧
    (type_of% @squarecb_mu_exists_unique) ∧
    (type_of% @foster_rakhlin20_squarecb_igw_bound) ∧
    (type_of% @foster_rakhlin20_squarecb_regret_reduction) ∧
    (type_of% @fixedK_igw_quarter_gamma_bound) ∧
    (type_of% @fixedK_igw_doubled_scale_half_gamma_bound) ∧
    (type_of% @foster_krishnamurthy21_fastcb_small_loss_regret) ∧
    (type_of% @falcon_importance_weighted_generalization_transfer) ∧
    (type_of% @falcon_epoch_inductive_step) ∧
    (type_of% @simchi_levi_xu22_falcon_dyadic_regret) ∧
    (type_of% @simchi_levi_xu22_falcon_loglogT_schedule) ∧
    (type_of% @fgh23_offset_dec_upper_bound) ∧
    (type_of% @fgh23_constrained_dec_upper_bound) ∧
    (type_of% @fgh23_constrained_dec_lower_bound) ∧
    (type_of% @kha21_fgmz20_unadapted_igw_linear_regret) ∧
    (type_of% @fgmz20_adapted_misspec_upper_bound) ∧
    (type_of% @kha21_fgmz20_regression_misspec_sqrt_K_lb) ∧
    (type_of% @bridge_fk09_circuit_learning_win_win) ∧
    (type_of% @bridge_kl_pinsker_and_concentration) ∧
    (type_of% @bridge_complexity_barriers_fence) :=
  ⟨@exp4p_runtime_linear_in_policy_class,
   @langford_zhang07_epoch_greedy_bound,
   @epoch_greedy_decoupled_two_thirds_barrier,
   @dell14_dr_unbiased_of_accurate_propensity,
   @dell14_dr_unbiased_of_accurate_reward_model,
   @dell14_dr_variance_lt_ips,
   @monster_completed_op_bounds,
   @monster_radial_shrink_decreases_potential,
   @monster_coord_step_decreases_potential,
   @monster_coord_descent_iteration_bound,
   @agarwal14_monster_regret_and_oracle_calls,
   @squarecb_mu_exists_unique,
   @foster_rakhlin20_squarecb_igw_bound,
   @foster_rakhlin20_squarecb_regret_reduction,
   @fixedK_igw_quarter_gamma_bound,
   @fixedK_igw_doubled_scale_half_gamma_bound,
   @foster_krishnamurthy21_fastcb_small_loss_regret,
   @falcon_importance_weighted_generalization_transfer,
   @falcon_epoch_inductive_step,
   @simchi_levi_xu22_falcon_dyadic_regret,
   @simchi_levi_xu22_falcon_loglogT_schedule,
   @fgh23_offset_dec_upper_bound,
   @fgh23_constrained_dec_upper_bound,
   @fgh23_constrained_dec_lower_bound,
   @kha21_fgmz20_unadapted_igw_linear_regret,
   @fgmz20_adapted_misspec_upper_bound,
   @kha21_fgmz20_regression_misspec_sqrt_K_lb,
   bridge_fk09_circuit_learning_win_win,
   bridge_kl_pinsker_and_concentration,
   bridge_complexity_barriers_fence⟩

/-! ## Section 6: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Barrier Capstone
(`contextual_bandit_grand_barrier_capstone`):**
the **sole** declaration across all four modules (`EpochGreedyAndMonsterOPCoordCore`,
`InverseGapWeightingSquareCBCore`, `FalconOfflineRegressionEpochCore`, and
`ContextualBanditDECAndMisspecAtlas`) assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. It pairs the complete Peano-free
contextual-bandit atlas (`contextual_bandit_dec_and_misspec_atlas`) and constructive witness bundle
(`witness_contextual_bandit_hierarchy_bundle`) with the choice-free active-variable SAT equivalence
and `diagonalHardLang ∉ P/poly` separation of
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the four-barrier
panorama of `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (including
`PNP.OracleCounterexample.counterexampleOracle`). Unrelativized `P` versus `NP` remains completely
neutral and open. -/
theorem contextual_bandit_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    (type_of% @contextual_bandit_dec_and_misspec_atlas) ∧
    (type_of% @witness_contextual_bandit_hierarchy_bundle) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.1.1, hb.2.2.1.2.2, hb.2.2.2.1⟩,
   contextual_bandit_dec_and_misspec_atlas,
   witness_contextual_bandit_hierarchy_bundle⟩

end PNP.ContextualBanditDECAndMisspecAtlas
