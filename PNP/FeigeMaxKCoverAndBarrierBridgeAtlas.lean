/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MeasuredContinuousGreedyMatroidCore
import PNP.RandomizedSwapRoundingChernoffCore
import PNP.ContentionResolutionSubmodularCore
import PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore
import PNP.DughmiVondrakSubmodularTruthfulLB
import PNP.ALGVMatroidBasisMLSI
import PNP.Raz92SubmodularBarrierTheorem
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Feige '98 `(1 - 1/e + ε)` Max-`k`-Cover Hardness & Submodular–CRS Barrier Bridge Atlas

This module establishes the **`Feige '98` `(1 - 1/e + ε)` Max-`k`-Cover
`NP`-inapproximability reduction** atop `PCP` / Label Cover and `k`-prover hypercube partition
systems, and bridges non-monotone submodular optimization, randomized swap rounding, contention
resolution schemes, and submodular welfare (`Vondrák '08`, `FNS '11`, `BFNS '14`, `LSV '10`,
`CVZ '10`, `CVZ '14`) directly into the repository's hardness and complexity-barrier modules.

## Formal Literature Credits & Scope

- **U. Feige** (*J. ACM* 45(4):634–652, 1998, `doi:10.1145/285055.285059`): optimal
  `(1 - 1/e + ε)` `NP`-hardness of approximating Set Cover (`ln n`) and Max-`k`-Cover
  (`1 - 1/e`) via `k`-prover hypercube partition systems and `BipartiteProjInstance` games.
- **Related Lean 4 formalizations:** `https://github.com/cslib-community/cslib-frontier`
  (`ContinuousGreedy.lean`, `DoubleGreedy.lean`, `PipageRounding.lean`, `KnapsackGreedy.lean`,
  `Query/Submodular/LowerBound.lean`) and `https://github.com/google-deepmind/formal-papers`
  (`ContinuousGreedy.lean`, `FeigeThreshold.lean`). `FeigeThreshold.lean` derives the same
  `(1 - 1/e + ε)` threshold as a corollary of the Dinur–Steurer Set Cover gap reduction by
  residual rounding; this module instead goes through a partition-system gadget and a
  projection-game interface. `https://github.com/facebookresearch/atlas-lean`
  (`WantedExt/Complexity/NPComplete/MaximumCoverageWanted.lean`) asks for `NP` membership of the
  Maximum Coverage decision problem and a polynomial-time many-one reduction from `SAT`; those
  statements are not proved here.

## Main Components

1. **Max-`k`-Cover, `k`-Prover Hypercube Partition Systems & Jensen Threshold (`Section 1`):**
   - Defines `MaxKCoverInst`, coverage counts `covCount`, `covFrac`, `FeigeKProverPartSystem`, and
     its exact hypercube instantiation `feigeHypercubePartSystem` (`δ_part = 0`), with exact uncovered
     counts and rational coverage ratios at `k = 2, 3, 4` strictly exceeding `1 - Real.exp (-1)`.
   - Proves the elementary finite-sum Jensen inequality `jensen_exp_neg_sum` via
     `Real.add_one_le_exp`, the explicit `(1 - 1/e + ε)` threshold bound
     `feige_threshold_epsilon_bound`, and constructive parameter existence `feige_param_exists`.
2. **Feige '98 Max-`k`-Cover `NP`-Inapproximability Reduction (`Section 2`):**
   - Constructs `feigeMaxKCover G P` directly from `BipartiteProjInstance` and
     `FeigeKProverPartSystem`, proving perfect `100%` completeness (`feigeMaxKCover_complete`),
     `(1 - 1/e + ε)` agreement soundness (`feigeMaxKCover_sound`), and conditional `P ≠ NP`
     hardness (`feige98_max_k_cover_np_hard`) from the interface `FeigeProjGameReduction`.
3. **Cross-Module Submodular, CRS, Welfare, & Complexity-Barrier Bridge Atlas (`Section 3`):**
   - Bridges `MeasuredContinuousGreedyMatroidCore`, `RandomizedSwapRoundingChernoffCore`,
     `ContentionResolutionSubmodularCore`, and Feige '98 into
     `Moshkovitz15PGCAndDinurSteurerSetCoverCore`, `DughmiVondrakSubmodularTruthfulLB`,
     `ALGVMatroidBasisMLSI`, `Raz92SubmodularBarrierTheorem`, `NaturalProofsBarrier`,
     `AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`
     (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly in the
     final capstone `feige98_crs_grand_barrier_peano_capstone`).

**Scope boundary.** The gadget reduction (completeness and soundness of `feigeMaxKCover`) is proved
outright. The `PCP` and parallel-repetition side is not constructed: `feige98_max_k_cover_np_hard`
takes an instance of the interface `FeigeProjGameReduction` as a hypothesis, and this module does
not prove that interface inhabited. The `Section 3` theorems are conjunctions of statements proved
here and in the imported modules.
-/

namespace PNP.FeigeMaxKCoverAndBarrierBridgeAtlas

open scoped BigOperators
open PNP.BrandenHuhLorentzianCore (FinMatroid)
open PNP.MeasuredContinuousGreedyMatroidCore
  (IsNonnegFn IsSubmodFn IsNonnegSubmod multilinearExt DownClosedPolytope MeasuredCGTrajectory
   fns11_measured_greedy_one_div_exp bfns14_discrete_subsampling_one_div_exp u22Matroid u22SetFn
   u22_base_polytope_opt_zero u22_standard_cg_zero_vs_measured_half u22NegFn
   neg_f_breaks_one_div_exp_witness lsv10_nonmonotone_k_matroid_approx
   lsv10_monotone_vs_nonmonotone_gap)
open PNP.RandomizedSwapRoundingChernoffCore
  (BasisDist swapRoundBases cvz10_swap_rounding_submod_expectation u24CovFn u24SwapDist
   u24_swap_rounding_witness cvz10_joint_matroid_knapsack_chernoff)
open PNP.ContentionResolutionSubmodularCore
  (InMatroidPolytope matroidPolytope u13Matroid CRScheme IsMonotoneCRS
   IsBCContentionResolutionScheme cvz14_matroid_monotone_crs_exists u13UniformCRS
   u13UniformCRS_witness cvz14_k_matroid_exp_approx VondrakCGTrajectory
   vondrak08_monotone_cg_one_sub_inv_exp vondrak08_submodular_welfare_approx)
open PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore
  (SetCoverInst BipartiteProjInstance SubUnivPartSystem hypercubePartSystem gadgetSet
   moshkovitz_gadget_uncovered_fraction one_sub_inv_pow_ge_exp SetCoverCodec
   PolyTimeSetCoverGapDecider moshkovitzSetCover moshkovitz_dinur_steurer_set_cover_np_hard)

/-! ## Section 1: Max-`k`-Cover, `k`-Prover Partition Systems, & Feige `(1 - 1/e + ε)` Bounds -/

section FeigeHypercubeAndThreshold

/-- A Maximum `K`-Coverage (`Max-k-Cover`) instance shares the identical ground universe and set
family representation as `SetCoverInst`. -/
abbrev MaxKCoverInst := SetCoverInst

/-- Number of ground elements in `Fin I.numElems` covered by the selected set indices `C`. -/
def MaxKCoverInst.covCount (I : MaxKCoverInst) (C : List (Fin I.sets.length)) : ℕ :=
  (Finset.univ.filter fun e : Fin I.numElems => ∃ idx ∈ C, e ∈ I.sets[idx.1]).card

/-- Number of ground elements in `Fin I.numElems` left uncovered by `C`. -/
def MaxKCoverInst.uncovCount (I : MaxKCoverInst) (C : List (Fin I.sets.length)) : ℕ :=
  (Finset.univ.filter fun e : Fin I.numElems => ∀ idx ∈ C, e ∉ I.sets[idx.1]).card

/-- Complement partition identity `covCount I C + uncovCount I C = I.numElems`. -/
theorem MaxKCoverInst.covCount_add_uncovCount (I : MaxKCoverInst)
    (C : List (Fin I.sets.length)) :
    I.covCount C + I.uncovCount C = I.numElems := by
  unfold MaxKCoverInst.covCount MaxKCoverInst.uncovCount
  have hcomp :
      (Finset.univ.filter fun e : Fin I.numElems => ∀ idx ∈ C, e ∉ I.sets[idx.1]) =
      Finset.univ \ (Finset.univ.filter fun e : Fin I.numElems => ∃ idx ∈ C, e ∈ I.sets[idx.1]) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  rw [hcomp]
  have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin I.numElems))
    (Finset.univ.filter fun e : Fin I.numElems => ∃ idx ∈ C, e ∈ I.sets[idx.1])
  simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Covered fraction `covCount I C / I.numElems` in `ℝ`. -/
noncomputable def MaxKCoverInst.covFrac (I : MaxKCoverInst)
    (C : List (Fin I.sets.length)) : ℝ :=
  (I.covCount C : ℝ) / (I.numElems : ℝ)

/-- Existence of a `K`-set family `C` (`C.length ≤ K`) achieving `covCount I C ≥ target`. -/
def MaxKCoverInst.HasCovGe (I : MaxKCoverInst) (K : ℕ) (target : ℝ) : Prop :=
  ∃ C : List (Fin I.sets.length), C.length ≤ K ∧ target ≤ (I.covCount C : ℝ)

/-- Quantitative `k`-prover partition system `FeigeKProverPartSystem R d M` extending
`SubUnivPartSystem R d M` with the explicit `(1 - δ_part) · M · (1 - 1/d)^|S|` uncovered lower bound
needed for Feige `'98`'s `(1 - 1/e + ε)` coverage soundness. -/
structure FeigeKProverPartSystem (R d M : ℕ) extends SubUnivPartSystem R d M where
  -- Partition-system bias parameter `δ_part ∈ [0, 1)`.
  deltaPart : ℝ
  -- Nonnegativity of `deltaPart`.
  hdelta0 : 0 ≤ deltaPart
  -- Strict upper bound `deltaPart < 1`.
  hdelta1 : deltaPart < 1
  -- Quantitative uncovered-count lower bound `(1 - deltaPart) * M * (1 - 1/d)^|S| ≤ |uncov(S)|`.
  uncovered_frac_lb : ∀ (S : Finset (Fin R × Fin d)),
    (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁.2 = p₂.2) →
    (1 - deltaPart) * (M : ℝ) * (1 - 1 / (d : ℝ)) ^ S.card ≤
      ((Finset.univ.filter fun x : Fin M => ∀ p ∈ S, x ∉ part p.1 p.2).card : ℝ)

/-- Explicit hypercube `k`-prover partition system `feigeHypercubePartSystem R d` (`M = d^R`,
`δ_part = 0`), instantiating `FeigeKProverPartSystem R d (d ^ R)` directly from
`hypercubePartSystem` and `moshkovitz_gadget_uncovered_fraction`. -/
noncomputable def feigeHypercubePartSystem (R d : ℕ) (hR : 1 ≤ R) (hd : 2 ≤ d) :
    FeigeKProverPartSystem R d (d ^ R) :=
  { toSubUnivPartSystem := hypercubePartSystem R d hR hd
    deltaPart := 0
    hdelta0 := le_rfl
    hdelta1 := zero_lt_one
    uncovered_frac_lb := by
      intro S huniq
      let eqU : (Fin R → Fin d) ≃ Fin (d ^ R) :=
        (Fintype.equivFin (Fin R → Fin d)).trans (finCongr (by simp))
      let chosen : Fin R → Finset (Fin d) := fun β => (S.filter fun p => p.1 = β).image Prod.snd
      have hch1 : ∀ β, (chosen β).card ≤ 1 := by
        intro β
        refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hi₁
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hi₂
        have hp1f := Finset.mem_filter.mp hp₁
        have hp2f := Finset.mem_filter.mp hp₂
        exact huniq p₁ hp1f.1 p₂ hp2f.1 (hp1f.2.trans hp2f.2.symm)
      have hsum_card : (∑ β : Fin R, (chosen β).card) = S.card := by
        have hpart : S.card = ∑ β : Fin R, (S.filter fun p => p.1 = β).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp
          · intro β₁ _ β₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
        rw [hpart]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.card_image_of_injOn]
        intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
      have hpart_eq : (hypercubePartSystem R d hR hd).part =
          fun β i => (gadgetSet β i).image eqU := rfl
      have hbij :
          (Finset.univ.filter fun x : Fin (d ^ R) =>
            ∀ p ∈ S, x ∉ (hypercubePartSystem R d hR hd).part p.1 p.2).card =
          (Finset.univ.filter fun y : Fin R → Fin d => ∀ β : Fin R, y β ∉ chosen β).card := by
        rw [hpart_eq]
        refine Finset.card_bij (fun x _ => eqU.symm x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, fun β hmem => ?_⟩
          obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
          have hpf := Finset.mem_filter.mp hp
          apply hx.2 p hpf.1
          refine Finset.mem_image.mpr ⟨eqU.symm x, ?_, eqU.apply_symm_apply x⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpf.2]; exact hp_eq.symm⟩
        · intro x₁ _ x₂ _ heq; exact eqU.symm.injective heq
        · intro y hy
          rw [Finset.mem_filter] at hy
          refine ⟨eqU y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp him => ?_⟩,
            eqU.symm_apply_apply y⟩
          obtain ⟨y', hy', hy'eq⟩ := Finset.mem_image.mp him
          have hyy' : y' = y := eqU.injective hy'eq
          subst hyy'
          have hval := (Finset.mem_filter.mp hy').2
          apply hy.2 p.1
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, hval.symm⟩
      have hfrac := moshkovitz_gadget_uncovered_fraction (by omega : 1 ≤ d) chosen hch1
      rw [hsum_card, ← hbij] at hfrac
      have hfracR : (((Finset.univ.filter fun x : Fin (d ^ R) =>
          ∀ p ∈ S, x ∉ (hypercubePartSystem R d hR hd).part p.1 p.2).card : ℝ) /
          ((d ^ R : ℕ) : ℝ)) = (1 - 1 / (d : ℝ)) ^ S.card := by
        have := congrArg (Rat.cast (K := ℝ)) hfrac
        simpa using this
      have hden_pos : (0 : ℝ) < ((d ^ R : ℕ) : ℝ) := by positivity
      have heq : ((Finset.univ.filter fun x : Fin (d ^ R) =>
          ∀ p ∈ S, x ∉ (hypercubePartSystem R d hR hd).part p.1 p.2).card : ℝ) =
          ((d ^ R : ℕ) : ℝ) * (1 - 1 / (d : ℝ)) ^ S.card := by
        rw [← hfracR, mul_div_cancel₀ _ hden_pos.ne']
      rw [sub_zero, one_mul, heq] }

/-- Exact uncovered counts on the diagonal hypercube gadget: choosing the value `0` in each of the
`k` coordinates of `Fin k → Fin k` leaves exactly `(k - 1)^k` of the `k^k` points uncovered, that
is `1` of `4`, `8` of `27`, and `81` of `256` for `k = 2, 3, 4`. -/
theorem feige_hypercube_uncovered_counts :
    (Finset.univ.filter fun x : Fin 2 → Fin 2 => ∀ i : Fin 2, x i ∉ ({0} : Finset (Fin 2))).card = 1 ∧
    (Finset.univ.filter fun x : Fin 3 → Fin 3 => ∀ i : Fin 3, x i ∉ ({0} : Finset (Fin 3))).card = 8 ∧
    (Finset.univ.filter fun x : Fin 4 → Fin 4 => ∀ i : Fin 4, x i ∉ ({0} : Finset (Fin 4))).card = 81 := by
  have h2 := PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.moshkovitz_gadget_uncovered_exact 2 2
    (fun _ => ({0} : Finset (Fin 2)))
  have h3 := PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.moshkovitz_gadget_uncovered_exact 3 3
    (fun _ => ({0} : Finset (Fin 3)))
  have h4 := PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.moshkovitz_gadget_uncovered_exact 4 4
    (fun _ => ({0} : Finset (Fin 4)))
  exact ⟨h2.trans (by simp), h3.trans (by simp), h4.trans (by simp)⟩

/-- Concrete rational and real threshold separation at `k = 2, 3, 4`:
`1 - Real.exp (-1) < 175/256 < 19/27 < 3/4`, matching exact `1 - (1 - 1/k)^k` coverage ratios. -/
theorem feige_hypercube_witnesses_rat :
    (1 - (1 - (1 : ℚ) / 2) ^ 2 = 3 / 4) ∧
    (1 - (1 - (1 : ℚ) / 3) ^ 3 = 19 / 27) ∧
    (1 - (1 - (1 : ℚ) / 4) ^ 4 = 175 / 256) ∧
    1 - Real.exp (-1) < 175 / 256 ∧
    (175 : ℝ) / 256 < 19 / 27 ∧
    (19 : ℝ) / 27 < 3 / 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  have hexp_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv_gt : (100 : ℝ) / 272 < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by norm_num) hexp_pos]
    linarith
  linarith

/-- Elementary finite-sum Jensen inequality for `t ↦ Real.exp (-t)` derived directly from
`Real.add_one_le_exp` without external convexity machinery: for any nonempty `B : Finset α` and
`z : α → ℝ` with average `μ = (∑ b ∈ B, z b) / B.card`,
`B.card * Real.exp (-μ) ≤ ∑ b ∈ B, Real.exp (-z b)`. -/
theorem jensen_exp_neg_sum {α : Type*} (B : Finset α) (hB : B.Nonempty) (z : α → ℝ) :
    let μ : ℝ := (∑ b ∈ B, z b) / (B.card : ℝ)
    (B.card : ℝ) * Real.exp (-μ) ≤ ∑ b ∈ B, Real.exp (-z b) := by
  intro μ
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have hpoint : ∀ b ∈ B, Real.exp (-μ) * (1 + (μ - z b)) ≤ Real.exp (-z b) := by
    intro b _
    have hex := Real.add_one_le_exp (μ - z b)
    have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + (μ - z b) ≤ Real.exp (μ - z b))
      (Real.exp_pos (-μ)).le
    have heq : Real.exp (-μ) * Real.exp (μ - z b) = Real.exp (-z b) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have hsum : ∑ b ∈ B, Real.exp (-μ) * (1 + (μ - z b)) ≤ ∑ b ∈ B, Real.exp (-z b) :=
    Finset.sum_le_sum hpoint
  have hlhs : ∑ b ∈ B, Real.exp (-μ) * (1 + (μ - z b)) = (B.card : ℝ) * Real.exp (-μ) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hμ : (B.card : ℝ) * μ = ∑ b ∈ B, z b := by
      dsimp [μ]
      rw [mul_div_cancel₀ _ hBpos.ne']
    rw [hμ]
    ring
  linarith

/-- Elementary algebraic threshold bound for Feige `'98`:
if `0 ≤ δ < 1`, `0 ≤ η < 1`, `2 ≤ d`, and
`δ + η + ((d : ℝ) / ((1 - η) * ((d : ℝ) - 1)) - 1) ≤ ε`, then
`1 - (1 - δ) * (1 - η) * Real.exp (-(d / ((1 - η) * (d - 1)))) ≤ 1 - Real.exp (-1) + ε`. -/
theorem feige_threshold_epsilon_bound {δ η ε : ℝ} {d : ℕ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) (hd : 2 ≤ d)
    (hgap : δ + η + ((d : ℝ) / ((1 - η) * ((d : ℝ) - 1)) - 1) ≤ ε) :
    1 - (1 - δ) * (1 - η) * Real.exp (-((d : ℝ) / ((1 - η) * ((d : ℝ) - 1)))) ≤
      1 - Real.exp (-1) + ε := by
  let γ : ℝ := (d : ℝ) / ((1 - η) * ((d : ℝ) - 1)) - 1
  have h1δ_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
  have h1η_nn : 0 ≤ 1 - η := sub_nonneg.mpr hη1.le
  have hprod12_nn : 0 ≤ (1 - δ) * (1 - η) := mul_nonneg h1δ_nn h1η_nn
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hexp_nn : 0 ≤ (1 - δ) * (1 - η) *
        Real.exp (-((d : ℝ) / ((1 - η) * ((d : ℝ) - 1)))) :=
      mul_nonneg hprod12_nn (Real.exp_pos _).le
    have he1 : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    linarith
  · have hγ_nn : 0 ≤ γ := by
      dsimp [γ]
      have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hden_pos : 0 < (1 - η) * ((d : ℝ) - 1) := mul_pos (sub_pos.mpr hη1) hd1
      rw [sub_nonneg, le_div_iff₀ hden_pos]
      have h1 : (1 - η) * ((d : ℝ) - 1) ≤ (d : ℝ) - 1 :=
        mul_le_of_le_one_left hd1.le (sub_le_self 1 hη0)
      linarith
    have hγ_le1 : γ ≤ 1 := by linarith
    have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_le1
    have hγ_exp : 1 - γ ≤ Real.exp (-γ) := by
      have h := Real.add_one_le_exp (-γ)
      linarith
    have hexp_split : Real.exp (-((d : ℝ) / ((1 - η) * ((d : ℝ) - 1)))) =
        Real.exp (-1) * Real.exp (-γ) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [γ]; ring
    have hprod12 : 1 - (δ + η) ≤ (1 - δ) * (1 - η) := by nlinarith [mul_nonneg hδ0 hη0]
    have ha : (1 - (δ + η)) * (1 - γ) ≤ (1 - δ) * (1 - η) * (1 - γ) :=
      mul_le_mul_of_nonneg_right hprod12 h1γ_nn
    have hb : 1 - (δ + η + γ) ≤ (1 - (δ + η)) * (1 - γ) := by
      have hnn : 0 ≤ (δ + η) * γ := mul_nonneg (add_nonneg hδ0 hη0) hγ_nn
      linarith
    have h1_eps : 1 - ε ≤ (1 - δ) * (1 - η) * (1 - γ) := by linarith
    have hprod_ge : (1 - δ) * (1 - η) * (1 - γ) ≤
        (1 - δ) * (1 - η) * Real.exp (-γ) :=
      mul_le_mul_of_nonneg_left hγ_exp hprod12_nn
    have hmul_e : Real.exp (-1) * (1 - ε) ≤
        (1 - δ) * (1 - η) * Real.exp (-((d : ℝ) / ((1 - η) * ((d : ℝ) - 1)))) := by
      rw [hexp_split]
      have h1 := mul_le_mul_of_nonneg_left (le_trans h1_eps hprod_ge) (Real.exp_pos (-1)).le
      linarith
    have hexp1_le : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    have hε_pos : 0 ≤ ε := by linarith
    have hrem : Real.exp (-1) * ε ≤ ε := mul_le_of_le_one_left hε_pos hexp1_le
    linarith

/-- Constructive parameter selection for every `ε > 0`: there exist `η ∈ [0, 1)` and `d ≥ 2`
satisfying `0 + η + (d / ((1 - η) * (d - 1)) - 1) ≤ ε`. -/
theorem feige_param_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (d : ℕ), 0 ≤ η ∧ η < 1 ∧ 2 ≤ d ∧
      (0 : ℝ) + η + ((d : ℝ) / ((1 - η) * ((d : ℝ) - 1)) - 1) ≤ ε := by
  let η : ℝ := min (1 / 4) (ε / 4)
  have hη0 : 0 ≤ η := le_min (by norm_num) (by linarith)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : η ≤ ε / 4 := min_le_right _ _
  have hη1 : η < 1 := by linarith
  have h1η_ge : (3 / 4 : ℝ) ≤ 1 - η := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  let d : ℕ := m + 2
  have hd : 2 ≤ d := by omega
  have hd1_ge : (4 / ε : ℝ) < (d : ℝ) - 1 := by
    have hcast : (d : ℝ) - 1 = (m : ℝ) + 1 := by dsimp [d]; push_cast; ring
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := lt_trans (by positivity) hd1_ge
  have hden_pos : 0 < (1 - η) * ((d : ℝ) - 1) := mul_pos (sub_pos.mpr hη1) hd1_pos
  have hterm1 : η / (1 - η) ≤ ε / 3 := by
    rw [div_le_iff₀ (sub_pos.mpr hη1)]
    have hmul : (ε / 3) * (3 / 4 : ℝ) ≤ (ε / 3) * (1 - η) :=
      mul_le_mul_of_nonneg_left h1η_ge (by linarith)
    linarith
  have hterm2 : 1 / ((1 - η) * ((d : ℝ) - 1)) ≤ ε / 3 := by
    rw [div_le_iff₀ hden_pos]
    have h1 : (3 / 4 : ℝ) * (4 / ε) ≤ (1 - η) * ((d : ℝ) - 1) := by
      have hA : (3 / 4 : ℝ) * (4 / ε) ≤ (3 / 4 : ℝ) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hd1_ge.le (by norm_num)
      have hB : (3 / 4 : ℝ) * ((d : ℝ) - 1) ≤ (1 - η) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right h1η_ge hd1_pos.le
      exact le_trans hA hB
    have hcalc : (3 / 4 : ℝ) * (4 / ε) = 3 / ε := by field_simp
    rw [hcalc] at h1
    have hmul : (ε / 3) * (3 / ε) ≤ (ε / 3) * ((1 - η) * ((d : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hcalc2 : (ε / 3) * (3 / ε) = 1 := by field_simp
    linarith
  have hid : (d : ℝ) / ((1 - η) * ((d : ℝ) - 1)) - 1 =
      η / (1 - η) + 1 / ((1 - η) * ((d : ℝ) - 1)) := by
    have hne1 : 1 - η ≠ 0 := (sub_pos.mpr hη1).ne'
    have hne2 : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
    field_simp [hne1, hne2]
    ring
  refine ⟨η, d, hη0, hη1, hd, ?_⟩
  rw [zero_add, hid]
  linarith

end FeigeHypercubeAndThreshold

/-! ## Section 2: Feige '98 `(1 - 1/e + ε)` Max-`k`-Cover `NP`-Inapproximability -/

section FeigeMaxKCoverHardness

private def feigeCoverSet (G : BipartiteProjInstance) {M : ℕ}
    (P : FeigeKProverPartSystem G.alphaB G.degB M)
    (idx : Fin (G.numA * G.alphaA)) : Finset (Fin (G.numB * M)) :=
  let p := finProdFinEquiv.symm idx
  let u : Fin G.numA := p.1
  let α : Fin G.alphaA := p.2
  Finset.univ.filter fun e : Fin (G.numB * M) =>
    let q := finProdFinEquiv.symm e
    let b : Fin G.numB := q.1
    let x : Fin M := q.2
    ∃ i : Fin G.degB, G.nbrsB b i = u ∧ x ∈ P.part (G.proj b i α) i

/-- Construct the Feige `'98` Max-`K`-Cover instance `feigeMaxKCover G P` over universe
`Fin (G.numB * M)` (`numElems = G.numB * M`, `G.numA * G.alphaA` sets, target `K = G.numA`). -/
noncomputable def feigeMaxKCover (G : BipartiteProjInstance) {M : ℕ}
    (P : FeigeKProverPartSystem G.alphaB G.degB M) : MaxKCoverInst where
  numElems := G.numB * M
  sets := (List.finRange (G.numA * G.alphaA)).map (feigeCoverSet G P)

private lemma feigeMaxKCover_sets_length (G : BipartiteProjInstance) {M : ℕ}
    (P : FeigeKProverPartSystem G.alphaB G.degB M) :
    (feigeMaxKCover G P).sets.length = G.numA * G.alphaA := by
  dsimp only [feigeMaxKCover]
  rw [List.length_map, List.length_finRange]

private lemma mem_feigeMaxKCover_getElem (G : BipartiteProjInstance) {M : ℕ}
    (P : FeigeKProverPartSystem G.alphaB G.degB M) (idx : ℕ) (hidx : idx < G.numA * G.alphaA)
    (e : Fin (feigeMaxKCover G P).numElems) :
    e ∈ (feigeMaxKCover G P).sets[idx]'(by rw [feigeMaxKCover_sets_length]; exact hidx) ↔
      let q := finProdFinEquiv.symm (⟨e.1, e.2⟩ : Fin (G.numB * M))
      let p := finProdFinEquiv.symm ⟨idx, hidx⟩
      ∃ i : Fin G.degB, G.nbrsB q.1 i = p.1 ∧ q.2 ∈ P.part (G.proj q.1 i p.2) i := by
  let e' : Fin (G.numB * M) := ⟨e.1, e.2⟩
  let L := (List.finRange (G.numA * G.alphaA)).map (feigeCoverSet G P)
  have hL : L.length = G.numA * G.alphaA := by simp [L]
  change e' ∈ L[idx]'(hL ▸ hidx) ↔ _
  simp only [L, List.getElem_map, List.getElem_finRange]
  simp only [feigeCoverSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private lemma feige_sum_biregular_nbrs_ub (G : BipartiteProjInstance)
    (goodB : Finset (Fin G.numB)) (lcard : Fin G.numA → ℕ) :
    ∑ b ∈ goodB, ∑ i : Fin G.degB, lcard (G.nbrsB b i) ≤
      G.degA * ∑ u : Fin G.numA, lcard u := by
  have hsub : ∑ b ∈ goodB, ∑ i : Fin G.degB, lcard (G.nbrsB b i) ≤
      ∑ b : Fin G.numB, ∑ i : Fin G.degB, lcard (G.nbrsB b i) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ goodB)
  have hprod : (∑ b : Fin G.numB, ∑ i : Fin G.degB, lcard (G.nbrsB b i)) =
      ∑ bi : Fin G.numB × Fin G.degB, lcard (G.nbrsB bi.1 bi.2) :=
    (Fintype.sum_prod_type (fun bi : Fin G.numB × Fin G.degB => lcard (G.nbrsB bi.1 bi.2))).symm
  have hfib : (∑ bi : Fin G.numB × Fin G.degB, lcard (G.nbrsB bi.1 bi.2)) =
      ∑ u : Fin G.numA, ∑ bi ∈ Finset.univ.filter (fun bi : Fin G.numB × Fin G.degB =>
        G.nbrsB bi.1 bi.2 = u), lcard (G.nbrsB bi.1 bi.2) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)
      (fun bi : Fin G.numB × Fin G.degB => lcard (G.nbrsB bi.1 bi.2))).symm
  have hreg : (∑ u : Fin G.numA, ∑ bi ∈ Finset.univ.filter (fun bi : Fin G.numB × Fin G.degB =>
        G.nbrsB bi.1 bi.2 = u), lcard (G.nbrsB bi.1 bi.2)) =
      G.degA * ∑ u : Fin G.numA, lcard u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcon : (∑ bi ∈ Finset.univ.filter (fun bi : Fin G.numB × Fin G.degB =>
          G.nbrsB bi.1 bi.2 = u), lcard (G.nbrsB bi.1 bi.2)) =
        ∑ _bi ∈ Finset.univ.filter (fun bi : Fin G.numB × Fin G.degB =>
          G.nbrsB bi.1 bi.2 = u), lcard u := by
      refine Finset.sum_congr rfl fun bi hbi => ?_
      rw [(Finset.mem_filter.mp hbi).2]
    rw [hcon, Finset.sum_const, G.hdegA u, smul_eq_mul]
  exact hsub.trans (le_of_eq (hprod.trans (hfib.trans hreg)))

/-- **Feige `'98` Completeness (`feigeMaxKCover_complete`):**
If `G` is satisfiable (`G.IsSatisfiable`), then picking one set per left vertex (`K = G.numA` sets)
covers **100%** of the universe (`covCount = I.numElems`, i.e., `HasCovGe G.numA I.numElems`). -/
theorem feigeMaxKCover_complete (G : BipartiteProjInstance) {M : ℕ}
    (P : FeigeKProverPartSystem G.alphaB G.degB M) (hsat : G.IsSatisfiable) :
    (feigeMaxKCover G P).HasCovGe G.numA ((feigeMaxKCover G P).numElems : ℝ) := by
  obtain ⟨f, g, hfg⟩ := hsat
  have hlen : (feigeMaxKCover G P).sets.length = G.numA * G.alphaA :=
    feigeMaxKCover_sets_length G P
  let mkIdx (u : Fin G.numA) : Fin (feigeMaxKCover G P).sets.length :=
    ⟨(finProdFinEquiv (u, f u)).1, hlen.symm ▸ (finProdFinEquiv (u, f u)).2⟩
  let chosen : List (Fin (feigeMaxKCover G P).sets.length) :=
    (List.finRange G.numA).map mkIdx
  have hcov : ∀ e : Fin (feigeMaxKCover G P).numElems,
      ∃ idx ∈ chosen, e ∈ (feigeMaxKCover G P).sets[idx.1] := by
    intro e
    let e' : Fin (G.numB * M) := ⟨e.1, e.2⟩
    let q := finProdFinEquiv.symm e'
    let b : Fin G.numB := q.1
    let x : Fin M := q.2
    obtain ⟨i', hi'⟩ := P.covers_all (g b) x
    let u : Fin G.numA := G.nbrsB b i'
    refine ⟨mkIdx u, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩, ?_⟩
    rw [mem_feigeMaxKCover_getElem G P (mkIdx u).1 (finProdFinEquiv (u, f u)).2 e]
    have heq_p : finProdFinEquiv.symm ⟨(mkIdx u).1, (finProdFinEquiv (u, f u)).2⟩ = (u, f u) :=
      Equiv.symm_apply_apply finProdFinEquiv (u, f u)
    rw [heq_p]
    refine ⟨i', rfl, ?_⟩
    change x ∈ P.part (G.proj b i' (f (G.nbrsB b i'))) i'
    rw [hfg b i']
    exact hi'
  have hfilt : (Finset.univ.filter fun e : Fin (feigeMaxKCover G P).numElems =>
      ∃ idx ∈ chosen, e ∈ (feigeMaxKCover G P).sets[idx.1]) = Finset.univ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hcov e
  refine ⟨chosen, by simp [chosen], ?_⟩
  unfold MaxKCoverInst.covCount
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- **Feige `'98` Quantitative Agreement Soundness (`feigeMaxKCover_sound`):**
If `G` has `(listBound, η)`-agreement soundness (`1 ≤ listBound`, `0 ≤ η < 1`), then **every**
`K`-set choice `C` (`C.length ≤ G.numA`) covers at most
`(1 - (1 - P.deltaPart) * (1 - η) * exp(-G.degB / ((1 - η) * (G.degB - 1)))) * I.numElems`
elements. Combining with `feige_threshold_epsilon_bound` gives `≤ (1 - exp(-1) + ε) * I.numElems`. -/
theorem feigeMaxKCover_sound (G : BipartiteProjInstance) {M : ℕ}
    (P : FeigeKProverPartSystem G.alphaB G.degB M) {listBound : ℕ} (hlist : 1 ≤ listBound)
    {η : ℝ} (_hη0 : 0 ≤ η) (hη : η < 1) (hsound : G.HasAgreementSoundness listBound η)
    {C : List (Fin (feigeMaxKCover G P).sets.length)}
    (hC_len : C.length ≤ G.numA) :
    ((feigeMaxKCover G P).covCount C : ℝ) ≤
      (1 - (1 - P.deltaPart) * (1 - η) *
        Real.exp (-((G.degB : ℝ) / ((1 - η) * ((G.degB : ℝ) - 1))))) *
        ((feigeMaxKCover G P).numElems : ℝ) := by
  have hlen : (feigeMaxKCover G P).sets.length = G.numA * G.alphaA :=
    feigeMaxKCover_sets_length G P
  let decodeIdx (idx : Fin (feigeMaxKCover G P).sets.length) : Fin G.numA × Fin G.alphaA :=
    finProdFinEquiv.symm ⟨idx.1, hlen ▸ idx.2⟩
  let L : Fin G.numA → Finset (Fin G.alphaA) := fun u =>
    Finset.univ.filter fun α => ∃ idx ∈ C, decodeIdx idx = (u, α)
  have hL_sum : (∑ u : Fin G.numA, (L u).card) ≤ C.length := by
    let pairs : Finset (Fin G.numA × Fin G.alphaA) := C.toFinset.image decodeIdx
    have hcards : (∑ u : Fin G.numA, (L u).card) = pairs.card := by
      let emb (u : Fin G.numA) : Fin G.alphaA ↪ Fin G.numA × Fin G.alphaA :=
        ⟨fun α => (u, α), fun α₁ α₂ h => (Prod.mk.inj h).2⟩
      have hpart : pairs = Finset.univ.biUnion fun u : Fin G.numA => (L u).map (emb u) := by
        ext p
        rcases p with ⟨u, α⟩
        simp only [pairs, L, emb, Finset.mem_image, List.mem_toFinset, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨idx, hidxC, hdec⟩; exact ⟨u, α, ⟨idx, hidxC, hdec⟩, rfl⟩
        · rintro ⟨u', α', ⟨idx, hidxC, hdec⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨idx, hidxC, hdec⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => (Finset.card_map (emb u)).symm
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨u, α⟩ h1 h2
        simp only [emb, Finset.mem_map] at h1 h2
        obtain ⟨_, _, h1eq⟩ := h1
        obtain ⟨_, _, h2eq⟩ := h2
        exact hne ((Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm)
    rw [hcards]
    exact Finset.card_image_le.trans (List.toFinset_card_le C)
  have hC_list : C.length ≤ listBound * G.numA :=
    hC_len.trans (by simpa [one_mul] using Nat.mul_le_mul_right G.numA hlist)
  have hagree := hsound L (hL_sum.trans hC_list)
  let badB : Finset (Fin G.numB) :=
    Finset.univ.filter fun b =>
      ∃ i₁ i₂ : Fin G.degB, i₁ ≠ i₂ ∧
        ∃ a₁ ∈ L (G.nbrsB b i₁), ∃ a₂ ∈ L (G.nbrsB b i₂),
          G.proj b i₁ a₁ = G.proj b i₂ a₂
  let goodB : Finset (Fin G.numB) := Finset.univ \ badB
  have hgood_card : (1 - η) * (G.numB : ℝ) ≤ (goodB.card : ℝ) := by
    have hsplit : goodB.card + badB.card = G.numB := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin G.numB)) badB
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hcast : (goodB.card : ℝ) + (badB.card : ℝ) = (G.numB : ℝ) := by exact_mod_cast hsplit
    linarith
  have hgood_ne : goodB.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hgood_card
    have hB_pos : (0 : ℝ) < (G.numB : ℝ) := by exact_mod_cast G.hB
    have hprod_pos : 0 < (1 - η) * (G.numB : ℝ) := mul_pos (by linarith) hB_pos
    linarith
  let S_b (b : Fin G.numB) : Finset (Fin G.alphaB × Fin G.degB) :=
    (Finset.univ : Finset (Fin G.degB)).biUnion fun i =>
      (L (G.nbrsB b i)).image fun a => (G.proj b i a, i)
  let uncovPart (b : Fin G.numB) : Finset (Fin M) :=
    Finset.univ.filter fun x : Fin M => ∀ p ∈ S_b b, x ∉ P.part p.1 p.2
  have hgood_uncov : ∀ b ∈ goodB,
      (1 - P.deltaPart) * (M : ℝ) * (1 - 1 / (G.degB : ℝ)) ^ (S_b b).card ≤
        ((uncovPart b).card : ℝ) := by
    intro b hb
    have hb_not_bad : b ∉ badB := (Finset.mem_sdiff.mp hb).2
    have huniq : ∀ p₁ ∈ S_b b, ∀ p₂ ∈ S_b b, p₁.1 = p₂.1 → p₁.2 = p₂.2 := by
      intro p₁ hp₁ p₂ hp₂ heq1
      simp only [S_b, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp₁ hp₂
      obtain ⟨i₁, a₁, ha₁, rfl⟩ := hp₁
      obtain ⟨i₂, a₂, ha₂, rfl⟩ := hp₂
      by_contra hne
      apply hb_not_bad
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, i₁, i₂, hne, a₁, ha₁, a₂, ha₂, heq1⟩
    exact P.uncovered_frac_lb (S_b b) huniq
  have huncov_le : ∑ b ∈ goodB, (uncovPart b).card ≤ (feigeMaxKCover G P).uncovCount C := by
    let blk (b : Fin G.numB) : Finset (Fin (feigeMaxKCover G P).numElems) :=
      (uncovPart b).image fun x =>
        let e' := finProdFinEquiv (b, x)
        ⟨e'.1, e'.2⟩
    let uncovUnion : Finset (Fin (feigeMaxKCover G P).numElems) := goodB.biUnion blk
    have hcard_eq : uncovUnion.card = ∑ b ∈ goodB, (uncovPart b).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ => Finset.card_image_of_injective _ fun x₁ x₂ hx => ?_
        have hx' : finProdFinEquiv (b, x₁) = finProdFinEquiv (b, x₂) :=
          Fin.ext (congrArg Fin.val hx)
        exact (Prod.mk.inj (finProdFinEquiv.injective hx')).2
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨x₂, _, hx⟩
        have hx' : finProdFinEquiv (b₂, x₂) = finProdFinEquiv (b₁, x₁) :=
          Fin.ext (congrArg Fin.val hx)
        exact hne (Prod.mk.inj (finProdFinEquiv.injective hx')).1.symm
    have hsub : uncovUnion ⊆
        Finset.univ.filter fun e : Fin (feigeMaxKCover G P).numElems =>
          ∀ idx ∈ C, e ∉ (feigeMaxKCover G P).sets[idx.1] := by
      intro e he
      rw [Finset.mem_biUnion] at he
      rcases he with ⟨b, _, he_blk⟩
      rcases Finset.mem_image.mp he_blk with ⟨x, hx_unc, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun idx hidxC he_mem => ?_⟩
      have hidx_lt : idx.1 < G.numA * G.alphaA := hlen ▸ idx.2
      rw [mem_feigeMaxKCover_getElem G P idx.1 hidx_lt _] at he_mem
      have hq : finProdFinEquiv.symm
          (⟨(finProdFinEquiv (b, x)).1, (finProdFinEquiv (b, x)).2⟩ : Fin (G.numB * M)) =
          (b, x) := finProdFinEquiv.symm_apply_apply (b, x)
      rw [hq] at he_mem
      rcases he_mem with ⟨i, hi_nbr, hi_part⟩
      let p := decodeIdx idx
      have hp_mem : p.2 ∈ L p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx, hidxC, rfl⟩
      have hpeq : p = finProdFinEquiv.symm ⟨idx.1, hidx_lt⟩ := rfl
      rw [← hpeq] at hi_nbr hi_part
      have hSb_mem : (G.proj b i p.2, i) ∈ S_b b := by
        simp only [S_b, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨i, p.2, hi_nbr ▸ hp_mem, rfl⟩
      exact (Finset.mem_filter.mp hx_unc).2 (G.proj b i p.2, i) hSb_mem hi_part
    rw [← hcard_eq]
    exact Finset.card_le_card hsub
  have h1delta_nn : 0 ≤ 1 - P.deltaPart := sub_nonneg.mpr P.hdelta1.le
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hpoint_exp : ∀ b ∈ goodB,
      (1 - P.deltaPart) * (M : ℝ) * Real.exp (-(((S_b b).card : ℝ) / ((G.degB : ℝ) - 1))) ≤
        ((uncovPart b).card : ℝ) := by
    intro b hb
    have h1 := one_sub_inv_pow_ge_exp (k := G.degB) (r := (S_b b).card) G.hdeg
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h1delta_nn hM_nn)
    exact le_trans h2 (hgood_uncov b hb)
  have hsum_exp :
      (1 - P.deltaPart) * (M : ℝ) *
        ∑ b ∈ goodB, Real.exp (-(((S_b b).card : ℝ) / ((G.degB : ℝ) - 1))) ≤
        ((feigeMaxKCover G P).uncovCount C : ℝ) := by
    have hs1 : ∑ b ∈ goodB,
        (1 - P.deltaPart) * (M : ℝ) * Real.exp (-(((S_b b).card : ℝ) / ((G.degB : ℝ) - 1))) ≤
        ∑ b ∈ goodB, ((uncovPart b).card : ℝ) := Finset.sum_le_sum hpoint_exp
    rw [← Finset.mul_sum] at hs1
    have hs2 : ∑ b ∈ goodB, ((uncovPart b).card : ℝ) ≤
        ((feigeMaxKCover G P).uncovCount C : ℝ) := by exact_mod_cast huncov_le
    exact le_trans hs1 hs2
  let z : Fin G.numB → ℝ := fun b => ((S_b b).card : ℝ) / ((G.degB : ℝ) - 1)
  have hjens := jensen_exp_neg_sum goodB hgood_ne z
  dsimp only [z] at hjens
  have hSb_le : ∀ b : Fin G.numB, (S_b b).card ≤ ∑ i : Fin G.degB, (L (G.nbrsB b i)).card := by
    intro b
    refine Finset.card_biUnion_le.trans ?_
    exact Finset.sum_le_sum fun i _ => Finset.card_image_le
  have hsum_nat_ub : ∑ b ∈ goodB, (S_b b).card ≤ G.numB * G.degB := by
    calc ∑ b ∈ goodB, (S_b b).card
        ≤ ∑ b ∈ goodB, ∑ i : Fin G.degB, (L (G.nbrsB b i)).card :=
            Finset.sum_le_sum fun b _ => hSb_le b
      _ ≤ G.degA * ∑ u : Fin G.numA, (L u).card :=
            feige_sum_biregular_nbrs_ub G goodB (fun u => (L u).card)
      _ ≤ G.degA * G.numA := Nat.mul_le_mul_left _ (hL_sum.trans hC_len)
      _ = G.numB * G.degB := by rw [Nat.mul_comm G.degA G.numA, G.edge_count]
  have hd1_pos : (0 : ℝ) < (G.degB : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (G.degB : ℝ) := by exact_mod_cast G.hdeg
    linarith
  have hBpos : (0 : ℝ) < (G.numB : ℝ) := by exact_mod_cast G.hB
  have hgood_pos : (0 : ℝ) < (goodB.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hgood_ne
  have havg_le : (∑ b ∈ goodB, ((S_b b).card : ℝ) / ((G.degB : ℝ) - 1)) / (goodB.card : ℝ) ≤
      (G.degB : ℝ) / ((1 - η) * ((G.degB : ℝ) - 1)) := by
    have hsum_r : ∑ b ∈ goodB, ((S_b b).card : ℝ) ≤ (G.numB : ℝ) * (G.degB : ℝ) := by
      exact_mod_cast hsum_nat_ub
    have hdiv1 : (∑ b ∈ goodB, ((S_b b).card : ℝ) / ((G.degB : ℝ) - 1)) =
        (∑ b ∈ goodB, ((S_b b).card : ℝ)) / ((G.degB : ℝ) - 1) := by
      rw [Finset.sum_div]
    rw [hdiv1, div_div, div_le_div_iff₀ (mul_pos hd1_pos hgood_pos) (mul_pos (sub_pos.mpr hη) hd1_pos)]
    have h1 : (∑ b ∈ goodB, ((S_b b).card : ℝ)) * ((1 - η) * ((G.degB : ℝ) - 1)) ≤
        ((G.numB : ℝ) * (G.degB : ℝ)) * ((1 - η) * ((G.degB : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hsum_r (mul_nonneg (sub_nonneg.mpr hη.le) hd1_pos.le)
    have h2 : (G.numB : ℝ) * (G.degB : ℝ) * ((1 - η) * ((G.degB : ℝ) - 1)) ≤
        (G.degB : ℝ) * (((G.degB : ℝ) - 1) * (goodB.card : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hgood_card
        (mul_nonneg (Nat.cast_nonneg G.degB) hd1_pos.le)
      linarith
    exact le_trans h1 h2
  have hexp_mono : Real.exp (-((G.degB : ℝ) / ((1 - η) * ((G.degB : ℝ) - 1)))) ≤
      Real.exp (-((∑ b ∈ goodB, ((S_b b).card : ℝ) / ((G.degB : ℝ) - 1)) / (goodB.card : ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg havg_le)
  have huncov_lb :
      (1 - P.deltaPart) * (1 - η) *
        Real.exp (-((G.degB : ℝ) / ((1 - η) * ((G.degB : ℝ) - 1)))) *
        ((feigeMaxKCover G P).numElems : ℝ) ≤
        ((feigeMaxKCover G P).uncovCount C : ℝ) := by
    have hgood_exp : (1 - η) * (G.numB : ℝ) *
        Real.exp (-((G.degB : ℝ) / ((1 - η) * ((G.degB : ℝ) - 1)))) ≤
        (goodB.card : ℝ) *
          Real.exp (-((∑ b ∈ goodB, ((S_b b).card : ℝ) / ((G.degB : ℝ) - 1)) /
            (goodB.card : ℝ))) := by
      refine mul_le_mul hgood_card hexp_mono (Real.exp_pos _).le hgood_pos.le
    have hcomb := le_trans (mul_le_mul_of_nonneg_left (le_trans hgood_exp hjens)
      (mul_nonneg h1delta_nn hM_nn)) hsum_exp
    have hnum : ((feigeMaxKCover G P).numElems : ℝ) = (G.numB : ℝ) * (M : ℝ) := by
      dsimp [feigeMaxKCover]; push_cast; rfl
    rw [hnum]
    linarith
  have hpart_sum : ((feigeMaxKCover G P).covCount C : ℝ) +
      ((feigeMaxKCover G P).uncovCount C : ℝ) = ((feigeMaxKCover G P).numElems : ℝ) := by
    exact_mod_cast (feigeMaxKCover G P).covCount_add_uncovCount C
  linarith

/-- Abstract binary encoding codec for `MaxKCoverInst` (identical to `SetCoverCodec`). -/
abbrev MaxKCoverCodec := SetCoverCodec

/-- A deterministic polynomial-time `BinaryMachine` `α(N)`-gap decider for Max-`K`-Cover:
distinguishes fully satisfiable (`100%` covered by `≤ K` sets) instances from instances where every
`K`-set family covers at most `α(N)` elements. -/
def PolyTimeMaxKCoverGapDecider (C : MaxKCoverCodec) (α : ℕ → ℝ) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k : ℕ),
    ∀ (I : MaxKCoverInst) (K : ℕ),
      (I.HasCovGe K (I.numElems : ℝ) →
        BinaryMachine.evaluate p (C.encode I ++ SATCertificate.unary K)
          (c * ((C.encode I ++ SATCertificate.unary K).length + 1) ^ k) = some true) ∧
      ((∀ C_cov : List (Fin I.sets.length),
          C_cov.length ≤ K → (I.covCount C_cov : ℝ) ≤ α I.numElems) →
        BinaryMachine.evaluate p (C.encode I ++ SATCertificate.unary K)
          (c * ((C.encode I ++ SATCertificate.unary K).length + 1) ^ k) = some false)

/-- **Feige `'98` Projection-Game Reduction Interface (`FeigeProjGameReduction C ε`):**
Packages a polynomial-time (`BinaryMachine`) reduction from `SATCertificate.satWord` to
biregular projection games (`BipartiteProjInstance`) paired with `FeigeKProverPartSystem` gadgets
whose agreement error `η`, partition bias `δ_part`, and right degree `degB` satisfy the
`ε`-gap threshold `δ_part + η + (degB / ((1 - η) * (degB - 1)) - 1) ≤ ε`.
This is an interface: the module does not construct an instance. `ProjectionGamesConjecture` is
not part of it. -/
structure FeigeProjGameReduction (C : MaxKCoverCodec) (ε : ℝ) where
  -- Gap slack parameter `ε > 0`.
  hε : 0 < ε
  -- Agreement soundness error `η ∈ [0, 1)`.
  eta : ℝ
  -- Nonnegativity of `eta`.
  hη0 : 0 ≤ eta
  -- Agreement soundness strictly below `1`.
  hη_lt : eta < 1
  -- List-agreement bound `k ≥ 1`.
  listBound : ℕ
  -- At least `1` label per vertex in list-agreement soundness (`1 ≤ listBound`).
  hlist : 1 ≤ listBound
  -- Projection game reduction from `SAT` instances.
  projRed : List Bool → BipartiteProjInstance
  -- Partition system universe size `M(x)`.
  partSize : List Bool → ℕ
  -- Quantitative `k`-prover partition system at `x`.
  partSys : (x : List Bool) → FeigeKProverPartSystem (projRed x).alphaB (projRed x).degB (partSize x)
  -- Perfect `SAT` completeness.
  complete : ∀ x, SATCertificate.satWord x = true → (projRed x).IsSatisfiable
  -- Agreement soundness on unsatisfiable `SAT` instances.
  sound : ∀ x, SATCertificate.satWord x = false →
    (projRed x).HasAgreementSoundness listBound eta
  -- Parameter gap coupling `(δ_part, η, degB)` to `(1 - 1/e + ε)`.
  hgap_cond : ∀ x,
    (partSys x).deltaPart + eta +
      (((projRed x).degB : ℝ) / ((1 - eta) * (((projRed x).degB : ℝ) - 1)) - 1) ≤ ε
  -- Polynomial-time (`BinaryMachine`) computability of the encoded Max-`K`-Cover packet.
  polyTimePacket :
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun x => C.encode (feigeMaxKCover (projRed x) (partSys x)) ++
        SATCertificate.unary (projRed x).numA)

private lemma feige_headBit_evalTransducer_of_evaluate (p : BinaryMachine.Program)
    (arg : List Bool) (T : ℕ) (b : Bool) (h : BinaryMachine.evaluate p arg T = some b) :
    (match (PNP.HeytingFPBinaryBridge.evalTransducer p arg T).getD [] with
     | [] => []
     | bit :: _ => [bit]) = [b] := by
  unfold BinaryMachine.evaluate BinaryMachine.haltOutput at h
  unfold PNP.HeytingFPBinaryBridge.evalTransducer
    PNP.HeytingFPBinaryBridge.haltWordOutput
    PNP.HeytingFPBinaryBridge.isHaltConfig
    PNP.HeytingFPBinaryBridge.tapeWord
  cases hl : BinaryMachine.lookup p
      (BinaryMachine.boundedRun p T (BinaryMachine.initial arg)).1.1
      (BinaryMachine.boundedRun p T (BinaryMachine.initial arg)).1.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl, Option.bind_some] at h
      by_cases ho : ins.2 = 0
      · simp only [ho, ↓reduceIte] at h
        simp only [ho, beq_self_eq_true, ↓reduceIte, Option.getD_some, h,
          PNP.HeytingFPBinaryBridge.readTapePrefix]
      · simp [ho] at h

private theorem feige_satInP_of_reduction {L : List Bool → Bool} {f : List Bool → List Bool}
    (hf : PNP.HeytingFPBinaryBridge.BMPolyTimeFn f)
    {p : BinaryMachine.Program} {c k : ℕ}
    (hp : ∀ x, BinaryMachine.evaluate p (f x) (c * ((f x).length + 1) ^ k) = some (L x)) :
    SATCertificate.InP L := by
  let fcw : List Bool → List Bool := fun _ => List.replicate c true
  have hfcw : PNP.HeytingFPBinaryBridge.BMPolyTimeFn fcw :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const (List.replicate c true)
  have hcode : PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun _ => PNP.HeytingFPBinaryBridge.encBMProg p) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const (PNP.HeytingFPBinaryBridge.encBMProg p)
  have heval : PNP.HeytingFPBinaryBridge.BMPolyTimeFn
      (fun x => PNP.HeytingFPBinaryBridge.evalBMCodeBounded (fcw x).length k
        (PNP.HeytingFPBinaryBridge.encBMProg p) (f x)) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_evalBMCodeBounded hcode hf hfcw k
  have hhead := PNP.HeytingFPBinaryBridge.bmPolyTimeFn_comp
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_headBit heval
  have hpt : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x]) := by
    refine hhead.of_eq fun x => ?_
    have hlen_fcw : (fcw x).length = c := List.length_replicate
    rw [hlen_fcw, PNP.HeytingFPBinaryBridge.evalBMCodeBounded_eq]
    obtain ⟨t, ht, final, hexec, hhalt⟩ :=
      (BinaryMachine.evaluate_spec p (f x) (c * ((f x).length + 1) ^ k) (L x)).mp (hp x)
    have hrun : BinaryMachine.evaluate p (f x) ((c + 1) * ((f x).length + 1) ^ k) =
        some (L x) :=
      (BinaryMachine.evaluate_spec p (f x) ((c + 1) * ((f x).length + 1) ^ k) (L x)).mpr
        ⟨t, ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ c)), final, hexec, hhalt⟩
    exact feige_headBit_evalTransducer_of_evaluate p (f x)
      ((c + 1) * ((f x).length + 1) ^ k) (L x) hrun
  obtain ⟨w⟩ := hpt
  refine ⟨w.prog, w.coeff, w.deg, fun x => ?_⟩
  have hs := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput,
    PNP.HeytingFPBinaryBridge.isHaltConfig] at hs
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput]
  set cfg := (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
    (BinaryMachine.initial x)).1
  cases hl : BinaryMachine.lookup w.prog cfg.1 cfg.2.2.1 with
  | none => simp [hl] at hs
  | some ins =>
      simp only [hl, Option.bind_some] at hs ⊢
      by_cases ho : ins.2 = 0
      · simp only [ho, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs ⊢
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hs
        cases hh : cfg.2.2.1 with
        | none => rw [hh] at hs; simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hs
        | some b =>
            rw [hh] at hs
            simp only [PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hs
            exact congrArg some hs.1
      · simp [ho] at hs

/-- **Feige `'98` `(1 - 1/e + ε)` Max-`k`-Cover `NP`-Inapproximability Theorem
(`feige98_max_k_cover_np_hard`):**
Under `P ≠ NP` (`¬ SATCertificate.InP SATCertificate.satWord`), given any instance of
`FeigeProjGameReduction C ε`, no polynomial-time `BinaryMachine` decider distinguishes fully
coverable Max-`k`-Cover instances (`100%` of universe covered by `K` sets) from instances where
every `K`-set selection covers at most `(1 - Real.exp (-1) + ε) * N` elements. -/
theorem feige98_max_k_cover_np_hard (C : MaxKCoverCodec)
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord)
    {ε : ℝ} (hFeige : Nonempty (FeigeProjGameReduction C ε)) :
    ¬ PolyTimeMaxKCoverGapDecider C (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ)) := by
  rintro ⟨p, c, k, hp⟩
  obtain ⟨red⟩ := hFeige
  have hdec : ∀ x : List Bool,
      BinaryMachine.evaluate p
        (C.encode (feigeMaxKCover (red.projRed x) (red.partSys x)) ++
          SATCertificate.unary (red.projRed x).numA)
        (c * ((C.encode (feigeMaxKCover (red.projRed x) (red.partSys x)) ++
          SATCertificate.unary (red.projRed x).numA).length + 1) ^ k) =
        some (SATCertificate.satWord x) := by
    intro x
    set I := feigeMaxKCover (red.projRed x) (red.partSys x)
    set K := (red.projRed x).numA
    have hcase := hp I K
    cases hsat : SATCertificate.satWord x with
    | true =>
        exact hcase.1 (feigeMaxKCover_complete (red.projRed x) (red.partSys x) (red.complete x hsat))
    | false =>
        refine hcase.2 fun C_cov hC_len => ?_
        have hs := feigeMaxKCover_sound (red.projRed x) (red.partSys x) red.hlist
          red.hη0 red.hη_lt (red.sound x hsat) hC_len
        have hbd := feige_threshold_epsilon_bound (red.partSys x).hdelta0 (red.partSys x).hdelta1
          red.hη0 red.hη_lt (red.projRed x).hdeg (red.hgap_cond x)
        have hN_nn : (0 : ℝ) ≤ (I.numElems : ℝ) := Nat.cast_nonneg I.numElems
        exact le_trans hs (mul_le_mul_of_nonneg_right hbd hN_nn)
  exact hPneNP (feige_satInP_of_reduction red.polyTimePacket hdec)

end FeigeMaxKCoverHardness

/-! ## Section 3: Cross-Module Submodular, CRS, Welfare, & Complexity-Barrier Bridge Atlas -/

section CrossModuleBridgeAtlas

/-- **Bridge 1 — Submodular Maximization & CRS vs. Feige `'98`
(`submodular_maximization_vs_feige98_tightness`):**
Conjunction of statements proved in the three companion modules and in `Section 2`:
1. **Non-monotone `1/e` and its guards:** `fns11_measured_greedy_one_div_exp`, the `U_{2,2}`
   witnesses (`u22_base_polytope_opt_zero`, `u22_standard_cg_zero_vs_measured_half`), the
   negative-`f` witness (`neg_f_breaks_one_div_exp_witness`), and the ratio gap
   `lsv10_monotone_vs_nonmonotone_gap`.
2. **Swap rounding:** `cvz10_swap_rounding_submod_expectation` and the `U_{2,4}` values `3/4` and
   `7/8` from `u24_swap_rounding_witness`.
3. **CRS, welfare, and hardness at `1 - 1/e`:** `cvz14_matroid_monotone_crs_exists`, monotonicity
   and the `91/108` comparison from `u13UniformCRS_witness`, `vondrak08_submodular_welfare_approx`,
   and `feige98_max_k_cover_np_hard`. -/
theorem submodular_maximization_vs_feige98_tightness :
    -- (1) FNS '11 Measured Continuous Greedy + Mandatory Guards (`U_{2,2}`, `f_neg`) + LSV '10:
    ((∀ {n : ℕ} {f : Finset (Fin n) → ℝ} {P : DownClosedPolytope n} {x : ℝ → Fin n → ℝ}
        {I : ℝ → Finset (Fin n)}, IsNonnegSubmod f → MeasuredCGTrajectory f P x I →
        ∀ {OPT}, P.IsIndep OPT → Real.exp (-1) * f OPT ≤ multilinearExt f (x 1)) ∧
      ((∀ B ∈ u22Matroid.bases, u22SetFn B = 0) ∧ u22Matroid.IsIndep {0} ∧ u22SetFn {0} = 1) ∧
      (multilinearExt u22SetFn (fun _ => 1) = 0 ∧
        multilinearExt u22SetFn (fun _ => 1 / 2) = 1 / 2 ∧
        Real.exp (-1) ≤ 1 / 2) ∧
      (IsSubmodFn u22NegFn ∧ ¬ IsNonnegFn u22NegFn ∧
        multilinearExt u22NegFn (fun _ => 1 / 2) < Real.exp (-1) * u22NegFn {0}) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∀ {ε : ℝ}, 0 ≤ ε →
        1 / ((k : ℝ) + 2 + 1 / (k : ℝ) + ε) < 1 / ((k : ℝ) + ε))) ∧
    -- (2) CVZ '10 Swap Rounding & `U_{2,4}` Witness (`3/4 ≤ 7/8`):
    ((∀ {n : ℕ} (M : FinMatroid n) (μ : BasisDist M) {f : Finset (Fin n) → ℝ},
        IsSubmodFn f → multilinearExt f μ.vec ≤ (swapRoundBases M μ).expect f) ∧
      (multilinearExt u24CovFn u24SwapDist.vec = 3 / 4 ∧ u24SwapDist.expect u24CovFn = 7 / 8)) ∧
    -- (3) CVZ '14 `(b, (1 - e^{-b})/b)` Matroid CRS + Vondrák '08 `(1 - 1/e)` Welfare vs.
    -- Feige '98 `(1 - 1/e + ε)` Hardness:
    ((∀ {n : ℕ} (M : FinMatroid n) {x : Fin n → ℝ}, InMatroidPolytope M x →
        ∀ {b : ℝ}, 0 < b → b ≤ 1 →
        ∃ π : CRScheme M.IsIndep, IsMonotoneCRS π ∧
          ∀ i : Fin n, 0 < x i → (1 - Real.exp (-b)) / b ≤ π.condAcceptProb (fun j => b * x j) i) ∧
      (IsMonotoneCRS u13UniformCRS ∧ (1 - Real.exp (-(1 / 2))) / (1 / 2) ≤ 91 / 108) ∧
      (∀ {m n : ℕ} {v : Fin m → PNP.DobzinskiTaxationCommunicationEquivCore.Valuation n},
        (∀ i : Fin m, PNP.DughmiVondrakSubmodularTruthfulLB.IsSubmodularVal (v i).val) →
        ∀ {x dir : ℝ → Fin m → Fin n → ℝ}, VondrakCGTrajectory m n v x dir →
        (∀ j, (∑ i : Fin m, x 1 i j) ≤ 1) →
        ∀ a_opt : PNP.DobzinskiTaxationCommunicationEquivCore.Alloc m n,
        ∃ a_alg : PNP.DobzinskiTaxationCommunicationEquivCore.Alloc m n,
          (1 - Real.exp (-1)) *
            (PNP.DobzinskiTaxationCommunicationEquivCore.socialWelfare v a_opt : ℝ) ≤
            (PNP.DobzinskiTaxationCommunicationEquivCore.socialWelfare v a_alg : ℝ)) ∧
      (∀ (C : MaxKCoverCodec), ¬ SATCertificate.InP SATCertificate.satWord →
        ∀ {ε : ℝ}, Nonempty (FeigeProjGameReduction C ε) →
        ¬ PolyTimeMaxKCoverGapDecider C (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ)))) := by
  refine ⟨⟨fun {_ _ _ _ _} hf htraj {_} hOPT => fns11_measured_greedy_one_div_exp hf htraj hOPT,
      ⟨u22_base_polytope_opt_zero.1, u22_base_polytope_opt_zero.2.1⟩,
      ⟨u22_standard_cg_zero_vs_measured_half.1, u22_standard_cg_zero_vs_measured_half.2.2.1,
        u22_standard_cg_zero_vs_measured_half.2.2.2.2⟩,
      ⟨neg_f_breaks_one_div_exp_witness.1, neg_f_breaks_one_div_exp_witness.2.1,
        neg_f_breaks_one_div_exp_witness.2.2.2.2⟩,
      fun {_} hk {_} hε => lsv10_monotone_vs_nonmonotone_gap hk hε⟩,
    ⟨fun {_} M μ {_} hf => cvz10_swap_rounding_submod_expectation M μ hf,
      ⟨u24_swap_rounding_witness.2.1, u24_swap_rounding_witness.2.2.1⟩⟩,
    ⟨fun {_} M {_} hx {_} hb0 hb1 => cvz14_matroid_monotone_crs_exists M hx hb0 hb1,
      ⟨u13UniformCRS_witness.1, u13UniformCRS_witness.2.2.2⟩,
      fun {_ _ _} hv {_ _} htraj hxsum a_opt => vondrak08_submodular_welfare_approx hv htraj hxsum a_opt,
      fun C hP {_} hFeige => feige98_max_k_cover_np_hard C hP hFeige⟩⟩

/-- **Bridge 2 — Set Cover (`ln N`) vs. Max-`k`-Cover (`1 - 1/e`) vs. Dughmi–Vondrák Lower Bounds
(`set_cover_vs_max_k_cover_dughmi_vondrak_bridge`):**
Conjunction of:
1. the shared hypercube gadget identity `moshkovitz_gadget_uncovered_fraction` and both conditional
   gap-hardness theorems over `BipartiteProjInstance`
   (`moshkovitz_dinur_steurer_set_cover_np_hard`, `feige98_max_k_cover_np_hard`);
2. from `DughmiVondrakSubmodularTruthfulLB`: `cappedTwoVal` is submodular but not a coverage
   function, the threshold inequality `dv13_submodular_comm_threshold_lt_one`, and the `BPP`
   communication lower bound `submodular_bpp_comm_exp_lb`. -/
theorem set_cover_vs_max_k_cover_dughmi_vondrak_bridge :
    -- (1) Exact shared hypercube gadget identity `(1 - 1/k)^r` & Feige/Moshkovitz hardness pair:
    ((∀ {k t : ℕ}, 1 ≤ k → ∀ (chosen : Fin t → Finset (Fin k)), (∀ i, (chosen i).card ≤ 1) →
        ((Finset.univ.filter fun x : Fin t → Fin k => ∀ i : Fin t, x i ∉ chosen i).card : ℚ) /
            ((k ^ t : ℕ) : ℚ) = (1 - 1 / (k : ℚ)) ^ (∑ i : Fin t, (chosen i).card)) ∧
      (∀ (C : SetCoverCodec), ¬ SATCertificate.InP SATCertificate.satWord →
        ∀ {ε : ℝ}, Nonempty (PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.DinurSteurerProjGameReduction C ε) →
        ¬ PolyTimeSetCoverGapDecider C (fun N => (1 - ε) * Real.log (N : ℝ))) ∧
      (∀ (C : MaxKCoverCodec), ¬ SATCertificate.InP SATCertificate.satWord →
        ∀ {ε : ℝ}, Nonempty (FeigeProjGameReduction C ε) →
        ¬ PolyTimeMaxKCoverGapDecider C (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ)))) ∧
    -- (2) Dughmi–Vondrák coverage vs. submodular boundary + `BPP` exponential communication LB:
    ((PNP.DughmiVondrakSubmodularTruthfulLB.IsSubmodularVal
        PNP.DughmiVondrakSubmodularTruthfulLB.cappedTwoVal.val ∧
      ¬ PNP.DughmiVondrakSubmodularTruthfulLB.IsCoverageFn
        PNP.DughmiVondrakSubmodularTruthfulLB.cappedTwoVal.val) ∧
      ((1 : ℝ) - 1 / (2 * Real.exp 1) < 1) ∧
      (∀ {k r c : ℕ} (hk : 1 ≤ k), 1 ≤ r →
        (hEmb : 192 * r - 1 ≤ Nat.choose (2 * k) k) →
        ∀ (P : (Fin (192 * r - 1) → Bool) → (Fin (192 * r - 1) → Bool) → Bool),
        (∀ x y, (P x y = false ↔
          ∃ a : PNP.DobzinskiTaxationCommunicationEquivCore.Alloc 2 (2 * k),
            PNP.DobzinskiTaxationCommunicationEquivCore.socialWelfare
              (PNP.DobzinskiTaxationCommunicationEquivCore.pairProfile
                (PNP.DughmiVondrakSubmodularTruthfulLB.disjSubmodValA k hk
                  (PNP.DughmiVondrakSubmodularTruthfulLB.embedBoolVec hEmb x))
                (PNP.DughmiVondrakSubmodularTruthfulLB.disjSubmodValB k hk
                  (PNP.DughmiVondrakSubmodularTruthfulLB.embedBoolVec hEmb y))) a =
              4 * (k : ℚ))) →
        PNP.CommunicationComplexityClassesCore.HasBPPCost P c → r ≤ 120 * c + 6)) := by
  refine ⟨⟨fun hk chosen h1 => moshkovitz_gadget_uncovered_fraction hk chosen h1,
      fun C hP _ hDS => moshkovitz_dinur_steurer_set_cover_np_hard C hP hDS,
      fun C hP _ hFeige => feige98_max_k_cover_np_hard C hP hFeige⟩,
    ⟨PNP.DughmiVondrakSubmodularTruthfulLB.dry11_coverage_vs_dv15_boundary.2.2,
      PNP.DughmiVondrakSubmodularTruthfulLB.dv13_submodular_comm_threshold_lt_one,
      fun hk hr hEmb P hDec hBPP =>
        PNP.DughmiVondrakSubmodularTruthfulLB.submodular_bpp_comm_exp_lb hk hr hEmb P hDec hBPP⟩⟩

/-- **Bridge 3 — Matroid Optimization vs. Basis Sampling
(`matroid_optimization_vs_sampling_algv_bridge`):**
Conjunction contrasting one matroid with two:
1. **Single matroid:** `M`-convexity and the `1/r` spectral gap of `U_{2,3}` (from
   `jsv04_vs_valiant_vs_aaronson_arkhipov_contrast`), `cvz10_swap_rounding_submod_expectation`,
   and `cvz14_matroid_monotone_crs_exists`.
2. **Two matroids:** failure of `M`-convexity for the `K_{2,2}` intersection, the bounds
   `n! ≤ n^n ≤ 3^n · n!`, and `lsv10_monotone_vs_nonmonotone_gap`. The final conjunct restates
   the hypothesis `hAA` unchanged. -/
theorem matroid_optimization_vs_sampling_algv_bridge
    (SignedPermFPRAS PHCollapse : Prop) (hAA : SignedPermFPRAS → PHCollapse) :
    -- (1) Single-matroid `1/r` basis spectral gap + swap rounding + monotone CRS:
    ((PNP.BrandenHuhLorentzianCore.IsMConvexSupport PNP.ALGVMatroidBasisMLSI.u23Matroid.bases ∧
      PNP.SpectralIndependenceCore.SpectralGap
        (PNP.ALGVMatroidBasisMLSI.basisDownUpKernel PNP.ALGVMatroidBasisMLSI.u23Matroid
          (by simp [PNP.ALGVMatroidBasisMLSI.u23Matroid]))
        (PNP.ALGVMatroidBasisMLSI.basisUniformDist PNP.ALGVMatroidBasisMLSI.u23Matroid)
        (1 / (PNP.ALGVMatroidBasisMLSI.u23Matroid.rank : ℚ))) ∧
      (∀ {n : ℕ} (M : FinMatroid n) (μ : BasisDist M) {f : Finset (Fin n) → ℝ},
        IsSubmodFn f → multilinearExt f μ.vec ≤ (swapRoundBases M μ).expect f) ∧
      (∀ {n : ℕ} (M : FinMatroid n) {x : Fin n → ℝ}, InMatroidPolytope M x →
        ∀ {b : ℝ}, 0 < b → b ≤ 1 →
        ∃ π : CRScheme M.IsIndep, IsMonotoneCRS π ∧
          ∀ i : Fin n, 0 < x i → (1 - Real.exp (-b)) / b ≤ π.condAcceptProb (fun j => b * x j) i)) ∧
    -- (2) Two-matroid intersection: `M`-convexity breakdown (`K_{2,2}`), `n! ≤ n^n ≤ 3^n · n!`,
    -- the `LSV '10` ratio gap, and the hypothesis `hAA` restated:
    ((¬ PNP.BrandenHuhLorentzianCore.IsMConvexSupport
        (PNP.ALGVMatroidBasisMLSI.rowPartMatroid2.bases ∩
          PNP.ALGVMatroidBasisMLSI.colPartMatroid2.bases)) ∧
      (∀ n : ℕ, (n.factorial : ℚ) ≤ (n : ℚ) ^ n ∧ (n : ℚ) ^ n ≤ (3 : ℚ) ^ n * (n.factorial : ℚ)) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∀ {ε : ℝ}, 0 ≤ ε →
        1 / ((k : ℝ) + 2 + 1 / (k : ℝ) + ε) < 1 / ((k : ℝ) + ε)) ∧
      (SignedPermFPRAS → PHCollapse)) := by
  have hc := PNP.ALGVMatroidBasisMLSI.jsv04_vs_valiant_vs_aaronson_arkhipov_contrast
    SignedPermFPRAS PHCollapse hAA
  refine ⟨⟨hc.1,
      fun {_} M μ {_} hf => cvz10_swap_rounding_submod_expectation M μ hf,
      fun {_} M {_} hx {_} hb0 hb1 => cvz14_matroid_monotone_crs_exists M hx hb0 hb1⟩,
    ⟨hc.2.1.1, hc.2.1.2, fun {_} hk {_} hε => lsv10_monotone_vs_nonmonotone_gap hk hε, hc.2.2⟩⟩

/-- **Bridge 4 — Hardness Antecedent & Barrier Statements
(`submodular_optimization_vs_barriers_atlas`):**
Conjunction of:
1. `¬ satExists` implies both gap-hardness conclusions (`feige98_max_k_cover_np_hard`,
   `moshkovitz_dinur_steurer_set_cover_np_hard`), via the first equivalence of
   `seven_way_not_inP_satWord_equivalence`;
2. the `4n` and `4n - 2` bounds of `raz92_submodular_barrier`, `khrapchenko_parity_eq_sq`, and
   `khrapchenko_not_submodular`;
3. `razborov_rudich_natural_proofs_barrier`, the two programs of
   `compileTableauWord_non_extensional`, and one oracle separation from
   `algebrization_prevents_p_eq_np_and_p_neq_np`;
4. the two `V⁰` unprovability conjuncts of `v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem submodular_optimization_vs_barriers_atlas :
    -- (1) Seven-way `¬ InP satWord` equivalence directly drives Feige '98 & Moshkovitz '15:
    ((¬ SATCertificate.satExists.Evalb (M := Nat) ![]) →
      (∀ (C : MaxKCoverCodec) {ε : ℝ}, Nonempty (FeigeProjGameReduction C ε) →
        ¬ PolyTimeMaxKCoverGapDecider C (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ))) ∧
      (∀ (C : SetCoverCodec) {ε : ℝ},
        Nonempty (PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.DinurSteurerProjGameReduction C ε) →
        ¬ PolyTimeSetCoverGapDecider C (fun N => (1 - ε) * Real.log (N : ℝ)))) ∧
    -- (2) Razborov '92 Submodular `4n - 2` Complexity Ceiling vs. Khrapchenko `n²`:
    ((∀ (n : ℕ) (μ : PNP.Raz92SubmodularMeasureCore.SubmodularMeasure n)
        (f : PNP.Raz92SubmodularMeasureCore.BoolFn n),
        μ.val f ≤ 4 * (n : ℝ) ∧
        (1 ≤ n → μ.val f + μ.val (PNP.Raz92SubmodularMeasureCore.fnNot f) ≤ 4 * (n : ℝ) - 2)) ∧
      (∀ n : ℕ, (PNP.Raz92SubmodularBarrierTheorem.khrapchenkoMeasure n).val
          (PNP.Raz92SubmodularMeasureCore.parityFn n) = (n : ℝ) ^ 2) ∧
      (PNP.Raz92SubmodularBarrierTheorem.khrapchenkoMeasure 2).val
          (PNP.Raz92SubmodularMeasureCore.fnVar 0) +
        (PNP.Raz92SubmodularBarrierTheorem.khrapchenkoMeasure 2).val
          (PNP.Raz92SubmodularMeasureCore.fnVar 1) <
        (PNP.Raz92SubmodularBarrierTheorem.khrapchenkoMeasure 2).val
          (PNP.Raz92SubmodularMeasureCore.fnOr (PNP.Raz92SubmodularMeasureCore.fnVar 0)
            (PNP.Raz92SubmodularMeasureCore.fnVar 1)) +
        (PNP.Raz92SubmodularBarrierTheorem.khrapchenkoMeasure 2).val
          (PNP.Raz92SubmodularMeasureCore.fnAnd (PNP.Raz92SubmodularMeasureCore.fnVar 0)
            (PNP.Raz92SubmodularMeasureCore.fnVar 1))) ∧
    -- (3) Razborov–Rudich barrier, tableau non-extensionality, and one algebrizing separation:
    ((∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : List Bool) (m T : ℕ) (w : List Bool), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : ℕ),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (4) Two unconditional `V⁰` unprovability statements (parity comprehension, witnessed LB):
    ((IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : ℕ,
          let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have htab := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  have halg := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨fun hNotSAT => ?_,
    ⟨fun n μ f => ⟨(PNP.Raz92SubmodularBarrierTheorem.raz92_submodular_barrier n).1 μ f |>.1,
        fun hn => ((PNP.Raz92SubmodularBarrierTheorem.raz92_submodular_barrier n).1 μ f |>.2 hn).1⟩,
      fun n => (PNP.Raz92SubmodularBarrierTheorem.khrapchenko_parity_eq_sq n).1,
      PNP.Raz92SubmodularBarrierTheorem.khrapchenko_not_submodular⟩,
    ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      ⟨htab.choose, htab.choose_spec.choose, htab.choose_spec.choose_spec.1,
        htab.choose_spec.choose_spec.2.2⟩,
      halg.2.1.1⟩,
    ⟨hpich.1.2.2.2.2.2, hpich.2.1⟩⟩
  · have hPneNP : ¬ SATCertificate.InP SATCertificate.satWord := h7.1.mpr hNotSAT
    exact ⟨fun C _ hFeige => feige98_max_k_cover_np_hard C hPneNP hFeige,
      fun C _ hDS => moshkovitz_dinur_steurer_set_cover_np_hard C hPneNP hDS⟩

/-- **`Peano`-Consistency Capstone (`feige98_crs_grand_barrier_peano_capstone`):**
The only declaration in this module that assumes
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. Conjunction of
`fns11_measured_greedy_one_div_exp`, `cvz10_swap_rounding_submod_expectation`,
`feige98_max_k_cover_np_hard`, and three conjuncts of
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`: the oracle `InPA` statement, the
`Peano` unprovability statement, and the quartic tableau length bound. -/
theorem feige98_crs_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Three statements that do not depend on `Peano` consistency:
    (∀ {n : ℕ} {f : Finset (Fin n) → ℝ} {P : DownClosedPolytope n} {x : ℝ → Fin n → ℝ}
        {I : ℝ → Finset (Fin n)}, IsNonnegSubmod f → MeasuredCGTrajectory f P x I →
        ∀ {OPT}, P.IsIndep OPT → Real.exp (-1) * f OPT ≤ multilinearExt f (x 1)) ∧
    (∀ {n : ℕ} (M : FinMatroid n) (μ : BasisDist M) {f : Finset (Fin n) → ℝ},
      IsSubmodFn f → multilinearExt f μ.vec ≤ (swapRoundBases M μ).expect f) ∧
    (∀ (C : MaxKCoverCodec), ¬ SATCertificate.InP SATCertificate.satWord →
      ∀ {ε : ℝ}, Nonempty (FeigeProjGameReduction C ε) →
      ¬ PolyTimeMaxKCoverGapDecider C (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ))) ∧
    -- (2) Three conjuncts of `four_barrier_and_escape_route_synthesis` (`Peano Consistent`):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : ℕ),
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length)) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun {_ _ _ _ _} hf htraj {_} hOPT => fns11_measured_greedy_one_div_exp hf htraj hOPT,
    fun {_} M μ {_} hf => cvz10_swap_rounding_submod_expectation M μ hf,
    fun C hP {_} hFeige => feige98_max_k_cover_np_hard C hP hFeige,
    ⟨h4.1.1.1, h4.1.1.2.2.2.2.2.2, fun p x m T => (h4.2.2.1.1 p x m T).2⟩⟩

end CrossModuleBridgeAtlas

end PNP.FeigeMaxKCoverAndBarrierBridgeAtlas
