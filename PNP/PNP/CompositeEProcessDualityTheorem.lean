/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ForkConvexCompositeEProcessCore
import PNP.NumeraireRIPrSubProbDualityCore
import PNP.VovkWangEMergingAdmissibilityCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.AS94PMeasureUnionAndConservationCore
import PNP.Lutz97UniversalMeasureMartingaleCore
import PNP.GrandBarrierSynthesis

/-!
# Composite E-Process Fork-Convex Duality, Sub-Probability RIPr, and Vovk-Wang Merging Synthesis

This capstone synthesis module (`0` direct `Mathlib.*` imports) unites our three core sequential
and game-theoretic anytime-valid inference modules and establishes concrete cross-domain bridges
into the repository's information-theoretic, resource-bounded martingale, and barrier trunks:

1. **Core Pillar Synthesis (`Section 4`, completely unconditional / Peano-free):**
   - **Fork-Convexity & `2.0x` Composite E-Process Separation (`ForkConvexCompositeEProcessCore`):**
     Exact invariance `TSM(Pset) = TSM(ForkConvexHull Pset)` under fork-convex hulls, Snell-envelope
     composite Ville duality (`composite_ville_duality_snell`), and the sharp `2.0x` separation
     `E_Q[E_2] = 8 / 3` versus `\sup_{M \in TSM(Pset)} E_Q[M_2] = 4 / 3`
     (`exact_two_x_eprocess_tsm_separation`).
   - **Universal Numeraire & Sub-Probability `RIPr` Duality (`NumeraireRIPrSubProbDualityCore`):**
     Existence and uniqueness of the universal numeraire e-variable `X*` for arbitrary (open,
     non-closed, non-convex, or infinite) composite nulls (`numeraire_exists_unconditional`),
     strong minimax duality `\sup_E E_Q[\log E] = subKL Q P*` (`strong_minimax_duality_ripr`),
     the strict sub-probability witness `\sum_i P*_i = 1 / 2 < 1`
     (`strict_subprob_ripr_half_witness`), the open-convex binary null witness where no
     `p_0 \in openConvexNull` attains `\inf_P D_{KL}(Q \| P) = 0`
     (`open_convex_null_no_attainer_witness`), and finite-group equivariant `GROW`
     (`numeraire_group_invariant`).
   - **Admissible `e`-Merging & `ie`-Merging Cones (`VovkWangEMergingAdmissibilityCore`):**
     Hahn-Banach characterization of admissible `e`-merging functions as simplex affine mergers
     (`admissible_eMerging_iff_affine`), essential uniqueness of the arithmetic mean `M_K` among
     zero-preserving symmetric admissible `e`-mergers
     (`arithMean_unique_zero_preserving_symmetric_admissible`), strict inadmissibility of geometric
     and harmonic `e`-merging for `K >= 2`, and admissibility of the `2^K` multilinear / U-statistic
     `ie`-merging cone `U_n` (`multilinearCone_isAdmissibleIEMerging`,
     `uStat_isSymmetric_and_admissibleIEMerging`).
2. **Cross-Trunk Bridges (`Section 1` - `Section 3`, completely unconditional / Peano-free):**
   - **Bridge 1 (`QuantumPinskerSDPEntropyCore` <-> `NumeraireRIPrSubProbDualityCore`):**
     Adjoint channel pushforward/pullback across any `MarkovKernel m k` preserves composite
     e-variables (`pullbackEVar_isEVar`) and bipolar effective-null sub-probability measures
     (`pushforwardSubMeasure_mem_effectiveNull`), contracts generalized sub-probability KL
     divergence (`subKL_data_processing`), and contracts optimal composite `GROW` / numeraire
     log-growth (`composite_grow_channel_contraction`), alongside the Pinsker `L1`-to-`KL`
     positivity bridge on `openConvexNull` (`pinsker_open_convex_gap_bridge`).
   - **Bridge 2 (`AS94PMeasureUnionAndConservationCore` <-> `ForkConvex` & `VovkWang`):**
     Every Allender-Strauss pure-rational supermartingale `d : RatMartingale` with `d [] <= 1`
     embeds as a `fairCoinLaw T` test supermartingale and composite e-process at every finite
     horizon `T` (`as94_superMartingale_to_eprocess`), `delayUnitMartingale` and the countable
     dyadic union `unionRatMartingale` satisfy exact unit normalization `[] -> 1` and composite
     Ville level-`\alpha` bounds (`as94_delay_and_union_eprocess_bridge`), and finite `P`-measure
     union averaging `(1/2) d_1 + (1/2) d_2` implements Vovk-Wang's unique zero-preserving
     symmetric admissible `e`-merger `arithMean 2`.
   - **Bridge 3 (`Lutz97UniversalMeasureMartingaleCore` <-> `ForkConvex` & `VovkWang`):**
     Every delayed Lutz martingale family `(F, hF)` yields a dyadic mixture `mixMart F hF` with
     exact unit initial capital `(mixMart F hF).val [] = 1` (`lutz97_mixMart_init_one`), evaluates
     at every prefix `w` as an explicit Vovk-Wang admissible simplex affine `e`-merger
     `affineEMerge (2^{-K}) (2^{-(k+1)})` with positive unspent reserve `w0 = 2^{-K}`
     (`lutz97_mixMart_eq_vovk_wang_affine`), and induces a composite e-process at every horizon `T`
     (`lutz97_mixMart_eprocess_bridge`).
3. **Optional Isolated Peano-Conditional Grand Capstone (`Section 5`):**
   - `composite_eprocess_grand_barrier_capstone` is the **sole** declaration assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
     Peano-free master theorem `composite_eprocess_duality_master_theorem` with the constructive
     Shannon circuit lower bound and four-barrier synthesis in `PNP.GrandBarrierSynthesis`.

## Literature & Prior-Art Attribution

- Aaditya Ramdas, Johannes Ruf, Martin Larsson, and Wouter M. Koolen (2022), *Testing
  exchangeability: Fork-convexity, supermartingales and e-processes*, *International Journal of
  Approximate Reasoning* **141**:83-109 (`doi:10.1016/j.ijar.2021.06.017`).
- Johannes Ruf, Martin Larsson, Wouter M. Koolen, and Aaditya Ramdas (2023), *A composite
  generalization of Ville's martingale theorem using e-processes*, *Electronic Journal of
  Probability* **28**:1-21 (`doi:10.1214/23-ejp1019`).
- Aaditya Ramdas, Peter Grunwald, Vladimir Vovk, and Glenn Shafer (2023), *Game-Theoretic
  Statistics and Safe Anytime-Valid Inference*, *Statistical Science* **38**(4):576-601
  (`doi:10.1214/23-sts894`).
- Peter Grunwald, Rianne de Heide, and Wouter Koolen (2024), *Safe testing*, *Journal of the Royal
  Statistical Society Series B: Statistical Methodology* **86**(5):1091-1128
  (`doi:10.1093/jrsssb/qkae011`).
- Tyron Lardy, Peter Grunwald, and Peter Harremoes (2024), *Reverse Information Projections and
  Optimal E-Statistics*, *IEEE Transactions on Information Theory* **70**(11):7616-7631
  (`doi:10.1109/tit.2024.3444458`).
- Martin Larsson, Aaditya Ramdas, and Johannes Ruf (2025), *The numeraire e-variable and reverse
  information projection*, *The Annals of Statistics* **53**(3):1015-1043
  (`doi:10.1214/24-aos2487`).
- Vladimir Vovk and Ruodu Wang (2021), *E-values: Calibration, combination and applications*,
  *The Annals of Statistics* **49**(3):1736-1754 (`doi:10.1214/20-aos2020`).
- Related Lean 4 formalizations explicitly credited and deducted: `google-deepmind/formal-papers`
  (`GrowthRateOptimality`, `PVariable`, `Calibrator`, `VilleEProcesses`, and
  `MultipleTesting/EValue`) and `facebookresearch/atlas-lean` (`MergingFunction`,
  `UniversalInference`, and `MultipleTesting/Adaptive/EValues`).
-/

set_option autoImplicit false

namespace PNP.CompositeEProcessDualityTheorem

open scoped BigOperators
open PNP.ForkConvexCompositeEProcessCore
open PNP.NumeraireRIPrSubProbDualityCore
open PNP.VovkWangEMergingAdmissibilityCore
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: Bridge 1 — Markov-Channel Data Processing for Numeraire `GROW` and `subKL` -/

/-- Image of a composite null `Pset : Set (ProbDist m)` through a Markov channel
`K : MarkovKernel m k`. -/
def pushforwardNull {m k : ℕ} (K : MarkovKernel m k) (Pset : Set (ProbDist m)) :
    Set (ProbDist k) :=
  pushforwardDist K '' Pset

/-- Adjoint Markov pullback `(K^* Y)(x) = \sum_{y < k} K(y | x) Y(y)` of an output statistic
`Y : Fin k -> ℝ` back to the input space `Fin m`. -/
def pullbackEVar {m k : ℕ} (K : MarkovKernel m k) (Y : Fin k → ℝ) (x : Fin m) : ℝ :=
  ∑ y : Fin k, K.prob x y * Y y

/-- Pushforward `(K_* R)(y) = \sum_{x < m} R(x) K(y | x)` of an arbitrary nonnegative
sub-probability weight vector `R : Fin m -> ℝ` through `K : MarkovKernel m k`. -/
def pushforwardSubMeasure {m k : ℕ} (K : MarkovKernel m k) (R : Fin m → ℝ) (y : Fin k) : ℝ :=
  ∑ x : Fin m, R x * K.prob x y

/-- Exact channel adjointness: `\sum_x R(x) (K^* Y)(x) = \sum_y (K_* R)(y) Y(y)`. -/
theorem channel_adjoint_pairing {m k : ℕ} (K : MarkovKernel m k)
    (R : Fin m → ℝ) (Y : Fin k → ℝ) :
    (∑ x : Fin m, R x * pullbackEVar K Y x) =
      ∑ y : Fin k, pushforwardSubMeasure K R y * Y y := by
  unfold pullbackEVar pushforwardSubMeasure
  calc (∑ x : Fin m, R x * ∑ y : Fin k, K.prob x y * Y y)
      = ∑ x : Fin m, ∑ y : Fin k, R x * (K.prob x y * Y y) :=
        Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    _ = ∑ y : Fin k, ∑ x : Fin m, R x * (K.prob x y * Y y) := Finset.sum_comm
    _ = ∑ y : Fin k, (∑ x : Fin m, R x * K.prob x y) * Y y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring

/-- Pulling an output e-variable `Y \in EVar(K_* Pset)` back along `K : MarkovKernel m k` yields a
valid input composite e-variable `K^* Y \in EVar(Pset)`. -/
theorem pullbackEVar_isEVar {m k : ℕ} (K : MarkovKernel m k)
    {Pset : Set (ProbDist m)} {Y : Fin k → ℝ}
    (hY : IsEVar (pushforwardNull K Pset) Y) :
    IsEVar Pset (pullbackEVar K Y) := by
  refine ⟨fun x => Finset.sum_nonneg fun y _ => mul_nonneg (K.nonneg x y) (hY.1 y), ?_⟩
  intro P hP
  rw [channel_adjoint_pairing]
  have hpush_eq : pushforwardSubMeasure K P.val = (pushforwardDist K P).val := rfl
  rw [hpush_eq]
  exact hY.2 (pushforwardDist K P) ⟨P, hP, rfl⟩

/-- Pushing any bipolar effective-null measure `R \in effectiveNull Pset` forward through a Markov
channel `K` preserves membership in `effectiveNull (pushforwardNull K Pset)`. -/
theorem pushforwardSubMeasure_mem_effectiveNull {m k : ℕ} (K : MarkovKernel m k)
    {Pset : Set (ProbDist m)} {R : Fin m → ℝ} (hR : R ∈ effectiveNull Pset) :
    pushforwardSubMeasure K R ∈ effectiveNull (pushforwardNull K Pset) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hR.1 x) (K.nonneg x y), ?_⟩
  intro Y hY
  rw [← channel_adjoint_pairing]
  exact hR.2 (pullbackEVar K Y) (pullbackEVar_isEVar K hY)

/-- **Sub-Probability Data-Processing Inequality (`subKL_data_processing`):**
Passing any probability distribution `Q : ProbDist m` and sub-probability measure `R : Fin m -> ℝ`
(`R >= 0`, `SubAbsCont Q R`) through `K : MarkovKernel m k` preserves absolute continuity and
never increases generalized sub-probability KL divergence `subKL`. -/
theorem subKL_data_processing {m k : ℕ} (K : MarkovKernel m k)
    {Q : ProbDist m} {R : Fin m → ℝ} (hR_nn : ∀ x : Fin m, 0 ≤ R x)
    (hac : SubAbsCont Q R) :
    SubAbsCont (pushforwardDist K Q) (pushforwardSubMeasure K R) ∧
    subKL (pushforwardDist K Q) (pushforwardSubMeasure K R) ≤ subKL Q R := by
  have hac_out : SubAbsCont (pushforwardDist K Q) (pushforwardSubMeasure K R) := by
    intro y hRy0
    have hall0 : ∀ x : Fin m, R x * K.prob x y = 0 := by
      intro x
      refine le_antisymm ?_ (mul_nonneg (hR_nn x) (K.nonneg x y))
      have hle := Finset.single_le_sum
        (f := fun z : Fin m => R z * K.prob z y)
        (fun z _ => mul_nonneg (hR_nn z) (K.nonneg z y)) (Finset.mem_univ x)
      unfold pushforwardSubMeasure at hRy0
      linarith
    unfold pushforwardDist
    dsimp only
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases mul_eq_zero.mp (hall0 x) with hRx0 | hK0
    · simp [hac x hRx0]
    · simp [hK0]
  refine ⟨hac_out, ?_⟩
  have hper_y : ∀ y : Fin k,
      (pushforwardDist K Q).val y *
        Real.log ((pushforwardDist K Q).val y / pushforwardSubMeasure K R y) ≤
      ∑ x : Fin m,
        (Q.val x * K.prob x y) *
          Real.log ((Q.val x * K.prob x y) / (R x * K.prob x y)) := by
    intro y
    refine log_sum_ineq Finset.univ
      (fun x => Q.val x * K.prob x y)
      (fun x => R x * K.prob x y)
      (fun x _ => mul_nonneg (Q.nonneg x) (K.nonneg x y))
      (fun x _ => mul_nonneg (hR_nn x) (K.nonneg x y))
      (fun x _ hRK0 => ?_)
    rcases mul_eq_zero.mp hRK0 with hRx0 | hK0
    · simp [hac x hRx0]
    · simp [hK0]
  have hsum_y : subKL (pushforwardDist K Q) (pushforwardSubMeasure K R) ≤
      ∑ y : Fin k, ∑ x : Fin m,
        (Q.val x * K.prob x y) *
          Real.log ((Q.val x * K.prob x y) / (R x * K.prob x y)) := by
    unfold subKL
    exact Finset.sum_le_sum fun y _ => hper_y y
  have hrhs_eq :
      (∑ y : Fin k, ∑ x : Fin m,
        (Q.val x * K.prob x y) *
          Real.log ((Q.val x * K.prob x y) / (R x * K.prob x y))) = subKL Q R := by
    rw [Finset.sum_comm]
    unfold subKL
    refine Finset.sum_congr rfl fun x _ => ?_
    have hterm : ∀ y : Fin k,
        (Q.val x * K.prob x y) *
          Real.log ((Q.val x * K.prob x y) / (R x * K.prob x y)) =
        K.prob x y * (Q.val x * Real.log (Q.val x / R x)) := by
      intro y
      by_cases hK0 : K.prob x y = 0
      · simp [hK0]
      · have hratio : (Q.val x * K.prob x y) / (R x * K.prob x y) = Q.val x / R x :=
          mul_div_mul_right (Q.val x) (R x) hK0
        rw [hratio]
        ring
    simp_rw [hterm, ← Finset.sum_mul, K.row_sum_one x, one_mul]
  linarith

/-- **Composite Numeraire / `RIPr` Data-Processing Contraction
(`composite_grow_channel_contraction`):**
For any non-degenerate composite testing problem `(Pset, Q)` and any Markov channel
`K : MarkovKernel m k`, the pushforward problem `(pushforwardNull K Pset, pushforwardDist K Q)`
is automatically non-degenerate, both numeraires `Xstar_in` and `Ystar_out` exist, and channel
processing contracts optimal log-growth and sub-probability `RIPr` divergence:
`logGrowth (pushforwardDist K Q) Ystar_out = subKL (K_* Q) P*_out <= subKL Q P*_in =
logGrowth Q Xstar_in`. -/
theorem composite_grow_channel_contraction {m k : ℕ} (K : MarkovKernel m k)
    (Pset : Set (ProbDist m)) (Q : ProbDist m)
    (hsupp : ∀ x : Fin m, 0 < Q.val x → ∃ P ∈ Pset, 0 < P.val x) :
    ∃ (Xstar : Fin m → ℝ) (Ystar : Fin k → ℝ),
      IsNumeraire Pset Q Xstar ∧
      IsNumeraire (pushforwardNull K Pset) (pushforwardDist K Q) Ystar ∧
      logGrowth (pushforwardDist K Q) Ystar =
        subKL (pushforwardDist K Q) (riprMeasure (pushforwardDist K Q) Ystar) ∧
      logGrowth Q Xstar = subKL Q (riprMeasure Q Xstar) ∧
      logGrowth (pushforwardDist K Q) Ystar ≤ logGrowth Q Xstar := by
  have hsupp_out : ∀ y : Fin k, 0 < (pushforwardDist K Q).val y →
      ∃ P' ∈ pushforwardNull K Pset, 0 < P'.val y := by
    intro y hy
    have hex_x : ∃ x : Fin m, 0 < Q.val x * K.prob x y := by
      by_contra hall
      have h0 : (pushforwardDist K Q).val y = 0 := by
        unfold pushforwardDist
        dsimp only
        refine Finset.sum_eq_zero fun x _ => ?_
        have hle : Q.val x * K.prob x y ≤ 0 := by
          by_contra hgt
          exact hall ⟨x, lt_of_not_ge hgt⟩
        exact le_antisymm hle (mul_nonneg (Q.nonneg x) (K.nonneg x y))
      linarith
    rcases hex_x with ⟨x, hx_pos⟩
    have hQx_pos : 0 < Q.val x := by
      by_contra hle
      have hQx0 : Q.val x = 0 := le_antisymm (le_of_not_gt hle) (Q.nonneg x)
      rw [hQx0, zero_mul] at hx_pos
      linarith
    have hKxy_pos : 0 < K.prob x y := by
      by_contra hle
      have hK0 : K.prob x y = 0 := le_antisymm (le_of_not_gt hle) (K.nonneg x y)
      rw [hK0, mul_zero] at hx_pos
      linarith
    obtain ⟨P, hP_mem, hPx_pos⟩ := hsupp x hQx_pos
    refine ⟨pushforwardDist K P, ⟨P, hP_mem, rfl⟩, ?_⟩
    have hterm_pos : 0 < P.val x * K.prob x y := mul_pos hPx_pos hKxy_pos
    have hsingle : P.val x * K.prob x y ≤ (pushforwardDist K P).val y :=
      Finset.single_le_sum (fun z _ => mul_nonneg (P.nonneg z) (K.nonneg z y))
        (Finset.mem_univ x)
    linarith
  obtain ⟨Xstar, hNX, hPin_eff, hac_in, hlogX, _, _, _⟩ :=
    strong_minimax_duality_ripr Pset Q hsupp
  obtain ⟨Ystar, hNY, _, _, hlogY, _, hmin_out, _⟩ :=
    strong_minimax_duality_ripr (pushforwardNull K Pset) (pushforwardDist K Q) hsupp_out
  refine ⟨Xstar, Ystar, hNX, hNY, hlogY, hlogX, ?_⟩
  rw [hlogY, hlogX]
  let Pstar_in := riprMeasure Q Xstar
  have hpush_eff :
      pushforwardSubMeasure K Pstar_in ∈ effectiveNull (pushforwardNull K Pset) :=
    pushforwardSubMeasure_mem_effectiveNull K hPin_eff
  have hdp := subKL_data_processing K hPin_eff.1 hac_in
  exact le_trans (hmin_out (pushforwardSubMeasure K Pstar_in) hpush_eff hdp.1) hdp.2

/-- **Pinsker `L1`-to-`KL` Gap Bridge on the Open-Convex Non-Attained Null
(`pinsker_open_convex_gap_bridge`):**
Combines `QuantumPinskerSDPEntropyCore.classical_pinsker_ineq` with
`NumeraireRIPrSubProbDualityCore.open_convex_null_no_attainer_witness` to quantify the positive
`L1` and `KL` separation of every member `P \in openConvexNull` from `openAlt = (1/2, 1/2)`. -/
theorem pinsker_open_convex_gap_bridge :
    (∀ P ∈ openConvexNull,
      0 < l1Dist openAlt P ∧
      (1 / 2 : ℝ) * (l1Dist openAlt P) ^ 2 ≤ klDiv openAlt P ∧
      0 < klDiv openAlt P) ∧
    (∀ δ : ℝ, 0 < δ → ∃ P ∈ openConvexNull, klDiv openAlt P < δ) := by
  have hw := open_convex_null_no_attainer_witness
  refine ⟨?_, fun δ hδ => ?_⟩
  · rintro P ⟨ε, hε0, hε_half, rfl⟩
    have hac : AbsCont openAlt (openBinDist ε hε0 hε_half) := by
      intro i h0
      fin_cases i
      · dsimp [openBinDist] at h0; linarith
      · dsimp [openBinDist] at h0; linarith
    have hl1_eq : l1Dist openAlt (openBinDist ε hε0 hε_half) = 1 - 2 * ε := by
      unfold l1Dist
      rw [Fin.sum_univ_two]
      dsimp [openAlt, openBinDist]
      have h1 : |(1 / 2 : ℝ) - (1 - ε)| = 1 / 2 - ε := by
        rw [show (1 / 2 : ℝ) - (1 - ε) = -(1 / 2 - ε) by ring, abs_neg]
        exact abs_of_pos (by linarith)
      have h2 : |(1 / 2 : ℝ) - ε| = 1 / 2 - ε := abs_of_pos (by linarith)
      rw [h1, h2]
      ring
    have hl1_pos : 0 < l1Dist openAlt (openBinDist ε hε0 hε_half) := by
      rw [hl1_eq]; linarith
    have hpin := classical_pinsker_ineq hac
    exact ⟨hl1_pos, hpin, hw.2.2.2.2.2.2.1 _ ⟨ε, hε0, hε_half, rfl⟩⟩
  · obtain ⟨P, hP, _, hlt⟩ := hw.2.2.2.2.2.2.2 δ hδ
    exact ⟨P, hP, hlt⟩

/-! ## Section 2: Bridge 2 — Allender-Strauss (`AS94`) Supermartingales & Countable Unions -/

/-- Real-valued sequential process `w \mapsto (d w : ℝ)` induced by an Allender-Strauss rational
martingale or supermartingale `d : RatMartingale`. -/
def ratToProcess (d : PNP.AS94OrderMartingaleAndPMeasureCore.RatMartingale) : Process :=
  fun w => (d w : ℝ)

/-- Every Allender-Strauss rational supermartingale `d` (`IsSuperMartingale d`) with `d [] <= 1`
is a `fairCoinLaw T` test supermartingale and a composite e-process for `{fairCoinLaw T}` at every
horizon `T : ℕ`. -/
theorem as94_superMartingale_to_eprocess
    {d : PNP.AS94OrderMartingaleAndPMeasureCore.RatMartingale}
    (hd : PNP.AS94OrderMartingaleAndPMeasureCore.IsSuperMartingale d)
    (hinit : d [] ≤ 1) (T : ℕ) :
    IsTestSupermartingale (fairCoinLaw T) (ratToProcess d) ∧
    IsCompositeEProcess ({fairCoinLaw T} : Set (FiniteTreeLaw T)) (ratToProcess d) := by
  have htsm : IsTestSupermartingale (fairCoinLaw T) (ratToProcess d) := by
    refine ⟨⟨fun w _ => by unfold ratToProcess; exact_mod_cast hd.1 w, fun w hw => ?_⟩,
      by unfold ratToProcess; exact_mod_cast hinit⟩
    have hw_le : w.length ≤ T := Nat.le_of_lt hw
    have hwf_le : (w ++ [false]).length ≤ T := by simp; omega
    have hwt_le : (w ++ [true]).length ≤ T := by simp; omega
    rw [prefixProb_fairCoinLaw T w hw_le,
      prefixProb_fairCoinLaw T (w ++ [false]) hwf_le,
      prefixProb_fairCoinLaw T (w ++ [true]) hwt_le]
    simp only [List.length_append, List.length_singleton]
    have hstep_r : (d (w ++ [false]) : ℝ) + (d (w ++ [true]) : ℝ) ≤ 2 * (d w : ℝ) := by
      exact_mod_cast hd.2 w
    unfold ratToProcess
    have hpow_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (w.length + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstep_r hpow_pos
    have hpow_rw : ((1 / 2 : ℝ) ^ (w.length + 1)) * (2 * (d w : ℝ)) =
        ((1 / 2 : ℝ) ^ w.length) * (d w : ℝ) := by
      rw [pow_succ]
      ring
    linarith
  have hcomp : IsCompositeTSM ({fairCoinLaw T} : Set (FiniteTreeLaw T)) (ratToProcess d) := by
    intro P hP
    rcases Set.mem_singleton_iff.mp hP with rfl
    exact htsm
  exact ⟨htsm, tsm_imp_compositeEProcess hcomp ⟨fairCoinLaw T, Set.mem_singleton _⟩⟩

/-- Helper: finite geometric dyadic sum `\sum_{k < m} (1/2)^{k+1} + (1/2)^m = 1` over `ℚ`. -/
private theorem rat_dyadic_tail_sum_one (m : ℕ) :
    (∑ k ∈ Finset.range m, ((1 / 2 : ℚ) ^ (k + 1))) + (1 / 2 : ℚ) ^ m = 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hhalf : ((1 / 2 : ℚ) ^ (n + 1)) + ((1 / 2 : ℚ) ^ (n + 1)) = (1 / 2 : ℚ) ^ n := by
      rw [pow_succ]
      ring
    rw [hhalf]
    exact ih

/-- **Allender-Strauss Delayed Unit & Countable-Union E-Process Bridge
(`as94_delay_and_union_eprocess_bridge`):**
1. For any countable family `d : ℕ -> RatMartingale` of exact rational martingales, every delayed
   component `delayUnitMartingale k (d k)` and the countable dyadic union `unionRatMartingale d`
   satisfy exact unit initial normalization `[] -> 1` and induce composite e-processes satisfying
   the level-`\alpha` composite Ville exceedance bound at every horizon `T`.
2. Combining two Allender-Strauss test supermartingales via `(1/2) d_1 + (1/2) d_2` coincides
   pointwise with Vovk-Wang's unique zero-preserving symmetric admissible `e`-merger
   `arithMean 2`. -/
theorem as94_delay_and_union_eprocess_bridge
    (d : ℕ → PNP.AS94OrderMartingaleAndPMeasureCore.RatMartingale)
    (hd : ∀ k : ℕ, PNP.AS94OrderMartingaleAndPMeasureCore.IsMartingale (d k)) :
    (∀ k : ℕ,
      PNP.AS94PMeasureUnionAndConservationCore.delayUnitMartingale k (d k) [] = 1) ∧
    PNP.AS94PMeasureUnionAndConservationCore.unionRatMartingale d [] = 1 ∧
    (∀ (T : ℕ) (α : ℝ), 0 < α →
      IsCompositeEProcess ({fairCoinLaw T} : Set (FiniteTreeLaw T))
        (ratToProcess (PNP.AS94PMeasureUnionAndConservationCore.unionRatMartingale d)) ∧
      ∑ x ∈ Finset.univ.filter (fun x : Path T =>
        ∃ t ≤ T, 1 / α ≤
          ratToProcess (PNP.AS94PMeasureUnionAndConservationCore.unionRatMartingale d)
            (pathPrefix x t)),
        (fairCoinLaw T).prob x ≤ α) ∧
    (∀ (d₁ d₂ : PNP.AS94OrderMartingaleAndPMeasureCore.RatMartingale) (w : List Bool),
      ratToProcess (fun u => (1 / 2 : ℚ) * d₁ u + (1 / 2 : ℚ) * d₂ u) w =
        arithMean 2 ![ratToProcess d₁ w, ratToProcess d₂ w]) := by
  have hdelay_init : ∀ k : ℕ,
      PNP.AS94PMeasureUnionAndConservationCore.delayUnitMartingale k (d k) [] = 1 := by
    intro k
    simp [PNP.AS94PMeasureUnionAndConservationCore.delayUnitMartingale]
  have hunion_init :
      PNP.AS94PMeasureUnionAndConservationCore.unionRatMartingale d [] = 1 := by
    unfold PNP.AS94PMeasureUnionAndConservationCore.unionRatMartingale
    dsimp only
    simp_rw [hdelay_init, mul_one]
    exact rat_dyadic_tail_sum_one _
  have hunion_mart :
      PNP.AS94OrderMartingaleAndPMeasureCore.IsMartingale
        (PNP.AS94PMeasureUnionAndConservationCore.unionRatMartingale d) :=
    PNP.AS94PMeasureUnionAndConservationCore.isMartingale_unionRatMartingale hd
  refine ⟨hdelay_init, hunion_init, ?_, ?_⟩
  · intro T α hα
    have hep := (as94_superMartingale_to_eprocess
      hunion_mart.isSuperMartingale hunion_init.le T).2
    exact ⟨hep, composite_ville_level_alpha hep (Set.mem_singleton _) hα⟩
  · intro d₁ d₂ w
    unfold ratToProcess arithMean
    rw [Fin.sum_univ_two]
    push_cast
    ring

/-! ## Section 3: Bridge 3 — Lutz (`Lutz97`) Dyadic Mixture Martingales as Vovk-Wang Mergers -/

/-- Helper: converting `(List.range K).map g` `.sum` over `ℚ` and casting to `ℝ` equals
`\sum_{k : Fin K} (g k.val : ℝ)`. -/
private theorem list_range_sum_rat_cast_eq_fin_sum (K : ℕ) (g : ℕ → ℚ) :
    ((((List.range K).map g).sum : ℚ) : ℝ) = ∑ k : Fin K, (g k.val : ℝ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Rat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

/-- Every Lutz delayed martingale family `(F, hF)` produces a dyadic mixture `mixMart F hF` with
exact unit initial capital `(mixMart F hF).val [] = 1`. -/
theorem lutz97_mixMart_init_one (F : ℕ → PNP.Lutz97.Martingale)
    (hF : ∀ (e : ℕ) (w : PNP.Lutz97.Word), w.length ≤ 2 ^ e → (F e).val w = 1) :
    (PNP.Lutz97.mixMart F hF).val [] = 1 := by
  change PNP.Lutz97.mixMartVal F [] = 1
  unfold PNP.Lutz97.mixMartVal
  have hF0 : (F 0).val [] = 1 := hF 0 [] (by simp)
  have hlog0 : Nat.log2 ([] : List Bool).length = 0 := by decide
  simp only [hlog0, Nat.zero_add, List.range_one, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, hF0]
  norm_num

/-- **Lutz Dyadic `mixMart` as an Explicit Vovk-Wang Admissible Simplex Affine `e`-Merger
(`lutz97_mixMart_eq_vovk_wang_affine`):**
At every prefix `w : List Bool` (with active dyadic horizon `K := Nat.log2 w.length + 1`),
`((PNP.Lutz97.mixMart F hF).val w : ℝ)` coincides identically with Vovk-Wang's admissible simplex
affine `e`-merger `affineEMerge (1 / 2^K) (fun k => 1 / 2^{k+1})` applied to the `K` active
component martingales, where the unspent tail `w0 = 2^{-K} > 0` and weights `w_k = 2^{-(k+1)}`
satisfy `w0 + \sum_{k < K} w_k = 1`. -/
theorem lutz97_mixMart_eq_vovk_wang_affine (F : ℕ → PNP.Lutz97.Martingale)
    (hF : ∀ (e : ℕ) (w : PNP.Lutz97.Word), w.length ≤ 2 ^ e → (F e).val w = 1)
    (w : List Bool) :
    let K : ℕ := Nat.log2 w.length + 1
    let w₀ : ℝ := (1 / 2 : ℝ) ^ K
    let weights : Fin K → ℝ := fun k => (1 / 2 : ℝ) ^ (k.val + 1)
    0 < w₀ ∧
    (∀ k : Fin K, 0 < weights k) ∧
    w₀ + ∑ k : Fin K, weights k = 1 ∧
    IsAdmissibleEMerging (affineEMerge w₀ weights) ∧
    (((PNP.Lutz97.mixMart F hF).val w : ℚ) : ℝ) =
      affineEMerge w₀ weights (fun k : Fin K => (((F k.val).val w : ℚ) : ℝ)) := by
  intro K w₀ weights
  have hw₀_pos : 0 < w₀ := by dsimp [w₀]; positivity
  have hw_pos : ∀ k : Fin K, 0 < weights k := fun k => by dsimp [weights]; positivity
  have hsum_one : w₀ + ∑ k : Fin K, weights k = 1 := by
    have hq := rat_dyadic_tail_sum_one K
    have hr : ((((∑ k ∈ Finset.range K, ((1 / 2 : ℚ) ^ (k + 1))) +
        (1 / 2 : ℚ) ^ K) : ℚ) : ℝ) = 1 := by
      exact_mod_cast hq
    rw [Rat.cast_add, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range] at hr
    dsimp [w₀, weights]
    have hcast_pow : ∀ m : ℕ, (((1 / 2 : ℚ) ^ m : ℚ) : ℝ) = (1 / 2 : ℝ) ^ m := by
      intro m; push_cast; rfl
    simp_rw [hcast_pow] at hr
    linarith
  refine ⟨hw₀_pos, hw_pos, hsum_one,
    affineEMerge_isAdmissible hw₀_pos.le (fun k => (hw_pos k).le) hsum_one, ?_⟩
  change ((PNP.Lutz97.mixMartVal F w : ℚ) : ℝ) = _
  unfold PNP.Lutz97.mixMartVal affineEMerge
  dsimp only
  rw [Rat.cast_add, list_range_sum_rat_cast_eq_fin_sum K]
  have htail_eq : (((1 : ℚ) / ((2 ^ K : ℕ) : ℚ) : ℚ) : ℝ) = w₀ := by
    dsimp [w₀]
    push_cast
    simp only [one_div, inv_pow]
  have hsum_eq :
      (∑ k : Fin K, ((((F k.val).val w / ((2 ^ (k.val + 1) : ℕ) : ℚ)) : ℚ) : ℝ)) =
      ∑ k : Fin K, weights k * (((F k.val).val w : ℚ) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [weights]
    push_cast
    rw [div_eq_inv_mul]
    simp only [one_div, inv_pow]
  rw [htail_eq, hsum_eq, add_comm]

/-- Every Lutz martingale `M : PNP.Lutz97.Martingale` with `M.val [] <= 1` (and in particular
`mixMart F hF`) induces a `fairCoinLaw T` test supermartingale and composite e-process at every
finite horizon `T : ℕ`. -/
theorem lutz97_mixMart_eprocess_bridge (F : ℕ → PNP.Lutz97.Martingale)
    (hF : ∀ (e : ℕ) (w : PNP.Lutz97.Word), w.length ≤ 2 ^ e → (F e).val w = 1)
    (T : ℕ) :
    let proc : Process := fun w => (((PNP.Lutz97.mixMart F hF).val w : ℚ) : ℝ)
    IsTestSupermartingale (fairCoinLaw T) proc ∧
    IsCompositeEProcess ({fairCoinLaw T} : Set (FiniteTreeLaw T)) proc := by
  let M := PNP.Lutz97.mixMart F hF
  have hd_as94 : PNP.AS94OrderMartingaleAndPMeasureCore.IsSuperMartingale M.val :=
    ⟨M.nonneg, fun w => (M.fair w).le⟩
  have hinit : M.val [] ≤ 1 := (lutz97_mixMart_init_one F hF).le
  exact as94_superMartingale_to_eprocess hd_as94 hinit T

/-! ## Section 4: Unconditional Peano-Free Master Composite E-Process & RIPr Duality Synthesis -/

/-- **Unconditional Peano-Free Master Theorem (`composite_eprocess_duality_master_theorem`):**
Synthesizes all four pillars with **zero** arithmetic-consistency hypotheses:
1. **Composite E-Process vs. Test Supermartingale Duality & `2.0x` Gap (`RRLK '22`, `RLKR '23`,
   `RGVS '23`):** Fork-convex hull `TSM` invariance, Snell-envelope composite Ville characterization,
   and exact `2.0x` (`8/3` vs `4/3`) separation between `IsCompositeEProcess` and `IsCompositeTSM`.
2. **Universal Numeraire & Sub-Probability `RIPr` Minimax Duality (`GdHK '24`, `LGH '24`,
   `LRR '25`):** Unconditional numeraire existence and strong minimax `subKL` duality, paired with
   both the strict sub-probability witness `\sum_i P*_i = 1/2 < 1` and the open-convex binary null
   witness where no `p_0 \in openConvexNull` attains `\inf_P D_{KL}(Q \| P) = 0`.
3. **Vovk-Wang `e`-Merging & `ie`-Merging Admissibility (`VW '21`):** Essential uniqueness of
   `arithMean K` (`M_K`), strict inadmissibility of `geomMean K` and `harmMean K` (`K >= 2`),
   product failure under dependence, and admissibility of every U-statistic `uStat K n` (`n <= K`).
4. **Cross-Trunk Bridges (`QuantumPinsker`, `AS94`, `Lutz97`):** Markov-channel `GROW`/`subKL`
   contraction, Allender-Strauss countable-union e-processes, and Lutz `mixMart` simplex-affine
   `e`-merging. -/
theorem composite_eprocess_duality_master_theorem :
    -- (1) Fork-convex TSM invariance, Snell composite Ville duality, and exact `2.0x` (`8/3` vs `4/3`) gap:
    ((∀ {T : ℕ} (Pset : Set (FiniteTreeLaw T)) (M : Process),
        IsCompositeTSM Pset M ↔ IsCompositeTSM (fun R => ForkConvexHull Pset R) M) ∧
      (∀ {T : ℕ} (Pset : Set (FiniteTreeLaw T)) (E : Process),
        (∀ w : List Bool, w.length ≤ T → 0 ≤ E w) →
        (IsCompositeEProcess Pset E ↔ ∀ P ∈ Pset, snellEnv P E [] ≤ 1)) ∧
      (IsCompositeEProcess sepNull sepEProc ∧
        expect sepAlt (fun x => sepEProc (List.ofFn x)) = 8 / 3 ∧
        (∀ M : Process, IsCompositeTSM sepNull M →
          expect sepAlt (fun x => M (List.ofFn x)) ≤ 4 / 3))) ∧
    -- (2) Unconditional numeraire / sub-probability RIPr minimax duality + strict `1/2` & open-convex witnesses:
    ((∀ {m : ℕ} (Pset : Set (ProbDist m)) (Q : ProbDist m),
        (∀ i : Fin m, 0 < Q.val i → ∃ P ∈ Pset, 0 < P.val i) →
        ∃ Xstar : Fin m → ℝ,
          IsNumeraire Pset Q Xstar ∧
          riprMeasure Q Xstar ∈ effectiveNull Pset ∧
          logGrowth Q Xstar = subKL Q (riprMeasure Q Xstar)) ∧
      (∑ i : Fin 3, riprMeasure ripr3Alt ripr3Numeraire i = 1 / 2) ∧
      ((∀ P ∈ openConvexNull, 0 < klDiv openAlt P) ∧
        (∀ δ : ℝ, 0 < δ → ∃ P ∈ openConvexNull, klDiv openAlt P < δ))) ∧
    -- (3) Vovk-Wang `M_K` essential uniqueness, GM/HM inadmissibility, and `U_n` `ie`-admissibility:
    ((∀ {K : ℕ}, 0 < K → ∀ F : (Fin K → ℝ) → ℝ,
        IsSymmetricMerging F → IsAdmissibleEMerging F → F 0 = 0 →
        ∀ e : Fin K → ℝ, IsNonnegVec e → F e = arithMean K e) ∧
      (∀ {K : ℕ}, 2 ≤ K →
        IsEMerging (geomMean K) ∧ IsEMerging (harmMean K) ∧
        ¬IsAdmissibleEMerging (geomMean K) ∧ ¬IsAdmissibleEMerging (harmMean K) ∧
        ¬IsEMerging (prodMerge K)) ∧
      (∀ {K n : ℕ}, n ≤ K →
        IsSymmetricMerging (uStat K n) ∧ IsAdmissibleIEMerging (uStat K n))) ∧
    -- (4) Cross-trunk Markov-channel contraction, AS94 union e-processes, and Lutz97 `mixMart` bridge:
    ((∀ {m k : ℕ} (K : MarkovKernel m k) (Pset : Set (ProbDist m)) (Q : ProbDist m),
        (∀ x : Fin m, 0 < Q.val x → ∃ P ∈ Pset, 0 < P.val x) →
        ∃ (Xstar : Fin m → ℝ) (Ystar : Fin k → ℝ),
          IsNumeraire Pset Q Xstar ∧
          IsNumeraire (pushforwardNull K Pset) (pushforwardDist K Q) Ystar ∧
          logGrowth (pushforwardDist K Q) Ystar ≤ logGrowth Q Xstar) ∧
      (∀ (d : ℕ → PNP.AS94OrderMartingaleAndPMeasureCore.RatMartingale),
        (∀ k : ℕ, PNP.AS94OrderMartingaleAndPMeasureCore.IsMartingale (d k)) →
        ∀ T : ℕ, IsCompositeEProcess ({fairCoinLaw T} : Set (FiniteTreeLaw T))
          (ratToProcess (PNP.AS94PMeasureUnionAndConservationCore.unionRatMartingale d))) ∧
      (∀ (F : ℕ → PNP.Lutz97.Martingale)
        (hF : ∀ (e : ℕ) (w : PNP.Lutz97.Word), w.length ≤ 2 ^ e → (F e).val w = 1) (T : ℕ),
        (PNP.Lutz97.mixMart F hF).val [] = 1 ∧
        IsCompositeEProcess ({fairCoinLaw T} : Set (FiniteTreeLaw T))
          (fun w => (((PNP.Lutz97.mixMart F hF).val w : ℚ) : ℝ)))) := by
  have hsep := exact_two_x_eprocess_tsm_separation
  have hhalf := strict_subprob_ripr_half_witness
  have hopen := pinsker_open_convex_gap_bridge
  refine ⟨⟨fun Pset M => isCompositeTSM_iff_forkConvexHull Pset M,
      fun Pset E hE => composite_ville_duality_snell hE,
      ⟨hsep.1, hsep.2.1, hsep.2.2.2.2.2.1⟩⟩,
    ⟨fun Pset Q hsupp => by
        obtain ⟨Xstar, hN, hPstar, _, hlog, _, _, _⟩ := strong_minimax_duality_ripr Pset Q hsupp
        exact ⟨Xstar, hN, hPstar, hlog⟩,
      hhalf.2.2.1,
      ⟨fun P hP => (hopen.1 P hP).2.2, hopen.2⟩⟩,
    ⟨fun hK F hsym hadm h0 =>
        arithMean_unique_zero_preserving_symmetric_admissible hK hsym hadm h0,
      fun hK => by
        have hgh := geomMean_and_harmMean_isEMerging_but_inadmissible hK
        exact ⟨hgh.1, hgh.2.1, hgh.2.2.1, hgh.2.2.2, prodMerge_not_isEMerging hK⟩,
      fun hn => uStat_isSymmetric_and_admissibleIEMerging hn⟩,
    ⟨fun K Pset Q hsupp => by
        obtain ⟨Xstar, Ystar, hNX, hNY, _, _, hle⟩ :=
          composite_grow_channel_contraction K Pset Q hsupp
        exact ⟨Xstar, Ystar, hNX, hNY, hle⟩,
      fun d hd T => ((as94_delay_and_union_eprocess_bridge d hd).2.2.1 T 1 zero_lt_one).1,
      fun F hF T => ⟨lutz97_mixMart_init_one F hF,
        (lutz97_mixMart_eprocess_bridge F hF T).2⟩⟩⟩

/-! ## Section 5: Strictly Isolated Optional Peano-Conditional Grand Barrier Capstone -/

/-- **Optional Grand Barrier Capstone (`composite_eprocess_grand_barrier_capstone`):**
The **sole** declaration in this four-module batch assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the completely unconditional
composite e-process / numeraire `RIPr` / Vovk-Wang duality synthesis with the repository's
constructive non-uniform Shannon circuit lower bound (`diagonalHardLang ∉ InPPoly`) and the
relativization / natural-proofs / indirect-diagonalization four-barrier synthesis in
`PNP.GrandBarrierSynthesis`. -/
theorem composite_eprocess_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Full unconditional composite e-process, numeraire `RIPr`, and Vovk-Wang duality synthesis:
    (IsCompositeEProcess sepNull sepEProc ∧
      expect sepAlt (fun x => sepEProc (List.ofFn x)) = 8 / 3 ∧
      (∀ M : Process, IsCompositeTSM sepNull M →
        expect sepAlt (fun x => M (List.ofFn x)) ≤ 4 / 3) ∧
      (∑ i : Fin 3, riprMeasure ripr3Alt ripr3Numeraire i = 1 / 2) ∧
      (∀ P ∈ openConvexNull, 0 < klDiv openAlt P) ∧
      (∀ {K : ℕ}, 0 < K → ∀ F : (Fin K → ℝ) → ℝ,
        IsSymmetricMerging F → IsAdmissibleEMerging F → F 0 = 0 →
        ∀ e : Fin K → ℝ, IsNonnegVec e → F e = arithMean K e)) ∧
    -- (B) Constructive non-uniform circuit lower bound (`[propext, Quot.sound]`):
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (C) Relativization vs. white-box non-extensionality & Razborov-Rudich anti-largeness (`GrandBarrierSynthesis`):
    ((∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) := by
  have hm := composite_eprocess_duality_master_theorem
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hm.1.2.2.1, hm.1.2.2.2.1, hm.1.2.2.2.2, hm.2.1.2.1, hm.2.1.2.2.1, hm.2.2.1.1⟩,
    hcore.2.1,
    ⟨hbar.1.1.2.2.2.2.2.1, hbar.2.1.2⟩⟩

end PNP.CompositeEProcessDualityTheorem
