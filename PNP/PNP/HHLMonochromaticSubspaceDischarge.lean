/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SandersBogolyubovRuzsaTheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Unconditional Hatami–Hosseini–Lovett Monochromatic Subspace & `PDT(f) ≤ O(D^{cc}(f ∘ ⊕)⁶)`

This module proves the Hatami–Hosseini–Lovett (*FOCS 2016*, `doi:10.1109/focs.2016.38`; *SIAM J.
Comput.* 47(1):208–217, 2018, `doi:10.1137/17m1136869`) monochromatic affine-subspace extraction
theorem unconditionally from Sanders' quasi-polynomial Bogolyubov–Ruzsa engine
(`PNP.SandersBogolyubovRuzsaTheorem`), **directly discharging**
`PNP.HHLXORProtocolToPDTReduction.HHLMonoSubspaceSpec` and deriving the **unconditional**
polynomial equivalence `PDT(f) ≤ O(D^{cc}(f ∘ ⊕)⁶)`:

1. **Sharp Pinsker / KL Inequality (`pinsker_kl_lower_bound`):**
   - Proves the pointwise inequality `3 (x - 1)² / (2 (x + 2)) ≤ x ln x - x + 1` for all `x ≥ 0`
     via elementary derivative monotonicity (`monotoneOn_of_deriv_nonneg`), and deduces via
     Cauchy–Schwarz that every nonnegative finite random variable `Z` with `𝔼[Z] = 1` satisfies
     `(𝔼[|Z - 1|])² / 2 ≤ 𝔼[Z ln Z]`.
2. **Protocol Rectangle-Partition Entropy & Coset Entropy Drop (`entropy_drop_of_biased_coset`):**
   - Defines Shannon entropy `rectPartitionEntropy P` of any disjoint monochromatic rectangle
     partition `P : MonoRectPartition (xorLift h)` (`0 ≤ H(P) ≤ ln(P.size) ≤ c`).
   - Proves the exact coset-averaging entropy decomposition
     `H(P) - 𝔼_{w₀, w'₀}[H(P|_{w₀, w'₀})] = ∑_i p_i (𝔼[U_i ln U_i] + 𝔼[W_i ln W_i])`.
   - Combines the nonnegative product inequality `1 - u w ≤ |u - 1| + |w - 1|` with Pinsker's
     inequality to prove that whenever `Pr[h = b₀] ≥ 1/2` and a coset `a₀ + V` satisfies
     `Pr_{v ∈ V}[h(a₀ ⊕ v) = b₀] ≤ 1/4`, there exist coset shifts `(w₀, w'₀)` with
     `H(P|_{w₀, w'₀}) ≤ H(P) - 1 / 64`.
3. **Unconditional Monochromatic Affine-Coset Extraction (`hhl_mono_subspace_spec_holds`):**
   - For any non-constant `h` with `HasCCCost (xorLift h) c`, extracts a minority-color
     monochromatic rectangle of density `≥ 2^{-(2c+1)}` (`nonconst_minority_margin_lb`), applies
     `sanders_dense_coset_of_sumset_subset` (codimension `≤ O(c⁴)`), and iterates the `1 / 64`
     entropy drop at most `64 c` times to prove
     `hhl_mono_subspace_spec_holds : HHLMonoSubspaceSpec hhlMonoConst`.
4. **Unconditional `PDT(f) ≤ O(D^{cc}(f ∘ ⊕)⁶)` Discharge (`hhl18_unconditional_pdt_le_pow6`):**
   - Directly invokes live `PNP.HHLXORProtocolToPDTReduction.hhl_pdt_le_pow6_of_monoSubspace` on
     `hhl_mono_subspace_spec_holds` to prove unconditionally:
     `HasCCCost (xorLift f) c → HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6)`,
     together with the two-sided equivalence and exponential Fourier-sparsity lower bound from
     `PDT` lower bounds.

## References & Prior Formalization Credit

- Hamed Hatami, Kaave Hosseini, and Shachar Lovett (2016 / 2018), *Structure of Protocols for XOR
  Functions*, *FOCS 2016*, pp. 282–288, `doi:10.1109/focs.2016.38`; *SIAM J. Comput.*
  47(1):208–217 (2018), `doi:10.1137/17m1136869`.
- Tom Sanders (2012), *On the Bogolyubov–Ruzsa lemma*, *Anal. PDE* 5(3):627–655,
  `doi:10.2140/apde.2012.5.627`.
- Ernie Croot and Olof Sisask (2010), *A Probabilistic Technique for Finding Almost-Periods of
  Convolutions*, *Geom. Funct. Anal.* 20(6):1367–1396, `doi:10.1007/s00039-010-0101-8`.
- Prior Lean 4 work credited: https://github.com/google-deepmind/formal-papers
  (`CrootSisask.lean` and `FreimanRuzsa.lean`), https://github.com/facebookresearch/atlas-lean
  (`Freiman.lean` over `ZMod N`), and https://github.com/cslib-community/cslib-frontier
  (`XORLogRank.lean`, Tsang–Wong–Xie–Zhang `O(√s log s)` PDT). Here we directly discharge the live
  open specifications `PNP.HHLXORProtocolToPDTReduction.{SandersBogolyubovSpec, HHLMonoSubspaceSpec}`
  via Sanders' `O(log⁴(1/α))` Bogolyubov–Ruzsa theorem and Croot–Sisask `L^p` almost-periodicity,
  obtaining the unconditional `PDT(f) ≤ O(D^{cc}(f ∘ ⊕)^6)` theorem via
  `hhl_pdt_le_pow6_of_monoSubspace`.
-/

namespace PNP.HHLMonochromaticSubspaceDischarge

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore
  (HasCCCost MonoRect MonoRectPartition rectPartition_le_two_pow_ccCost)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod zmodToVec vecZMod_xor vecZMod_injective vecXor_comm vecXor_assoc
    vecXor_self vecXor_zero_left vecXor_zero_right card_assignment walshCharF_zero_left
    fourierCoeff boolZeroOne boolSign fourierSparsity xorLift xorMatrix
    xorMatrix_rank_eq_fourierSparsity HasPDTDepth hasCCCost_xorLift_le_two_mul_pdt
    fourierSparsity_le_two_pow_ccCost log2_fourierSparsity_le_ccCost)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim subspaceDim_add_subspaceCodim subspaceLinearEquiv
    subspaceEmbed subspaceEmbed_xor cosetRep subspaceSplitEquiv sum_over_affine_cosets
    restrictFn fourierCoeff_boolZeroOne_zero_bounds)
open PNP.HHLXORProtocolToPDTReduction
  (SandersBogolyubovSpec HHLMonoSubspaceSpec hasCCCost_restrictFn nonconst_minority_margin_lb
    hhl_pdt_le_pow6_of_monoSubspace hhl_two_sided_equivalence)
open PNP.CrootSisaskAlmostPeriodCore (supportFinset fourierCoeff_boolZeroOne_zero_eq_card)
open PNP.SandersBogolyubovRuzsaTheorem
  (sandersConst sanders_bogolyubov_spec_holds sanders_dense_coset_of_sumset_subset)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Per-step codimension constant `16 * sandersConst` in the HHL entropy-reduction step. -/
def hhlStepConst : Nat := 16 * sandersConst

/-- Explicit constant `C_H = 64 * hhlStepConst` in `HHLMonoSubspaceSpec`. -/
def hhlMonoConst : Nat := 64 * hhlStepConst

/-! ## Section 1: Sharp Pinsker / KL Inequality & Product Deviation Bound -/

/-- Elementary pointwise nonnegative product bound:
`1 - u * w ≤ |u - 1| + |w - 1|` for all `u ≥ 0` and `w ≥ 0`. -/
theorem one_sub_mul_le_abs_add_abs {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    1 - u * w ≤ |u - 1| + |w - 1| := by
  by_cases hu1 : u ≤ 1 <;> by_cases hw1 : w ≤ 1
  · have ha : |u - 1| = 1 - u := by rw [abs_of_nonpos (by linarith)]; ring
    have hb : |w - 1| = 1 - w := by rw [abs_of_nonpos (by linarith)]; ring
    rw [ha, hb]
    nlinarith
  · have ha : |u - 1| = 1 - u := by rw [abs_of_nonpos (by linarith)]; ring
    have hb : 0 ≤ |w - 1| := abs_nonneg _
    rw [ha]
    nlinarith
  · have hb : |w - 1| = 1 - w := by rw [abs_of_nonpos (by linarith)]; ring
    have ha : 0 ≤ |u - 1| := abs_nonneg _
    rw [hb]
    nlinarith
  · have ha : 0 ≤ |u - 1| := abs_nonneg _
    have hb : 0 ≤ |w - 1| := abs_nonneg _
    nlinarith

/-- Sharp pointwise KL lower bound: `3 (x - 1)² / (2 (x + 2)) ≤ x ln x - x + 1` for all `x ≥ 0`. -/
theorem kl_pointwise_lb {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 / (2 * (x + 2)) ≤ x * Real.log x - x + 1 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; norm_num
  · let g : ℝ → ℝ := fun t => t * Real.log t - t + 1 - 3 * (t - 1) ^ 2 / (2 * (t + 2))
    let g' : ℝ → ℝ := fun t => Real.log t - 3 / 2 + 27 / (2 * (t + 2) ^ 2)
    have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := by
      intro t ht
      have htne : t ≠ 0 := ht.ne'
      have ht2ne : t + 2 ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun s : ℝ => s * Real.log s - s + 1) (Real.log t) t := by
        have hmul : HasDerivAt (fun s : ℝ => s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_log htne)
        have hsub : HasDerivAt (fun s : ℝ => s * Real.log s - s)
            (1 * Real.log t + t * t⁻¹ - 1) t :=
          hmul.sub (hasDerivAt_id t)
        have hadd : HasDerivAt (fun s : ℝ => s * Real.log s - s + 1)
            (1 * Real.log t + t * t⁻¹ - 1) t :=
          hsub.add_const (1 : ℝ)
        exact hadd.congr_deriv (by field_simp [htne]; ring)
      have hd2 : HasDerivAt (fun s : ℝ => 3 * (s - 1) ^ 2 / (2 * (s + 2)))
          (3 / 2 - 27 / (2 * (t + 2) ^ 2)) t := by
        have hrew : (fun s : ℝ => 3 * (s - 1) ^ 2 / (2 * (s + 2))) =ᶠ[nhds t]
            (fun s : ℝ => (3 / 2 : ℝ) * (s - 4) + (27 / 2 : ℝ) * (s + 2)⁻¹) := by
          filter_upwards [eventually_ne_nhds (show t ≠ -2 by linarith)] with s hs
          have hs2 : s + 2 ≠ 0 := by intro h; apply hs; linarith
          field_simp [hs2]
          ring
        have hlin : HasDerivAt (fun s : ℝ => (3 / 2 : ℝ) * (s - 4)) (3 / 2 : ℝ) t := by
          simpa using ((hasDerivAt_id t).sub_const (4 : ℝ)).const_mul (3 / 2 : ℝ)
        have hinv : HasDerivAt (fun s : ℝ => (27 / 2 : ℝ) * (s + 2)⁻¹)
            ((27 / 2 : ℝ) * (-(1 : ℝ) / (t + 2) ^ 2)) t := by
          have h1 : HasDerivAt (fun s : ℝ => (s + 2)⁻¹) (-(1 : ℝ) / (t + 2) ^ 2) t :=
            ((hasDerivAt_id t).add_const (2 : ℝ)).inv ht2ne
          exact h1.const_mul (27 / 2 : ℝ)
        have hsum := hlin.add hinv
        refine hsum.congr_of_eventuallyEq hrew |>.congr_deriv ?_
        field_simp [ht2ne]
        ring
      convert hd1.sub hd2 using 1
      dsimp only [g']
      ring
    have hg'_deriv : ∀ t : ℝ, 0 < t →
        HasDerivAt g' (1 / t - 27 / (t + 2) ^ 3) t := by
      intro t ht
      have htne : t ≠ 0 := ht.ne'
      have ht2ne : t + 2 ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun s : ℝ => Real.log s - 3 / 2) (t⁻¹) t := by
        simpa using (Real.hasDerivAt_log htne).sub_const (3 / 2 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ => (27 / 2 : ℝ) * ((s + 2) ^ 2)⁻¹)
          (-(27 : ℝ) / (t + 2) ^ 3) t := by
        have hlin : HasDerivAt (fun s : ℝ => s + 2) 1 t :=
          (hasDerivAt_id t).add_const (2 : ℝ)
        have hsq : HasDerivAt (fun s : ℝ => (s + 2) ^ 2) (2 * (t + 2)) t := by
          have hfun : (fun s : ℝ => (s + 2) ^ 2) = fun s => (s + 2) * (s + 2) := by
            funext s; ring
          rw [hfun]
          exact (hlin.mul hlin).congr_deriv (by ring)
        have hinv := hsq.inv (pow_ne_zero 2 ht2ne)
        have hm := hinv.const_mul (27 / 2 : ℝ)
        refine hm.congr_deriv ?_
        field_simp [ht2ne]
      have heq : g' = fun s => (Real.log s - 3 / 2) + (27 / 2 : ℝ) * ((s + 2) ^ 2)⁻¹ := by
        funext s; dsimp only [g']; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [heq]
      exact (hd1.add hd2).congr_deriv (by rw [one_div]; ring)
    have hg'_mono : MonotoneOn g' (Set.Ioi (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
      · exact fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg'_deriv t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htpos : 0 < t := by simpa [interior_Ioi] using ht
        rw [(hg'_deriv t htpos).deriv]
        have hnum : (t + 2) ^ 3 - 27 * t = (t - 1) ^ 2 * (t + 8) := by ring
        have hpos : 0 < t * (t + 2) ^ 3 := by positivity
        rw [div_sub_div _ _ htpos.ne' (by positivity), one_mul, div_nonneg_iff]
        left
        refine ⟨?_, hpos.le⟩
        rw [mul_comm t 27, hnum]; positivity
    have hg'_one : g' 1 = 0 := by dsimp only [g']; norm_num
    have hg_one : g 1 = 0 := by dsimp only [g]; norm_num
    have hg_ge0 : 0 ≤ g x := by
      by_cases hx1 : x ≤ 1
      · have hanti : AntitoneOn g (Set.Ioc (0 : ℝ) 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ioc (0 : ℝ) 1) ?_ ?_ ?_
          · exact fun t ht => (hg_deriv t ht.1).continuousAt.continuousWithinAt
          · intro t ht
            have htpos : 0 < t := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 1).1
            exact (hg_deriv t htpos).differentiableAt.differentiableWithinAt
          · intro t ht
            have htoo : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioc] using ht
            rw [(hg_deriv t htoo.1).deriv]
            have := hg'_mono htoo.1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) htoo.2.le
            linarith [hg'_one]
        have := hanti ⟨hxpos, hx1⟩ ⟨by norm_num, le_refl 1⟩ hx1
        linarith [hg_one]
      · have hxge1 : 1 ≤ x := le_of_not_ge hx1
        have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) ?_ ?_ ?_
          · exact fun t ht => (hg_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
          · intro t ht
            have ht1 : 1 < t := by simpa [interior_Ici] using ht
            exact (hg_deriv t (by linarith)).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht1 : 1 < t := by simpa [interior_Ici] using ht
            rw [(hg_deriv t (by linarith)).deriv]
            have := hg'_mono (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
              (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < t)) ht1.le
            linarith [hg'_one]
        have := hmono (Set.mem_Ici.mpr (le_refl 1)) hxge1 hxge1
        linarith [hg_one]
    dsimp only [g] at hg_ge0
    linarith

/-- **Sharp Pinsker / KL Divergence Lower Bound (`pinsker_kl_lower_bound`):**
For any finite nonempty index type `ι` and `Z : ι → ℝ` with `∀ i, 0 ≤ Z i` and
`(|ι| : ℝ)⁻¹ * ∑ i, Z i = 1`, we have
`(((|ι| : ℝ)⁻¹ * ∑ i, |Z i - 1|) ^ 2) / 2 ≤ (|ι| : ℝ)⁻¹ * ∑ i, Z i * Real.log (Z i)`. -/
theorem pinsker_kl_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι] (Z : ι → ℝ)
    (hZ0 : ∀ i : ι, 0 ≤ Z i)
    (hZ1 : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Z i = 1) :
    (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |Z i - 1|) ^ 2) / 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Z i * Real.log (Z i) := by
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hsumZ : ∑ i : ι, Z i = (Fintype.card ι : ℝ) := by
    have hm := congrArg ((Fintype.card ι : ℝ) * ·) hZ1
    rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, mul_one] at hm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => |Z i - 1| / Real.sqrt (Z i + 2)) (fun i => Real.sqrt (Z i + 2))
  have hlhs_eq : ∑ i : ι, (|Z i - 1| / Real.sqrt (Z i + 2)) * Real.sqrt (Z i + 2) =
      ∑ i : ι, |Z i - 1| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : 0 < Real.sqrt (Z i + 2) := Real.sqrt_pos.mpr (by linarith [hZ0 i])
    exact div_mul_cancel₀ _ hpos.ne'
  have hrhs1 : ∑ i : ι, (|Z i - 1| / Real.sqrt (Z i + 2)) ^ 2 =
      ∑ i : ι, (Z i - 1) ^ 2 / (Z i + 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (by linarith [hZ0 i])]
  have hrhs2 : ∑ i : ι, Real.sqrt (Z i + 2) ^ 2 = 3 * (Fintype.card ι : ℝ) := by
    have hsq : ∀ i : ι, Real.sqrt (Z i + 2) ^ 2 = Z i + 2 :=
      fun i => Real.sq_sqrt (by linarith [hZ0 i])
    simp_rw [hsq, Finset.sum_add_distrib, hsumZ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hlhs_eq, hrhs1, hrhs2] at hcs
  have hkl_sum : (3 / 2 : ℝ) * ∑ i : ι, (Z i - 1) ^ 2 / (Z i + 2) ≤
      ∑ i : ι, Z i * Real.log (Z i) := by
    have hpt : ∑ i : ι, 3 * (Z i - 1) ^ 2 / (2 * (Z i + 2)) ≤
        ∑ i : ι, (Z i * Real.log (Z i) - Z i + 1) :=
      Finset.sum_le_sum fun i _ => kl_pointwise_lb (hZ0 i)
    have hrew1 : ∑ i : ι, 3 * (Z i - 1) ^ 2 / (2 * (Z i + 2)) =
        (3 / 2 : ℝ) * ∑ i : ι, (Z i - 1) ^ 2 / (Z i + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    have hrew2 : ∑ i : ι, (Z i * Real.log (Z i) - Z i + 1) =
        ∑ i : ι, Z i * Real.log (Z i) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumZ, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    linarith
  have hcomb : (∑ i : ι, |Z i - 1|) ^ 2 ≤ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, Z i * Real.log (Z i) := by
    nlinarith [hcs, hkl_sum, hNpos]
  rw [mul_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hN2pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hN2pos.le)
  have hl : ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (∑ i : ι, |Z i - 1|) ^ 2 =
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i : ι, |Z i - 1|) ^ 2 := by rw [inv_pow]
  have hr : ((Fintype.card ι : ℝ) ^ 2)⁻¹ * (2 * (Fintype.card ι : ℝ) * ∑ i : ι, Z i * Real.log (Z i)) =
      (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, Z i * Real.log (Z i)) * 2 := by
    field_simp [hNpos.ne']
  linarith

/-! ## Section 2: Rectangle-Partition Entropy, Coset Restriction, & Entropy Drop -/

/-- Probability mass `p(r) = α_r * β_r` of a monochromatic rectangle `r` over `𝔽₂^m × 𝔽₂^m`. -/
noncomputable def rectProb {m : Nat} (r : MonoRect (Assignment m) (Assignment m) Bool) : ℝ :=
  fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m) *
    fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero m)

/-- Shannon entropy `H(P) = ∑_i (-p_i ln p_i)` (in nats) of a rectangle partition `P`. -/
noncomputable def rectPartitionEntropy {m : Nat} {h : Assignment m → Bool}
    (P : MonoRectPartition (xorLift h)) : ℝ :=
  ∑ i : Fin P.parts.length, -(rectProb (P.parts[i.1]'i.2) * Real.log (rectProb (P.parts[i.1]'i.2)))

/-- Every rectangle probability lies in `[0, 1]`. -/
theorem rectProb_bounds {m : Nat} (r : MonoRect (Assignment m) (Assignment m) Bool) :
    0 ≤ rectProb r ∧ rectProb r ≤ 1 := by
  have hA := fourierCoeff_boolZeroOne_zero_bounds r.A
  have hB := fourierCoeff_boolZeroOne_zero_bounds r.B
  dsimp only [rectProb]
  exact ⟨mul_nonneg hA.1 hB.1, by nlinarith⟩

/-- Exact probability formula `p(r) = 2^{-2m} ∑_{x, y} 1_{r.mem x y}`. -/
theorem rectProb_eq_avg {m : Nat} (r : MonoRect (Assignment m) (Assignment m) Bool) :
    rectProb r = (2 ^ (2 * m) : ℝ)⁻¹ * ∑ x : Assignment m, ∑ y : Assignment m,
      if r.mem x y = true then (1 : ℝ) else 0 := by
  dsimp only [rectProb, fourierCoeff, boolZeroOne]
  simp only [walshCharF_zero_left, mul_one]
  have hprod : (∑ x : Assignment m, if r.A x = true then (1 : ℝ) else 0) *
      (∑ y : Assignment m, if r.B y = true then (1 : ℝ) else 0) =
      ∑ x : Assignment m, ∑ y : Assignment m,
        if r.mem x y = true then (1 : ℝ) else 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [MonoRect.mem]
    rcases Bool.eq_false_or_eq_true (r.A x) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (r.B y) with hb | hb <;> simp [ha, hb]
  have h2m : (2 ^ (2 * m) : ℝ)⁻¹ = (2 ^ m : ℝ)⁻¹ * (2 ^ m : ℝ)⁻¹ := by
    rw [two_mul, pow_add, mul_inv]
  rw [h2m, ← hprod]
  ring

/-- The probabilities of rectangles in a disjoint partition `P` sum to `1`. -/
theorem sum_rectProb_eq_one {m : Nat} {h : Assignment m → Bool}
    (P : MonoRectPartition (xorLift h)) :
    ∑ i : Fin P.parts.length, rectProb (P.parts[i.1]'i.2) = 1 := by
  simp_rw [rectProb_eq_avg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ x : Assignment m, ∑ i : Fin P.parts.length, ∑ y : Assignment m,
      (if (P.parts[i.1]'i.2).mem x y = true then (1 : ℝ) else 0) =
      ∑ x : Assignment m, ∑ y : Assignment m, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨r, hr, hrm⟩ := P.covers x y
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
    let i₀ : Fin P.parts.length := ⟨idx, hidx⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : (if (P.parts[i₀.1]'i₀.2).mem x y = true then (1 : ℝ) else 0) = 1 := by
      simp [i₀, hrm]
    have hrest : ∑ j ∈ Finset.univ.erase i₀,
        (if (P.parts[j.1]'j.2).mem x y = true then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j.1 ≠ i₀.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hnot : (P.parts[j.1]'j.2).mem x y ≠ true := fun hmem =>
        P.disjoint j.1 i₀.1 j.2 i₀.2 hne x y ⟨hmem, hrm⟩
      simp [hnot]
    rw [h0, hrest, add_zero]
  rw [hswap]
  simp only [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one]
  push_cast
  have h2m : (2 ^ (2 * m) : ℝ) = (2 ^ m : ℝ) * (2 ^ m : ℝ) := by rw [two_mul, pow_add]
  rw [← h2m, inv_mul_cancel₀ (by positivity)]

/-- Total mass of `b₀`-colored rectangles in `P` equals `Pr_{x}[h x = b₀]`. -/
theorem sum_rectProb_color {m : Nat} {h : Assignment m → Bool}
    (P : MonoRectPartition (xorLift h)) (b₀ : Bool) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.parts.length => (P.parts[i.1]'i.2).val = b₀),
        rectProb (P.parts[i.1]'i.2) =
      fourierCoeff ℝ (boolZeroOne ℝ (fun x => decide (h x = b₀))) (vecZero m) := by
  simp_rw [rectProb_eq_avg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ x : Assignment m,
      ∑ i ∈ Finset.univ.filter (fun i : Fin P.parts.length => (P.parts[i.1]'i.2).val = b₀),
        ∑ y : Assignment m, (if (P.parts[i.1]'i.2).mem x y = true then (1 : ℝ) else 0) =
      ∑ x : Assignment m, ∑ y : Assignment m,
        if h (vecXor x y) = b₀ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨r, hr, hrm⟩ := P.covers x y
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
    let i₀ : Fin P.parts.length := ⟨idx, hidx⟩
    have hval : h (vecXor x y) = (P.parts[i₀.1]'i₀.2).val :=
      P.monochromatic _ hr x y hrm
    by_cases hb : (P.parts[i₀.1]'i₀.2).val = b₀
    · have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin P.parts.length =>
          (P.parts[i.1]'i.2).val = b₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      rw [← Finset.add_sum_erase _ _ hi₀_mem]
      have h0 : (if (P.parts[i₀.1]'i₀.2).mem x y = true then (1 : ℝ) else 0) = 1 := by
        simp [i₀, hrm]
      have hrest : ∑ j ∈ (Finset.univ.filter (fun i : Fin P.parts.length =>
          (P.parts[i.1]'i.2).val = b₀)).erase i₀,
          (if (P.parts[j.1]'j.2).mem x y = true then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j.1 ≠ i₀.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hnot : (P.parts[j.1]'j.2).mem x y ≠ true := fun hmem =>
          P.disjoint j.1 i₀.1 j.2 i₀.2 hne x y ⟨hmem, hrm⟩
        simp [hnot]
      rw [h0, hrest, add_zero, hval]
      simp [hb]
    · have hall0 : ∑ j ∈ Finset.univ.filter (fun i : Fin P.parts.length =>
          (P.parts[i.1]'i.2).val = b₀),
          (if (P.parts[j.1]'j.2).mem x y = true then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjb : (P.parts[j.1]'j.2).val = b₀ := (Finset.mem_filter.mp hj).2
        have hne : j.1 ≠ i₀.1 := fun heq => hb (by
          have : j = i₀ := Fin.ext heq; subst this; exact hjb)
        have hnot : (P.parts[j.1]'j.2).mem x y ≠ true := fun hmem =>
          P.disjoint j.1 i₀.1 j.2 i₀.2 hne x y ⟨hmem, hrm⟩
        simp [hnot]
      rw [hall0, hval]
      simp [hb]
  rw [hswap]
  have hshift : ∀ x : Assignment m,
      ∑ y : Assignment m, (if h (vecXor x y) = b₀ then (1 : ℝ) else 0) =
      ∑ z : Assignment m, (if h z = b₀ then (1 : ℝ) else 0) := by
    intro x
    have hc := PNP.XORCommFourierSparsityCore.sum_xor_shift x
      (fun z => if h z = b₀ then (1 : ℝ) else 0)
    rw [← hc]
    refine Finset.sum_congr rfl fun y _ => by rw [vecXor_comm]
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul]
  dsimp only [fourierCoeff, boolZeroOne]
  simp only [walshCharF_zero_left, mul_one, decide_eq_true_eq]
  push_cast
  have h2m : (2 ^ (2 * m) : ℝ) = (2 ^ m : ℝ) * (2 ^ m : ℝ) := by rw [two_mul, pow_add]
  rw [h2m, mul_inv]
  have hne : (2 ^ m : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- `rectPartitionEntropy P` is always nonnegative. -/
theorem rectPartitionEntropy_nonneg {m : Nat} {h : Assignment m → Bool}
    (P : MonoRectPartition (xorLift h)) :
    0 ≤ rectPartitionEntropy P := by
  dsimp only [rectPartitionEntropy]
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨hp0, hp1⟩ := rectProb_bounds (P.parts[i.1]'i.2)
  rcases eq_or_lt_of_le hp0 with h0 | hpos
  · rw [← h0]; simp
  · have hlog : Real.log (rectProb (P.parts[i.1]'i.2)) ≤ 0 := Real.log_nonpos hp0 hp1
    nlinarith

/-- `rectPartitionEntropy P ≤ Real.log P.size` (and `≤ c` when `P.size ≤ 2 ^ c`). -/
theorem rectPartitionEntropy_le_log_size {m : Nat} {h : Assignment m → Bool}
    (P : MonoRectPartition (xorLift h)) :
    rectPartitionEntropy P ≤ Real.log (P.size : ℝ) := by
  have hMpos : 1 ≤ P.size := P.one_le_size (vecZero m) (vecZero m)
  have hM_r : (0 : ℝ) < (P.size : ℝ) := by exact_mod_cast (by omega : 0 < P.size)
  have hsum1 := sum_rectProb_eq_one P
  have hdiff : rectPartitionEntropy P - Real.log (P.size : ℝ) ≤ 0 := by
    have hrew : rectPartitionEntropy P - Real.log (P.size : ℝ) =
        ∑ i : Fin P.parts.length,
          (if 0 < rectProb (P.parts[i.1]'i.2) then
            rectProb (P.parts[i.1]'i.2) * Real.log (1 / ((P.size : ℝ) * rectProb (P.parts[i.1]'i.2)))
          else 0) := by
      have hlog_mul : Real.log (P.size : ℝ) =
          ∑ i : Fin P.parts.length, rectProb (P.parts[i.1]'i.2) * Real.log (P.size : ℝ) := by
        rw [← Finset.sum_mul, hsum1, one_mul]
      rw [hlog_mul]
      dsimp only [rectPartitionEntropy]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hp0, _⟩ := rectProb_bounds (P.parts[i.1]'i.2)
      rcases eq_or_lt_of_le hp0 with h0 | hpos
      · rw [← h0]; simp
      · simp only [hpos, ↓reduceIte]
        rw [one_div, Real.log_inv, Real.log_mul hM_r.ne' hpos.ne']
        ring
    rw [hrew]
    calc
      ∑ i : Fin P.parts.length,
          (if 0 < rectProb (P.parts[i.1]'i.2) then
            rectProb (P.parts[i.1]'i.2) * Real.log (1 / ((P.size : ℝ) * rectProb (P.parts[i.1]'i.2)))
          else 0)
          ≤ ∑ i : Fin P.parts.length,
              ((P.size : ℝ)⁻¹ - rectProb (P.parts[i.1]'i.2)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            obtain ⟨hp0, _⟩ := rectProb_bounds (P.parts[i.1]'i.2)
            rcases eq_or_lt_of_le hp0 with h0 | hpos
            · rw [← h0]; simp
            · simp only [hpos, ↓reduceIte]
              have hln := Real.log_le_sub_one_of_pos
                (show (0 : ℝ) < 1 / ((P.size : ℝ) * rectProb (P.parts[i.1]'i.2)) by positivity)
              have hm := mul_le_mul_of_nonneg_left hln hpos.le
              refine hm.trans_eq ?_
              field_simp [hM_r.ne', hpos.ne']
      _ = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum1]
            change (P.size : ℝ) * (P.size : ℝ)⁻¹ - 1 = 0
            rw [mul_inv_cancel₀ hM_r.ne', sub_self]
  linarith

/-- Restriction of a monochromatic rectangle partition `P` to cosets `(w₀ + V) × (w'₀ + V)`. -/
noncomputable def restrictRectPartition {m : Nat} {h : Assignment m → Bool}
    (P : MonoRectPartition (xorLift h)) (V : LinearSubspace m)
    (w₀ w'₀ : Assignment (subspaceCodim V)) :
    MonoRectPartition (xorLift (restrictFn h V (vecXor (cosetRep V w₀) (cosetRep V w'₀)))) where
  parts := P.parts.map fun r =>
    { A := restrictFn r.A V (cosetRep V w₀)
      B := restrictFn r.B V (cosetRep V w'₀)
      val := r.val }
  covers := fun u v => by
    obtain ⟨r, hr, hrm⟩ := P.covers (vecXor (cosetRep V w₀) (subspaceEmbed V u))
      (vecXor (cosetRep V w'₀) (subspaceEmbed V v))
    refine ⟨_, List.mem_map_of_mem hr, hrm⟩
  disjoint := fun i j hi hj hne u v hboth => by
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hboth
    exact P.disjoint i j hi hj hne _ _ hboth
  monochromatic := fun r' hr' u v hmem => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    have hmon := P.monochromatic r hr (vecXor (cosetRep V w₀) (subspaceEmbed V u))
      (vecXor (cosetRep V w'₀) (subspaceEmbed V v)) hmem
    dsimp only [xorLift, restrictFn] at hmon ⊢
    have harg : vecXor (vecXor (cosetRep V w₀) (subspaceEmbed V u))
        (vecXor (cosetRep V w'₀) (subspaceEmbed V v)) =
        vecXor (vecXor (cosetRep V w₀) (cosetRep V w'₀)) (subspaceEmbed V (vecXor u v)) := by
      rw [subspaceEmbed_xor]
      funext k; dsimp only [vecXor]
      cases cosetRep V w₀ k <;> cases cosetRep V w'₀ k <;>
        cases subspaceEmbed V u k <;> cases subspaceEmbed V v k <;> decide
    rwa [← harg]

/-- `restrictRectPartition` preserves the number of rectangles exactly. -/
theorem restrictRectPartition_size {m : Nat} {h : Assignment m → Bool}
    (P : MonoRectPartition (xorLift h)) (V : LinearSubspace m)
    (w₀ w'₀ : Assignment (subspaceCodim V)) :
    (restrictRectPartition P V w₀ w'₀).size = P.size := by
  simp [MonoRectPartition.size, restrictRectPartition]

private theorem vecXor_swap_eq {m : Nat} {a b c d : Assignment m}
    (h : vecXor a b = vecXor c d) : vecXor a d = vecXor c b := by
  funext k
  have hk : (a k ^^ b k) = (c k ^^ d k) := congrFun h k
  change (a k ^^ d k) = (c k ^^ b k)
  generalize a k = x at hk ⊢
  generalize b k = y at hk ⊢
  generalize c k = z at hk ⊢
  generalize d k = w at hk ⊢
  revert hk
  cases x <;> cases y <;> cases z <;> cases w <;> decide

private theorem vecXor_swap_eq' {m : Nat} {a b c d : Assignment m}
    (h : vecXor a b = vecXor c d) : vecXor c a = vecXor d b := by
  funext k
  have hk : (a k ^^ b k) = (c k ^^ d k) := congrFun h k
  change (c k ^^ a k) = (d k ^^ b k)
  generalize a k = x at hk ⊢
  generalize b k = y at hk ⊢
  generalize c k = z at hk ⊢
  generalize d k = w at hk ⊢
  revert hk
  cases x <;> cases y <;> cases z <;> cases w <;> decide

/-- Coset-shift involution `w₀ ↦ (cosetRep V w₀ ⊕ a₀) mod V` on `Assignment (subspaceCodim V)`. -/
noncomputable def shiftCosetEquiv {m : Nat} (V : LinearSubspace m) (a₀ : Assignment m) :
    Assignment (subspaceCodim V) ≃ Assignment (subspaceCodim V) where
  toFun w := ((subspaceSplitEquiv V).symm (vecXor (cosetRep V w) a₀)).2
  invFun w := ((subspaceSplitEquiv V).symm (vecXor (cosetRep V w) a₀)).2
  left_inv w := by
    let p := (subspaceSplitEquiv V).symm (vecXor (cosetRep V w) a₀)
    have hp : vecXor (cosetRep V p.2) (subspaceEmbed V p.1) = vecXor (cosetRep V w) a₀ :=
      (subspaceSplitEquiv V).apply_symm_apply _
    have hswap : vecXor (cosetRep V p.2) a₀ = vecXor (cosetRep V w) (subspaceEmbed V p.1) :=
      vecXor_swap_eq hp
    change ((subspaceSplitEquiv V).symm (vecXor (cosetRep V p.2) a₀)).2 = w
    rw [hswap]
    have hinv : (subspaceSplitEquiv V).symm (vecXor (cosetRep V w) (subspaceEmbed V p.1)) = (p.1, w) :=
      (subspaceSplitEquiv V).left_inv (p.1, w)
    rw [hinv]
  right_inv w := by
    let p := (subspaceSplitEquiv V).symm (vecXor (cosetRep V w) a₀)
    have hp : vecXor (cosetRep V p.2) (subspaceEmbed V p.1) = vecXor (cosetRep V w) a₀ :=
      (subspaceSplitEquiv V).apply_symm_apply _
    have hswap : vecXor (cosetRep V p.2) a₀ = vecXor (cosetRep V w) (subspaceEmbed V p.1) :=
      vecXor_swap_eq hp
    change ((subspaceSplitEquiv V).symm (vecXor (cosetRep V p.2) a₀)).2 = w
    rw [hswap]
    have hinv : (subspaceSplitEquiv V).symm (vecXor (cosetRep V w) (subspaceEmbed V p.1)) = (p.1, w) :=
      (subspaceSplitEquiv V).left_inv (p.1, w)
    rw [hinv]

/-- Coset average of `boolZeroOne ℝ A` over all cosets of `V` equals global density `1_Â(0)`. -/
theorem avg_coset_density {m : Nat} (A : Assignment m → Bool) (V : LinearSubspace m) :
    (2 ^ subspaceCodim V : ℝ)⁻¹ * ∑ w : Assignment (subspaceCodim V),
      fourierCoeff ℝ (boolZeroOne ℝ (restrictFn A V (cosetRep V w))) (vecZero (subspaceDim V)) =
      fourierCoeff ℝ (boolZeroOne ℝ A) (vecZero m) := by
  dsimp only [fourierCoeff]
  simp only [walshCharF_zero_left, mul_one]
  rw [← Finset.mul_sum, ← mul_assoc]
  have hrew : ∑ w : Assignment (subspaceCodim V), ∑ u : Assignment (subspaceDim V),
      boolZeroOne ℝ (restrictFn A V (cosetRep V w)) u =
      ∑ w : Assignment (subspaceCodim V), ∑ u : Assignment (subspaceDim V),
        boolZeroOne ℝ A (vecXor (cosetRep V w) (subspaceEmbed V u)) := rfl
  rw [hrew, ← sum_over_affine_cosets V (boolZeroOne ℝ A)]
  have hdim := subspaceDim_add_subspaceCodim V
  have h2m : (2 ^ m : ℝ) = (2 ^ subspaceCodim V : ℝ) * (2 ^ subspaceDim V : ℝ) := by
    rw [← pow_add, add_comm, hdim]
  rw [h2m, mul_inv]

/-- **Hatami–Hosseini–Lovett Entropy-Drop Lemma (`entropy_drop_of_biased_coset`):**
If `P : MonoRectPartition (xorLift h)` covers a function `h` with `Pr[h = b₀] ≥ 1 / 2`, and
`a₀ + V` is an affine coset on which `Pr_{v ∈ V}[h(a₀ ⊕ v) = b₀] ≤ 1 / 4`, then there exist
coset indices `w₀, w'₀ : Assignment (subspaceCodim V)` such that
`rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) ≤ rectPartitionEntropy P - 1 / 64`. -/
theorem entropy_drop_of_biased_coset {m : Nat} {h : Assignment m → Bool}
    (P : MonoRectPartition (xorLift h)) (V : LinearSubspace m) (a₀ : Assignment m) (b₀ : Bool)
    (hmaj : (1 / 2 : ℝ) ≤ fourierCoeff ℝ (boolZeroOne ℝ (fun x => decide (h x = b₀))) (vecZero m))
    (hbias : fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (restrictFn h V a₀ u = b₀)))
      (vecZero (subspaceDim V)) ≤ 1 / 4) :
    ∃ w₀ w'₀ : Assignment (subspaceCodim V),
      rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) ≤
        rectPartitionEntropy P - 1 / 64 := by
  classical
  let K : Nat := subspaceCodim V
  let M : Nat := P.parts.length
  let α : Fin M → ℝ := fun i => fourierCoeff ℝ (boolZeroOne ℝ (P.parts[i.1]'i.2).A) (vecZero m)
  let β : Fin M → ℝ := fun i => fourierCoeff ℝ (boolZeroOne ℝ (P.parts[i.1]'i.2).B) (vecZero m)
  let p : Fin M → ℝ := fun i => rectProb (P.parts[i.1]'i.2)
  let αw : Fin M → Assignment K → ℝ := fun i w =>
    fourierCoeff ℝ (boolZeroOne ℝ (restrictFn (P.parts[i.1]'i.2).A V (cosetRep V w)))
      (vecZero (subspaceDim V))
  let βw : Fin M → Assignment K → ℝ := fun i w =>
    fourierCoeff ℝ (boolZeroOne ℝ (restrictFn (P.parts[i.1]'i.2).B V (cosetRep V w)))
      (vecZero (subspaceDim V))
  let U : Fin M → Assignment K → ℝ := fun i w => if 0 < α i then αw i w / α i else 1
  let W : Fin M → Assignment K → ℝ := fun i w => if 0 < β i then βw i w / β i else 1
  have hα_avg : ∀ i : Fin M, (2 ^ K : ℝ)⁻¹ * ∑ w : Assignment K, αw i w = α i :=
    fun i => avg_coset_density (P.parts[i.1]'i.2).A V
  have hβ_avg : ∀ i : Fin M, (2 ^ K : ℝ)⁻¹ * ∑ w : Assignment K, βw i w = β i :=
    fun i => avg_coset_density (P.parts[i.1]'i.2).B V
  have hU0 : ∀ i w, 0 ≤ U i w := fun i w => by
    dsimp only [U]
    split_ifs with hpos
    · exact div_nonneg (fourierCoeff_boolZeroOne_zero_bounds _).1 hpos.le
    · norm_num
  have hW0 : ∀ i w, 0 ≤ W i w := fun i w => by
    dsimp only [W]
    split_ifs with hpos
    · exact div_nonneg (fourierCoeff_boolZeroOne_zero_bounds _).1 hpos.le
    · norm_num
  have hU1 : ∀ i : Fin M, (Fintype.card (Assignment K) : ℝ)⁻¹ * ∑ w : Assignment K, U i w = 1 := by
    intro i
    rw [card_assignment]; push_cast
    dsimp only [U]
    split_ifs with hpos
    · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc, hα_avg i, mul_inv_cancel₀ hpos.ne']
    · rw [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ (by positivity)
  have hW1 : ∀ i : Fin M, (Fintype.card (Assignment K) : ℝ)⁻¹ * ∑ w : Assignment K, W i w = 1 := by
    intro i
    rw [card_assignment]; push_cast
    dsimp only [W]
    split_ifs with hpos
    · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc, hβ_avg i, mul_inv_cancel₀ hpos.ne']
    · rw [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ (by positivity)
  have hlen_map : ∀ w₀ w'₀ : Assignment K, (restrictRectPartition P V w₀ w'₀).parts.length = M :=
    fun _ _ => List.length_map _
  have hpw_eq : ∀ (i : Fin M) (w₀ w'₀ : Assignment K),
      rectProb ((restrictRectPartition P V w₀ w'₀).parts[i.1]'(by rw [hlen_map]; exact i.2)) =
        p i * (U i w₀ * W i w'₀) := by
    intro i w₀ w'₀
    have hget : (restrictRectPartition P V w₀ w'₀).parts[i.1]'(by rw [hlen_map]; exact i.2) =
        { A := restrictFn (P.parts[i.1]'i.2).A V (cosetRep V w₀)
          B := restrictFn (P.parts[i.1]'i.2).B V (cosetRep V w'₀)
          val := (P.parts[i.1]'i.2).val } :=
      List.getElem_map _
    rw [hget]
    change αw i w₀ * βw i w'₀ = (α i * β i) * (U i w₀ * W i w'₀)
    dsimp only [U, W]
    have hαnn : 0 ≤ α i := (fourierCoeff_boolZeroOne_zero_bounds _).1
    have hβnn : 0 ≤ β i := (fourierCoeff_boolZeroOne_zero_bounds _).1
    by_cases hαp : 0 < α i <;> by_cases hβp : 0 < β i
    · simp only [hαp, hβp, ↓reduceIte]; field_simp [hαp.ne', hβp.ne']
    · have hβ0 : β i = 0 := le_antisymm (not_lt.mp hβp) hβnn
      have hβw0 : βw i w'₀ = 0 := by
        have havg := hβ_avg i; rw [hβ0] at havg
        have hsum0 : ∑ w : Assignment K, βw i w = 0 := by
          have := mul_eq_zero.mp havg
          rcases this with h1 | h2
          · exfalso; exact (inv_ne_zero (by positivity)) h1
          · exact h2
        have hle := Finset.single_le_sum (f := βw i)
          (fun w _ => (fourierCoeff_boolZeroOne_zero_bounds _).1) (Finset.mem_univ w'₀)
        exact le_antisymm (hle.trans hsum0.le) (fourierCoeff_boolZeroOne_zero_bounds _).1
      rw [hβ0, hβw0]; ring
    · have hα0 : α i = 0 := le_antisymm (not_lt.mp hαp) hαnn
      have hαw0 : αw i w₀ = 0 := by
        have havg := hα_avg i; rw [hα0] at havg
        have hsum0 : ∑ w : Assignment K, αw i w = 0 := by
          rcases mul_eq_zero.mp havg with h1 | h2
          · exfalso; exact (inv_ne_zero (by positivity)) h1
          · exact h2
        have hle := Finset.single_le_sum (f := αw i)
          (fun w _ => (fourierCoeff_boolZeroOne_zero_bounds _).1) (Finset.mem_univ w₀)
        exact le_antisymm (hle.trans hsum0.le) (fourierCoeff_boolZeroOne_zero_bounds _).1
      rw [hα0, hαw0]; ring
    · have hα0 : α i = 0 := le_antisymm (not_lt.mp hαp) hαnn
      have hαw0 : αw i w₀ = 0 := by
        have havg := hα_avg i; rw [hα0] at havg
        have hsum0 : ∑ w : Assignment K, αw i w = 0 := by
          rcases mul_eq_zero.mp havg with h1 | h2
          · exfalso; exact (inv_ne_zero (by positivity)) h1
          · exact h2
        have hle := Finset.single_le_sum (f := αw i)
          (fun w _ => (fourierCoeff_boolZeroOne_zero_bounds _).1) (Finset.mem_univ w₀)
        exact le_antisymm (hle.trans hsum0.le) (fourierCoeff_boolZeroOne_zero_bounds _).1
      rw [hα0, hαw0]; ring
  -- Step 1: Exact entropy decomposition over coset pairs `(w₀, w'₀)`
  have hent_decomp : rectPartitionEntropy P -
      (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
        rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) =
      ∑ i : Fin M, p i *
        (((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, U i w₀ * Real.log (U i w₀)) +
         ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀ * Real.log (W i w'₀))) := by
    have hterm_i : ∀ i : Fin M,
        -(p i * Real.log (p i)) -
          (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
            -(p i * (U i w₀ * W i w'₀) * Real.log (p i * (U i w₀ * W i w'₀))) =
        p i * (((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, U i w₀ * Real.log (U i w₀)) +
               ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀ * Real.log (W i w'₀))) := by
      intro i
      rcases eq_or_lt_of_le (rectProb_bounds (P.parts[i.1]'i.2)).1 with hp0 | hppos
      · have hpi0 : p i = 0 := hp0.symm
        simp [hpi0]
      · have hsplit_log : ∀ w₀ w'₀ : Assignment K,
            p i * (U i w₀ * W i w'₀) * Real.log (p i * (U i w₀ * W i w'₀)) =
            p i * (U i w₀ * W i w'₀) * Real.log (p i) +
            p i * (U i w₀ * Real.log (U i w₀)) * W i w'₀ +
            p i * U i w₀ * (W i w'₀ * Real.log (W i w'₀)) := by
          intro w₀ w'₀
          rcases eq_or_lt_of_le (hU0 i w₀) with hu0 | hupos
          · rw [← hu0]; simp
          · rcases eq_or_lt_of_le (hW0 i w'₀) with hw0 | hwpos
            · rw [← hw0]; simp
            · rw [Real.log_mul hppos.ne' (mul_pos hupos hwpos).ne',
                Real.log_mul hupos.ne' hwpos.ne']
              ring
        have hUavg : (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, U i w₀ = 1 := by
          have := hU1 i; rw [card_assignment] at this; exact_mod_cast this
        have hWavg : (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀ = 1 := by
          have := hW1 i; rw [card_assignment] at this; exact_mod_cast this
        have hpart1 : (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
            p i * (U i w₀ * W i w'₀) * Real.log (p i) = p i * Real.log (p i) := by
          have h1 : ∀ w₀, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
              p i * (U i w₀ * W i w'₀) * Real.log (p i) =
              (p i * Real.log (p i)) * U i w₀ * ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀) := by
            intro w₀
            rw [Finset.mul_sum, mul_left_comm (p i * Real.log (p i) * U i w₀),
              Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [h1, hWavg, mul_one, ← Finset.mul_sum]
          rw [mul_left_comm, hUavg, mul_one]
        have hpart2 : (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
            p i * (U i w₀ * Real.log (U i w₀)) * W i w'₀ =
            p i * ((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, U i w₀ * Real.log (U i w₀)) := by
          have h1 : ∀ w₀, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
              p i * (U i w₀ * Real.log (U i w₀)) * W i w'₀ =
              p i * (U i w₀ * Real.log (U i w₀)) * ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀) := by
            intro w₀; rw [← Finset.mul_sum]; ring
          simp_rw [h1, hWavg, mul_one, ← Finset.mul_sum]
          ring
        have hpart3 : (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
            p i * U i w₀ * (W i w'₀ * Real.log (W i w'₀)) =
            p i * ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀ * Real.log (W i w'₀)) := by
          have h1 : ∀ w₀, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
              p i * U i w₀ * (W i w'₀ * Real.log (W i w'₀)) =
              p i * ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀ * Real.log (W i w'₀)) * U i w₀ := by
            intro w₀; rw [← Finset.mul_sum]; ring
          simp_rw [h1, ← Finset.mul_sum]
          rw [mul_left_comm, hUavg, mul_one]
        have htot : -(p i * Real.log (p i)) -
            (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
              -(p i * (U i w₀ * W i w'₀) * Real.log (p i) +
                p i * (U i w₀ * Real.log (U i w₀)) * W i w'₀ +
                p i * U i w₀ * (W i w'₀ * Real.log (W i w'₀))) =
            -(p i * Real.log (p i)) + (p i * Real.log (p i) +
              p i * ((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, U i w₀ * Real.log (U i w₀)) +
              p i * ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀ * Real.log (W i w'₀))) := by
          have hneg : ∀ w₀ : Assignment K,
              ∑ w'₀ : Assignment K,
                -(p i * (U i w₀ * W i w'₀) * Real.log (p i) +
                  p i * (U i w₀ * Real.log (U i w₀)) * W i w'₀ +
                  p i * U i w₀ * (W i w'₀ * Real.log (W i w'₀))) =
              -(∑ w'₀ : Assignment K,
                  (p i * (U i w₀ * W i w'₀) * Real.log (p i) +
                   p i * (U i w₀ * Real.log (U i w₀)) * W i w'₀ +
                   p i * U i w₀ * (W i w'₀ * Real.log (W i w'₀)))) :=
            fun _ => by rw [Finset.sum_neg_distrib]
          simp_rw [hneg, mul_neg, Finset.sum_neg_distrib, mul_neg, sub_neg_eq_add,
            Finset.sum_add_distrib, mul_add]
          simp_rw [Finset.sum_add_distrib, mul_add]
          rw [hpart1, hpart2, hpart3]
        -- Finish by algebra
        have hadd := htot
        simp_rw [← hsplit_log] at hadd
        linarith
    have hent_rew : (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
        rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) =
        ∑ i : Fin M, (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
          -(p i * (U i w₀ * W i w'₀) * Real.log (p i * (U i w₀ * W i w'₀))) := by
      have hlen : ∀ w₀ w'₀, (restrictRectPartition P V w₀ w'₀).parts.length = M := by
        intro w₀ w'₀; simp [restrictRectPartition, M]
      have hinner : ∀ w₀ w'₀, rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) =
          ∑ i : Fin M, -(p i * (U i w₀ * W i w'₀) * Real.log (p i * (U i w₀ * W i w'₀))) := by
        intro w₀ w'₀
        dsimp only [rectPartitionEntropy]
        refine Finset.sum_bij (fun i _ => ⟨i.1, by rw [← hlen w₀ w'₀]; exact i.2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun i _ => ⟨⟨i.1, by rw [hlen w₀ w'₀]; exact i.2⟩, Finset.mem_univ _, rfl⟩) ?_
        intro i _
        rw [hpw_eq ⟨i.1, by rw [← hlen w₀ w'₀]; exact i.2⟩ w₀ w'₀]
      simp_rw [hinner]
      have h1 : ∀ w₀ : Assignment K,
          (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, ∑ i : Fin M,
            -(p i * (U i w₀ * W i w'₀) * Real.log (p i * (U i w₀ * W i w'₀))) =
          ∑ i : Fin M, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
            -(p i * (U i w₀ * W i w'₀) * Real.log (p i * (U i w₀ * W i w'₀))) := by
        intro w₀; rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [hent_rew]
    dsimp only [rectPartitionEntropy]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm_i i
  -- Step 2: Diagonal mass of `b₀`-colored rectangles on `w'₀ = shiftCosetEquiv V a₀ w₀` is `≤ 1 / 4`
  let P0 : Finset (Fin M) := Finset.univ.filter fun i => (P.parts[i.1]'i.2).val = b₀
  have hdiag_le : ∑ i ∈ P0, p i * ((2 ^ K : ℝ)⁻¹ *
      ∑ w₀ : Assignment K, U i w₀ * W i (shiftCosetEquiv V a₀ w₀)) ≤ 1 / 4 := by
    have hdiag_eq : ∀ w₀ : Assignment K,
        ∑ i ∈ P0, p i * (U i w₀ * W i (shiftCosetEquiv V a₀ w₀)) =
        fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (restrictFn h V a₀ u = b₀)))
          (vecZero (subspaceDim V)) := by
      intro w₀
      let w'₀ := shiftCosetEquiv V a₀ w₀
      have hcol := sum_rectProb_color (restrictRectPartition P V w₀ w'₀) b₀
      have hlen : (restrictRectPartition P V w₀ w'₀).parts.length = M := by
        simp [restrictRectPartition, M]
      have hlhs : ∑ i ∈ P0, p i * (U i w₀ * W i w'₀) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (restrictRectPartition P V w₀ w'₀).parts.length =>
            ((restrictRectPartition P V w₀ w'₀).parts[i.1]'i.2).val = b₀),
            rectProb ((restrictRectPartition P V w₀ w'₀).parts[i.1]'i.2) := by
        refine Finset.sum_bij (fun i _ => ⟨i.1, by rw [hlen]; exact i.2⟩) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [restrictRectPartition] using hi.2
        · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨⟨j.1, by rw [← hlen]; exact j.2⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [restrictRectPartition] using hj.2⟩
        · intro i _
          exact (hpw_eq i w₀ w'₀).symm
      rw [hlhs, hcol]
      -- Show `vecXor (cosetRep V w₀) (cosetRep V w'₀) ⊕ V = a₀ ⊕ V`
      let q := (subspaceSplitEquiv V).symm (vecXor (cosetRep V w₀) a₀)
      have hq : vecXor (cosetRep V q.2) (subspaceEmbed V q.1) = vecXor (cosetRep V w₀) a₀ :=
        (subspaceSplitEquiv V).apply_symm_apply _
      have hw'q : w'₀ = q.2 := rfl
      have hshift_eq : vecXor (cosetRep V w₀) (cosetRep V w'₀) =
          vecXor a₀ (subspaceEmbed V q.1) := by
        rw [hw'q]
        exact vecXor_swap_eq' hq
      dsimp only [fourierCoeff, boolZeroOne, restrictFn]
      simp only [walshCharF_zero_left, mul_one, hshift_eq]
      congr 1
      have harg : ∀ u : Assignment (subspaceDim V),
          vecXor (vecXor a₀ (subspaceEmbed V q.1)) (subspaceEmbed V u) =
          vecXor a₀ (subspaceEmbed V (vecXor u q.1)) := by
        intro u; rw [vecXor_assoc, ← subspaceEmbed_xor, vecXor_comm q.1 u]
      simp_rw [harg]
      exact PNP.XORCommFourierSparsityCore.sum_xor_shift q.1
        (fun u => if decide (h (vecXor a₀ (subspaceEmbed V u)) = b₀) = true then (1 : ℝ) else 0)
    have hswap : ∑ i ∈ P0, p i * ((2 ^ K : ℝ)⁻¹ *
        ∑ w₀ : Assignment K, U i w₀ * W i (shiftCosetEquiv V a₀ w₀)) =
        (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K,
          ∑ i ∈ P0, p i * (U i w₀ * W i (shiftCosetEquiv V a₀ w₀)) := by
      have h1 : ∀ i ∈ P0, p i * ((2 ^ K : ℝ)⁻¹ *
          ∑ w₀ : Assignment K, U i w₀ * W i (shiftCosetEquiv V a₀ w₀)) =
          ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ *
            (p i * (U i w₀ * W i (shiftCosetEquiv V a₀ w₀))) := by
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₀ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₀ _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [hdiag_eq, Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact hbias
  -- Step 3: `1/4 ≤ ∑_i p_i (𝔼|U_i - 1| + 𝔼|W_i - 1|)` via `1 - u w ≤ |u - 1| + |w - 1|`
  have hP0_sum : (1 / 2 : ℝ) ≤ ∑ i ∈ P0, p i := by
    have := sum_rectProb_color P b₀
    linarith
  have hL1_lb : (1 / 4 : ℝ) ≤ ∑ i : Fin M, p i *
      (((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, |U i w₀ - 1|) +
       ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, |W i w'₀ - 1|)) := by
    have h1 : (1 / 4 : ℝ) ≤ ∑ i ∈ P0, p i *
        ((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (1 - U i w₀ * W i (shiftCosetEquiv V a₀ w₀))) := by
      have hrew : ∑ i ∈ P0, p i *
          ((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (1 - U i w₀ * W i (shiftCosetEquiv V a₀ w₀))) =
          (∑ i ∈ P0, p i) - ∑ i ∈ P0, p i *
            ((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, U i w₀ * W i (shiftCosetEquiv V a₀ w₀)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_assignment,
          nsmul_eq_mul, mul_one, mul_sub]
        push_cast
        rw [inv_mul_cancel₀ (by positivity), mul_sub, mul_one]
      linarith [hrew, hP0_sum, hdiag_le]
    have h2 : ∑ i ∈ P0, p i *
        ((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (1 - U i w₀ * W i (shiftCosetEquiv V a₀ w₀))) ≤
        ∑ i ∈ P0, p i *
          (((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, |U i w₀ - 1|) +
           ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, |W i w'₀ - 1|)) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (rectProb_bounds _).1
      have hpt : ∑ w₀ : Assignment K, (1 - U i w₀ * W i (shiftCosetEquiv V a₀ w₀)) ≤
          ∑ w₀ : Assignment K, (|U i w₀ - 1| + |W i (shiftCosetEquiv V a₀ w₀) - 1|) :=
        Finset.sum_le_sum fun w₀ _ => one_sub_mul_le_abs_add_abs (hU0 i w₀) (hW0 i _)
      rw [Finset.sum_add_distrib, Equiv.sum_comp (shiftCosetEquiv V a₀) (fun w => |W i w - 1|)] at hpt
      have hm := mul_le_mul_of_nonneg_left hpt (by positivity : (0 : ℝ) ≤ (2 ^ K : ℝ)⁻¹)
      rwa [mul_add] at hm
    have h3 : ∑ i ∈ P0, p i *
        (((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, |U i w₀ - 1|) +
         ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, |W i w'₀ - 1|)) ≤
        ∑ i : Fin M, p i *
          (((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, |U i w₀ - 1|) +
           ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, |W i w'₀ - 1|)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P0) fun i _ _ =>
        mul_nonneg (rectProb_bounds _).1 (add_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    exact h1.trans (h2.trans h3)
  -- Step 4: Cauchy–Schwarz + Pinsker yields `1/64 ≤ H(P) - 𝔼[H(P|_{w₀, w'₀})]`
  have hdrop_avg : (1 / 64 : ℝ) ≤ rectPartitionEntropy P -
      (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
        rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) := by
    rw [hent_decomp]
    let dU : Fin M → ℝ := fun i => (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, |U i w₀ - 1|
    let dW : Fin M → ℝ := fun i => (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, |W i w'₀ - 1|
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * (dU i + dW i))
    have hlhs_cs : ∑ i : Fin M, Real.sqrt (p i) * (Real.sqrt (p i) * (dU i + dW i)) =
        ∑ i : Fin M, p i * (dU i + dW i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (rectProb_bounds _).1]
    have hrhs1_cs : ∑ i : Fin M, Real.sqrt (p i) ^ 2 = 1 := by
      have hsq : ∀ i : Fin M, Real.sqrt (p i) ^ 2 = p i := fun i => Real.sq_sqrt (rectProb_bounds _).1
      simp_rw [hsq]
      exact sum_rectProb_eq_one P
    have hrhs2_cs : ∑ i : Fin M, (Real.sqrt (p i) * (dU i + dW i)) ^ 2 =
        ∑ i : Fin M, p i * (dU i + dW i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (rectProb_bounds _).1]
    rw [hlhs_cs, hrhs1_cs, hrhs2_cs, one_mul] at hcs
    have hsq16 : (1 / 16 : ℝ) ≤ ∑ i : Fin M, p i * (dU i + dW i) ^ 2 := by
      have h1 : (1 / 4 : ℝ) ^ 2 ≤ (∑ i : Fin M, p i * (dU i + dW i)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hL1_lb 2
      linarith
    have h2ab : ∑ i : Fin M, p i * (dU i + dW i) ^ 2 ≤
        2 * ∑ i : Fin M, p i * (dU i ^ 2 + dW i ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hpi := (rectProb_bounds (P.parts[i.1]'i.2)).1
      have hsq : (dU i + dW i) ^ 2 ≤ 2 * (dU i ^ 2 + dW i ^ 2) := by nlinarith [sq_nonneg (dU i - dW i)]
      nlinarith
    have hpinsk : (1 / 2 : ℝ) * ∑ i : Fin M, p i * (dU i ^ 2 + dW i ^ 2) ≤
        ∑ i : Fin M, p i *
          (((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, U i w₀ * Real.log (U i w₀)) +
           ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀ * Real.log (W i w'₀))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hpi := (rectProb_bounds (P.parts[i.1]'i.2)).1
      have hpU := pinsker_kl_lower_bound (U i) (hU0 i) (hU1 i)
      have hpW := pinsker_kl_lower_bound (W i) (hW0 i) (hW1 i)
      rw [card_assignment] at hpU hpW
      push_cast at hpU hpW
      have : (1 / 2 : ℝ) * (dU i ^ 2 + dW i ^ 2) ≤
          ((2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, U i w₀ * Real.log (U i w₀)) +
          ((2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K, W i w'₀ * Real.log (W i w'₀)) := by
        dsimp only [dU, dW]; linarith
      nlinarith
    linarith
  -- Step 5: Extract minimizing coset pair `(w₀, w'₀)`
  by_contra hnone
  push Not at hnone
  have hgt : rectPartitionEntropy P - 1 / 64 <
      (2 ^ K : ℝ)⁻¹ * ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
        rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) := by
    have hinner : ∀ w₀ : Assignment K,
        rectPartitionEntropy P - 1 / 64 <
          (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
            rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) := by
      intro w₀
      have hlt : ∑ _w'₀ : Assignment K, (rectPartitionEntropy P - 1 / 64) <
          ∑ w'₀ : Assignment K, rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w'₀ _ => hnone w₀ w'₀
      rw [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul] at hlt
      push_cast at hlt
      have hm := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (2 ^ K : ℝ)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hm
    have hlt2 : ∑ _w₀ : Assignment K, (rectPartitionEntropy P - 1 / 64) <
        ∑ w₀ : Assignment K, (2 ^ K : ℝ)⁻¹ * ∑ w'₀ : Assignment K,
          rectPartitionEntropy (restrictRectPartition P V w₀ w'₀) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w₀ _ => hinner w₀
    rw [Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul] at hlt2
    push_cast at hlt2
    have hm := mul_lt_mul_of_pos_left hlt2 (by positivity : (0 : ℝ) < (2 ^ K : ℝ)⁻¹)
    rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hm
  linarith

/-! ## Section 3: Minority Rectangle Extraction & Unconditional `HHLMonoSubspaceSpec` Discharge -/

private noncomputable def composeSubspace {n : Nat} (V₁ : LinearSubspace n)
    (V₂ : LinearSubspace (subspaceDim V₁)) : LinearSubspace n :=
  Submodule.map (V₁.subtype.comp (subspaceLinearEquiv V₁).toLinearMap) V₂

private theorem compose_restrictFn {n : Nat} (V₁ : LinearSubspace n) (a₁ : Assignment n)
    (V₂ : LinearSubspace (subspaceDim V₁)) (a₂ : Assignment (subspaceDim V₁)) :
    let W := composeSubspace V₁ V₂
    subspaceCodim W = subspaceCodim V₁ + subspaceCodim V₂ ∧
      ∃ e : Assignment (subspaceDim W) ≃ Assignment (subspaceDim V₂),
        ∀ {α : Type} (h : Assignment n → α) (u : Assignment (subspaceDim W)),
          restrictFn h W (vecXor a₁ (subspaceEmbed V₁ a₂)) u =
            restrictFn (restrictFn h V₁ a₁) V₂ a₂ (e u) := by
  let φ : (Fin (subspaceDim V₁) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    V₁.subtype.comp (subspaceLinearEquiv V₁).toLinearMap
  have hφ : Function.Injective φ :=
    V₁.subtype_injective.comp (subspaceLinearEquiv V₁).injective
  let W := composeSubspace V₁ V₂
  let fLin : V₂ →ₗ[ZMod 2] W :=
    { toFun := fun v => ⟨φ v.1, Submodule.mem_map_of_mem v.2⟩
      map_add' := fun u v => Subtype.ext (φ.map_add u.1 v.1)
      map_smul' := fun c v => Subtype.ext (φ.map_smul c v.1) }
  let eLin : V₂ ≃ₗ[ZMod 2] W :=
    LinearEquiv.ofBijective fLin
      ⟨fun u v huv => Subtype.ext (hφ (congrArg (fun z : W => z.1) huv)),
       fun ⟨w, hw⟩ => by
         obtain ⟨v, hv, hfv⟩ := Submodule.mem_map.mp hw
         exact ⟨⟨v, hv⟩, Subtype.ext hfv⟩⟩
  have hdim_eq : subspaceDim W = subspaceDim V₂ := eLin.symm.finrank_eq
  have hcodim : subspaceCodim W = subspaceCodim V₁ + subspaceCodim V₂ := by
    have h1 := subspaceDim_add_subspaceCodim W
    have h2 := subspaceDim_add_subspaceCodim V₁
    have h3 := subspaceDim_add_subspaceCodim V₂
    omega
  let eqV : (Fin (subspaceDim W) → ZMod 2) ≃ₗ[ZMod 2] (Fin (subspaceDim V₂) → ZMod 2) :=
    (subspaceLinearEquiv W).trans (eLin.symm.trans (subspaceLinearEquiv V₂).symm)
  let e : Assignment (subspaceDim W) ≃ Assignment (subspaceDim V₂) :=
    { toFun := fun u => zmodToVec (eqV (vecZMod u))
      invFun := fun v => zmodToVec (eqV.symm (vecZMod v))
      left_inv := fun u => by
        apply vecZMod_injective
        simp
      right_inv := fun v => by
        apply vecZMod_injective
        simp }
  refine ⟨hcodim, e, fun h u => ?_⟩
  dsimp only [restrictFn]
  congr 1
  rw [vecXor_assoc, subspaceEmbed_xor]
  congr 1
  congr 1
  apply vecZMod_injective
  have hsubW : vecZMod (subspaceEmbed W u) = (subspaceLinearEquiv W (vecZMod u)).1 := by
    dsimp only [subspaceEmbed]
    exact (PNP.XORCommFourierSparsityCore.vecZModEquiv n).right_inv _
  have hsub1 : vecZMod (subspaceEmbed V₁ (subspaceEmbed V₂ (e u))) =
      φ (vecZMod (subspaceEmbed V₂ (e u))) := by
    dsimp only [subspaceEmbed, φ]
    exact (PNP.XORCommFourierSparsityCore.vecZModEquiv n).right_inv _
  have hsub2 : vecZMod (subspaceEmbed V₂ (e u)) =
      (subspaceLinearEquiv V₂ (vecZMod (e u))).1 := by
    dsimp only [subspaceEmbed]
    exact (PNP.XORCommFourierSparsityCore.vecZModEquiv (subspaceDim V₁)).right_inv _
  have heu : vecZMod (e u) = eqV (vecZMod u) :=
    (PNP.XORCommFourierSparsityCore.vecZModEquiv (subspaceDim V₂)).right_inv _
  rw [hsubW, hsub1, hsub2, heu]
  dsimp only [eqV]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hmap : φ (eLin.symm (subspaceLinearEquiv W (vecZMod u))).1 =
      (eLin (eLin.symm (subspaceLinearEquiv W (vecZMod u)))).1 := rfl
  rw [hmap, LinearEquiv.apply_symm_apply]

/-- Minority-color large monochromatic rectangle extraction for any non-constant `h` with
`HasCCCost (xorLift h) c` and rectangle partition `P` of size `≤ 2 ^ c`. -/
theorem minority_rect_of_partition {m c : Nat} {h : Assignment m → Bool}
    (hnc : ¬ ∃ b₀ : Bool, ∀ x : Assignment m, h x = b₀)
    (hcc : HasCCCost (xorLift h) c) (P : MonoRectPartition (xorLift h)) (hP : P.size ≤ 2 ^ c) :
    ∃ (b₁ : Bool) (r : MonoRect (Assignment m) (Assignment m) Bool),
      r ∈ P.parts ∧ r.val = b₁ ∧
      (1 / 2 : ℝ) ≤ fourierCoeff ℝ (boolZeroOne ℝ (fun x => decide (h x = !b₁))) (vecZero m) ∧
      (2 : ℝ)⁻¹ ^ (2 * c + 1) ≤ fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m) ∧
      (2 : ℝ)⁻¹ ^ (2 * c + 1) ≤ fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero m) := by
  classical
  let μT : ℝ := fourierCoeff ℝ (boolZeroOne ℝ (fun x => decide (h x = true))) (vecZero m)
  let μF : ℝ := fourierCoeff ℝ (boolZeroOne ℝ (fun x => decide (h x = false))) (vecZero m)
  have hsumTF : μT + μF = 1 := by
    dsimp only [μT, μF, fourierCoeff, boolZeroOne]
    simp only [walshCharF_zero_left, mul_one, ← mul_add, ← Finset.sum_add_distrib]
    have hpt : ∀ x : Assignment m,
        (if decide (h x = true) = true then (1 : ℝ) else 0) +
        (if decide (h x = false) = true then (1 : ℝ) else 0) = 1 := by
      intro x; cases h x <;> norm_num
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one]
    push_cast; exact inv_mul_cancel₀ (by positivity)
  have hsign : fourierCoeff ℝ (boolSign ℝ h) (vecZero m) = μF - μT := by
    dsimp only [μT, μF, fourierCoeff, boolSign, boolZeroOne]
    simp only [walshCharF_zero_left, mul_one, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rcases Bool.eq_false_or_eq_true (h x) with hx | hx <;>
      simp [hx, PNP.XORCommFourierSparsityCore.walshSignF]
  let b₁ : Bool := if μT ≤ μF then true else false
  have hmaj : (1 / 2 : ℝ) ≤ fourierCoeff ℝ (boolZeroOne ℝ (fun x => decide (h x = !b₁))) (vecZero m) := by
    dsimp only [b₁]
    split_ifs with hle
    · change (1 / 2 : ℝ) ≤ μF; linarith
    · change (1 / 2 : ℝ) ≤ μT; linarith
  have hmin_eq : 2 * fourierCoeff ℝ (boolZeroOne ℝ (fun x => decide (h x = b₁))) (vecZero m) =
      1 - |fourierCoeff ℝ (boolSign ℝ h) (vecZero m)| := by
    rw [hsign]
    dsimp only [b₁]
    split_ifs with hle
    · rw [abs_of_nonneg (by linarith)]; change 2 * μT = 1 - (μF - μT); linarith
    · rw [abs_of_neg (by linarith)]; change 2 * μF = 1 - -(μF - μT); linarith
  have hsp_le : fourierSparsity ℚ (boolSign ℚ h) ≤ 2 ^ c := (fourierSparsity_le_two_pow_ccCost hcc).1
  have hmargin := nonconst_minority_margin_lb hnc
  have hμ_lb : (2 : ℝ)⁻¹ ^ (c + 1) ≤
      fourierCoeff ℝ (boolZeroOne ℝ (fun x => decide (h x = b₁))) (vecZero m) := by
    have hsp_r : (fourierSparsity ℚ (boolSign ℚ h) : ℝ) + 1 ≤ (2 : ℝ) ^ (c + 1) := by
      have hnat : fourierSparsity ℚ (boolSign ℚ h) + 1 ≤ 2 ^ (c + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
        omega
      exact_mod_cast hnat
    have h1 : (2 : ℝ) / (2 : ℝ) ^ (c + 1) ≤
        (2 : ℝ) / ((fourierSparsity ℚ (boolSign ℚ h) : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsp_r
    have h2 : (2 : ℝ) / (2 : ℝ) ^ (c + 1) = 2 * (2 : ℝ)⁻¹ ^ (c + 1) := by
      rw [div_eq_mul_inv, inv_pow]
    linarith [h1, h2, hmargin, hmin_eq]
  -- Average over `b₁`-colored rectangles in `P` (`card ≤ P.size ≤ 2^c`)
  let Pb : Finset (Fin P.parts.length) :=
    Finset.univ.filter fun i => (P.parts[i.1]'i.2).val = b₁
  have hPb_sum : (2 : ℝ)⁻¹ ^ (c + 1) ≤ ∑ i ∈ Pb, rectProb (P.parts[i.1]'i.2) := by
    rw [sum_rectProb_color P b₁]; exact hμ_lb
  have hPb_ne : Pb.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hPb_sum
    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (c + 1) := by positivity
    linarith
  obtain ⟨i, hi, hi_max⟩ := Finset.exists_max_image Pb (fun i => rectProb (P.parts[i.1]'i.2)) hPb_ne
  have hprob_lb : (2 : ℝ)⁻¹ ^ (2 * c + 1) ≤ rectProb (P.parts[i.1]'i.2) := by
    have hcard_le : (Pb.card : ℝ) ≤ (2 : ℝ) ^ c := by
      have h1 : Pb.card ≤ P.parts.length := (Finset.card_le_univ Pb).trans (by simp)
      have h2 : Pb.card ≤ 2 ^ c := h1.trans hP
      exact_mod_cast h2
    have hsum_le : ∑ j ∈ Pb, rectProb (P.parts[j.1]'j.2) ≤ (2 : ℝ) ^ c * rectProb (P.parts[i.1]'i.2) := by
      calc
        ∑ j ∈ Pb, rectProb (P.parts[j.1]'j.2) ≤ ∑ _j ∈ Pb, rectProb (P.parts[i.1]'i.2) :=
          Finset.sum_le_sum fun j hj => hi_max j hj
        _ = (Pb.card : ℝ) * rectProb (P.parts[i.1]'i.2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ c * rectProb (P.parts[i.1]'i.2) :=
              mul_le_mul_of_nonneg_right hcard_le (rectProb_bounds _).1
    have hmul := mul_le_mul_of_nonneg_left (hPb_sum.trans hsum_le)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ c)
    have hl : (2 : ℝ)⁻¹ ^ c * (2 : ℝ)⁻¹ ^ (c + 1) = (2 : ℝ)⁻¹ ^ (2 * c + 1) := by
      rw [← pow_add]; congr 1; omega
    have hr : (2 : ℝ)⁻¹ ^ c * ((2 : ℝ) ^ c * rectProb (P.parts[i.1]'i.2)) =
        rectProb (P.parts[i.1]'i.2) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
    linarith
  have hA_le1 := (fourierCoeff_boolZeroOne_zero_bounds (P.parts[i.1]'i.2).A).2
  have hB_le1 := (fourierCoeff_boolZeroOne_zero_bounds (P.parts[i.1]'i.2).B).2
  have hA_nn := (fourierCoeff_boolZeroOne_zero_bounds (P.parts[i.1]'i.2).A).1
  have hB_nn := (fourierCoeff_boolZeroOne_zero_bounds (P.parts[i.1]'i.2).B).1
  refine ⟨b₁, P.parts[i.1]'i.2, List.getElem_mem i.2, (Finset.mem_filter.mp hi).2, hmaj, ?_, ?_⟩
  · dsimp only [rectProb] at hprob_lb; nlinarith
  · dsimp only [rectProb] at hprob_lb; nlinarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

private theorem hhl_mono_coset_aux (c : Nat) :
    ∀ (t m : Nat) (h : Assignment m → Bool)
      (P : MonoRectPartition (xorLift h)),
      P.size ≤ 2 ^ c →
      HasCCCost (xorLift h) c →
      64 * rectPartitionEntropy P < (t : ℝ) + 1 →
      ∃ (V : LinearSubspace m) (a₀ : Assignment m) (b₀ : Bool),
        subspaceCodim V ≤ t * hhlStepConst * (c + 1) ^ 4 ∧
        ∀ u : Assignment (subspaceDim V), restrictFn h V a₀ u = b₀ := by
  intro t
  induction t with
  | zero =>
      intro m h P hP hcc hent
      by_cases hconst : ∃ b₀ : Bool, ∀ x : Assignment m, h x = b₀
      · obtain ⟨b₀, hb₀⟩ := hconst
        refine ⟨(⊤ : LinearSubspace m), vecZero m, b₀, ?_, fun u => hb₀ _⟩
        have htop : subspaceDim (⊤ : LinearSubspace m) = m := by
          dsimp only [subspaceDim]
          rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
        have hd := subspaceDim_add_subspaceCodim (⊤ : LinearSubspace m)
        omega
      · exfalso
        obtain ⟨b₁, r, hr_mem, hr_val, hmaj, hA_lb, hB_lb⟩ :=
          minority_rect_of_partition hconst hcc P hP
        have hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m) :=
          lt_of_lt_of_le (by positivity) hA_lb
        have hβ : 0 < fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero m) :=
          lt_of_lt_of_le (by positivity) hB_lb
        have hsub : ∀ a b : Assignment m, r.A a = true → r.B b = true →
            decide (h (vecXor a b) = b₁) = true := by
          intro a b ha hb
          rw [decide_eq_true_eq, ← hr_val]
          exact P.monochromatic r hr_mem a b (by simp [MonoRect.mem, ha, hb])
        obtain ⟨V, a₀, _, h34⟩ :=
          sanders_dense_coset_of_sumset_subset (fun x => decide (h x = b₁)) r.A r.B hα hβ hsub
        have h14 : fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (restrictFn h V a₀ u = !b₁)))
            (vecZero (subspaceDim V)) ≤ 1 / 4 := by
          have hcomp : fourierCoeff ℝ (boolZeroOne ℝ (restrictFn (fun x => decide (h x = b₁)) V a₀))
                (vecZero (subspaceDim V)) +
              fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (restrictFn h V a₀ u = !b₁)))
                (vecZero (subspaceDim V)) = 1 := by
            dsimp only [fourierCoeff]
            simp only [walshCharF_zero_left, mul_one, ← mul_add, ← Finset.sum_add_distrib]
            have hpt : ∀ u : Assignment (subspaceDim V),
                boolZeroOne ℝ (restrictFn (fun x => decide (h x = b₁)) V a₀) u +
                boolZeroOne ℝ (fun u => decide (restrictFn h V a₀ u = !b₁)) u = 1 := by
              intro u; dsimp only [boolZeroOne, restrictFn]
              rcases Bool.eq_false_or_eq_true (h (vecXor a₀ (subspaceEmbed V u))) with hx | hx <;>
                rcases Bool.eq_false_or_eq_true b₁ with hb | hb <;> simp [hx, hb]
            simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one]
            push_cast; exact inv_mul_cancel₀ (by positivity)
          linarith
        obtain ⟨w₀, w'₀, hdrop⟩ := entropy_drop_of_biased_coset P V a₀ (!b₁) hmaj h14
        have hnn := rectPartitionEntropy_nonneg (restrictRectPartition P V w₀ w'₀)
        simp only [Nat.cast_zero, zero_add] at hent
        linarith
  | succ t ih =>
      intro m h P hP hcc hent
      by_cases hconst : ∃ b₀ : Bool, ∀ x : Assignment m, h x = b₀
      · obtain ⟨b₀, hb₀⟩ := hconst
        refine ⟨(⊤ : LinearSubspace m), vecZero m, b₀, ?_, fun u => hb₀ _⟩
        have htop : subspaceDim (⊤ : LinearSubspace m) = m := by
          dsimp only [subspaceDim]
          rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
        have hd := subspaceDim_add_subspaceCodim (⊤ : LinearSubspace m)
        omega
      · obtain ⟨b₁, r, hr_mem, hr_val, hmaj, hA_lb, hB_lb⟩ :=
          minority_rect_of_partition hconst hcc P hP
        have hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m) :=
          lt_of_lt_of_le (by positivity) hA_lb
        have hβ : 0 < fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero m) :=
          lt_of_lt_of_le (by positivity) hB_lb
        have hsub : ∀ a b : Assignment m, r.A a = true → r.B b = true →
            decide (h (vecXor a b) = b₁) = true := by
          intro a b ha hb
          rw [decide_eq_true_eq, ← hr_val]
          exact P.monochromatic r hr_mem a b (by simp [MonoRect.mem, ha, hb])
        obtain ⟨V₁, a₀, hcod1_r, h34⟩ :=
          sanders_dense_coset_of_sumset_subset (fun x => decide (h x = b₁)) r.A r.B hα hβ hsub
        have hcod1 : subspaceCodim V₁ ≤ hhlStepConst * (c + 1) ^ 4 := by
          have hlogA : Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m)) + 1 ≤
              2 * ((c : ℝ) + 1) := by
            have hinv : 1 / fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m) ≤ (2 : ℝ) ^ (2 * c + 1) := by
              rw [div_le_iff₀ hα]
              have h1 := mul_le_mul_of_nonneg_left hA_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * c + 1))
              rwa [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow] at h1
            have hl := Real.log_le_log (by positivity) hinv
            rw [Real.log_pow] at hl
            push_cast at hl
            nlinarith [log_two_le_one]
          have hlogB : Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero m)) + 1 ≤
              2 * ((c : ℝ) + 1) := by
            have hinv : 1 / fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero m) ≤ (2 : ℝ) ^ (2 * c + 1) := by
              rw [div_le_iff₀ hβ]
              have h1 := mul_le_mul_of_nonneg_left hB_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * c + 1))
              rwa [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow] at h1
            have hl := Real.log_le_log (by positivity) hinv
            rw [Real.log_pow] at hl
            push_cast at hl
            nlinarith [log_two_le_one]
          have hlogA_nn : 0 ≤ Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m)) + 1 := by
            have := Real.log_nonneg ((one_le_div hα).mpr (fourierCoeff_boolZeroOne_zero_bounds r.A).2)
            linarith
          have hlogB_nn : 0 ≤ Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero m)) + 1 := by
            have := Real.log_nonneg ((one_le_div hβ).mpr (fourierCoeff_boolZeroOne_zero_bounds r.B).2)
            linarith
          have hpow3 : (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m)) + 1) ^ 3 ≤
              (2 * ((c : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ hlogA_nn hlogA 3
          have hprod : (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ r.A) (vecZero m)) + 1) ^ 3 *
              (Real.log (1 / fourierCoeff ℝ (boolZeroOne ℝ r.B) (vecZero m)) + 1) ≤
              16 * ((c : ℝ) + 1) ^ 4 := by
            have h1 := mul_le_mul hpow3 hlogB hlogB_nn (by positivity)
            linarith [show (2 * ((c : ℝ) + 1)) ^ 3 * (2 * ((c : ℝ) + 1)) =
              16 * ((c : ℝ) + 1) ^ 4 by ring]
          have hreal : (subspaceCodim V₁ : ℝ) ≤ ((hhlStepConst * (c + 1) ^ 4 : Nat) : ℝ) := by
            dsimp only [hhlStepConst]
            push_cast
            have hm := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (sandersConst : ℝ))
            linarith [hcod1_r, hm]
          exact_mod_cast hreal
        have h14 : fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (restrictFn h V₁ a₀ u = !b₁)))
            (vecZero (subspaceDim V₁)) ≤ 1 / 4 := by
          have hcomp : fourierCoeff ℝ (boolZeroOne ℝ (restrictFn (fun x => decide (h x = b₁)) V₁ a₀))
                (vecZero (subspaceDim V₁)) +
              fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (restrictFn h V₁ a₀ u = !b₁)))
                (vecZero (subspaceDim V₁)) = 1 := by
            dsimp only [fourierCoeff]
            simp only [walshCharF_zero_left, mul_one, ← mul_add, ← Finset.sum_add_distrib]
            have hpt : ∀ u : Assignment (subspaceDim V₁),
                boolZeroOne ℝ (restrictFn (fun x => decide (h x = b₁)) V₁ a₀) u +
                boolZeroOne ℝ (fun u => decide (restrictFn h V₁ a₀ u = !b₁)) u = 1 := by
              intro u; dsimp only [boolZeroOne, restrictFn]
              rcases Bool.eq_false_or_eq_true (h (vecXor a₀ (subspaceEmbed V₁ u))) with hx | hx <;>
                rcases Bool.eq_false_or_eq_true b₁ with hb | hb <;> simp [hx, hb]
            simp_rw [hpt, Finset.sum_const, Finset.card_univ, card_assignment, nsmul_eq_mul, mul_one]
            push_cast; exact inv_mul_cancel₀ (by positivity)
          linarith
        obtain ⟨w₀, w'₀, hdrop⟩ := entropy_drop_of_biased_coset P V₁ a₀ (!b₁) hmaj h14
        let a₁ := vecXor (cosetRep V₁ w₀) (cosetRep V₁ w'₀)
        let P' := restrictRectPartition P V₁ w₀ w'₀
        have hP' : P'.size ≤ 2 ^ c := by rw [restrictRectPartition_size]; exact hP
        have hcc' : HasCCCost (xorLift (restrictFn h V₁ a₁)) c := hasCCCost_restrictFn V₁ a₁ hcc
        have hent' : 64 * rectPartitionEntropy P' < (t : ℝ) + 1 := by
          push_cast at hent
          linarith [hdrop, hent]
        obtain ⟨V₂, a₂, b₀, hcod2, hmono2⟩ := ih (subspaceDim V₁) (restrictFn h V₁ a₁) P' hP' hcc' hent'
        have hcomp := compose_restrictFn V₁ a₁ V₂ a₂
        let W := composeSubspace V₁ V₂
        obtain ⟨e, he⟩ := hcomp.2
        refine ⟨W, vecXor a₁ (subspaceEmbed V₁ a₂), b₀, ?_, fun u => ?_⟩
        · rw [hcomp.1]
          have hmul : (t + 1) * hhlStepConst * (c + 1) ^ 4 =
              hhlStepConst * (c + 1) ^ 4 + t * hhlStepConst * (c + 1) ^ 4 := by ring
          omega
        · rw [he h u]; exact hmono2 (e u)

/-- **Direct Live Discharge of `PNP.HHLXORProtocolToPDTReduction.HHLMonoSubspaceSpec`:**
Every non-trivial XOR function `h` with `D^{cc}(h ∘ ⊕) ≤ c` possesses a monochromatic affine
coset `a₀ + V` of codimension at most `hhlMonoConst * (c + 1) ^ 5`. -/
theorem hhl_mono_subspace_spec_holds : HHLMonoSubspaceSpec hhlMonoConst := by
  intro m c h _ hcc
  obtain ⟨P, hP⟩ := PNP.DeterministicQueryLiftingCore.hasCCCost_implies_hasRectPartition hcc
  have hent_le : rectPartitionEntropy P ≤ (c : ℝ) := by
    have h1 := rectPartitionEntropy_le_log_size P
    have hMpos : (0 : ℝ) < (P.size : ℝ) := by
      have := P.one_le_size (vecZero m) (vecZero m)
      exact_mod_cast (by omega : 0 < P.size)
    have h2 : Real.log (P.size : ℝ) ≤ Real.log ((2 ^ c : Nat) : ℝ) :=
      Real.log_le_log hMpos (by exact_mod_cast hP)
    have h3 : Real.log ((2 ^ c : Nat) : ℝ) ≤ (c : ℝ) := by
      have hpow : ((2 ^ c : Nat) : ℝ) = (2 : ℝ) ^ c := by norm_cast
      rw [hpow, Real.log_pow]
      nlinarith [log_two_le_one]
    linarith
  have hent_lt : 64 * rectPartitionEntropy P < ((64 * c : Nat) : ℝ) + 1 := by
    push_cast; linarith
  obtain ⟨V, a₀, b₀, hcod, hmono⟩ := hhl_mono_coset_aux c (64 * c) m h P hP hcc hent_lt
  refine ⟨V, a₀, b₀, ?_, hmono⟩
  calc
    subspaceCodim V ≤ (64 * c) * hhlStepConst * (c + 1) ^ 4 := hcod
    _ ≤ (64 * (c + 1)) * hhlStepConst * (c + 1) ^ 4 := by
          have : 64 * c ≤ 64 * (c + 1) := by omega
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    _ = hhlMonoConst * (c + 1) ^ 5 := by dsimp only [hhlMonoConst]; ring

/-- Existential form of the unconditional Hatami–Hosseini–Lovett monochromatic-subspace discharge. -/
theorem exists_hhl_mono_subspace_spec : ∃ C_H : Nat, HHLMonoSubspaceSpec C_H :=
  ⟨hhlMonoConst, hhl_mono_subspace_spec_holds⟩

/-! ## Section 4: Unconditional `PDT(f) ≤ O(D^{cc}(f ∘ ⊕)⁶)` & Two-Sided Equivalence -/

/-- **Unconditional Hatami–Hosseini–Lovett `O(c⁶)` Theorem (`hhl18_unconditional_pdt_le_pow6`):**
For every Boolean function `f : Assignment n → Bool`,
`HasCCCost (xorLift f) c → HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6)`.
Proved unconditionally via live `hhl_pdt_le_pow6_of_monoSubspace hhl_mono_subspace_spec_holds`. -/
theorem hhl18_unconditional_pdt_le_pow6 {n c : Nat} {f : Assignment n → Bool}
    (hcc : HasCCCost (xorLift f) c) :
    HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6) :=
  hhl_pdt_le_pow6_of_monoSubspace hhl_mono_subspace_spec_holds hcc

/-- **Unconditional Two-Sided XOR-Protocol / Parity-Decision-Tree Equivalence:**
For every `f : Assignment n → Bool`:
1. `HasPDTDepth f d → HasCCCost (xorLift f) (2 * d)`;
2. `HasCCCost (xorLift f) c → HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6)`;
3. `HasCCCost (xorLift f) c → Nat.log 2 (xorMatrix (boolSign ℚ f)).rank ≤ c`. -/
theorem hhl18_unconditional_two_sided_equivalence {n : Nat} (f : Assignment n → Bool) :
    (∀ d : Nat, HasPDTDepth f d → HasCCCost (xorLift f) (2 * d)) ∧
    (∀ c : Nat, HasCCCost (xorLift f) c →
      HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6) ∧
      HasCCCost (xorLift f) (2 * ((hhlMonoConst + 1) * (c + 1) ^ 6)) ∧
      Nat.log 2 (xorMatrix (boolSign ℚ f)).rank ≤ c) := by
  have heq := hhl_two_sided_equivalence f
  refine ⟨heq.1, fun c hcc => ?_⟩
  have h1 := heq.2.2.1 hhl_mono_subspace_spec_holds hcc
  have h2 := (heq.2.1 c hcc).2
  exact ⟨h1.1, h1.2, h2⟩

/-- **Unconditional `PDT`-to-Communication Lower Bound (`ccCost_lb_of_pdt_lb`):**
Contrapositive of `hhl18_unconditional_pdt_le_pow6`: if `¬ HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6)`,
then `¬ HasCCCost (xorLift f) c` (i.e. `D^{cc}(f ∘ ⊕) ≥ Ω(PDT(f)^{1/6})`). -/
theorem ccCost_lb_of_pdt_lb {n c : Nat} {f : Assignment n → Bool}
    (hpdt : ¬ HasPDTDepth f ((hhlMonoConst + 1) * (c + 1) ^ 6)) :
    ¬ HasCCCost (xorLift f) c :=
  fun hcc => hpdt (hhl18_unconditional_pdt_le_pow6 hcc)

end PNP.HHLMonochromaticSubspaceDischarge
