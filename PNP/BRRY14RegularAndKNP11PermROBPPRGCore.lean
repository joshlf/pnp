/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BCG20CL20WPRGErrorReductionTheorem
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94SpectralExpanderCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.WeightedPRGPseudodistCore

/-!
# Regular ROBP PRGs (`BRRY '14`) & Constant-Width Permutation PRGs (`KNP '11`, `De '11`, `St '13`)

This module formalizes pseudorandom generators for regular and permutation read-once branching
programs (`ROBP`):

1. **Mark Braverman, Anup Rao, Ran Raz, and Amir Yehudayoff (`BRRY '14`):**
   *Pseudorandom Generators for Regular Branching Programs*, *SIAM Journal on Computing*
   43(3):973–986, 2014 (`doi:10.1137/120875673`).
   - Formalizes `IsRegularROBP` via the mandatory uniform in-degree `= 2` guard, proves exact
     equivalence with doubly-stochastic layer matrices (`isRegularROBP_iff_avgStepMat_doublyStochastic`),
     establishes the `L₁`/`L₂` dispersion potential `brryPsi` and telescoping weight bound
     `progWeight_unit_le` (`≤ 2 w^2`), and instantiates `INW94`'s explicit `concreteTower`
     at `brryEll` to prove an `O(log n · (log log n + log(w / ε)))`-seed explicit PRG fooling all
     regular width-`w`, length-`2 ^ k` ROBPs within `2 ^ (-e)` (`brry14_regular_robp_prg`).
   - Constructs explicit non-regular funnel counterexamples (`nonRegularFunnelROBP`,
     `nonRegularFunnelProg`) violating uniform in-degree `= 2`, proving linear weight blowup `Ω(L)`
     vs. the regular `O(w^2)` ceiling and proving that regular ROBPs strictly generalize permutation
     ROBPs (`regularNotPermROBP`).

2. **Michal Koucký, Prajakta Nimbhorkar, and Pavel Pudlák (`KNP '11`):**
   *Pseudorandom Generators for Group Products*, *STOC 2011* (`doi:10.1145/1993636.1993672`),
   **Anindya De (`De '11`):** *Pseudorandomness for Permutation and Regular Branching Programs*,
   *CCC 2011* (`doi:10.1109/CCC.2011.23`), and **John P. Steinberger (`Steinberger '13`):**
   *The Distinguishability of Product Distributions by Read-Once Branching Programs*,
   *CCC 2013* (`doi:10.1109/CCC.2013.33`).
   - Proves an explicit `O(log(n / ε))` AGHP small-bias PRG for all width-`2` (and `𝔽₂^r`-abelian)
     permutation ROBPs (`knp11_width2_perm_small_bias_prg`), De '11 geometric error damping
     `≤ η / (1 - α)` across mixing blocks (`de11_permROBP_geometric_damping`), Steinberger '13
     product-distribution distinguishability bounds (`steinberger13_product_rowL1_telescoping`,
     `steinberger13_perm_product_l2_telescoping`), and the asymptotic seed separation `O_W(log(n / ε))`
     vs. BRRY '14 `O(log n · log log n)` and INW '94 `O(log² n)` (`knp11_const_width_beats_brry14_and_inw94`).

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/google-deepmind/formal-papers`
(`ReadOnceCoin.lean`, for `w ≤ 2` coin-flip bounds) and
`https://github.com/cslib-community/cslib-frontier` (`INW.lean`), which this module credits without
duplicating.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BRRY14RegularAndKNP11PermROBPPRGCore

open scoped BigOperators Matrix
open Finset PNP.NisanZuckermanBlockSourcePRG PNP.WeightedPRGPseudodistCore
open PNP.BCG20CL20WPRGErrorReductionTheorem
open PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem

/-! ## Section 1: Uniform In-Degree Regular ROBPs & `BRRY '14` Potential Telescoping -/

section RegularROBPAndPotential

/-- Total number of incoming transitions into vertex `v` at layer `i` of `M : ROBP W L` across
both input bits `false` and `true`. -/
def robpInDegree {W L : Nat} (M : ROBP W L) (i : Fin L) (v : Fin W) : Nat :=
  (Finset.univ.filter fun u : Fin W => M.step i u false = v).card +
  (Finset.univ.filter fun u : Fin W => M.step i u true = v).card

/-- **Uniform In-Degree Regularity Guard (`IsRegularROBP`):**
Every layer `i : Fin L` and every vertex `v : Fin W` has total in-degree exactly `2`
(`robpInDegree M i v = 2`). Equivalently, every layer's uniform transition matrix is doubly
stochastic. -/
def IsRegularROBP {W L : Nat} (M : ROBP W L) : Prop :=
  ∀ (i : Fin L) (v : Fin W), robpInDegree M i v = 2

/-- Column sum of `avgStepMat M i` at vertex `v` equals `(robpInDegree M i v : ℝ) / 2`. -/
theorem col_sum_avgStepMat_eq_inDegree {W L : Nat} (M : ROBP W L) (i : Fin L) (v : Fin W) :
    ∑ u : Fin W, avgStepMat M i u v = (robpInDegree M i v : ℝ) / 2 := by
  simp only [avgStepMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, stepMat]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h0 : ∑ u : Fin W, (if M.step i u false = v then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun u : Fin W => M.step i u false = v).card : ℝ) := by
    simp [Finset.sum_boole]
  have h1 : ∑ u : Fin W, (if M.step i u true = v then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun u : Fin W => M.step i u true = v).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [h0, h1]
  unfold robpInDegree
  push_cast
  ring

/-- **Exact Characterization of Regular ROBPs (`isRegularROBP_iff_avgStepMat_doublyStochastic`):**
`M : ROBP W L` has uniform in-degree `2` everywhere iff every layer transition matrix
`avgStepMat M i` is doubly stochastic. -/
theorem isRegularROBP_iff_avgStepMat_doublyStochastic {W L : Nat} (M : ROBP W L) :
    IsRegularROBP M ↔ ∀ i : Fin L, IsDoublyStochastic (avgStepMat M i) := by
  constructor
  · intro hreg i
    refine ⟨avgStepMat_rowStochastic M i, fun v => ?_⟩
    rw [col_sum_avgStepMat_eq_inDegree, hreg i v]
    norm_num
  · intro hds i v
    have hcol := (hds i).2 v
    rw [col_sum_avgStepMat_eq_inDegree] at hcol
    have hcast : ((robpInDegree M i v : Nat) : ℝ) = 2 := by linarith
    exact_mod_cast hcast

/-- Every `StatePermROBP` is automatically a regular ROBP (`IsRegularROBP P.toROBP`). -/
theorem statePermROBP_isRegularROBP {W L : Nat} (P : StatePermROBP W L) :
    IsRegularROBP P.toROBP := by
  rw [isRegularROBP_iff_avgStepMat_doublyStochastic]
  exact fun i => statePermROBP_avgStepMat_doublyStochastic P i

/-- In any regular ROBP, `unifMat M` is doubly stochastic, so uniform vertex weights `1 / W`
are preserved across all layers. -/
theorem isRegularROBP_unifMat_doublyStochastic {W L : Nat} (M : ROBP W L)
    (hreg : IsRegularROBP M) :
    IsDoublyStochastic (unifMat M) := by
  have hds := (isRegularROBP_iff_avgStepMat_doublyStochastic M).mp hreg
  have hfrom : ∀ (k m : Nat) (hk : k + m ≤ L), IsDoublyStochastic (unifMatFrom M k m hk) := by
    intro k m
    induction m with
    | zero =>
        intro hk
        exact ⟨unifMatFrom_rowStochastic M k 0 hk, fun v => by simp [unifMatFrom, Matrix.one_apply]⟩
    | succ m ih =>
        intro hk
        exact isDoublyStochastic_mul (ih (by omega)) (hds ⟨k + m, by omega⟩)
  exact hfrom 0 L (by omega)

/-- **BRRY Pairwise `L₁` Dispersion Potential (`brryPsi`):**
`brryPsi q = (1/2) * ∑ u v, |q u - q v|` on `Fin W → ℝ`. -/
noncomputable def brryPsi {W : Nat} (q : Fin W → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ u : Fin W, ∑ v : Fin W, |q u - q v|

/-- `brryPsi` is always nonnegative. -/
theorem brryPsi_nonneg {W : Nat} (q : Fin W → ℝ) : 0 ≤ brryPsi q := by
  unfold brryPsi
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- For any `[0, 1]`-valued vector `q : Fin W → ℝ`, `brryPsi q ≤ W ^ 2 / 2`. -/
theorem brryPsi_unit_le {W : Nat} (q : Fin W → ℝ) (hq : ∀ v : Fin W, 0 ≤ q v ∧ q v ≤ 1) :
    brryPsi q ≤ (W : ℝ) ^ 2 / 2 := by
  unfold brryPsi
  have hterm : ∀ u v : Fin W, |q u - q v| ≤ 1 := by
    intro u v
    rw [abs_le]
    have hu := hq u
    have hv := hq v
    constructor <;> linarith
  calc (2 : ℝ)⁻¹ * ∑ u : Fin W, ∑ v : Fin W, |q u - q v|
      ≤ (2 : ℝ)⁻¹ * ∑ _u : Fin W, ∑ _v : Fin W, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v) (by norm_num)
    _ = (W : ℝ) ^ 2 / 2 := by
        simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-- Regularity double-sum identity: if `δ₀, δ₁ : Fin W → Fin W` form a `2`-regular bipartite
layer (`|{u | δ₀ u = v}| + |{u | δ₁ u = v}| = 2` for every `v`), then summing `F` over all
four endpoint pairs `(δ₀ u, δ₀ v), (δ₀ u, δ₁ v), (δ₁ u, δ₀ v), (δ₁ u, δ₁ v)` equals
`4 * ∑ x y, F x y`. -/
theorem regular_double_sum {W : Nat} (δ₀ δ₁ : Fin W → Fin W)
    (hreg : ∀ v : Fin W,
      (Finset.univ.filter fun u : Fin W => δ₀ u = v).card +
      (Finset.univ.filter fun u : Fin W => δ₁ u = v).card = 2)
    (F : Fin W → Fin W → ℝ) :
    ∑ u : Fin W, ∑ v : Fin W, (F (δ₀ u) (δ₀ v) + F (δ₀ u) (δ₁ v) + F (δ₁ u) (δ₀ v) + F (δ₁ u) (δ₁ v)) =
      4 * ∑ x : Fin W, ∑ y : Fin W, F x y := by
  have h1 : ∀ (G : Fin W → ℝ), ∑ u : Fin W, (G (δ₀ u) + G (δ₁ u)) = 2 * ∑ x : Fin W, G x := by
    intro G
    have hsplit : ∀ (f : Fin W → Fin W),
        ∑ u : Fin W, G (f u) =
        ∑ x : Fin W, ((Finset.univ.filter fun u : Fin W => f u = x).card : ℝ) * G x := by
      intro f
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin W)) f (fun u => G (f u))
      rw [← hfib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hconst : ∑ u ∈ Finset.univ.filter (fun u : Fin W => f u = x), G (f u) =
          ∑ _u ∈ Finset.univ.filter (fun u : Fin W => f u = x), G x := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, hsplit δ₀, hsplit δ₁, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcx : ((Finset.univ.filter fun u : Fin W => δ₀ u = x).card : ℝ) +
        ((Finset.univ.filter fun u : Fin W => δ₁ u = x).card : ℝ) = 2 := by
      exact_mod_cast hreg x
    calc ((Finset.univ.filter fun u : Fin W => δ₀ u = x).card : ℝ) * G x +
          ((Finset.univ.filter fun u : Fin W => δ₁ u = x).card : ℝ) * G x
        = (((Finset.univ.filter fun u : Fin W => δ₀ u = x).card : ℝ) +
           ((Finset.univ.filter fun u : Fin W => δ₁ u = x).card : ℝ)) * G x := by ring
      _ = 2 * G x := by rw [hcx]
  have houter :
      ∑ u : Fin W, ∑ v : Fin W,
        (F (δ₀ u) (δ₀ v) + F (δ₀ u) (δ₁ v) + F (δ₁ u) (δ₀ v) + F (δ₁ u) (δ₁ v)) =
      ∑ u : Fin W,
        ((∑ v : Fin W, (F (δ₀ u) (δ₀ v) + F (δ₀ u) (δ₁ v))) +
         (∑ v : Fin W, (F (δ₁ u) (δ₀ v) + F (δ₁ u) (δ₁ v)))) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [houter]
  have hinner : ∀ a : Fin W,
      ∑ v : Fin W, (F a (δ₀ v) + F a (δ₁ v)) = 2 * ∑ y : Fin W, F a y :=
    fun a => h1 (F a)
  have hstep :
      ∑ u : Fin W,
        ((∑ v : Fin W, (F (δ₀ u) (δ₀ v) + F (δ₀ u) (δ₁ v))) +
         (∑ v : Fin W, (F (δ₁ u) (δ₀ v) + F (δ₁ u) (δ₁ v)))) =
      ∑ u : Fin W, ((2 * ∑ y : Fin W, F (δ₀ u) y) + (2 * ∑ y : Fin W, F (δ₁ u) y)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hinner (δ₀ u), hinner (δ₁ u)]
  rw [hstep]
  have h2 := h1 (fun a => 2 * ∑ y : Fin W, F a y)
  rw [h2]
  have hpull : 2 * ∑ x : Fin W, 2 * ∑ y : Fin W, F x y = 4 * ∑ x : Fin W, ∑ y : Fin W, F x y := by
    rw [← Finset.mul_sum]
    ring
  exact hpull

/-- **Core Layer Potential Drop Lemma (`brry_layer_potential_drop`):**
For ANY `2`-regular transition pair `(δ₀, δ₁)` on `Fin W` with averaged transition vector
`q'(u) = (q (δ₀ u) + q (δ₁ u)) / 2`:
`∑ u, |q (δ₀ u) - q (δ₁ u)| ≤ 4 * (brryPsi q - brryPsi q')`. -/
theorem brry_layer_potential_drop {W : Nat} (δ₀ δ₁ : Fin W → Fin W)
    (hreg : ∀ v : Fin W,
      (Finset.univ.filter fun u : Fin W => δ₀ u = v).card +
      (Finset.univ.filter fun u : Fin W => δ₁ u = v).card = 2)
    (q : Fin W → ℝ) :
    let q' : Fin W → ℝ := fun u => (2 : ℝ)⁻¹ * (q (δ₀ u) + q (δ₁ u))
    ∑ u : Fin W, |q (δ₀ u) - q (δ₁ u)| ≤ 4 * (brryPsi q - brryPsi q') := by
  intro q'
  have h8psi_q : 8 * brryPsi q =
      ∑ u : Fin W, ∑ v : Fin W,
        (|q (δ₀ u) - q (δ₀ v)| + |q (δ₀ u) - q (δ₁ v)| +
         |q (δ₁ u) - q (δ₀ v)| + |q (δ₁ u) - q (δ₁ v)|) := by
    unfold brryPsi
    have hdbl := regular_double_sum δ₀ δ₁ hreg (fun x y => |q x - q y|)
    linarith
  have h8psi_q' : 8 * brryPsi q' =
      ∑ u : Fin W, ∑ v : Fin W, 2 * |(q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v))| := by
    unfold brryPsi q'
    have hpt : ∀ u v : Fin W,
        2 * |(q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v))| =
        4 * |(2 : ℝ)⁻¹ * (q (δ₀ u) + q (δ₁ u)) - (2 : ℝ)⁻¹ * (q (δ₀ v) + q (δ₁ v))| := by
      intro u v
      have heq : (2 : ℝ)⁻¹ * (q (δ₀ u) + q (δ₁ u)) - (2 : ℝ)⁻¹ * (q (δ₀ v) + q (δ₁ v)) =
          (2 : ℝ)⁻¹ * ((q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v))) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    ring
  have hdiag : ∀ u v : Fin W,
      (if u = v then 2 * |q (δ₀ u) - q (δ₁ u)| else 0) ≤
      (|q (δ₀ u) - q (δ₀ v)| + |q (δ₀ u) - q (δ₁ v)| +
       |q (δ₁ u) - q (δ₀ v)| + |q (δ₁ u) - q (δ₁ v)|) -
      2 * |(q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v))| := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, sub_self, abs_zero, mul_zero]
      rw [abs_sub_comm (q (δ₁ u)) (q (δ₀ u))]
      linarith
    · simp only [huv, ↓reduceIte]
      have htri1 : |(q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v))| ≤
          |q (δ₀ u) - q (δ₀ v)| + |q (δ₁ u) - q (δ₁ v)| := by
        have heq : (q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v)) =
            (q (δ₀ u) - q (δ₀ v)) + (q (δ₁ u) - q (δ₁ v)) := by ring
        rw [heq]
        exact abs_add_le _ _
      have htri2 : |(q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v))| ≤
          |q (δ₀ u) - q (δ₁ v)| + |q (δ₁ u) - q (δ₀ v)| := by
        have heq : (q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v)) =
            (q (δ₀ u) - q (δ₁ v)) + (q (δ₁ u) - q (δ₀ v)) := by ring
        rw [heq]
        exact abs_add_le _ _
      linarith
  have hsum_le :
      ∑ u : Fin W, 2 * |q (δ₀ u) - q (δ₁ u)| ≤ 8 * brryPsi q - 8 * brryPsi q' := by
    have hdiag_sum :
        ∑ u : Fin W, 2 * |q (δ₀ u) - q (δ₁ u)| =
        ∑ u : Fin W, ∑ v : Fin W, if u = v then 2 * |q (δ₀ u) - q (δ₁ u)| else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp
    rw [hdiag_sum, h8psi_q, h8psi_q', ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun v _ => hdiag u v
  rw [← Finset.mul_sum] at hsum_le
  linarith

/-- **BRRY Pairwise `L₂` Dispersion Potential (`brryL2Psi`):**
`brryL2Psi q = ∑ u v, (q u - q v)^2 = 2 W^2 Var(q)` on `Fin W → ℝ`. -/
def brryL2Psi {W : Nat} (q : Fin W → ℝ) : ℝ :=
  ∑ u : Fin W, ∑ v : Fin W, (q u - q v) ^ 2

/-- `brryL2Psi` is always nonnegative. -/
theorem brryL2Psi_nonneg {W : Nat} (q : Fin W → ℝ) : 0 ≤ brryL2Psi q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For any `[0, 1]`-valued vector `q : Fin W → ℝ`, `brryL2Psi q ≤ (W : ℝ) ^ 2 / 2`. -/
theorem brryL2Psi_unit_le {W : Nat} (q : Fin W → ℝ) (hq : ∀ v : Fin W, 0 ≤ q v ∧ q v ≤ 1) :
    brryL2Psi q ≤ (W : ℝ) ^ 2 / 2 := by
  unfold brryL2Psi
  have hid : ∑ u : Fin W, ∑ v : Fin W, (q u - q v) ^ 2 =
      2 * (W : ℝ) * ∑ u : Fin W, q u ^ 2 - 2 * (∑ u : Fin W, q u) ^ 2 := by
    have hexp : ∀ u v : Fin W, (q u - q v) ^ 2 = q u ^ 2 + q v ^ 2 - 2 * q u * q v :=
      fun u v => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ u : Fin W, ∑ _v : Fin W, q u ^ 2 = (W : ℝ) * ∑ u : Fin W, q u ^ 2 := by
      simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ _u : Fin W, ∑ v : Fin W, q v ^ 2 = (W : ℝ) * ∑ v : Fin W, q v ^ 2 := by
      simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h3 : ∑ u : Fin W, ∑ v : Fin W, 2 * q u * q v = 2 * (∑ u : Fin W, q u) ^ 2 := by
      have hf : ∀ u : Fin W, ∑ v : Fin W, 2 * q u * q v = (2 * q u) * ∑ v : Fin W, q v := by
        intro u; rw [Finset.mul_sum]
      simp_rw [hf]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [h1, h2, h3]
    ring
  rw [hid]
  have hsq_le : ∑ u : Fin W, q u ^ 2 ≤ ∑ u : Fin W, q u := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hu := hq u
    nlinarith
  set S : ℝ := ∑ u : Fin W, q u
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun u _ => (hq u).1
  have hSW : S ≤ (W : ℝ) := by
    calc S ≤ ∑ _u : Fin W, (1 : ℝ) := Finset.sum_le_sum fun u _ => (hq u).2
      _ = (W : ℝ) := by simp [Finset.card_fin]
  have hquad : 2 * (W : ℝ) * S - 2 * S ^ 2 ≤ (W : ℝ) ^ 2 / 2 := by
    have hdiff : (W : ℝ) ^ 2 / 2 - (2 * (W : ℝ) * S - 2 * S ^ 2) = 2 * (S - (W : ℝ) / 2) ^ 2 := by
      ring
    have hnn : 0 ≤ 2 * (S - (W : ℝ) / 2) ^ 2 := by positivity
    linarith
  have hWnn : (0 : ℝ) ≤ 2 * (W : ℝ) := by positivity
  nlinarith

/-- **Exact `L₂` Layer Potential Drop Identity (`brry_layer_l2_drop`):**
For any `2`-regular transition pair `(δ₀, δ₁)` on `Fin W` and `q'(u) = (q(δ₀ u) + q(δ₁ u)) / 2`,
`2 * W * ∑ u, (q(δ₀ u) - q(δ₁ u)) ^ 2 = 4 * (brryL2Psi q - brryL2Psi q')`.
Hence when `1 ≤ W`, total squared edge discrepancy telescopes to at most `W`. -/
theorem brry_layer_l2_drop {W : Nat} (δ₀ δ₁ : Fin W → Fin W)
    (hreg : ∀ v : Fin W,
      (Finset.univ.filter fun u : Fin W => δ₀ u = v).card +
      (Finset.univ.filter fun u : Fin W => δ₁ u = v).card = 2)
    (q : Fin W → ℝ) :
    let q' : Fin W → ℝ := fun u => (2 : ℝ)⁻¹ * (q (δ₀ u) + q (δ₁ u))
    2 * (W : ℝ) * ∑ u : Fin W, (q (δ₀ u) - q (δ₁ u)) ^ 2 =
      4 * (brryL2Psi q - brryL2Psi q') := by
  intro q'
  have h4q : 4 * brryL2Psi q =
      ∑ u : Fin W, ∑ v : Fin W,
        ((q (δ₀ u) - q (δ₀ v)) ^ 2 + (q (δ₀ u) - q (δ₁ v)) ^ 2 +
         (q (δ₁ u) - q (δ₀ v)) ^ 2 + (q (δ₁ u) - q (δ₁ v)) ^ 2) := by
    unfold brryL2Psi
    exact (regular_double_sum δ₀ δ₁ hreg (fun x y => (q x - q y) ^ 2)).symm
  have h4q' : 4 * brryL2Psi q' =
      ∑ u : Fin W, ∑ v : Fin W, ((q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v))) ^ 2 := by
    unfold brryL2Psi q'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hpt : ∀ u v : Fin W,
      ((q (δ₀ u) - q (δ₀ v)) ^ 2 + (q (δ₀ u) - q (δ₁ v)) ^ 2 +
       (q (δ₁ u) - q (δ₀ v)) ^ 2 + (q (δ₁ u) - q (δ₁ v)) ^ 2) -
      ((q (δ₀ u) + q (δ₁ u)) - (q (δ₀ v) + q (δ₁ v))) ^ 2 =
      (q (δ₀ u) - q (δ₁ u)) ^ 2 + (q (δ₀ v) - q (δ₁ v)) ^ 2 := by
    intro u v; ring
  have hdiff : 4 * (brryL2Psi q - brryL2Psi q') =
      ∑ u : Fin W, ∑ v : Fin W, ((q (δ₀ u) - q (δ₁ u)) ^ 2 + (q (δ₀ v) - q (δ₁ v)) ^ 2) := by
    rw [mul_sub, h4q, h4q', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => hpt u v
  rw [hdiff]
  have hsum : ∑ u : Fin W, ∑ v : Fin W, ((q (δ₀ u) - q (δ₁ u)) ^ 2 + (q (δ₀ v) - q (δ₁ v)) ^ 2) =
      2 * (W : ℝ) * ∑ u : Fin W, (q (δ₀ u) - q (δ₁ u)) ^ 2 := by
    have hpt1 : ∀ u : Fin W,
        ∑ v : Fin W, ((q (δ₀ u) - q (δ₁ u)) ^ 2 + (q (δ₀ v) - q (δ₁ v)) ^ 2) =
        (W : ℝ) * (q (δ₀ u) - q (δ₁ u)) ^ 2 + ∑ v : Fin W, (q (δ₀ v) - q (δ₁ v)) ^ 2 := by
      intro u
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp_rw [hpt1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  linarith

end RegularROBPAndPotential

/-! ## Section 2: `BRRY '14` Explicit `O(log n · (log log n + log(w / ε)))` Regular-ROBP PRG -/

section BRRY14ExplicitPRG

/-- Canonical `false` and `true` single-bit blocks `Block 1 = Fin 1 → Bool`. -/
def bitBlockFalse : Block 1 := fun _ => false

/-- Canonical `true` single-bit block `Block 1 = Fin 1 → Bool`. -/
def bitBlockTrue : Block 1 := fun _ => true

/-- Every element of `Block 1` equals either `bitBlockFalse` or `bitBlockTrue`. -/
theorem block1_cases (x : Block 1) : x = bitBlockFalse ∨ x = bitBlockTrue := by
  cases hx : x ⟨0, by decide⟩ with
  | false =>
      left; funext i; fin_cases i; exact hx
  | true =>
      right; funext i; fin_cases i; exact hx

/-- Inductive uniform in-degree regularity predicate for `Prog w (Block 1) k` (layered ROBPs
of length `2 ^ k` over single-bit blocks). -/
def IsRegularProg {w : Nat} : {k : Nat} → Prog w (Block 1) k → Prop
  | 0, P => ∀ v : Fin w,
      (Finset.univ.filter fun u : Fin w => P u bitBlockFalse = v).card +
      (Finset.univ.filter fun u : Fin w => P u bitBlockTrue = v).card = 2
  | k + 1, P =>
      IsRegularProg (P : Prog w (Block 1) k × Prog w (Block 1) k).1 ∧
      IsRegularProg (P : Prog w (Block 1) k × Prog w (Block 1) k).2

/-- Inductive BRRY `L₁` edge-variation weight `progWeight P q` of a program `P : Prog w (Block 1) k`
with respect to terminal payoff vector `q : Fin w → ℝ`. -/
noncomputable def progWeight {w : Nat} : {k : Nat} → Prog w (Block 1) k → (Fin w → ℝ) → ℝ
  | 0, P, q => ∑ u : Fin w, |q (P u bitBlockFalse) - q (P u bitBlockTrue)|
  | k + 1, P, q =>
      let P1 := (P : Prog w (Block 1) k × Prog w (Block 1) k).1
      let P2 := (P : Prog w (Block 1) k × Prog w (Block 1) k).2
      progWeight P1 (uniMat P2 *ᵥ q) + progWeight P2 q

/-- `progWeight P q` is always nonnegative. -/
theorem progWeight_nonneg {w : Nat} :
    ∀ (k : Nat) (P : Prog w (Block 1) k) (q : Fin w → ℝ), 0 ≤ progWeight P q
  | 0, _, _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  | k + 1, _P, _q =>
      add_nonneg (progWeight_nonneg k _ _) (progWeight_nonneg k _ _)

/-- For `k = 0` (`1` layer over `Block 1`), `(uniMat P *ᵥ q) u` equals
`(1/2) * (q (P u bitBlockFalse) + q (P u bitBlockTrue))`. -/
private theorem uniMat_zero_mulVec {w : Nat} (P : Prog w (Block 1) 0) (q : Fin w → ℝ) (u : Fin w) :
    (uniMat P *ᵥ q) u = (2 : ℝ)⁻¹ * (q (P u bitBlockFalse) + q (P u bitBlockTrue)) := by
  let e : Word (Block 1) 0 ≃ Bool :=
    { toFun := fun b => b ⟨0, by decide⟩
      invFun := fun b _ => b
      left_inv := fun b => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  have htrans : ∀ (x : Word (Block 1) 0), (transMat (k := 0) P x *ᵥ q) u = q (P u x) := by
    intro x
    change ∑ v : Fin w, transMat (k := 0) P x u v * q v = q (P u x)
    have hr : ∀ v : Fin w, transMat (k := 0) P x u v = if P u x = v then 1 else 0 := by
      intro v; rfl
    simp_rw [hr]
    rw [Finset.sum_eq_single (P u x)]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  unfold uniMat avgMat
  change ∑ v : Fin w, avg (fun x : Word (Block 1) 0 => transMat (k := 0) P x u v) * q v = _
  have hswap :
      ∑ v : Fin w, avg (fun x : Word (Block 1) 0 => transMat (k := 0) P x u v) * q v =
      avg (fun x : Word (Block 1) 0 => (transMat (k := 0) P x *ᵥ q) u) := by
    have h1 : ∀ v : Fin w,
        avg (fun x : Word (Block 1) 0 => transMat (k := 0) P x u v) * q v =
        avg (fun x : Word (Block 1) 0 => transMat (k := 0) P x u v * q v) := by
      intro v; exact (avg_mul_const _ _).symm
    simp_rw [h1]
    rw [← avg_sum]
    rfl
  rw [hswap]
  simp_rw [htrans]
  rw [← avg_equiv e.symm (fun x : Word (Block 1) 0 => q (P u x))]
  unfold avg
  rw [Fintype.sum_bool, Fintype.card_bool]
  have hf : P u (e.symm false) = P u bitBlockFalse := rfl
  have ht : P u (e.symm true) = P u bitBlockTrue := rfl
  rw [hf, ht]
  ring

/-- **Telescoping Weight Bound for Regular `Prog`s (`progWeight_le_four_brryPsi`):**
Every regular program `P : Prog w (Block 1) k` satisfies
`progWeight P q ≤ 4 * (brryPsi q - brryPsi (uniMat P *ᵥ q))`, hence `progWeight P q ≤ 2 * w ^ 2`
for every `[0, 1]`-valued payoff vector `q`. -/
theorem progWeight_le_four_brryPsi {w : Nat} :
    ∀ (k : Nat) (P : Prog w (Block 1) k) (q : Fin w → ℝ),
      IsRegularProg P → progWeight P q ≤ 4 * (brryPsi q - brryPsi (uniMat P *ᵥ q))
  | 0, P, q, hreg => by
      have hdrop := brry_layer_potential_drop (fun u => P u bitBlockFalse) (fun u => P u bitBlockTrue) hreg q
      have hfun : (fun u => (2 : ℝ)⁻¹ * (q (P u bitBlockFalse) + q (P u bitBlockTrue))) =
          uniMat P *ᵥ q := by
        funext u; exact (uniMat_zero_mulVec P q u).symm
      rw [hfun] at hdrop
      exact hdrop
  | k + 1, P, q, hreg => by
      obtain ⟨P1, P2⟩ := (P : Prog w (Block 1) k × Prog w (Block 1) k)
      have ih1 := progWeight_le_four_brryPsi k P1 (uniMat P2 *ᵥ q) hreg.1
      have ih2 := progWeight_le_four_brryPsi k P2 q hreg.2
      have hsucc : uniMat (k := k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k) *ᵥ q =
          uniMat P1 *ᵥ (uniMat P2 *ᵥ q) := by
        rw [uniMat_succ, Matrix.mulVec_mulVec]
      dsimp only [progWeight]
      rw [hsucc]
      linarith

/-- Corollary: `progWeight P q ≤ 2 * (w : ℝ) ^ 2` for every regular `P` and `[0, 1]`-valued `q`. -/
theorem progWeight_unit_le {w k : Nat} (P : Prog w (Block 1) k) (hreg : IsRegularProg P)
    (q : Fin w → ℝ) (hq : ∀ v : Fin w, 0 ≤ q v ∧ q v ≤ 1) :
    progWeight P q ≤ 2 * (w : ℝ) ^ 2 := by
  have h1 := progWeight_le_four_brryPsi k P q hreg
  have h2 := brryPsi_unit_le q hq
  have h3 := brryPsi_nonneg (uniMat P *ᵥ q)
  linarith

/-- Any row-stochastic matrix preserves `ℓ_∞` bounds on vectors (`‖A *ᵥ x‖_∞ ≤ c`). -/
private theorem rowStochastic_mulVec_abs_le {w : Nat} {A : Matrix (Fin w) (Fin w) ℝ}
    (hA : IsStochastic A) {x : Fin w → ℝ} {c : ℝ} (hc : ∀ v : Fin w, |x v| ≤ c) (u : Fin w) :
    |(A *ᵥ x) u| ≤ c := by
  change |∑ v : Fin w, A u v * x v| ≤ c
  calc |∑ v : Fin w, A u v * x v|
      ≤ ∑ v : Fin w, |A u v * x v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v : Fin w, A u v * |x v| := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (hA.1 u v)]
    _ ≤ ∑ v : Fin w, A u v * c :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hc v) (hA.1 u v)
    _ = (∑ v : Fin w, A u v) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hA.2 u, one_mul]

/-- **Pointwise Path Deviation Bound (`transMat_mulVec_sub_uniMat_le`):**
For EVERY program `P : Prog w (Block 1) k`, EVERY input `x : Word (Block 1) k`, EVERY payoff
vector `q : Fin w → ℝ`, and EVERY start state `u : Fin w`:
`|(transMat P x *ᵥ q) u - (uniMat P *ᵥ q) u| ≤ (1 / 2) * progWeight P q`. -/
theorem transMat_mulVec_sub_uniMat_le {w : Nat} :
    ∀ (k : Nat) (P : Prog w (Block 1) k) (x : Word (Block 1) k) (q : Fin w → ℝ) (u : Fin w),
      |(transMat P x *ᵥ q) u - (uniMat P *ᵥ q) u| ≤ (2 : ℝ)⁻¹ * progWeight P q
  | 0, P, x, q, u => by
      have htrans : (transMat (k := 0) P x *ᵥ q) u = q (P u x) := by
        change ∑ v : Fin w, transMat (k := 0) P x u v * q v = q (P u x)
        have hr : ∀ v : Fin w, transMat (k := 0) P x u v = if P u x = v then 1 else 0 := fun _ => rfl
        simp_rw [hr]
        rw [Finset.sum_eq_single (P u x)]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [htrans, uniMat_zero_mulVec]
      have hdiff : |q (P u x) - (2 : ℝ)⁻¹ * (q (P u bitBlockFalse) + q (P u bitBlockTrue))| =
          (2 : ℝ)⁻¹ * |q (P u bitBlockFalse) - q (P u bitBlockTrue)| := by
        rcases block1_cases x with rfl | rfl
        · have heq : q (P u bitBlockFalse) -
              (2 : ℝ)⁻¹ * (q (P u bitBlockFalse) + q (P u bitBlockTrue)) =
              (2 : ℝ)⁻¹ * (q (P u bitBlockFalse) - q (P u bitBlockTrue)) := by ring
          rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
        · have heq : q (P u bitBlockTrue) -
              (2 : ℝ)⁻¹ * (q (P u bitBlockFalse) + q (P u bitBlockTrue)) =
              (2 : ℝ)⁻¹ * -(q (P u bitBlockFalse) - q (P u bitBlockTrue)) := by ring
          rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      rw [hdiff]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.single_le_sum (f := fun v : Fin w => |q (P v bitBlockFalse) - q (P v bitBlockTrue)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
  | k + 1, P, x, q, u => by
      obtain ⟨P1, P2⟩ := (P : Prog w (Block 1) k × Prog w (Block 1) k)
      obtain ⟨x1, x2⟩ := (x : Word (Block 1) k × Word (Block 1) k)
      have hsplit :
          (transMat (k := k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k)
            ((x1, x2) : Word (Block 1) k × Word (Block 1) k) *ᵥ q) u -
          (uniMat (k := k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k) *ᵥ q) u =
          (transMat P1 x1 *ᵥ (transMat P2 x2 *ᵥ q - uniMat P2 *ᵥ q)) u +
          ((transMat P1 x1 *ᵥ (uniMat P2 *ᵥ q)) u - (uniMat P1 *ᵥ (uniMat P2 *ᵥ q)) u) := by
        rw [transMat_succ, uniMat_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_sub]
        simp only [Pi.sub_apply]
        ring
      rw [hsplit]
      have h1 : |(transMat P1 x1 *ᵥ (transMat P2 x2 *ᵥ q - uniMat P2 *ᵥ q)) u| ≤
          (2 : ℝ)⁻¹ * progWeight P2 q :=
        rowStochastic_mulVec_abs_le (transMat_stochastic P1 x1)
          (fun v => transMat_mulVec_sub_uniMat_le k P2 x2 q v) u
      have h2 : |(transMat P1 x1 *ᵥ (uniMat P2 *ᵥ q)) u - (uniMat P1 *ᵥ (uniMat P2 *ᵥ q)) u| ≤
          (2 : ℝ)⁻¹ * progWeight P1 (uniMat P2 *ᵥ q) :=
        transMat_mulVec_sub_uniMat_le k P1 x1 (uniMat P2 *ᵥ q) u
      have htri := abs_add_le
        ((transMat P1 x1 *ᵥ (transMat P2 x2 *ᵥ q - uniMat P2 *ᵥ q)) u)
        ((transMat P1 x1 *ᵥ (uniMat P2 *ᵥ q)) u - (uniMat P1 *ᵥ (uniMat P2 *ᵥ q)) u)
      dsimp only [progWeight]
      linarith

/-- Helper: `genMat T k P` is row-stochastic in the sense of `IsStochastic`. -/
private theorem genMat_isStochastic' {Lab : Nat → Type} [∀ k, Fintype (Lab k)]
    [∀ k, Nonempty (Lab k)] (T : INWTower (Block 1) Lab) {w : Nat} (k : Nat)
    (P : Prog w (Block 1) k) : IsStochastic (genMat T k P) :=
  genMat_stochastic T k P

/-- **BRRY '14 Main Linear-Weight INW Error Bound (`brry14_inw_vec_error_le`):**
If `T : INWTower (Block 1) Lab` satisfies `T.lam j ≤ Λ` (`0 ≤ Λ`) for all `j < k`, then for EVERY
program `P : Prog w (Block 1) k`, EVERY payoff vector `q : Fin w → ℝ`, and EVERY start state
`u : Fin w`:
`|(genMat T k P *ᵥ q) u - (uniMat P *ᵥ q) u| ≤ ((k : ℝ) * Λ * √w / 2) * progWeight P q`.
Combined with `progWeight_unit_le` for regular ROBPs, this eliminates the `2^k = n` exponential
error blowup of general INW! -/
theorem brry14_inw_vec_error_le {Lab : Nat → Type} [∀ k, Fintype (Lab k)]
    [∀ k, Nonempty (Lab k)] (T : INWTower (Block 1) Lab) {w : Nat} {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∀ (k : Nat) (P : Prog w (Block 1) k) (q : Fin w → ℝ) (u : Fin w),
      (∀ j : Nat, j < k → T.lam j ≤ Λ) →
      |(genMat T k P *ᵥ q) u - (uniMat P *ᵥ q) u| ≤
        ((k : ℝ) * Λ * √(w : ℝ) / 2) * progWeight P q
  | 0, P, q, u, _ => by
      have h : genMat T 0 P = uniMat P := rfl
      rw [h, sub_self, abs_zero]
      have hpw := progWeight_nonneg 0 P q
      positivity
  | k + 1, P, q, u, hlam => by
      let P1 : Prog w (Block 1) k := (P : Prog w (Block 1) k × Prog w (Block 1) k).1
      let P2 : Prog w (Block 1) k := (P : Prog w (Block 1) k × Prog w (Block 1) k).2
      change |(genMat T (k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k) *ᵥ q) u -
          (uniMat (k := k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k) *ᵥ q) u| ≤
        (((k + 1 : Nat) : ℝ) * Λ * √(w : ℝ) / 2) *
          progWeight (k := k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k) q
      set A : Seed (Block 1) Lab k → Matrix (Fin w) (Fin w) ℝ :=
        fun z => transMat P1 (inwGen T k z)
      set B : Seed (Block 1) Lab k → Matrix (Fin w) (Fin w) ℝ :=
        fun z => transMat P2 (inwGen T k z)
      have hA_eq : avgMat A = genMat T k P1 := rfl
      have hB_eq : avgMat B = genMat T k P2 := rfl
      have hdecomp :
          (genMat T (k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k) *ᵥ q) u -
          (uniMat (k := k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k) *ᵥ q) u =
          ((edgeMat (T.graph k) A B *ᵥ q) u - ((avgMat A * avgMat B) *ᵥ q) u) +
          ((genMat T k P1 *ᵥ (uniMat P2 *ᵥ q)) u - (uniMat P1 *ᵥ (uniMat P2 *ᵥ q)) u) +
          (genMat T k P1 *ᵥ (genMat T k P2 *ᵥ q - uniMat P2 *ᵥ q)) u := by
        rw [genMat_succ, uniMat_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← hA_eq, ← hB_eq, Matrix.mulVec_sub]
        dsimp only [A, B]
        simp only [Pi.sub_apply]
        ring
      -- Bound Term 2 (left subtree) and Term 3 (right subtree) by induction.
      have hT2 : |(genMat T k P1 *ᵥ (uniMat P2 *ᵥ q)) u - (uniMat P1 *ᵥ (uniMat P2 *ᵥ q)) u| ≤
          ((k : ℝ) * Λ * √(w : ℝ) / 2) * progWeight P1 (uniMat P2 *ᵥ q) :=
        brry14_inw_vec_error_le T hΛ k P1 (uniMat P2 *ᵥ q) u (fun j hj => hlam j (by omega))
      have hT3 : |(genMat T k P1 *ᵥ (genMat T k P2 *ᵥ q - uniMat P2 *ᵥ q)) u| ≤
          ((k : ℝ) * Λ * √(w : ℝ) / 2) * progWeight P2 q :=
        rowStochastic_mulVec_abs_le (genMat_isStochastic' T k P1)
          (fun v => brry14_inw_vec_error_le T hΛ k P2 q v (fun j hj => hlam j (by omega))) u
      -- Bound Term 1 (expander mixing cut) via `T.mixing k` + `transMat_mulVec_sub_uniMat_le`.
      have hT1 : |((edgeMat (T.graph k) A B *ᵥ q) u - ((avgMat A * avgMat B) *ᵥ q) u)| ≤
          (Λ * √(w : ℝ) / 2) * progWeight P2 q := by
        have h_entry2 :
            (edgeMat (T.graph k) A B *ᵥ q) u - ((avgMat A * avgMat B) *ᵥ q) u =
            ∑ r : Fin w,
              (avg (fun z : Seed (Block 1) Lab k =>
                avg (fun e : Lab k => A z u r * (B ((T.graph k).nbr z e) *ᵥ q) r)) -
               avg (fun z => A z u r) * avg (fun y => (B y *ᵥ q) r)) := by
          have h1 : (edgeMat (T.graph k) A B *ᵥ q) u =
              ∑ r : Fin w, avg (fun z : Seed (Block 1) Lab k =>
                avg (fun e : Lab k => A z u r * (B ((T.graph k).nbr z e) *ᵥ q) r)) := by
            change ∑ v : Fin w,
                (avg (fun z => avg (fun e => (A z * B ((T.graph k).nbr z e)) u v))) * q v = _
            have hstep1 : ∀ v : Fin w,
                (avg (fun z => avg (fun e => (A z * B ((T.graph k).nbr z e)) u v))) * q v =
                ∑ r : Fin w, avg (fun z => avg (fun e => A z u r * (B ((T.graph k).nbr z e) r v * q v))) := by
              intro v
              rw [← avg_mul_const]
              have h2 : (fun z => avg (fun e => (A z * B ((T.graph k).nbr z e)) u v) * q v) =
                  fun z => avg (fun e => ∑ r : Fin w, A z u r * (B ((T.graph k).nbr z e) r v * q v)) := by
                funext z
                rw [← avg_mul_const]
                congr 1; funext e
                rw [Matrix.mul_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => by ring
              simp_rw [h2, avg_sum]
            simp_rw [hstep1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← avg_sum]
            congr 1; funext z
            rw [← avg_sum]
            congr 1; funext e
            rw [← Finset.mul_sum]
            rfl
          have h2 : ((avgMat A * avgMat B) *ᵥ q) u =
              ∑ r : Fin w, avg (fun z => A z u r) * avg (fun y => (B y *ᵥ q) r) := by
            change ∑ v : Fin w, (∑ r : Fin w, avgMat A u r * avgMat B r v) * q v = _
            have hstep : ∀ v : Fin w,
                (∑ r : Fin w, avgMat A u r * avgMat B r v) * q v =
                ∑ r : Fin w, avg (fun z => A z u r) * (avg (fun y => B y r v * q v)) := by
              intro v
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hm : avgMat A u r = avg (fun z => A z u r) := rfl
              have hmb : avgMat B r v * q v = avg (fun y => B y r v * q v) := (avg_mul_const _ _).symm
              rw [mul_assoc, hm, hmb]
            simp_rw [hstep]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.mul_sum, ← avg_sum]
            rfl
          rw [h1, h2, Finset.sum_sub_distrib]
        rw [h_entry2]
        have hmix_r : ∀ r : Fin w,
            |avg (fun z : Seed (Block 1) Lab k =>
              avg (fun e : Lab k => A z u r * (B ((T.graph k).nbr z e) *ᵥ q) r)) -
             avg (fun z => A z u r) * avg (fun y => (B y *ᵥ q) r)| ≤
            T.lam k * √(avg (fun z => A z u r ^ 2)) *
              √(avg (fun y => ((B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) ^ 2)) := by
          intro r
          have hm := T.mixing k (fun z => A z u r)
            (fun y => (B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r))
          have havg0 : avg (fun y => (B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) = 0 := by
            rw [avg_sub, avg_const]; ring
          rw [havg0, mul_zero, sub_zero] at hm
          have heq :
              avg (fun z => avg (fun e => A z u r *
                ((B ((T.graph k).nbr z e) *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)))) =
              avg (fun z => avg (fun e => A z u r * (B ((T.graph k).nbr z e) *ᵥ q) r)) -
              avg (fun z => A z u r) * avg (fun y' => (B y' *ᵥ q) r) := by
            have h1 : ∀ z, avg (fun e => A z u r *
                ((B ((T.graph k).nbr z e) *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r))) =
                avg (fun e => A z u r * (B ((T.graph k).nbr z e) *ᵥ q) r) -
                A z u r * avg (fun y' => (B y' *ᵥ q) r) := by
              intro z
              have hfun : (fun e => A z u r *
                  ((B ((T.graph k).nbr z e) *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r))) =
                  fun e => A z u r * (B ((T.graph k).nbr z e) *ᵥ q) r -
                    A z u r * avg (fun y' => (B y' *ᵥ q) r) := by
                funext e; ring
              rw [hfun, avg_sub, avg_const]
            simp_rw [h1, avg_sub, avg_mul_const]
          rwa [heq] at hm
        have hvar_r : ∀ r : Fin w,
            avg (fun y : Seed (Block 1) Lab k =>
              ((B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) ^ 2) ≤
            ((2 : ℝ)⁻¹ * progWeight P2 q) ^ 2 := by
          intro r
          let c := (uniMat P2 *ᵥ q) r
          have hshift :
              avg (fun y => ((B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) ^ 2) ≤
              avg (fun y => ((B y *ᵥ q) r - c) ^ 2) := by
            have h1 := avg_sq_sub_avg_le (fun y => (B y *ᵥ q) r - c)
            have hid : ∀ y : Seed (Block 1) Lab k,
                ((B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) ^ 2 =
                (((B y *ᵥ q) r - c) - avg (fun y' => (B y' *ᵥ q) r - c)) ^ 2 := by
              intro y; rw [avg_sub, avg_const]; ring
            simp_rw [hid]
            exact h1
          have hpt_bd : ∀ y : Seed (Block 1) Lab k,
              ((B y *ᵥ q) r - c) ^ 2 ≤ ((2 : ℝ)⁻¹ * progWeight P2 q) ^ 2 := by
            intro y
            have hd := transMat_mulVec_sub_uniMat_le k P2 (inwGen T k y) q r
            rw [← sq_abs ((B y *ᵥ q) r - c)]
            exact pow_le_pow_left₀ (abs_nonneg _) hd 2
          calc avg (fun y => ((B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) ^ 2)
              ≤ avg (fun y => ((B y *ᵥ q) r - c) ^ 2) := hshift
            _ ≤ avg (fun _ : Seed (Block 1) Lab k => ((2 : ℝ)⁻¹ * progWeight P2 q) ^ 2) :=
                avg_mono hpt_bd
            _ = ((2 : ℝ)⁻¹ * progWeight P2 q) ^ 2 := avg_const _
        have hsqrt_var : ∀ r : Fin w,
            √(avg (fun y => ((B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) ^ 2)) ≤
            (2 : ℝ)⁻¹ * progWeight P2 q := by
          intro r
          have hpw := progWeight_nonneg k P2 q
          calc √(avg (fun y => ((B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) ^ 2))
              ≤ √(((2 : ℝ)⁻¹ * progWeight P2 q) ^ 2) := Real.sqrt_le_sqrt (hvar_r r)
            _ = (2 : ℝ)⁻¹ * progWeight P2 q := Real.sqrt_sq (by positivity)
        have hA_sq : ∀ r : Fin w, avg (fun z => A z u r ^ 2) ≤ (avgMat A) u r := by
          intro r
          have h01 : ∀ z, A z u r ^ 2 = A z u r := by
            intro z
            have hst : A z u r = 0 ∨ A z u r = 1 := by
              change transMat P1 (inwGen T k z) u r = 0 ∨ transMat P1 (inwGen T k z) u r = 1
              unfold transMat
              split_ifs <;> simp
            rcases hst with h | h <;> rw [h] <;> norm_num
          simp_rw [h01]
          rfl
        have hcs_w :
            (∑ r : Fin w, √((avgMat A) u r)) ^ 2 ≤ (w : ℝ) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin w))
            (fun _ => (1 : ℝ)) (fun r => √((avgMat A) u r))
          have hsumA : ∑ r : Fin w, (avgMat A) u r = 1 :=
            (avgMat_stochastic fun z => transMat_stochastic P1 (inwGen T k z)).2 u
          have hsq : ∑ r : Fin w, (√((avgMat A) u r)) ^ 2 = 1 := by
            have hnn : ∀ r : Fin w, 0 ≤ (avgMat A) u r :=
              fun r => (avgMat_stochastic fun z => transMat_stochastic P1 (inwGen T k z)).1 u r
            simp_rw [Real.sq_sqrt (hnn _)]
            exact hsumA
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hcs
          rw [hsq, mul_one] at hcs
          simpa using hcs
        have hsum_sqrt : ∑ r : Fin w, √((avgMat A) u r) ≤ √(w : ℝ) := by
          have hnn : 0 ≤ ∑ r : Fin w, √((avgMat A) u r) :=
            Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
          exact Real.le_sqrt_of_sq_le hcs_w
        have hlamk : T.lam k ≤ Λ := hlam k (Nat.lt_succ_self k)
        calc |∑ r : Fin w,
              (avg (fun z => avg (fun e => A z u r * (B ((T.graph k).nbr z e) *ᵥ q) r)) -
               avg (fun z => A z u r) * avg (fun y => (B y *ᵥ q) r))|
            ≤ ∑ r : Fin w,
                |avg (fun z => avg (fun e => A z u r * (B ((T.graph k).nbr z e) *ᵥ q) r)) -
                 avg (fun z => A z u r) * avg (fun y => (B y *ᵥ q) r)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r : Fin w,
                T.lam k * √(avg (fun z => A z u r ^ 2)) *
                  √(avg (fun y => ((B y *ᵥ q) r - avg (fun y' => (B y' *ᵥ q) r)) ^ 2)) :=
              Finset.sum_le_sum fun r _ => hmix_r r
          _ ≤ ∑ r : Fin w,
                Λ * √((avgMat A) u r) * ((2 : ℝ)⁻¹ * progWeight P2 q) := by
              refine Finset.sum_le_sum fun r _ => ?_
              have h1 := T.lam_nonneg k
              have h2 := Real.sqrt_le_sqrt (hA_sq r)
              have h3 := hsqrt_var r
              have hpw := progWeight_nonneg k P2 q
              refine mul_le_mul (mul_le_mul hlamk h2 (Real.sqrt_nonneg _) hΛ) h3
                (Real.sqrt_nonneg _) (by positivity)
          _ = (Λ * ((2 : ℝ)⁻¹ * progWeight P2 q)) * ∑ r : Fin w, √((avgMat A) u r) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
          _ ≤ (Λ * ((2 : ℝ)⁻¹ * progWeight P2 q)) * √(w : ℝ) := by
              have hpw := progWeight_nonneg k P2 q
              exact mul_le_mul_of_nonneg_left hsum_sqrt (by positivity)
          _ = (Λ * √(w : ℝ) / 2) * progWeight P2 q := by ring
      rw [hdecomp]
      have hpw1 := progWeight_nonneg k P1 (uniMat P2 *ᵥ q)
      have hpw2 := progWeight_nonneg k P2 q
      have hstep_pos : 0 ≤ (Λ * √(w : ℝ) / 2) * progWeight P1 (uniMat P2 *ᵥ q) := by positivity
      calc |((edgeMat (T.graph k) A B *ᵥ q) u - ((avgMat A * avgMat B) *ᵥ q) u) +
            ((genMat T k P1 *ᵥ (uniMat P2 *ᵥ q)) u - (uniMat P1 *ᵥ (uniMat P2 *ᵥ q)) u) +
            (genMat T k P1 *ᵥ (genMat T k P2 *ᵥ q - uniMat P2 *ᵥ q)) u|
          ≤ |((edgeMat (T.graph k) A B *ᵥ q) u - ((avgMat A * avgMat B) *ᵥ q) u) +
              ((genMat T k P1 *ᵥ (uniMat P2 *ᵥ q)) u - (uniMat P1 *ᵥ (uniMat P2 *ᵥ q)) u)| +
            |(genMat T k P1 *ᵥ (genMat T k P2 *ᵥ q - uniMat P2 *ᵥ q)) u| := abs_add_le _ _
        _ ≤ (|((edgeMat (T.graph k) A B *ᵥ q) u - ((avgMat A * avgMat B) *ᵥ q) u)| +
              |(genMat T k P1 *ᵥ (uniMat P2 *ᵥ q)) u - (uniMat P1 *ᵥ (uniMat P2 *ᵥ q)) u|) +
            |(genMat T k P1 *ᵥ (genMat T k P2 *ᵥ q - uniMat P2 *ᵥ q)) u| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (Λ * √(w : ℝ) / 2) * progWeight P2 q +
            ((k : ℝ) * Λ * √(w : ℝ) / 2) * progWeight P1 (uniMat P2 *ᵥ q) +
            ((k : ℝ) * Λ * √(w : ℝ) / 2) * progWeight P2 q := by linarith [hT1, hT2, hT3]
        _ ≤ (((k + 1 : Nat) : ℝ) * Λ * √(w : ℝ) / 2) *
              (progWeight P1 (uniMat P2 *ᵥ q) + progWeight P2 q) := by
            push_cast; linarith

/-- BRRY '14 slack exponent `brrySlack` absorbing `1 + 2 * ℓ * k`. -/
def brrySlack (k c e : Nat) : Nat :=
  2 * (Nat.log2 (1 + 2 * k * (Nat.log2 (k + 1) + 1 + 3 * c + e) + 2 * k) + 1)

/-- BRRY '14 field size exponent `brryEll = Nat.log2 (k + 1) + 1 + 3 * c + e + brrySlack k c e`. -/
def brryEll (k c e : Nat) : Nat :=
  Nat.log2 (k + 1) + 1 + 3 * c + e + brrySlack k c e

/-- Explicit BRRY '14 seed length `1 + 2 * brryEll k c e * k` (`O(log n · (log log n + log(w/ε)))`). -/
def brrySeedBits (k c e : Nat) : Nat :=
  1 + 2 * brryEll k c e * k

/-- `brryEll k c e ≠ 0` always. -/
theorem brryEll_ne_zero (k c e : Nat) : brryEll k c e ≠ 0 := by
  unfold brryEll
  omega

/-- Slack absorption `1 + 2 * brryEll k c e * k ≤ 2 ^ brrySlack k c e`. -/
theorem brry_bits_le_two_pow_slack (k c e : Nat) :
    1 + 2 * brryEll k c e * k ≤ 2 ^ brrySlack k c e := by
  set X := 1 + 2 * k * (Nat.log2 (k + 1) + 1 + 3 * c + e) + 2 * k with hX
  set q := Nat.log2 X + 1 with hq
  have hXq : X < 2 ^ q := by
    rw [hq, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) X
  have h1 : 2 * q ≤ 2 ^ q := two_mul_le_two_pow q
  have h2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hs : brrySlack k c e = 2 * q := rfl
  have heq : 1 + 2 * brryEll k c e * k =
      (1 + 2 * k * (Nat.log2 (k + 1) + 1 + 3 * c + e)) + 2 * k * (2 * q) := by
    unfold brryEll
    rw [hs]
    ring
  rw [heq, hs]
  calc (1 + 2 * k * (Nat.log2 (k + 1) + 1 + 3 * c + e)) + 2 * k * (2 * q)
      ≤ (1 + 2 * k * (Nat.log2 (k + 1) + 1 + 3 * c + e)) * 2 ^ q + 2 * k * 2 ^ q :=
        add_le_add (Nat.le_mul_of_pos_right _ h2) (Nat.mul_le_mul_left _ h1)
    _ = X * 2 ^ q := by rw [hX]; ring
    _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ hXq.le
    _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]

/-- **BRRY '14 Regular ROBP PRG Theorem (`brry14_regular_robp_prg`):**
Using `concreteTower 1 (brryEll_ne_zero k c e)` (from `INW94ROBPAndNetworkFoolingTheorem`), the
explicit generator with `brrySeedBits k c e` seed bits `2^(-e)`-fools EVERY regular width-`w`
(`w ≤ 2 ^ c`), length-`2 ^ k` ROBP `P : Prog w (Block 1) k`. -/
theorem brry14_regular_robp_prg (k c e w : Nat) (hw : w ≤ 2 ^ c)
    (P : Prog w (Block 1) k) (hreg : IsRegularProg P) (s : Fin w) (acc : Finset (Fin w)) :
    |genAccept (concreteTower 1 (brryEll_ne_zero k c e)) k P s acc - uniAccept P s acc| ≤
      1 / 2 ^ e ∧
    Fintype.card (ConcreteSeed 1 (brryEll k c e) k) = 2 ^ brrySeedBits k c e := by
  refine ⟨?_, card_concreteSeed 1 (brryEll_ne_zero k c e) k⟩
  set ℓ := brryEll k c e
  set sl := brrySlack k c e
  set Λ : ℝ := ((1 + 2 * ℓ * k : Nat) : ℝ) / 2 ^ ℓ
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hlam_le : ∀ j : Nat, j < k → (concreteTower 1 (brryEll_ne_zero k c e)).lam j ≤ Λ :=
    fun _ hj => concreteTower_lam_le 1 (brryEll_ne_zero k c e) hj
  let q : Fin w → ℝ := fun v => if v ∈ acc then 1 else 0
  have hq : ∀ v : Fin w, 0 ≤ q v ∧ q v ≤ 1 := fun v => by dsimp only [q]; split_ifs <;> norm_num
  have hgen_eq : genAccept (concreteTower 1 (brryEll_ne_zero k c e)) k P s acc =
      (genMat (concreteTower 1 (brryEll_ne_zero k c e)) k P *ᵥ q) s := by
    have h1 := avg_accept_eq_sum P (inwGen (concreteTower 1 (brryEll_ne_zero k c e)) k) s acc
    unfold genAccept
    rw [h1]
    change ∑ v ∈ acc, genMat (concreteTower 1 (brryEll_ne_zero k c e)) k P s v =
      ∑ v : Fin w, genMat (concreteTower 1 (brryEll_ne_zero k c e)) k P s v * q v
    simp_rw [q, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1; ext v; simp
  have huni_eq : uniAccept P s acc = (uniMat P *ᵥ q) s := by
    have h1 := avg_accept_eq_sum P (fun x => x) s acc
    unfold uniAccept
    rw [h1]
    change ∑ v ∈ acc, uniMat P s v = ∑ v : Fin w, uniMat P s v * q v
    simp_rw [q, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1; ext v; simp
  rw [hgen_eq, huni_eq]
  have hvec := brry14_inw_vec_error_le (concreteTower 1 (brryEll_ne_zero k c e)) hΛ_nn k P q s hlam_le
  have hwt := progWeight_unit_le P hreg q hq
  have hN : ((1 + 2 * ℓ * k : Nat) : ℝ) ≤ 2 ^ sl := by
    exact_mod_cast brry_bits_le_two_pow_slack k c e
  have hsqrt_w : √(w : ℝ) ≤ w := by
    by_cases hw0 : w = 0
    · subst hw0; simp
    · have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast Nat.pos_of_ne_zero hw0
      calc √(w : ℝ) ≤ √((w : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (w : ℝ) := Real.sqrt_sq (Nat.cast_nonneg w)
  have hw_le : (w : ℝ) ≤ 2 ^ c := by exact_mod_cast hw
  have hpow3 : (w : ℝ) ^ 3 ≤ (2 ^ c : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg w) hw_le 3
  have hk_le : (k : ℝ) ≤ 2 ^ (Nat.log2 (k + 1) + 1) := by
    have h1 : k < 2 ^ (Nat.log2 (k + 1) + 1) := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k + 1)
      rw [Nat.log2_eq_log_two]
      omega
    exact_mod_cast h1.le
  have hℓ_eq : (2 : ℝ) ^ ℓ = 2 ^ (Nat.log2 (k + 1) + 1) * (2 ^ c) ^ 3 * 2 ^ e * 2 ^ sl := by
    dsimp only [ℓ, brryEll, sl]
    rw [pow_add, pow_add, pow_add, pow_add]
    have hc3 : (2 : ℝ) ^ (3 * c) = ((2 : ℝ) ^ c) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [hc3]
  calc |(genMat (concreteTower 1 (brryEll_ne_zero k c e)) k P *ᵥ q) s - (uniMat P *ᵥ q) s|
      ≤ ((k : ℝ) * Λ * √(w : ℝ) / 2) * progWeight P q := hvec
    _ ≤ ((k : ℝ) * Λ * (w : ℝ) / 2) * (2 * (w : ℝ) ^ 2) := by
        refine mul_le_mul ?_ hwt (progWeight_nonneg k P q) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_w (by positivity))
          (by norm_num)
    _ = (k : ℝ) * (w : ℝ) ^ 3 * Λ := by ring
    _ ≤ 2 ^ (Nat.log2 (k + 1) + 1) * (2 ^ c) ^ 3 * (2 ^ sl / 2 ^ ℓ) := by
        refine mul_le_mul (mul_le_mul hk_le hpow3 (by positivity) (by positivity))
          (div_le_div_of_nonneg_right hN (by positivity)) hΛ_nn (by positivity)
    _ = 1 / 2 ^ e := by
        rw [hℓ_eq]
        field_simp

/-- **BRRY '14 Inductive `L₂` Squared Edge-Variation Potential (`progL2Weight`):**
sum of squared edge discrepancies across all `2^k` layers of `P : Prog w (Block 1) k`. -/
noncomputable def progL2Weight {w : Nat} : {k : Nat} → Prog w (Block 1) k → (Fin w → ℝ) → ℝ
  | 0, P, q => ∑ u : Fin w, (q (P u bitBlockFalse) - q (P u bitBlockTrue)) ^ 2
  | k + 1, P, q =>
      let P1 := (P : Prog w (Block 1) k × Prog w (Block 1) k).1
      let P2 := (P : Prog w (Block 1) k × Prog w (Block 1) k).2
      progL2Weight P1 (uniMat P2 *ᵥ q) + progL2Weight P2 q

/-- **Exact `L₂`-Weight Conservation & `≤ w` Potential Bound (`progL2Weight_unit_le_width`):**
For every regular program `P : Prog w (Block 1) k` with `1 ≤ w` and every `[0, 1]`-valued `q`,
the sum of squared edge discrepancies satisfies `progL2Weight P q ≤ w`. -/
theorem progL2Weight_le_two_div_width {w : Nat} (hw : 1 ≤ w) :
    ∀ (k : Nat) (P : Prog w (Block 1) k) (q : Fin w → ℝ),
      IsRegularProg P → (w : ℝ) * progL2Weight P q = 2 * (brryL2Psi q - brryL2Psi (uniMat P *ᵥ q))
  | 0, P, q, hreg => by
      have hdrop := brry_layer_l2_drop (fun u => P u bitBlockFalse) (fun u => P u bitBlockTrue) hreg q
      have hfun : (fun u => (2 : ℝ)⁻¹ * (q (P u bitBlockFalse) + q (P u bitBlockTrue))) =
          uniMat P *ᵥ q := by
        funext u; exact (uniMat_zero_mulVec P q u).symm
      rw [hfun] at hdrop
      have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [progL2Weight]
      linarith
  | k + 1, P, q, hreg => by
      obtain ⟨P1, P2⟩ := (P : Prog w (Block 1) k × Prog w (Block 1) k)
      have ih1 := progL2Weight_le_two_div_width hw k P1 (uniMat P2 *ᵥ q) hreg.1
      have ih2 := progL2Weight_le_two_div_width hw k P2 q hreg.2
      have hsucc : uniMat (k := k + 1) ((P1, P2) : Prog w (Block 1) k × Prog w (Block 1) k) *ᵥ q =
          uniMat P1 *ᵥ (uniMat P2 *ᵥ q) := by
        rw [uniMat_succ, Matrix.mulVec_mulVec]
      dsimp only [progL2Weight]
      rw [hsucc]
      linarith

/-- For every `[0, 1]`-valued payoff `q` on a regular `w`-width program (`1 ≤ w`), `progL2Weight P q ≤ w`. -/
theorem progL2Weight_unit_le_width {w k : Nat} (hw : 1 ≤ w) (P : Prog w (Block 1) k)
    (hreg : IsRegularProg P) (q : Fin w → ℝ) (hq : ∀ v : Fin w, 0 ≤ q v ∧ q v ≤ 1) :
    progL2Weight P q ≤ (w : ℝ) := by
  have heq := progL2Weight_le_two_div_width hw k P q hreg
  have h1 := brryL2Psi_unit_le q hq
  have h2 := brryL2Psi_nonneg (uniMat P *ᵥ q)
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  nlinarith

/-- Monotonicity helper for `Nat.log2`. -/
private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h

private theorem log2_add_one_le_self (x : Nat) : Nat.log2 (x + 1) ≤ x := by
  have h : x + 1 ≤ 2 ^ x := by
    induction x with
    | zero => decide
    | succ x ih =>
        have hpos : 1 ≤ 2 ^ x := Nat.one_le_two_pow
        rw [pow_succ']
        omega
  have hmono := nat_log2_mono h
  have h2 : Nat.log2 (2 ^ x) = x := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  omega

/-- **Seed Length `O(log n · (log log n + log(w / ε)))` Upper Bound (`brrySeedBits_le`):**
`brrySeedBits k c e ≤ (16 * c + 8 * e + 24 * Nat.log2 (k + 2) + 40) * (k + 1)`. -/
theorem brrySeedBits_le (k c e : Nat) :
    brrySeedBits k c e ≤ (16 * c + 8 * e + 24 * Nat.log2 (k + 2) + 40) * (k + 1) := by
  unfold brrySeedBits brryEll brrySlack
  set X := 1 + 2 * k * (Nat.log2 (k + 1) + 1 + 3 * c + e) + 2 * k
  have hlogX : Nat.log2 X ≤ 2 * Nat.log2 (k + 2) + c + e + 8 := by
    have h1 : Nat.log2 (k + 1) + 1 ≤ k + 2 := by
      have hlk := log2_add_one_le_self k
      omega
    have hk2 : k + 2 < 2 ^ (Nat.log2 (k + 2) + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) _
    have hc1 : 3 * c + e + 1 < 2 ^ (c + e + 2) := by
      have hp : ∀ t : Nat, 3 * t + 1 < 2 ^ (t + 2) := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
            cases t with
            | zero => decide
            | succ u =>
                have ih' : 3 * (u + 1) + 1 < 2 ^ (u + 3) := ih
                have hpow : 2 ^ (u + 4) = 2 * 2 ^ (u + 3) := by
                  rw [show u + 4 = (u + 3) + 1 by omega, pow_succ']
                have hGoal : 3 * (u + 2) + 1 < 2 ^ (u + 4) := by omega
                simpa only [show u + 1 + 1 + 2 = u + 4 by omega,
                  show u + 1 + 1 = u + 2 by omega] using hGoal
      have hpow : 3 * (c + e) + 1 < 2 ^ (c + e + 2) := hp (c + e)
      have hlin : 3 * c + e + 1 ≤ 3 * (c + e) + 1 := by linarith
      exact lt_of_le_of_lt hlin hpow
    have hX_pow : X < 2 ^ (2 * Nat.log2 (k + 2) + c + e + 8) := by
      have hX_le : X ≤ 8 * (k + 2) * ((k + 2) + (3 * c + e + 1)) := by
        dsimp only [X]; nlinarith
      have hsum_pow : (k + 2) + (3 * c + e + 1) < 2 ^ (Nat.log2 (k + 2) + c + e + 4) := by
        have hA : 2 ^ (Nat.log2 (k + 2) + 1) ≤ 2 ^ (Nat.log2 (k + 2) + c + e + 3) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have hB : 2 ^ (c + e + 2) ≤ 2 ^ (Nat.log2 (k + 2) + c + e + 3) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        rw [pow_succ']
        omega
      calc X ≤ 8 * (k + 2) * ((k + 2) + (3 * c + e + 1)) := hX_le
        _ < 8 * 2 ^ (Nat.log2 (k + 2) + 1) * 2 ^ (Nat.log2 (k + 2) + c + e + 4) := by nlinarith
        _ = 2 ^ (2 * Nat.log2 (k + 2) + c + e + 8) := by
            rw [show (8 : Nat) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
            congr 1; omega
    have hm := nat_log2_mono hX_pow.le
    have hlog_pow : Nat.log2 (2 ^ (2 * Nat.log2 (k + 2) + c + e + 8)) =
        2 * Nat.log2 (k + 2) + c + e + 8 := by
      rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
    omega
  have hlogk : Nat.log2 (k + 1) ≤ Nat.log2 (k + 2) := nat_log2_mono (by omega)
  have hmul_le : 1 + 2 * (Nat.log2 (k + 1) + 1 + 3 * c + e + 2 * (Nat.log2 X + 1)) * k ≤
      (1 + 2 * (5 * Nat.log2 (k + 2) + 5 * c + 3 * e + 19)) * (k + 1) := by
    have hell : Nat.log2 (k + 1) + 1 + 3 * c + e + 2 * (Nat.log2 X + 1) ≤
        5 * Nat.log2 (k + 2) + 5 * c + 3 * e + 19 := by omega
    nlinarith
  have hcoef : (1 + 2 * (5 * Nat.log2 (k + 2) + 5 * c + 3 * e + 19)) * (k + 1) ≤
      (16 * c + 8 * e + 24 * Nat.log2 (k + 2) + 40) * (k + 1) := by
    nlinarith
  exact hmul_le.trans hcoef

private theorem succ_sq_le_eight_two_pow (u : Nat) : (u + 1) * (u + 1) ≤ 8 * 2 ^ u := by
  induction u with
  | zero => decide
  | succ u ih =>
      by_cases hu0 : u = 0
      · subst hu0; decide
      · by_cases hu1 : u = 1
        · subst hu1; decide
        · have hu2 : 2 ≤ u := by omega
          have hsq_step : (u + 1 + 1) * (u + 1 + 1) ≤ 2 * ((u + 1) * (u + 1)) := by nlinarith
          rw [pow_succ']
          omega

/-- **BRRY '14 Strictly Beats INW '94 / Nisan '92 `Θ(log² n)` (`brry14_beats_inw94_seed`):**
For constant width (`c = O(1)`) and constant/polylog error (`e = O(1)`), `brrySeedBits k c e` is
`O(k · log k) = O(log n · log log n)`, strictly smaller than `α · (k + 1)²` for all large `k`. -/
theorem brry14_beats_inw94_seed (c e : Nat) (α : ℝ) (hα : 0 < α) :
    ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
      (brrySeedBits k c e : ℝ) < α * ((k + 1 : ℝ)) ^ 2 := by
  let M : Nat := 16 * c + 8 * e + 40
  obtain ⟨S, hS⟩ := exists_nat_gt ((96 : ℝ) / α)
  have hS_pos : 1 ≤ S := by
    have : (0 : ℝ) < 96 / α := div_pos (by norm_num) hα
    have hSr : (0 : ℝ) < S := this.trans hS
    exact_mod_cast (by
      by_contra hnot
      have hS0 : S = 0 := by omega
      subst hS0; simp at hSr)
  have hS_bd : (96 : ℝ) < α * (S : ℝ) := by
    have htmp := (div_lt_iff₀ hα).mp hS
    linarith
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt ((2 * (M : ℝ)) / α)
  refine ⟨max K₁ (2 ^ (8 * S) + 4), fun k hk => ?_⟩
  have hk_K1 : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk_pow : 2 ^ (8 * S) + 4 ≤ k := (le_max_right _ _).trans hk
  have hseed := brrySeedBits_le k c e
  have hseedR : (brrySeedBits k c e : ℝ) ≤
      ((M : ℝ) + 24 * (Nat.log2 (k + 2) : ℝ)) * (k + 1 : ℝ) := by
    have hnatR : ((brrySeedBits k c e : Nat) : ℝ) ≤
        (((16 * c + 8 * e + 24 * Nat.log2 (k + 2) + 40) * (k + 1) : Nat) : ℝ) := by
      exact_mod_cast hseed
    push_cast [M] at hnatR ⊢
    linarith
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hM_lt : (M : ℝ) < (α / 2) * (k + 1 : ℝ) := by
    have h1 : (2 * (M : ℝ)) < (K₁ : ℝ) * α := (div_lt_iff₀ hα).mp hK₁
    have h2 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_K1
    nlinarith
  have hu_ge : 8 * S ≤ Nat.log2 (k + 2) := by
    have hpow : 2 ^ (8 * S) ≤ k + 2 := by omega
    have hmono := nat_log2_mono hpow
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)] at hmono
    exact hmono
  have hu_mul : S * Nat.log2 (k + 2) ≤ k + 2 := by
    set u := Nat.log2 (k + 2)
    have hsq := succ_sq_le_eight_two_pow u
    have h2u : 2 ^ u ≤ k + 2 := by
      dsimp only [u]; rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
    have h1 : 8 * (S * u) ≤ (u + 1) * (u + 1) := by nlinarith
    omega
  have hu_nat : 24 * S * Nat.log2 (k + 2) ≤ 48 * (k + 1) := by
    have hk2_le : k + 2 ≤ 2 * (k + 1) := by omega
    nlinarith
  have hu_lt : 24 * (Nat.log2 (k + 2) : ℝ) < (α / 2) * (k + 1 : ℝ) := by
    have huR : 24 * (S : ℝ) * (Nat.log2 (k + 2) : ℝ) ≤ 48 * (k + 1 : ℝ) := by
      exact_mod_cast hu_nat
    have hSposR : (0 : ℝ) < (S : ℝ) := by positivity
    have h96 : 48 * (k + 1 : ℝ) < (α / 2) * (S : ℝ) * (k + 1 : ℝ) := by nlinarith
    nlinarith
  calc (brrySeedBits k c e : ℝ)
      ≤ ((M : ℝ) + 24 * (Nat.log2 (k + 2) : ℝ)) * (k + 1 : ℝ) := hseedR
    _ < ((α / 2) * (k + 1 : ℝ) + (α / 2) * (k + 1 : ℝ)) * (k + 1 : ℝ) := by
        exact mul_lt_mul_of_pos_right (add_lt_add hM_lt hu_lt) hk1_pos
    _ = α * ((k + 1 : ℝ)) ^ 2 := by ring

end BRRY14ExplicitPRG

/-! ## Section 3: Non-Regular Funnel Counterexample & Regular-not-Permutation Separation -/

section NonRegularFunnel

/-- Deterministic 1-bit transition function for the non-regular funnel counterexample. -/
def nonRegularFunnelFn (s : Fin 3) (b : Bool) : Fin 3 :=
  if s.1 = 0 then ⟨0, by decide⟩
  else if s.1 = 1 then ⟨1, by decide⟩
  else if b then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- **Non-Regular Funnel Counterexample (`nonRegularFunnelROBP`):**
A width-`3` ROBP on `L` bits where states `0` (accepting sink) and `1` (rejecting sink) loop to
themselves on both bits, while start state `2` transitions to `0` on `false` and `1` on `true`.
At every layer, vertex `0` has incoming degree `3 ≠ 2` (and vertex `2` has incoming degree `0`),
violating `IsRegularROBP`. -/
def nonRegularFunnelROBP (L : Nat) : ROBP 3 L where
  start := ⟨2, by decide⟩
  step := fun _ s b => nonRegularFunnelFn s b
  acc := fun s => decide (s.1 = 0)

/-- `nonRegularFunnelROBP L` violates the uniform in-degree `= 2` guard for every `L > 0`. -/
theorem nonRegularFunnelROBP_not_regular {L : Nat} (hL : 0 < L) :
    ¬ IsRegularROBP (nonRegularFunnelROBP L) := by
  intro hreg
  have hdeg := hreg ⟨0, hL⟩ ⟨0, by decide⟩
  have heq : robpInDegree (nonRegularFunnelROBP L) ⟨0, hL⟩ ⟨0, by decide⟩ =
      (Finset.univ.filter fun u : Fin 3 => nonRegularFunnelFn u false = ⟨0, by decide⟩).card +
      (Finset.univ.filter fun u : Fin 3 => nonRegularFunnelFn u true = ⟨0, by decide⟩).card := rfl
  have h3 :
      (Finset.univ.filter fun u : Fin 3 => nonRegularFunnelFn u false = ⟨0, by decide⟩).card +
      (Finset.univ.filter fun u : Fin 3 => nonRegularFunnelFn u true = ⟨0, by decide⟩).card = 3 := by
    decide
  omega

/-- Single-layer funnel `Prog 3 (Block 1) 0` for the inductive `Prog` weight blowup family. -/
def nonRegularFunnelStep : Prog 3 (Block 1) 0 :=
  fun u x => nonRegularFunnelFn u (x ⟨0, by decide⟩)

/-- **Inductive Non-Regular Funnel Program (`nonRegularFunnelProg`):**
Length `2^k` width-`3` funnel program repeating `nonRegularFunnelStep` across all `2^k` layers. -/
def nonRegularFunnelProg : (k : Nat) → Prog 3 (Block 1) k
  | 0 => nonRegularFunnelStep
  | k + 1 => (nonRegularFunnelProg k, nonRegularFunnelProg k)

/-- `nonRegularFunnelProg k` fails `IsRegularProg` for every `k`. -/
theorem nonRegularFunnelProg_not_regular : ∀ k : Nat, ¬ IsRegularProg (nonRegularFunnelProg k)
  | 0 => by
      intro hreg
      have h0 := hreg ⟨0, by decide⟩
      have heq :
          (Finset.univ.filter fun u : Fin 3 => nonRegularFunnelStep u bitBlockFalse = ⟨0, by decide⟩).card +
          (Finset.univ.filter fun u : Fin 3 => nonRegularFunnelStep u bitBlockTrue = ⟨0, by decide⟩).card = 3 := by
        decide
      have h0' :
          (Finset.univ.filter fun u : Fin 3 => nonRegularFunnelStep u bitBlockFalse = ⟨0, by decide⟩).card +
          (Finset.univ.filter fun u : Fin 3 => nonRegularFunnelStep u bitBlockTrue = ⟨0, by decide⟩).card = 2 :=
        h0
      omega
  | k + 1 => by
      intro hreg
      exact nonRegularFunnelProg_not_regular k hreg.1

private theorem nonRegularFunnelProg_preserve_ends :
    ∀ (k : Nat) (r : Fin 3 → ℝ), r ⟨0, by decide⟩ = 1 → r ⟨1, by decide⟩ = 0 →
      (uniMat (nonRegularFunnelProg k) *ᵥ r) ⟨0, by decide⟩ = 1 ∧
      (uniMat (nonRegularFunnelProg k) *ᵥ r) ⟨1, by decide⟩ = 0 ∧
      progWeight (nonRegularFunnelProg k) r = (2 ^ k : ℝ)
  | 0, r, hr0, hr1 => by
      dsimp only [nonRegularFunnelProg]
      have hu0 := uniMat_zero_mulVec nonRegularFunnelStep r ⟨0, by decide⟩
      have hu1 := uniMat_zero_mulVec nonRegularFunnelStep r ⟨1, by decide⟩
      have hs0F : nonRegularFunnelStep ⟨0, by decide⟩ bitBlockFalse = ⟨0, by decide⟩ := by decide
      have hs0T : nonRegularFunnelStep ⟨0, by decide⟩ bitBlockTrue = ⟨0, by decide⟩ := by decide
      have hs1F : nonRegularFunnelStep ⟨1, by decide⟩ bitBlockFalse = ⟨1, by decide⟩ := by decide
      have hs1T : nonRegularFunnelStep ⟨1, by decide⟩ bitBlockTrue = ⟨1, by decide⟩ := by decide
      have hs2F : nonRegularFunnelStep ⟨2, by decide⟩ bitBlockFalse = ⟨0, by decide⟩ := by decide
      have hs2T : nonRegularFunnelStep ⟨2, by decide⟩ bitBlockTrue = ⟨1, by decide⟩ := by decide
      rw [hs0F, hs0T, hr0] at hu0
      rw [hs1F, hs1T, hr1] at hu1
      refine ⟨by linarith, by linarith, ?_⟩
      dsimp only [progWeight]
      rw [Fin.sum_univ_three]
      change |r (nonRegularFunnelStep ⟨0, by decide⟩ bitBlockFalse) -
              r (nonRegularFunnelStep ⟨0, by decide⟩ bitBlockTrue)| +
            |r (nonRegularFunnelStep ⟨1, by decide⟩ bitBlockFalse) -
              r (nonRegularFunnelStep ⟨1, by decide⟩ bitBlockTrue)| +
            |r (nonRegularFunnelStep ⟨2, by decide⟩ bitBlockFalse) -
              r (nonRegularFunnelStep ⟨2, by decide⟩ bitBlockTrue)| = (2 ^ 0 : ℝ)
      rw [hs0F, hs0T, hs1F, hs1T, hs2F, hs2T, hr0, hr1]
      norm_num
  | k + 1, r, hr0, hr1 => by
      have ih2 := nonRegularFunnelProg_preserve_ends k r hr0 hr1
      have ih1 := nonRegularFunnelProg_preserve_ends k (uniMat (nonRegularFunnelProg k) *ᵥ r)
        ih2.1 ih2.2.1
      have hsucc :
          uniMat (k := k + 1) (nonRegularFunnelProg (k + 1)) *ᵥ r =
            uniMat (nonRegularFunnelProg k) *ᵥ (uniMat (nonRegularFunnelProg k) *ᵥ r) := by
        change uniMat (k := k + 1) ((nonRegularFunnelProg k, nonRegularFunnelProg k) :
          Prog 3 (Block 1) k × Prog 3 (Block 1) k) *ᵥ r = _
        rw [uniMat_succ, ← Matrix.mulVec_mulVec]
      refine ⟨?_, ?_, ?_⟩
      · rw [hsucc]; exact ih1.1
      · rw [hsucc]; exact ih1.2.1
      · dsimp only [nonRegularFunnelProg, progWeight]
        rw [ih1.2.2, ih2.2.2]
        push_cast [pow_succ]
        ring

/-- **Linear Weight Blowup on Non-Regular Funnel (`nonRegularFunnelProg_weight_eq_pow`):**
Without the uniform in-degree `= 2` guard, `progWeight (nonRegularFunnelProg k)` grows linearly in
length `n = 2^k` (reaching `2^k`), contrasting sharply with `progWeight ≤ 2 * 3^2 = 18` for EVERY
regular width-`3` ROBP regardless of length `2^k`. -/
theorem nonRegularFunnelProg_weight_eq_pow (k : Nat) :
    progWeight (nonRegularFunnelProg k) (fun v => if v.1 = 0 then (1 : ℝ) else 0) = (2 ^ k : ℝ) :=
  (nonRegularFunnelProg_preserve_ends k (fun v => if v.1 = 0 then (1 : ℝ) else 0)
    (by norm_num) (by norm_num)).2.2

/-- **Regular-Not-Permutation Separation (`regularNotPermROBP`):**
A width-`2`, length-`1` ROBP whose transitions send both `0` and `1` to `0` on `false` and to `1`
on `true`. Both vertices have uniform in-degree `2 + 0 = 2`, yet neither bit induces a bijection! -/
def regularNotPermROBP : ROBP 2 1 where
  start := ⟨0, by decide⟩
  step := fun _ _ b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  acc := fun s => decide (s.1 = 1)

/-- `regularNotPermROBP` is genuinely regular (`IsRegularROBP`). -/
theorem regularNotPermROBP_isRegular : IsRegularROBP regularNotPermROBP := by
  intro i v
  fin_cases i
  fin_cases v <;> decide

/-- `regularNotPermROBP` cannot arise from any `StatePermROBP 2 1` (since `step` collapses states). -/
theorem regularNotPermROBP_not_perm :
    ¬ ∃ P : StatePermROBP 2 1, P.toROBP.step = regularNotPermROBP.step := by
  rintro ⟨P, hP⟩
  have hcol : P.stepPerm ⟨0, by decide⟩ false ⟨0, by decide⟩ =
      P.stepPerm ⟨0, by decide⟩ false ⟨1, by decide⟩ := by
    have h0 := congrArg (fun f => f ⟨0, by decide⟩ ⟨0, by decide⟩ false) hP
    have h1 := congrArg (fun f => f ⟨0, by decide⟩ ⟨1, by decide⟩ false) hP
    change P.stepPerm ⟨0, by decide⟩ false ⟨0, by decide⟩ =
      regularNotPermROBP.step ⟨0, by decide⟩ ⟨0, by decide⟩ false at h0
    change P.stepPerm ⟨0, by decide⟩ false ⟨1, by decide⟩ =
      regularNotPermROBP.step ⟨0, by decide⟩ ⟨1, by decide⟩ false at h1
    rw [h0, h1]
    rfl
  have hinj := (P.stepPerm ⟨0, by decide⟩ false).injective hcol
  have hval : (0 : Nat) = 1 := congrArg Fin.val hinj
  omega

end NonRegularFunnel

/-! ## Section 4: `KNP '11`, `De '11`, `Steinberger '13` Constant-Width Perm ROBPs & Witnesses -/

section KNP11De11Steinberger13

/-- Convert `u : Cube L = (Fin L → ZMod 2)` to a Boolean bitstring `Fin L → Bool`. -/
def cubeToBits {L : Nat} (u : Cube L) : Fin L → Bool :=
  fun i => decide (u i = 1)

/-- Convert a Boolean bitstring `x : Fin L → Bool` to `Cube L = (Fin L → ZMod 2)`. -/
def bitsToCube {L : Nat} (x : Fin L → Bool) : Cube L :=
  fun i => if x i then 1 else 0

/-- Equivalence `Cube L ≃ (Fin L → Bool)`. -/
def cubeBitsEquiv (L : Nat) : Cube L ≃ (Fin L → Bool) where
  toFun := cubeToBits
  invFun := bitsToCube
  left_inv u := by
    funext i
    rcases zmod2_cases (u i) with h | h
    · have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp [cubeToBits, bitsToCube, h, h01]
    · simp [cubeToBits, bitsToCube, h]
  right_inv x := by
    funext i
    cases hx : x i
    · simp [cubeToBits, bitsToCube, hx]
    · simp [cubeToBits, bitsToCube, hx]

/-- Convert `z : ZMod 2` to `Fin 2`. -/
def zmod2ToFin2 (z : ZMod 2) : Fin 2 :=
  if z = 0 then (0 : Fin 2) else (1 : Fin 2)

/-- Convert `s : Fin 2` to `ZMod 2`. -/
def fin2ToZMod2 (s : Fin 2) : ZMod 2 :=
  if s.1 = 0 then 0 else 1

private theorem zmod2ToFin2_left (s : Fin 2) : zmod2ToFin2 (fin2ToZMod2 s) = s := by
  fin_cases s <;> decide

/-- Extract the group shift in `ℤ/2ℤ` represented by a permutation `π : Equiv.Perm (Fin 2)`. -/
def fin2PermShift (π : Equiv.Perm (Fin 2)) : ZMod 2 :=
  if π (0 : Fin 2) = (0 : Fin 2) then 0 else 1

private theorem fin2_perm_apply_eq (π : Equiv.Perm (Fin 2)) (z : ZMod 2) :
    π (zmod2ToFin2 z) = zmod2ToFin2 (z + fin2PermShift π) := by
  have hcases : ∀ s : Fin 2, s = (0 : Fin 2) ∨ s = (1 : Fin 2) := fun s => by
    fin_cases s <;> simp
  have hne : π (0 : Fin 2) ≠ π (1 : Fin 2) := fun h => by
    have := π.injective h
    have hv : (0 : Nat) = 1 := congrArg Fin.val this
    omega
  rcases hcases (π (0 : Fin 2)) with h0 | h0 <;>
    rcases hcases (π (1 : Fin 2)) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rcases zmod2_cases z with rfl | rfl
    · simp [fin2PermShift, zmod2ToFin2, h0]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [fin2PermShift, zmod2ToFin2, h0, h1, h10]
  · rcases zmod2_cases z with rfl | rfl
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [fin2PermShift, zmod2ToFin2, h0, h10]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [fin2PermShift, zmod2ToFin2, h0, h1, h10, h11]
  · exact absurd (h0.trans h1.symm) hne

/-- Linear parity mask in `𝔽₂^L` associated with a width-`2` permutation ROBP `P : StatePermROBP 2 L`. -/
def permROBP2Mask {L : Nat} (P : StatePermROBP 2 L) : Cube L :=
  fun i => fin2PermShift (P.stepPerm i false) + fin2PermShift (P.stepPerm i true)

/-- Constant base state shift in `𝔽₂` accumulated along `P.stepPerm i false`. -/
def permROBP2BaseShift {L : Nat} (P : StatePermROBP 2 L) : ZMod 2 :=
  fin2ToZMod2 P.start + ∑ i : Fin L, fin2PermShift (P.stepPerm i false)

private theorem zmod2_add_self_cancel (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private theorem robpRunFrom_width2_perm {L : Nat} (P : StatePermROBP 2 L) :
    ∀ (m : Nat) (hm : m ≤ L) (x : Fin L → Bool),
      robpRunFrom P.toROBP P.start 0 m (by omega) (fun i => x ⟨i.1, by omega⟩) =
      zmod2ToFin2 (fin2ToZMod2 P.start +
        (∑ i : Fin L, if i.1 < m then fin2PermShift (P.stepPerm i false) else 0) +
        (∑ i : Fin L, if i.1 < m then permROBP2Mask P i * (if x i then 1 else 0) else 0))
  | 0, _, _ => by
      simp [robpRunFrom, zmod2ToFin2_left]
  | m + 1, hm, x => by
      have ih := robpRunFrom_width2_perm P m (by omega) x
      dsimp only [robpRunFrom, StatePermROBP.toROBP]
      change P.stepPerm ⟨0 + m, by omega⟩ (x ⟨m, by omega⟩)
          (robpRunFrom P.toROBP P.start 0 m (by omega) (fun i => x ⟨i.1, by omega⟩)) = _
      rw [ih]
      have hidx : (⟨0 + m, by omega⟩ : Fin L) = ⟨m, by omega⟩ := Fin.ext (Nat.zero_add m)
      rw [hidx, fin2_perm_apply_eq]
      congr 1
      have hsum1 :
          (∑ i : Fin L, if i.1 < m + 1 then fin2PermShift (P.stepPerm i false) else 0) =
          (∑ i : Fin L, if i.1 < m then fin2PermShift (P.stepPerm i false) else 0) +
            fin2PermShift (P.stepPerm ⟨m, by omega⟩ false) := by
        have hstep : ∀ i : Fin L,
            (if i.1 < m + 1 then fin2PermShift (P.stepPerm i false) else 0) =
            (if i.1 < m then fin2PermShift (P.stepPerm i false) else 0) +
            (if i = ⟨m, by omega⟩ then fin2PermShift (P.stepPerm ⟨m, by omega⟩ false) else 0) := by
          intro i
          by_cases him : i.1 < m
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => by
              have hv : i.1 = m := congrArg Fin.val h; omega
            have hlt : i.1 < m + 1 := by omega
            simp [him, hne, hlt]
          · by_cases heq : i.1 = m
            · have hi : i = ⟨m, by omega⟩ := Fin.ext heq
              rw [hi]
              simp
            · have hnlt : ¬ (i.1 < m + 1) := by omega
              have hne : i ≠ ⟨m, by omega⟩ := fun h => heq (congrArg Fin.val h)
              simp [him, hnlt, hne]
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
      have hsum2 :
          (∑ i : Fin L, if i.1 < m + 1 then permROBP2Mask P i * (if x i then 1 else 0) else 0) =
          (∑ i : Fin L, if i.1 < m then permROBP2Mask P i * (if x i then 1 else 0) else 0) +
            permROBP2Mask P ⟨m, by omega⟩ * (if x ⟨m, by omega⟩ then 1 else 0) := by
        have hstep : ∀ i : Fin L,
            (if i.1 < m + 1 then permROBP2Mask P i * (if x i then 1 else 0) else 0) =
            (if i.1 < m then permROBP2Mask P i * (if x i then 1 else 0) else 0) +
            (if i = ⟨m, by omega⟩ then
              permROBP2Mask P ⟨m, by omega⟩ * (if x ⟨m, by omega⟩ then 1 else 0) else 0) := by
          intro i
          by_cases him : i.1 < m
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => by
              have hv : i.1 = m := congrArg Fin.val h; omega
            have hlt : i.1 < m + 1 := by omega
            simp [him, hne, hlt]
          · by_cases heq : i.1 = m
            · have hi : i = ⟨m, by omega⟩ := Fin.ext heq
              rw [hi]
              simp
            · have hnlt : ¬ (i.1 < m + 1) := by omega
              have hne : i ≠ ⟨m, by omega⟩ := fun h => heq (congrArg Fin.val h)
              simp [him, hnlt, hne]
        simp_rw [hstep, Finset.sum_add_distrib]
        simp
      rw [hsum1, hsum2]
      cases hx : x ⟨m, by omega⟩
      · simp
        ring
      · dsimp only [permROBP2Mask]
        simp only [↓reduceIte, mul_one]
        have hcan := zmod2_add_self_cancel (fin2PermShift (P.stepPerm ⟨m, by omega⟩ false))
        linear_combination -hcan

private theorem robpEval_width2_perm_eq {L : Nat} (P : StatePermROBP 2 L) (x : Fin L → Bool) :
    let v0 : ℝ := if P.toROBP.acc (zmod2ToFin2 (permROBP2BaseShift P)) then 1 else 0
    let v1 : ℝ := if P.toROBP.acc (zmod2ToFin2 (permROBP2BaseShift P + 1)) then 1 else 0
    (if robpEval P.toROBP x then (1 : ℝ) else 0) =
      (v0 + v1) / 2 + ((v0 - v1) / 2) * chi (permROBP2Mask P) (bitsToCube x) := by
  intro v0 v1
  have hrun := robpRunFrom_width2_perm P L (le_refl L) x
  have hfin : (fun i : Fin L => x ⟨i.1, by omega⟩) = x := funext fun i => rfl
  have hL1 : (∑ i : Fin L, if i.1 < L then fin2PermShift (P.stepPerm i false) else 0) =
      ∑ i : Fin L, fin2PermShift (P.stepPerm i false) :=
    Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have hL2 : (∑ i : Fin L, if i.1 < L then permROBP2Mask P i * (if x i then 1 else 0) else 0) =
      dot (permROBP2Mask P) (bitsToCube x) := by
    unfold dot bitsToCube
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hfin, hL1, hL2] at hrun
  unfold robpEval
  change (if P.toROBP.acc (robpRunFrom P.toROBP P.start 0 L (by omega) x) then (1 : ℝ) else 0) = _
  rw [hrun]
  have hbase : fin2ToZMod2 P.start + ∑ i : Fin L, fin2PermShift (P.stepPerm i false) =
      permROBP2BaseShift P := rfl
  rw [hbase]
  unfold chi
  rcases zmod2_cases (dot (permROBP2Mask P) (bitsToCube x)) with hd0 | hd1
  · rw [hd0, sgn_zero, add_zero]
    ring
  · rw [hd1, sgn_one]
    ring

/-- Explicit KNP '11 AGHP small-bias generator for all width-`2` permutation ROBPs of length `L`
and target error `2 ^ (-e)`: maps `GF2 (Nat.log2 L + 1 + e) × GF2 (Nat.log2 L + 1 + e)` to
`Fin L → Bool` using `2 * (Nat.log2 L + 1 + e)` seed bits. -/
noncomputable def knpWidth2Generator (L e : Nat) :
    GF2 (Nat.log2 L + 1 + e) × GF2 (Nat.log2 L + 1 + e) → (Fin L → Bool) :=
  fun s => cubeToBits (aghpVec (gfFunctional (Nat.log2 L + 1 + e)) L s)

/-- **`KNP '11` Width-2 Permutation ROBP `O(log(n / ε))` Explicit PRG (`knp11_width2_perm_small_bias_prg`):**
For EVERY length `L : Nat` and EVERY width-`2` permutation ROBP `P : StatePermROBP 2 L`, the
explicit AGHP generator `knpWidth2Generator L e` with `2 * (Nat.log2 L + 1 + e)` seed bits
`2 ^ (-e)`-fools `P.toROBP`. -/
theorem knp11_width2_perm_small_bias_prg (L e : Nat) (P : StatePermROBP 2 L) :
    wprgError (WeightedPRG.ofUnweighted (knpWidth2Generator L e)) (robpEval P.toROBP) ≤ 1 / 2 ^ e ∧
    Fintype.card (GF2 (Nat.log2 L + 1 + e) × GF2 (Nat.log2 L + 1 + e)) =
      2 ^ (2 * (Nat.log2 L + 1 + e)) := by
  have hℓ : Nat.log2 L + 1 + e ≠ 0 := by omega
  refine ⟨?_, card_cubeExpander_labels hℓ⟩
  set ℓ := Nat.log2 L + 1 + e
  let v0 : ℝ := if P.toROBP.acc (zmod2ToFin2 (permROBP2BaseShift P)) then 1 else 0
  let v1 : ℝ := if P.toROBP.acc (zmod2ToFin2 (permROBP2BaseShift P + 1)) then 1 else 0
  have hv0 : v0 = 0 ∨ v0 = 1 := by dsimp only [v0]; split_ifs <;> simp
  have hv1 : v1 = 0 ∨ v1 = 1 := by dsimp only [v1]; split_ifs <;> simp
  have hvdiff : |(v0 - v1) / 2| ≤ (2 : ℝ)⁻¹ := by
    rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
  have huni_eq :
      unifExpect (robpEval P.toROBP) =
        (v0 + v1) / 2 + ((v0 - v1) / 2) * avg (chi (permROBP2Mask P)) := by
    unfold unifExpect
    have hcard : (Fintype.card (Cube L) : ℝ) = (2 : ℝ) ^ L := by
      rw [card_cube]; push_cast; rfl
    have heqv := Fintype.sum_equiv (cubeBitsEquiv L)
      (fun u : Cube L => if robpEval P.toROBP (cubeBitsEquiv L u) then (1 : ℝ) else 0)
      (fun x : Fin L → Bool => if robpEval P.toROBP x then (1 : ℝ) else 0)
      (fun _ => rfl)
    rw [← heqv]
    have hpt : ∀ u : Cube L,
        (if robpEval P.toROBP (cubeBitsEquiv L u) then (1 : ℝ) else 0) =
        (v0 + v1) / 2 + ((v0 - v1) / 2) * chi (permROBP2Mask P) u := by
      intro u
      have h1 := robpEval_width2_perm_eq P (cubeBitsEquiv L u)
      have hbc : bitsToCube (cubeBitsEquiv L u) = u := (cubeBitsEquiv L).left_inv u
      simpa only [hbc] using h1
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, card_cube]
    have hdiv : ((2 : ℝ) ^ L)⁻¹ *
        ((2 ^ L : Nat) * ((v0 + v1) / 2) +
          ((v0 - v1) / 2) * ∑ u : Cube L, chi (permROBP2Mask P) u) =
        (v0 + v1) / 2 + ((v0 - v1) / 2) * avg (chi (permROBP2Mask P)) := by
      unfold avg
      rw [hcard]
      have hp : (2 : ℝ) ^ L ≠ 0 := by positivity
      push_cast
      field_simp [hp]
    exact hdiv
  have hgen_eq :
      wprgExpect (WeightedPRG.ofUnweighted (knpWidth2Generator L e)) (robpEval P.toROBP) =
        (v0 + v1) / 2 + ((v0 - v1) / 2) * bias (aghpVec (gfFunctional ℓ) L) (permROBP2Mask P) := by
    unfold wprgExpect WeightedPRG.ofUnweighted knpWidth2Generator
    dsimp only
    have hpt : ∀ s : GF2 ℓ × GF2 ℓ,
        ((Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ))⁻¹ *
          (if robpEval P.toROBP (cubeToBits (aghpVec (gfFunctional ℓ) L s)) then (1 : ℝ) else 0) =
        ((Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ))⁻¹ * ((v0 + v1) / 2) +
          ((v0 - v1) / 2) *
            (((Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ))⁻¹ *
              chi (permROBP2Mask P) (aghpVec (gfFunctional ℓ) L s)) := by
      intro s
      have h1 := robpEval_width2_perm_eq P (cubeToBits (aghpVec (gfFunctional ℓ) L s))
      have hbc : bitsToCube (cubeToBits (aghpVec (gfFunctional ℓ) L s)) =
          aghpVec (gfFunctional ℓ) L s := (cubeBitsEquiv L).left_inv _
      rw [hbc] at h1
      dsimp only at h1
      rw [h1]
      ring
    have hsum_congr :
        (∑ s : GF2 (Nat.log2 L + 1 + e) × GF2 (Nat.log2 L + 1 + e),
          ((Fintype.card (GF2 (Nat.log2 L + 1 + e) × GF2 (Nat.log2 L + 1 + e)) : ℝ))⁻¹ *
            (if robpEval P.toROBP
              (cubeToBits (aghpVec (gfFunctional (Nat.log2 L + 1 + e)) L s)) = true
              then (1 : ℝ) else 0)) =
        ∑ s : GF2 ℓ × GF2 ℓ,
          (((Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ))⁻¹ * ((v0 + v1) / 2) +
            ((v0 - v1) / 2) *
              (((Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ))⁻¹ *
                chi (permROBP2Mask P) (aghpVec (gfFunctional ℓ) L s))) :=
      Finset.sum_congr rfl fun s _ => hpt s
    rw [hsum_congr]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard_ne : (Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ) ≠ 0 := by
      rw [card_cubeExpander_labels hℓ]; positivity
    have hbias : ∑ s : GF2 ℓ × GF2 ℓ,
        ((Fintype.card (GF2 ℓ × GF2 ℓ) : ℝ))⁻¹ *
          chi (permROBP2Mask P) (aghpVec (gfFunctional ℓ) L s) =
        bias (aghpVec (gfFunctional ℓ) L) (permROBP2Mask P) := by
      unfold bias avg
      rw [← Finset.mul_sum, div_eq_inv_mul]
    rw [hbias, ← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
  unfold wprgError
  rw [hgen_eq, huni_eq]
  have hdiff :
      ((v0 + v1) / 2 + ((v0 - v1) / 2) * bias (aghpVec (gfFunctional ℓ) L) (permROBP2Mask P)) -
      ((v0 + v1) / 2 + ((v0 - v1) / 2) * avg (chi (permROBP2Mask P))) =
      ((v0 - v1) / 2) *
        (bias (aghpVec (gfFunctional ℓ) L) (permROBP2Mask P) - avg (chi (permROBP2Mask P))) := by
    ring
  rw [hdiff, abs_mul]
  by_cases ha : permROBP2Mask P = 0
  · have hb : bias (aghpVec (gfFunctional ℓ) L) (0 : Cube L) = 1 := by
      unfold bias
      have hchi0 : (fun e => chi (0 : Cube L) (aghpVec (gfFunctional ℓ) L e)) = fun _ => 1 :=
        funext fun _ => chi_zero_left _
      rw [hchi0]
      exact avg_const 1
    have hc : avg (chi (0 : Cube L)) = 1 := by
      have hchi0 : chi (0 : Cube L) = fun _ => 1 := funext fun _ => chi_zero_left _
      rw [hchi0]
      exact avg_const 1
    rw [ha, hb, hc, sub_self, abs_zero, mul_zero]
    positivity
  · have havg0 : avg (chi (permROBP2Mask P)) = 0 := by
      unfold avg
      have hite : (if permROBP2Mask P = 0 then (2 : ℝ) ^ L else 0) = 0 := by simp [ha]
      rw [sum_chi, hite, zero_div]
    have hbias := aghpVec_bias_le (m := L) (gfFunctional_ne_zero ℓ) ha
    rw [card_GF2 hℓ] at hbias
    have hL_bd : ((L - 1 : Nat) : ℝ) / ((2 ^ ℓ : Nat) : ℝ) ≤ 1 / (2 : ℝ) ^ e := by
      have hm : L - 1 ≤ 2 ^ (Nat.log2 L + 1) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
        rw [Nat.log2_eq_log_two]
        omega
      have hmR : ((L - 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 L + 1) := by exact_mod_cast hm
      have h2ℓ : ((2 ^ ℓ : Nat) : ℝ) = (2 : ℝ) ^ (Nat.log2 L + 1) * (2 : ℝ) ^ e := by
        push_cast [ℓ, pow_add]
        ring
      rw [h2ℓ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) e]
    rw [havg0, sub_zero]
    calc |(v0 - v1) / 2| * |bias (aghpVec (gfFunctional ℓ) L) (permROBP2Mask P)|
        ≤ (2 : ℝ)⁻¹ * (1 / (2 : ℝ) ^ e) :=
          mul_le_mul hvdiff (hbias.trans hL_bd) (abs_nonneg _) (by norm_num)
      _ ≤ 1 / (2 : ℝ) ^ e := by
          have hp : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ e := by positivity
          linarith

/-- Triangle inequality for Euclidean norms `√(vecL2Sq (x + y)) ≤ √(vecL2Sq x) + √(vecL2Sq y)`. -/
theorem sqrt_vecL2Sq_add_le {W : Nat} (x y : Fin W → ℝ) :
    √(vecL2Sq (x + y)) ≤ √(vecL2Sq x) + √(vecL2Sq y) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin W)) x y
  have hxy : ∑ i : Fin W, x i * y i ≤ √(vecL2Sq x) * √(vecL2Sq y) := by
    have hsq : (∑ i : Fin W, x i * y i) ^ 2 ≤ (√(vecL2Sq x) * √(vecL2Sq y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (vecL2Sq_nonneg x), Real.sq_sqrt (vecL2Sq_nonneg y)]
      exact hcs
    have hnn : 0 ≤ √(vecL2Sq x) * √(vecL2Sq y) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hexp : vecL2Sq (x + y) = vecL2Sq x + 2 * ∑ i : Fin W, x i * y i + vecL2Sq y := by
    unfold vecL2Sq
    have hpt : ∀ i : Fin W, ((x + y) i) ^ 2 = x i ^ 2 + 2 * (x i * y i) + y i ^ 2 := fun i => by
      simp only [Pi.add_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : vecL2Sq (x + y) ≤ (√(vecL2Sq x) + √(vecL2Sq y)) ^ 2 := by
    rw [hexp]
    have hx : vecL2Sq x = √(vecL2Sq x) ^ 2 := (Real.sq_sqrt (vecL2Sq_nonneg x)).symm
    have hy : vecL2Sq y = √(vecL2Sq y) ^ 2 := (Real.sq_sqrt (vecL2Sq_nonneg y)).symm
    nlinarith
  calc √(vecL2Sq (x + y))
      ≤ √((√(vecL2Sq x) + √(vecL2Sq y)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(vecL2Sq x) + √(vecL2Sq y) := Real.sqrt_sq (by positivity)

/-- Sequential matrix product `A k * A (k + 1) * ... * A (k + m - 1)` starting at index `k`. -/
def matSuffix {W : Nat} (A : Nat → Matrix (Fin W) (Fin W) ℝ) (k : Nat) :
    Nat → Matrix (Fin W) (Fin W) ℝ
  | 0 => 1
  | m + 1 => A k * matSuffix A (k + 1) m

private theorem matSuffix_doublyStochastic {W : Nat} (A : Nat → Matrix (Fin W) (Fin W) ℝ)
    (hA : ∀ j, IsDoublyStochastic (A j)) (k : Nat) :
    ∀ m : Nat, IsDoublyStochastic (matSuffix A k m)
  | 0 => ⟨⟨fun u v => by simp [matSuffix, Matrix.one_apply]; split_ifs <;> norm_num,
      fun u => by simp [matSuffix, Matrix.one_apply]⟩,
      fun v => by simp [matSuffix, Matrix.one_apply]⟩
  | m + 1 => isDoublyStochastic_mul (hA k) (matSuffix_doublyStochastic A hA (k + 1) m)

private theorem matSuffix_rowStochastic {W : Nat} (A : Nat → Matrix (Fin W) (Fin W) ℝ)
    (hA : ∀ j, IsRowStochastic (A j)) (k : Nat) :
    ∀ m : Nat, IsRowStochastic (matSuffix A k m)
  | 0 => ⟨fun u v => by simp [matSuffix, Matrix.one_apply]; split_ifs <;> norm_num,
      fun u => by simp [matSuffix, Matrix.one_apply]⟩
  | m + 1 => isRowStochastic_mul (hA k) (matSuffix_rowStochastic A hA (k + 1) m)

private theorem de11_block_geom_step {W : Nat} (M G : Nat → Matrix (Fin W) (Fin W) ℝ)
    {α η : ℝ} (hα0 : 0 ≤ α) (hη : 0 ≤ η)
    (hMds : ∀ j, IsDoublyStochastic (M j))
    (hGds : ∀ j, IsDoublyStochastic (G j))
    (hMix : ∀ j (v : Fin W → ℝ), ∑ s, v s = 0 → vecL2Sq (M j *ᵥ v) ≤ α ^ 2 * vecL2Sq v)
    (hDiff : ∀ j (v : Fin W → ℝ), ∑ s, v s = 0 → vecL2Sq ((G j - M j) *ᵥ v) ≤ η ^ 2 * vecL2Sq v) :
    ∀ (m k : Nat) (v : Fin W → ℝ), ∑ s, v s = 0 →
      √(vecL2Sq ((matSuffix G k m - matSuffix M k m) *ᵥ v)) ≤
        η * (∑ i ∈ Finset.range m, α ^ i) * √(vecL2Sq v)
  | 0, k, v, _ => by
      simp [matSuffix, vecL2Sq]
  | m + 1, k, v, hv => by
      have hid : matSuffix G k (m + 1) - matSuffix M k (m + 1) =
          G k * (matSuffix G (k + 1) m - matSuffix M (k + 1) m) +
          (G k - M k) * matSuffix M (k + 1) m := by
        dsimp only [matSuffix]
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      rw [hid, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have htri := sqrt_vecL2Sq_add_le
        (G k *ᵥ ((matSuffix G (k + 1) m - matSuffix M (k + 1) m) *ᵥ v))
        ((G k - M k) *ᵥ (matSuffix M (k + 1) m *ᵥ v))
      have hterm1 :
          √(vecL2Sq (G k *ᵥ ((matSuffix G (k + 1) m - matSuffix M (k + 1) m) *ᵥ v))) ≤
          η * (∑ i ∈ Finset.range m, α ^ i) * √(vecL2Sq v) := by
        have hcontr := Real.sqrt_le_sqrt (doublyStochastic_l2_contraction (hGds k)
          ((matSuffix G (k + 1) m - matSuffix M (k + 1) m) *ᵥ v))
        exact hcontr.trans (de11_block_geom_step M G hα0 hη hMds hGds hMix hDiff m (k + 1) v hv)
      have hM_sum0 : ∀ t j : Nat, ∀ u : Fin W → ℝ, ∑ s, u s = 0 →
          ∑ s, (matSuffix M j t *ᵥ u) s = 0 := by
        intro t j u hu
        rw [doublyStochastic_preserves_sum (matSuffix_doublyStochastic M hMds j t), hu]
      have hM_contr : ∀ t j : Nat, ∀ u : Fin W → ℝ, ∑ s, u s = 0 →
          vecL2Sq (matSuffix M j t *ᵥ u) ≤ (α ^ 2) ^ t * vecL2Sq u := by
        intro t
        induction t with
        | zero => intro j u _; simp [matSuffix]
        | succ t iht =>
            intro j u hu
            dsimp only [matSuffix]
            rw [← Matrix.mulVec_mulVec]
            have hsum_sub := hM_sum0 t (j + 1) u hu
            have hstep := hMix j (matSuffix M (j + 1) t *ᵥ u) hsum_sub
            have hrec := iht (j + 1) u hu
            calc vecL2Sq (M j *ᵥ (matSuffix M (j + 1) t *ᵥ u))
                ≤ α ^ 2 * vecL2Sq (matSuffix M (j + 1) t *ᵥ u) := hstep
              _ ≤ α ^ 2 * ((α ^ 2) ^ t * vecL2Sq u) := mul_le_mul_of_nonneg_left hrec (sq_nonneg _)
              _ = (α ^ 2) ^ (t + 1) * vecL2Sq u := by rw [pow_succ']; ring
      have hm_sum0 := hM_sum0 m (k + 1) v hv
      have hterm2 : √(vecL2Sq ((G k - M k) *ᵥ (matSuffix M (k + 1) m *ᵥ v))) ≤
          η * α ^ m * √(vecL2Sq v) := by
        have hd := hDiff k (matSuffix M (k + 1) m *ᵥ v) hm_sum0
        have hc := hM_contr m (k + 1) v hv
        have hsq : vecL2Sq ((G k - M k) *ᵥ (matSuffix M (k + 1) m *ᵥ v)) ≤
            (η * α ^ m * √(vecL2Sq v)) ^ 2 := by
          calc vecL2Sq ((G k - M k) *ᵥ (matSuffix M (k + 1) m *ᵥ v))
              ≤ η ^ 2 * vecL2Sq (matSuffix M (k + 1) m *ᵥ v) := hd
            _ ≤ η ^ 2 * ((α ^ 2) ^ m * vecL2Sq v) :=
                mul_le_mul_of_nonneg_left hc (sq_nonneg η)
            _ = (η * α ^ m * √(vecL2Sq v)) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (vecL2Sq_nonneg v), ← pow_mul, ← pow_mul,
                  mul_comm 2 m]
                ring
        calc √(vecL2Sq ((G k - M k) *ᵥ (matSuffix M (k + 1) m *ᵥ v)))
            ≤ √((η * α ^ m * √(vecL2Sq v)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = η * α ^ m * √(vecL2Sq v) := Real.sqrt_sq (by positivity)
      have hsum_eq :
          η * (∑ i ∈ Finset.range (m + 1), α ^ i) * √(vecL2Sq v) =
          η * (∑ i ∈ Finset.range m, α ^ i) * √(vecL2Sq v) + η * α ^ m * √(vecL2Sq v) := by
        rw [Finset.sum_range_succ]
        ring
      rw [hsum_eq]
      exact htri.trans (add_le_add hterm1 hterm2)

/-- **`De '11` Geometric Error Damping Theorem (`de11_permROBP_geometric_damping`):**
When doubly-stochastic true block matrices `M j` mix on zero-sum vectors (`1^⊥`) at rate
`0 ≤ α < 1` and doubly-stochastic generator blocks `G j` match `M j` within `η` on `1^⊥`, the total
`T`-block composition error on `1^⊥` is bounded by `(η / (1 - α)) * ‖v‖₂`, **independent of `T`**. -/
theorem de11_permROBP_geometric_damping {W : Nat} (M G : Nat → Matrix (Fin W) (Fin W) ℝ)
    (T : Nat) {α η : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hη : 0 ≤ η)
    (hMds : ∀ j, IsDoublyStochastic (M j))
    (hGds : ∀ j, IsDoublyStochastic (G j))
    (hMix : ∀ j (v : Fin W → ℝ), ∑ s, v s = 0 → vecL2Sq (M j *ᵥ v) ≤ α ^ 2 * vecL2Sq v)
    (hDiff : ∀ j (v : Fin W → ℝ), ∑ s, v s = 0 → vecL2Sq ((G j - M j) *ᵥ v) ≤ η ^ 2 * vecL2Sq v)
    (v : Fin W → ℝ) (hv : ∑ s, v s = 0) :
    √(vecL2Sq ((matSuffix G 0 T - matSuffix M 0 T) *ᵥ v)) ≤ (η / (1 - α)) * √(vecL2Sq v) := by
  have hgeom : (1 - α) * ∑ i ∈ Finset.range T, α ^ i = 1 - α ^ T := by
    induction T with
    | zero => simp
    | succ t ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hsum_le : ∑ i ∈ Finset.range T, α ^ i ≤ 1 / (1 - α) := by
    have hpos : 0 < 1 - α := by linarith
    have hle1 : 1 - α ^ T ≤ 1 := by
      have hp : 0 ≤ α ^ T := pow_nonneg hα0 T
      linarith
    rw [le_div_iff₀ hpos, mul_comm, hgeom]
    exact hle1
  have hstep := de11_block_geom_step M G hα0 hη hMds hGds hMix hDiff T 0 v hv
  calc √(vecL2Sq ((matSuffix G 0 T - matSuffix M 0 T) *ᵥ v))
      ≤ η * (∑ i ∈ Finset.range T, α ^ i) * √(vecL2Sq v) := hstep
    _ ≤ η * (1 / (1 - α)) * √(vecL2Sq v) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hη) (Real.sqrt_nonneg _)
    _ = (η / (1 - α)) * √(vecL2Sq v) := by ring

/-- **`Steinberger '13` General Row-`L₁` Product Distinguishability (`steinberger13_product_rowL1_telescoping`):**
Telescopes row-`L₁` error across `m` sequential row-stochastic product-distribution block operators
`A j, B j` on width `W`, bounding `‖matSuffix A k m - matSuffix B k m‖_{∞→∞} ≤ ∑_{i<m} η(k + i)`. -/
theorem steinberger13_product_rowL1_telescoping {W : Nat}
    (A B : Nat → Matrix (Fin W) (Fin W) ℝ) (η : Nat → ℝ)
    (hA : ∀ j, IsRowStochastic (A j)) (hB : ∀ j, IsRowStochastic (B j))
    (hη : ∀ j, 0 ≤ η j) (hDiff : ∀ j, MatrixRowL1Bound (A j - B j) (η j)) :
    ∀ (m k : Nat), MatrixRowL1Bound (matSuffix A k m - matSuffix B k m)
      (∑ i ∈ Finset.range m, η (k + i))
  | 0, k => by
      simpa [matSuffix] using matrixRowL1Bound_zero
  | m + 1, k => by
      have ih := steinberger13_product_rowL1_telescoping A B η hA hB hη hDiff m (k + 1)
      have hid : matSuffix A k (m + 1) - matSuffix B k (m + 1) =
          A k * (matSuffix A (k + 1) m - matSuffix B (k + 1) m) +
          (A k - B k) * matSuffix B (k + 1) m := by
        dsimp only [matSuffix]
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      have h1 : MatrixRowL1Bound (A k * (matSuffix A (k + 1) m - matSuffix B (k + 1) m))
          (1 * ∑ i ∈ Finset.range m, η (k + 1 + i)) :=
        matrixRowL1Bound_mul (matrixRowL1Bound_of_rowStochastic (hA k)) ih
          (Finset.sum_nonneg fun i _ => hη _)
      have h2 : MatrixRowL1Bound ((A k - B k) * matSuffix B (k + 1) m) (η k * 1) :=
        matrixRowL1Bound_mul (hDiff k)
          (matrixRowL1Bound_of_rowStochastic (matSuffix_rowStochastic B hB (k + 1) m))
          (by norm_num)
      have hadd := matrixRowL1Bound_add h1 h2
      have hshift : η k + ∑ i ∈ Finset.range m, η (k + 1 + i) = ∑ i ∈ Finset.range (m + 1), η (k + i) := by
        rw [Finset.sum_range_succ']
        have hs : ∑ i ∈ Finset.range m, η (k + (i + 1)) = ∑ i ∈ Finset.range m, η (k + 1 + i) :=
          Finset.sum_congr rfl fun i _ => congrArg η (by omega)
        rw [hs]
        ring
      have hshift' : (∑ i ∈ Finset.range m, η (k + 1 + i)) + η k =
          ∑ i ∈ Finset.range (m + 1), η (k + i) := by
        linarith
      rw [hid]
      simpa [hshift'] using hadd

/-- **`Steinberger '13` doubly-stochastic `1^⊥` Product Distinguishability:**
On doubly stochastic `StatePermROBP` block operators `A j, B j`, `1^⊥` errors telescope linearly as
`∑_{i<m} η(k + i)` without any dependence on width `W` (since `doublyStochastic_l2_contraction`
bounds every operator norm by `1`). -/
theorem steinberger13_perm_product_l2_telescoping {W : Nat}
    (A B : Nat → Matrix (Fin W) (Fin W) ℝ) (η : Nat → ℝ)
    (hA : ∀ j, IsDoublyStochastic (A j)) (hB : ∀ j, IsDoublyStochastic (B j))
    (hη : ∀ j, 0 ≤ η j)
    (hDiff : ∀ j (v : Fin W → ℝ), ∑ s, v s = 0 → vecL2Sq ((A j - B j) *ᵥ v) ≤ η j ^ 2 * vecL2Sq v) :
    ∀ (m k : Nat) (v : Fin W → ℝ), ∑ s, v s = 0 →
      √(vecL2Sq ((matSuffix A k m - matSuffix B k m) *ᵥ v)) ≤
        (∑ i ∈ Finset.range m, η (k + i)) * √(vecL2Sq v)
  | 0, k, v, _ => by simp [matSuffix, vecL2Sq]
  | m + 1, k, v, hv => by
      have hid : matSuffix A k (m + 1) - matSuffix B k (m + 1) =
          A k * (matSuffix A (k + 1) m - matSuffix B (k + 1) m) +
          (A k - B k) * matSuffix B (k + 1) m := by
        dsimp only [matSuffix]
        rw [Matrix.mul_sub, Matrix.sub_mul]
        abel
      rw [hid, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have htri := sqrt_vecL2Sq_add_le
        (A k *ᵥ ((matSuffix A (k + 1) m - matSuffix B (k + 1) m) *ᵥ v))
        ((A k - B k) *ᵥ (matSuffix B (k + 1) m *ᵥ v))
      have h1 : √(vecL2Sq (A k *ᵥ ((matSuffix A (k + 1) m - matSuffix B (k + 1) m) *ᵥ v))) ≤
          (∑ i ∈ Finset.range m, η (k + 1 + i)) * √(vecL2Sq v) :=
        (Real.sqrt_le_sqrt (doublyStochastic_l2_contraction (hA k) _)).trans
          (steinberger13_perm_product_l2_telescoping A B η hA hB hη hDiff m (k + 1) v hv)
      have hBv0 : ∑ s, (matSuffix B (k + 1) m *ᵥ v) s = 0 := by
        rw [doublyStochastic_preserves_sum (matSuffix_doublyStochastic B hB (k + 1) m), hv]
      have hBv_norm : vecL2Sq (matSuffix B (k + 1) m *ᵥ v) ≤ vecL2Sq v :=
        doublyStochastic_l2_contraction (matSuffix_doublyStochastic B hB (k + 1) m) v
      have h2_sq : vecL2Sq ((A k - B k) *ᵥ (matSuffix B (k + 1) m *ᵥ v)) ≤
          (η k * √(vecL2Sq v)) ^ 2 := by
        calc vecL2Sq ((A k - B k) *ᵥ (matSuffix B (k + 1) m *ᵥ v))
            ≤ η k ^ 2 * vecL2Sq (matSuffix B (k + 1) m *ᵥ v) := hDiff k _ hBv0
          _ ≤ η k ^ 2 * vecL2Sq v := mul_le_mul_of_nonneg_left hBv_norm (sq_nonneg _)
          _ = (η k * √(vecL2Sq v)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (vecL2Sq_nonneg v)]
      have h2 : √(vecL2Sq ((A k - B k) *ᵥ (matSuffix B (k + 1) m *ᵥ v))) ≤
          η k * √(vecL2Sq v) := by
        calc √(vecL2Sq ((A k - B k) *ᵥ (matSuffix B (k + 1) m *ᵥ v)))
            ≤ √((η k * √(vecL2Sq v)) ^ 2) := Real.sqrt_le_sqrt h2_sq
          _ = η k * √(vecL2Sq v) := Real.sqrt_sq (mul_nonneg (hη k) (Real.sqrt_nonneg _))
      have hshift : (∑ i ∈ Finset.range m, η (k + 1 + i)) + η k =
          ∑ i ∈ Finset.range (m + 1), η (k + i) := by
        rw [Finset.sum_range_succ']
        have hs : ∑ i ∈ Finset.range m, η (k + (i + 1)) = ∑ i ∈ Finset.range m, η (k + 1 + i) :=
          Finset.sum_congr rfl fun i _ => congrArg η (by omega)
        rw [hs]
        ring
      have hcomb := htri.trans (add_le_add h1 h2)
      rw [← add_mul, hshift] at hcomb
      exact hcomb

/-- Explicit `O(log(n / ε))` seed-length schedule for constant-width permutation ROBPs (`KNP '11`). -/
def knpPermSeedLen (cWidth k e : Nat) : Nat :=
  8 * (cWidth + 1) * (k + e + 2)

/-- **`KNP '11` Strictly Beats Both `BRRY '14` (`O(log n · log log n)`) and `INW '94` (`O(log² n)`):**
For fixed width bound `c` and error parameter `e`, `knpPermSeedLen c k e = O_c(k + e)` is strictly
smaller than BOTH `brrySeedBits k c e` and `inwSeedBits 1 k c e` for all sufficiently large `k`. -/
theorem knp11_const_width_beats_brry14_and_inw94 (c e : Nat) :
    ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
      knpPermSeedLen c k e < brrySeedBits k c e ∧
      knpPermSeedLen c k e < inwSeedBits 1 k c e := by
  let threshold := 2 ^ (16 * (c + 1) + 4) + 4 * e + c + 10
  refine ⟨threshold, fun k hk => ?_⟩
  have hpow0 : 1 ≤ 2 ^ (16 * (c + 1) + 4) := Nat.one_le_two_pow
  have hk_tail : 4 * e + c + 10 ≤ k := by
    dsimp only [threshold] at hk
    omega
  have hk_pow : 2 ^ (16 * (c + 1) + 4) ≤ k + 1 := by
    dsimp only [threshold] at hk
    omega
  have hk_pos : 0 < k := by omega
  have hlogk : 16 * (c + 1) + 4 ≤ Nat.log2 (k + 1) := by
    have hmono := nat_log2_mono hk_pow
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)] at hmono
    exact hmono
  have h2k : k + e + 2 ≤ 2 * k := by omega
  have hbrry : knpPermSeedLen c k e < brrySeedBits k c e := by
    have hlow : (Nat.log2 (k + 1) + 1) * k < brrySeedBits k c e := by
      unfold brrySeedBits brryEll
      have hell : Nat.log2 (k + 1) + 1 ≤
          Nat.log2 (k + 1) + 1 + 3 * c + e + brrySlack k c e := by omega
      have hmul : (Nat.log2 (k + 1) + 1) * k ≤
          2 * (Nat.log2 (k + 1) + 1 + 3 * c + e + brrySlack k c e) * k := by
        nlinarith
      omega
    have h16c : 16 * (c + 1) ≤ Nat.log2 (k + 1) + 1 := by omega
    have h1 : 8 * (c + 1) * (k + e + 2) ≤ (Nat.log2 (k + 1) + 1) * k := by
      calc 8 * (c + 1) * (k + e + 2)
          ≤ 8 * (c + 1) * (2 * k) := Nat.mul_le_mul_left _ h2k
        _ = (16 * (c + 1)) * k := by ring
        _ ≤ (Nat.log2 (k + 1) + 1) * k := Nat.mul_le_mul_right _ h16c
    unfold knpPermSeedLen
    exact lt_of_le_of_lt h1 hlow
  have hinw : knpPermSeedLen c k e < inwSeedBits 1 k c e := by
    unfold knpPermSeedLen inwSeedBits inwEll
    have hk_big : 16 * (c + 1) ≤ k := by
      have hp : ∀ t : Nat, t + 4 ≤ 2 ^ (t + 4) := by
        intro t; induction t with | zero => decide | succ t ih => rw [pow_succ']; omega
      have h2 := hp (16 * (c + 1))
      omega
    have h1 : 8 * (c + 1) * (k + e + 2) ≤ 16 * (c + 1) * k := by nlinarith
    have h2 : 16 * (c + 1) * k ≤ k * k := Nat.mul_le_mul_right _ hk_big
    have h3 : k * k ≤ 2 * (k + c + e + inwSlack 1 k c e) * k := by nlinarith
    exact Nat.lt_succ_of_le (h1.trans (h2.trans h3)) |>.trans_le (by omega)
  exact ⟨hbrry, hinw⟩

/-- **Concrete `decide` Witness — Regularity Guard (`witness_regular_vs_nonregular_funnel_decide`):**
Exhibits `nonRegularFunnelROBP 3` failing `IsRegularROBP` (`robpInDegree = 3 ≠ 2` at state `0`)
alongside a width-`3`, length-`3` regular permutation ROBP satisfying `IsRegularROBP` at every layer
and vertex. -/
theorem witness_regular_vs_nonregular_funnel_decide :
    robpInDegree (nonRegularFunnelROBP 3) ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 ∧
    (∀ (i : Fin 3) (v : Fin 3),
      robpInDegree
        ({ start := ⟨0, by decide⟩
           step := fun _ s b => if b then ⟨(s.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ else s
           acc := fun s => decide (s.1 = 0) } : ROBP 3 3) i v = 2) := by
  decide

/-- **Concrete `decide` Witness — Regular vs. Permutation (`witness_regular_not_perm_decide`):**
`regularNotPermROBP` satisfies `IsRegularROBP` everywhere (`in-degree = 2`) while collapsing both
states `0` and `1` to state `0` on `false` (`step ≠` permutation). -/
theorem witness_regular_not_perm_decide :
    (∀ (i : Fin 1) (v : Fin 2), robpInDegree regularNotPermROBP i v = 2) ∧
    regularNotPermROBP.step ⟨0, by decide⟩ ⟨0, by decide⟩ false =
      regularNotPermROBP.step ⟨0, by decide⟩ ⟨1, by decide⟩ false := by
  decide

/-- **Concrete `decide` Witness — Width-2 Permutation ROBP Small-Bias Fooling:**
The `4`-seed linear small-bias basis `(000, 011, 101, 110)` over `{0, 1}³` achieves exact `0` error
against the width-`2` length-`3` prefix-parity `StatePermROBP` (`x₀ ⊕ x₁`, where `2` out of `4`
seeds and `4` out of `8` uniform strings accept). -/
theorem witness_width2_perm_small_bias_decide :
    let parity01 : StatePermROBP 2 3 :=
      { start := ⟨0, by decide⟩
        stepPerm := fun i b =>
          if i.1 < 2 then (if b then Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩ else Equiv.refl _)
          else Equiv.refl _
        acceptState := ⟨1, by decide⟩ }
    let sbSeeds : Fin 4 → (Fin 3 → Bool) := fun s i =>
      match s.1, i.1 with
      | 0, _ => false
      | 1, 0 => false | 1, _ => true
      | 2, 1 => false | 2, _ => true
      | _, 2 => false | _, _ => true
    2 * (Finset.univ.filter fun s : Fin 4 => robpEval parity01.toROBP (sbSeeds s) = true).card =
      (Finset.univ.filter fun x : Fin 3 → Bool => robpEval parity01.toROBP x = true).card := by
  decide

end KNP11De11Steinberger13

end PNP.BRRY14RegularAndKNP11PermROBPPRGCore
