/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.CMSApproximateRankUpperBound
import PNP.KLLRX12ZeroCommRelaxedPartCore
import PNP.LRT22EntropyAndInfoTheoryCore
import PNP.RealCommunicationAndDAGProtocolCore
import PNP.LovettDiscrepancyAndRankCore

/-!
# Smooth Rectangle Bound vs. Approximate Nonnegative Rank: Direction 1 & `EQ_n` Tightness (`KMSY14`)

This module is the first of four modules formalizing the zero-black-box core of Gillat Kol,
Shay Moran, Amir Shpilka, and Amir Yehudayoff, *"Approximate Nonnegative Rank is Equivalent to
the Smooth Rectangle Bound"*, *ICALP 2014*, LNCS Vol. 8572, pp. 701–712
(`https://doi.org/10.1007/978-3-662-43948-7_58`), *Computational Complexity* **28**(1):1–25, 2019
(`https://doi.org/10.1007/s00037-018-0176-4`), and *ECCC TR14-046*
(`https://eccc.weizmann.ac.il/report/2014/046/`).

## Main Results

1. **Log-Scaled Smooth Rectangle Bound & Optimal Weight Attainment (`Section 1`):**
   - Bridges the linear LP objective `KLLRX12ZeroCommRelaxedPartCore.smoothRectBound` (`W = ∑ w_R`)
     with the log-scaled convention `logSrec1 f ε := log₂(srec1Weight f ε)` of `KMSY14`
     (`Definition 2`, footnote 6).
   - Proves positivity (`1 - ε ≤ srec1Weight f ε` under `1`-inhabitedness `∃ x y, f x y = true`)
     and exact LP attainment (`exists_srec1Weight_optimal`) via compactness in finite dimensions.
   - Proves `approxNonnegRank_spec` and `approxNonnegRank_pos_of_true` for
     `CMSApproximateRankUpperBound.approxNonnegRank`.
2. **Factor Balancing, Level-Set Discretization, & `Theorem 5` Direction 1 (`Section 2`):**
   - Rescales any `ε`-approximator `M''` (`‖M_f - M''‖_∞ ≤ ε`) to `M' = (1 / (1 + ε)) • M''` in
     `[0, 1]^{X × Y}` within `2 ε` of `M_f`, balances every rank-1 outer product `u_t ⊗ v_t` to
     `‖u'_t‖_∞, ‖v'_t‖_∞ ≤ 1`, and discretizes into `K = ⌈2 r / ε⌉` threshold rectangles of
     weight `1 / K²`, proving `srec1Weight f (3 * ε) ≤ rk⁺_ε(M_f)` and
     `logSrec1 f (3 * ε) ≤ log₂(rk⁺_ε(M_f))`.
3. **Equality Function `srec^1_ε(EQ_n) ≤ log₂(1 / ε)` & Elementary Frobenius Bound (`Section 3`):**
   - Formalizes the independent subset-product distribution `R = A × A` (`Pr[x ∈ A] = ε`) with
     weight `w_R = p_R / ε`, proving `srec1Weight (eqFn n) ε ≤ 1 / ε` and
     `logSrec1 (eqFn n) ε ≤ log₂(1 / ε)`.
   - Proves the elementary Cauchy–Schwarz / Frobenius rank lower bound
     `(2 ^ n) (1 - ε)² ≤ ((1 + ε)² + (2 ^ n - 1) ε²) rk⁺_ε(I_{2^n})` (giving `≥ 4` at `ε = 1/3`,
     `n ≥ 6`, illustrating why the stronger `Ω(n / (ε² log(1/ε)))` bound requires additional tools).
-/

set_option autoImplicit false

namespace PNP.KMSY14SmoothRectNonnegRankCore

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.ConicalJuntaAndNonnegRankCore (commMatrix HasNonnegRank hasNonnegRank_card_rows
  hasNonnegRank_smul)
open PNP.CMSApproximateRankUpperBound (HasApproxNonnegRankLe approxNonnegRank)
open PNP.KLLRX12ZeroCommRelaxedPartCore (Rect rectMem totalPartialFn IsSmoothRectFeasible
  smoothRectBound exists_primalFeasible)
open PNP.LRT22EntropyAndInfoTheoryCore (log2 log2_le_log2 log2_nonneg)
open PNP.RealCommunicationAndDAGProtocolCore (eqFn eqFn_eq_true_iff)
open PNP.LovettDiscrepancyAndRankCore (rowspace_orthonormal_factorization)

/-! ## Section 1: Log-Scaled Smooth Rectangle Bound & LP Attainment -/

/-- Exact compatibility between `LRT22.log2` and `Real.logb 2`. -/
@[simp] theorem log2_eq_logb (x : ℝ) : log2 x = Real.logb 2 x := rfl

/-- Linear smooth-rectangle LP optimal total weight `W = ∑_R w_R` for `totalPartialFn f` at
label `true` and error `ε` (`KLLRX12` `smoothRectBound`). -/
noncomputable def srec1Weight {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) (ε : ℝ) : ℝ :=
  smoothRectBound (totalPartialFn f) ε true

/-- Log-scaled one-sided smooth rectangle bound `srec¹_ε(f) := log₂(srec1Weight f ε)`
matching `KMSY14` Definition 2 and Appendix B footnote 6. -/
noncomputable def logSrec1 {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (ε : ℝ) : ℝ :=
  log2 (srec1Weight f ε)

/-- Unfolded `srec1Weight` equals the `sInf` of feasible total rectangle weights. -/
theorem srec1Weight_eq_sInf {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (ε : ℝ) :
    srec1Weight f ε =
      sInf { t : ℝ | ∃ w : Rect X Y → ℝ,
        IsSmoothRectFeasible (totalPartialFn f) ε true w ∧ t = ∑ R : Rect X Y, w R } := rfl

/-- Singleton-rectangle construction yields a finite `IsSmoothRectFeasible` witness for any
`f : X → Y → Bool` and `ε ≥ 0`. -/
theorem exists_smoothRect_feasible {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ w : Rect X Y → ℝ, IsSmoothRectFeasible (totalPartialFn f) ε true w := by
  obtain ⟨w₀, hw₀⟩ := exists_primalFeasible (totalPartialFn f) hε
  exact ⟨fun R => w₀ R true, (hw₀.toSmoothRect true).1⟩

/-- Every smooth-rectangle feasible weight vector has nonnegative total weight, so the LP feasible
objective set is bounded below by `0`. -/
theorem srec1Weight_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ srec1Weight f ε := by
  obtain ⟨w₀, hw₀⟩ := exists_smoothRect_feasible f hε
  refine le_csInf ⟨∑ R : Rect X Y, w₀ R, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact Finset.sum_nonneg fun R _ => hw.nonneg R

/-- Any `IsSmoothRectFeasible (totalPartialFn f) ε true w` upper-bounds `srec1Weight f ε`. -/
theorem srec1Weight_le_of_feasible {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool} {ε : ℝ} {w : Rect X Y → ℝ}
    (hw : IsSmoothRectFeasible (totalPartialFn f) ε true w) :
    srec1Weight f ε ≤ ∑ R : Rect X Y, w R := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨w', hw', rfl⟩
  exact Finset.sum_nonneg fun R _ => hw'.nonneg R

/-- Whenever `f` takes the value `true` on at least one input pair `(x₀, y₀)`, every feasible
smooth-rectangle assignment has total weight at least `1 - ε`, hence `1 - ε ≤ srec1Weight f ε`. -/
theorem one_sub_eps_le_srec1Weight {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool} {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∃ x y, f x y = true) :
    1 - ε ≤ srec1Weight f ε := by
  obtain ⟨x₀, y₀, hf⟩ := h1
  obtain ⟨w₀, hw₀⟩ := exists_smoothRect_feasible f hε
  refine le_csInf ⟨∑ R : Rect X Y, w₀ R, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  have hlow := hw.lower_z0 (x₀, y₀) (Finset.mem_univ _) hf
  have hsum : (∑ R : Rect X Y, if rectMem R (x₀, y₀) then w R else 0) ≤ ∑ R : Rect X Y, w R :=
    Finset.sum_le_sum fun R _ => by split_ifs <;> [exact le_rfl; exact hw.nonneg R]
  exact hlow.trans hsum

/-- Positivity of `srec1Weight f ε` under `1`-inhabitedness (`∃ x y, f x y = true`) and `0 ≤ ε < 1`. -/
theorem srec1Weight_pos {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (h1 : ∃ x y, f x y = true) :
    0 < srec1Weight f ε :=
  lt_of_lt_of_le (by linarith) (one_sub_eps_le_srec1Weight hε0 h1)

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem isClosed_setOf_forall_local {ι α : Type*} [TopologicalSpace α] {P : ι → α → Prop}
    (hP : ∀ i, IsClosed { x : α | P i x }) :
    IsClosed { x : α | ∀ i, P i x } := by
  have heq : { x : α | ∀ i, P i x } = ⋂ i, { x : α | P i x } := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter hP

private noncomputable def finBoxLPSet {m : Nat} {α : Type} (lo hi : α → ℝ) (mem : α → Fin m → Bool)
    (W₀ : ℝ) : Set (Fin m → ℝ) :=
  { v | (∀ i, 0 ≤ v i) ∧
    (∀ a, lo a ≤ ∑ i : Fin m, if mem a i = true then v i else 0) ∧
    (∀ a, (∑ i : Fin m, if mem a i = true then v i else 0) ≤ hi a) ∧
    (∑ i : Fin m, v i ≤ W₀) }

private theorem exists_fin_box_lp_min {m : Nat} {α : Type}
    (lo hi : α → ℝ) (mem : α → Fin m → Bool) (v₀ : Fin m → ℝ)
    (hv₀_nn : ∀ i, 0 ≤ v₀ i)
    (hv₀_lo : ∀ a, lo a ≤ ∑ i : Fin m, if mem a i = true then v₀ i else 0)
    (hv₀_hi : ∀ a, (∑ i : Fin m, if mem a i = true then v₀ i else 0) ≤ hi a) :
    ∃ v : Fin m → ℝ, (∀ i, 0 ≤ v i) ∧
      (∀ a, lo a ≤ ∑ i : Fin m, if mem a i = true then v i else 0) ∧
      (∀ a, (∑ i : Fin m, if mem a i = true then v i else 0) ≤ hi a) ∧
      ∀ v' : Fin m → ℝ, (∀ i, 0 ≤ v' i) →
        (∀ a, lo a ≤ ∑ i : Fin m, if mem a i = true then v' i else 0) →
        (∀ a, (∑ i : Fin m, if mem a i = true then v' i else 0) ≤ hi a) →
        (∑ i : Fin m, v i) ≤ ∑ i : Fin m, v' i := by
  let W₀ : ℝ := ∑ i : Fin m, v₀ i
  let S : Set (Fin m → ℝ) := finBoxLPSet lo hi mem W₀
  have hS_ne : S.Nonempty := ⟨v₀, hv₀_nn, hv₀_lo, hv₀_hi, le_rfl⟩
  have hcontSum : Continuous fun v : Fin m → ℝ => ∑ i : Fin m, v i :=
    continuous_finset_sum_real Finset.univ _ fun i _ => continuous_apply i
  have hcontMem : ∀ a : α, Continuous fun v : Fin m → ℝ =>
      ∑ i : Fin m, if mem a i = true then v i else 0 := fun a =>
    continuous_finset_sum_real Finset.univ _ fun i _ => by
      by_cases h : mem a i = true
      · simp only [h, ↓reduceIte]; exact continuous_apply i
      · simp [h]; exact continuous_const
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { v : Fin m → ℝ | ∀ i : Fin m, 0 ≤ v i } :=
      isClosed_setOf_forall_local fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { v : Fin m → ℝ | ∀ a : α, lo a ≤ ∑ i : Fin m, if mem a i = true then v i else 0 } :=
      isClosed_setOf_forall_local fun a => isClosed_le continuous_const (hcontMem a)
    have h3 : IsClosed { v : Fin m → ℝ | ∀ a : α, (∑ i : Fin m, if mem a i = true then v i else 0) ≤ hi a } :=
      isClosed_setOf_forall_local fun a => isClosed_le (hcontMem a) continuous_const
    have h4 : IsClosed { v : Fin m → ℝ | ∑ i : Fin m, v i ≤ W₀ } :=
      isClosed_le hcontSum continuous_const
    dsimp only [S]
    unfold finBoxLPSet
    exact h1.inter (h2.inter (h3.inter h4))
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : Fin m => Set.Icc 0 W₀ := fun v hv i _ =>
    ⟨hv.1 i, (Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)).trans hv.2.2.2⟩
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨v, hv_mem, hv_min⟩ := hS_compact.exists_isMinOn hS_ne hcontSum.continuousOn
  refine ⟨v, hv_mem.1, hv_mem.2.1, hv_mem.2.2.1, fun v' hv'1 hv'2 hv'3 => ?_⟩
  by_cases hbd : ∑ i : Fin m, v' i ≤ W₀
  · exact hv_min ⟨hv'1, hv'2, hv'3, hbd⟩
  · exact hv_mem.2.2.2.trans (le_of_not_ge hbd)

/-- Compact attainment of the smooth-rectangle LP minimum: for any `f : X → Y → Bool` and `ε ≥ 0`,
there exists a feasible weight assignment `w` whose sum equals `srec1Weight f ε`. -/
theorem exists_srec1Weight_optimal {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ w : Rect X Y → ℝ,
      IsSmoothRectFeasible (totalPartialFn f) ε true w ∧ ∑ R : Rect X Y, w R = srec1Weight f ε := by
  obtain ⟨w₀, hw₀⟩ := exists_smoothRect_feasible f hε
  obtain ⟨e⟩ := Fintype.truncEquivFin (Rect X Y)
  let m : Nat := Fintype.card (Rect X Y)
  let toRectW : (Fin m → ℝ) → (Rect X Y → ℝ) := fun v R => v (e R)
  let ofRectW : (Rect X Y → ℝ) → (Fin m → ℝ) := fun w i => w (e.symm i)
  let lo : X × Y → ℝ := fun xy => if f xy.1 xy.2 = true then 1 - ε else 0
  let hi : X × Y → ℝ := fun xy => if f xy.1 xy.2 = true then 1 else ε
  let mem : X × Y → Fin m → Bool := fun xy i => decide (rectMem (e.symm i) xy)
  have hmem_v : ∀ (xy : X × Y) (v : Fin m → ℝ),
      (∑ R : Rect X Y, if rectMem R xy then toRectW v R else 0) =
        ∑ i : Fin m, if mem xy i = true then v i else 0 := fun xy v =>
    Fintype.sum_equiv e _ _ fun R => by
      simp only [toRectW, mem, Equiv.symm_apply_apply, decide_eq_true_eq]
  have hmem_w : ∀ (xy : X × Y) (w : Rect X Y → ℝ),
      (∑ i : Fin m, if mem xy i = true then ofRectW w i else 0) =
        ∑ R : Rect X Y, if rectMem R xy then w R else 0 := fun xy w =>
    Fintype.sum_equiv e.symm _ _ fun i => by
      simp only [ofRectW, mem, decide_eq_true_eq]
  have hsum_v : ∀ v : Fin m → ℝ, (∑ R : Rect X Y, toRectW v R) = ∑ i : Fin m, v i := fun v =>
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hsum_w : ∀ w : Rect X Y → ℝ, (∑ i : Fin m, ofRectW w i) = ∑ R : Rect X Y, w R := fun w =>
    Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hv₀_nn : ∀ i, 0 ≤ ofRectW w₀ i := fun i => hw₀.nonneg (e.symm i)
  have hv₀_lo : ∀ xy, lo xy ≤ ∑ i : Fin m, if mem xy i = true then ofRectW w₀ i else 0 := fun xy => by
    rw [hmem_w]; dsimp only [lo]
    by_cases hxy : f xy.1 xy.2 = true
    · simp only [hxy]; exact hw₀.lower_z0 xy (Finset.mem_univ _) hxy
    · simp only [hxy]; exact Finset.sum_nonneg fun R _ => by split_ifs <;> [exact hw₀.nonneg R; exact le_rfl]
  have hv₀_hi : ∀ xy, (∑ i : Fin m, if mem xy i = true then ofRectW w₀ i else 0) ≤ hi xy := fun xy => by
    rw [hmem_w]; dsimp only [hi]
    by_cases hxy : f xy.1 xy.2 = true
    · simp only [hxy]; exact hw₀.upper_z0 xy (Finset.mem_univ _) hxy
    · simp only [hxy]; exact hw₀.upper_other xy (Finset.mem_univ _) hxy
  obtain ⟨v, hv_nn, hv_lo, hv_hi, hv_min⟩ := exists_fin_box_lp_min lo hi mem (ofRectW w₀) hv₀_nn hv₀_lo hv₀_hi
  have hw_feas : IsSmoothRectFeasible (totalPartialFn f) ε true (toRectW v) :=
    { nonneg := fun R => hv_nn (e R)
      lower_z0 := fun xy _ hxy => by
        dsimp only [totalPartialFn] at hxy
        rw [hmem_v]; simpa [lo, hxy] using hv_lo xy
      upper_z0 := fun xy _ hxy => by
        dsimp only [totalPartialFn] at hxy
        rw [hmem_v]; simpa [hi, hxy] using hv_hi xy
      upper_other := fun xy _ hxy => by
        dsimp only [totalPartialFn] at hxy
        rw [hmem_v]; simpa [hi, hxy] using hv_hi xy }
  refine ⟨toRectW v, hw_feas, le_antisymm ?_ (srec1Weight_le_of_feasible hw_feas)⟩
  refine le_csInf ⟨∑ R, w₀ R, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [hsum_v v, ← hsum_w w]
  refine hv_min (ofRectW w) (fun i => hw.nonneg (e.symm i)) (fun xy => ?_) (fun xy => ?_)
  · rw [hmem_w]; dsimp only [lo]
    by_cases hxy : f xy.1 xy.2 = true
    · simp only [hxy]; exact hw.lower_z0 xy (Finset.mem_univ _) hxy
    · simp only [hxy]; exact Finset.sum_nonneg fun R _ => by split_ifs <;> [exact hw.nonneg R; exact le_rfl]
  · rw [hmem_w]; dsimp only [hi]
    by_cases hxy : f xy.1 xy.2 = true
    · simp only [hxy]; exact hw.upper_z0 xy (Finset.mem_univ _) hxy
    · simp only [hxy]; exact hw.upper_other xy (Finset.mem_univ _) hxy

/-- Nonemptiness and witness attainment for `CMSApproximateRankUpperBound.approxNonnegRank` when
`0 ≤ ε`. -/
theorem approxNonnegRank_spec {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (f : X → Y → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    HasApproxNonnegRankLe (commMatrix ℝ f) ε (approxNonnegRank ε (commMatrix ℝ f)) := by
  have hself : HasApproxNonnegRankLe (commMatrix ℝ f) ε (Fintype.card X) := by
    refine ⟨commMatrix ℝ f, hasNonnegRank_card_rows _ fun x y => ?_, fun x y => ?_⟩
    · dsimp only [commMatrix, Matrix.of_apply]; split_ifs <;> norm_num
    · simp [hε]
  exact Nat.sInf_mem
    (⟨Fintype.card X, hself⟩ : {r : Nat | HasApproxNonnegRankLe (commMatrix ℝ f) ε r}.Nonempty)

/-- If `∃ x y, f x y = true` and `0 ≤ ε < 1`, then `1 ≤ approxNonnegRank ε (commMatrix ℝ f)`. -/
theorem approxNonnegRank_pos_of_true {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    {f : X → Y → Bool} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (h1 : ∃ x y, f x y = true) :
    1 ≤ approxNonnegRank ε (commMatrix ℝ f) := by
  obtain ⟨A, hnn, herr⟩ := approxNonnegRank_spec f hε0
  by_contra h0
  have hr0 : approxNonnegRank ε (commMatrix ℝ f) = 0 := by omega
  rw [hr0] at hnn
  obtain ⟨u, v, _, _, hA⟩ := hnn
  obtain ⟨x₀, y₀, hf⟩ := h1
  have hA0 : A x₀ y₀ = 0 := by simp [hA]
  have herr0 := herr x₀ y₀
  simp only [commMatrix, Matrix.of_apply, hf, ↓reduceIte, hA0, zero_sub, abs_neg, abs_one] at herr0
  linarith

/-! ## Section 2: Factor Balancing, Level-Set Discretization, & `Theorem 5` Direction 1 -/

/-- Entrywise nonnegativity of any matrix admitting a nonnegative rank decomposition. -/
theorem hasNonnegRank_entry_nonneg {X Y : Type} {M : Matrix X Y ℝ} {r : Nat}
    (h : HasNonnegRank M r) (x : X) (y : Y) : 0 ≤ M x y := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (hu t x) (hv t y)

/-- Scaling a `u ⊗ v` rank-1 matrix with `0 ≤ u, v` and `u x * v y ≤ 1` to achieve `‖u'‖_∞ ≤ 1`
and `‖v'‖_∞ ≤ 1`. -/
private theorem balance_rankOne_factors {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (u : X → ℝ) (v : Y → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (hbd : ∀ x y, u x * v y ≤ 1) :
    ∃ (u' : X → ℝ) (v' : Y → ℝ),
      (∀ x, 0 ≤ u' x ∧ u' x ≤ 1) ∧ (∀ y, 0 ≤ v' y ∧ v' y ≤ 1) ∧
      (∀ x y, u' x * v' y = u x * v y) := by
  set a : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  set b : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have ha_ge : ∀ x, u x ≤ a := fun x => Finset.le_sup' u (Finset.mem_univ x)
  have hb_ge : ∀ y, v y ≤ b := fun y => Finset.le_sup' v (Finset.mem_univ y)
  have ha_eq : a = u x₀ := hx₀
  have hb_eq : b = v y₀ := hy₀
  have hab : a * b ≤ 1 := by rw [ha_eq, hb_eq]; exact hbd x₀ y₀
  by_cases ha1 : a ≤ 1
  · by_cases hb1 : b ≤ 1
    · exact ⟨u, v, fun x => ⟨hu x, (ha_ge x).trans ha1⟩,
        fun y => ⟨hv y, (hb_ge y).trans hb1⟩, fun _ _ => rfl⟩
    · have hb_pos : 0 < b := lt_of_le_of_lt zero_le_one (not_le.mp hb1)
      refine ⟨fun x => b * u x, fun y => v y / b, fun x => ⟨mul_nonneg hb_pos.le (hu x), ?_⟩,
        fun y => ⟨div_nonneg (hv y) hb_pos.le, ?_⟩, fun x y => ?_⟩
      · calc b * u x ≤ b * a := mul_le_mul_of_nonneg_left (ha_ge x) hb_pos.le
          _ = a * b := mul_comm b a
          _ ≤ 1 := hab
      · rw [div_le_one hb_pos]; exact hb_ge y
      · field_simp [hb_pos.ne']
  · have ha_pos : 0 < a := lt_of_le_of_lt zero_le_one (not_le.mp ha1)
    refine ⟨fun x => u x / a, fun y => a * v y, fun x => ⟨div_nonneg (hu x) ha_pos.le, ?_⟩,
      fun y => ⟨mul_nonneg ha_pos.le (hv y), ?_⟩, fun x y => ?_⟩
    · rw [div_le_one ha_pos]; exact ha_ge x
    · calc a * v y ≤ a * b := mul_le_mul_of_nonneg_left (hb_ge y) ha_pos.le
        _ ≤ 1 := hab
    · field_simp [ha_pos.ne']

/-- Level-set rounding error bounds for `K` uniform thresholds `(k + 1) / K` on `z ∈ [0, 1]`. -/
private theorem levelCount_bounds {K : Nat} (hK : 1 ≤ K) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let avg : ℝ :=
      ((Finset.univ.filter fun k : Fin K => ((k.val + 1 : ℝ) / (K : ℝ)) ≤ z).card : ℝ) / (K : ℝ)
    0 ≤ avg ∧ avg ≤ z ∧ z - 1 / (K : ℝ) ≤ avg := by
  intro avg
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let m : Nat := min K (Nat.floor (z * (K : ℝ)))
  have hm_le_K : m ≤ K := min_le_left K _
  have hcard : (Finset.univ.filter fun k : Fin K => ((k.val + 1 : ℝ) / (K : ℝ)) ≤ z).card = m := by
    have hfilt :
        (Finset.univ.filter fun k : Fin K => ((k.val + 1 : ℝ) / (K : ℝ)) ≤ z) =
        Finset.univ.filter fun k : Fin K => k.val < m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiv : ((k.val + 1 : ℝ) / (K : ℝ)) ≤ z ↔ ((k.val + 1 : Nat) : ℝ) ≤ z * (K : ℝ) := by
        rw [div_le_iff₀ hKpos]; push_cast; rfl
      rw [hdiv, ← Nat.le_floor_iff (mul_nonneg hz0 hKpos.le)]
      simp only [m, lt_min_iff]
      omega
    rw [hfilt]
    refine Eq.trans (Finset.card_bij
      (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ _ k₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le_K⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩) (Finset.card_fin m)
  have havg_eq : avg = (m : ℝ) / (K : ℝ) := by dsimp only [avg]; rw [hcard]
  rw [havg_eq]
  refine ⟨div_nonneg (Nat.cast_nonneg m) hKpos.le, ?_, ?_⟩
  · rw [div_le_iff₀ hKpos]
    have hm_le_fl : (m : ℝ) ≤ (Nat.floor (z * (K : ℝ)) : ℝ) := by
      exact_mod_cast (min_le_right K (Nat.floor (z * (K : ℝ))))
    exact hm_le_fl.trans (Nat.floor_le (mul_nonneg hz0 hKpos.le))
  · by_cases hfl : K ≤ Nat.floor (z * (K : ℝ))
    · have hmK : m = K := min_eq_left hfl
      rw [hmK, div_self hKpos.ne']
      have h1K : 0 ≤ 1 / (K : ℝ) := by positivity
      linarith
    · have hm_fl : m = Nat.floor (z * (K : ℝ)) := min_eq_right (le_of_not_ge hfl)
      rw [hm_fl, sub_le_iff_le_add, ← add_div, le_div_iff₀ hKpos]
      exact (Nat.lt_floor_add_one (z * (K : ℝ))).le

/-- **Theorem 5, Direction 1 (`kmsy14_srec1Weight_le_approxNonnegRank`):**
If `commMatrix ℝ f` has `ε`-approximate nonnegative rank at most `r` (`0 < ε`), then
`srec1Weight f (3 * ε) ≤ r`. -/
theorem kmsy14_srec1Weight_le_approxNonnegRank {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool} {ε : ℝ} {r : Nat}
    (hε : 0 < ε) (h : HasApproxNonnegRankLe (commMatrix ℝ f) ε r) :
    srec1Weight f (3 * ε) ≤ (r : ℝ) := by
  by_cases hX : IsEmpty X
  · let w : Rect X Y → ℝ := fun _ => 0
    have hw : IsSmoothRectFeasible (totalPartialFn f) (3 * ε) true w :=
      { nonneg := fun _ => le_rfl
        lower_z0 := fun xy _ _ => False.elim (hX.false xy.1)
        upper_z0 := fun xy _ _ => False.elim (hX.false xy.1)
        upper_other := fun xy _ _ => False.elim (hX.false xy.1) }
    have hle := srec1Weight_le_of_feasible hw
    simp only [w, Finset.sum_const_zero] at hle
    exact hle.trans (Nat.cast_nonneg r)
  by_cases hY : IsEmpty Y
  · let w : Rect X Y → ℝ := fun _ => 0
    have hw : IsSmoothRectFeasible (totalPartialFn f) (3 * ε) true w :=
      { nonneg := fun _ => le_rfl
        lower_z0 := fun xy _ _ => False.elim (hY.false xy.2)
        upper_z0 := fun xy _ _ => False.elim (hY.false xy.2)
        upper_other := fun xy _ _ => False.elim (hY.false xy.2) }
    have hle := srec1Weight_le_of_feasible hw
    simp only [w, Finset.sum_const_zero] at hle
    exact hle.trans (Nat.cast_nonneg r)
  have : Nonempty X := not_isEmpty_iff.mp hX
  have : Nonempty Y := not_isEmpty_iff.mp hY
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨A, hnn, herr⟩ := h
    obtain ⟨u, v, _, _, hA⟩ := hnn
    have hA0 : ∀ x y, A x y = 0 := fun x y => by simp [hA]
    let w : Rect X Y → ℝ := fun _ => 0
    have hw : IsSmoothRectFeasible (totalPartialFn f) (3 * ε) true w :=
      { nonneg := fun _ => le_rfl
        lower_z0 := fun xy _ hf => by
          dsimp only [totalPartialFn] at hf
          have herr0 := herr xy.1 xy.2
          have hcomm : commMatrix ℝ f xy.1 xy.2 = 1 := by simp [commMatrix, hf]
          rw [hcomm, hA0 xy.1 xy.2, zero_sub, abs_neg, abs_one] at herr0
          simp only [w, ite_self, Finset.sum_const_zero]
          linarith
        upper_z0 := fun _ _ _ => by simp [w]
        upper_other := fun _ _ _ => by simp only [w, ite_self, Finset.sum_const_zero]; positivity }
    have hle := srec1Weight_le_of_feasible hw
    simpa [w] using hle
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
  obtain ⟨M'', hnn'', herr''⟩ := h
  have h1eps : 0 < 1 + ε := by linarith
  let M' : Matrix X Y ℝ := (1 / (1 + ε)) • M''
  have hM'_nn : HasNonnegRank M' r := hasNonnegRank_smul (1 / (1 + ε)) (by positivity) hnn''
  have hM'_bounds : ∀ x y, 0 ≤ M' x y ∧ M' x y ≤ 1 := fun x y => by
    have h0 : 0 ≤ M'' x y := hasNonnegRank_entry_nonneg hnn'' x y
    have hle : M'' x y ≤ 1 + ε := by
      have hxy := (abs_sub_le_iff.mp (herr'' x y)).1
      have hcomm : commMatrix ℝ f x y ≤ 1 := by
        dsimp only [commMatrix, Matrix.of_apply]; split_ifs <;> norm_num
      linarith
    refine ⟨mul_nonneg (by positivity) h0, ?_⟩
    dsimp only [M', Matrix.smul_apply, smul_eq_mul]
    rw [one_div, inv_mul_le_iff₀ h1eps, mul_one]
    exact hle
  have hM'_true : ∀ x y, f x y = true → 1 - 2 * ε ≤ M' x y := fun x y hf => by
    have hxy := (abs_sub_le_iff.mp (herr'' x y)).2
    have hcomm : commMatrix ℝ f x y = 1 := by simp [commMatrix, hf]
    have hlo : 1 - ε ≤ M'' x y := by linarith
    have h12 : (1 + ε) * (1 - 2 * ε) ≤ 1 - ε := by nlinarith
    dsimp only [M', Matrix.smul_apply, smul_eq_mul]
    rw [one_div, le_inv_mul_iff₀ h1eps]
    exact h12.trans hlo
  have hM'_false : ∀ x y, f x y = false → M' x y ≤ ε := fun x y hf => by
    have hxy := (abs_sub_le_iff.mp (herr'' x y)).1
    have hcomm : commMatrix ℝ f x y = 0 := by simp [commMatrix, hf]
    have hhi : M'' x y ≤ ε := by linarith
    have he : ε ≤ ε * (1 + ε) := by nlinarith [sq_nonneg ε]
    dsimp only [M', Matrix.smul_apply, smul_eq_mul]
    rw [one_div, inv_mul_le_iff₀ h1eps, mul_comm]
    exact hhi.trans he
  obtain ⟨u0, v0, hu0, hv0, hM'eq⟩ := hM'_nn
  have hbal : ∀ t : Fin r, ∃ (u' : X → ℝ) (v' : Y → ℝ),
      (∀ x, 0 ≤ u' x ∧ u' x ≤ 1) ∧ (∀ y, 0 ≤ v' y ∧ v' y ≤ 1) ∧
      (∀ x y, u' x * v' y = u0 t x * v0 t y) := fun t => by
    refine balance_rankOne_factors (u0 t) (v0 t) (hu0 t) (hv0 t) fun x y => ?_
    have hsum : u0 t x * v0 t y ≤ ∑ s : Fin r, u0 s x * v0 s y :=
      Finset.single_le_sum (fun s _ => mul_nonneg (hu0 s x) (hv0 s y)) (Finset.mem_univ t)
    have hMe : ∑ s : Fin r, u0 s x * v0 s y = M' x y := by
      have := congrFun (congrFun hM'eq x) y
      simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply] using this.symm
    exact hsum.trans (hMe ▸ (hM'_bounds x y).2)
  choose u1 v1 hu1 hv1 huv1 using hbal
  let K : Nat := Nat.ceil (2 * (r : ℝ) / ε)
  have hK_ge_real : 2 * (r : ℝ) / ε ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge_real
  have hK : 1 ≤ K := by
    by_contra hlt
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK_pos_real
    exact lt_irrefl 0 hK_pos_real
  let rect : Fin r → Fin K → Fin K → Rect X Y := fun t k k' =>
    (Finset.univ.filter fun x => ((k.val + 1 : ℝ) / (K : ℝ)) ≤ u1 t x,
     Finset.univ.filter fun y => ((k'.val + 1 : ℝ) / (K : ℝ)) ≤ v1 t y)
  let w : Rect X Y → ℝ := fun R =>
    ∑ t : Fin r, ∑ k : Fin K, ∑ k' : Fin K,
      if rect t k k' = R then (1 : ℝ) / (K : ℝ) ^ 2 else 0
  have hw_nn : ∀ R, 0 ≤ w R := fun R =>
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun k' _ => by
      split_ifs <;> positivity
  have hw_sum : ∑ R : Rect X Y, w R = (r : ℝ) := by
    unfold w
    rw [Finset.sum_comm]
    have h1 : ∀ t : Fin r, (∑ R : Rect X Y, ∑ k : Fin K, ∑ k' : Fin K,
        if rect t k k' = R then (1 : ℝ) / (K : ℝ) ^ 2 else 0) = 1 := fun t => by
      rw [Finset.sum_comm]
      have h2 : ∀ k : Fin K, (∑ R : Rect X Y, ∑ k' : Fin K,
          if rect t k k' = R then (1 : ℝ) / (K : ℝ) ^ 2 else 0) = 1 / (K : ℝ) := fun k => by
        rw [Finset.sum_comm]
        have h3 : ∀ k' : Fin K, (∑ R : Rect X Y,
            if rect t k k' = R then (1 : ℝ) / (K : ℝ) ^ 2 else 0) = 1 / (K : ℝ) ^ 2 := fun k' => by
          rw [Finset.sum_eq_single (rect t k k')]
          · simp
          · intro R _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        simp_rw [h3, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hK_pos_real.ne']
      simp_rw [h2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hK_pos_real.ne'
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hw_eval : ∀ xy : X × Y,
      (∑ R : Rect X Y, if rectMem R xy then w R else 0) =
        ∑ t : Fin r,
          (((Finset.univ.filter fun k : Fin K => ((k.val + 1 : ℝ) / (K : ℝ)) ≤ u1 t xy.1).card : ℝ) /
            (K : ℝ)) *
          (((Finset.univ.filter fun k' : Fin K => ((k'.val + 1 : ℝ) / (K : ℝ)) ≤ v1 t xy.2).card : ℝ) /
            (K : ℝ)) := fun xy => by
    unfold w
    have hpull : ∀ R : Rect X Y,
        (if rectMem R xy then ∑ t : Fin r, ∑ k : Fin K, ∑ k' : Fin K,
          if rect t k k' = R then (1 : ℝ) / (K : ℝ) ^ 2 else 0 else 0) =
        ∑ t : Fin r, ∑ k : Fin K, ∑ k' : Fin K,
          if rectMem R xy ∧ rect t k k' = R then (1 : ℝ) / (K : ℝ) ^ 2 else 0 := fun R => by
      by_cases hm : rectMem R xy
      · simp only [hm, true_and, ↓reduceIte]
      · simp [hm]
    simp_rw [hpull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    have hswap : ∀ k : Fin K, (∑ R : Rect X Y, ∑ k' : Fin K,
        if rectMem R xy ∧ rect t k k' = R then (1 : ℝ) / (K : ℝ) ^ 2 else 0) =
        ∑ k' : Fin K, if rectMem (rect t k k') xy then (1 : ℝ) / (K : ℝ) ^ 2 else 0 := fun k => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_eq_single (rect t k k')]
      · by_cases hm : rectMem (rect t k k') xy <;> simp [hm]
      · intro R _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hswap]
    have hsplit : ∀ k : Fin K, ∀ k' : Fin K,
        (if rectMem (rect t k k') xy then (1 : ℝ) / (K : ℝ) ^ 2 else 0) =
        (if ((k.val + 1 : ℝ) / (K : ℝ)) ≤ u1 t xy.1 then (1 : ℝ) / (K : ℝ) else 0) *
        (if ((k'.val + 1 : ℝ) / (K : ℝ)) ≤ v1 t xy.2 then (1 : ℝ) / (K : ℝ) else 0) := by
      intro k k'
      simp only [rectMem, rect, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : ((k.val + 1 : ℝ) / (K : ℝ)) ≤ u1 t xy.1 <;>
        by_cases h2 : ((k'.val + 1 : ℝ) / (K : ℝ)) ≤ v1 t xy.2 <;>
        simp [h1, h2]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have hcU : (∑ k : Fin K, if ((k.val + 1 : ℝ) / (K : ℝ)) ≤ u1 t xy.1 then (1 : ℝ) / (K : ℝ) else 0) =
        ((Finset.univ.filter fun k : Fin K => ((k.val + 1 : ℝ) / (K : ℝ)) ≤ u1 t xy.1).card : ℝ) /
          (K : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcV : (∑ k' : Fin K, if ((k'.val + 1 : ℝ) / (K : ℝ)) ≤ v1 t xy.2 then (1 : ℝ) / (K : ℝ) else 0) =
        ((Finset.univ.filter fun k' : Fin K => ((k'.val + 1 : ℝ) / (K : ℝ)) ≤ v1 t xy.2).card : ℝ) /
          (K : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hcU, hcV]
  have hw_le_M' : ∀ xy : X × Y,
      (∑ R : Rect X Y, if rectMem R xy then w R else 0) ≤ M' xy.1 xy.2 := fun xy => by
    rw [hw_eval xy]
    have hMe : M' xy.1 xy.2 = ∑ t : Fin r, u1 t xy.1 * v1 t xy.2 := by
      have := congrFun (congrFun hM'eq xy.1) xy.2
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun t _ => (huv1 t xy.1 xy.2).symm
    rw [hMe]
    refine Finset.sum_le_sum fun t _ => ?_
    have hlu := levelCount_bounds hK (hu1 t xy.1).1 (hu1 t xy.1).2
    have hlv := levelCount_bounds hK (hv1 t xy.2).1 (hv1 t xy.2).2
    exact mul_le_mul hlu.2.1 hlv.2.1 hlv.1 (hu1 t xy.1).1
  have hw_diff : ∀ xy : X × Y,
      M' xy.1 xy.2 - (∑ R : Rect X Y, if rectMem R xy then w R else 0) ≤ ε := fun xy => by
    rw [hw_eval xy]
    have hMe : M' xy.1 xy.2 = ∑ t : Fin r, u1 t xy.1 * v1 t xy.2 := by
      have := congrFun (congrFun hM'eq xy.1) xy.2
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun t _ => (huv1 t xy.1 xy.2).symm
    rw [hMe, ← Finset.sum_sub_distrib]
    have hterm : ∀ t : Fin r,
        u1 t xy.1 * v1 t xy.2 -
        (((Finset.univ.filter fun k : Fin K => ((k.val + 1 : ℝ) / (K : ℝ)) ≤ u1 t xy.1).card : ℝ) /
          (K : ℝ)) *
        (((Finset.univ.filter fun k' : Fin K => ((k'.val + 1 : ℝ) / (K : ℝ)) ≤ v1 t xy.2).card : ℝ) /
          (K : ℝ)) ≤ 2 / (K : ℝ) := fun t => by
      have hlu := levelCount_bounds hK (hu1 t xy.1).1 (hu1 t xy.1).2
      have hlv := levelCount_bounds hK (hv1 t xy.2).1 (hv1 t xy.2).2
      set a := ((Finset.univ.filter fun k : Fin K => ((k.val + 1 : ℝ) / (K : ℝ)) ≤ u1 t xy.1).card : ℝ) /
        (K : ℝ)
      set b := ((Finset.univ.filter fun k' : Fin K => ((k'.val + 1 : ℝ) / (K : ℝ)) ≤ v1 t xy.2).card : ℝ) /
        (K : ℝ)
      have hu_d_le : u1 t xy.1 - a ≤ 1 / (K : ℝ) := by linarith [hlu.2.2]
      have hu_d_nn : 0 ≤ u1 t xy.1 - a := by linarith [hlu.2.1]
      have hv_d_le : v1 t xy.2 - b ≤ 1 / (K : ℝ) := by linarith [hlv.2.2]
      have hv_d_nn : 0 ≤ v1 t xy.2 - b := by linarith [hlv.2.1]
      have ha_le_1 : a ≤ 1 := hlu.2.1.trans (hu1 t xy.1).2
      have h1 : (u1 t xy.1 - a) * v1 t xy.2 ≤ 1 / (K : ℝ) :=
        (mul_le_mul hu_d_le (hv1 t xy.2).2 (hv1 t xy.2).1 (by positivity)).trans_eq (mul_one _)
      have h2 : a * (v1 t xy.2 - b) ≤ 1 / (K : ℝ) :=
        (mul_le_mul ha_le_1 hv_d_le hv_d_nn zero_le_one).trans_eq (one_mul _)
      have hid : u1 t xy.1 * v1 t xy.2 - a * b =
          (u1 t xy.1 - a) * v1 t xy.2 + a * (v1 t xy.2 - b) := by ring
      change u1 t xy.1 * v1 t xy.2 - a * b ≤ 2 / (K : ℝ)
      calc u1 t xy.1 * v1 t xy.2 - a * b
          = (u1 t xy.1 - a) * v1 t xy.2 + a * (v1 t xy.2 - b) := hid
        _ ≤ 1 / (K : ℝ) + 1 / (K : ℝ) := add_le_add h1 h2
        _ = 2 / (K : ℝ) := by ring
    calc ∑ t : Fin r, _ ≤ ∑ _t : Fin r, (2 : ℝ) / (K : ℝ) := Finset.sum_le_sum fun t _ => hterm t
      _ = 2 * (r : ℝ) / (K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ε := by
          rw [div_le_iff₀ hK_pos_real, mul_comm ε]
          exact (div_le_iff₀ hε).mp hK_ge_real
  have hw_feas : IsSmoothRectFeasible (totalPartialFn f) (3 * ε) true w :=
    { nonneg := hw_nn
      lower_z0 := fun xy _ hf => by
        have h1 := hM'_true xy.1 xy.2 hf
        have h2 := hw_diff xy
        linarith
      upper_z0 := fun xy _ _ => (hw_le_M' xy).trans (hM'_bounds xy.1 xy.2).2
      upper_other := fun xy _ hne => by
        have hff : f xy.1 xy.2 = false := Bool.eq_false_iff.mpr hne
        have h2 := hM'_false xy.1 xy.2 hff
        exact (hw_le_M' xy).trans (h2.trans (by linarith)) }
  rw [← hw_sum]
  exact srec1Weight_le_of_feasible hw_feas

/-- **Theorem 5, Direction 1 (Log Form, `kmsy14_srec1_le_log_approxNonnegRank`):**
For every Boolean function `f : X → Y → Bool` and `ε > 0`,
`srec¹_{3 ε}(f) ≤ log₂(rk⁺_ε(M_f))`. -/
theorem kmsy14_srec1_le_log_approxNonnegRank {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) {ε : ℝ} (hε : 0 < ε) :
    logSrec1 f (3 * ε) ≤ log2 (approxNonnegRank ε (commMatrix ℝ f) : ℝ) := by
  have hw := kmsy14_srec1Weight_le_approxNonnegRank hε (approxNonnegRank_spec f hε.le)
  unfold logSrec1
  rcases (srec1Weight_nonneg f (by linarith : 0 ≤ 3 * ε)).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [log2, Real.log_zero, zero_div]
    by_cases hr0 : approxNonnegRank ε (commMatrix ℝ f) = 0
    · simp [hr0]
    · have hr1 : (1 : ℝ) ≤ (approxNonnegRank ε (commMatrix ℝ f) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hr0
      exact log2_nonneg hr1
  · exact log2_le_log2 hpos hw

/-! ## Section 3: Tight `EQ_n` Upper Bound & Elementary Frobenius Lower Bound -/

/-- Independent `ε`-subset product probability on `A : Finset (Assignment n)`. -/
noncomputable def eqSubWeight (n : Nat) (ε : ℝ) (A : Finset (Assignment n)) : ℝ :=
  ∏ x : Assignment n, if x ∈ A then ε else 1 - ε

private theorem eqSubWeight_nonneg (n : Nat) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (A : Finset (Assignment n)) : 0 ≤ eqSubWeight n ε A := by
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs <;> linarith

private theorem sum_eqSubWeight_prod_equiv (n : Nat) (g : Assignment n → Bool → ℝ) :
    (∑ A : Finset (Assignment n), ∏ x : Assignment n, g x (decide (x ∈ A))) =
      ∏ x : Assignment n, (g x true + g x false) := by
  let e : Finset (Assignment n) ≃ (Assignment n → Bool) :=
    { toFun := fun A x => decide (x ∈ A)
      invFun := fun b => Finset.univ.filter fun x => b x = true
      left_inv := fun A => by ext x; simp
      right_inv := fun b => by funext x; simp }
  rw [Fintype.sum_equiv e (fun A => ∏ x : Assignment n, g x (decide (x ∈ A)))
    (fun b => ∏ x : Assignment n, g x (b x)) (fun _ => rfl)]
  rw [← Fintype.prod_sum fun x (b : Bool) => g x b]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]

/-- Total mass of `eqSubWeight n ε` equals `1`. -/
theorem sum_eqSubWeight_eq_one (n : Nat) (ε : ℝ) :
    ∑ A : Finset (Assignment n), eqSubWeight n ε A = 1 := by
  have h1 : (∑ A : Finset (Assignment n), eqSubWeight n ε A) =
      ∑ A : Finset (Assignment n), ∏ x : Assignment n,
        if decide (x ∈ A) then ε else 1 - ε := by
    refine Finset.sum_congr rfl fun A _ => Finset.prod_congr rfl fun x _ => by
      by_cases h : x ∈ A <;> simp [h]
  rw [h1, sum_eqSubWeight_prod_equiv n fun _ b => if b then ε else 1 - ε]
  exact Finset.prod_eq_one fun _ _ => by simp

/-- Marginal inclusion probability `∑_{A ∋ x} eqSubWeight n ε A = ε`. -/
theorem sum_eqSubWeight_mem_one (n : Nat) (ε : ℝ) (x₀ : Assignment n) :
    (∑ A : Finset (Assignment n), if x₀ ∈ A then eqSubWeight n ε A else 0) = ε := by
  let g : Assignment n → Bool → ℝ := fun x b =>
    if x = x₀ then (if b then ε else 0) else (if b then ε else 1 - ε)
  have h1 : (∑ A : Finset (Assignment n), if x₀ ∈ A then eqSubWeight n ε A else 0) =
      ∑ A : Finset (Assignment n), ∏ x : Assignment n, g x (decide (x ∈ A)) := by
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hx₀ : x₀ ∈ A
    · simp only [hx₀, ↓reduceIte, eqSubWeight]
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hxx : x = x₀
      · subst hxx; simp [g, hx₀]
      · by_cases hx : x ∈ A <;> simp [g, hxx, hx]
    · simp only [hx₀, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      simp [g, hx₀]
  rw [h1, sum_eqSubWeight_prod_equiv]
  rw [Finset.prod_eq_single x₀]
  · simp [g]
  · intro x _ hne; simp [g, hne]
  · intro hn; exact absurd (Finset.mem_univ x₀) hn

/-- Pairwise inclusion probability `∑_{A ∋ x₀, y₀} eqSubWeight n ε A = ε²` for `x₀ ≠ y₀`. -/
theorem sum_eqSubWeight_mem_two (n : Nat) (ε : ℝ) {x₀ y₀ : Assignment n} (hne : x₀ ≠ y₀) :
    (∑ A : Finset (Assignment n), if x₀ ∈ A ∧ y₀ ∈ A then eqSubWeight n ε A else 0) = ε ^ 2 := by
  let g : Assignment n → Bool → ℝ := fun x b =>
    if x = x₀ ∨ x = y₀ then (if b then ε else 0) else (if b then ε else 1 - ε)
  have h1 : (∑ A : Finset (Assignment n), if x₀ ∈ A ∧ y₀ ∈ A then eqSubWeight n ε A else 0) =
      ∑ A : Finset (Assignment n), ∏ x : Assignment n, g x (decide (x ∈ A)) := by
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hxy : x₀ ∈ A ∧ y₀ ∈ A
    · simp only [hxy]
      dsimp only [eqSubWeight]
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx₀ : x = x₀
      · subst hx₀; simp [g, hxy.1]
      · by_cases hy₀ : x = y₀
        · subst hy₀; simp [g, hxy.2]
        · by_cases hx : x ∈ A <;> simp [g, hx₀, hy₀, hx]
    · simp only [hxy]
      symm
      by_cases hx₀ : x₀ ∈ A
      · have hy₀ : y₀ ∉ A := fun h => hxy ⟨hx₀, h⟩
        exact Finset.prod_eq_zero (Finset.mem_univ y₀) (by simp [g, hy₀])
      · exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [g, hx₀])
  rw [h1, sum_eqSubWeight_prod_equiv]
  have hsub : ({x₀, y₀} : Finset (Assignment n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_pair hne]
    simp [g]
    ring
  · intro x _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [g, hnot.1, hnot.2]

/-- **`EQ_n` Smooth Rectangle Upper Bound (`srec1_eqFn_le`):**
For every `n : Nat` and `0 < ε ≤ 1`, `srec1Weight (eqFn n) ε ≤ 1 / ε` and
`logSrec1 (eqFn n) ε ≤ log₂(1 / ε)`. -/
theorem srec1_eqFn_le (n : Nat) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    srec1Weight (eqFn n) ε ≤ 1 / ε ∧ logSrec1 (eqFn n) ε ≤ log2 (1 / ε) := by
  let w : Rect (Assignment n) (Assignment n) → ℝ := fun R =>
    (∑ A : Finset (Assignment n), if (A, A) = R then eqSubWeight n ε A else 0) / ε
  have hw_nn : ∀ R, 0 ≤ w R := fun R =>
    div_nonneg (Finset.sum_nonneg fun A _ => by
      split_ifs <;> [exact eqSubWeight_nonneg n hε0.le hε1 A; exact le_rfl]) hε0.le
  have hw_sum : ∑ R : Rect (Assignment n) (Assignment n), w R = 1 / ε := by
    unfold w
    rw [← Finset.sum_div, Finset.sum_comm]
    have h1 : ∀ A : Finset (Assignment n),
        (∑ R : Rect (Assignment n) (Assignment n),
          if (A, A) = R then eqSubWeight n ε A else 0) = eqSubWeight n ε A := fun A => by
      rw [Finset.sum_eq_single (A, A)]
      · simp
      · intro R _ hne; simp [hne.symm]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    simp_rw [h1, sum_eqSubWeight_eq_one]
  have hw_eval : ∀ xy : Assignment n × Assignment n,
      (∑ R : Rect (Assignment n) (Assignment n), if rectMem R xy then w R else 0) =
        (∑ A : Finset (Assignment n),
          if xy.1 ∈ A ∧ xy.2 ∈ A then eqSubWeight n ε A else 0) / ε := fun xy => by
    unfold w
    have hpull : ∀ R : Rect (Assignment n) (Assignment n),
        (if rectMem R xy then (∑ A : Finset (Assignment n),
          if (A, A) = R then eqSubWeight n ε A else 0) / ε else 0) =
        (∑ A : Finset (Assignment n),
          if rectMem R xy ∧ (A, A) = R then eqSubWeight n ε A else 0) / ε := fun R => by
      by_cases hm : rectMem R xy <;> simp [hm]
    simp_rw [hpull, ← Finset.sum_div]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single (A, A)]
    · by_cases hm : rectMem (A, A) xy
      · simp [rectMem]
      · simp [rectMem]
    · intro R _ hne; simp [hne.symm]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hw_feas : IsSmoothRectFeasible (totalPartialFn (eqFn n)) ε true w :=
    { nonneg := hw_nn
      lower_z0 := fun xy _ hf => by
        have hxy : xy.1 = xy.2 := (eqFn_eq_true_iff xy.1 xy.2).mp hf
        rw [hw_eval xy, hxy]
        have hmem : (∑ A : Finset (Assignment n),
            if xy.2 ∈ A ∧ xy.2 ∈ A then eqSubWeight n ε A else 0) = ε := by
          simpa [and_self] using sum_eqSubWeight_mem_one n ε xy.2
        rw [hmem, div_self hε0.ne']
        linarith
      upper_z0 := fun xy _ hf => by
        have hxy : xy.1 = xy.2 := (eqFn_eq_true_iff xy.1 xy.2).mp hf
        rw [hw_eval xy, hxy]
        have hmem : (∑ A : Finset (Assignment n),
            if xy.2 ∈ A ∧ xy.2 ∈ A then eqSubWeight n ε A else 0) = ε := by
          simpa [and_self] using sum_eqSubWeight_mem_one n ε xy.2
        rw [hmem, div_self hε0.ne']
      upper_other := fun xy _ hne => by
        have hneq : xy.1 ≠ xy.2 := fun h => hne ((eqFn_eq_true_iff xy.1 xy.2).mpr h)
        rw [hw_eval xy, sum_eqSubWeight_mem_two n ε hneq, sq, mul_div_cancel_right₀ _ hε0.ne'] }
  have hw_le : srec1Weight (eqFn n) ε ≤ 1 / ε := by
    rw [← hw_sum]
    exact srec1Weight_le_of_feasible hw_feas
  refine ⟨hw_le, ?_⟩
  unfold logSrec1
  rcases (srec1Weight_nonneg (eqFn n) hε0.le).eq_or_lt with h0 | hgt
  · rw [← h0, log2, Real.log_zero, zero_div]
    exact log2_nonneg (by rw [le_div_iff₀ hε0, one_mul]; exact hε1)
  · exact log2_le_log2 hgt hw_le

/-- **Elementary Cauchy–Schwarz / Frobenius Approximate-Rank Bound for `EQ_n`
(`eqFn_approxRank_elementary_lb`):**
For every `n : Nat`, `0 ≤ ε < 1`, and matrix `A` satisfying `‖I_{2^n} - A‖_∞ ≤ ε`,
`(2 ^ n) (1 - ε)² ≤ ((1 + ε)² + (2 ^ n - 1) ε²) · A.rank`.
In particular, at `ε = 1/3` and `n ≥ 6`, `4 ≤ approxNonnegRank (1 / 3) (commMatrix ℝ (eqFn n))`.
This elementary Frobenius trace estimate stops at `(1 - ε)² / ε² = O(1 / ε²)` (independent of `n`),
explaining why `Ω(n / (ε² log(1/ε)))` requires deeper arguments outside zero-black-box scope. -/
theorem eqFn_approxRank_elementary_lb (n : Nat) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ((2 ^ n : Nat) : ℝ) * (1 - ε) ^ 2 ≤
      ((1 + ε) ^ 2 + (((2 ^ n : Nat) : ℝ) - 1) * ε ^ 2) *
        (approxNonnegRank ε (commMatrix ℝ (eqFn n)) : ℝ) := by
  obtain ⟨A, hnn, herr⟩ := approxNonnegRank_spec (eqFn n) hε0
  let rA : Nat := (Matrix.of (fun x y => A x y)).rank
  have hA_eq : Matrix.of (fun x y => A x y) = A := by ext x y; rfl
  have hr_eq : rA = A.rank := by simp [rA, hA_eq]
  have hrk : rA ≤ approxNonnegRank ε (commMatrix ℝ (eqFn n)) := by
    rw [hr_eq]
    exact PNP.ConicalJuntaAndNonnegRankCore.matrix_rank_le_of_hasNonnegRank hnn
  let N : ℝ := (Fintype.card (Assignment n) : ℝ)
  have hN_eq : N = ((2 ^ n : Nat) : ℝ) := by simp [N, Assignment]
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  have hN_one : 1 ≤ N := by
    rw [hN_eq]
    exact_mod_cast Nat.one_le_two_pow
  obtain ⟨u, v, huv, hu_norm, hv_norm⟩ := rowspace_orthonormal_factorization (fun x y => A x y)
  have htr_lb : N * (1 - ε) ≤ ∑ x : Assignment n, A x x := by
    have hdiag : ∀ x : Assignment n, 1 - ε ≤ A x x := fun x => by
      have hcomm : commMatrix ℝ (eqFn n) x x = 1 := by
        simp [commMatrix, (eqFn_eq_true_iff x x).mpr rfl]
      linarith [(abs_sub_le_iff.mp (herr x x)).2]
    calc N * (1 - ε) = ∑ _x : Assignment n, (1 - ε) := by
            simp [N, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x : Assignment n, A x x := Finset.sum_le_sum fun x _ => hdiag x
  have htr_cs : (∑ x : Assignment n, A x x) ^ 2 ≤
      (∑ x : Assignment n, ‖u x‖ ^ 2) * (∑ x : Assignment n, ‖v x‖ ^ 2) := by
    have h1 : |∑ x : Assignment n, A x x| ≤ ∑ x : Assignment n, ‖u x‖ * ‖v x‖ := by
      calc |∑ x : Assignment n, A x x|
          ≤ ∑ x : Assignment n, |A x x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Assignment n, |inner ℝ (u x) (v x)| := by
            refine Finset.sum_congr rfl fun x _ => by rw [← huv x x]
        _ ≤ ∑ x : Assignment n, ‖u x‖ * ‖v x‖ :=
            Finset.sum_le_sum fun x _ => abs_real_inner_le_norm (u x) (v x)
    have hsq1 : (∑ x : Assignment n, A x x) ^ 2 ≤ (∑ x : Assignment n, ‖u x‖ * ‖v x‖) ^ 2 := by
      rw [← sq_abs (∑ x : Assignment n, A x x)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖u x‖) (fun x => ‖v x‖))
  have hfrob : ∑ x : Assignment n, ∑ y : Assignment n, (A x y) ^ 2 ≤
      N * ((1 + ε) ^ 2 + (N - 1) * ε ^ 2) := by
    have hrow : ∀ x : Assignment n,
        ∑ y : Assignment n, (A x y) ^ 2 ≤ (1 + ε) ^ 2 + (N - 1) * ε ^ 2 := fun x => by
      have hsplit : ∑ y : Assignment n, (A x y) ^ 2 =
          (A x x) ^ 2 + ∑ y ∈ Finset.univ.erase x, (A x y) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun y => (A x y) ^ 2) (Finset.mem_univ x)).symm
      have hdiag : (A x x) ^ 2 ≤ (1 + ε) ^ 2 := by
        have hcomm : commMatrix ℝ (eqFn n) x x = 1 := by
          simp [commMatrix, (eqFn_eq_true_iff x x).mpr rfl]
        have habs : |A x x| ≤ 1 + ε := by
          have := herr x x; rw [hcomm] at this
          calc |A x x| = |(A x x - 1) + 1| := by ring_nf
            _ ≤ |A x x - 1| + |(1 : ℝ)| := abs_add_le _ _
            _ ≤ ε + 1 := by linarith [show |(1 : ℝ)| = 1 from abs_one]
            _ = 1 + ε := add_comm _ _
        rw [← sq_abs (A x x)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hoff : ∑ y ∈ Finset.univ.erase x, (A x y) ^ 2 ≤ (N - 1) * ε ^ 2 := by
        have hpt : ∀ y ∈ Finset.univ.erase x, (A x y) ^ 2 ≤ ε ^ 2 := fun y hy => by
          have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
          have hcomm : commMatrix ℝ (eqFn n) x y = 0 := by
            have hff : eqFn n x y = false := Bool.eq_false_iff.mpr fun ht =>
              hne ((eqFn_eq_true_iff x y).mp ht)
            simp [commMatrix, hff]
          have habs : |A x y| ≤ ε := by simpa [hcomm] using herr x y
          rw [← sq_abs (A x y)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc ∑ y ∈ Finset.univ.erase x, (A x y) ^ 2
            ≤ ∑ _y ∈ Finset.univ.erase x, ε ^ 2 := Finset.sum_le_sum hpt
          _ = ((Finset.univ.erase x).card : ℝ) * ε ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (N - 1) * ε ^ 2 := by
              have hcard : ((Finset.univ.erase x).card : ℝ) = N - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
                  Nat.cast_sub (Fintype.card_pos (α := Assignment n))]
                simp [N]
              rw [hcard]
      linarith
    calc ∑ x : Assignment n, ∑ y : Assignment n, (A x y) ^ 2
        ≤ ∑ _x : Assignment n, ((1 + ε) ^ 2 + (N - 1) * ε ^ 2) :=
          Finset.sum_le_sum fun x _ => hrow x
      _ = N * ((1 + ε) ^ 2 + (N - 1) * ε ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hu_sum : ∑ x : Assignment n, ‖u x‖ ^ 2 = N⁻¹ * ∑ x : Assignment n, ∑ y : Assignment n, (A x y) ^ 2 := by
    have hu' : ∀ x : Assignment n, ‖u x‖ ^ 2 = N⁻¹ * ∑ y : Assignment n, (A x y) ^ 2 := fun x => by
      simpa [N] using hu_norm x
    simp_rw [hu', ← Finset.mul_sum]
  have hv_sum : ∑ x : Assignment n, ‖v x‖ ^ 2 = N * (rA : ℝ) := by
    simpa [N, rA] using hv_norm
  have hprod_eq : (∑ x : Assignment n, ‖u x‖ ^ 2) * (∑ x : Assignment n, ‖v x‖ ^ 2) =
      (∑ x : Assignment n, ∑ y : Assignment n, (A x y) ^ 2) * (rA : ℝ) := by
    rw [hu_sum, hv_sum]
    field_simp [hN_pos.ne']
  have hN_sq : N ^ 2 * (1 - ε) ^ 2 ≤
      N * ((1 + ε) ^ 2 + (N - 1) * ε ^ 2) * (approxNonnegRank ε (commMatrix ℝ (eqFn n)) : ℝ) := by
    have htr_sq : N ^ 2 * (1 - ε) ^ 2 ≤ (∑ x : Assignment n, A x x) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hN_pos.le (sub_nonneg.mpr hε1.le)) htr_lb 2
    have hrhs_nn : 0 ≤ (1 + ε) ^ 2 + (N - 1) * ε ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hN_one) (sq_nonneg _))
    have hA_frob : (∑ x : Assignment n, ∑ y : Assignment n, (A x y) ^ 2) * (rA : ℝ) ≤
        N * ((1 + ε) ^ 2 + (N - 1) * ε ^ 2) * (approxNonnegRank ε (commMatrix ℝ (eqFn n)) : ℝ) :=
      mul_le_mul hfrob (by exact_mod_cast hrk) (Nat.cast_nonneg _)
        (mul_nonneg hN_pos.le hrhs_nn)
    exact htr_sq.trans (htr_cs.trans (hprod_eq ▸ hA_frob))
  rw [← hN_eq]
  have hdiv := div_le_div_of_nonneg_right hN_sq hN_pos.le
  have hL : (N ^ 2 * (1 - ε) ^ 2) / N = N * (1 - ε) ^ 2 := by field_simp [hN_pos.ne']
  have hR : (N * ((1 + ε) ^ 2 + (N - 1) * ε ^ 2) * (approxNonnegRank ε (commMatrix ℝ (eqFn n)) : ℝ)) / N =
      ((1 + ε) ^ 2 + (N - 1) * ε ^ 2) * (approxNonnegRank ε (commMatrix ℝ (eqFn n)) : ℝ) := by
    field_simp [hN_pos.ne']
  rw [hL, hR] at hdiv
  exact hdiv

/-- Concrete specialization at `ε = 1 / 3` and `n ≥ 6`: the elementary Frobenius bound gives
`4 ≤ approxNonnegRank (1 / 3) (commMatrix ℝ (eqFn n))`. -/
theorem eqFn_approxRank_one_third_ge_four {n : Nat} (hn : 6 ≤ n) :
    4 ≤ approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (eqFn n)) := by
  have hlb := eqFn_approxRank_elementary_lb n (ε := 1 / 3) (by norm_num) (by norm_num)
  have h64 : (64 : Nat) ≤ 2 ^ n :=
    (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn)
  have h64R : (64 : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h64
  by_contra hlt
  have hle3 : (approxNonnegRank (1 / 3 : ℝ) (commMatrix ℝ (eqFn n)) : ℝ) ≤ 3 := by
    exact_mod_cast Nat.le_of_lt_succ (by omega)
  nlinarith

end PNP.KMSY14SmoothRectNonnegRankCore
