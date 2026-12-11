/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FJM14TwoStreamInfoLowerBoundsCore

/-!
# FJM '14 Unidirectional Two-Stream Space-Pass Lower Bounds (`RO/WO` & `RO/RW`)

This module proves the randomized `RO/WO` (`Theorem 3`) and `RO/RW` (`Theorem 10`) space-pass
lower bounds for reversing a stream of length `n` in `p` unidirectional passes from Nathanaël
François, Rahul Jain, and Frédéric Magniez, *"Unidirectional Input/Output Streaming Complexity of
Reversal and Sorting"*, *APPROX/RANDOM 2014*, LIPIcs Vol. 28, pp. 654–668
(`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.654`), together with the `Lemma 6` counterexample
and shared block-partition/Fano infrastructure consumed by `PNP.FJM14RwWoSpacePassLBTheorem`.

## Main Results

1. **Section 1 (`RO/WO` `Ω(n / p)` Lower Bound — Repaired `Lemma 6` & `Theorem 3`):**
   - `roWo_preCross_det`, `roWo_postCross_det`: pre-crossing (`i ≥ L_t`) and post-crossing (`i < L_t`)
     raw write determinism through `M^t_start` and `M^t_cross`.
   - `fjm14_lemma6_repaired`: repaired `Lemma 6` splitting `∑_{i ≥ l}` and `∑_{i < l}` cleanly.
   - `fjm14_lemma6_bug_counterexample`: finite witness refuting the published duplicated `1..l` range.
   - `fjm14_theorem3_ro_wo_lb`: `RO/WO` randomized reversal lower bound `2 p s ≥ (2/5) n - 2 p log₂(n + 1)`
     for `ε ≤ 1/10` under `IsWriteOnce`.
2. **Section 2 (`RO/RW` `Ω(n / p²)` Lower Bound — `Theorem 10`):**
   - Block-partition causal decomposition `roRw_block_causal_dep` for arbitrary output expansion `λ ≥ 1`.
   - `fjm14_theorem10_ro_rw_block_bound`: explicit `+2 k log₂ k` block-level bound.
   - `fjm14_theorem10_ro_rw_lb`: unconditional `S_eff = max s ⌈log₂(n + 1)⌉ = Ω(n / p²)` lower bound
     using `Nat.sqrt` without assuming `s ≥ log₂ n`.
-/

set_option autoImplicit false

namespace PNP.FJM14TwoStreamSpacePassLBsTheorem

open scoped BigOperators
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.FJM14TwoStreamInfoLowerBoundsCore

/-! ## Section 1: Repaired `Lemma 6`, `Lemma 6` Counterexample, & `Theorem 3` (`RO/WO` `Ω(n / p)`) -/

/-- Canonical input-and-coin product distribution `Unif({0, 1}^n) × μR`. -/
noncomputable def protoDist (n : ℕ) {Rand : Type} [Fintype Rand] (μR : FinDist Rand) :
    FinDist ((Fin n → Bool) × Rand) :=
  FinDist.prod (FinDist.uniform Finset.univ Finset.univ_nonempty) μR

/-- Pre-crossing raw writes of pass `t` (`Z^t[i]` for `i ≥ L_t`, `none` for `i < L_t`). -/
def preCrossWrites {n p s : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .WO n n n p s Rand) (t : Fin p)
    (ω : (Fin n → Bool) × Rand) : Fin n → Option Bool :=
  fun i => if (crossIdx P ω.1 ω.2 t).val ≤ i.val then passRawWrite P ω.1 ω.2 t i else none

/-- Post-crossing raw writes of pass `t` (`Z^t[i]` for `i < L_t`, `none` for `i ≥ L_t`). -/
def postCrossWrites {n p s : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .WO n n n p s Rand) (t : Fin p)
    (ω : (Fin n → Bool) × Rand) : Fin n → Option Bool :=
  fun i => if i.val < (crossIdx P ω.1 ω.2 t).val then passRawWrite P ω.1 ω.2 t i else none

/-- On an equal-length (`lenX = lenY = n`) stream pass, the unique crossing step is identically `n`. -/
theorem crossStep_eq_n {inMode outMode : AccessMode} {n p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n n n p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) :
    crossStep P x r t = n := by
  have hce := crossStep_exact P x r t
  have hsum := execSteps_head_sum P t r
    ⟨(runPasses P x r t.val (Nat.le_of_lt t.isLt)).1, 0, 0,
     (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.1,
     (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩
    (Nat.zero_le _) (Nat.zero_le _) (crossStep P x r t)
  have h1 : (passTrace P x r t (crossStep P x r t)).hx +
      (passTrace P x r t (crossStep P x r t)).hy =
      min (n + n) (0 + 0 + crossStep P x r t) := hsum.2.2.2.2
  have ha := hce.1
  have hb := hce.2.2.2.1
  omega

/-- **`RO/WO` Pre-Crossing Causal Locality (`roWo_preCross_det`):**
the pre-crossing writes `Z^t[L_t .. n - 1]` are a deterministic function of
`(M^t_start, X[0 .. L_t - 1], L_t, R)` (independent of `X[L_t .. n - 1]`). -/
theorem roWo_preCross_det {n p s : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .WO n n n p s Rand) (t : Fin p) :
    ∃ f : (Fin (2 ^ s) × (Fin n → Option Bool) × Fin (n + 1) × Rand) → (Fin n → Option Bool),
      ∀ ω : (Fin n → Bool) × Rand,
        preCrossWrites P t ω =
          f (startMem P ω.1 ω.2 t, prefixSlice ω.1 (crossIdx P ω.1 ω.2 t),
             crossIdx P ω.1 ω.2 t, ω.2) := by
  have hfac := exists_factor_of_congr (fun _ => True)
    (fun ω => (startMem P ω.1 ω.2 t, prefixSlice ω.1 (crossIdx P ω.1 ω.2 t),
               crossIdx P ω.1 ω.2 t, ω.2))
    (preCrossWrites P t) ?_
  · rcases hfac with ⟨f, hf⟩
    exact ⟨f, fun ω => hf ω trivial⟩
  intro ω₁ ω₂ _ _ heq
  rcases ω₁ with ⟨x₁, r₁⟩
  rcases ω₂ with ⟨x₂, r₂⟩
  have hmem : startMem P x₁ r₁ t = startMem P x₂ r₂ t := congrArg (fun p => p.1) heq
  have hpre : prefixSlice x₁ (crossIdx P x₁ r₁ t) = prefixSlice x₂ (crossIdx P x₂ r₂ t) :=
    congrArg (fun p => p.2.1) heq
  have hL : crossIdx P x₁ r₁ t = crossIdx P x₂ r₂ t := congrArg (fun p => p.2.2.1) heq
  have hr : r₁ = r₂ := congrArg (fun p => p.2.2.2) heq
  subst hr
  have hce₁ := crossStep_exact P x₁ r₁ t
  have hce₂ := crossStep_exact P x₂ r₁ t
  have hτ₁_eq : crossStep P x₁ r₁ t = n := crossStep_eq_n P x₁ r₁ t
  have hτ₂_eq : crossStep P x₂ r₁ t = n := crossStep_eq_n P x₂ r₁ t
  have hro₁ := runPasses_xTape_RO P x₁ r₁ t.val (Nat.le_of_lt t.isLt)
  have hro₂ := runPasses_xTape_RO P x₂ r₁ t.val (Nat.le_of_lt t.isLt)
  let st₁ : PassState n n s :=
    ⟨startMem P x₁ r₁ t, 0, 0, initXTape x₁,
     (runPasses P x₁ r₁ t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩
  let st₂ : PassState n n s :=
    ⟨startMem P x₂ r₁ t, 0, 0, initXTape x₂,
     (runPasses P x₂ r₁ t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩
  have hcongr := execSteps_WO_wCmd_congr P t r₁ n st₁ st₂
    (Nat.zero_le _) (Nat.zero_le _) hmem rfl rfl
    (fun u _ hu => by
      have hux : u.val < (crossIdx P x₁ r₁ t).val := by
        change u.val < (passTrace P x₁ r₁ t (crossStep P x₁ r₁ t)).hx
        simpa [passTrace, startMem, hro₁, hτ₁_eq, st₁] using hu
      have hpt := congrFun hpre u
      simp only [prefixSlice, hux, ← hL, ↓reduceIte] at hpt
      simp only [st₁, st₂, initXTape, u.isLt, ↓reduceDIte]
      exact hpt)
    (fun _ => rfl)
  funext i
  unfold preCrossWrites
  rw [← hL]
  by_cases hi : (crossIdx P x₁ r₁ t).val ≤ i.val
  · simp only [hi, ↓reduceIte]
    have hfin₁ : passRawWrite P x₁ r₁ t i = (execSteps P t r₁ n st₁).wCmd i := by
      unfold passRawWrite passTrace
      rw [show n + n = n + n from rfl, execSteps_add]
      have heq1 : execSteps P t r₁ n
          ⟨(runPasses P x₁ r₁ t.val (Nat.le_of_lt t.isLt)).1, 0, 0,
           (runPasses P x₁ r₁ t.val (Nat.le_of_lt t.isLt)).2.1,
           (runPasses P x₁ r₁ t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩ =
          execSteps P t r₁ n st₁ := by simp [st₁, startMem, hro₁]
      rw [heq1]
      refine execSteps_wCmd_unchanged_outside P t r₁ n (execSteps P t r₁ n st₁)
        (by simpa [st₁, startMem, hro₁, passTrace, hτ₁_eq] using hce₁.2.1)
        (by simpa [st₁, startMem, hro₁, passTrace, hτ₁_eq] using hce₁.2.2.1) i ?_
      intro hy hhy hge _
      have hhy_eq : (execSteps P t r₁ n st₁).hy = n - (crossIdx P x₁ r₁ t).val := by
        have := hce₁.2.2.2.1
        have hst_eq : execSteps P t r₁ n st₁ = passTrace P x₁ r₁ t (crossStep P x₁ r₁ t) := by
          simp [passTrace, startMem, hro₁, hτ₁_eq, st₁]
        rw [hst_eq]; change _ = n - (passTrace P x₁ r₁ t (crossStep P x₁ r₁ t)).hx; omega
      intro heq_cell
      have hv := congrArg Fin.val heq_cell
      rw [yCellOf_lt P.hlenY hhy hhy] at hv
      omega
    have hfin₂ : passRawWrite P x₂ r₁ t i = (execSteps P t r₁ n st₂).wCmd i := by
      unfold passRawWrite passTrace
      rw [show n + n = n + n from rfl, execSteps_add]
      have heq2 : execSteps P t r₁ n
          ⟨(runPasses P x₂ r₁ t.val (Nat.le_of_lt t.isLt)).1, 0, 0,
           (runPasses P x₂ r₁ t.val (Nat.le_of_lt t.isLt)).2.1,
           (runPasses P x₂ r₁ t.val (Nat.le_of_lt t.isLt)).2.2, fun _ => none, fun _ => none⟩ =
          execSteps P t r₁ n st₂ := by simp [st₂, startMem, hro₂]
      rw [heq2]
      refine execSteps_wCmd_unchanged_outside P t r₁ n (execSteps P t r₁ n st₂)
        (by simpa [st₂, startMem, hro₂, passTrace, hτ₂_eq] using hce₂.2.1)
        (by simpa [st₂, startMem, hro₂, passTrace, hτ₂_eq] using hce₂.2.2.1) i ?_
      intro hy hhy hge _
      have hhy_eq : (execSteps P t r₁ n st₂).hy = n - (crossIdx P x₂ r₁ t).val := by
        have := hce₂.2.2.2.1
        have hst_eq : execSteps P t r₁ n st₂ = passTrace P x₂ r₁ t (crossStep P x₂ r₁ t) := by
          simp [passTrace, startMem, hro₂, hτ₂_eq, st₂]
        rw [hst_eq]; change _ = n - (passTrace P x₂ r₁ t (crossStep P x₂ r₁ t)).hx; omega
      intro heq_cell
      have hv := congrArg Fin.val heq_cell
      rw [yCellOf_lt P.hlenY hhy hhy] at hv
      rw [← hL] at hhy_eq
      omega
    rw [hfin₁, hfin₂]
    exact hcongr.2.2.2 i
  · simp [hi]

/-- **`RO/WO` Post-Crossing Causal Locality (`roWo_postCross_det`):**
the post-crossing writes `Z^t[0 .. L_t - 1]` are a deterministic function of
`(M^t_cross, X[L_t .. n - 1], L_t, R)` (independent of `X[0 .. L_t - 1]`). -/
theorem roWo_postCross_det {n p s : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .WO n n n p s Rand) (t : Fin p) :
    ∃ f : (Fin (2 ^ s) × (Fin n → Option Bool) × Fin (n + 1) × Rand) → (Fin n → Option Bool),
      ∀ ω : (Fin n → Bool) × Rand,
        postCrossWrites P t ω =
          f (crossMem P ω.1 ω.2 t, suffixSlice ω.1 (crossIdx P ω.1 ω.2 t),
             crossIdx P ω.1 ω.2 t, ω.2) := by
  have hfac := exists_factor_of_congr (fun _ => True)
    (fun ω => (crossMem P ω.1 ω.2 t, suffixSlice ω.1 (crossIdx P ω.1 ω.2 t),
               crossIdx P ω.1 ω.2 t, ω.2))
    (postCrossWrites P t) ?_
  · rcases hfac with ⟨f, hf⟩
    exact ⟨f, fun ω => hf ω trivial⟩
  intro ω₁ ω₂ _ _ heq
  rcases ω₁ with ⟨x₁, r₁⟩
  rcases ω₂ with ⟨x₂, r₂⟩
  have hmem : crossMem P x₁ r₁ t = crossMem P x₂ r₂ t := congrArg (fun p => p.1) heq
  have hsuf : suffixSlice x₁ (crossIdx P x₁ r₁ t) = suffixSlice x₂ (crossIdx P x₂ r₂ t) :=
    congrArg (fun p => p.2.1) heq
  have hL : crossIdx P x₁ r₁ t = crossIdx P x₂ r₂ t := congrArg (fun p => p.2.2.1) heq
  have hr : r₁ = r₂ := congrArg (fun p => p.2.2.2) heq
  subst hr
  have hce₁ := crossStep_exact P x₁ r₁ t
  have hce₂ := crossStep_exact P x₂ r₁ t
  have hro₁ := runPasses_xTape_RO P x₁ r₁ t.val (Nat.le_of_lt t.isLt)
  have hro₂ := runPasses_xTape_RO P x₂ r₁ t.val (Nat.le_of_lt t.isLt)
  have hτ₁_eq : crossStep P x₁ r₁ t = n := crossStep_eq_n P x₁ r₁ t
  have hτ₂_eq : crossStep P x₂ r₁ t = n := crossStep_eq_n P x₂ r₁ t
  -- Compare post-crossing states starting at step n with wCmd reset to none on [0, L_t)!
  -- Even better: before step n, Y only visited hy < n - L_t, i.e., cells >= L_t,
  -- so on [0, L_t), BOTH (passTrace ... n).wCmd are ALREADY none!
  let mid₁ := passTrace P x₁ r₁ t n
  let mid₂ := passTrace P x₂ r₁ t n
  let mid₁' : PassState n n s := ⟨mid₁.mem, mid₁.hx, mid₁.hy, mid₁.xTape, mid₁.yTape,
    mid₁.zWrites, fun i => if i.val < (crossIdx P x₁ r₁ t).val then none else mid₁.wCmd i⟩
  have hmid₁_w : ∀ i : Fin n, i.val < (crossIdx P x₁ r₁ t).val → mid₁.wCmd i = none := by
    intro i hi
    unfold mid₁ passTrace
    refine execSteps_wCmd_unchanged_outside P t r₁ n _ (Nat.zero_le _) (Nat.zero_le _) i ?_
    intro hy hhy _ hlt heq_cell
    have hhy_eq : (passTrace P x₁ r₁ t n).hy = n - (crossIdx P x₁ r₁ t).val := by
      have := hce₁.2.2.2.1; rw [hτ₁_eq] at this
      change (passTrace P x₁ r₁ t n).hx + (passTrace P x₁ r₁ t n).hy = n at this
      have : (crossIdx P x₁ r₁ t).val = (passTrace P x₁ r₁ t n).hx := by
        simp [crossIdx, hτ₁_eq]
      omega
    have hv := congrArg Fin.val heq_cell
    rw [yCellOf_lt P.hlenY hhy hhy] at hv
    change hy < (passTrace P x₁ r₁ t n).hy at hlt
    omega
  have hmid₂_w : ∀ i : Fin n, i.val < (crossIdx P x₂ r₁ t).val → mid₂.wCmd i = none := by
    intro i hi
    unfold mid₂ passTrace
    refine execSteps_wCmd_unchanged_outside P t r₁ n _ (Nat.zero_le _) (Nat.zero_le _) i ?_
    intro hy hhy _ hlt heq_cell
    have hhy_eq : (passTrace P x₂ r₁ t n).hy = n - (crossIdx P x₂ r₁ t).val := by
      have := hce₂.2.2.2.1; rw [hτ₂_eq] at this
      change (passTrace P x₂ r₁ t n).hx + (passTrace P x₂ r₁ t n).hy = n at this
      have : (crossIdx P x₂ r₁ t).val = (passTrace P x₂ r₁ t n).hx := by
        simp [crossIdx, hτ₂_eq]
      omega
    have hv := congrArg Fin.val heq_cell
    rw [yCellOf_lt P.hlenY hhy hhy] at hv
    change hy < (passTrace P x₂ r₁ t n).hy at hlt
    omega
  -- Run execSteps_WO_wCmd_congr from reset-wCmd versions of mid₁, mid₂ (since wCmd doesn't feed back!)
  let st₁ : PassState n n s :=
    ⟨mid₁.mem, mid₁.hx, mid₁.hy, mid₁.xTape, mid₁.yTape, mid₁.zWrites, fun _ => none⟩
  let st₂ : PassState n n s :=
    ⟨mid₂.mem, mid₂.hx, mid₂.hy, mid₂.xTape, mid₂.yTape, mid₂.zWrites, fun _ => none⟩
  have hhx_eq : mid₁.hx = mid₂.hx := by
    have h1 : (crossIdx P x₁ r₁ t).val = mid₁.hx := by simp [crossIdx, mid₁, hτ₁_eq]
    have h2 : (crossIdx P x₂ r₁ t).val = mid₂.hx := by simp [crossIdx, mid₂, hτ₂_eq]
    rw [← h1, ← h2, hL]
  have hhy_eq : mid₁.hy = mid₂.hy := by
    have h1 := hce₁.2.2.2.1; rw [hτ₁_eq] at h1
    have h2 := hce₂.2.2.2.1; rw [hτ₂_eq] at h2
    change mid₁.hx + mid₁.hy = n at h1
    change mid₂.hx + mid₂.hy = n at h2
    omega
  have hmem_eq : mid₁.mem = mid₂.mem := by
    simpa [crossMem, mid₁, mid₂, hτ₁_eq, hτ₂_eq] using hmem
  have hmid₁_x : mid₁.xTape = initXTape x₁ := by
    unfold mid₁ passTrace; rw [execSteps_xTape_RO, hro₁]
  have hmid₂_x : mid₂.xTape = initXTape x₂ := by
    unfold mid₂ passTrace; rw [execSteps_xTape_RO, hro₂]
  -- Helper: wCmd on cells visited only in [st.hy, end) doesn't depend on initial wCmd on other cells
  have hw_init_irrel : ∀ (k : ℕ) (a b : PassState n n s) (i : Fin n),
      a.hx ≤ n → a.hy ≤ n →
      a.mem = b.mem → a.hx = b.hx → a.hy = b.hy → a.xTape = b.xTape → a.wCmd i = b.wCmd i →
      (execSteps P t r₁ k a).wCmd i = (execSteps P t r₁ k b).wCmd i := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ _ _ h; exact h
    | succ k ih =>
        intro a b i hxa hya hm hx hy hxt hwi
        have hma := microStep_heads P t r₁ a hxa hya
        have hloc := execSteps_local_congr P t r₁ (fun _ => False) 1 a b hxa hya hm hx hy
          (fun u _ _ => congrFun hxt u) (fun h => absurd rfl h) (fun _ hf => False.elim hf)
        dsimp only [execSteps] at hloc ⊢
        have hxt' : (microStep P t r₁ a).xTape = (microStep P t r₁ b).xTape := by
          rw [microStep_xTape_RO, microStep_xTape_RO, hxt]
        have hwi' : (microStep P t r₁ a).wCmd i = (microStep P t r₁ b).wCmd i := by
          have hsy : ∀ (hYa : a.hy < n) (hYb : b.hy < n),
              (stepY P t r₁ a hYa).wCmd i = (stepY P t r₁ b hYb).wCmd i := fun hYa hYb => by
            have hpos : yCellOf n n P.hlenY a.hy hYa = yCellOf n n P.hlenY b.hy hYb := by congr 1
            have h1 : ∀ (st : PassState n n s) (hY : st.hy < n),
                (stepY P t r₁ st hY).wCmd =
                  tapeSet st.wCmd (yCellOf n n P.hlenY st.hy hY) (P.transY_WO t st.mem r₁).2 := by
              intro st hY; unfold stepY; simp only [↓reduceIte]
              cases st.yTape (yCellOf n n P.hlenY st.hy hY) <;>
                cases (P.transY_WO t st.mem r₁).2 <;> rfl
            rw [h1 a hYa, h1 b hYb, hpos, hm]
            unfold tapeSet; split_ifs <;> [rfl; exact hwi]
          unfold microStep
          by_cases hXa : a.hx < n
          · have hXb : b.hx < n := hx ▸ hXa
            by_cases hYa : a.hy < n
            · have hYb : b.hy < n := hy ▸ hYa
              by_cases hdec : P.decideMove t a.mem r₁
              · have hdecb : P.decideMove t b.mem r₁ = true := hm ▸ hdec
                simp [hXa, hXb, hYa, hYb, hdec, hdecb, stepX, hwi]
              · have hdecb : ¬ (P.decideMove t b.mem r₁ = true) := hm ▸ hdec
                simp only [hXa, hXb, hYa, hYb, hdec, hdecb, ↓reduceDIte, ↓reduceIte,
                  Bool.false_eq_true]
                exact hsy hYa hYb
            · have hYb : ¬ (b.hy < n) := hy ▸ hYa
              simp [hXa, hXb, hYa, hYb, stepX, hwi]
          · have hXb : ¬ (b.hx < n) := hx ▸ hXa
            by_cases hYa : a.hy < n
            · have hYb : b.hy < n := hy ▸ hYa
              simp only [hXa, hXb, hYa, hYb, ↓reduceDIte]
              exact hsy hYa hYb
            · have hYb : ¬ (b.hy < n) := hy ▸ hYa
              simp [hXa, hXb, hYa, hYb, hwi]
        exact ih (microStep P t r₁ a) (microStep P t r₁ b) i hma.1 hma.2.1
          hloc.1 hloc.2.1 hloc.2.2.1 hxt' hwi'
  have hcongr := execSteps_WO_wCmd_congr P t r₁ n st₁ st₂
    (by simpa [st₁, mid₁, hτ₁_eq] using hce₁.2.1)
    (by simpa [st₁, mid₁, hτ₁_eq] using hce₁.2.2.1)
    hmem_eq hhx_eq hhy_eq
    (fun u hu1 _ => by
      have hge : (crossIdx P x₁ r₁ t).val ≤ u.val := by
        simpa [st₁, crossIdx, mid₁, hτ₁_eq] using hu1
      have hpt := congrFun hsuf u
      simp only [suffixSlice, hge, ← hL, ↓reduceIte] at hpt
      simp only [st₁, st₂, hmid₁_x, hmid₂_x, initXTape, u.isLt, ↓reduceDIte]
      exact hpt)
    (fun _ => rfl)
  funext i
  unfold postCrossWrites
  rw [← hL]
  by_cases hi : i.val < (crossIdx P x₁ r₁ t).val
  · simp only [hi, ↓reduceIte]
    have hfin₁ : passRawWrite P x₁ r₁ t i = (execSteps P t r₁ n st₁).wCmd i := by
      unfold passRawWrite passTrace
      rw [execSteps_add]
      exact hw_init_irrel n mid₁ st₁ i
        (by simpa [mid₁, hτ₁_eq] using hce₁.2.1)
        (by simpa [mid₁, hτ₁_eq] using hce₁.2.2.1)
        rfl rfl rfl rfl (hmid₁_w i hi)
    have hfin₂ : passRawWrite P x₂ r₁ t i = (execSteps P t r₁ n st₂).wCmd i := by
      unfold passRawWrite passTrace
      rw [execSteps_add]
      exact hw_init_irrel n mid₂ st₂ i
        (by simpa [mid₂, hτ₂_eq] using hce₂.2.1)
        (by simpa [mid₂, hτ₂_eq] using hce₂.2.2.1)
        rfl rfl rfl rfl (hmid₂_w i (hL ▸ hi))
    rw [hfin₁, hfin₂]
    exact hcongr.2.2.2 i
  · simp [hi]

/-- **Repaired FJM '14 `Lemma 6` (`fjm14_lemma6_repaired`, `[FJM14-E1]`):**
bottlenecking pre-crossing writes `i ≥ L_t` through `M^t_start` and post-crossing writes
`i < L_t` through `M^t_cross` yields (with exact constant `2 * log₂(n + 1)`):
`2 * s ≥ n - ∑ i : Fin n, H[X[i] | W^t[i], L_t, R] - 2 * log₂(n + 1)`. -/
theorem fjm14_lemma6_repaired {n p s : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .WO n n n p s Rand) (μR : FinDist Rand) (t : Fin p) :
    (n : ℝ) - (∑ i : Fin n, condEntropy (protoDist n μR)
        (fun ω => ω.1 i)
        (fun ω => (passRawWrite P ω.1 ω.2 t i, (crossIdx P ω.1 ω.2 t, ω.2)))) -
      2 * log2 ((n + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
  set μ := protoDist n μR
  let X : ((Fin n → Bool) × Rand) → Fin n → Bool := Prod.fst
  let R : ((Fin n → Bool) × Rand) → Rand := Prod.snd
  let L : ((Fin n → Bool) × Rand) → Fin (n + 1) := fun ω => crossIdx P ω.1 ω.2 t
  let Ms : ((Fin n → Bool) × Rand) → Fin (2 ^ s) := fun ω => startMem P ω.1 ω.2 t
  let Mc : ((Fin n → Bool) × Rand) → Fin (2 ^ s) := fun ω => crossMem P ω.1 ω.2 t
  let Pre : ((Fin n → Bool) × Rand) → Fin n → Option Bool := fun ω => prefixSlice ω.1 (L ω)
  let Suf : ((Fin n → Bool) × Rand) → Fin n → Option Bool := fun ω => suffixSlice ω.1 (L ω)
  have hX_unif : μ.map X = FinDist.uniform Finset.univ Finset.univ_nonempty :=
    FinDist.map_fst_prod _ _
  have hX_indep : IsIndep μ X R := FinDist.prod_isIndep _ _
  have h4 := fact4_uniform_split_cond μ X R L hX_unif hX_indep
  -- Memory cardinality bounds: H[Ms] ≤ s and H[Mc] ≤ s
  have hMs_le : entropy μ Ms ≤ (s : ℝ) := by
    have h := entropy_le_log2_fintype_card μ Ms
    simp only [Fintype.card_fin] at h
    push_cast at h
    rwa [log2_pow, log2_two, mul_one] at h
  have hMc_le : entropy μ Mc ≤ (s : ℝ) := by
    have h := entropy_le_log2_fintype_card μ Mc
    simp only [Fintype.card_fin] at h
    push_cast at h
    rwa [log2_pow, log2_two, mul_one] at h
  have hL_le : entropy μ L ≤ log2 ((n + 1 : ℕ) : ℝ) := by
    simpa [Fintype.card_fin] using entropy_le_log2_fintype_card μ L
  -- Mutual information bounds:
  --   s ≥ I[Pre : Mc | (Suf, (L, R))] = H[Pre | Suf, L, R] - H[Pre | Mc, Suf, L, R]
  --   s ≥ I[Suf : Ms | (Pre, (L, R))] = H[Suf | Pre, L, R] - H[Suf | Ms, Pre, L, R]
  have hs1 : condEntropy μ Pre (fun ω => (Suf ω, (L ω, R ω))) -
      condEntropy μ Pre (fun ω => (Mc ω, (Suf ω, (L ω, R ω)))) ≤ (s : ℝ) :=
    le_trans (condMutualInfo_le_entropy_right μ Pre Mc (fun ω => (Suf ω, (L ω, R ω)))) hMc_le
  have hs2 : condEntropy μ Suf (fun ω => (Pre ω, (L ω, R ω))) -
      condEntropy μ Suf (fun ω => (Ms ω, (Pre ω, (L ω, R ω)))) ≤ (s : ℝ) :=
    le_trans (condMutualInfo_le_entropy_right μ Suf Ms (fun ω => (Pre ω, (L ω, R ω)))) hMs_le
  -- Data processing via roWo_postCross_det and roWo_preCross_det:
  obtain ⟨fPost, hfPost⟩ := roWo_postCross_det P t
  obtain ⟨fPre, hfPre⟩ := roWo_preCross_det P t
  have hdp_post : condEntropy μ Pre (fun ω => (Mc ω, (Suf ω, (L ω, R ω)))) ≤
      condEntropy μ Pre (fun ω => (postCrossWrites P t ω, (L ω, R ω))) :=
    condEntropy_le_of_det μ Pre _ _
      ⟨fun p => (fPost (p.1, p.2.1, p.2.2.1, p.2.2.2), (p.2.2.1, p.2.2.2)),
       fun ω _ => Prod.ext (hfPost ω) rfl⟩
  have hdp_pre : condEntropy μ Suf (fun ω => (Ms ω, (Pre ω, (L ω, R ω)))) ≤
      condEntropy μ Suf (fun ω => (preCrossWrites P t ω, (L ω, R ω))) :=
    condEntropy_le_of_det μ Suf _ _
      ⟨fun p => (fPre (p.1, p.2.1, p.2.2.1, p.2.2.2), (p.2.2.1, p.2.2.2)),
       fun ω _ => Prod.ext (hfPre ω) rfl⟩
  -- Subadditivity on each fiber (L = l, R = r):
  --   H[Pre | postCrossWrites, L, R] + H[Suf | preCrossWrites, L, R]
  --   ≤ ∑_{l, r} P(l, r) * (∑_{i < l} H[X_i | W_i, l, r] + ∑_{i ≥ l} H[X_i | W_i, l, r])
  --   = ∑_i H[X_i | W_i, L, R]!
  have hpost_sum : condEntropy μ Pre (fun ω => (postCrossWrites P t ω, (L ω, R ω))) ≤
      ∑ l : Fin (n + 1),
        if hl : 0 < (μ.map L).prob l then
          (μ.map L).prob l *
            ∑ i : Fin n, if i.val < l.val then
              condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (passRawWrite P ω.1 ω.2 t i, ω.2))
            else 0
        else 0 := by
    have hpart : condEntropy μ Pre (fun ω => (postCrossWrites P t ω, (L ω, R ω))) =
        ∑ l : Fin (n + 1),
          if hl : 0 < (μ.map L).prob l then
            (μ.map L).prob l *
              condEntropy (μ.condOn L l hl) Pre (fun ω => (postCrossWrites P t ω, R ω))
          else 0 := by
      let e : (Fin n → Option Bool) × Fin (n + 1) × Rand ≃
          Fin (n + 1) × (Fin n → Option Bool) × Rand :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun q => (q.2.1, (q.1, q.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq : condEntropy μ Pre (fun ω => (postCrossWrites P t ω, (L ω, R ω))) =
          condEntropy μ Pre (fun ω => (L ω, (postCrossWrites P t ω, R ω))) := by
        have hfun : (fun ω => (L ω, (postCrossWrites P t ω, R ω))) =
            e ∘ fun ω => (postCrossWrites P t ω, (L ω, R ω)) := rfl
        rw [hfun, condEntropy_comp_equiv_right]
      rw [heq]
      exact condEntropy_pair_partition_eq μ Pre L (fun ω => (postCrossWrites P t ω, R ω))
    rw [hpart]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs with hl
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hl)
      have hsub := condEntropy_pi_le_sum n (μ.condOn L l hl) Pre
        (fun ω => (postCrossWrites P t ω, R ω))
      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
      by_cases hi : i.val < l.val
      · simp only [hi, ↓reduceIte]
        have hdet1 : condEntropy (μ.condOn L l hl) (fun ω => Pre ω i)
            (fun ω => (postCrossWrites P t ω, R ω)) ≤
            condEntropy (μ.condOn L l hl) (fun ω => Pre ω i)
              (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) :=
          condEntropy_le_of_det (μ.condOn L l hl) _ _ _
            ⟨fun p => (p.1 i, p.2), fun ω hω => by
              simp only [FinDist.condOn] at hω
              split_ifs at hω with hLω
              · dsimp only [L] at hLω; simp [postCrossWrites, hLω, hi]
              · exact absurd hω (lt_irrefl _)⟩
        refine le_trans hdet1 (le_of_eq ?_)
        -- On L = l with i < l, Pre ω i = some (ω.1 i)
        have hce_eq : condEntropy (μ.condOn L l hl) (fun ω => Pre ω i)
            (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) =
            condEntropy (μ.condOn L l hl) (fun ω => some (ω.1 i))
              (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) := by
          have h1 : ∀ ω, 0 < (μ.condOn L l hl).prob ω → Pre ω i = some (ω.1 i) := by
            intro ω hω
            simp only [FinDist.condOn] at hω
            split_ifs at hω with hLω
            · simp [Pre, prefixSlice, hLω, hi]
            · exact absurd hω (lt_irrefl _)
          have hmap1 : (μ.condOn L l hl).map
              (fun ω => (Pre ω i, (passRawWrite P ω.1 ω.2 t i, R ω))) =
              (μ.condOn L l hl).map
              (fun ω => (some (ω.1 i), (passRawWrite P ω.1 ω.2 t i, R ω))) := by
            ext p; simp only [FinDist.map]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hω : 0 < (μ.condOn L l hl).prob ω
            · simp [h1 ω hω]
            · have hz : (μ.condOn L l hl).prob ω = 0 :=
                le_antisymm (not_lt.mp hω) ((μ.condOn L l hl).nonneg ω)
              simp [hz]
          rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
          unfold entropy; rw [hmap1]
        rw [hce_eq]
        -- Entropy of `some ∘ f` equals entropy of `f`
        have hsome_eq : condEntropy (μ.condOn L l hl) (fun ω => some (ω.1 i))
            (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) =
            condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
              (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) := by
          have hle1 : condEntropy (μ.condOn L l hl) (fun ω => some (ω.1 i))
              (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) ≤
              condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) := by
            have hch := condEntropy_pair_eq_add (μ.condOn L l hl) (fun ω => some (ω.1 i))
              (fun ω => ω.1 i) (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω))
            have hz : condEntropy (μ.condOn L l hl) (fun ω => some (ω.1 i))
                (fun ω => (ω.1 i, (passRawWrite P ω.1 ω.2 t i, R ω))) = 0 :=
              condEntropy_eq_zero_of_det _ _ _ ⟨fun p => some p.1, fun _ _ => rfl⟩
            have hch2 := condEntropy_pair_eq_add (μ.condOn L l hl) (fun ω => ω.1 i)
              (fun ω => some (ω.1 i)) (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω))
            have hcomm : condEntropy (μ.condOn L l hl) (fun ω => (some (ω.1 i), ω.1 i))
                (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) =
                condEntropy (μ.condOn L l hl) (fun ω => (ω.1 i, some (ω.1 i)))
                  (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) := by
              have hfun : (fun ω : (Fin n → Bool) × Rand => (ω.1 i, some (ω.1 i))) =
                  Equiv.prodComm _ _ ∘ fun ω => (some (ω.1 i), ω.1 i) := rfl
              rw [hfun, condEntropy_comp_equiv_left]
            linarith [condEntropy_nonneg (μ.condOn L l hl) (fun ω => ω.1 i)
              (fun ω => (some (ω.1 i), (passRawWrite P ω.1 ω.2 t i, R ω)))]
          have hle2 : condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
              (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) ≤
              condEntropy (μ.condOn L l hl) (fun ω => some (ω.1 i))
                (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) := by
            have hch := condEntropy_pair_eq_add (μ.condOn L l hl) (fun ω => ω.1 i)
              (fun ω => some (ω.1 i)) (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω))
            have hz : condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (some (ω.1 i), (passRawWrite P ω.1 ω.2 t i, R ω))) = 0 :=
              condEntropy_eq_zero_of_det _ _ _ ⟨fun p => p.1.getD false, fun _ _ => rfl⟩
            have hch2 := condEntropy_pair_eq_add (μ.condOn L l hl) (fun ω => some (ω.1 i))
              (fun ω => ω.1 i) (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω))
            have hcomm : condEntropy (μ.condOn L l hl) (fun ω => (some (ω.1 i), ω.1 i))
                (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) =
                condEntropy (μ.condOn L l hl) (fun ω => (ω.1 i, some (ω.1 i)))
                  (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) := by
              have hfun : (fun ω : (Fin n → Bool) × Rand => (ω.1 i, some (ω.1 i))) =
                  Equiv.prodComm _ _ ∘ fun ω => (some (ω.1 i), ω.1 i) := rfl
              rw [hfun, condEntropy_comp_equiv_left]
            linarith [condEntropy_nonneg (μ.condOn L l hl) (fun ω => some (ω.1 i))
              (fun ω => (ω.1 i, (passRawWrite P ω.1 ω.2 t i, R ω)))]
          linarith
        exact hsome_eq
      · simp only [hi, ↓reduceIte]
        have hz : condEntropy (μ.condOn L l hl) (fun ω => Pre ω i)
            (fun ω => (postCrossWrites P t ω, R ω)) = 0 :=
          condEntropy_eq_zero_of_det _ _ _ ⟨fun _ => none, fun ω hω => by
            simp only [FinDist.condOn] at hω
            split_ifs at hω with hLω
            · simp [Pre, prefixSlice, hLω, hi]
            · exact absurd hω (lt_irrefl _)⟩
        linarith
    · exact le_rfl
  have hpre_sum : condEntropy μ Suf (fun ω => (preCrossWrites P t ω, (L ω, R ω))) ≤
      ∑ l : Fin (n + 1),
        if hl : 0 < (μ.map L).prob l then
          (μ.map L).prob l *
            ∑ i : Fin n, if l.val ≤ i.val then
              condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (passRawWrite P ω.1 ω.2 t i, ω.2))
            else 0
        else 0 := by
    have hpart : condEntropy μ Suf (fun ω => (preCrossWrites P t ω, (L ω, R ω))) =
        ∑ l : Fin (n + 1),
          if hl : 0 < (μ.map L).prob l then
            (μ.map L).prob l *
              condEntropy (μ.condOn L l hl) Suf (fun ω => (preCrossWrites P t ω, R ω))
          else 0 := by
      let e : (Fin n → Option Bool) × Fin (n + 1) × Rand ≃
          Fin (n + 1) × (Fin n → Option Bool) × Rand :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun q => (q.2.1, (q.1, q.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq : condEntropy μ Suf (fun ω => (preCrossWrites P t ω, (L ω, R ω))) =
          condEntropy μ Suf (fun ω => (L ω, (preCrossWrites P t ω, R ω))) := by
        have hfun : (fun ω => (L ω, (preCrossWrites P t ω, R ω))) =
            e ∘ fun ω => (preCrossWrites P t ω, (L ω, R ω)) := rfl
        rw [hfun, condEntropy_comp_equiv_right]
      rw [heq]
      exact condEntropy_pair_partition_eq μ Suf L (fun ω => (preCrossWrites P t ω, R ω))
    rw [hpart]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs with hl
    · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hl)
      have hsub := condEntropy_pi_le_sum n (μ.condOn L l hl) Suf
        (fun ω => (preCrossWrites P t ω, R ω))
      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
      by_cases hi : l.val ≤ i.val
      · simp only [hi, ↓reduceIte]
        have hdet1 : condEntropy (μ.condOn L l hl) (fun ω => Suf ω i)
            (fun ω => (preCrossWrites P t ω, R ω)) ≤
            condEntropy (μ.condOn L l hl) (fun ω => Suf ω i)
              (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) :=
          condEntropy_le_of_det (μ.condOn L l hl) _ _ _
            ⟨fun p => (p.1 i, p.2), fun ω hω => by
              simp only [FinDist.condOn] at hω
              split_ifs at hω with hLω
              · dsimp only [L] at hLω; simp [preCrossWrites, hLω, hi]
              · exact absurd hω (lt_irrefl _)⟩
        refine le_trans hdet1 (le_of_eq ?_)
        have hce_eq : condEntropy (μ.condOn L l hl) (fun ω => Suf ω i)
            (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) =
            condEntropy (μ.condOn L l hl) (fun ω => some (ω.1 i))
              (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) := by
          have h1 : ∀ ω, 0 < (μ.condOn L l hl).prob ω → Suf ω i = some (ω.1 i) := by
            intro ω hω
            simp only [FinDist.condOn] at hω
            split_ifs at hω with hLω
            · simp [Suf, suffixSlice, hLω, hi]
            · exact absurd hω (lt_irrefl _)
          have hmap1 : (μ.condOn L l hl).map
              (fun ω => (Suf ω i, (passRawWrite P ω.1 ω.2 t i, R ω))) =
              (μ.condOn L l hl).map
              (fun ω => (some (ω.1 i), (passRawWrite P ω.1 ω.2 t i, R ω))) := by
            ext p; simp only [FinDist.map]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hω : 0 < (μ.condOn L l hl).prob ω
            · simp [h1 ω hω]
            · have hz : (μ.condOn L l hl).prob ω = 0 :=
                le_antisymm (not_lt.mp hω) ((μ.condOn L l hl).nonneg ω)
              simp [hz]
          rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]
          unfold entropy; rw [hmap1]
        rw [hce_eq]
        have hch1 := condEntropy_pair_eq_add (μ.condOn L l hl) (fun ω => some (ω.1 i))
          (fun ω => ω.1 i) (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω))
        have hz1 : condEntropy (μ.condOn L l hl) (fun ω => some (ω.1 i))
            (fun ω => (ω.1 i, (passRawWrite P ω.1 ω.2 t i, R ω))) = 0 :=
          condEntropy_eq_zero_of_det _ _ _ ⟨fun p => some p.1, fun _ _ => rfl⟩
        have hch2 := condEntropy_pair_eq_add (μ.condOn L l hl) (fun ω => ω.1 i)
          (fun ω => some (ω.1 i)) (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω))
        have hz2 : condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
            (fun ω => (some (ω.1 i), (passRawWrite P ω.1 ω.2 t i, R ω))) = 0 :=
          condEntropy_eq_zero_of_det _ _ _ ⟨fun p => p.1.getD false, fun _ _ => rfl⟩
        have hcomm : condEntropy (μ.condOn L l hl) (fun ω => (some (ω.1 i), ω.1 i))
            (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) =
            condEntropy (μ.condOn L l hl) (fun ω => (ω.1 i, some (ω.1 i)))
              (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω)) := by
          have hfun : (fun ω : (Fin n → Bool) × Rand => (ω.1 i, some (ω.1 i))) =
              Equiv.prodComm _ _ ∘ fun ω => (some (ω.1 i), ω.1 i) := rfl
          rw [hfun, condEntropy_comp_equiv_left]
        linarith
      · simp only [hi, ↓reduceIte]
        have hz : condEntropy (μ.condOn L l hl) (fun ω => Suf ω i)
            (fun ω => (preCrossWrites P t ω, R ω)) = 0 :=
          condEntropy_eq_zero_of_det _ _ _ ⟨fun _ => none, fun ω hω => by
            simp only [FinDist.condOn] at hω
            split_ifs at hω with hLω
            · simp [Suf, suffixSlice, hLω, hi]
            · exact absurd hω (lt_irrefl _)⟩
        linarith
    · exact le_rfl
  -- Combine the two complementary ranges (i < l and l ≤ i) across l!
  have hcomb :
      (∑ l : Fin (n + 1),
        if hl : 0 < (μ.map L).prob l then
          (μ.map L).prob l *
            ∑ i : Fin n, if i.val < l.val then
              condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (passRawWrite P ω.1 ω.2 t i, ω.2))
            else 0
        else 0) +
      (∑ l : Fin (n + 1),
        if hl : 0 < (μ.map L).prob l then
          (μ.map L).prob l *
            ∑ i : Fin n, if l.val ≤ i.val then
              condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (passRawWrite P ω.1 ω.2 t i, ω.2))
            else 0
        else 0) =
      ∑ i : Fin n, condEntropy μ (fun ω => ω.1 i)
        (fun ω => (passRawWrite P ω.1 ω.2 t i, (L ω, R ω))) := by
    rw [← Finset.sum_add_distrib]
    have hmerge : ∀ l : Fin (n + 1),
        (if hl : 0 < (μ.map L).prob l then
          (μ.map L).prob l *
            ∑ i : Fin n, if i.val < l.val then
              condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (passRawWrite P ω.1 ω.2 t i, ω.2))
            else 0
        else 0) +
        (if hl : 0 < (μ.map L).prob l then
          (μ.map L).prob l *
            ∑ i : Fin n, if l.val ≤ i.val then
              condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (passRawWrite P ω.1 ω.2 t i, ω.2))
            else 0
        else 0) =
        ∑ i : Fin n,
          if hl : 0 < (μ.map L).prob l then
            (μ.map L).prob l *
              condEntropy (μ.condOn L l hl) (fun ω => ω.1 i)
                (fun ω => (passRawWrite P ω.1 ω.2 t i, ω.2))
          else 0 := fun l => by
      split_ifs with hl
      · rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < l.val
        · have hnot : ¬ (l.val ≤ i.val) := by omega
          simp [hi, hnot]
        · have hge : l.val ≤ i.val := by omega
          simp [hi, hge]
      · simp
    simp_rw [hmerge]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    let e : Option Bool × Fin (n + 1) × Rand ≃ Fin (n + 1) × Option Bool × Rand :=
      { toFun := fun p => (p.2.1, (p.1, p.2.2))
        invFun := fun q => (q.2.1, (q.1, q.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heq : condEntropy μ (fun ω => ω.1 i)
        (fun ω => (passRawWrite P ω.1 ω.2 t i, (L ω, R ω))) =
        condEntropy μ (fun ω => ω.1 i)
          (fun ω => (L ω, (passRawWrite P ω.1 ω.2 t i, R ω))) := by
      have hfun : (fun ω : (Fin n → Bool) × Rand => (L ω, (passRawWrite P ω.1 ω.2 t i, R ω))) =
          e ∘ fun ω => (passRawWrite P ω.1 ω.2 t i, (L ω, R ω)) := rfl
      rw [hfun, condEntropy_comp_equiv_right]
    rw [heq]
    exact (condEntropy_pair_partition_eq μ (fun ω => ω.1 i) L
      (fun ω => (passRawWrite P ω.1 ω.2 t i, R ω))).symm
  linarith [h4.2.2.1, h4.2.2.2]

/-- **`[FJM14-E1]` Published `Lemma 6` Bug Counterexample (`fjm14_lemma6_bug_counterexample`):**
the paper's `L398` asserts `H[X[L+1..n] | M_{start}, X[1..L], L] ≤ E_{l~L}[∑_{i=1}^l H[X_i | Z_i, L=l]]`
(summing `1..l` twice instead of `l+1..n`). On a `0`-memory no-op `RO/WO` protocol (`s = 0`,
`L = 0`, `Z = ⊥^n`), the LHS is `n ≥ 1` while the paper's duplicated `1..l` RHS is `0`, refuting
`L398` for every `n ≥ 1`! -/
theorem fjm14_lemma6_bug_counterexample (n : ℕ) (hn : 1 ≤ n) :
    let μ : FinDist (Fin n → Bool) := FinDist.uniform Finset.univ Finset.univ_nonempty
    let L : (Fin n → Bool) → Fin (n + 1) := fun _ => ⟨0, Nat.zero_lt_succ n⟩
    let Z : (Fin n → Bool) → Fin n → Option Bool := fun _ _ => none
    (∑ i : Fin n, if i.val < (L (fun _ => false)).val then
        condEntropy μ (fun x => x i) (fun x => Z x i) else 0) = 0 ∧
    condEntropy μ (fun x => suffixSlice x (L x))
      (fun x => (prefixSlice x (L x), L x)) = (n : ℝ) ∧
    (0 : ℝ) < (n : ℝ) := by
  intro μ L Z
  refine ⟨?_, ?_, Nat.cast_pos.mpr hn⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp [L]
  · have hconst : ∀ x : Fin n → Bool, (prefixSlice x (L x), L x) =
        (fun _ => none, ⟨0, Nat.zero_lt_succ n⟩) := fun x => by
      ext i <;> simp [prefixSlice, L]
    have hdet : condEntropy μ (fun x => suffixSlice x (L x))
        (fun x => (prefixSlice x (L x), L x)) =
        entropy μ (fun x => suffixSlice x (L x)) := by
      have hle1 := condEntropy_le_entropy μ (fun x => suffixSlice x (L x))
        (fun x => (prefixSlice x (L x), L x))
      have hge1 : entropy μ (fun x => suffixSlice x (L x)) ≤
          condEntropy μ (fun x => suffixSlice x (L x))
            (fun x => (prefixSlice x (L x), L x)) := by
        rw [condEntropy_eq_entropy_pair_sub]
        have hpair : entropy μ (fun x => (suffixSlice x (L x), (prefixSlice x (L x), L x))) =
            entropy μ (fun x => suffixSlice x (L x)) := by
          have hz : condEntropy μ (fun x => (prefixSlice x (L x), L x))
              (fun x => suffixSlice x (L x)) = 0 :=
            condEntropy_eq_zero_of_det μ _ _
              ⟨fun _ => (fun _ => none, ⟨0, Nat.zero_lt_succ n⟩), fun x _ => hconst x⟩
          rw [condEntropy_eq_entropy_pair_sub, entropy_pair_comm] at hz
          linarith
        have hzero : entropy μ (fun x => (prefixSlice x (L x), L x)) = 0 := by
          have h1 := entropy_le_log2_card μ (fun x => (prefixSlice x (L x), L x))
            {(fun _ => none, ⟨0, Nat.zero_lt_succ n⟩)} (Finset.singleton_nonempty _)
            (fun x _ => Finset.mem_singleton.mpr (hconst x))
          simp only [Finset.card_singleton, Nat.cast_one, log2_one] at h1
          exact le_antisymm h1 (entropy_nonneg _ _)
        linarith
      linarith
    rw [hdet]
    -- suffixSlice x 0 = some ∘ x has entropy = H[x] = n
    have hbij : entropy μ (fun x => suffixSlice x (L x)) = entropy μ id := by
      have h1 : ∀ x : Fin n → Bool, suffixSlice x (L x) = fun i => some (x i) := fun x => by
        funext i; simp [suffixSlice, L]
      have h2 : entropy μ (fun x => suffixSlice x (L x)) =
          entropy μ (fun x => fun i : Fin n => some (x i)) :=
        congrArg (entropy μ) (funext h1)
      rw [h2]
      have hle1 : entropy μ (fun x => fun i : Fin n => some (x i)) ≤ entropy μ id := by
        have hz : condEntropy μ (fun x => fun i : Fin n => some (x i)) id = 0 :=
          condEntropy_eq_zero_of_det μ _ _ ⟨fun x i => some (x i), fun _ _ => rfl⟩
        rw [condEntropy_eq_entropy_pair_sub, entropy_pair_comm] at hz
        have hge : entropy μ (fun x => fun i : Fin n => some (x i)) ≤
            entropy μ (fun x => (id x, fun i : Fin n => some (x i))) := by
          have hnn := condEntropy_nonneg μ id (fun x => fun i : Fin n => some (x i))
          rw [condEntropy_eq_entropy_pair_sub] at hnn
          linarith
        linarith
      have hle2 : entropy μ id ≤ entropy μ (fun x => fun i : Fin n => some (x i)) := by
        have hz : condEntropy μ id (fun x => fun i : Fin n => some (x i)) = 0 :=
          condEntropy_eq_zero_of_det μ _ _ ⟨fun f i => (f i).getD false, fun _ _ => rfl⟩
        rw [condEntropy_eq_entropy_pair_sub] at hz
        have hge : entropy μ id ≤ entropy μ (fun x => (id x, fun i : Fin n => some (x i))) := by
          have hnn := condEntropy_nonneg μ (fun x => fun i : Fin n => some (x i)) id
          rw [condEntropy_eq_entropy_pair_sub, entropy_pair_comm] at hnn
          linarith
        linarith
      linarith
    rw [hbij, entropy, FinDist.map_id, entropy_uniform_bits]

/-- **FJM '14 `Theorem 3` (`fjm14_theorem3_ro_wo_lb`):**
every `p`-pass write-once randomized `RO/WO` two-stream algorithm computing `Reverse` on
`{0, 1}^n` with per-bit (or full-string) error at most `ε ≤ 1 / 10` satisfies:
1. `2 * p * s ≥ (1 - ε) * (1 - H₂(ε / (1 - ε))) * n - 2 * p * log₂(n + 1)`;
2. `2 * p * s ≥ (2 / 5) * n - 2 * p * log₂(n + 1)` (`s = Ω(n / p)`). -/
theorem fjm14_theorem3_ro_wo_lb {n p s : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .WO n n n p s Rand) (hwo : IsWriteOnce P) (μR : FinDist Rand)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10)
    (herr : ∀ i : Fin n,
      (protoDist n μR).probEvent (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2 i ≠ some (ω.1 i)) ≤ ε) :
    (1 - ε) * (1 - binEntropy (ε / (1 - ε))) * (n : ℝ) -
        2 * (p : ℝ) * log2 ((n + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) * (s : ℝ) ∧
    (2 / 5 : ℝ) * (n : ℝ) - 2 * (p : ℝ) * log2 ((n + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) * (s : ℝ) := by
  set μ := protoDist n μR
  -- Combine Lemma 6 + Lemma 7 for each pass t, then sum over t : Fin p
  have hpass : ∀ t : Fin p,
      (∑ i : Fin n,
        (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none) -
          zeroSafeBinEnt (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none))
            (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i)))))) -
        2 * log2 ((n + 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
    intro t
    have h6 := fjm14_lemma6_repaired P μR t
    have h7sum : ∑ i : Fin n,
        condEntropy μ (fun ω => ω.1 i)
          (fun ω => (passRawWrite P ω.1 ω.2 t i, (crossIdx P ω.1 ω.2 t, ω.2))) ≤
        ∑ i : Fin n,
          (1 - μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none) +
            zeroSafeBinEnt (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none))
              (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i))))) :=
      Finset.sum_le_sum fun i _ =>
        fjm14_lemma7_zero_safe μ (fun ω => ω.1 i) (fun ω => passRawWrite P ω.1 ω.2 t i)
          (fun ω => (crossIdx P ω.1 ω.2 t, ω.2))
    have hsplit : (∑ i : Fin n,
        (1 - μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none) +
          zeroSafeBinEnt (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none))
            (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i)))))) =
        (n : ℝ) - ∑ i : Fin n,
          (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none) -
            zeroSafeBinEnt (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none))
              (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i))))) := by
      have h1 : ∀ i : Fin n,
          (1 - μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none) +
            zeroSafeBinEnt (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none))
              (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i))))) =
          1 - (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none) -
            zeroSafeBinEnt (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none))
              (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i))))) := fun _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    linarith
  have hsum_p := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p))) fun t _ => hpass t
  rw [Finset.sum_sub_distrib] at hsum_p
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_p
  -- Swap sums over t and i, apply Jensen concavity (sum_zeroSafeBinEnt_le) for each cell i!
  have hcell : ∀ i : Fin n,
      (1 - ε) * (1 - binEntropy (ε / (1 - ε))) ≤
        ∑ t : Fin p,
          (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none) -
            zeroSafeBinEnt (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none))
              (μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i))))) := by
    intro i
    let qf : Fin p → ℝ := fun t => μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i ≠ none)
    let ef : Fin p → ℝ := fun t => μ.probEvent (fun ω => passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i)))
    have he0 : ∀ t, 0 ≤ ef t := fun t => μ.probEvent_nonneg _
    have heq : ∀ t, ef t ≤ qf t := fun t => μ.probEvent_mono fun ω _ h => by simp [h]
    have hjensen := sum_zeroSafeBinEnt_le qf ef he0 heq
    set α : ℝ := ∑ t : Fin p, qf t
    set E : ℝ := ∑ t : Fin p, ef t
    -- By IsWriteOnce, at most one t has passRawWrite t i ≠ none, so:
    --   α = Pr[Y_p[i] ≠ none] ≥ 1 - ε, and E = Pr[Y_p[i] = some (!X[i])] ≤ ε!
    have hα_eq : α = μ.probEvent (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2 i ≠ none) := by
      dsimp only [α, qf]
      simp only [FinDist.probEvent]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hdisj := wo_passWrite_disjoint_and_final P ω.1 ω.2 i
      by_cases hex : ∃ t : Fin p, passRawWrite P ω.1 ω.2 t i ≠ none
      · rcases hex with ⟨t₀, ht₀⟩
        have huniq : ∀ t : Fin p, passRawWrite P ω.1 ω.2 t i ≠ none ↔ t = t₀ := fun t => by
          constructor
          · intro ht; by_contra hne; exact ht (hwo ω.1 ω.2 t₀ t i (Ne.symm hne) ht₀)
          · rintro rfl; exact ht₀
        have hsum1 : (∑ t : Fin p, if passRawWrite P ω.1 ω.2 t i ≠ none then μ.prob ω else 0) =
            μ.prob ω := by
          have hpt : ∀ t : Fin p,
              (if passRawWrite P ω.1 ω.2 t i ≠ none then μ.prob ω else 0) =
              if t = t₀ then μ.prob ω else 0 := fun t => by simp [huniq t]
          simp_rw [hpt]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hYne : (runPasses P ω.1 ω.2 p le_rfl).2.2 i ≠ none := by
          rcases Option.ne_none_iff_exists'.mp ht₀ with ⟨b, hb⟩
          have hw := (passWrite_eq_passRawWrite_of_writeOnce P hwo ω.1 ω.2 t₀ i).trans hb
          have hY := (hdisj.2.2 p le_rfl b).mpr ⟨t₀, t₀.isLt, hw⟩
          simp [hY]
        rw [hsum1]; simp [hYne]
      · push Not at hex
        have hsum0 : (∑ t : Fin p, if passRawWrite P ω.1 ω.2 t i ≠ none then μ.prob ω else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [hex t]
        have hYeq : (runPasses P ω.1 ω.2 p le_rfl).2.2 i = none := by
          cases hY : (runPasses P ω.1 ω.2 p le_rfl).2.2 i with
          | none => rfl
          | some b =>
              rcases (hdisj.2.2 p le_rfl b).mp hY with ⟨t₀, _, ht₀⟩
              have := (passWrite_eq_passRawWrite_of_writeOnce P hwo ω.1 ω.2 t₀ i).symm.trans ht₀
              rw [hex t₀] at this; cases this
        rw [hsum0]; simp [hYeq]
    have hE_eq : E = μ.probEvent (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2 i = some (!(ω.1 i))) := by
      dsimp only [E, ef]
      simp only [FinDist.probEvent]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hdisj := wo_passWrite_disjoint_and_final P ω.1 ω.2 i
      by_cases hex : ∃ t : Fin p, passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i))
      · rcases hex with ⟨t₀, ht₀⟩
        have huniq : ∀ t : Fin p, passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i)) ↔ t = t₀ := fun t => by
          constructor
          · intro ht
            by_contra hne
            have h0 := hwo ω.1 ω.2 t₀ t i (Ne.symm hne) (by simp [ht₀])
            rw [h0] at ht; cases ht
          · rintro rfl; exact ht₀
        have hsum1 : (∑ t : Fin p, if passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i)) then μ.prob ω else 0) =
            μ.prob ω := by
          have hpt : ∀ t : Fin p,
              (if passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i)) then μ.prob ω else 0) =
              if t = t₀ then μ.prob ω else 0 := fun t => by simp [huniq t]
          simp_rw [hpt]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hY := (hdisj.2.2 p le_rfl (!(ω.1 i))).mpr
          ⟨t₀, t₀.isLt, (passWrite_eq_passRawWrite_of_writeOnce P hwo ω.1 ω.2 t₀ i).trans ht₀⟩
        rw [hsum1]; simp [hY]
      · push Not at hex
        have hsum0 : (∑ t : Fin p, if passRawWrite P ω.1 ω.2 t i = some (!(ω.1 i)) then μ.prob ω else 0) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [hex t]
        have hYne : (runPasses P ω.1 ω.2 p le_rfl).2.2 i ≠ some (!(ω.1 i)) := by
          intro hY
          rcases (hdisj.2.2 p le_rfl (!(ω.1 i))).mp hY with ⟨t₀, _, ht₀⟩
          exact hex t₀ ((passWrite_eq_passRawWrite_of_writeOnce P hwo ω.1 ω.2 t₀ i).symm.trans ht₀)
        rw [hsum0]; simp [hYne]
    have hα_ge : 1 - ε ≤ α := by
      rw [hα_eq]
      have hcomp := μ.probEvent_add_not (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2 i ≠ none)
      have hsub : μ.probEvent (fun ω => ¬ ((runPasses P ω.1 ω.2 p le_rfl).2.2 i ≠ none)) ≤
          μ.probEvent (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2 i ≠ some (ω.1 i)) :=
        μ.probEvent_mono fun ω _ h => by
          have h0 : (runPasses P ω.1 ω.2 p le_rfl).2.2 i = none := by simpa using h
          simp [h0]
      linarith [herr i]
    have hE_le : E ≤ ε := by
      rw [hE_eq]
      exact le_trans (μ.probEvent_mono fun ω _ h => by simp [h]) (herr i)
    have hα_pos : 0 < α := by linarith
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun t _ => he0 t
    have hdiv_le : E / α ≤ ε / (1 - ε) := by
      calc E / α ≤ ε / α := div_le_div_of_nonneg_right hE_le (le_of_lt hα_pos)
        _ ≤ ε / (1 - ε) := div_le_div_of_nonneg_left hε0 (by linarith) hα_ge
    have hdiv_half : ε / (1 - ε) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 - ε) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hH_le : binEntropy (E / α) ≤ binEntropy (ε / (1 - ε)) :=
      binEntropy_mono_on_Icc (div_nonneg hE0 (le_of_lt hα_pos)) hdiv_le hdiv_half
    have hH_le1 : binEntropy (ε / (1 - ε)) ≤ 1 :=
      binEntropy_le_one (div_nonneg hε0 (by linarith)) (by linarith)
    rw [Finset.sum_sub_distrib]
    have hj : zeroSafeBinEnt α E = α * binEntropy (E / α) := by
      rw [zeroSafeBinEnt, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hα_pos))]
    have h1 : α - zeroSafeBinEnt α E = α * (1 - binEntropy (E / α)) := by rw [hj]; ring
    have h2 : (1 - ε) * (1 - binEntropy (ε / (1 - ε))) ≤ α * (1 - binEntropy (E / α)) := by
      nlinarith
    linarith
  have hsum_cells := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hcell i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_cells
  rw [Finset.sum_comm] at hsum_cells
  have hmain : (1 - ε) * (1 - binEntropy (ε / (1 - ε))) * (n : ℝ) -
      2 * (p : ℝ) * log2 ((n + 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) * (s : ℝ) := by
    have h1 : (n : ℝ) * ((1 - ε) * (1 - binEntropy (ε / (1 - ε)))) =
        (1 - ε) * (1 - binEntropy (ε / (1 - ε))) * (n : ℝ) := by ring
    have h2 : (p : ℝ) * (2 * log2 ((n + 1 : ℕ) : ℝ)) = 2 * (p : ℝ) * log2 ((n + 1 : ℕ) : ℝ) := by ring
    have h3 : (p : ℝ) * (2 * (s : ℝ)) = 2 * (p : ℝ) * (s : ℝ) := by ring
    linarith [hsum_p, hsum_cells, h1, h2, h3]
  refine ⟨hmain, ?_⟩
  have hm := ro_wo_entropy_margin hε0 hε1
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : (2 / 5 : ℝ) * (n : ℝ) ≤ (1 - ε) * (1 - binEntropy (ε / (1 - ε))) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hm hn_nn
  linarith

/-! ## Section 2: Block Partition, Causal Bottleneck, & `Theorem 10` (`RO/RW` `Ω(n / p²)`) -/

/-- Start index `(i * n) / k` of block `i` in a `k`-block partition of `[0, n)`. -/
def blockStart (n k i : ℕ) : ℕ := (i * n) / k

/-- Block index `((u + 1) * k - 1) / n` containing position `u < n`. -/
def blockOf (n k u : ℕ) : ℕ := ((u + 1) * k - 1) / n

/-- Length of block `i` in the `k`-block partition of `[0, n)`. -/
def blockLen (n k i : ℕ) : ℕ := blockStart n k (i + 1) - blockStart n k i

/-- Ceiling block length `⌈n / k⌉ = (n + k - 1) / k`. -/
def maxBlockLen (n k : ℕ) : ℕ := (n + k - 1) / k

/-- Block `0` starts at `0`. -/
theorem blockStart_zero (n k : ℕ) : blockStart n k 0 = 0 := by
  simp [blockStart]

/-- Block `k` ends at `n` whenever `0 < k`. -/
theorem blockStart_self {n k : ℕ} (hk : 0 < k) : blockStart n k k = n := by
  unfold blockStart
  exact Nat.mul_div_cancel_left n hk

/-- `blockStart n k` is monotone in the block index. -/
theorem blockStart_mono {n k i j : ℕ} (hij : i ≤ j) : blockStart n k i ≤ blockStart n k j :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n hij)

/-- `blockStart n k i ≤ n` for all `i ≤ k` (`0 < k`). -/
theorem blockStart_le_n {n k i : ℕ} (hk : 0 < k) (hik : i ≤ k) : blockStart n k i ≤ n :=
  le_trans (blockStart_mono hik) (le_of_eq (blockStart_self hk))

/-- Every block has length at most `maxBlockLen n k = (n + k - 1) / k`. -/
theorem blockLen_le_maxBlockLen {n k : ℕ} (hk : 0 < k) (i : ℕ) :
    blockLen n k i ≤ maxBlockLen n k := by
  unfold blockLen blockStart maxBlockLen
  have h1 : (i * n) / k * k + (i * n) % k = i * n := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (i * n) k
  have hr1 : (i * n) % k ≤ k - 1 := by have := Nat.mod_lt (i * n) hk; omega
  have h2 : (n + k - 1) / k * k + (n + k - 1) % k = n + k - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (n + k - 1) k
  have hr2 : (n + k - 1) % k ≤ k - 1 := by have := Nat.mod_lt (n + k - 1) hk; omega
  have hgoal : ((i + 1) * n) / k ≤ (i * n) / k + (n + k - 1) / k := by
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    have hmul : (i + 1) * n = i * n + n := by ring
    have hdist : k * ((i * n) / k + (n + k - 1) / k) =
        (i * n) / k * k + (n + k - 1) / k * k := by ring
    have hdist2 : ((i * n) / k + (n + k - 1) / k) * k =
        (i * n) / k * k + (n + k - 1) / k * k := by ring
    omega
  exact Nat.sub_le_of_le_add (by omega)

/-- Real upper bound `(maxBlockLen n k : ℝ) ≤ (n : ℝ) / k + 1` for `0 < k`. -/
theorem maxBlockLen_cast_le {n k : ℕ} (hk : 0 < k) :
    (maxBlockLen n k : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnat : maxBlockLen n k * k ≤ n + k := by
    unfold maxBlockLen
    have := Nat.div_mul_le_self (n + k - 1) k
    omega
  have hreal : (maxBlockLen n k : ℝ) * (k : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
    exact_mod_cast hnat
  have h1 : ((n : ℝ) / (k : ℝ) + 1) * (k : ℝ) = (n : ℝ) + (k : ℝ) := by
    field_simp [ne_of_gt hkpos]
  nlinarith

/-- Telescoping sum of all `k` block lengths equals `n`. -/
theorem sum_blockLen {n k : ℕ} (hk : 0 < k) :
    ∑ i : Fin k, blockLen n k i.val = n := by
  have htele : ∀ m : ℕ, ∑ i : Fin m, blockLen n k i.val = blockStart n k m := by
    intro m
    induction m with
    | zero => simp [blockStart_zero]
    | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        unfold blockLen
        have hle : blockStart n k m ≤ blockStart n k (m + 1) := blockStart_mono (Nat.le_succ m)
        omega
  rw [htele k, blockStart_self hk]

/-- For every `u < n` and `0 < k`, `blockOf n k u < k`. -/
theorem blockOf_lt {n k u : ℕ} (hk : 0 < k) (hu : u < n) : blockOf n k u < k := by
  unfold blockOf
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
  rw [Nat.div_lt_iff_lt_mul hn]
  have h1 : (u + 1) * k ≤ k * n := by
    rw [Nat.mul_comm k n]; exact Nat.mul_le_mul_right k hu
  have h2 : 0 < (u + 1) * k := Nat.mul_pos (Nat.succ_pos u) hk
  omega

/-- Exact interval characterization: `blockOf n k u = i ↔ blockStart n k i ≤ u < blockStart n k (i + 1)`. -/
theorem blockOf_eq_iff {n k u i : ℕ} (hk : 0 < k) (hu : u < n) :
    blockOf n k u = i ↔ blockStart n k i ≤ u ∧ u < blockStart n k (i + 1) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
  have hpos : 0 < (u + 1) * k := Nat.mul_pos (Nat.succ_pos u) hk
  unfold blockOf blockStart
  have hmul : (u + 1) * k = k * u + k := by ring
  have h1 : (i * n) / k ≤ u ↔ i * n ≤ (u + 1) * k - 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hk, hmul]
    omega
  have h2 : u < ((i + 1) * n) / k ↔ (u + 1) * k - 1 < (i + 1) * n := by
    have hstep : u < ((i + 1) * n) / k ↔ (u + 1) * k ≤ (i + 1) * n :=
      Nat.succ_le_iff.symm.trans (Nat.le_div_iff_mul_le hk)
    rw [hstep]
    omega
  rw [h1, h2]
  constructor
  · intro heq
    have hlo : (((u + 1) * k - 1) / n) * n ≤ (u + 1) * k - 1 := Nat.div_mul_le_self _ n
    have hhi : (u + 1) * k - 1 < (((u + 1) * k - 1) / n + 1) * n := by
      have := Nat.div_add_mod ((u + 1) * k - 1) n
      have := Nat.mod_lt ((u + 1) * k - 1) hn
      nlinarith
    rw [heq] at hlo hhi
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hle : i ≤ ((u + 1) * k - 1) / n := (Nat.le_div_iff_mul_le hn).mpr hlo
    have hlt : ((u + 1) * k - 1) / n < i + 1 := (Nat.div_lt_iff_lt_mul hn).mpr hhi
    omega

/-- Start position of `Y`-block `i` in the reverse `Y`-head order (`hy ∈ [0, lenY)`). -/
def yBlockStart (n k : ℕ) (i : Fin k) : ℕ := n - blockStart n k (i.val + 1)

/-- End position of `Y`-block `i` in the reverse `Y`-head order (block `0` absorbs `[n, lenY)`). -/
def yBlockEnd (n lenY k : ℕ) (i : Fin k) : ℕ :=
  if i.val = 0 then lenY else n - blockStart n k i.val

/-- Block index `yBlockOf n lenY k hk v` owning cell `v : Fin lenY` (extra cells `[n, lenY)` map to `0`). -/
def yBlockOf (n lenY k : ℕ) (hk : 0 < k) (v : Fin lenY) : Fin k :=
  if h : v.val < n then ⟨blockOf n k v.val, blockOf_lt hk h⟩ else ⟨0, hk⟩

/-- Exact characterization of when `yCellOf n lenY hlenY hy hhy` belongs to `Y`-block `i`. -/
theorem yCellOf_in_yBlock_iff {n lenY k : ℕ} (hk : 0 < k) (hlenY : n ≤ lenY)
    (i : Fin k) (hy : ℕ) (hhy : hy < lenY) :
    (yBlockStart n k i ≤ hy ∧ hy < yBlockEnd n lenY k i) ↔
      yBlockOf n lenY k hk (yCellOf n lenY hlenY hy hhy) = i := by
  by_cases hlt : hy < n
  · have hval := yCellOf_lt hlenY hhy hlt
    have hlt' : (yCellOf n lenY hlenY hy hhy).val < n := by omega
    unfold yBlockOf yBlockStart yBlockEnd
    simp only [Fin.ext_iff, hval, show n - 1 - hy < n by omega, ↓reduceDIte]
    have hiff := blockOf_eq_iff (n := n) (k := k) (u := n - 1 - hy) (i := i.val) hk (by omega)
    rw [hiff]
    have hbs1 : blockStart n k (i.val + 1) ≤ n := blockStart_le_n hk i.isLt
    have hbs0 : blockStart n k i.val ≤ n := blockStart_le_n hk (Nat.le_of_lt i.isLt)
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, blockStart_zero]
      omega
    · simp only [hi0, ↓reduceIte]
      omega
  · have hval := yCellOf_ge hlenY hhy (not_lt.mp hlt)
    have hge' : ¬ ((yCellOf n lenY hlenY hy hhy).val < n) := by omega
    unfold yBlockOf yBlockStart yBlockEnd
    simp only [hge', ↓reduceDIte, Fin.ext_iff]
    have hbs1 : blockStart n k (i.val + 1) ≤ n := blockStart_le_n hk i.isLt
    have hbs0 : blockStart n k i.val ≤ n := blockStart_le_n hk (Nat.le_of_lt i.isLt)
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      exact ⟨fun _ => trivial, fun _ => ⟨by omega, hhy⟩⟩
    · simp only [hi0, ↓reduceIte]
      exact ⟨fun h => absurd h.2 (by omega), fun h => absurd h.symm hi0⟩

/-- Contiguous Boolean block slice `X_i` of length `blockLen n k i.val`. -/
def blockSlice (n k : ℕ) (hk : 0 < k) (i : Fin k) (x : Fin n → Bool) :
    Fin (blockLen n k i.val) → Bool :=
  fun j => x ⟨blockStart n k i.val + j.val, by
    have hle : blockStart n k (i.val + 1) ≤ n := blockStart_le_n hk i.isLt
    have hj := j.isLt
    unfold blockLen at hj
    omega⟩

/-- Complementary input blocks `X_{-i}` masking block `i` to `none`. -/
def otherBlocks (n k : ℕ) (i : Fin k) (x : Fin n → Bool) : Fin n → Option Bool :=
  fun u => if blockOf n k u.val = i.val then none else some (x u)

/-- Output block slice `Y_i` masking all cells outside `Y`-block `i` to `none`. -/
def yBlockSlice (n lenY k : ℕ) (hk : 0 < k) (i : Fin k) (y : Fin lenY → Option Bool) :
    Fin lenY → Option Bool :=
  fun u => if yBlockOf n lenY k hk u = i then y u else none

/-- Together, `blockSlice` and `otherBlocks` determine the entire input `x : Fin n → Bool`. -/
theorem eq_of_blockSlice_otherBlocks_eq {n k : ℕ} (hk : 0 < k) (i : Fin k)
    {x₁ x₂ : Fin n → Bool}
    (hb : blockSlice n k hk i x₁ = blockSlice n k hk i x₂)
    (ho : otherBlocks n k i x₁ = otherBlocks n k i x₂) : x₁ = x₂ := by
  funext u
  by_cases hbi : blockOf n k u.val = i.val
  · have hint := (blockOf_eq_iff hk u.isLt).mp hbi
    let j : Fin (blockLen n k i.val) := ⟨u.val - blockStart n k i.val, by
      unfold blockLen; omega⟩
    have hpt := congrFun hb j
    simp only [blockSlice, j] at hpt
    have hidx : (⟨blockStart n k i.val + (u.val - blockStart n k i.val), by
        have := u.isLt; omega⟩ : Fin n) = u := by
      ext; dsimp only; omega
    simpa [hidx] using hpt
  · have hpt := congrFun ho u
    simp only [otherBlocks, hbi, ↓reduceIte] at hpt
    exact Option.some.inj hpt

/-- Subadditivity of conditional entropy for a finite Boolean vector `V : Ω → (Fin m → Bool)`. -/
theorem condEntropy_fin_vec_le_sum {Ω γ : Type*} [Fintype Ω] [Fintype γ] [DecidableEq γ]
    (μ : FinDist Ω) :
    ∀ (m : ℕ) (V : Ω → Fin m → Bool) (W : Ω → γ),
      condEntropy μ V W ≤ ∑ j : Fin m, condEntropy μ (fun ω => V ω j) W
  | 0, V, W => by
      have hz : condEntropy μ V W = 0 :=
        condEntropy_eq_zero_of_det μ W V ⟨fun _ j => Fin.elim0 j, fun ω _ => funext fun j => Fin.elim0 j⟩
      simp [hz]
  | m + 1, V, W => by
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun f => (f 0, fun j => f j.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => funext fun j => by cases j using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have heq : condEntropy μ V W =
          condEntropy μ (fun ω => (V ω 0, fun j : Fin m => V ω j.succ)) W := by
        have hfun : (fun ω => (V ω 0, fun j : Fin m => V ω j.succ)) = e ∘ V := rfl
        rw [hfun, condEntropy_comp_equiv_left]
      rw [heq, condEntropy_pair_eq_add, Fin.sum_univ_succ]
      have h1 : condEntropy μ (fun ω => V ω 0) (fun ω => (fun j : Fin m => V ω j.succ, W ω)) ≤
          condEntropy μ (fun ω => V ω 0) W :=
        condEntropy_pair_right_le μ _ _ _
      have ih := condEntropy_fin_vec_le_sum μ m (fun ω j => V ω j.succ) W
      linarith

/-- Under `protoDist n μR`, each block `X_i` has exact conditional entropy `|B_i|` given `(X_{-i}, R)`. -/
theorem protoDist_blockSlice_condEntropy {n k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (hk : 0 < k) (μR : FinDist Rand) (i : Fin k) :
    condEntropy (protoDist n μR) (fun ω => blockSlice n k hk i ω.1)
      (fun ω => (otherBlocks n k i ω.1, ω.2)) = (blockLen n k i.val : ℝ) := by
  let μ := protoDist n μR
  let RestType := {u : Fin n // blockOf n k u.val ≠ i.val} → Bool
  let eSplit : (Fin n → Bool) ≃ (Fin (blockLen n k i.val) → Bool) × RestType :=
    { toFun := fun x => (blockSlice n k hk i x, fun u => x u.1)
      invFun := fun p u =>
        if h : blockOf n k u.val = i.val then
          p.1 ⟨u.val - blockStart n k i.val, by
            have := (blockOf_eq_iff hk u.isLt).mp h; unfold blockLen; omega⟩
        else p.2 ⟨u, h⟩
      left_inv := fun x => funext fun u => by
        by_cases h : blockOf n k u.val = i.val
        · simp only [h, ↓reduceDIte, blockSlice]
          congr 1; ext; dsimp only
          have := (blockOf_eq_iff hk u.isLt).mp h; omega
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun j => by
          have hj := j.isLt; unfold blockLen at hj
          have hle_n : blockStart n k (i.val + 1) ≤ n := blockStart_le_n hk (show i.val + 1 ≤ k from i.isLt)
          have hlt : blockStart n k i.val + j.val < n := by omega
          have hbo : blockOf n k (blockStart n k i.val + j.val) = i.val :=
            (blockOf_eq_iff hk hlt).mpr ⟨Nat.le_add_right _ _, by omega⟩
          simp only [blockSlice, hbo, ↓reduceDIte]
          congr 1; ext; dsimp only; omega)
        (funext fun ⟨u, hu⟩ => by simp [hu]) }
  -- Bijection between `otherBlocks` and `RestType`
  have hother_det1 : condEntropy μ (fun ω => blockSlice n k hk i ω.1)
      (fun ω => (otherBlocks n k i ω.1, ω.2)) =
      condEntropy μ (fun ω => (eSplit ω.1).1) (fun ω => ((eSplit ω.1).2, ω.2)) := by
    have hle1 : condEntropy μ (fun ω => blockSlice n k hk i ω.1)
        (fun ω => (otherBlocks n k i ω.1, ω.2)) ≤
        condEntropy μ (fun ω => (eSplit ω.1).1) (fun ω => ((eSplit ω.1).2, ω.2)) :=
      condEntropy_le_of_det μ _ _ _
        ⟨fun p => (fun u => (p.1 u.1).getD false, p.2), fun ω _ => by
          ext u
          · dsimp only [eSplit, otherBlocks]; simp [u.2]
          · rfl⟩
    have hle2 : condEntropy μ (fun ω => (eSplit ω.1).1) (fun ω => ((eSplit ω.1).2, ω.2)) ≤
        condEntropy μ (fun ω => blockSlice n k hk i ω.1)
          (fun ω => (otherBlocks n k i ω.1, ω.2)) :=
      condEntropy_le_of_det μ _ _ _
        ⟨fun p => (fun u => if h : blockOf n k u.val = i.val then none else some (p.1 ⟨u, h⟩), p.2),
         fun ω _ => by
          ext u
          · dsimp only [eSplit, otherBlocks]; by_cases h : blockOf n k u.val = i.val <;> simp [h]
          · rfl⟩
    exact le_antisymm hle1 hle2
  rw [hother_det1]
  -- Independence under `FinDist.prod (uniform) μR`
  let μA : FinDist (Fin (blockLen n k i.val) → Bool) :=
    FinDist.uniform Finset.univ Finset.univ_nonempty
  let μB : FinDist (RestType × Rand) :=
    FinDist.prod (FinDist.uniform Finset.univ Finset.univ_nonempty) μR
  let eFull : ((Fin n → Bool) × Rand) ≃ (Fin (blockLen n k i.val) → Bool) × (RestType × Rand) :=
    { toFun := fun ω => ((eSplit ω.1).1, ((eSplit ω.1).2, ω.2))
      invFun := fun p => (eSplit.symm (p.1, p.2.1), p.2.2)
      left_inv := fun ⟨x, r⟩ => Prod.ext (eSplit.symm_apply_apply x) rfl
      right_inv := fun ⟨a, b, r⟩ => by
        simp only [eSplit.apply_symm_apply] }
  have hmap_eq : μ.map eFull = FinDist.prod μA μB := by
    ext ⟨a, b, r⟩
    simp only [FinDist.map, FinDist.prod, μ, protoDist, μA, μB, FinDist.uniform,
      Finset.mem_univ, ↓reduceIte, Finset.card_univ]
    have huniq : (∑ ω : (Fin n → Bool) × Rand,
        if eFull ω = (a, (b, r)) then
          (1 / (Fintype.card (Fin n → Bool) : ℝ)) * μR.prob ω.2 else 0) =
        (1 / (Fintype.card (Fin n → Bool) : ℝ)) * μR.prob r := by
      have hpt : ∀ ω : (Fin n → Bool) × Rand,
          (if eFull ω = (a, (b, r)) then
            (1 / (Fintype.card (Fin n → Bool) : ℝ)) * μR.prob ω.2 else 0) =
          if ω = eFull.symm (a, (b, r)) then
            (1 / (Fintype.card (Fin n → Bool) : ℝ)) * μR.prob ω.2 else 0 := fun ω => by
        have hiff : eFull ω = (a, (b, r)) ↔ ω = eFull.symm (a, (b, r)) :=
          eFull.eq_symm_apply.symm
        simp [hiff]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have huniq' : (∑ ω : (Fin n → Bool) × Rand,
        if eFull ω = (a, (b, r)) then
          ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) * μR.prob ω.2 else 0) =
        ((Fintype.card (Fin n → Bool) : ℝ)⁻¹) * μR.prob r := by
      simpa only [one_div] using huniq
    rw [huniq']
    have hcard : Fintype.card (Fin n → Bool) =
        Fintype.card (Fin (blockLen n k i.val) → Bool) * Fintype.card RestType := by
      simpa [Fintype.card_prod] using Fintype.card_congr eSplit
    rw [hcard]
    push_cast
    rw [mul_inv]
    ring
  have hmap_comp : ∀ {α₁ β₁ γ₁ : Type} [Fintype α₁] [Fintype β₁] [Fintype γ₁]
      [DecidableEq β₁] [DecidableEq γ₁] (ν : FinDist α₁) (f : α₁ → β₁) (g : β₁ → γ₁),
      (ν.map f).map g = ν.map (g ∘ f) := by
    intro α₁ β₁ γ₁ _ _ _ _ _ ν f g
    ext c
    simp only [FinDist.map, Function.comp]
    have h1 : ∀ b : β₁, (if g b = c then ∑ a : α₁, if f a = b then ν.prob a else 0 else 0) =
        ∑ a : α₁, if g b = c ∧ f a = b then ν.prob a else 0 := fun b => by
      by_cases hgb : g b = c
      · simp [hgb]
      · simp [hgb]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hga : g (f a) = c
    · simp only [hga, ↓reduceIte]
      have hpt : ∀ b : β₁, (if g b = c ∧ f a = b then ν.prob a else 0) =
          if b = f a then ν.prob a else 0 := fun b => by
        by_cases hb : b = f a
        · subst hb; simp [hga]
        · simp [hb, Ne.symm hb]
      simp_rw [hpt]
      simp
    · simp only [hga, ↓reduceIte]
      exact Finset.sum_eq_zero fun b _ => by
        by_cases hb : f a = b
        · subst hb; simp [hga]
        · simp [hb]
  have hmap_snd : (FinDist.prod μA μB).map Prod.snd = μB := by
    ext br
    simp only [FinDist.map, FinDist.prod]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ br' : RestType × Rand,
        (∑ a' : Fin (blockLen n k i.val) → Bool,
          if br' = br then μA.prob a' * μB.prob br' else 0) =
        if br' = br then μB.prob br' else 0 := fun br' => by
      by_cases hb : br' = br
      · simp only [hb, ↓reduceIte, ← Finset.sum_mul, μA.sum_one, one_mul]
      · simp [hb]
    simp_rw [h1]
    simp
  have hindep : IsIndep μ (fun ω => (eSplit ω.1).1) (fun ω => ((eSplit ω.1).2, ω.2)) := by
    intro a br
    have h1 := congrFun (congrArg FinDist.prob hmap_eq) (a, br)
    have hm1 : (μ.map (fun ω => (eSplit ω.1).1)).prob a = μA.prob a := by
      have hfst : μ.map (fun ω => (eSplit ω.1).1) = (μ.map eFull).map Prod.fst :=
        (hmap_comp μ eFull Prod.fst).symm
      rw [hfst, hmap_eq, FinDist.map_fst_prod]
    have hm2 : (μ.map (fun ω => ((eSplit ω.1).2, ω.2))).prob br = μB.prob br := by
      have hsnd : μ.map (fun ω => ((eSplit ω.1).2, ω.2)) = (μ.map eFull).map Prod.snd :=
        (hmap_comp μ eFull Prod.snd).symm
      rw [hsnd, hmap_eq, hmap_snd]
    rw [hm1, hm2]
    simpa [FinDist.prod, eFull] using h1
  rw [condEntropy_eq_of_isIndep μ _ _ hindep]
  have hm1 : μ.map (fun ω => (eSplit ω.1).1) = μA := by
    have hfst : μ.map (fun ω => (eSplit ω.1).1) = (μ.map eFull).map Prod.fst :=
      (hmap_comp μ eFull Prod.fst).symm
    rw [hfst, hmap_eq, FinDist.map_fst_prod]
  unfold entropy
  rw [hm1]
  have huf := entropy_uniform_bits (blockLen n k i.val)
  simpa [μA] using huf

/-- **Block-Level Fano Lower Bound (`block_fano_sum_lb`):**
if a final tape `Y_final` predicts every bit `X[u]` with error probability `≤ ε ≤ 1 / 2`, then
`∑ i : Fin k, I[X_i : Y_i | X_{-i}, R] ≥ (1 - H₂(ε)) * n`. -/
theorem block_fano_sum_lb {n lenY k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (hk : 0 < k) (hlenY : n ≤ lenY) (μR : FinDist Rand)
    (Y_final : (Fin n → Bool) × Rand → Fin lenY → Option Bool)
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (herr : ∀ u : Fin n,
      (protoDist n μR).probEvent
        (fun ω => Y_final ω ⟨u.val, lt_of_lt_of_le u.isLt hlenY⟩ ≠ some (ω.1 u)) ≤ ε) :
    (1 - binEntropy ε) * (n : ℝ) ≤
      ∑ i : Fin k,
        condMutualInfo (protoDist n μR)
          (fun ω => blockSlice n k hk i ω.1)
          (fun ω => yBlockSlice n lenY k hk i (Y_final ω))
          (fun ω => (otherBlocks n k i ω.1, ω.2)) := by
  let μ := protoDist n μR
  have hblk : ∀ i : Fin k,
      (1 - binEntropy ε) * (blockLen n k i.val : ℝ) ≤
        condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
          (fun ω => yBlockSlice n lenY k hk i (Y_final ω))
          (fun ω => (otherBlocks n k i ω.1, ω.2)) := by
    intro i
    unfold condMutualInfo
    rw [protoDist_blockSlice_condEntropy hk μR i]
    have hdrop : condEntropy μ (fun ω => blockSlice n k hk i ω.1)
        (fun ω => (yBlockSlice n lenY k hk i (Y_final ω), (otherBlocks n k i ω.1, ω.2))) ≤
        condEntropy μ (fun ω => blockSlice n k hk i ω.1)
          (fun ω => yBlockSlice n lenY k hk i (Y_final ω)) := by
      rw [condEntropy_pair_comm_right]
      exact condEntropy_pair_right_le μ _ _ _
    have hsub := condEntropy_fin_vec_le_sum μ (blockLen n k i.val)
      (fun ω => blockSlice n k hk i ω.1) (fun ω => yBlockSlice n lenY k hk i (Y_final ω))
    have hbit : ∀ j : Fin (blockLen n k i.val),
        condEntropy μ (fun ω => blockSlice n k hk i ω.1 j)
          (fun ω => yBlockSlice n lenY k hk i (Y_final ω)) ≤ binEntropy ε := by
      intro j
      let u : Fin n := ⟨blockStart n k i.val + j.val, by
        have hle : blockStart n k (i.val + 1) ≤ n :=
          blockStart_le_n (n := n) hk (show i.val + 1 ≤ k from i.isLt)
        have hj := j.isLt; unfold blockLen at hj; omega⟩
      let uY : Fin lenY := ⟨u.val, lt_of_lt_of_le u.isLt hlenY⟩
      have hu_blk : yBlockOf n lenY k hk uY = i := by
        unfold yBlockOf
        simp only [uY, u.isLt, ↓reduceDIte, Fin.ext_iff]
        have hj := j.isLt; unfold blockLen at hj
        exact (blockOf_eq_iff hk u.isLt).mpr (by dsimp only [u]; exact ⟨Nat.le_add_right _ _, by omega⟩)
      have hdet : condEntropy μ (fun ω => ω.1 u) (fun ω => yBlockSlice n lenY k hk i (Y_final ω)) ≤
          condEntropy μ (fun ω => ω.1 u) (fun ω => Y_final ω uY) :=
        condEntropy_le_of_det μ _ _ _ ⟨fun y => y uY, fun ω _ => by simp [yBlockSlice, hu_blk]⟩
      have hfano := fano_option_bool_coerce μ (fun ω => ω.1 u) (fun ω => Y_final ω uY)
      have hpe : μ.probEvent (fun ω => (Y_final ω uY).getD false ≠ ω.1 u) ≤ ε :=
        le_trans (μ.probEvent_mono fun ω _ h => by
          intro hsome; rw [hsome] at h; exact h rfl) (herr u)
      have hHle := binEntropy_mono_on_Icc (μ.probEvent_nonneg _) hpe hε_half
      exact le_trans hdet (le_trans hfano hHle)
    have hsum_bits : ∑ j : Fin (blockLen n k i.val),
        condEntropy μ (fun ω => blockSlice n k hk i ω.1 j)
          (fun ω => yBlockSlice n lenY k hk i (Y_final ω)) ≤
        (blockLen n k i.val : ℝ) * binEntropy ε := by
      calc ∑ j : Fin (blockLen n k i.val),
            condEntropy μ (fun ω => blockSlice n k hk i ω.1 j)
              (fun ω => yBlockSlice n lenY k hk i (Y_final ω))
          ≤ ∑ _j : Fin (blockLen n k i.val), binEntropy ε := Finset.sum_le_sum fun j _ => hbit j
        _ = (blockLen n k i.val : ℝ) * binEntropy ε := by simp
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hblk i
  rw [← Finset.mul_sum] at hsum
  have hlen : (∑ i : Fin k, (blockLen n k i.val : ℝ)) = (n : ℝ) := by
    exact_mod_cast sum_blockLen (n := n) hk
  rw [hlen] at hsum
  exact hsum

/-- **Sum of Crossing-Block Indicator Entropies (`condEntropy_indicator_block_sum`):**
if `L : Ω → Fin k` selects one active block per outcome and `mask i ω = if L ω = i then some (g i ω) else none`
where each `α i` has cardinality `≤ M` (`1 ≤ M`), then `∑ i : Fin k, H[mask i | L] ≤ log₂ M`. -/
theorem condEntropy_indicator_block_sum {Ω : Type*} [Fintype Ω] {k M : ℕ} (_hM : 1 ≤ M)
    (α : Fin k → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (μ : FinDist Ω) (L : Ω → Fin k) (g : (i : Fin k) → Ω → α i)
    (hcard : ∀ i : Fin k, Fintype.card (α i) ≤ M) :
    ∑ i : Fin k,
      condEntropy μ (fun ω => if L ω = i then some (g i ω) else none) L ≤ log2 (M : ℝ) := by
  have hterm : ∀ i : Fin k,
      condEntropy μ (fun ω => if L ω = i then some (g i ω) else none) L ≤
        (μ.map L).prob i * log2 (M : ℝ) := by
    intro i
    rw [condEntropy_eq_sum_condOn]
    have hpt : ∀ j : Fin k,
        (if hj : 0 < (μ.map L).prob j then
          (μ.map L).prob j *
            entropy (μ.condOn L j hj) (fun ω => if L ω = i then some (g i ω) else none)
        else 0) ≤
        if j = i then (μ.map L).prob i * log2 (M : ℝ) else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        split_ifs with hj
        · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hj)
          have hsupp : ∀ ω, 0 < (μ.condOn L j hj).prob ω →
              (if L ω = j then some (g j ω) else none) ∈
                (Finset.univ : Finset (α j)).image Option.some := by
            intro ω hω
            simp only [FinDist.condOn] at hω
            split_ifs at hω with hLj
            · simp only [hLj, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨g j ω, rfl⟩
            · exact absurd hω (lt_irrefl _)
          by_cases hne : (Finset.univ : Finset (α j)).Nonempty
          · have hle := entropy_le_log2_card (μ.condOn L j hj)
              (fun ω => if L ω = j then some (g j ω) else none)
              ((Finset.univ : Finset (α j)).image Option.some) (hne.image Option.some) hsupp
            have hcard_img : ((Finset.univ : Finset (α j)).image Option.some).card ≤ M := by
              rw [Finset.card_image_of_injective _ (Option.some_injective (α j)), Finset.card_univ]
              exact hcard j
            have hpos_img : (0 : ℝ) < (((Finset.univ : Finset (α j)).image Option.some).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr (hne.image Option.some))
            exact le_trans hle (log2_le_log2 hpos_img (Nat.cast_le.mpr hcard_img))
          · -- Empty α j contradicts 0 < (μ.map L).prob j since some ω has L ω = j!
            exfalso
            have hex : ∃ ω, L ω = j := by
              by_contra hall
              push Not at hall
              have hz : (μ.map L).prob j = 0 := by
                simp only [FinDist.map]
                exact Finset.sum_eq_zero fun ω _ => by simp [hall ω]
              linarith
            rcases hex with ⟨ω, _⟩
            exact hne ⟨g j ω, Finset.mem_univ _⟩
        · have hz : (μ.map L).prob j = 0 := le_antisymm (not_lt.mp hj) ((μ.map L).nonneg j)
          simp [hz]
      · simp only [hji, ↓reduceIte]
        split_ifs with hj
        · have hz : entropy (μ.condOn L j hj) (fun ω => if L ω = i then some (g i ω) else none) = 0 := by
            have hle := entropy_le_log2_card (μ.condOn L j hj)
              (fun ω => if L ω = i then some (g i ω) else none)
              {none} (Finset.singleton_nonempty none) (fun ω hω => by
                simp only [FinDist.condOn] at hω
                split_ifs at hω with hLj
                · simp [hLj, hji]
                · exact absurd hω (lt_irrefl _))
            simp only [Finset.card_singleton, Nat.cast_one, log2_one] at hle
            exact le_antisymm hle (entropy_nonneg _ _)
          simp [hz]
        · exact le_rfl
    calc ∑ j : Fin k, (if hj : 0 < (μ.map L).prob j then
            (μ.map L).prob j *
              entropy (μ.condOn L j hj) (fun ω => if L ω = i then some (g i ω) else none)
          else 0)
        ≤ ∑ j : Fin k, (if j = i then (μ.map L).prob i * log2 (M : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (μ.map L).prob i * log2 (M : ℝ) := by simp
  calc ∑ i : Fin k, condEntropy μ (fun ω => if L ω = i then some (g i ω) else none) L
      ≤ ∑ i : Fin k, (μ.map L).prob i * log2 (M : ℝ) := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin k, (μ.map L).prob i) * log2 (M : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = log2 (M : ℝ) := by rw [(μ.map L).sum_one, one_mul]

/-- **One-Pass Causal Gain Inequality (`condMutualInfo_factor_step_le`):**
if `Y_new` is a deterministic function of `(Mask, State, Y_old, D)`, then
`I[X : Y_new | D] - I[X : Y_old | D] ≤ H[Mask | D] + H[State]`. -/
theorem condMutualInfo_factor_step_le {Ω α β₁ β₂ γ₁ γ₂ δ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β₁] [Fintype β₂] [Fintype γ₁] [Fintype γ₂] [Fintype δ]
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂] [DecidableEq γ₁] [DecidableEq γ₂] [DecidableEq δ]
    (μ : FinDist Ω) (X : Ω → α) (Y_new : Ω → β₁) (Y_old : Ω → β₂)
    (Mask : Ω → γ₁) (State : Ω → γ₂) (D : Ω → δ)
    (hdet : ∃ f : ((γ₁ × γ₂) × β₂) × δ → β₁,
      ∀ ω, 0 < μ.prob ω → Y_new ω = f (((Mask ω, State ω), Y_old ω), D ω)) :
    condMutualInfo μ X Y_new D - condMutualInfo μ X Y_old D ≤
      condEntropy μ Mask D + entropy μ State := by
  have hdp := fact5_det_mutualInfo_le μ X (fun ω => ((Mask ω, State ω), Y_old ω)) D Y_new hdet
  have hch := condMutualInfo_pair_right μ X (fun ω => (Mask ω, State ω)) Y_old D
  have hle1 : condMutualInfo μ X (fun ω => (Mask ω, State ω)) (fun ω => (Y_old ω, D ω)) ≤
      condEntropy μ (fun ω => (Mask ω, State ω)) (fun ω => (Y_old ω, D ω)) :=
    condMutualInfo_le_condEntropy_right μ _ _ _
  have hpair := condEntropy_pair_eq_add μ Mask State (fun ω => (Y_old ω, D ω))
  have hcomm : condEntropy μ (fun ω => (Mask ω, State ω)) (fun ω => (Y_old ω, D ω)) =
      condEntropy μ Mask (fun ω => (Y_old ω, D ω)) +
        condEntropy μ State (fun ω => (Mask ω, (Y_old ω, D ω))) := by
    have hfun : (fun ω => (Mask ω, State ω)) =
        Equiv.prodComm γ₂ γ₁ ∘ fun ω => (State ω, Mask ω) := rfl
    rw [hfun, condEntropy_comp_equiv_left, condEntropy_pair_eq_add]
  have hm_le : condEntropy μ Mask (fun ω => (Y_old ω, D ω)) ≤ condEntropy μ Mask D :=
    condEntropy_pair_right_le μ Mask Y_old D
  have hs_le : condEntropy μ State (fun ω => (Mask ω, (Y_old ω, D ω))) ≤ entropy μ State :=
    condEntropy_le_entropy μ State _
  linarith

/-- Initial `PassState` at the start of pass `t`. -/
def initPassState {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) : PassState lenX lenY s :=
  let prev := runPasses P x r t.val (Nat.le_of_lt t.isLt)
  ⟨prev.1, 0, 0, prev.2.1, prev.2.2, fun _ => none, fun _ => none⟩

/-- Head bounds and exact sum for `passTrace P x r t τ`. -/
theorem passTrace_head_sum {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (τ : ℕ) :
    (passTrace P x r t τ).hx ≤ lenX ∧ (passTrace P x r t τ).hy ≤ lenY ∧
    (passTrace P x r t τ).hx + (passTrace P x r t τ).hy = min (lenX + lenY) τ := by
  have h := execSteps_head_sum P t r (initPassState P x r t) (Nat.zero_le _) (Nat.zero_le _) τ
  exact ⟨h.1, h.2.1, by simpa [passTrace, initPassState] using h.2.2.2.2⟩

/-- Crossing block `L_t ∈ Fin k` at step `n` (where `hx + hy = n` holds for any `lenX, lenY ≥ n`). -/
def crossBlock {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    {k : ℕ} (hk : 0 < k) (x : Fin n → Bool) (r : Rand) (t : Fin p) : Fin k :=
  let c := (passTrace P x r t n).hx
  if h : c < n then ⟨blockOf n k c, blockOf_lt hk h⟩ else ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩

/-- Exact head sum at step `n`: `(passTrace P x r t n).hx + (passTrace P x r t n).hy = n`. -/
theorem passTrace_n_head_sum {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) :
    (passTrace P x r t n).hx + (passTrace P x r t n).hy = n := by
  have h1 := (passTrace_head_sum P x r t n).2.2
  have hX := P.hlenX
  have hY := P.hlenY
  omega

/-- First step where `hy` reaches target `target ≤ lenY` during pass `t`. -/
def hitYStep {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (target : ℕ) : ℕ :=
  firstHit (lenX + lenY) (fun τ => decide (target ≤ (passTrace P x r t τ).hy))

/-- Exact hitting properties of `hitYStep`: reaches `target` exactly at `τ ≤ lenX + lenY`. -/
theorem hitYStep_spec {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) {target : ℕ} (ht : target ≤ lenY) :
    hitYStep P x r t target ≤ lenX + lenY ∧
    (passTrace P x r t (hitYStep P x r t target)).hy = target ∧
    ∀ τ ≤ lenX + lenY, target ≤ (passTrace P x r t τ).hy → hitYStep P x r t target ≤ τ := by
  let pred : ℕ → Bool := fun τ => decide (target ≤ (passTrace P x r t τ).hy)
  have hfn : (passTrace P x r t (lenX + lenY)).hy = lenY := (passTrace_end_heads P x r t).2
  have hM : pred (lenX + lenY) = true := by simp [pred, hfn, ht]
  have hspec := firstHit_spec (lenX + lenY) pred hM
  have hstep : ∀ τ, τ < lenX + lenY →
      (passTrace P x r t (τ + 1)).hy ≤ (passTrace P x r t τ).hy + 1 := by
    intro τ _
    have hha := passTrace_head_sum P x r t τ
    have hm := microStep_heads P t r (passTrace P x r t τ) hha.1 hha.2.1
    have hsucc : passTrace P x r t (τ + 1) = microStep P t r (passTrace P x r t τ) := by
      unfold passTrace; rw [execSteps_add]; rfl
    rw [hsucc]; omega
  have hge_hit : target ≤ (passTrace P x r t (hitYStep P x r t target)).hy :=
    of_decide_eq_true hspec.2.1
  have hle_hit : (passTrace P x r t (hitYStep P x r t target)).hy ≤ target := by
    cases h0 : hitYStep P x r t target with
    | zero =>
        have : (passTrace P x r t 0).hy = 0 := rfl
        omega
    | succ m =>
        have hlt : m < hitYStep P x r t target := by omega
        have hfalse : pred m = false := hspec.2.2 m hlt
        have hmlt : (passTrace P x r t m).hy < target := by
          have : ¬ (target ≤ (passTrace P x r t m).hy) := of_decide_eq_false hfalse
          omega
        have hle_m : m + 1 ≤ lenX + lenY := by
          have h1 : hitYStep P x r t target ≤ lenX + lenY := hspec.1
          omega
        have hs := hstep m (by omega)
        omega
  refine ⟨hspec.1, le_antisymm hle_hit hge_hit, fun τ _ hge => ?_⟩
  by_contra hlt
  have hlt' : τ < hitYStep P x r t target := not_le.mp hlt
  have hfalse : pred τ = false := hspec.2.2 τ hlt'
  have : ¬ (target ≤ (passTrace P x r t τ).hy) := of_decide_eq_false hfalse
  exact this hge

/-- Safe `RO/RW` block-entry step: `hitYStep (yBlockStart i)` for `L_t < i` and
`max n (hitYStep (yBlockStart i))` for `i < L_t`, ensuring `hy = yBlockStart i` and `X` avoids `B_i`. -/
def roRwStartStep {n lenY p s k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .RW n n lenY p s Rand) (hk : 0 < k)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (i : Fin k) : ℕ :=
  let h0 := hitYStep P x r t (yBlockStart n k i)
  if i.val < (crossBlock P hk x r t).val then max n h0 else h0

/-- Bottleneck state `(M, hx) ∈ Fin (2 ^ s) × Fin (n + 1)` at `roRwStartStep` (expansion-free!). -/
def roRwState {n lenY p s k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .RW n n lenY p s Rand) (hk : 0 < k)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (i : Fin k) : Fin (2 ^ s) × Fin (n + 1) :=
  let τ := roRwStartStep P hk x r t i
  ((passTrace P x r t τ).mem,
   ⟨(passTrace P x r t τ).hx, Nat.lt_succ_of_le (passTrace_head_sum P x r t τ).1⟩)

/-- **`RO/RW` Block Causal Locality (`roRw_block_causal_dep`):**
for any non-crossing block `i ≠ crossBlock`, `Y^t_i` is uniquely determined by
`(roRwState, Y^{t-1}_i, X_{-i}, R)` regardless of arbitrary output expansion `lenY ≥ n`. -/
theorem roRw_block_causal_dep {n lenY p s k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .RW n n lenY p s Rand) (hk : 0 < k) (hkn : k ≤ n)
    (t : Fin p) (i : Fin k)
    {x₁ x₂ : Fin n → Bool} {r : Rand}
    (hL₁ : crossBlock P hk x₁ r t ≠ i)
    (hL_eq : crossBlock P hk x₁ r t = crossBlock P hk x₂ r t)
    (hstate : roRwState P hk x₁ r t i = roRwState P hk x₂ r t i)
    (hYprev : yBlockSlice n lenY k hk i (runPasses P x₁ r t.val (Nat.le_of_lt t.isLt)).2.2 =
      yBlockSlice n lenY k hk i (runPasses P x₂ r t.val (Nat.le_of_lt t.isLt)).2.2)
    (hXother : otherBlocks n k i x₁ = otherBlocks n k i x₂) :
    yBlockSlice n lenY k hk i (runPasses P x₁ r (t.val + 1) t.isLt).2.2 =
      yBlockSlice n lenY k hk i (runPasses P x₂ r (t.val + 1) t.isLt).2.2 := by
  have hyS_le : yBlockStart n k i ≤ lenY := le_trans (Nat.sub_le _ _) P.hlenY
  have hyE_le : yBlockEnd n lenY k i ≤ lenY := by
    unfold yBlockEnd
    split_ifs
    · exact le_rfl
    · exact le_trans (Nat.sub_le _ _) P.hlenY
  have hyS_le_E : yBlockStart n k i ≤ yBlockEnd n lenY k i := by
    unfold yBlockStart yBlockEnd
    split_ifs
    · exact le_trans (Nat.sub_le _ _) P.hlenY
    · exact Nat.sub_le_sub_left (blockStart_mono (Nat.le_succ _)) n
  -- Verify hy = yBlockStart i and τ ≤ n + lenY for both x₁ and x₂
  have hstart_props : ∀ x : Fin n → Bool, crossBlock P hk x r t ≠ i →
      let τs := roRwStartStep P hk x r t i
      let τe := hitYStep P x r t (yBlockEnd n lenY k i)
      τs ≤ τe ∧ τe ≤ n + lenY ∧
      (passTrace P x r t τs).hy = yBlockStart n k i ∧
      (passTrace P x r t τe).hy = yBlockEnd n lenY k i ∧
      ∀ u : Fin n, (passTrace P x r t τs).hx ≤ u.val → u.val < (passTrace P x r t τe).hx →
        blockOf n k u.val ≠ i.val := by
    intro x hLne
    have hhs := hitYStep_spec P x r t hyS_le
    have hhe := hitYStep_spec P x r t hyE_le
    have hnsum := passTrace_n_head_sum P x r t
    have hmono_hy : ∀ a b, a ≤ b → (passTrace P x r t a).hy ≤ (passTrace P x r t b).hy := by
      intro a b hab
      rw [show b = a + (b - a) by omega]
      unfold passTrace; rw [execSteps_add]
      have hha := passTrace_head_sum P x r t a
      exact (execSteps_head_sum P t r (passTrace P x r t a) hha.1 hha.2.1 (b - a)).2.2.2.1
    have hmono_hx : ∀ a b, a ≤ b → (passTrace P x r t a).hx ≤ (passTrace P x r t b).hx := by
      intro a b hab
      rw [show b = a + (b - a) by omega]
      unfold passTrace; rw [execSteps_add]
      have hha := passTrace_head_sum P x r t a
      exact (execSteps_head_sum P t r (passTrace P x r t a) hha.1 hha.2.1 (b - a)).2.2.1
    have hhs_le_he : hitYStep P x r t (yBlockStart n k i) ≤ hitYStep P x r t (yBlockEnd n lenY k i) :=
      hhs.2.2 _ hhe.1 (by rw [hhe.2.1]; exact hyS_le_E)
    dsimp only [roRwStartStep]
    by_cases hilt : i.val < (crossBlock P hk x r t).val
    · simp only [hilt, ↓reduceIte]
      have hc_ge : blockStart n k (i.val + 1) ≤ (passTrace P x r t n).hx := by
        unfold crossBlock at hilt
        dsimp only at hilt
        split_ifs at hilt with hcn
        · have hle := (blockOf_eq_iff hk hcn).mp rfl
          exact le_trans (blockStart_mono hilt) hle.1
        · have hce : (passTrace P x r t n).hx = n := by
            have := (passTrace_head_sum P x r t n).1; omega
          rw [hce]; exact blockStart_le_n hk i.isLt
      have hny_le : (passTrace P x r t n).hy ≤ yBlockStart n k i := by
        unfold yBlockStart; omega
      have hτs_hy : (passTrace P x r t (max n (hitYStep P x r t (yBlockStart n k i)))).hy =
          yBlockStart n k i := by
        by_cases hle : n ≤ hitYStep P x r t (yBlockStart n k i)
        · rw [max_eq_right hle]; exact hhs.2.1
        · rw [max_eq_left (le_of_lt (not_le.mp hle))]
          have hge : yBlockStart n k i ≤ (passTrace P x r t n).hy := by
            rw [← hhs.2.1]; exact hmono_hy _ _ (le_of_lt (not_le.mp hle))
          omega
      have hn_le_he : n ≤ hitYStep P x r t (yBlockEnd n lenY k i) := by
        by_contra hlt
        have hlt' : hitYStep P x r t (yBlockEnd n lenY k i) < n := not_le.mp hlt
        have h1 : yBlockEnd n lenY k i ≤ (passTrace P x r t n).hy := by
          rw [← hhe.2.1]; exact hmono_hy _ _ (le_of_lt hlt')
        have h2 : yBlockStart n k i < yBlockEnd n lenY k i := by
          have hbs_lt : blockStart n k i.val < blockStart n k (i.val + 1) := by
            unfold blockStart
            have h1 : (i.val + 1) * n = i.val * n + n := by ring
            have h2 := Nat.div_add_mod (i.val * n) k
            have hr := Nat.mod_lt (i.val * n) hk
            rw [h1]
            have hstep : i.val * n / k < (i.val * n + n) / k ↔
                (i.val * n / k + 1) * k ≤ i.val * n + n :=
              Nat.succ_le_iff.symm.trans (Nat.le_div_iff_mul_le hk)
            rw [hstep]
            have : (i.val * n / k + 1) * k = k * (i.val * n / k) + k := by ring
            omega
          have hbs1 : blockStart n k (i.val + 1) ≤ n := blockStart_le_n hk i.isLt
          have hlenY := P.hlenY
          unfold yBlockStart yBlockEnd
          split_ifs <;> omega
        omega
      refine ⟨max_le hn_le_he hhs_le_he, hhe.1, hτs_hy, hhe.2.1, fun u hu1 _ hbo => ?_⟩
      have hge_c : (passTrace P x r t n).hx ≤ (passTrace P x r t (max n (hitYStep P x r t (yBlockStart n k i)))).hx :=
        hmono_hx _ _ (le_max_left _ _)
      have hint := (blockOf_eq_iff hk u.isLt).mp hbo
      omega
    · simp only [hilt, ↓reduceIte]
      have hLlt : (crossBlock P hk x r t).val < i.val := by
        have hne : (crossBlock P hk x r t).val ≠ i.val := fun h => hLne (Fin.ext h)
        omega
      have hc_lt : (passTrace P x r t n).hx < blockStart n k i.val := by
        unfold crossBlock at hLlt
        dsimp only at hLlt
        split_ifs at hLlt with hcn
        · have hhi := ((blockOf_eq_iff hk hcn).mp rfl).2
          exact lt_of_lt_of_le hhi (blockStart_mono hLlt)
        · dsimp only at hLlt; have := i.isLt; omega
      have hi_pos : i.val ≠ 0 := by omega
      have hbs_le : blockStart n k i.val ≤ n := blockStart_le_n hk (Nat.le_of_lt i.isLt)
      have hny_gt : yBlockEnd n lenY k i < (passTrace P x r t n).hy := by
        unfold yBlockEnd; simp only [hi_pos, ↓reduceIte]; omega
      have hhe_le_n : hitYStep P x r t (yBlockEnd n lenY k i) ≤ n :=
        hhe.2.2 n (Nat.le_add_right n lenY) (le_of_lt hny_gt)
      refine ⟨hhs_le_he, hhe.1, hhs.2.1, hhe.2.1, fun u _ hu2 hbo => ?_⟩
      have hle_c : (passTrace P x r t (hitYStep P x r t (yBlockEnd n lenY k i))).hx ≤
          (passTrace P x r t n).hx := hmono_hx _ _ hhe_le_n
      have hint := (blockOf_eq_iff hk u.isLt).mp hbo
      omega
  have hp1 := hstart_props x₁ hL₁
  have hp2 := hstart_props x₂ (hL_eq ▸ hL₁)
  set τs₁ := roRwStartStep P hk x₁ r t i
  set τs₂ := roRwStartStep P hk x₂ r t i
  set τe₁ := hitYStep P x₁ r t (yBlockEnd n lenY k i)
  have hmem_eq : (passTrace P x₁ r t τs₁).mem = (passTrace P x₂ r t τs₂).mem :=
    congrArg Prod.fst hstate
  have hhx_eq : (passTrace P x₁ r t τs₁).hx = (passTrace P x₂ r t τs₂).hx :=
    congrArg (fun p => p.2.val) hstate
  have hhy_eq : (passTrace P x₁ r t τs₁).hy = (passTrace P x₂ r t τs₂).hy := by
    rw [hp1.2.2.1, hp2.2.2.1]
  have hτs_eq : τs₁ = τs₂ := by
    have h1 := (passTrace_head_sum P x₁ r t τs₁).2.2
    have h2 := (passTrace_head_sum P x₂ r t τs₂).2.2
    have hle1 : τs₁ ≤ n + lenY := le_trans hp1.1 hp1.2.1
    have hle2 : τs₂ ≤ n + lenY := le_trans hp2.1 hp2.2.1
    omega
  -- Before τs₁ (= τs₂), Y never entered Y-block i, so yTape = Y^{t-1}_i and zWrites = none on Y-block i!
  have hY_at_s : ∀ v : Fin lenY, yBlockOf n lenY k hk v = i →
      (passTrace P x₁ r t τs₁).yTape v = (passTrace P x₂ r t τs₂).yTape v ∧
      (passTrace P x₁ r t τs₁).zWrites v = (passTrace P x₂ r t τs₂).zWrites v := by
    intro v hv
    have hunc : ∀ x : Fin n → Bool, ∀ τ, (passTrace P x r t τ).hy = yBlockStart n k i →
        (passTrace P x r t τ).yTape v = (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2 v ∧
        (passTrace P x r t τ).zWrites v = none := by
      intro x τ hhy_s
      unfold passTrace
      refine (execSteps_unchanged_outside P t r τ (initPassState P x r t)
        (Nat.zero_le _) (Nat.zero_le _)).2 v ?_
      intro hy hhy _ hlt heq_cell
      change hy < (passTrace P x r t τ).hy at hlt
      rw [hhy_s] at hlt
      have hin := (yCellOf_in_yBlock_iff hk P.hlenY i hy hhy).mpr (heq_cell ▸ hv)
      omega
    have hu1 := hunc x₁ τs₁ hp1.2.2.1
    have hu2 := hunc x₂ τs₂ hp2.2.2.1
    refine ⟨?_, by rw [hu1.2, hu2.2]⟩
    rw [hu1.1, hu2.1]
    have hpt := congrFun hYprev v
    simpa [yBlockSlice, hv] using hpt
  -- Run execSteps_local_congr for δ = τe₁ - τs₁ steps!
  set δ := τe₁ - τs₁
  have hτe_eq : τs₁ + δ = τe₁ := by omega
  have hloc := execSteps_local_congr P t r (fun v => yBlockOf n lenY k hk v = i) δ
    (passTrace P x₁ r t τs₁) (passTrace P x₂ r t τs₂)
    (passTrace_head_sum P x₁ r t τs₁).1
    (passTrace_head_sum P x₁ r t τs₁).2.1
    hmem_eq hhx_eq hhy_eq
    (fun u hu1 hu2 => by
      have hu2' : u.val < (passTrace P x₁ r t τe₁).hx := by
        simpa [passTrace, ← execSteps_add, hτe_eq] using hu2
      have hne := hp1.2.2.2.2 u hu1 hu2'
      have hx1 : (passTrace P x₁ r t τs₁).xTape = initXTape x₁ := by
        unfold passTrace; rw [execSteps_xTape_RO, runPasses_xTape_RO]
      have hx2 : (passTrace P x₂ r t τs₂).xTape = initXTape x₂ := by
        unfold passTrace; rw [execSteps_xTape_RO, runPasses_xTape_RO]
      rw [hx1, hx2]
      have hpt := congrFun hXother u
      simp only [otherBlocks, hne, ↓reduceIte] at hpt
      simp only [initXTape, u.isLt, ↓reduceDIte]
      exact hpt)
    (fun _ hy hhy hge hlt => by
      have hhy1 : (execSteps P t r δ (passTrace P x₁ r t τs₁)).hy = yBlockEnd n lenY k i := by
        have : execSteps P t r δ (passTrace P x₁ r t τs₁) = passTrace P x₁ r t τe₁ := by
          unfold passTrace; rw [← execSteps_add, hτe_eq]
        rw [this]; exact hp1.2.2.2.1
      rw [hp1.2.2.1] at hge; rw [hhy1] at hlt
      exact (hY_at_s _ ((yCellOf_in_yBlock_iff hk P.hlenY i hy hhy).mp ⟨hge, hlt⟩)).1)
    hY_at_s
  -- After τe₁ = τs₁ + δ = τs₂ + δ, both executions have hy = yBlockEnd i, so Y-block i never changes again!
  funext v
  unfold yBlockSlice
  by_cases hv : yBlockOf n lenY k hk v = i
  · simp only [hv, ↓reduceIte]
    have hfin : ∀ x : Fin n → Bool,
        (passTrace P x r t τe₁).hy = yBlockEnd n lenY k i →
        (runPasses P x r (t.val + 1) t.isLt).2.2 v = (passTrace P x r t τe₁).yTape v := by
      intro x hhy_e
      have hstep_pass : (runPasses P x r (t.val + 1) t.isLt).2.2 =
          (passTrace P x r t (n + lenY)).yTape := rfl
      rw [hstep_pass]
      have hsplit : n + lenY = τe₁ + (n + lenY - τe₁) := by have := hp1.2.1; omega
      unfold passTrace; rw [hsplit, execSteps_add]
      have hhe := passTrace_head_sum P x r t τe₁
      refine ((execSteps_unchanged_outside P t r (n + lenY - τe₁) (passTrace P x r t τe₁)
        hhe.1 hhe.2.1).2 v ?_).1
      intro hy hhy hge _ heq_cell
      change (passTrace P x r t τe₁).hy ≤ hy at hge
      rw [hhy_e] at hge
      have hin := (yCellOf_in_yBlock_iff hk P.hlenY i hy hhy).mpr (heq_cell ▸ hv)
      omega
    have hhy2_e : (passTrace P x₂ r t τe₁).hy = yBlockEnd n lenY k i := by
      have h1 : passTrace P x₂ r t τe₁ = execSteps P t r δ (passTrace P x₂ r t τs₂) := by
        unfold passTrace; rw [← hτs_eq, ← execSteps_add, hτe_eq]
      have h2 : passTrace P x₁ r t τe₁ = execSteps P t r δ (passTrace P x₁ r t τs₁) := by
        unfold passTrace; rw [← execSteps_add, hτe_eq]
      rw [h1, ← hloc.2.2.1, ← h2]
      exact hp1.2.2.2.1
    rw [hfin x₁ hp1.2.2.2.1, hfin x₂ hhy2_e]
    have h1 : passTrace P x₁ r t τe₁ = execSteps P t r δ (passTrace P x₁ r t τs₁) := by
      unfold passTrace; rw [← execSteps_add, hτe_eq]
    have h2 : passTrace P x₂ r t τe₁ = execSteps P t r δ (passTrace P x₂ r t τs₂) := by
      unfold passTrace; rw [← hτs_eq, ← execSteps_add, hτe_eq]
    rw [h1, h2]
    exact (hloc.2.2.2.2 v hv).1
  · simp [hv]

/-- **FJM '14 `Theorem 10` Block-Level Information Bound (`fjm14_theorem10_ro_rw_block_bound`):**
for any `p`-pass `RO/RW` protocol with arbitrary output length `lenY ≥ n` (`λ`-expansion),
error `≤ ε ≤ 1 / 2`, and `1 ≤ k ≤ n` blocks:
`(1 - H₂(ε)) * n ≤ p * (maxBlockLen n k + k * (s + log₂(n + 1)) + 2 * k * log₂ k)`
(retaining the exact `+2 k log₂ k` factor from applying `Fact 11` twice). -/
theorem fjm14_theorem10_ro_rw_block_bound {n lenY p s k : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .RW n n lenY p s Rand)
    (hk : 0 < k) (hkn : k ≤ n) (μR : FinDist Rand)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (herr : ∀ u : Fin n,
      (protoDist n μR).probEvent
        (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2 ⟨u.val, lt_of_lt_of_le u.isLt P.hlenY⟩ ≠
          some (ω.1 u)) ≤ ε) :
    (1 - binEntropy ε) * (n : ℝ) ≤
      (p : ℝ) * ((maxBlockLen n k : ℝ) + (k : ℝ) * ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) +
        2 * (k : ℝ) * log2 (k : ℝ)) := by
  let μ := protoDist n μR
  -- Per-pass mutual information gain
  have hpass : ∀ t : Fin p,
      ∑ i : Fin k,
        (condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
            (fun ω => yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 (t.val + 1) t.isLt).2.2)
            (fun ω => (otherBlocks n k i ω.1, ω.2)) -
          condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
            (fun ω => yBlockSlice n lenY k hk i
              (runPasses P ω.1 ω.2 t.val (Nat.le_of_lt t.isLt)).2.2)
            (fun ω => (otherBlocks n k i ω.1, ω.2))) ≤
        (maxBlockLen n k : ℝ) + (k : ℝ) * ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) +
          2 * (k : ℝ) * log2 (k : ℝ) := by
    intro t
    let L : (Fin n → Bool) × Rand → Fin k := fun ω => crossBlock P hk ω.1 ω.2 t
    have hstep_i : ∀ i : Fin k,
        condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
            (fun ω => yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 (t.val + 1) t.isLt).2.2)
            (fun ω => (otherBlocks n k i ω.1, ω.2)) -
          condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
            (fun ω => yBlockSlice n lenY k hk i
              (runPasses P ω.1 ω.2 t.val (Nat.le_of_lt t.isLt)).2.2)
            (fun ω => (otherBlocks n k i ω.1, ω.2)) ≤
        condEntropy μ (fun ω => if L ω = i then some (blockSlice n k hk i ω.1) else none) L +
          ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) + 2 * log2 (k : ℝ) := by
      intro i
      let D : (Fin n → Bool) × Rand → Fin k × (Fin n → Option Bool) × Rand :=
        fun ω => (L ω, (otherBlocks n k i ω.1, ω.2))
      let Mask : (Fin n → Bool) × Rand → Option (Fin (blockLen n k i.val) → Bool) :=
        fun ω => if L ω = i then some (blockSlice n k hk i ω.1) else none
      let State : (Fin n → Bool) × Rand → Fin (2 ^ s) × Fin (n + 1) :=
        fun ω => roRwState P hk ω.1 ω.2 t i
      let Ynew := fun ω : (Fin n → Bool) × Rand =>
        yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 (t.val + 1) t.isLt).2.2
      let Yold := fun ω : (Fin n → Bool) × Rand =>
        yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 t.val (Nat.le_of_lt t.isLt)).2.2
      have hfac := exists_factor_of_congr (fun _ => True)
        (fun ω => (((Mask ω, State ω), Yold ω), D ω)) Ynew (by
          intro ω₁ ω₂ _ _ heq
          have hM : Mask ω₁ = Mask ω₂ := congrArg (fun p => p.1.1.1) heq
          have hS : State ω₁ = State ω₂ := congrArg (fun p => p.1.1.2) heq
          have hYo : Yold ω₁ = Yold ω₂ := congrArg (fun p => p.1.2) heq
          have hL : L ω₁ = L ω₂ := congrArg (fun p => p.2.1) heq
          have hXo : otherBlocks n k i ω₁.1 = otherBlocks n k i ω₂.1 :=
            congrArg (fun p => p.2.2.1) heq
          have hr : ω₁.2 = ω₂.2 := congrArg (fun p => p.2.2.2) heq
          by_cases hLi : L ω₁ = i
          · have hLi2 : L ω₂ = i := hL.symm.trans hLi
            simp only [Mask, hLi, hLi2, ↓reduceIte] at hM
            have hbx : blockSlice n k hk i ω₁.1 = blockSlice n k hk i ω₂.1 := Option.some.inj hM
            have hx : ω₁.1 = ω₂.1 := eq_of_blockSlice_otherBlocks_eq hk i hbx hXo
            have hω : ω₁ = ω₂ := Prod.ext hx hr
            rw [hω]
          · rcases ω₁ with ⟨x₁, r₁⟩; rcases ω₂ with ⟨x₂, r₂⟩
            dsimp only at hr; subst hr
            exact roRw_block_causal_dep P hk hkn t i hLi hL hS hYo hXo)
      rcases hfac with ⟨f, hf⟩
      have hgain := condMutualInfo_factor_step_le μ (fun ω => blockSlice n k hk i ω.1)
        Ynew Yold Mask State D ⟨f, fun ω _ => hf ω trivial⟩
      have hmask_le : condEntropy μ Mask D ≤ condEntropy μ Mask L := by
        rw [show D = fun ω => (L ω, (otherBlocks n k i ω.1, ω.2)) from rfl]
        rw [condEntropy_pair_comm_right]
        exact condEntropy_pair_right_le μ Mask _ L
      have hstate_le : entropy μ State ≤ (s : ℝ) + log2 ((n + 1 : ℕ) : ℝ) := by
        have hc := entropy_le_log2_card μ State Finset.univ Finset.univ_nonempty
          (fun _ _ => Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmul : log2 (((2 ^ s * (n + 1) : ℕ) : ℝ)) = (s : ℝ) + log2 ((n + 1 : ℕ) : ℝ) := by
          have hcast : ((2 ^ s * (n + 1) : ℕ) : ℝ) = (2 : ℝ) ^ s * ((n : ℝ) + 1) := by push_cast; ring
          have hcast2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [hcast, hcast2, log2_mul (ne_of_gt hpos1) (ne_of_gt hpos2), log2_pow, log2_two, mul_one]
        linarith
      have hf11_new := (fact11_condMutualInfo_bounds μ (fun ω => blockSlice n k hk i ω.1)
        Ynew L (fun ω => (otherBlocks n k i ω.1, ω.2))).1
      have hf11_old := (fact11_condMutualInfo_bounds μ (fun ω => blockSlice n k hk i ω.1)
        Yold L (fun ω => (otherBlocks n k i ω.1, ω.2))).2
      have hHL : condEntropy μ L (fun ω => (otherBlocks n k i ω.1, ω.2)) ≤ log2 (k : ℝ) := by
        refine le_trans (condEntropy_le_entropy μ L _) ?_
        have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        have hc := entropy_le_log2_card μ L Finset.univ Finset.univ_nonempty
          (fun _ _ => Finset.mem_univ _)
        simpa [Finset.card_univ, Fintype.card_fin] using hc
      linarith
    have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hstep_i i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_i
    have hind := condEntropy_indicator_block_sum (M := 2 ^ maxBlockLen n k)
      (Nat.one_le_pow _ _ (by norm_num))
      (fun i => Fin (blockLen n k i.val) → Bool) μ L
      (fun i ω => blockSlice n k hk i ω.1)
      (fun i => by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by norm_num) (blockLen_le_maxBlockLen hk i.val))
    have hlogM : log2 ((2 ^ maxBlockLen n k : ℕ) : ℝ) = (maxBlockLen n k : ℝ) := by
      push_cast; rw [log2_pow, log2_two, mul_one]
    rw [hlogM] at hind
    linarith
  -- Telescope across t = 0 .. p - 1
  have htele : ∀ m (hm : m ≤ p),
      ∑ i : Fin k,
        condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
          (fun ω => yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 m hm).2.2)
          (fun ω => (otherBlocks n k i ω.1, ω.2)) ≤
      (m : ℝ) * ((maxBlockLen n k : ℝ) + (k : ℝ) * ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) +
        2 * (k : ℝ) * log2 (k : ℝ)) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hz : ∀ i : Fin k,
            condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
              (fun ω => yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 0 (Nat.zero_le p)).2.2)
              (fun ω => (otherBlocks n k i ω.1, ω.2)) = 0 := by
          intro i
          have hle := condMutualInfo_le_entropy_right μ (fun ω => blockSlice n k hk i ω.1)
            (fun ω => yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 0 (Nat.zero_le p)).2.2)
            (fun ω => (otherBlocks n k i ω.1, ω.2))
          have h0 : entropy μ (fun ω =>
              yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 0 (Nat.zero_le p)).2.2) = 0 := by
            have h1 := entropy_le_log2_card μ
              (fun ω => yBlockSlice n lenY k hk i (runPasses P ω.1 ω.2 0 (Nat.zero_le p)).2.2)
              ({fun _ : Fin lenY => (none : Option Bool)} : Finset (Fin lenY → Option Bool))
              (Finset.singleton_nonempty _)
              (fun ω _ => Finset.mem_singleton.mpr (by
                funext u; simp [yBlockSlice, runPasses]))
            simp only [Finset.card_singleton, Nat.cast_one, log2_one] at h1
            exact le_antisymm h1 (entropy_nonneg _ _)
          exact le_antisymm (by linarith) (condMutualInfo_nonneg _ _ _ _)
        simp [hz]
    | succ m ih =>
        intro hm
        have hstep := hpass ⟨m, hm⟩
        rw [Finset.sum_sub_distrib] at hstep
        have ihm := ih (Nat.le_of_lt hm)
        have hcast : ((m + 1 : ℕ) : ℝ) *
            ((maxBlockLen n k : ℝ) + (k : ℝ) * ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) +
              2 * (k : ℝ) * log2 (k : ℝ)) =
            (m : ℝ) * ((maxBlockLen n k : ℝ) + (k : ℝ) * ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) +
              2 * (k : ℝ) * log2 (k : ℝ)) +
            ((maxBlockLen n k : ℝ) + (k : ℝ) * ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) +
              2 * (k : ℝ) * log2 (k : ℝ)) := by push_cast; ring
        linarith [hstep, ihm, hcast]
  have htop := htele p le_rfl
  have hbot := block_fano_sum_lb hk P.hlenY μR
    (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2) hε0 hε_half herr
  linarith

/-- **FJM '14 Unconditional `Theorem 10` (`RO/RW` `Ω(n / p²)` Lower Bound, `fjm14_theorem10_ro_rw_lb`):**
for every `p`-pass (`p ≥ 1`) randomized `RO/RW` reversal protocol with arbitrary output expansion
`lenY ≥ n` and per-bit error `≤ ε ≤ 1 / 3`, letting `S_eff = max s ⌈log₂(n + 1)⌉`, we have
`n ≤ 32400 * p² * S_eff` (no unproved `s ≥ log₂ n` assumption required!). -/
theorem fjm14_theorem10_ro_rw_lb {n lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RO .RW n n lenY p s Rand) (hp : 1 ≤ p) (μR : FinDist Rand)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (herr : ∀ u : Fin n,
      (protoDist n μR).probEvent
        (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2 ⟨u.val, lt_of_lt_of_le u.isLt P.hlenY⟩ ≠
          some (ω.1 u)) ≤ ε) :
    (n : ℝ) ≤ 32400 * (p : ℝ) ^ 2 * (max s (Nat.clog 2 (n + 1)) : ℝ) := by
  set S_eff : ℕ := max s (Nat.clog 2 (n + 1))
  rw [← Nat.cast_max]
  change (n : ℝ) ≤ 32400 * (p : ℝ) ^ 2 * (S_eff : ℝ)
  by_cases hS0 : S_eff = 0
  · have hcl : Nat.clog 2 (n + 1) = 0 := by omega
    have hn1 : n + 1 ≤ 1 := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)
      rw [hcl] at this; simpa using this
    have hn0 : n = 0 := by omega
    simp only [hn0, Nat.cast_zero]
    positivity
  · have hS_pos : 1 ≤ S_eff := Nat.pos_of_ne_zero hS0
    by_cases hbig : n ≤ 4 * S_eff
    · have h1 : (n : ℝ) ≤ 4 * (S_eff : ℝ) := by exact_mod_cast hbig
      have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        nlinarith
      have hS_nn : (0 : ℝ) ≤ (S_eff : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hlt : 4 * S_eff < n := not_le.mp hbig
      set d : ℕ := 4 * S_eff
      have hd_pos : 0 < d := by omega
      have hq_pos : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
      set k : ℕ := Nat.sqrt (n / d)
      have hk_pos : 1 ≤ k := by
        have := Nat.le_sqrt.mpr (show 1 * 1 ≤ n / d by omega); exact this
      have hk_sq_le : k * k ≤ n / d := Nat.sqrt_le (n / d)
      have hk_sq_gt : n / d < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n / d)
      have h4k_sq : 4 * k * k * S_eff ≤ n := by
        have hmul := Nat.mul_le_mul_right d hk_sq_le
        have hdiv := Nat.div_mul_le_self n d
        have : 4 * k * k * S_eff = k * k * d := by dsimp only [d]; ring
        omega
      have hn_lt_16 : n < 16 * k * k * S_eff := by
        have h1 : (k + 1) * (k + 1) ≤ 4 * k * k := by nlinarith
        have hq_lt : n / d < 4 * k * k := lt_of_lt_of_le hk_sq_gt h1
        have hdiv := Nat.div_add_mod n d
        have hmod := Nat.mod_lt n hd_pos
        have h2 : (n / d + 1) * d ≤ 4 * k * k * d := Nat.mul_le_mul_right d hq_lt
        have h3 : 4 * k * k * d = 16 * k * k * S_eff := by dsimp only [d]; ring
        nlinarith
      have hkn : k ≤ n := by nlinarith
      have hblk := fjm14_theorem10_ro_rw_block_bound P hk_pos hkn μR hε0 (by linarith) herr
      have hH : binEntropy ε ≤ 14 / 15 :=
        le_trans (binEntropy_mono_on_Icc hε0 hε1 (by norm_num)) binEntropy_one_third_le
      have hlog_n1 : log2 ((n + 1 : ℕ) : ℝ) ≤ (S_eff : ℝ) := by
        have hpow : (n + 1 : ℕ) ≤ 2 ^ Nat.clog 2 (n + 1) :=
          Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)
        have hpowR : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by exact_mod_cast hpow
        have hl := log2_le_log2 (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hpowR
        rw [log2_pow, log2_two, mul_one] at hl
        have hle : (Nat.clog 2 (n + 1) : ℝ) ≤ (S_eff : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith
      have hlog_k : log2 (k : ℝ) ≤ (S_eff : ℝ) := by
        have hle : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ n + 1 by omega)
        exact le_trans (log2_le_log2 (Nat.cast_pos.mpr hk_pos) hle) hlog_n1
      have hs_le : (s : ℝ) ≤ (S_eff : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have hmax_le := maxBlockLen_cast_le (n := n) hk_pos
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le_nk : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_posR).mpr (Nat.cast_le.mpr hkn)
      have h4kS_le : 4 * (k : ℝ) * (S_eff : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_posR]
        have : (4 * (k : ℝ) * (S_eff : ℝ)) * (k : ℝ) = (4 * k * k * S_eff : ℕ) := by push_cast; ring
        rw [this]
        exact_mod_cast h4k_sq
      have hrhs_in : (maxBlockLen n k : ℝ) + (k : ℝ) * ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) +
          2 * (k : ℝ) * log2 (k : ℝ) ≤ 3 * ((n : ℝ) / (k : ℝ)) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := le_of_lt hk_posR
        nlinarith
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hcomb : (1 / 15 : ℝ) * (n : ℝ) ≤ (p : ℝ) * (3 * ((n : ℝ) / (k : ℝ))) := by
        have hbot : (1 / 15 : ℝ) * (n : ℝ) ≤ (1 - binEntropy ε) * (n : ℝ) := by nlinarith
        have hmul : (p : ℝ) * ((maxBlockLen n k : ℝ) +
            (k : ℝ) * ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)) + 2 * (k : ℝ) * log2 (k : ℝ)) ≤
            (p : ℝ) * (3 * ((n : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hrhs_in hp_nn
        linarith
      have hk_le_45p : (k : ℝ) ≤ 45 * (p : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hk_posR)
        have hcancel : (p : ℝ) * (3 * ((n : ℝ) / (k : ℝ))) * (k : ℝ) = 3 * (p : ℝ) * (n : ℝ) := by
          field_simp [ne_of_gt hk_posR]
        rw [hcancel] at hmul
        nlinarith
      have hn_le_16R : (n : ℝ) ≤ 16 * (k : ℝ) ^ 2 * (S_eff : ℝ) := by
        have : (n : ℝ) ≤ ((16 * k * k * S_eff : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hn_lt_16)
        push_cast at this
        linarith
      have hk_sq_le_p : (k : ℝ) ^ 2 ≤ 2025 * (p : ℝ) ^ 2 := by
        nlinarith [le_of_lt hk_posR]
      have hS_nn : (0 : ℝ) ≤ (S_eff : ℝ) := Nat.cast_nonneg _
      nlinarith

end PNP.FJM14TwoStreamSpacePassLBsTheorem
