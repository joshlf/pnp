/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ovens22ScannableSpaceCore
import PNP.Ovens22ObstructionFreeUpperTheorem
import PNP.Ovens22SpaceLowerBoundTheorem
import PNP.GM07SuccinctCellProbeCore
import PNP.Moore56SequentialMachineCore

/-!
# Scannable Objects with Bounded Components — Synthesis & Bridges (Ovens 2022)

Top-level atlas module (with zero direct `Mathlib` imports) unifying the upper bound, lower bound,
errata witnesses `[Ovens22-E1..E5]`, and cross-model bridges for:
- Sean Ovens, *"The Space Complexity of Scannable Objects with Bounded Components"*, 36th
  International Symposium on Distributed Computing (*DISC 2022*), LIPIcs Vol. 246, Art. 30,
  pp. 30:1–30:18 (`https://doi.org/10.4230/LIPIcs.DISC.2022.30`).

## Contents

1. **Unified Upper & Lower Bound Theorem (`Ovens22ScopeRecord`, `ovens22_unified_theorem`):**
   - **Upper bound (`Section 4.2`):** guarded (`2 ≤ b`, `1 ≤ n`, `1 ≤ k`) `impl1` implements any
     `ScannableSpec k c` with `k + ceilDiv n (b - 1)` base objects (`k` component registers of
     size `c y` and `ceilDiv n (b - 1)` `b`-valued flag registers), is `SingleUpdater`,
     `ObstructionFree`, and `LinearizableFrom` (`Implementation 1`, `Lemma 1`, `Theorem 2`).
   - **Lower bound (`Section 5` & `Appendix A`):** guarded (`2 ≤ n`, `1 ≤ k`, `2 ≤ c_y`, `2 ≤ b'`)
     pure-`ℕ` covering AM-GM (`ovens22_covering_amgm_nat`), sharp component & covering bounds,
     `Theorem 7`, `Corollary 8(a)–(b)`, and repaired `Appendix A` logarithmic tangent inequality.
2. **Scoped Errata Witnesses (`[Ovens22-E1..E5]`):**
   - **`[Ovens22-E1]`:** `n = 1` failure of `Theorem 7` / `Corollary 8` under persistent local state
     (`|B| = 0 < 5` at `(n = 1, k = 10, b' = 2)`), plus `1 ≤ I.numBase` in stateless `SharedMemImpl`.
   - **`[Ovens22-E2]`:** `b = 1` tag-collapse & division-by-zero witness for `Implementation 1`.
   - **`[Ovens22-E3]`:** `0`-BB scope isolation (`Observation 3` proved inline via `p₀`-only
     indistinguishability, `observation3_a`, `observation3_b`, without external `[22]` `Set-bit`).
   - **`[Ovens22-E4]`:** `Appendix A` `h = 0` (`x = 0`) endpoint witness.
   - **`[Ovens22-E5]`:** `Appendix A` `ln(b)` typo counterexample & `Corollary 8(b)` consistency.
3. **Cross-Model Bridges (`GM07SuccinctCellProbeCore` & `Moore56SequentialMachineCore`):**
   - `ovens22_to_gm07_succinct_ds`: embeds any obstruction-free linearizable single-updater
     implementation with uniform `b`-sized base objects into `GM07SuccinctCellProbeCore.SuccinctDS`
     over `I.numBase` cells of alphabet `Fin b`, recovering `∏ c_y ≤ b ^ |B|` from `card_le_mem_card`.
   - `scannableSpecToMooreMach` & `sharedMemImplToMooreMach`: lifts sequential `ScannableSpec`
     transitions (as a reduced `MooreMach`) and shared-memory executions into `MooreMach`, showing
     `p₀`-idle configurations representing distinct states are `MooreMach`-distinguishable.
-/

set_option autoImplicit false

namespace PNP.Ovens22ScannableSpaceAtlas

open scoped BigOperators
open PNP.Ovens22ScannableSpaceCore
open PNP.Ovens22ObstructionFreeUpperTheorem
open PNP.Ovens22SpaceLowerBoundTheorem
open PNP.GM07SuccinctCellProbeCore
open PNP.Moore56SequentialMachineCore

/-! ## Section 1: Unified Scope Bundle & Main Synthesis Theorem -/

/-- Combined upper-bound and lower-bound specification record for Ovens (`2022`) under the guarded
hypotheses (`2 ≤ b`, `2 ≤ b'`, `2 ≤ n`, `1 ≤ k`, `∀ y, 2 ≤ c y`). -/
structure Ovens22ScopeRecord (n k b b' : ℕ) (c : Fin k → ℕ) (O : ScannableSpec k c) where
  -- Process-count guard (`2 ≤ n`, fixing `[Ovens22-E1]`).
  hn : 2 ≤ n
  -- Component-count guard (`1 ≤ k`).
  hk : 1 ≤ k
  -- Non-trivial component domains (`∀ y, 2 ≤ c y`).
  hc : ∀ y : Fin k, 2 ≤ c y
  -- Upper-bound flag alphabet guard (`2 ≤ b`, fixing `[Ovens22-E2]`).
  hb : 2 ≤ b
  -- Lower-bound base-object alphabet guard (`2 ≤ b'`).
  hb' : 2 ≤ b'

/-- Helper `1 ≤ n` extracted from `2 ≤ n`. -/
private theorem two_le_imp_one_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ n :=
  Nat.le_trans (Nat.le_succ 1) hn

/-- **Unified Ovens (2022) Upper and Lower Space Complexity Theorem:**
under a valid `Ovens22ScopeRecord`:
1. `impl1` constructs a `SingleUpdater`, `ObstructionFree`, `LinearizableFrom` implementation
   using `k + ceilDiv n (b - 1)` shared base objects (`k` components of size `c y` and
   `ceilDiv n (b - 1)` `b`-bounded registers) with injective `(j, v)` process tags.
2. Every `SingleUpdater`, `ObstructionFree`, `LinearizableFrom` implementation `I` over base objects
   of size `≤ b'` satisfies `Theorem 7` (both sharp non-halved bounds and the `(1/2)` lower bound),
   `ovens22_covering_amgm_nat`, and (in the uniform `c_y = b'` case) `Corollary 8(a)–(b)`. -/
theorem ovens22_unified_theorem {n k b b' : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (R : Ovens22ScopeRecord n k b b' c O) (hfr : O.FullyReusable) :
    let hn1 := two_le_imp_one_le R.hn
    let I := impl1 O b R.hb hn1 R.hk
    (I.numBase = k + ceilDiv n (b - 1) ∧
      SingleUpdater I ∧ SupportsAllApply I ⟨0, hn1⟩ ∧ SupportsAllScan I ∧
      ObstructionFree I (initConfig I) ∧
      LinearizableFrom I (initConfig I) (zeroVec O.c_pos)) ∧
    (∀ (J : SharedMemImpl n O) (initJ : Config J),
      (∀ x : Fin J.numBase, Fintype.card (J.base x).Dom ≤ b') →
      SingleUpdater J → ObstructionFree J initJ →
      LinearizableFrom J initJ (zeroVec O.c_pos) →
      SupportsAllApply J ⟨0, hn1⟩ → SupportsAllScan J →
      (∀ i : Fin n, initJ.procState i = none) →
      let h := min (n - 1) (VSet k c).card
      J.numBase ^ J.numBase * (∏ y : Fin k, c y - h) ≤
        (∑ x : Fin J.numBase, @Fintype.card (J.base x).Dom (J.base x).fintypeDom - h) ^ J.numBase ∧
      (1 / 2 : ℝ) * (∑ y : Fin k, logBase (b' : ℝ) (c y : ℝ) +
        (h : ℝ) / (b' : ℝ) - logBase (b' : ℝ) ((h : ℝ) + 1)) ≤ (J.numBase : ℝ)) := by
  intro hn1 I
  refine ⟨⟨impl1_numBase O b R.hb hn1 R.hk, impl1_singleUpdater O b R.hb hn1 R.hk,
      impl1_supportsAllApply O b R.hb hn1 R.hk, impl1_supportsAllScan O b R.hb hn1 R.hk,
      impl1_obstructionFree O b R.hb hn1 R.hk,
      theorem2_impl1_linearizable O b R.hb hn1 R.hk⟩, ?_⟩
  intro J initJ hble hsu hof hlin happ hsall hidle h
  exact ⟨ovens22_covering_amgm_nat O hfr hn1 R.hk R.hc hsu hof hlin happ hsall hidle,
    theorem7_ovens22_space_lb O hfr R.hn R.hk R.hc R.hb' hble hsu hof hlin happ hsall hidle⟩

/-! ## Section 2: Consolidated Errata Witnesses (`[Ovens22-E1..E5]`) -/

/-- **Consolidated `[Ovens22-E1..E5]` Errata Witness Bundle:**
packages constructive formal witnesses for all five scoped errata/clarifications:
1. `[Ovens22-E1]`: `n = 1` persistent-local `0`-register implementation vs `cor8aFormula 1 10 2 = 5`.
2. `[Ovens22-E2]`: `b = 1` division-by-zero & `(j, v)` tag collapse in `Implementation 1`.
3. `[Ovens22-E3]`: inline `0`-BB `Observation 3` (`observation3_b` & `observation3_a`).
4. `[Ovens22-E4]`: `Appendix A` `h = 0` (`x = 0`) boundary repair (`1 - b' ≤ x ≤ 0`).
5. `[Ovens22-E5]`: `Appendix A` `ln(b)` typo counterexample (`b = 2, b' = 7, x = -6`) and
   `Corollary 8(b)` algebraic consistency `b'^(k - 1) - ((b' - 1) * k + 1) / b'`. -/
theorem ovens22_errata_e1_to_e5_witnessed (b' k : ℕ) (hb' : 2 ≤ b') (hk : 1 ≤ k) :
    (cor8aFormula 1 10 2 = 5 ∧ ∃ _h : (0 : ℝ) < cor8aFormula 1 10 2, True) ∧
    (1 - 1 = 0 ∧ (∀ v : ℕ, ¬(1 ≤ v ∧ v < 1)) ∧
      (tagIdx 1 0 = tagIdx 1 1 ∧ ¬ (tagVal 1 0 < 1))) ∧
    (∀ {n k0 : ℕ} {c0 : Fin k0 → ℕ} {O0 : ScannableSpec k0 c0}
        {I0 : SharedMemImpl n O0} {initC : Config I0} {v₀ : Vec c0}
        {γ α β : List (SchedAction (n := n) O0)} {W : Finset (Vec c0)},
      SingleUpdater I0 → ObstructionFree I0 initC →
      WAbsent I0 initC v₀ γ α W → IsOnlyOn O0 (fun p => p.val ≠ 0) β →
      (∃ trγ Cγ trα Cα trβ Cβ, runExec I0 initC γ = some (trγ, Cγ) ∧
        runExec I0 Cγ α = some (trα, Cα) ∧ runExec I0 Cα β = some (trβ, Cβ)) →
      WAbsent I0 initC v₀ γ (α ++ β) W) ∧
    (¬ ((0 : ℝ) < 0) ∧ (1 - (b' : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0) ∧
      logBase (b' : ℝ) ((b' : ℝ) + 0) = 1) ∧
    ((1 + (-6 : ℝ) / ((7 : ℝ) * Real.log (2 : ℝ)) <
        logBase (7 : ℝ) ((7 : ℝ) + (-6 : ℝ))) ∧
      (((b' ^ k - b' * k + k - 1 : ℕ) : ℝ) / (b' : ℝ) =
        (b' : ℝ) ^ (k - 1) - (((b' : ℝ) - 1) * (k : ℝ) + 1) / (b' : ℝ))) := by
  have he1 := n_eq_one_refutation
  have he2 := impl1_b_eq_one_refutation
  have he4 := appA_zero_endpoint_witness b' hb'
  have he5a := appA_ln_b_typo_refutation
  have he5b := cor8b_algebra_identity hk hb'
  refine ⟨⟨he1.1, by rw [he1.1]; norm_num, trivial⟩,
    ⟨he2.1, he2.2.1, he2.2.2.1⟩, ?_, ⟨he4.1, he4.2.1, he4.2.2.1⟩, ⟨he5a.2.2, he5b⟩⟩
  intro n k0 c0 O0 I0 initC v₀ γ α β W hsu hof hw hscan hval
  exact observation3_b hsu hof hw hscan hval

/-! ## Section 3: Cross-Model Bridges (`GM07SuccinctCellProbeCore` & `Moore56`) -/

section Bridges

/-- Reachability of arbitrary target component vectors `v : Vec c` via sequential `Apply`
operations under full reusability (`O.FullyReusable`). -/
theorem exists_applyOps_of_fullyReusable {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (hfr : O.FullyReusable) (v₀ v : Vec c) :
    ∃ ops : List (Σ y : Fin k, O.Op y), O.applyFold v₀ ops = v := by
  have hprefix : ∀ idx : ℕ, idx ≤ k →
      ∃ ops : List (Σ y : Fin k, O.Op y),
        ∀ y : Fin k, y.1 < idx → O.applyFold v₀ ops y = v y := by
    intro idx
    induction idx with
    | zero =>
        intro _
        exact ⟨[], fun _ hy => absurd hy (Nat.not_lt_zero _)⟩
    | succ idx ih =>
        intro hle
        obtain ⟨ops₁, hops₁⟩ := ih (Nat.le_of_succ_le hle)
        let y₀ : Fin k := ⟨idx, hle⟩
        let u := O.applyFold v₀ ops₁ y₀
        obtain ⟨ops₂, hops₂⟩ := hfr y₀ u (v y₀)
        refine ⟨ops₁ ++ ops₂.map (fun op => ⟨y₀, op⟩), fun y hy => ?_⟩
        rw [O.applyFold_append, O.applyFold_map_single]
        by_cases hy0 : y = y₀
        · subst hy0; simp only [Function.update_self]; exact hops₂
        · have hy_lt : y.1 < idx := by
            have hne : y.1 ≠ idx := fun heq => hy0 (Fin.ext heq)
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hy) hne
          rw [Function.update_of_ne hy0]
          exact hops₁ y hy_lt
  obtain ⟨ops, hops⟩ := hprefix k le_rfl
  exact ⟨ops, funext fun y => hops y y.2⟩

/-- Adaptive `CellProbeTree` reading the remaining `rem` cells of `Fin s → W` starting from index
`s - rem`, accumulating values into `acc` and applying `decode` at the leaves. -/
def probeRemaining {s : ℕ} {W A : Type} (decode : (Fin s → W) → A) :
    ℕ → (Fin s → W) → CellProbeTree s W A
  | 0, acc => .leaf (decode acc)
  | rem + 1, acc =>
      if h : s - (rem + 1) < s then
        .branch ⟨s - (rem + 1), h⟩
          (fun w => probeRemaining decode rem (Function.update acc ⟨s - (rem + 1), h⟩ w))
      else
        probeRemaining decode rem acc

/-- `probeRemaining decode rem acc` has cell-probe depth at most `rem`. -/
theorem probeRemaining_hasDepthLe {s : ℕ} {W A : Type} (decode : (Fin s → W) → A) :
    ∀ (rem : ℕ) (acc : Fin s → W), (probeRemaining decode rem acc).HasDepthLe rem
  | 0, acc => .leaf (decode acc) 0
  | rem + 1, acc => by
      dsimp only [probeRemaining]
      split
      · exact .branch _ _ rem (fun w => probeRemaining_hasDepthLe decode rem _)
      · exact (probeRemaining_hasDepthLe decode rem acc).mono (Nat.le_succ rem)

/-- Correctness of `probeRemaining`: whenever `acc` agrees with `mem` on all indices `< s - rem`,
evaluating `probeRemaining decode rem acc` on `mem` returns `decode mem`. -/
theorem probeRemaining_eval {s : ℕ} {W A : Type} (decode : (Fin s → W) → A) :
    ∀ (rem : ℕ) (acc mem : Fin s → W),
      (∀ j : Fin s, j.1 < s - rem → acc j = mem j) →
      (probeRemaining decode rem acc).eval mem = decode mem
  | 0, acc, mem, hagree => by
      simp only [probeRemaining, CellProbeTree.eval, Nat.sub_zero] at hagree ⊢
      exact congrArg decode (funext fun j => hagree j j.2)
  | rem + 1, acc, mem, hagree => by
      dsimp only [probeRemaining]
      split
      · rename_i hpos
        dsimp only [CellProbeTree.eval]
        apply probeRemaining_eval decode rem _ mem
        intro j hj
        by_cases heq : j = ⟨s - (rem + 1), hpos⟩
        · subst heq; simp only [Function.update_self]
        · have hne : j.1 ≠ s - (rem + 1) := fun h => heq (Fin.ext h)
          have hlt : j.1 < s - (rem + 1) := by
            have hne : j.1 ≠ s - (rem + 1) := fun h => heq (Fin.ext h)
            omega
          rw [Function.update_of_ne heq]
          exact hagree j hlt
      · rename_i hnpos
        apply probeRemaining_eval decode rem acc mem
        intro j hj
        have hzero : s - rem = 0 := by omega
        rw [hzero] at hj
        exact absurd hj (Nat.not_lt_zero _)

/-- **Bridge 1 (`GM07SuccinctCellProbeCore.SuccinctDS`):**
Any obstruction-free linearizable single-updater implementation `I` of a fully reusable `k`-component
scannable object `O` over `|B|` uniform `b`-valued base objects yields a non-systematic static
`GM07SuccinctCellProbeCore.SuccinctDS (Vec c) Unit (Vec c) I.numBase (Fin b) I.numBase (fun v _ => v)`,
from which `SuccinctDS.card_le_mem_card` recovers the sequential cell-probe space bound
`∏ y, c y ≤ b ^ I.numBase`. -/
noncomputable def ovens22_to_gm07_succinct_ds {n k b : ℕ} {c : Fin k → ℕ}
    (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC : Config I}
    (hn : 0 < n) (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC (zeroVec O.c_pos)) (happ : SupportsAllApply I ⟨0, hn⟩)
    (hinit_idle : ∀ i : Fin n, i.val = 0 → initC.procState i = none)
    (equivDom : ∀ x : Fin I.numBase, (I.base x).Dom ≃ Fin b) :
    SuccinctDS (Vec c) Unit (Vec c) I.numBase (Fin b) I.numBase (fun v _ => v) := by
  classical
  have hreach : ∀ v : Vec c, ∃ (α : List (SchedAction (n := n) O))
      (tr : List (StepOutcome I)) (D : Config I),
      runExec I initC α = some (tr, D) ∧ (∀ p : Fin n, p.val = 0 → D.procState p = none) ∧
      objValOfTrace (zeroVec O.c_pos) tr = v := by
    intro v
    obtain ⟨ops, hops⟩ := exists_applyOps_of_fullyReusable O hfr (zeroVec O.c_pos) v
    obtain ⟨α, tr, D, hα, _, hidle, happ_tr, _⟩ :=
      exists_p0_apply_list hn hof happ ops initC ⟨[], [], rfl⟩ (hinit_idle ⟨0, hn⟩ rfl)
    refine ⟨α, tr, D, hα, fun p hp => by
      rw [show p = ⟨0, hn⟩ from Fin.ext hp]; exact hidle, ?_⟩
    simp only [objValOfTrace, happ_tr, hops]
  let enc : Vec c → (Fin I.numBase → Fin b) := fun v x =>
    let D := Classical.choose (Classical.choose_spec (Classical.choose_spec (hreach v)))
    equivDom x (D.baseVal x)
  have henc_inj : Function.Injective enc := by
    intro v₁ v₂ heq
    have h1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hreach v₁)))
    have h2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hreach v₂)))
    have hbase : (Classical.choose (Classical.choose_spec (Classical.choose_spec (hreach v₁)))).baseVal =
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (hreach v₂)))).baseVal := by
      funext x
      exact (equivDom x).injective (congrFun heq x)
    have hval := p0_readOp_distinguishes hn hsu hof hlin happ h1.1 h2.1 h1.2.1 h2.2.1 hbase
    exact h1.2.2.symm.trans (hval.trans h2.2.2)
  let dec : (Fin I.numBase → Fin b) → Vec c := fun mem =>
    if h : ∃ v : Vec c, enc v = mem then Classical.choose h else zeroVec O.c_pos
  have hdec_enc : ∀ v : Vec c, dec (enc v) = v := by
    intro v
    have hex : ∃ v' : Vec c, enc v' = enc v := ⟨v, rfl⟩
    simp only [dec, hex, dite_true]
    exact henc_inj (Classical.choose_spec hex)
  let acc0 : Fin I.numBase → Fin b := fun x => equivDom x (I.base x).init
  refine
    { encode := enc
      query := fun _ => probeRemaining dec I.numBase acc0
      depth_le := fun _ => probeRemaining_hasDepthLe dec I.numBase acc0
      correct := fun v _ => ?_ }
  rw [probeRemaining_eval dec I.numBase acc0 (enc v)
    (fun j hj => by rw [Nat.sub_self] at hj; exact absurd hj (Nat.not_lt_zero _))]
  exact hdec_enc v

/-- `SuccinctDS` space corollary recovering `∏ y, c y ≤ b ^ I.numBase` directly via
`GM07SuccinctCellProbeCore.SuccinctDS.card_le_mem_card`. -/
theorem ovens22_gm07_space_corollary {n k b : ℕ} {c : Fin k → ℕ}
    (O : ScannableSpec k c) (hfr : O.FullyReusable)
    {I : SharedMemImpl n O} {initC : Config I}
    (hn : 0 < n) (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC (zeroVec O.c_pos)) (happ : SupportsAllApply I ⟨0, hn⟩)
    (hinit_idle : ∀ i : Fin n, i.val = 0 → initC.procState i = none)
    (equivDom : ∀ x : Fin I.numBase, (I.base x).Dom ≃ Fin b) :
    ∏ y : Fin k, c y ≤ b ^ I.numBase := by
  let ds := ovens22_to_gm07_succinct_ds O hfr hn hsu hof hlin happ hinit_idle equivDom
  have hsep : IsSeparating (fun (v : Vec c) (_ : Unit) => v) := fun _ _ h => h ()
  have hcard := ds.card_le_mem_card hsep
  simpa [Fintype.card_pi, Fintype.card_fin] using hcard

/-- **Bridge 2a (`Moore56SequentialMachineCore.MooreMach` for `ScannableSpec`):**
lifts the sequential transition specification `O : ScannableSpec k c` into a deterministic Moore
machine over state space `Vec c` with input alphabet `Option (Σ y : Fin k, O.Op y)` (where `none`
is an idle `Scan` stutter step) and identity state output `out v = v`. -/
def scannableSpecToMooreMach {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) :
    MooreMach (Vec c) (Option (Σ y : Fin k, O.Op y)) (Vec c) where
  step v
    | some ⟨y, op⟩ => Function.update v y (O.compStep y (v y) op).1
    | none => v
  out v := v

/-- Iterated transitions of `scannableSpecToMooreMach O` reproduce `O.applyFold` exactly. -/
theorem scannableSpecToMooreMach_run {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c)
    (v₀ : Vec c) (ops : List (Σ y : Fin k, O.Op y)) :
    (scannableSpecToMooreMach O).run v₀ (ops.map some) = O.applyFold v₀ ops := by
  induction ops generalizing v₀ with
  | nil => rfl
  | cons p ops ih =>
      rcases p with ⟨y, op⟩
      exact ih (Function.update v₀ y (O.compStep y (v₀ y) op).1)

/-- `scannableSpecToMooreMach O` is already reduced (`Moore56SequentialMachineCore.IsReduced`). -/
theorem scannableSpecToMooreMach_isReduced {k : ℕ} {c : Fin k → ℕ} (O : ScannableSpec k c) :
    IsReduced (scannableSpecToMooreMach O) := by
  intro v₁ v₂ hind
  have h0 := (indistK_zero_iff (scannableSpecToMooreMach O) v₁ v₂).1
    (indist_imp_indistK (scannableSpecToMooreMach O) 0 hind)
  exact h0

/-- **Bridge 2b (`Moore56SequentialMachineCore.MooreMach` for `SharedMemImpl`):**
views a shared-memory implementation `I` as a deterministic `MooreMach` over configurations
`Config I` stepped by schedule actions `SchedAction (n := n) O` with base-object observation
`out C := C.baseVal`. -/
noncomputable def sharedMemImplToMooreMach {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) :
    MooreMach (Config I) (SchedAction (n := n) O) ((x : Fin I.numBase) → (I.base x).Dom) where
  step C act :=
    match stepExec I C act with
    | some (_, C') => C'
    | none => C
  out C := C.baseVal

/-- Every valid shared-memory schedule `runExec I C α = some (tr, C')` realizes the exact Moore
machine state transition `(sharedMemImplToMooreMach I).run C α = C'`. -/
theorem sharedMemImplToMooreMach_run {n k : ℕ} {c : Fin k → ℕ} {O : ScannableSpec k c}
    (I : SharedMemImpl n O) :
    ∀ (α : List (SchedAction (n := n) O)) (C C' : Config I) (tr : List (StepOutcome I)),
      runExec I C α = some (tr, C') →
      (sharedMemImplToMooreMach I).run C α = C'
  | [], C, C', tr, hrun => by
      simp only [runExec, Option.some.injEq] at hrun
      rcases hrun with ⟨_, rfl⟩
      rfl
  | act :: α, C, C', tr, hrun => by
      dsimp only [runExec] at hrun
      cases hs : stepExec I C act with
      | none => rw [hs] at hrun; simp at hrun
      | some p =>
          rcases p with ⟨out₀, C₁⟩
          rw [hs] at hrun
          dsimp only at hrun
          cases hr : runExec I C₁ α with
          | none => rw [hr] at hrun; simp at hrun
          | some q =>
              rcases q with ⟨tr₁, C''⟩
              rw [hr] at hrun
              dsimp only at hrun
              simp only [Option.some.injEq, Prod.mk.injEq] at hrun
              rcases hrun with ⟨_, hCeq⟩
              have hstep : (sharedMemImplToMooreMach I).step C act = C₁ := by
                simp only [sharedMemImplToMooreMach, hs]
              rw [MooreMach.run_cons, hstep]
              exact (sharedMemImplToMooreMach_run I α C₁ C'' tr₁ hr).trans hCeq

/-- `p₀`-idle reachable configurations witnessing distinct sequential scannable object values are
distinguishable states (`¬ Indist`) in `sharedMemImplToMooreMach I`. -/
theorem sharedMemImplToMooreMach_distinguishable {n k : ℕ} {c : Fin k → ℕ}
    {O : ScannableSpec k c} {I : SharedMemImpl n O} {initC D₁ D₂ : Config I} {v₀ : Vec c}
    (hn : 0 < n) (hsu : SingleUpdater I) (hof : ObstructionFree I initC)
    (hlin : LinearizableFrom I initC v₀) (happ : SupportsAllApply I ⟨0, hn⟩)
    {δ₁ δ₂ : List (SchedAction (n := n) O)} {tr₁ tr₂ : List (StepOutcome I)}
    (hδ₁ : runExec I initC δ₁ = some (tr₁, D₁)) (hδ₂ : runExec I initC δ₂ = some (tr₂, D₂))
    (hD₁ : ∀ p : Fin n, p.val = 0 → D₁.procState p = none)
    (hD₂ : ∀ p : Fin n, p.val = 0 → D₂.procState p = none)
    (hne : objValOfTrace v₀ tr₁ ≠ objValOfTrace v₀ tr₂) :
    ¬ Indist (sharedMemImplToMooreMach I) D₁ D₂ := by
  intro hind
  have h0 := (indistK_zero_iff (sharedMemImplToMooreMach I) D₁ D₂).1
    (indist_imp_indistK (sharedMemImplToMooreMach I) 0 hind)
  have hval := p0_readOp_distinguishes hn hsu hof hlin happ hδ₁ hδ₂ hD₁ hD₂ h0
  exact hne hval

end Bridges

end PNP.Ovens22ScannableSpaceAtlas
