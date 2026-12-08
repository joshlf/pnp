/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.WeightedPRGPseudodistCore
import PNP.Hoza21SubSaksZhouAndPyneVadhan
import PNP.Borodin77DepthSpaceCore
import PNP.Borodin77SavitchMatrixSquareCore
import PNP.Borodin77SpaceDepthEquivTheorem
import PNP.HZ18ROBPProgressSetCore
import PNP.HZ18HitterComposedHSGTheorem

/-!
# Hoza–Zuckerman (`2018`/`2020`) Small-Success `RL` Compression & Space Derandomization

This module formalizes Sections 3 and 4 (Definition 3.1, Corollary 3.2, and Corollary 4.1) of
William M. Hoza and David Zuckerman (*Simple Optimal Hitting Sets for Small-Success RL*, *FOCS*
2018, `doi:10.1109/focs.2018.00015`; *SIAM Journal on Computing* 49(4):811–820, 2020,
`doi:10.1137/19m1268707`), integrating directly with the repository's always-halting space-bounded
configuration-graph models (`PNP.Hoza21SubSaksZhouAndPyneVadhan`,
`PNP.Borodin77DepthSpaceCore`, `PNP.Borodin77SavitchMatrixSquareCore`, and
`PNP.Borodin77SpaceDepthEquivTheorem`).

## Main Contents

1. **Always-Halting `RL_ε` & Bit-Budgeted `NL` Machine Classes (`Section 1`, Definition 3.1):**
   - Exact agreement between `robpProb (M.toROBP x)` and `AlwaysHaltingBPSpaceMachine.acceptProb`
     (`alwaysHalting_robpProb_eq_acceptProb`).
   - `InAlwaysHaltingRLWithSuccess` (one-sided error `≥ ε n` on YES inputs and `= 0` on NO inputs,
     with `timeSteps ≤ numConfigs` enforcing `r ≤ w`), `InAlwaysHaltingRL`, and `InBitBudgetedNL`.
   - Constructive compilation of any always-halting bit-budgeted `NL` machine into a concrete
     `Borodin77DepthSpaceCore.NSpaceMachine` (`alwaysHalting_toNSpaceMachine`,
     `inBitBudgetedNL_implies_inNL`).
2. **Corollary 3.2 — `RL → NL` `O(r / log^c n)` Nondeterministic-Bit Compression (`Section 2`):**
   - Exact block potential-preservation lemma (`cor3_2_potential_preservation`, Equations (3.3)–(3.6))
     showing that `p(v, W) ≥ ε` for `W = {u ∈ L_{i+h} : p(u, v*) ≥ p(v, v*) - ε}` and hence any
     `ε`-HSG preserves acceptance probability within additive loss `ε` per block.
   - Block-chained HSG simulation (`cor3_2_block_hsg_simulation`) with the explicit deterministic
     seed-enumeration branch for short random tapes `r < ⌈log^{c+1} n⌉` (Hoza–Zuckerman Footnote 3,
     using `0` nondeterministic bits) and exact `O(r / log^c n)` nondeterministic-bit accounting
     (`cor3_2_nd_bit_bound`).
3. **Corollary 4.1 — `RL_ε ⊆ DSPACE(log^{3/2} n + log n log log(1 / ε))` (`Section 3`):**
   - Progress-edge existence (`cor4_1_progress_edge`) yielding `p(v, u) ≥ 2 / (W r²)` (`2 / W³` at
     `r = W`) and exact doubling `p(u, v*) ≥ 2 · p(v, v*)` for `r ≥ 8`.
   - Exact threshold-digraph path theorem (`cor4_1_threshold_digraph_path_iff`) using the guarded
     path-length bound `max 1 (Nat.clog 2 invEps)` (handling `ε = 1` cleanly) and `8 ≤ r`, plus
     explicit boundary counterexamples at `ε = 1` (`0` edges fails) and `W = 7` (`7 / 4 < 2`).
   - Constructive bounded-round Savitch matrix-squaring compilation via
     `Borodin77SavitchMatrixSquareCore.emitBoolMatIterSq` (`⌈log₂(max 1 ⌈log₂(1/ε)⌉)⌉` rounds) and
     `Borodin77SpaceDepthEquivTheorem.borodin77_depth_in_dspace`, yielding a concrete
     `Borodin77DepthSpaceCore.SpaceMachine` witnessing `InDSPACE` (`cor4_1_small_success_rl_in_dspace`).
4. **Saks–Zhou to Savitch Interpolation & One-Sided vs. Two-Sided Contrast (`Section 4`):**
   - Proves that `hz18SmallSuccessSpaceBound` achieves `O(log^{3/2} n)` down to
     `ε = 2^{-2^{√log n}}`, recovers Savitch's `O(log² n)` at `ε = 2^{-poly(n)}`, exponentially
     improves on Saks–Zhou (`1999`, `doi:10.1006/jcss.1998.1616`)
     `O(log^{3/2} n + √(log n) · log(1 / ε))`, and contrasts one-sided `RL` hitting sets against
     two-sided `BPL` weighted PRGs (`WeightedPRGPseudodistCore`).
-/

set_option autoImplicit false

namespace PNP.HZ18SmallSuccessRLSpaceCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG
open PNP.WeightedPRGPseudodistCore
open PNP.Hoza21SubSaksZhouAndPyneVadhan
open PNP.Borodin77DepthSpaceCore
open PNP.Borodin77SavitchMatrixSquareCore
open PNP.Borodin77SpaceDepthEquivTheorem
open PNP.HZ18ROBPProgressSetCore
open PNP.HZ18HitterComposedHSGTheorem

/-! ## Section 1: Always-Halting `RL_ε` & Bit-Budgeted `NL` Machine Classes (Definition 3.1) -/

section MachineModels

/-- Exact agreement between rational `robpProb (M.toROBP x) (unifDist _)` and real
`AlwaysHaltingBPSpaceMachine.acceptProb x`. -/
theorem alwaysHalting_robpProb_eq_acceptProb {n : Nat} (M : AlwaysHaltingBPSpaceMachine n)
    (x : Fin n → Bool) :
    ((robpProb (M.toROBP x) (unifDist (Fin M.timeSteps → Bool)) : ℚ) : ℝ) = M.acceptProb x := by
  unfold robpProb probEvent AlwaysHaltingBPSpaceMachine.acceptProb unifExpect
  push_cast
  simp only [unifDist_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcard : (Fintype.card (Fin M.timeSteps → Bool) : ℝ) = (2 : ℝ) ^ M.timeSteps := by
    simp [Fintype.card_pi, Fintype.card_bool]
  split_ifs
  · push_cast
    rw [hcard, mul_one]
  · simp

/-- If `robpProb M (unifDist _) = 0`, then no bitstring causes `M` to accept. -/
theorem robpEval_eq_false_of_prob_zero {W r : Nat} {M : ROBP W r}
    (h0 : robpProb M (unifDist (Fin r → Bool)) = 0) (y : Fin r → Bool) :
    robpEval M y = false := by
  by_contra hne
  have ht : robpEval M y = true := Bool.eq_true_of_not_eq_false hne
  have hpos : (0 : ℚ) < (unifDist (Fin r → Bool)).p y := by
    simp [unifDist_apply]
  have hle : (unifDist (Fin r → Bool)).p y ≤ robpProb M (unifDist (Fin r → Bool)) := by
    unfold robpProb probEvent
    have hterm : (unifDist (Fin r → Bool)).p y =
        if robpEval M y = true then (unifDist (Fin r → Bool)).p y else 0 := by simp [ht]
    calc
      (unifDist (Fin r → Bool)).p y
          = if robpEval M y = true then (unifDist (Fin r → Bool)).p y else 0 := hterm
      _ ≤ ∑ z : Fin r → Bool,
            if robpEval M z = true then (unifDist (Fin r → Bool)).p z else 0 :=
          Finset.single_le_sum
            (f := fun z : Fin r → Bool =>
              if robpEval M z = true then (unifDist (Fin r → Bool)).p z else 0)
            (fun z _ => by split_ifs; exact (unifDist _).nonneg z; exact le_rfl)
            (Finset.mem_univ y)
  linarith

/-- Conversely, if some bitstring causes `M` to accept, then `0 < robpProb M (unifDist _)`. -/
theorem robpProb_pos_of_exists_accept {W r : Nat} {M : ROBP W r}
    {y : Fin r → Bool} (hy : robpEval M y = true) :
    0 < robpProb M (unifDist (Fin r → Bool)) := by
  by_contra hle
  have h0 : robpProb M (unifDist (Fin r → Bool)) = 0 :=
    le_antisymm (not_lt.mp hle) (probEvent_nonneg _ _)
  have hf := robpEval_eq_false_of_prob_zero h0 y
  rw [hy] at hf
  exact Bool.noConfusion hf

/-- **Always-Halting Small-Success `RL_ε` (`InAlwaysHaltingRLWithSuccess`, Definition 3.1):**
a Boolean function family `f` admits an always-halting randomized log-space algorithm with success
probability `ε n` and random-bit budget `r n` (`r ≤ w`) if there is a family of
`AlwaysHaltingBPSpaceMachine n` with space `≤ c * (log n + 1) + c₀`, `timeSteps ≤ r n`,
`timeSteps ≤ numConfigs`, acceptance probability `≥ ε n` on YES inputs, and exact probability `0`
on NO inputs. -/
def InAlwaysHaltingRLWithSuccess (ε : Nat → ℚ) (r : Nat → Nat)
    (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ (c c₀ : Nat) (M : (n : Nat) → AlwaysHaltingBPSpaceMachine n),
    ∀ n : Nat,
      (M n).space ≤ c * (Nat.log2 (n + 2) + 1) + c₀ ∧
      (M n).timeSteps ≤ r n ∧
      (M n).timeSteps ≤ (M n).numConfigs ∧
      ∀ x : Fin n → Bool,
        if f n x then ε n ≤ robpProb ((M n).toROBP x) (unifDist (Fin (M n).timeSteps → Bool))
        else robpProb ((M n).toROBP x) (unifDist (Fin (M n).timeSteps → Bool)) = 0

/-- **Standard Always-Halting `RL` (`InAlwaysHaltingRL`, Definition 3.1):**
always-halting `RL` with `1 / poly(n)` success probability and random-bit budget `r n`. -/
def InAlwaysHaltingRL (r : Nat → Nat) (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ C : Nat, InAlwaysHaltingRLWithSuccess (fun n => 1 / ((n + 2 : Nat) : ℚ) ^ C) r f

/-- **Always-Halting Nondeterministic Log-Space with Explicit Bit Budget (`InBitBudgetedNL`):**
a family `f` is decided by an always-halting `NL` machine using at most `ndBits n` nondeterministic
bits if there is a log-space `AlwaysHaltingBPSpaceMachine n` family with `timeSteps ≤ ndBits n`
that accepts `x` iff at least one nondeterministic witness string reaches `accept`. -/
def InBitBudgetedNL (ndBits : Nat → Nat) (f : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ (c c₀ : Nat) (M : (n : Nat) → AlwaysHaltingBPSpaceMachine n),
    ∀ n : Nat,
      (M n).space ≤ c * (Nat.log2 (n + 2) + 1) + c₀ ∧
      (M n).timeSteps ≤ ndBits n ∧
      ∀ x : Fin n → Bool,
        (∃ y : Fin (M n).timeSteps → Bool, robpEval ((M n).toROBP x) y = true) ↔ f n x = true

/-- Helper: in an `AlwaysHaltingBPSpaceMachine`, once a run reaches `M.accept` it stays in
`M.accept` for any number of additional steps. -/
theorem alwaysHalting_accept_stay {n : Nat} (M : AlwaysHaltingBPSpaceMachine n) (x : Fin n → Bool)
    (k m : Nat) (hkm : k + m ≤ M.timeSteps) (bits : Fin m → Bool) :
    robpRunFrom (M.toROBP x) M.accept k m hkm bits = M.accept := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      rw [ih (by omega)]
      exact M.accept_absorbing x (bits ⟨m, Nat.lt_succ_self m⟩)

/-- Helper: in an `AlwaysHaltingBPSpaceMachine`, once a run reaches `M.reject` it stays in
`M.reject` for any number of additional steps. -/
theorem alwaysHalting_reject_stay {n : Nat} (M : AlwaysHaltingBPSpaceMachine n) (x : Fin n → Bool)
    (k m : Nat) (hkm : k + m ≤ M.timeSteps) (bits : Fin m → Bool) :
    robpRunFrom (M.toROBP x) M.reject k m hkm bits = M.reject := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      rw [ih (by omega)]
      exact M.reject_absorbing x (bits ⟨m, Nat.lt_succ_self m⟩)

/-- Concrete `Borodin77DepthSpaceCore.NSpaceMachine` compiling any `AlwaysHaltingBPSpaceMachine n`
into a nondeterministic configuration graph of size `3 * M.numConfigs ≤ 2 ^ (M.space + 2)`:
- state `u < M.numConfigs` represents main configuration `u`;
- state `M.numConfigs + u` represents `(u, coin = false)`;
- state `2 * M.numConfigs + u` represents `(u, coin = true)`. -/
def alwaysHalting_toNSpaceMachine {n : Nat} (M : AlwaysHaltingBPSpaceMachine n) : NSpaceMachine n where
  numConfigs := 3 * M.numConfigs
  space := M.space + 2
  configs_le := by
    have h4 : 2 ^ (M.space + 2) = 4 * 2 ^ M.space := by rw [pow_add]; ring
    have hle := M.configs_le
    omega
  start := ⟨M.start.1, by omega⟩
  accept := ⟨M.accept.1, by omega⟩
  guard u v :=
    if hu : u.1 < M.numConfigs then
      if v.1 = M.numConfigs + u.1 ∨ v.1 = 2 * M.numConfigs + u.1 then .always else .never
    else if hu1 : u.1 < 2 * M.numConfigs then
      if hv : v.1 < M.numConfigs then
        (M.trans ⟨u.1 - M.numConfigs, by omega⟩ false).toGuard ⟨v.1, hv⟩
      else .never
    else
      if hv : v.1 < M.numConfigs then
        (M.trans ⟨u.1 - 2 * M.numConfigs, by omega⟩ true).toGuard ⟨v.1, hv⟩
      else .never

/-- Exact reachability equivalence for `alwaysHalting_toNSpaceMachine`:
`M` accepts `x` nondeterministically iff there is a coin sequence `y : Fin M.timeSteps → Bool`
causing `M.toROBP x` to accept. -/
theorem alwaysHalting_toNSpaceMachine_accepts_iff {n : Nat} (M : AlwaysHaltingBPSpaceMachine n)
    (x : Fin n → Bool) :
    (alwaysHalting_toNSpaceMachine M).accepts x ↔
      ∃ y : Fin M.timeSteps → Bool, robpEval (M.toROBP x) y = true := by
  let N := alwaysHalting_toNSpaceMachine M
  let mainCfg : Fin M.numConfigs → Fin N.numConfigs := fun u =>
    ⟨u.1, by dsimp [N, alwaysHalting_toNSpaceMachine]; omega⟩
  have hstep_edge : ∀ (u : Fin M.numConfigs) (b : Bool),
      WalkLe (N.edge x) 2 (mainCfg u) (mainCfg ((M.trans u b).step x)) := by
    intro u b
    cases b
    · let mid : Fin N.numConfigs :=
        ⟨M.numConfigs + u.1, by dsimp [N, alwaysHalting_toNSpaceMachine]; omega⟩
      have he1 : N.edge x (mainCfg u) mid = true := by
        dsimp only [NSpaceMachine.edge, N, alwaysHalting_toNSpaceMachine, mainCfg, mid]
        simp [u.isLt, InputGuard.eval]
      have he2 : N.edge x mid (mainCfg ((M.trans u false).step x)) = true := by
        dsimp only [NSpaceMachine.edge, N, alwaysHalting_toNSpaceMachine, mainCfg, mid]
        have h1 : ¬ (M.numConfigs + u.1 < M.numConfigs) := by omega
        have h2 : M.numConfigs + u.1 < 2 * M.numConfigs := by omega
        simp only [h1, h2, ((M.trans u false).step x).isLt, ↓reduceDIte]
        rw [DetTransition.toGuard_eval_iff]
        congr 2; apply Fin.ext; dsimp only; omega
      exact WalkLe.step he1 (WalkLe.step he2 (WalkLe.refl 0 _))
    · let mid : Fin N.numConfigs :=
        ⟨2 * M.numConfigs + u.1, by dsimp [N, alwaysHalting_toNSpaceMachine]; omega⟩
      have he1 : N.edge x (mainCfg u) mid = true := by
        dsimp only [NSpaceMachine.edge, N, alwaysHalting_toNSpaceMachine, mainCfg, mid]
        simp [u.isLt, InputGuard.eval]
      have he2 : N.edge x mid (mainCfg ((M.trans u true).step x)) = true := by
        dsimp only [NSpaceMachine.edge, N, alwaysHalting_toNSpaceMachine, mainCfg, mid]
        have h1 : ¬ (2 * M.numConfigs + u.1 < M.numConfigs) := by omega
        have h2 : ¬ (2 * M.numConfigs + u.1 < 2 * M.numConfigs) := by omega
        simp only [h1, h2, ((M.trans u true).step x).isLt, ↓reduceDIte]
        rw [DetTransition.toGuard_eval_iff]
        congr 2; apply Fin.ext; dsimp only; omega
      exact WalkLe.step he1 (WalkLe.step he2 (WalkLe.refl 0 _))
  constructor
  · rintro ⟨k, hw⟩
    -- Extract a finite coin sequence from any `WalkLe (N.edge x) k w t` with `t = mainCfg M.accept`.
    have hextract : ∀ (m : Nat) (w t : Fin N.numConfigs),
        WalkLe (N.edge x) m w t → t = mainCfg M.accept →
        (∀ (hu : w.1 < M.numConfigs),
          ∀ (s0 : Fin M.numConfigs), s0 = ⟨w.1, hu⟩ →
            ∃ (seq : List Bool),
              seq.foldl (fun s b => (M.trans s b).step x) s0 = M.accept) ∧
        (∀ (hu1 : ¬ w.1 < M.numConfigs) (hu2 : w.1 < 2 * M.numConfigs),
          ∃ (seq : List Bool),
            seq.foldl (fun s b => (M.trans s b).step x)
              ((M.trans ⟨w.1 - M.numConfigs, by omega⟩ false).step x) = M.accept) ∧
        (∀ (hu1 : ¬ w.1 < M.numConfigs) (hu2 : ¬ w.1 < 2 * M.numConfigs),
          ∃ (seq : List Bool),
            seq.foldl (fun s b => (M.trans s b).step x)
              ((M.trans ⟨w.1 - 2 * M.numConfigs,
                by have hwlt : w.1 < 3 * M.numConfigs := w.isLt; omega⟩ true).step x) =
              M.accept) := by
      intro m w t hwk ht
      induction hwk with
      | refl _ u =>
          subst ht
          refine ⟨fun hu s0 hs0 => ⟨[], ?_⟩, ?_, ?_⟩
          · rw [hs0]; apply Fin.ext; rfl
          · intro hu1 _; exfalso; exact hu1 M.accept.isLt
          · intro hu1 _; exfalso; exact hu1 M.accept.isLt
      | @step m u z _ hedge hrest ih =>
          have ih' := ih ht
          refine ⟨?_, ?_, ?_⟩
          · intro hu s0 hs0
            dsimp only [NSpaceMachine.edge, N, alwaysHalting_toNSpaceMachine] at hedge
            simp only [hu, ↓reduceDIte] at hedge
            by_cases hz : z.1 = M.numConfigs + u.1 ∨ z.1 = 2 * M.numConfigs + u.1
            · rcases hz with hz1 | hz2
              · obtain ⟨seq, hseq⟩ := ih'.2.1 (by omega) (by omega)
                refine ⟨false :: seq, ?_⟩
                dsimp only [List.foldl]
                have hidx : (⟨z.1 - M.numConfigs, by omega⟩ : Fin M.numConfigs) = s0 := by
                  rw [hs0]; apply Fin.ext; dsimp only; omega
                rwa [hidx] at hseq
              · obtain ⟨seq, hseq⟩ := ih'.2.2 (by omega) (by omega)
                refine ⟨true :: seq, ?_⟩
                dsimp only [List.foldl]
                have hidx : (⟨z.1 - 2 * M.numConfigs,
                    by have hzlt : z.1 < 3 * M.numConfigs := z.isLt; omega⟩ : Fin M.numConfigs) =
                    s0 := by
                  rw [hs0]; apply Fin.ext; dsimp only; omega
                rwa [hidx] at hseq
            · simp [hz, InputGuard.eval] at hedge
          · intro hu1 hu2
            dsimp only [NSpaceMachine.edge, N, alwaysHalting_toNSpaceMachine] at hedge
            simp only [hu1, hu2, ↓reduceDIte] at hedge
            by_cases hz : z.1 < M.numConfigs
            · simp only [hz, ↓reduceDIte] at hedge
              rw [DetTransition.toGuard_eval_iff] at hedge
              obtain ⟨seq, hseq⟩ := ih'.1 hz ⟨z.1, hz⟩ rfl
              exact ⟨seq, hedge ▸ hseq⟩
            · simp [hz, InputGuard.eval] at hedge
          · intro hu1 hu2
            dsimp only [NSpaceMachine.edge, N, alwaysHalting_toNSpaceMachine] at hedge
            simp only [hu1, hu2, ↓reduceDIte] at hedge
            by_cases hz : z.1 < M.numConfigs
            · simp only [hz, ↓reduceDIte] at hedge
              rw [DetTransition.toGuard_eval_iff] at hedge
              obtain ⟨seq, hseq⟩ := ih'.1 hz ⟨z.1, hz⟩ rfl
              exact ⟨seq, hedge ▸ hseq⟩
            · simp [hz, InputGuard.eval] at hedge
    obtain ⟨seq, hseq⟩ :=
      (hextract k N.start (mainCfg M.accept) hw rfl).1 M.start.isLt M.start (by apply Fin.ext; rfl)
    -- Convert `seq : List Bool` to `y : Fin M.timeSteps → Bool` using `alwaysHalts` + absorbing states.
    let y : Fin M.timeSteps → Bool := fun i => seq.getD i.1 false
    have hfold_eq : ∀ (m : Nat) (hm : 0 + m ≤ M.timeSteps) (s : Fin M.numConfigs)
        (l : List Bool),
        (∀ i : Fin m, l.getD i.1 false = y ⟨i.1, by omega⟩) →
        m ≤ l.length →
        robpRunFrom (M.toROBP x) s 0 m hm (fun i => y ⟨i.1, by omega⟩) =
          (l.take m).foldl (fun st b => (M.trans st b).step x) s := by
      intro m hm s l hget hlen
      induction m with
      | zero => simp [robpRunFrom]
      | succ m ih =>
          dsimp only [robpRunFrom]
          rw [ih (by omega) (fun i => hget ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) (by omega)]
          have htake : l.take (m + 1) = l.take m ++ [l[m]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hbit : y ⟨m, by omega⟩ = l[m]'(by omega) := by
            have hg := hget ⟨m, Nat.lt_succ_self m⟩
            rw [List.getD_eq_getElem _ _ (by omega)] at hg
            exact hg.symm
          rw [hbit]
          rfl
    refine ⟨y, ?_⟩
    unfold robpEval
    change decide (robpRunFrom (M.toROBP x) M.start 0 M.timeSteps (by omega) y = M.accept) = true
    rw [decide_eq_true_eq]
    by_cases hlen : M.timeSteps ≤ seq.length
    · have hrun := hfold_eq M.timeSteps (by omega) M.start seq (fun _ => rfl) hlen
      have hsplit : seq = seq.take M.timeSteps ++ seq.drop M.timeSteps :=
        (List.take_append_drop M.timeSteps seq).symm
      rw [hsplit, List.foldl_append] at hseq
      have hrun_eq : (seq.take M.timeSteps).foldl (fun st b => (M.trans st b).step x) M.start =
          robpRunFrom (M.toROBP x) M.start 0 M.timeSteps (by omega) y := hrun.symm
      rw [hrun_eq] at hseq
      rcases M.alwaysHalts x y with hacc | hrej
      · exact hacc
      · exfalso
        have hstay : ∀ (tail : List Bool),
            tail.foldl (fun st b => (M.trans st b).step x) M.reject = M.reject := by
          intro tail
          induction tail with
          | nil => rfl
          | cons b bs ihb =>
              dsimp only [List.foldl]
              rw [M.reject_absorbing x b]
              exact ihb
        change robpRunFrom (M.toROBP x) M.start 0 M.timeSteps (by omega) y = M.reject at hrej
        rw [hrej, hstay] at hseq
        exact M.accept_ne_reject hseq.symm
    · have hlt : seq.length < M.timeSteps := by omega
      have hsplit : M.timeSteps = seq.length + (M.timeSteps - seq.length) := by omega
      rw [robpRunFrom_congr_len (M.toROBP x) M.start 0 hsplit, robpRunFrom_add]
      have hpref : robpRunFrom (M.toROBP x) M.start 0 seq.length (by omega)
          (splitAddBits (fun t : Fin (seq.length + (M.timeSteps - seq.length)) =>
            y ⟨t.1, by omega⟩)).1 = M.accept := by
        have h1 := hfold_eq seq.length (by omega) M.start seq (fun _ => rfl) le_rfl
        rw [List.take_length] at h1
        have hbits : (splitAddBits (a := seq.length) (b := M.timeSteps - seq.length)
            (fun t => y ⟨t.1, by omega⟩)).1 = fun i => y ⟨i.1, by omega⟩ := rfl
        rw [hbits, h1, hseq]
      rw [hpref]
      exact alwaysHalting_accept_stay M x (0 + seq.length) (M.timeSteps - seq.length) (by omega) _
  · rintro ⟨y, hy⟩
    unfold robpEval at hy
    change decide (robpRunFrom (M.toROBP x) M.start 0 M.timeSteps (by omega) y = M.accept) = true at hy
    rw [decide_eq_true_eq] at hy
    have hwalk : ∀ (m : Nat) (hm : 0 + m ≤ M.timeSteps) (bits : Fin m → Bool),
        WalkLe (N.edge x) (2 * m) N.start (mainCfg (robpRunFrom (M.toROBP x) M.start 0 m hm bits)) := by
      intro m hm bits
      induction m with
      | zero => exact WalkLe.refl 0 N.start
      | succ m ih =>
          dsimp only [robpRunFrom]
          have h1 := ih (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
          have h2 := hstep_edge
            (robpRunFrom (M.toROBP x) M.start 0 m (by omega)
              (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩))
            (bits ⟨m, Nat.lt_succ_self m⟩)
          have hmul : 2 * (m + 1) = 2 * m + 2 := by ring
          rw [hmul]
          exact walkLe_trans h1 h2
    have hfin := hwalk M.timeSteps (by omega) y
    rw [hy] at hfin
    exact ⟨2 * M.timeSteps, hfin⟩

/-- Every language in `InBitBudgetedNL ndBits` lies in `Borodin77SpaceDepthEquivTheorem.InNL`. -/
theorem inBitBudgetedNL_implies_inNL {ndBits : Nat → Nat}
    {f : (n : Nat) → (Fin n → Bool) → Bool}
    (h : InBitBudgetedNL ndBits f) : InNL f := by
  obtain ⟨c, c₀, M, hM⟩ := h
  refine ⟨c + c₀ + 2, fun n => alwaysHalting_toNSpaceMachine (M n), fun n => ?_⟩
  obtain ⟨hspace, _, hacc⟩ := hM n
  refine ⟨?_, fun x => (alwaysHalting_toNSpaceMachine_accepts_iff (M n) x).trans (hacc x)⟩
  dsimp only [alwaysHalting_toNSpaceMachine]
  have hlog : 1 ≤ Nat.log2 (n + 2) + 1 := by omega
  nlinarith

end MachineModels

/-! ## Section 2: Corollary 3.2 — `RL → NL` `O(r / log^c n)` Nondeterministic-Bit Compression -/

section Corollary32

/-- **Block Potential-Preservation Inequality (`cor3_2_potential_set_dense`, Equations (3.4)–(3.6)):**
for any `M : ROBP W r`, layer `i` with `i + h ≤ r`, vertex `v : Fin W`, and threshold `ε ≤ 1`,
defining `W = {u ∈ L_{i + h} : p(u, v*) ≥ p(v, v*) - ε}`, we have `p(v, W) ≥ ε`. -/
theorem cor3_2_potential_set_dense {W r : Nat} (M : ROBP W r) (i h : Nat) (hih : i + h ≤ r)
    (v : Fin W) {ε : ℚ} (hε1 : ε ≤ 1) :
    let goodSet : Finset (Fin W) :=
      Finset.univ.filter fun u : Fin W =>
        acceptProbFrom M i (by omega) v - ε ≤ acceptProbFrom M (i + h) hih u
    ε ≤ reachSetProb M i (i + h) (by omega) hih v goodSet := by
  intro goodSet
  by_cases hle : ε ≤ acceptProbFrom M i (by omega) v
  · have hsplit := acceptProbFrom_split M i (i + h) (by omega) hih v
    have hpart :
        acceptProbFrom M i (by omega) v =
          (∑ u ∈ goodSet, reachProb M i (i + h) (by omega) hih v u *
              acceptProbFrom M (i + h) hih u) +
          (∑ u ∈ Finset.univ \ goodSet, reachProb M i (i + h) (by omega) hih v u *
              acceptProbFrom M (i + h) hih u) := by
      rw [hsplit]
      have hdisj : Disjoint goodSet (Finset.univ \ goodSet) := Finset.disjoint_sdiff
      have hunion : goodSet ∪ (Finset.univ \ goodSet) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ goodSet)
      rw [← Finset.sum_union hdisj, hunion]
    have hterm1 :
        ∑ u ∈ goodSet, reachProb M i (i + h) (by omega) hih v u *
            acceptProbFrom M (i + h) hih u ≤
          reachSetProb M i (i + h) (by omega) hih v goodSet := by
      unfold reachSetProb
      refine Finset.sum_le_sum fun u _ => ?_
      have hp0 := reachProb_nonneg M i (i + h) (by omega) hih v u
      have ha1 := acceptProbFrom_le_one M (i + h) hih u
      nlinarith
    have hterm2 :
        ∑ u ∈ Finset.univ \ goodSet, reachProb M i (i + h) (by omega) hih v u *
            acceptProbFrom M (i + h) hih u ≤
          acceptProbFrom M i (by omega) v - ε := by
      have h1 :
          ∑ u ∈ Finset.univ \ goodSet, reachProb M i (i + h) (by omega) hih v u *
              acceptProbFrom M (i + h) hih u ≤
            ∑ u ∈ Finset.univ \ goodSet, reachProb M i (i + h) (by omega) hih v u *
              (acceptProbFrom M i (by omega) v - ε) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hnot : u ∉ goodSet := (Finset.mem_sdiff.mp hu).2
        have hlt : acceptProbFrom M (i + h) hih u < acceptProbFrom M i (by omega) v - ε := by
          by_contra hge
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, not_lt.mp hge⟩)
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt)
          (reachProb_nonneg M i (i + h) (by omega) hih v u)
      have h2 :
          ∑ u ∈ Finset.univ \ goodSet, reachProb M i (i + h) (by omega) hih v u ≤ 1 := by
        calc
          ∑ u ∈ Finset.univ \ goodSet, reachProb M i (i + h) (by omega) hih v u
              ≤ ∑ u : Fin W, reachProb M i (i + h) (by omega) hih v u :=
                Finset.sum_le_univ_sum_of_nonneg fun u =>
                  reachProb_nonneg M i (i + h) (by omega) hih v u
          _ = 1 := sum_reachProb_eq_one M i (i + h) (by omega) hih v
      rw [← Finset.sum_mul] at h1
      have hnonneg : 0 ≤ acceptProbFrom M i (by omega) v - ε := by linarith
      exact le_trans h1 (by nlinarith)
    linarith
  · -- When `p(v, v*) < ε`, every state `u` has `p(u, v*) ≥ 0 > p(v, v*) - ε`, so `goodSet = univ`.
    have huniv : goodSet = Finset.univ := by
      ext u
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have ha0 := acceptProbFrom_nonneg M (i + h) hih u
      linarith
    rw [huniv, reachSetProb_univ]
    exact hε1

/-- **Hoza–Zuckerman Corollary 3.2 Single-Block HSG Preservation (`cor3_2_potential_preservation`,
Equation (3.3)):**
for any `M : ROBP W r`, layer `i` (`i + h ≤ r`), vertex `v : Fin W`, `ε ≤ 1`, and any `ε`-HSG
`G : Seed → (Fin h → Bool)` for width-`W`, length-`h` ROBPs, there exists a seed `s : Seed` such
that reading `G s` from `(i, v)` reaches a state `u` at layer `i + h` with
`p(u, v*) ≥ p(v, v*) - ε`. -/
theorem cor3_2_potential_preservation {Seed : Type} [Fintype Seed]
    {W r : Nat} (M : ROBP W r) (i h : Nat) (hih : i + h ≤ r) (v : Fin W)
    {ε : ℚ} (hε1 : ε ≤ 1)
    {G : Seed → (Fin h → Bool)} (hG : IsHSG W h G ε) :
    ∃ s : Seed,
      acceptProbFrom M i (by omega) v - ε ≤
        acceptProbFrom M (i + h) hih (robpRunFrom M v i h hih (G s)) := by
  let goodSet : Finset (Fin W) :=
    Finset.univ.filter fun u : Fin W =>
      acceptProbFrom M i (by omega) v - ε ≤ acceptProbFrom M (i + h) hih u
  let Mblock : ROBP W h :=
    { start := v
      step := fun k s b => M.step ⟨i + k.1, by omega⟩ s b
      acc := fun u => decide (u ∈ goodSet) }
  have hrun : ∀ (m : Nat) (hm : 0 + m ≤ h) (bits : Fin m → Bool),
      robpRunFrom Mblock v 0 m hm bits = robpRunFrom M v i m (by omega) bits := by
    intro m hm bits
    induction m with
    | zero => rfl
    | succ m ih =>
        dsimp only [robpRunFrom]
        rw [ih (by omega)]
        dsimp only [Mblock]
        congr 2
        omega
  have hprob : robpProb Mblock (unifDist (Fin h → Bool)) =
      reachSetProb M i (i + h) (by omega) hih v goodSet := by
    rw [reachSetProb_eq_probEvent]
    unfold robpProb robpEval probEvent
    have hsub : i + h - i = h := by omega
    let eSub : (Fin h → Bool) ≃ (Fin (i + h - i) → Bool) :=
      Equiv.piCongrLeft' (fun _ => Bool) (finCongr hsub.symm)
    have hsum := Fintype.sum_bijective eSub eSub.bijective
      (fun bits : Fin h → Bool =>
        if decide (robpRunFrom M v i (i + h - i) (by omega) (eSub bits) ∈ goodSet) = true then
          (unifDist (Fin (i + h - i) → Bool)).p (eSub bits)
        else 0)
      (fun bits : Fin (i + h - i) → Bool =>
        if decide (robpRunFrom M v i (i + h - i) (by omega) bits ∈ goodSet) = true then
          (unifDist (Fin (i + h - i) → Bool)).p bits
        else 0)
      (fun _ => rfl)
    rw [← hsum]
    refine Finset.sum_congr rfl fun bits _ => ?_
    have h1 : robpRunFrom Mblock v 0 h (by omega) bits = robpRunFrom M v i h hih bits :=
      hrun h (by omega) bits
    have h2 : robpRunFrom M v i (i + h - i) (by omega) (eSub bits) =
        robpRunFrom M v i h hih bits := by
      rw [robpRunFrom_congr_len M v i hsub]
      congr 1
    change (if Mblock.acc (robpRunFrom Mblock v 0 h (by omega) bits) = true then
        (unifDist (Fin h → Bool)).p bits else 0) = _
    rw [h1, h2]
    simp [unifDist_apply, Mblock]
  have hdense := cor3_2_potential_set_dense M i h hih v hε1
  obtain ⟨s, hs⟩ := hG Mblock (hprob.symm ▸ hdense)
  refine ⟨s, ?_⟩
  unfold robpEval at hs
  rw [hrun h (by omega) (G s)] at hs
  have hmem : robpRunFrom M v i h hih (G s) ∈ goodSet := by simpa [Mblock] using hs
  exact (Finset.mem_filter.mp hmem).2

/-- Block-chained HSG string builder feeding `q = r / h` full `h`-bit blocks plus the final
`r % h`-bit tail from `q + 1` seeds `seeds : Fin (r / h + 1) → Seed`. -/
def blockChainedBits {Seed : Type} {h r : Nat} (hh : 1 ≤ h)
    (G : Seed → (Fin h → Bool)) (seeds : Fin (r / h + 1) → Seed) : Fin r → Bool :=
  fun i => G (seeds ⟨i.1 / h, by
    have hdiv : i.1 / h ≤ r / h := Nat.div_le_div_right (le_of_lt i.isLt)
    omega⟩) ⟨i.1 % h, Nat.mod_lt i.1 (by omega)⟩

/-- **Hoza–Zuckerman Corollary 3.2 Complete Block-Chained Simulation with Footnote 3 Branch
(`cor3_2_block_hsg_simulation`):**
given any `M : ROBP W r` with `r ≤ W`, `1 ≤ h`, `0 < δ`, `ε = δ / W ≤ 1`, and an `ε`-HSG
`G : Seed → (Fin h → Bool)` for width-`W`, length-`h` ROBPs:
1. **Footnote 3 (`r < h`):** deterministic seed enumeration over `Seed` (`0` nondeterministic bits)
   decides `M` exactly whenever `robpProb M = 0 ∨ 2 * δ ≤ robpProb M`.
2. **Main regime (`h ≤ r`):** nondeterministic simulation over `seeds : Fin (r / h + 1) → Seed`
   via `blockChainedBits` is sound (never accepts when `robpProb M = 0`) and complete (some seed
   tuple causes `M` to accept whenever `2 * δ ≤ robpProb M`). -/
theorem cor3_2_block_hsg_simulation {Seed : Type} [Fintype Seed]
    {W r h : Nat} (hW : 0 < W) (hrW : r ≤ W) (hh : 1 ≤ h)
    {δ : ℚ} (hδ : 0 < δ) (hε1 : δ / (W : ℚ) ≤ 1)
    {G : Seed → (Fin h → Bool)} (hG : IsHSG W h G (δ / (W : ℚ)))
    (M : ROBP W r) :
    -- (1) Footnote 3 branch (`r < h`): 0 nondeterministic bits via deterministic enumeration.
    (∀ hr : r < h,
      (robpProb M (unifDist (Fin r → Bool)) = 0 →
        ∀ s : Seed, robpEval M (takePrefixBits (le_of_lt hr) (G s)) = false) ∧
      (2 * δ ≤ robpProb M (unifDist (Fin r → Bool)) →
        ∃ s : Seed, robpEval M (takePrefixBits (le_of_lt hr) (G s)) = true)) ∧
    -- (2) Main branch (`h ≤ r`): `r / h + 1` HSG seeds via `blockChainedBits`.
    ((robpProb M (unifDist (Fin r → Bool)) = 0 →
        ∀ seeds : Fin (r / h + 1) → Seed, robpEval M (blockChainedBits hh G seeds) = false) ∧
     (2 * δ ≤ robpProb M (unifDist (Fin r → Bool)) →
        ∃ seeds : Fin (r / h + 1) → Seed, robpEval M (blockChainedBits hh G seeds) = true)) := by
  have hWpos : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
  have hWge1 : (1 : ℚ) ≤ (W : ℚ) := by exact_mod_cast hW
  have hε_le_δ : δ / (W : ℚ) ≤ δ := div_le_self (le_of_lt hδ) hWge1
  refine ⟨?_, ?_⟩
  · -- Footnote 3 (`r < h`)
    intro hr
    refine ⟨fun h0 s => robpEval_eq_false_of_prob_zero h0 _, fun h2δ => ?_⟩
    have hpref := isHSG_takePrefix (le_of_lt hr) hG
    exact hpref M (le_trans hε_le_δ (by linarith))
  · -- Main branch (`r / h + 1` seeds)
    refine ⟨fun h0 seeds => robpEval_eq_false_of_prob_zero h0 _, fun h2δ => ?_⟩
    set q := r / h
    have hqh_le : q * h ≤ r := by
      dsimp only [q]
      rw [Nat.mul_comm]
      exact Nat.mul_div_le r h
    -- Inductively build the first `k ≤ q` seeds preserving potential `≥ 2 * δ - k * (δ / W)`.
    have hchain : ∀ (k : Nat) (hk : k ≤ q),
        ∃ seeds : Fin (q + 1) → Seed,
          2 * δ - (k : ℚ) * (δ / (W : ℚ)) ≤
            acceptProbFrom M (k * h) (by
              have : k * h ≤ q * h := Nat.mul_le_mul_right h hk
              omega)
              (robpRunFrom M M.start 0 (k * h) (by
                have : k * h ≤ q * h := Nat.mul_le_mul_right h hk
                omega)
                (fun i => blockChainedBits hh G seeds ⟨i.1, by
                  have : k * h ≤ q * h := Nat.mul_le_mul_right h hk
                  omega⟩)) := by
      intro k hk
      induction k with
      | zero =>
          -- `G` is nonempty because `hG` hits the all-accepting ROBP (Wait: `0 < W` gives `⟨0, hW⟩`).
          let Mtrue : ROBP W h :=
            { start := ⟨0, hW⟩, step := fun _ s _ => s, acc := fun _ => true }
          have hprob1 : robpProb Mtrue (unifDist (Fin h → Bool)) = 1 := by
            unfold robpProb robpEval probEvent
            simp only [Mtrue, ↓reduceIte]
            exact (unifDist _).sum_one
          obtain ⟨s₀, _⟩ := hG Mtrue (hprob1.symm ▸ hε1)
          refine ⟨fun _ => s₀, ?_⟩
          have h0 : acceptProbFrom M (0 * h) (by omega)
              (robpRunFrom M M.start 0 (0 * h) (by omega)
                (fun i => blockChainedBits (r := r) hh G (fun _ => s₀) ⟨i.1, by omega⟩)) =
              robpProb M (unifDist (Fin r → Bool)) := by
            rw [robpRunFrom_congr_len M M.start 0 (Nat.zero_mul h)]
            dsimp only [robpRunFrom]
            rw [acceptProbFrom_congr M (Nat.zero_mul h)]
            exact acceptProbFrom_zero_eq_robpProb M
          rw [h0]
          simp only [Nat.cast_zero, zero_mul, sub_zero]
          exact h2δ
      | succ k ih =>
          obtain ⟨seeds, hseeds⟩ := ih (Nat.le_of_succ_le hk)
          have hkh_le : k * h + h ≤ r := by
            have : (k + 1) * h ≤ q * h := Nat.mul_le_mul_right h hk
            have heq : (k + 1) * h = k * h + h := Nat.succ_mul k h
            omega
          let v := robpRunFrom M M.start 0 (k * h) (by omega)
            (fun i => blockChainedBits hh G seeds ⟨i.1, by omega⟩)
          obtain ⟨sk, hsk⟩ := cor3_2_potential_preservation M (k * h) h hkh_le v hε1 hG
          let seeds' : Fin (q + 1) → Seed := fun j => if j.1 = k then sk else seeds j
          refine ⟨seeds', ?_⟩
          have hkh_eq : (k + 1) * h = k * h + h := Nat.succ_mul k h
          have hrun_eq :
              robpRunFrom M M.start 0 ((k + 1) * h) (by omega)
                  (fun i => blockChainedBits hh G seeds' ⟨i.1, by omega⟩) =
                robpRunFrom M v (k * h) h hkh_le (G sk) := by
            rw [robpRunFrom_congr_len M M.start 0 hkh_eq, robpRunFrom_add]
            have h1 : (splitAddBits (a := k * h) (b := h)
                (fun i => blockChainedBits hh G seeds' ⟨i.1, by omega⟩)).1 =
                fun i => blockChainedBits hh G seeds ⟨i.1, by omega⟩ := by
              funext i
              dsimp only [splitAddBits, blockChainedBits, seeds']
              have hdiv : i.1 / h < k :=
                Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)
              have hne : i.1 / h ≠ k := by omega
              simp [hne]
            have h2 : (splitAddBits (a := k * h) (b := h)
                (fun i => blockChainedBits hh G seeds' ⟨i.1, by omega⟩)).2 = G sk := by
              funext j
              dsimp only [splitAddBits, blockChainedBits, seeds']
              have hdiv : (k * h + j.1) / h = k := by
                rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < h),
                  Nat.div_eq_of_lt j.isLt, add_zero]
              have hmod : (k * h + j.1) % h = j.1 := by
                rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
                  Nat.mod_eq_of_lt j.isLt]
              simp only [hdiv, ↓reduceIte]
              congr 1
              exact Fin.ext hmod
            rw [h1, h2]
            exact robpRunFrom_congr_start M v (Nat.zero_add (k * h)) h (by omega) (G sk)
          rw [hrun_eq, acceptProbFrom_congr M hkh_eq (by omega)]
          have hcast : ((k + 1 : Nat) : ℚ) * (δ / (W : ℚ)) =
              (k : ℚ) * (δ / (W : ℚ)) + δ / (W : ℚ) := by push_cast; ring
          linarith
    obtain ⟨seeds, hseeds⟩ := hchain q le_rfl
    -- After `q` blocks, `q ≤ r ≤ W`, so `q * (δ / W) ≤ δ` and remaining acceptance prob ≥ `δ ≥ ε`.
    let vq := robpRunFrom M M.start 0 (q * h) (by omega)
      (fun i => blockChainedBits hh G seeds ⟨i.1, by omega⟩)
    have hq_le_W : (q : ℚ) ≤ (W : ℚ) := by
      have h1 : q ≤ q * h := Nat.le_mul_of_pos_right q (by omega)
      exact_mod_cast (le_trans h1 (le_trans hqh_le hrW))
    have hqε_le_δ : (q : ℚ) * (δ / (W : ℚ)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hWpos]
      nlinarith
    have hvq_ge : δ / (W : ℚ) ≤ acceptProbFrom M (q * h) hqh_le vq := by
      linarith
    -- Handle the final tail of length `rem = r - q * h < h` using `isHSG_takePrefix`.
    set rem := r - q * h
    have hrem_lt : rem < h := by
      have hdm : h * (r / h) + r % h = r := Nat.div_add_mod r h
      have hmod : r % h < h := Nat.mod_lt r (by omega)
      dsimp only [rem, q]
      rw [Nat.mul_comm] at hdm
      omega
    let Mtail : ROBP W rem :=
      { start := vq
        step := fun k s b => M.step ⟨q * h + k.1, by omega⟩ s b
        acc := M.acc }
    have htail_run : ∀ (m : Nat) (hm : 0 + m ≤ rem) (bits : Fin m → Bool),
        robpRunFrom Mtail vq 0 m hm bits = robpRunFrom M vq (q * h) m (by omega) bits := by
      intro m hm bits
      induction m with
      | zero => rfl
      | succ m ih =>
          dsimp only [robpRunFrom]
          rw [ih (by omega)]
          dsimp only [Mtail]
          congr 2
          omega
    have htail_prob : robpProb Mtail (unifDist (Fin rem → Bool)) =
        acceptProbFrom M (q * h) hqh_le vq := by
      unfold robpProb robpEval acceptProbFrom probEvent
      refine Finset.sum_congr rfl fun bits _ => ?_
      change (if Mtail.acc (robpRunFrom Mtail vq 0 rem (by omega) bits) = true then
          (unifDist (Fin rem → Bool)).p bits else 0) = _
      rw [htail_run rem (by omega) bits]
    have hG_tail := isHSG_takePrefix (le_of_lt hrem_lt) hG
    obtain ⟨sq, hsq⟩ := hG_tail Mtail (htail_prob.symm ▸ hvq_ge)
    let seeds' : Fin (q + 1) → Seed := fun j => if j.1 = q then sq else seeds j
    refine ⟨seeds', ?_⟩
    unfold robpEval
    have hr_split : r = q * h + rem := by dsimp only [rem]; omega
    rw [robpRunFrom_congr_len M M.start 0 hr_split, robpRunFrom_add]
    have h1 : (splitAddBits (a := q * h) (b := rem)
        (fun i => blockChainedBits hh G seeds' ⟨i.1, by omega⟩)).1 =
        fun i => blockChainedBits hh G seeds ⟨i.1, by omega⟩ := by
      funext i
      dsimp only [splitAddBits, blockChainedBits, seeds']
      have hdiv : i.1 / h < q := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using i.isLt)
      have hne : i.1 / h ≠ q := by omega
      simp [hne]
    have h2 : (splitAddBits (a := q * h) (b := rem)
        (fun i => blockChainedBits hh G seeds' ⟨i.1, by omega⟩)).2 =
        takePrefixBits (le_of_lt hrem_lt) (G sq) := by
      funext j
      dsimp only [splitAddBits, blockChainedBits, seeds', takePrefixBits]
      have hlt_h : j.1 < h := lt_trans j.isLt hrem_lt
      have hdiv : (q * h + j.1) / h = q := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < h),
          Nat.div_eq_of_lt hlt_h, add_zero]
      have hmod : (q * h + j.1) % h = j.1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt_h]
      simp only [hdiv, ↓reduceIte]
      congr 1
      exact Fin.ext hmod
    rw [h1, h2]
    rw [robpRunFrom_congr_start M vq (Nat.zero_add (q * h)) rem (by omega)]
    rw [← htail_run rem (by omega)]
    exact hsq

/-- **Corollary 3.2 Nondeterministic-Bit Compression Accounting (`cor3_2_nd_bit_bound`):**
with block length `h = L ^ (c + 1)` (`L = Nat.log2 (n + 2) + 1 ≥ 1`) and `O(L)`-bit HSG seeds
(`s ≤ C_s * L`), the number of nondeterministic bits used by Corollary 3.2 (zero when `r < h` by
Footnote 3, and `(r / h + 1) * s` when `h ≤ r`) is at most `2 * C_s * (r / L ^ c) + 2 * C_s` —
i.e. `O(r / log^c n)` for any constant `c ∈ ℕ`. -/
theorem cor3_2_nd_bit_bound (c C_s L r s : Nat) (hL : 1 ≤ L) (hs : s ≤ C_s * L) :
    (if r < L ^ (c + 1) then 0 else (r / L ^ (c + 1) + 1) * s) ≤
      2 * C_s * (r / L ^ c) + 2 * C_s := by
  by_cases hlt : r < L ^ (c + 1)
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hge : L ^ (c + 1) ≤ r := not_lt.mp hlt
    have hpos : 0 < L ^ (c + 1) := Nat.pow_pos (by omega)
    have hdiv_pos : 1 ≤ r / L ^ (c + 1) := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
    have hdiv_step : (r / L ^ (c + 1)) * L ≤ r / L ^ c := by
      have hpow : L ^ (c + 1) = L ^ c * L := Nat.pow_succ L c
      rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (r / L ^ c) L
    calc
      (r / L ^ (c + 1) + 1) * s
          ≤ (2 * (r / L ^ (c + 1))) * (C_s * L) :=
            Nat.mul_le_mul (by omega) hs
      _ = 2 * C_s * ((r / L ^ (c + 1)) * L) := by ring
      _ ≤ 2 * C_s * (r / L ^ c) := Nat.mul_le_mul_left _ hdiv_step
      _ ≤ 2 * C_s * (r / L ^ c) + 2 * C_s := Nat.le_add_right _ _

end Corollary32

/-! ## Section 3: Corollary 4.1 — `RL_ε ⊆ DSPACE(log^{3/2} n + log n log log(1 / ε))` -/

section Corollary41

/-- Guarded Hoza–Zuckerman Corollary 4.1 path-length bound `max 1 ⌈log₂(1 / ε)⌉` for
`ε = 1 / invEps`, preventing the degenerate `0`-edge failure at `ε = 1` (`invEps = 1`). -/
def hzPathLenBound (invEps : Nat) : Nat :=
  max 1 (Nat.clog 2 invEps)

/-- Number of Boolean matrix-squaring rounds `⌈log₂(max 1 ⌈log₂(1 / ε)⌉)⌉` used by Savitch's
algorithm in Corollary 4.1 (`O(log log(1 / ε))`). -/
def hz18SavitchRounds (invEps : Nat) : Nat :=
  Nat.clog 2 (hzPathLenBound invEps)

/-- Flattened vertex index `(i, v) ↦ i * W + v` in the `(r + 1) * W`-vertex layered ROBP graph. -/
def layerIdx {W r : Nat} (i : Fin (r + 1)) (v : Fin W) : Fin ((r + 1) * W) :=
  ⟨i.1 * W + v.1, by
    have h1 : (i.1 + 1) * W ≤ (r + 1) * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.isLt)
    have h2 : (i.1 + 1) * W = i.1 * W + W := Nat.succ_mul i.1 W
    omega⟩

/-- Recover the layer index `idx / W` from a flattened vertex `idx : Fin ((r + 1) * W)`. -/
def layerOfIdx {W r : Nat} (_hW : 0 < W) (idx : Fin ((r + 1) * W)) : Fin (r + 1) :=
  ⟨idx.1 / W, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using idx.isLt)⟩

/-- Recover the state index `idx % W` from a flattened vertex `idx : Fin ((r + 1) * W)`. -/
def stateOfIdx {W r : Nat} (hW : 0 < W) (idx : Fin ((r + 1) * W)) : Fin W :=
  ⟨idx.1 % W, Nat.mod_lt idx.1 hW⟩

/-- `layerIdx` recovers its flattened index via `layerOfIdx` and `stateOfIdx`. -/
theorem layerIdx_layerOfIdx_stateOfIdx {W r : Nat} (hW : 0 < W) (idx : Fin ((r + 1) * W)) :
    layerIdx (layerOfIdx hW idx) (stateOfIdx hW idx) = idx := by
  apply Fin.ext
  dsimp only [layerIdx, layerOfIdx, stateOfIdx]
  have h := Nat.div_add_mod idx.1 W
  rw [Nat.mul_comm] at h
  exact h

/-- `layerOfIdx` inverts the first coordinate of `layerIdx`. -/
theorem layerOfIdx_layerIdx {W r : Nat} (hW : 0 < W) (i : Fin (r + 1)) (v : Fin W) :
    layerOfIdx hW (layerIdx i v) = i := by
  apply Fin.ext
  dsimp only [layerOfIdx, layerIdx]
  rw [Nat.mul_comm, Nat.mul_add_div hW, Nat.div_eq_of_lt v.isLt, add_zero]

/-- `stateOfIdx` inverts the second coordinate of `layerIdx`. -/
theorem stateOfIdx_layerIdx {W r : Nat} (hW : 0 < W) (i : Fin (r + 1)) (v : Fin W) :
    stateOfIdx hW (layerIdx i v) = v := by
  apply Fin.ext
  dsimp only [stateOfIdx, layerIdx]
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]

/-- Reflexive reachability probability `reachProb M i i le_rfl hi u u = 1`. -/
theorem reachProb_self_eq_one {W r : Nat} (M : ROBP W r) (i : Nat) (hi : i ≤ r) (u : Fin W) :
    reachProb M i i le_rfl hi u u = 1 := by
  unfold reachProb probEvent
  have hsub : i - i = 0 := Nat.sub_self i
  have hcard : Fintype.card (Fin (i - i) → Bool) = 1 := by rw [hsub]; simp
  have hval : ∀ bits : Fin (i - i) → Bool,
      robpRunFrom M u i (i - i) (by omega) bits = u := by
    intro bits
    rw [robpRunFrom_congr_len M u i hsub]
    rfl
  simp only [hval, decide_true, ↓reduceIte, unifDist_apply, hcard, Nat.cast_one, inv_one]
  rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]

/-- **Corollary 4.1 Progress-Edge Existence (`cor4_1_progress_edge`, guard `8 ≤ r`):**
for every `M : ROBP W r` with `0 < W` and `8 ≤ r`, and every non-final vertex `(i, v)` (`i < r`),
there exist `1 ≤ h` (`i + h ≤ r`) and a vertex `u : Fin W` such that:
1. `reachProb M i (i + h) _ _ v u ≥ 2 / (W * r²)` (which equals `2 / W³` when `r = W`);
2. either `(i + h = r ∧ M.acc u = true)` OR `2 * p(v, v*) ≤ p(u, v*)`;
3. whenever `2 / r ≤ p(v, v*)`, we directly reach an accepting vertex (`i + h = r ∧ M.acc u = true`). -/
theorem cor4_1_progress_edge {W r : Nat} (M : ROBP W r) (hW : 0 < W) (hr : 8 ≤ r)
    (i : Nat) (hi : i < r) (v : Fin W) :
    ∃ (h : Nat) (hh : 1 ≤ h) (hih : i + h ≤ r) (u : Fin W),
      2 / ((W : ℚ) * (r : ℚ) ^ 2) ≤ reachProb M i (i + h) (by omega) hih v u ∧
      ((i + h = r ∧ M.acc u = true) ∨
        2 * acceptProbFrom M i (Nat.le_of_lt hi) v ≤ acceptProbFrom M (i + h) hih u) ∧
      (2 / (r : ℚ) ≤ acceptProbFrom M i (Nat.le_of_lt hi) v →
        i + h = r ∧ M.acc u = true) := by
  obtain ⟨h, hh, hih, Λ, hΛne, hreach, hprog, hlarge⟩ :=
    hz18_lemma2_1_progress_set M (by omega) i hi v
  -- By pigeonhole over `u ∈ Λ` (`Λ.card ≤ W`), some `u ∈ Λ` has `p(v, u) ≥ 2 / (W * r²)`.
  have hex_u : ∃ u ∈ Λ, 2 / ((W : ℚ) * (r : ℚ) ^ 2) ≤ reachProb M i (i + h) (by omega) hih v u := by
    by_contra hall
    push Not at hall
    have hlt : reachSetProb M i (i + h) (by omega) hih v Λ <
        ∑ _u ∈ Λ, (2 / ((W : ℚ) * (r : ℚ) ^ 2)) := by
      unfold reachSetProb
      exact Finset.sum_lt_sum_of_nonempty hΛne fun u hu => hall u hu
    have hcard_le : (Λ.card : ℚ) ≤ (W : ℚ) := by
      have h1 : Λ.card ≤ Fintype.card (Fin W) := Finset.card_le_univ Λ
      rw [Fintype.card_fin] at h1
      exact_mod_cast h1
    have hWpos : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
    have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
    have hsum_le : (∑ _u ∈ Λ, (2 / ((W : ℚ) * (r : ℚ) ^ 2))) ≤ 2 / (r : ℚ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Λ.card : ℚ) * (2 / ((W : ℚ) * (r : ℚ) ^ 2))
            ≤ (W : ℚ) * (2 / ((W : ℚ) * (r : ℚ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 / (r : ℚ) ^ 2 := by
              have hWne : (W : ℚ) ≠ 0 := ne_of_gt hWpos
              have hrne : (r : ℚ) ≠ 0 := ne_of_gt hrpos
              field_simp [hWne, hrne]
    linarith
  obtain ⟨u, huΛ, hpu⟩ := hex_u
  refine ⟨h, hh, hih, u, hpu, ?_, ?_⟩
  · rcases hprog with ⟨hir, hΛeq⟩ | hband
    · refine Or.inl ⟨hir, ?_⟩
      rw [hΛeq] at huΛ
      exact (mem_acceptSet M u).mp huΛ
    · refine Or.inr ?_
      have hb := hband u huΛ
      have hge2 : (2 : ℚ) ≤ (r : ℚ) / 4 := by
        have hr8 : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
        linarith
      have hα0 := acceptProbFrom_nonneg M i (Nat.le_of_lt hi) v
      nlinarith
  · intro hge
    obtain ⟨hir, hΛeq⟩ := hlarge hge
    refine ⟨hir, ?_⟩
    rw [hΛeq] at huΛ
    exact (mem_acceptSet M u).mp huΛ

/-- **Saks–Zhou Reachability Distinguisher Specification (`IsSaksZhouDistinguisher`):**
a Boolean adjacency relation `E` on the `(r + 1) * W` layered vertices of `M : ROBP W r` is a
`(2 / (W * r²))`-reachability distinguisher if:
1. every edge `E u v = true` respects layer order and has strictly positive reachability
   probability `p(u, v) > 0` (equivalently `p(u, v) = 0 → E u v = false`);
2. every forward pair with `p(u, v) ≥ 2 / (W * r²)` (`2 / W³` when `r = W`) has `E u v = true`. -/
def IsSaksZhouDistinguisher {W r : Nat} (M : ROBP W r)
    (E : Fin ((r + 1) * W) → Fin ((r + 1) * W) → Bool) : Prop :=
  (∀ (i₁ i₂ : Fin (r + 1)) (u₁ u₂ : Fin W),
    E (layerIdx i₁ u₁) (layerIdx i₂ u₂) = true →
      ∃ hij : i₁.1 ≤ i₂.1, 0 < reachProb M i₁.1 i₂.1 hij (by omega) u₁ u₂) ∧
  (∀ (i₁ i₂ : Fin (r + 1)) (hij : i₁.1 ≤ i₂.1) (u₁ u₂ : Fin W),
    2 / ((W : ℚ) * (r : ℚ) ^ 2) ≤ reachProb M i₁.1 i₂.1 hij (by omega) u₁ u₂ →
      E (layerIdx i₁ u₁) (layerIdx i₂ u₂) = true)

/-- Soundness of arbitrary-length walks in any Saks–Zhou distinguisher graph: if `WalkLe E k`
connects `(i₁, u₁)` to `(i₂, u₂)`, then `i₁ ≤ i₂` and `0 < reachProb M i₁ i₂ _ _ u₁ u₂`. -/
theorem walkLe_saksZhou_pos_reach {W r : Nat} (hW : 0 < W) {M : ROBP W r}
    {E : Fin ((r + 1) * W) → Fin ((r + 1) * W) → Bool}
    (hSZ : IsSaksZhouDistinguisher M E) {k : Nat}
    {idx₁ idx₂ : Fin ((r + 1) * W)} (hw : WalkLe E k idx₁ idx₂) :
    ∃ hij : (layerOfIdx hW idx₁).1 ≤ (layerOfIdx hW idx₂).1,
      0 < reachProb M (layerOfIdx hW idx₁).1 (layerOfIdx hW idx₂).1 hij (by omega)
        (stateOfIdx hW idx₁) (stateOfIdx hW idx₂) := by
  induction hw with
  | refl _ u =>
      refine ⟨le_rfl, ?_⟩
      rw [reachProb_self_eq_one]
      norm_num
  | @step k u w v hedge _ ih =>
      have hedge' : E (layerIdx (layerOfIdx hW u) (stateOfIdx hW u))
          (layerIdx (layerOfIdx hW w) (stateOfIdx hW w)) = true := by
        rwa [layerIdx_layerOfIdx_stateOfIdx hW u, layerIdx_layerOfIdx_stateOfIdx hW w]
      obtain ⟨h1, hp1⟩ := hSZ.1 _ _ _ _ hedge'
      obtain ⟨h2, hp2⟩ := ih
      refine ⟨le_trans h1 h2, ?_⟩
      rw [reachProb_add M (layerOfIdx hW u).1 (layerOfIdx hW w).1 (layerOfIdx hW v).1
        h1 h2 (by omega)]
      have hterm_pos : 0 < reachProb M (layerOfIdx hW u).1 (layerOfIdx hW w).1 h1 (by omega)
          (stateOfIdx hW u) (stateOfIdx hW w) *
        reachProb M (layerOfIdx hW w).1 (layerOfIdx hW v).1 h2 (by omega)
          (stateOfIdx hW w) (stateOfIdx hW v) := mul_pos hp1 hp2
      have hle :
          reachProb M (layerOfIdx hW u).1 (layerOfIdx hW w).1 h1 (by omega)
            (stateOfIdx hW u) (stateOfIdx hW w) *
          reachProb M (layerOfIdx hW w).1 (layerOfIdx hW v).1 h2 (by omega)
            (stateOfIdx hW w) (stateOfIdx hW v) ≤
          ∑ s : Fin W,
            reachProb M (layerOfIdx hW u).1 (layerOfIdx hW w).1 h1 (by omega)
              (stateOfIdx hW u) s *
            reachProb M (layerOfIdx hW w).1 (layerOfIdx hW v).1 h2 (by omega)
              s (stateOfIdx hW v) :=
        Finset.single_le_sum
          (fun s _ => mul_nonneg (reachProb_nonneg ..) (reachProb_nonneg ..))
          (Finset.mem_univ (stateOfIdx hW w))
      linarith

/-- **Hoza–Zuckerman Corollary 4.1 Exact Bounded-Length Path Theorem
(`cor4_1_threshold_digraph_path_iff`):**
assume `0 < W`, `8 ≤ r`, `1 ≤ invEps`, and `IsSaksZhouDistinguisher M E`.
1. **Soundness:** if `robpProb M (unifDist _) = 0`, then for EVERY step budget `k` and every
   accepting state `vAcc` (`M.acc vAcc = true`), `¬ WalkLe E k (layerIdx 0 M.start) (layerIdx r vAcc)`.
2. **Completeness:** if `1 / invEps ≤ robpProb M (unifDist _)`, then there exists an accepting
   state `vAcc` (`M.acc vAcc = true`) with
   `WalkLe E (hzPathLenBound invEps) (layerIdx 0 M.start) (layerIdx r vAcc)` where
   `hzPathLenBound invEps = max 1 (Nat.clog 2 invEps)`. -/
theorem cor4_1_threshold_digraph_path_iff {W r invEps : Nat}
    (hW : 0 < W) (hr : 8 ≤ r) (hinv : 1 ≤ invEps)
    {M : ROBP W r} {E : Fin ((r + 1) * W) → Fin ((r + 1) * W) → Bool}
    (hSZ : IsSaksZhouDistinguisher M E) :
    (robpProb M (unifDist (Fin r → Bool)) = 0 →
      ∀ (k : Nat) (vAcc : Fin W), M.acc vAcc = true →
        ¬ WalkLe E k (layerIdx ⟨0, by omega⟩ M.start) (layerIdx ⟨r, by omega⟩ vAcc)) ∧
    (1 / (invEps : ℚ) ≤ robpProb M (unifDist (Fin r → Bool)) →
      ∃ vAcc : Fin W, M.acc vAcc = true ∧
        WalkLe E (hzPathLenBound invEps)
          (layerIdx ⟨0, by omega⟩ M.start) (layerIdx ⟨r, by omega⟩ vAcc)) := by
  refine ⟨?_, ?_⟩
  · -- Soundness
    intro hzero k vAcc hacc hw
    obtain ⟨hij, hpos⟩ := walkLe_saksZhou_pos_reach hW hSZ hw
    have hi1 : (layerOfIdx hW (layerIdx (⟨0, by omega⟩ : Fin (r + 1)) M.start)).1 = 0 := by
      rw [layerOfIdx_layerIdx hW]
    have hi2 : (layerOfIdx hW (layerIdx (⟨r, by omega⟩ : Fin (r + 1)) vAcc)).1 = r := by
      rw [layerOfIdx_layerIdx hW]
    have hs1 : stateOfIdx hW (layerIdx (⟨0, by omega⟩ : Fin (r + 1)) M.start) = M.start :=
      stateOfIdx_layerIdx hW _ _
    have hs2 : stateOfIdx hW (layerIdx (⟨r, by omega⟩ : Fin (r + 1)) vAcc) = vAcc :=
      stateOfIdx_layerIdx hW _ _
    rw [hs1, hs2] at hpos
    have hcongr : ∀ {a b : Nat} (ha : a = 0) (hb : b = r) (hab : a ≤ b) (hbr : b ≤ r),
        reachProb M a b hab hbr M.start vAcc =
          reachProb M 0 r (Nat.zero_le r) le_rfl M.start vAcc := by
      intro a b ha hb hab hbr
      subst ha hb; rfl
    rw [hcongr hi1 hi2 hij (by omega)] at hpos
    have hle_acc : reachProb M 0 r (Nat.zero_le r) le_rfl M.start vAcc ≤
        robpProb M (unifDist (Fin r → Bool)) := by
      rw [← acceptProbFrom_zero_eq_robpProb, acceptProbFrom_eq_reachSetProb]
      unfold reachSetProb
      exact Finset.single_le_sum (fun u _ => reachProb_nonneg ..) ((mem_acceptSet M vAcc).mpr hacc)
    linarith
  · -- Completeness in `K = max 1 (Nat.clog 2 invEps)` steps
    intro hprob
    set K := hzPathLenBound invEps
    have hKpos : 1 ≤ K := le_max_left 1 _
    have hinv_le : invEps ≤ 2 ^ K := by
      have h1 : invEps ≤ 2 ^ Nat.clog 2 invEps := Nat.le_pow_clog (by decide : 1 < 2) invEps
      have h2 : 2 ^ Nat.clog 2 invEps ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 1 _)
      exact le_trans h1 h2
    have hstart_ge : (1 : ℚ) / (2 : ℚ) ^ K ≤ acceptProbFrom M 0 (Nat.zero_le r) M.start := by
      rw [acceptProbFrom_zero_eq_robpProb]
      have hinv_pos : (0 : ℚ) < (invEps : ℚ) := by exact_mod_cast hinv
      have hle : (1 : ℚ) / (2 : ℚ) ^ K ≤ 1 / (invEps : ℚ) :=
        one_div_le_one_div_of_le hinv_pos (by exact_mod_cast hinv_le)
      exact le_trans hle hprob
    -- Inductive invariant for `t ≤ K - 1`.
    have hind : ∀ t : Nat, t ≤ K - 1 →
        ∃ (i : Fin (r + 1)) (v : Fin W),
          WalkLe E t (layerIdx ⟨0, by omega⟩ M.start) (layerIdx i v) ∧
          ((i.1 = r ∧ M.acc v = true) ∨
            (i.1 < r ∧ (2 : ℚ) ^ t / (2 : ℚ) ^ K ≤ acceptProbFrom M i.1 (by omega) v)) := by
      intro t ht
      induction t with
      | zero =>
          refine ⟨⟨0, by omega⟩, M.start, WalkLe.refl 0 _, Or.inr ⟨by dsimp; omega, ?_⟩⟩
          simpa using hstart_ge
      | succ t ih =>
          obtain ⟨i, v, hwalk, hstate⟩ := ih (by omega)
          rcases hstate with ⟨hir, hv⟩ | ⟨hi_lt, hge⟩
          · exact ⟨i, v, walkLe_mono (Nat.le_succ t) hwalk, Or.inl ⟨hir, hv⟩⟩
          · obtain ⟨h, hh, hih, u, hpu, hprog, _⟩ := cor4_1_progress_edge M hW hr i.1 hi_lt v
            have hedge : E (layerIdx i v) (layerIdx ⟨i.1 + h, by omega⟩ u) = true :=
              hSZ.2 i ⟨i.1 + h, by omega⟩ (Nat.le_add_right i.1 h) v u hpu
            have hwalk' : WalkLe E (t + 1) (layerIdx ⟨0, by omega⟩ M.start)
                (layerIdx ⟨i.1 + h, by omega⟩ u) :=
              walkLe_trans hwalk (WalkLe.step hedge (WalkLe.refl 0 _))
            refine ⟨⟨i.1 + h, by omega⟩, u, hwalk', ?_⟩
            rcases hprog with ⟨hir, hu_acc⟩ | hdouble
            · exact Or.inl ⟨hir, hu_acc⟩
            · have hge' : (2 : ℚ) ^ (t + 1) / (2 : ℚ) ^ K ≤ acceptProbFrom M (i.1 + h) hih u := by
                have hpow : (2 : ℚ) ^ (t + 1) / (2 : ℚ) ^ K = 2 * ((2 : ℚ) ^ t / (2 : ℚ) ^ K) := by
                  rw [pow_succ]; ring
                linarith
              by_cases hfull : i.1 + h = r
              · refine Or.inl ⟨hfull, ?_⟩
                have hfin := acceptProbFrom_congr M hfull hih u
                rw [acceptProbFrom_final] at hfin
                have hpos : (0 : ℚ) < (2 : ℚ) ^ (t + 1) / (2 : ℚ) ^ K := by positivity
                by_contra hnot
                have hf : M.acc u = false := Bool.eq_false_iff.mpr hnot
                rw [hf] at hfin
                simp only [Bool.false_eq_true, ↓reduceIte] at hfin
                linarith
              · exact Or.inr ⟨by dsimp; omega, hge'⟩
    obtain ⟨i, v, hwalk, hstate⟩ := hind (K - 1) le_rfl
    rcases hstate with ⟨hir, hv⟩ | ⟨hi_lt, hge⟩
    · refine ⟨v, hv, ?_⟩
      have hi_eq : i = ⟨r, by omega⟩ := Fin.ext hir
      rw [hi_eq] at hwalk
      exact walkLe_mono (by omega : K - 1 ≤ K) hwalk
    · -- At step `K - 1`, `acceptProbFrom M i v ≥ 2^(K - 1) / 2^K = 1 / 2 ≥ 2 / r`, so the final
      -- step jumps directly to an accepting vertex at layer `r` in total length `(K - 1) + 1 = K`.
      have hge_half : (1 : ℚ) / 2 ≤ acceptProbFrom M i.1 (by omega) v := by
        have hpow : (2 : ℚ) ^ (K - 1) / (2 : ℚ) ^ K = 1 / 2 := by
          have hK_split : K = (K - 1) + 1 := by omega
          have hne : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
          calc
            (2 : ℚ) ^ (K - 1) / (2 : ℚ) ^ K
                = (2 : ℚ) ^ (K - 1) / ((2 : ℚ) ^ (K - 1) * 2) := by
                  rw [← pow_succ, ← hK_split]
            _ = 1 / 2 := by field_simp [hne]
        linarith
      have hge_2r : 2 / (r : ℚ) ≤ acceptProbFrom M i.1 (by omega) v := by
        have h2r_le : 2 / (r : ℚ) ≤ 1 / 2 := by
          have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
          rw [div_le_div_iff₀ hrpos (by norm_num)]
          have hr8 : (8 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
          linarith
        exact le_trans h2r_le hge_half
      obtain ⟨h, hh, hih, u, hpu, _, hlarge⟩ := cor4_1_progress_edge M hW hr i.1 hi_lt v
      obtain ⟨hir, hu_acc⟩ := hlarge hge_2r
      have hedge : E (layerIdx i v) (layerIdx ⟨i.1 + h, by omega⟩ u) = true :=
        hSZ.2 i ⟨i.1 + h, by omega⟩ (Nat.le_add_right i.1 h) v u hpu
      have hwalk' : WalkLe E K (layerIdx ⟨0, by omega⟩ M.start)
          (layerIdx ⟨r, by omega⟩ u) := by
        have hidx_eq : (⟨i.1 + h, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext hir
        rw [hidx_eq] at hedge
        have hKeq : K = (K - 1) + 1 := by omega
        rw [hKeq]
        exact walkLe_trans hwalk (WalkLe.step hedge (WalkLe.refl 0 _))
      exact ⟨u, hu_acc, hwalk'⟩

/-- **Boundary Counterexample (`ε = 1` Requires `max 1 ⌈log₂(1 / ε)⌉`):**
at `ε = 1` (`invEps = 1`), `Nat.clog 2 1 = 0`, yet for any `r > 0` the start vertex at layer `0`
and any final vertex at layer `r` are distinct, so no `0`-edge walk connects them. -/
theorem cor4_1_eps_one_zero_steps_fails {W r : Nat} (hr : 0 < r)
    (E : Fin ((r + 1) * W) → Fin ((r + 1) * W) → Bool) (s t : Fin W) :
    Nat.clog 2 1 = 0 ∧
    hzPathLenBound 1 = 1 ∧
    ¬ WalkLe E 0 (layerIdx ⟨0, by omega⟩ s) (layerIdx ⟨r, by omega⟩ t) := by
  refine ⟨by decide, by decide, fun hw => ?_⟩
  generalize hu : layerIdx (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) s = u at hw
  generalize hv : layerIdx (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) t = v at hw
  cases hw with
  | refl _ _ =>
      have heq : layerIdx (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) s =
          layerIdx (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) t := hu.trans hv.symm
      have hval := congrArg Fin.val heq
      dsimp only [layerIdx] at hval
      have hs : s.1 < W := s.isLt
      have h1 : W ≤ r * W := Nat.le_mul_of_pos_left W hr
      omega

/-- **Boundary Counterexample (`W ≥ 8` Required for `W / 4 ≥ 2` Doubling):**
for `W ≤ 7` (in particular `W = 7`), `(W : ℚ) / 4 < 2`, breaking the Corollary 4.1 doubling step
`p(v, v*) · (W / 4) ≥ 2 · p(v, v*)`. -/
theorem cor4_1_w_seven_no_doubling (W : Nat) (hW : W ≤ 7) :
    (W : ℚ) / 4 < 2 := by
  have hWq : (W : ℚ) ≤ 7 := by exact_mod_cast hW
  linarith

/-- **Saks–Zhou Distinguisher + Bounded-Round Savitch Compilation Schedule
(`HZ18SmallSuccessRLSchedule`):**
packages an always-halting small-success `RL_ε` machine family (`8 ≤ timeSteps ≤ numConfigs`,
space `≤ c_s * (log n + 1) + c₀`, one-sided success `≥ 1 / invEps n`) together with an explicit
`BorBuilder n` family emitting the Saks–Zhou `(2 / (W * r²))`-reachability distinguisher matrix
`reflEdge (E n x)` at depth `≤ d_SZ n`. -/
structure HZ18SmallSuccessRLSchedule (invEps : Nat → Nat)
    (f : (n : Nat) → (Fin n → Bool) → Bool) (d_SZ : Nat → Nat) : Type where
  -- Underlying always-halting `RL_ε` machine family.
  machine : (n : Nat) → AlwaysHaltingBPSpaceMachine n
  -- Logarithmic space coefficients.
  cSpace : Nat
  cSpace0 : Nat
  -- Space bound `≤ cSpace * (log n + 1) + cSpace0`.
  space_le : ∀ n, (machine n).space ≤ cSpace * (Nat.log2 (n + 2) + 1) + cSpace0
  -- Guard `8 ≤ timeSteps` ensuring Corollary 4.1's `r / 4 ≥ 2` doubling factor.
  time_ge_eight : ∀ n, 8 ≤ (machine n).timeSteps
  -- Always-halting horizon bound `timeSteps ≤ numConfigs` (`r ≤ w`).
  time_le_configs : ∀ n, (machine n).timeSteps ≤ (machine n).numConfigs
  -- Positive inverse success probability `1 ≤ invEps n`.
  invEps_pos : ∀ n, 1 ≤ invEps n
  -- One-sided small-success acceptance guarantee.
  one_sided : ∀ n x,
    if f n x then
      1 / ((invEps n : Nat) : ℚ) ≤
        robpProb ((machine n).toROBP x) (unifDist (Fin (machine n).timeSteps → Bool))
    else
      robpProb ((machine n).toROBP x) (unifDist (Fin (machine n).timeSteps → Bool)) = 0
  -- Input-indexed Saks–Zhou distinguisher adjacency relation on `((r + 1) * W)` layered vertices.
  distEdge : (n : Nat) → (Fin n → Bool) →
    Fin (((machine n).timeSteps + 1) * (machine n).numConfigs) →
    Fin (((machine n).timeSteps + 1) * (machine n).numConfigs) → Bool
  -- Distinguisher satisfies soundness and `2 / (W * r²)` completeness on every input `x`.
  distEdge_spec : ∀ n x, IsSaksZhouDistinguisher ((machine n).toROBP x) (distEdge n x)
  -- Fan-in-2 Boolean circuit builder emitting `reflEdge (distEdge n x)` at depth `≤ d_SZ n`.
  szBuilder : (n : Nat) → BorBuilder n
  szMat : (n : Nat) →
    Fin (((machine n).timeSteps + 1) * (machine n).numConfigs) →
    Fin (((machine n).timeSteps + 1) * (machine n).numConfigs) → Nat
  szBuilder_wf : ∀ n, (szBuilder n).WellFormed
  szMat_depth_le : ∀ n u v,
    szMat n u v < (szBuilder n).size ∧
    depthWire (szBuilder n).gates (szMat n u v) ≤ d_SZ n
  szMat_eval : ∀ n x u v,
    evalWire (szBuilder n).gates x (szMat n u v) = reflEdge (distEdge n x) u v

/-- Constructive fan-in-2 Boolean circuit compiling any `HZ18SmallSuccessRLSchedule` via
`hz18SavitchRounds (invEps n) = ⌈log₂(max 1 ⌈log₂(invEps n)⌉)⌉` rounds of
`Borodin77SavitchMatrixSquareCore.emitBoolMatIterSq`. -/
def hz18SmallSuccessCircuit {invEps : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool}
    {d_SZ : Nat → Nat} (sched : HZ18SmallSuccessRLSchedule invEps f d_SZ) (n : Nat) :
    BorCircuit n :=
  let (bF, matF) := emitBoolMatIterSq (sched.szBuilder n)
    (hz18SavitchRounds (invEps n)) (sched.szMat n)
  let startV : Fin (((sched.machine n).timeSteps + 1) * (sched.machine n).numConfigs) :=
    layerIdx ⟨0, by omega⟩ (sched.machine n).start
  let accV : Fin (((sched.machine n).timeSteps + 1) * (sched.machine n).numConfigs) :=
    layerIdx ⟨(sched.machine n).timeSteps, by omega⟩ (sched.machine n).accept
  bF.toCircuit (matF startV accV)

/-- **Hoza–Zuckerman Corollary 4.1 Constructive Circuit & `InDSPACE` Compilation
(`cor4_1_small_success_rl_in_dspace`):**
for any `HZ18SmallSuccessRLSchedule invEps f d_SZ`:
1. `f` belongs to `InAlwaysHaltingRLWithSuccess (fun n => 1 / invEps n) (fun n => (sched.machine n).timeSteps) f`;
2. `hz18SmallSuccessCircuit sched n` is well-formed, computes `f n x` identically on every `x`, and
   has depth at most `d_SZ n + hz18SavitchRounds (invEps n) * (Nat.clog 2 N_n + 1)`;
3. composing with `Borodin77SpaceDepthEquivTheorem.borodin77_depth_in_dspace` yields a concrete
   deterministic `SpaceMachine` witnessing
   `InDSPACE (fun n => 2 * (d_SZ n + hz18SavitchRounds (invEps n) * (2 * (sched.machine n).space + 2)) + 3) f`,
   which is `O(log^{3/2} n + log n · log log(1 / ε))` when `d_SZ n = O(log^{3/2} n)`. -/
theorem cor4_1_small_success_rl_in_dspace {invEps : Nat → Nat}
    {f : (n : Nat) → (Fin n → Bool) → Bool} {d_SZ : Nat → Nat}
    (sched : HZ18SmallSuccessRLSchedule invEps f d_SZ) :
    InAlwaysHaltingRLWithSuccess (fun n => 1 / ((invEps n : Nat) : ℚ))
      (fun n => (sched.machine n).timeSteps) f ∧
    InDSPACE
      (fun n =>
        2 * (d_SZ n +
          hz18SavitchRounds (invEps n) * (2 * (sched.machine n).space + 2)) + 3) f := by
  refine ⟨⟨sched.cSpace, sched.cSpace0, sched.machine, fun n =>
      ⟨sched.space_le n, le_rfl, sched.time_le_configs n, sched.one_sided n⟩⟩, ?_⟩
  refine borodin77_depth_in_dspace ⟨hz18SmallSuccessCircuit sched, fun n => ?_⟩
  set M := sched.machine n
  set N := (M.timeSteps + 1) * M.numConfigs
  have hiter := emitBoolMatIterSq_spec (hz18SavitchRounds (invEps n))
    (sched.szBuilder n) (sched.szMat n) (d_SZ n) (sched.distEdge n)
    (sched.szBuilder_wf n) (sched.szMat_depth_le n) (sched.szMat_eval n)
  let startV : Fin N := layerIdx ⟨0, by omega⟩ M.start
  let accV : Fin N := layerIdx ⟨M.timeSteps, by omega⟩ M.accept
  have hN_le : N ≤ 2 ^ (2 * M.space + 1) := by
    have h1 : M.timeSteps + 1 ≤ 2 * M.numConfigs := by
      have htc : M.timeSteps ≤ M.numConfigs := sched.time_le_configs n
      have hpos : 0 < M.numConfigs := M.configs_pos
      omega
    have h2 : N ≤ 2 * M.numConfigs * M.numConfigs := by
      dsimp only [N]
      exact Nat.mul_le_mul_right M.numConfigs h1
    have h3 : M.numConfigs ≤ 2 ^ M.space := M.configs_le
    have h4 : 2 * M.numConfigs * M.numConfigs ≤ 2 * (2 ^ M.space) * (2 ^ M.space) := by
      have hm := Nat.mul_le_mul h3 h3
      have h2m := Nat.mul_le_mul_left 2 hm
      simpa [Nat.mul_assoc] using h2m
    have h5 : 2 * (2 ^ M.space) * (2 ^ M.space) = 2 ^ (2 * M.space + 1) := by
      rw [show 2 * M.space + 1 = 1 + (M.space + M.space) by omega, pow_add, pow_add, pow_one]
      ring
    exact le_trans h2 (h5 ▸ h4)
  have hclog_N : Nat.clog 2 N ≤ 2 * M.space + 1 := Nat.clog_le_of_le_pow hN_le
  refine ⟨⟨(hiter.2.2.2.1 startV accV).1, hiter.2.1⟩, ?_, fun x => ?_⟩
  · -- Depth bound
    have hd := (hiter.2.2.2.1 startV accV).2
    have hmul : hz18SavitchRounds (invEps n) * (Nat.clog 2 N + 1) ≤
        hz18SavitchRounds (invEps n) * (2 * M.space + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    exact le_trans hd (Nat.add_le_add_left hmul (d_SZ n))
  · -- Exact evaluation correctness on input `x`
    apply Bool.eq_iff_iff.mpr
    dsimp only [hz18SmallSuccessCircuit, BorBuilder.toCircuit, BorCircuit.eval, BorCircuit.evalWire]
    rw [hiter.2.2.2.2 x startV accV]
    have hpath := cor4_1_threshold_digraph_path_iff M.configs_pos (sched.time_ge_eight n)
      (sched.invEps_pos n) (sched.distEdge_spec n x)
    have honesided := sched.one_sided n x
    have hacc_self : (M.toROBP x).acc M.accept = true := by
      simp [AlwaysHaltingBPSpaceMachine.toROBP]
    cases hfx : f n x with
    | false =>
        simp only [hfx, Bool.false_eq_true, ↓reduceIte, iff_false] at honesided ⊢
        exact hpath.1 honesided (2 ^ hz18SavitchRounds (invEps n)) M.accept hacc_self
    | true =>
        simp only [hfx, ↓reduceIte, iff_true] at honesided ⊢
        obtain ⟨vAcc, hvAcc, hwalk⟩ := hpath.2 honesided
        have hv_eq : vAcc = M.accept := by
          simpa [AlwaysHaltingBPSpaceMachine.toROBP] using hvAcc
        rw [hv_eq] at hwalk
        have hpow_ge : hzPathLenBound (invEps n) ≤ 2 ^ hz18SavitchRounds (invEps n) :=
          Nat.le_pow_clog (by decide : 1 < 2) (hzPathLenBound (invEps n))
        exact walkLe_mono hpow_ge hwalk

end Corollary41

/-! ## Section 4: Saks–Zhou to Savitch Interpolation & One-Sided vs. Two-Sided Contrast -/

section InterpolationAndContrast

/-- Canonical discrete logarithmic scale `L(n) = ⌊log₂(n + 2)⌋ + 1 ≥ 1`. -/
def hz18LogN (n : Nat) : Nat :=
  Nat.log2 (n + 2) + 1

/-- Hoza–Zuckerman Corollary 4.1 space bound
`c_sz · L(n) · (√L(n) + 1) + c_s · L(n) · (⌈log₂(max 1 ⌈log₂(1/ε)⌉)⌉ + 1)`
representing `O(log^{3/2} n + log n · log log(1 / ε))`. -/
def hz18SpaceBound (c_sz c_s n invEps : Nat) : Nat :=
  c_sz * hz18LogN n * (Nat.sqrt (hz18LogN n) + 1) +
    c_s * hz18LogN n * (hz18SavitchRounds invEps + 1)

/-- Saks–Zhou (`1999`, Theorem 3.1) two-sided small-success space bound
`L(n) · (√L(n) + 1) + (√L(n) + 1) · ⌈log₂(1 / ε)⌉`
representing `O(log^{3/2} n + √(log n) · log(1 / ε))`. -/
def saksZhouSmallSuccessSpace (n invEps : Nat) : Nat :=
  hz18LogN n * (Nat.sqrt (hz18LogN n) + 1) +
    (Nat.sqrt (hz18LogN n) + 1) * Nat.clog 2 invEps

/-- **Saks–Zhou Regime Preservation Down to `ε = 2^{-2^{√log n}}`
(`hz18_matches_saks_zhou_at_double_exp_eps`):**
whenever `⌈log₂(1 / ε)⌉ ≤ 2 ^ √(L(n))`, Corollary 4.1 stays strictly within `O(log^{3/2} n)`
space: `hz18SpaceBound c_sz c_s n invEps ≤ (c_sz + c_s) * L(n) * (√L(n) + 1)`. -/
theorem hz18_matches_saks_zhou_at_double_exp_eps (c_sz c_s n invEps : Nat)
    (heps : Nat.clog 2 invEps ≤ 2 ^ Nat.sqrt (hz18LogN n)) :
    hz18SpaceBound c_sz c_s n invEps ≤
      (c_sz + c_s) * hz18LogN n * (Nat.sqrt (hz18LogN n) + 1) := by
  have hpath_le : hzPathLenBound invEps ≤ 2 ^ Nat.sqrt (hz18LogN n) := by
    unfold hzPathLenBound
    exact max_le (Nat.one_le_two_pow) heps
  have hrounds : hz18SavitchRounds invEps ≤ Nat.sqrt (hz18LogN n) :=
    Nat.clog_le_of_le_pow hpath_le
  unfold hz18SpaceBound
  have hmul : c_s * hz18LogN n * (hz18SavitchRounds invEps + 1) ≤
      c_s * hz18LogN n * (Nat.sqrt (hz18LogN n) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hdist : (c_sz + c_s) * hz18LogN n * (Nat.sqrt (hz18LogN n) + 1) =
      c_sz * hz18LogN n * (Nat.sqrt (hz18LogN n) + 1) +
        c_s * hz18LogN n * (Nat.sqrt (hz18LogN n) + 1) := by ring
  omega

/-- **Savitch Limit Recovery at `ε = 2^{-poly(n)}` (`hz18_recovers_savitch_at_exp_eps`):**
whenever `⌈log₂(1 / ε)⌉ ≤ (n + 2) ^ k`, Corollary 4.1 recovers Savitch's `O(log² n)` bound:
`hz18SpaceBound c_sz c_s n invEps ≤ (c_sz + c_s * (k + 1)) * (L(n))² + (c_sz + c_s) * L(n)`. -/
theorem hz18_recovers_savitch_at_exp_eps (c_sz c_s k n invEps : Nat)
    (heps : Nat.clog 2 invEps ≤ (n + 2) ^ k) :
    hz18SpaceBound c_sz c_s n invEps ≤
      (c_sz + c_s * k + c_s) * (hz18LogN n) ^ 2 + (c_sz + c_s) * hz18LogN n := by
  have hn_lt : n + 2 < 2 ^ hz18LogN n := by
    unfold hz18LogN
    exact (Nat.log2_lt (by omega : n + 2 ≠ 0)).mp (Nat.lt_succ_self _)
  have hpow : (n + 2) ^ k ≤ 2 ^ (k * hz18LogN n) := by
    calc (n + 2) ^ k ≤ (2 ^ hz18LogN n) ^ k := Nat.pow_le_pow_left (le_of_lt hn_lt) k
      _ = 2 ^ (hz18LogN n * k) := (Nat.pow_mul 2 _ k).symm
      _ = 2 ^ (k * hz18LogN n) := by rw [Nat.mul_comm]
  have hpath_le : hzPathLenBound invEps ≤ 2 ^ (k * hz18LogN n) := by
    unfold hzPathLenBound
    exact max_le Nat.one_le_two_pow (le_trans heps hpow)
  have hrounds : hz18SavitchRounds invEps ≤ k * hz18LogN n :=
    Nat.clog_le_of_le_pow hpath_le
  have hsqrt : Nat.sqrt (hz18LogN n) ≤ hz18LogN n := Nat.sqrt_le_self _
  unfold hz18SpaceBound
  have h1 : c_sz * hz18LogN n * (Nat.sqrt (hz18LogN n) + 1) ≤
      c_sz * hz18LogN n * (hz18LogN n + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : c_s * hz18LogN n * (hz18SavitchRounds invEps + 1) ≤
      c_s * hz18LogN n * (k * hz18LogN n + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : c_sz * hz18LogN n * (hz18LogN n + 1) +
      c_s * hz18LogN n * (k * hz18LogN n + 1) =
      (c_sz + c_s * k) * (hz18LogN n) ^ 2 + (c_sz + c_s) * hz18LogN n := by ring
  have h4 : (c_sz + c_s * k) * (hz18LogN n) ^ 2 ≤ (c_sz + c_s * k + c_s) * (hz18LogN n) ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Auxiliary exponential growth bound: for every `m : Nat`, `m ^ 3 < 2 ^ m` once `10 ≤ m`. -/
theorem cube_lt_two_pow (m : Nat) (hm : 10 ≤ m) : m ^ 3 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases h10 : m = 9
      · subst h10; decide
      · have ih' := ih (by omega)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
        have hcube : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
          have hm10 : 10 ≤ m := by omega
          have hexp : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
          have h1 : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by
            have h3m : 3 * m + 1 ≤ m ^ 2 := by nlinarith
            have h4m2 : 4 * m ^ 2 ≤ m ^ 3 := by
              calc 4 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) (by omega)
                _ = m ^ 3 := by ring
            omega
          omega
        omega

/-- **Exponential Improvement Over Saks–Zhou at `ε = 2^{-2^{√log n}}`
(`hz18_exponentially_beats_saks_zhou`):**
for EVERY constant factor `K` and fixed algorithm constants `c_sz, c_s`, there exists `N₀` such
that for all `n ≥ N₀`, at `invEps = 2 ^ (2 ^ √L(n))`,
`K * hz18SpaceBound c_sz c_s n invEps < saksZhouSmallSuccessSpace n invEps`. -/
theorem hz18_exponentially_beats_saks_zhou (c_sz c_s K : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      let invEps := 2 ^ (2 ^ Nat.sqrt (hz18LogN n))
      K * hz18SpaceBound c_sz c_s n invEps < saksZhouSmallSuccessSpace n invEps := by
  let B := max 10 (4 * K * (c_sz + c_s) + 1)
  refine ⟨2 ^ (B ^ 2), fun n hn => ?_⟩
  intro invEps
  have hlog_ge : B ^ 2 ≤ hz18LogN n := by
    unfold hz18LogN
    have hpow : 2 ^ (B ^ 2) ≤ n + 2 := le_trans hn (Nat.le_add_right n 2)
    have hle : B ^ 2 ≤ Nat.log2 (n + 2) := (Nat.le_log2 (by omega)).mpr hpow
    omega
  have hsqrt_ge : B ≤ Nat.sqrt (hz18LogN n) := by
    exact Nat.le_sqrt.mpr (by simpa [sq] using hlog_ge)
  set m := Nat.sqrt (hz18LogN n)
  have hm10 : 10 ≤ m := le_trans (le_max_left 10 _) hsqrt_ge
  have hmB : 4 * K * (c_sz + c_s) + 1 ≤ m := le_trans (le_max_right 10 _) hsqrt_ge
  have hclog_inv : Nat.clog 2 invEps = 2 ^ m := Nat.clog_pow 2 (2 ^ m) (by decide : 1 < 2)
  have hhz_le := hz18_matches_saks_zhou_at_double_exp_eps c_sz c_s n invEps (le_of_eq hclog_inv)
  have hL_le : hz18LogN n ≤ (m + 1) ^ 2 := by
    have hlt : hz18LogN n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (hz18LogN n)
    simpa [sq] using le_of_lt hlt
  have hL_le2 : hz18LogN n ≤ 2 * m ^ 2 := by nlinarith
  have hK_bound : K * hz18SpaceBound c_sz c_s n invEps ≤ (4 * K * (c_sz + c_s)) * m ^ 2 * (m + 1) := by
    calc K * hz18SpaceBound c_sz c_s n invEps
        ≤ K * ((c_sz + c_s) * hz18LogN n * (m + 1)) := Nat.mul_le_mul_left K hhz_le
      _ ≤ K * ((c_sz + c_s) * (2 * m ^ 2) * (m + 1)) :=
            Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL_le2))
      _ = (2 * K * (c_sz + c_s)) * m ^ 2 * (m + 1) := by ring
      _ ≤ (4 * K * (c_sz + c_s)) * m ^ 2 * (m + 1) := by
            have h1 : 2 * K * (c_sz + c_s) ≤ 4 * K * (c_sz + c_s) :=
              Nat.mul_le_mul_right (c_sz + c_s) (Nat.mul_le_mul_right K (by omega : 2 ≤ 4))
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have hcube : m ^ 3 < 2 ^ m := cube_lt_two_pow m hm10
  have hsz_ge : (m + 1) * 2 ^ m ≤ saksZhouSmallSuccessSpace n invEps := by
    unfold saksZhouSmallSuccessSpace
    rw [hclog_inv]
    exact Nat.le_add_left _ _
  have hstrict : (4 * K * (c_sz + c_s)) * m ^ 2 * (m + 1) < (m + 1) * 2 ^ m := by
    have h1 : (4 * K * (c_sz + c_s)) * m ^ 2 < m ^ 3 := by
      have h2 : (4 * K * (c_sz + c_s)) < m := by omega
      have h3 : (4 * K * (c_sz + c_s)) * m ^ 2 < m * m ^ 2 :=
        Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      simpa [pow_succ, Nat.mul_comm] using h3
    have hlt2 : (4 * K * (c_sz + c_s)) * m ^ 2 < 2 ^ m := lt_trans h1 hcube
    calc (4 * K * (c_sz + c_s)) * m ^ 2 * (m + 1)
        = (m + 1) * ((4 * K * (c_sz + c_s)) * m ^ 2) := by ring
      _ < (m + 1) * 2 ^ m := Nat.mul_lt_mul_of_pos_left hlt2 (by omega)
  exact lt_of_le_of_lt hK_bound (lt_of_lt_of_le hstrict hsz_ge)

/-- **One-Sided `RL` Hitting Set vs. Two-Sided `BPL` Signed Pseudodistribution Contrast
(`hz18_one_sided_hsg_vs_wprg_contrast`):**
records explicitly the scope boundary noted in Hoza–Zuckerman Section 1.3.1:
1. Any unweighted `ε`-PRG (`robpFools W r G ε`) is strictly stronger than a `(2 * ε)`-HSG
   (for `0 < ε`, any ROBP with `robpProb ≥ 2 * ε` has `robpProb(G) ≥ ε > 0`, so some seed hits it),
   and lifts to a unit-`L₁` `WeightedPRG` (`‖w‖₁ = 1`).
2. Conversely, signed `WeightedPRG`s (`BCG '20` / `CL '20`) achieve two-sided zero-error
   estimation on 3 seeds where every 3-seed unweighted generator incurs error `≥ 1/12` on `AND₂`,
   whereas Hoza–Zuckerman's generator constructs an unweighted one-sided `ε`-HSG (derandomizing
   `RL` rather than yielding a two-sided PRPD for `BPL`). -/
theorem hz18_one_sided_hsg_vs_wprg_contrast :
    (∀ {Seed : Type} [Fintype Seed] [Nonempty Seed] {W r : Nat}
        {G : Seed → (Fin r → Bool)} {ε : ℚ},
      0 < ε → robpFools W r G ε → IsHSG W r G (2 * ε)) ∧
    (∀ g₀ g₁ g₂ : Fin 4,
      (1 : ℚ) / 12 ≤ |ratExpect3 g₀ g₁ g₂ (1 / 3) (1 / 3) (1 / 3) and2ROBP - ratUnif2 and2ROBP|) ∧
    (intWeighted4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 1 2 1 and2ROBP =
      intUnifHits2 and2ROBP) := by
  refine ⟨?_, unweighted_three_seed_and2_error_ge, weighted_three_seed_symmetric_zero_error.2.1⟩
  intro Seed _ _ W r G ε hε hFools M hM
  have hf := hFools M
  have hge : ε ≤ robpProb M (mapDist G (unifDist Seed)) := by
    have h1 := (abs_le.mp hf).1
    linarith
  have hpos : 0 < probEvent (unifDist Seed) (fun s => robpEval M (G s)) := by
    unfold robpProb at hge
    rw [probEvent_mapDist] at hge
    linarith
  by_contra hnone
  push Not at hnone
  have hall_false : ∀ s : Seed, robpEval M (G s) = false :=
    fun s => Bool.eq_false_iff.mpr (hnone s)
  have hzero : probEvent (unifDist Seed) (fun s => robpEval M (G s)) = 0 := by
    unfold probEvent
    simp [hall_false]
  linarith

end InterpolationAndContrast

end PNP.HZ18SmallSuccessRLSpaceCore
