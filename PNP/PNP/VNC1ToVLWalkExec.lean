/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToVLWalkCore

/-!
# `VNC¹ ⊆ VL` Phase 1b: Multi-Job LSB-First Root-to-Node `Walk` Executor

This module builds the Phase 1b `VL` path-evaluation engine (`vl_bfv_walk`) atop
`PNP.VNC1ToVLWalkCore` and `PNP.VLMultiJobExtractors`:

1. **Multi-Job `Walk` Specification (`walkJobSpec`, `vl_bfv_walk`):**
   Executes all `K = M * Q` (`M = 2 * a * W`, `Q = 16 * a^3`) root-to-node octal path queries
   `k = mj₀ * Q + q` simultaneously over `S = 2 * a` steps via a single `vl_multi_run` call.
   State `u = rem * M + mj < Q * M` starts at `(q, mj₀)`, steps `(rem, mj) ↦ (rem / 8, tapDest(mj, rem % 8))`
   whenever `1 < rem`, and self-loops when `rem ≤ 1`.
2. **Total Functional Endpoint Query (`posMJForm`, `v0_posMJ_tot`, `v0_posMJ_fun`):**
   Extracts the unique flat node-bit `mj < M` reached at horizon `2 * a` for any `(mj₀, q)`.
3. **Exact Halting & LSB-First Path Shift (`walkHaltsForm`, `v0_walkHalts_root`,
   `v0_walkHalts_to_posMJ`, `v0_walkHalts_shift`):**
   Tracks halting at `(rem = 1, mj)` in `d` steps and proves that prepending root choice `r < 8`
   (`q' = 8 * q + r`) shifts any `d`-step walk from `mj₁ = tapDest(mj₀, r)` to a `(d + 1)`-step
   walk from `mj₀`.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

private theorem v0MemNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h
private theorem v0MemCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'
private theorem v0InHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem v0InTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l :=
  .tail b h

local macro "v0step" : tactic => `(tactic| (first
  | rfl
  | exact v0InHead
  | assumption
  | refine v0InTail ?_))
local macro "v0lhs1" : tactic => `(tactic| first | exact v0MemNil | refine v0MemCons ?_ ?_)
local macro "v0lhs6" : tactic => `(tactic| (
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1))
local macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step))
local macro "v0m" : tactic => `(tactic| (
  v0lhs6; v0lhs6; v0lhs6; v0lhs6
  all_goals (try intro _ _)
  v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6))

private theorem evalLen_numConst (k : Nat) (ρ L : Nat → Nat) :
    (numConst k).evalLen ρ L = k := by
  induction k with
  | zero => rfl
  | succ _ _ => simp

/-! ## Section 1: `walkJobSpec` Parameters, `walkInitBody`, & `walkStepBody` -/

/-- Flat node-bit count `M = 2 * a * W = spec.lenTerm`. -/
abbrev walkM (spec : BFVSpec) : NumTerm := spec.lenTerm

/-- Octal path budget `Q = 16 * a^3`. -/
def walkQ (spec : BFVSpec) : NumTerm :=
  .mul (numConst 16) (.mul spec.aTerm (.mul spec.aTerm spec.aTerm))

/-- Step horizon `S = 2 * a` for root-to-node `Walk` jobs. -/
abbrev walkS (spec : BFVSpec) : NumTerm := bfvTwoA spec

/-- Total job count `K = M * Q` (`k = mj₀ * Q + q`). -/
def walkK (spec : BFVSpec) : NumTerm := .mul (walkM spec) (walkQ spec)

/-- Per-job state space `V = Q * M` (`u = rem * M + mj`). -/
def walkV (spec : BFVSpec) : NumTerm := .mul (walkQ spec) (walkM spec)

/-- Parameter `maxVar` bounds for `walkM`, `walkQ`, `walkS`, `walkK`, `walkV`. -/
theorem walkTerms_maxVar_le (spec : BFVSpec) :
    (walkM spec).maxVar ≤ bfvBMax spec ∧
    (walkQ spec).maxVar ≤ bfvBMax spec ∧
    (walkS spec).maxVar ≤ bfvBMax spec ∧
    (walkK spec).maxVar ≤ bfvBMax spec ∧
    (walkV spec).maxVar ≤ bfvBMax spec := by
  have hp := bfvBMax_props spec
  have h16 : (numConst 16).maxVar = 0 := rfl
  have hM : (walkM spec).maxVar ≤ bfvBMax spec := by
    dsimp only [walkM, BFVSpec.lenTerm, NumTerm.maxVar]; omega
  have hQ : (walkQ spec).maxVar ≤ bfvBMax spec := by
    dsimp only [walkQ, NumTerm.maxVar]; rw [h16]; omega
  have hS : (walkS spec).maxVar ≤ bfvBMax spec := by dsimp only [walkS, bfvTwoA, NumTerm.maxVar]; omega
  exact ⟨hM, hQ, hS, Nat.max_le.mpr ⟨hM, hQ⟩, Nat.max_le.mpr ⟨hQ, hM⟩⟩

/-- Initial-state formula `walkInitBody(k, u)`: decodes `k = mj₀ * Q + q` (`mj₀ < M, q < Q`) and
initializes `u = q * M + mj₀`. -/
def walkInitBody (spec : BFVSpec) (kT uT : NumTerm) : SigmaB0Form :=
  let base := max (bfvBMax spec) (max kT.maxVar uT.maxVar)
  let mj0V := base + 1
  let qV := base + 2
  .bEx mj0V (walkM spec)
    (.bEx qV (walkQ spec)
      (.and (.eq kT (.add (.mul (.var mj0V) (walkQ spec)) (.var qV)))
            (.eq uT (.add (.mul (.var qV) (walkM spec)) (.var mj0V)))))

/-- Transition formula `walkStepBody(u, v)` (independent of job `k`): decodes `u = rem * M + mj`
(`rem < Q, mj < M`); self-loops when `rem ≤ 1`, and steps to `(rem / 8) * M + tapDest(mj, rem % 8)`
when `1 < rem`. -/
def walkStepBody (spec : BFVSpec) (uT vT : NumTerm) : SigmaB0Form :=
  let base := max (bfvBMax spec) (max uT.maxVar vT.maxVar)
  let remV := base + 1
  let mjV := base + 2
  let q8V := base + 3
  let r8V := base + 4
  let mj'V := base + 5
  .bEx remV (walkQ spec)
    (.bEx mjV (walkM spec)
      (.and (.eq uT (.add (.mul (.var remV) (walkM spec)) (.var mjV)))
        (.or
          (.and (.le (.var remV) .one) (.eq vT uT))
          (.and (.lt .one (.var remV))
            (.bEx q8V (walkQ spec)
              (.bEx r8V (numConst 8)
                (.bEx mj'V (walkM spec)
                  (.and (.eq (.var remV) (.add (.mul (.var q8V) (numConst 8)) (.var r8V)))
                    (.and (bfvTapDestForm spec (.var mjV) (.var r8V) (.var mj'V))
                          (.eq vT (.add (.mul (.var q8V) (walkM spec)) (.var mj'V))))))))))))

/-- Multi-job specification `walkJobSpec spec` for all `(mj₀, q) ∈ M × Q` root-to-node walks. -/
def walkJobSpec (spec : BFVSpec) : VLJobSpec where
  kTerm := walkK spec
  vTerm := walkV spec
  sTerm := walkS spec
  kVar := bfvBMax spec + 1
  uVar := bfvBMax spec + 2
  vVar := bfvBMax spec + 3
  init := walkInitBody spec (.var (bfvBMax spec + 1)) (.var (bfvBMax spec + 2))
  step := walkStepBody spec (.var (bfvBMax spec + 2)) (.var (bfvBMax spec + 3))
  vars_distinct := by omega
  kTerm_fresh := by have := (walkTerms_maxVar_le spec).2.2.2.1; omega
  vTerm_fresh := by have := (walkTerms_maxVar_le spec).2.2.2.2; omega
  sTerm_fresh := by have := (walkTerms_maxVar_le spec).2.2.1; omega

/-- `bfvBMax spec + 3 ≤ (walkJobSpec spec).maxNumVar`. -/
theorem bfvBMax_add3_le_walkJobMax (spec : BFVSpec) :
    bfvBMax spec + 3 ≤ (walkJobSpec spec).maxNumVar := by
  show (walkJobSpec spec).vVar ≤ (walkJobSpec spec).maxNumVar
  exact Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))

/-- `bfvBMax spec < (walkJobSpec spec).maxNumVar`. -/
theorem bfvBMax_lt_walkJobMax (spec : BFVSpec) :
    bfvBMax spec < (walkJobSpec spec).maxNumVar := by
  have := bfvBMax_add3_le_walkJobMax spec; omega

/-- `walkJobSpec` preserves absence of string variable `Z`. -/
theorem walkJobSpec_hasStrVar (spec : BFVSpec) (Z : Nat) (hZ : spec.hasStrVar Z = false) :
    (walkJobSpec spec).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  have hM : (walkM spec).hasStrVar Z = false := by
    dsimp only [walkM, BFVSpec.lenTerm, NumTerm.hasStrVar]; simp [hA, hW]
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  dsimp only [walkJobSpec, VLJobSpec.hasStrVar, walkK, walkV, walkS, bfvTwoA,
    walkInitBody, walkStepBody, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp only [hA, hM, hQ, numConst_hasStrVar, Bool.or_false, Bool.false_or]
  exact bfvTapDestForm_hasStrVar spec _ _ _ Z hZ rfl rfl rfl

/-- `SameArithShapeEnv` congruence for `walkInitBody`. -/
theorem sameArithShapeEnv_walkInit {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) {k₁ u₁ k₂ u₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) :
    SameArithShapeEnv C s₁ s₂ (walkInitBody spec k₁ u₁) (walkInitBody spec k₂ u₂) := by
  have hT := walkTerms_maxVar_le spec
  let b1 := max (bfvBMax spec) (max k₁.maxVar u₁.maxVar)
  let m1 := b1 + 1; let q1 := b1 + 2
  let b2 := max (bfvBMax spec) (max k₂.maxVar u₂.maxVar)
  let m2 := b2 + 1; let q2 := b2 + 2
  have hb1 : bfvBMax spec ≤ b1 ∧ k₁.maxVar ≤ b1 ∧ u₁.maxVar ≤ b1 := by
    dsimp only [b1]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  have hb2 : bfvBMax spec ≤ b2 ∧ k₂.maxVar ≤ b2 ∧ u₂.maxVar ≤ b2 := by
    dsimp only [b2]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  have hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkM spec) = evalSub s₂ ρ L (walkM spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkM spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkQ spec) = evalSub s₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨hM, fun sm => ⟨fun ρ L hC => by
      have h1 := evalSub_congr_maxVar (updateEnv s₁ m1 sm) s₁ ρ L (walkQ spec) fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [m1]; omega)]
      have h2 := evalSub_congr_maxVar (updateEnv s₂ m2 sm) s₂ ρ L (walkQ spec) fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [m2]; omega)]
      rw [h1, h2, hQ ρ L hC],
    fun sq => ?_⟩⟩
  let f1 := updateEnv (updateEnv s₁ m1 sm) q1 sq
  let f2 := updateEnv (updateEnv s₂ m2 sm) q2 sq
  have hf1 : ∀ {t : NumTerm}, t.maxVar ≤ b1 → ∀ ρ L, evalSub f1 ρ L t = evalSub s₁ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar f1 s₁ ρ L _ fun y hy => by
      dsimp only [f1]; rw [updateEnv_ne _ _ (by dsimp only [q1]; omega),
        updateEnv_ne _ _ (by dsimp only [m1]; omega)]
  have hf2 : ∀ {t : NumTerm}, t.maxVar ≤ b2 → ∀ ρ L, evalSub f2 ρ L t = evalSub s₂ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar f2 s₂ ρ L _ fun y hy => by
      dsimp only [f2]; rw [updateEnv_ne _ _ (by dsimp only [q2]; omega),
        updateEnv_ne _ _ (by dsimp only [m2]; omega)]
  have hm1 : f1 m1 = sm := by dsimp only [f1]; rw [updateEnv_ne _ _ (by dsimp only [q1, m1]; omega), updateEnv_same]
  have hm2 : f2 m2 = sm := by dsimp only [f2]; rw [updateEnv_ne _ _ (by dsimp only [q2, m2]; omega), updateEnv_same]
  have hq1 : f1 q1 = sq := updateEnv_same _ _ _
  have hq2 : f2 q2 = sq := updateEnv_same _ _ _
  exact ⟨fun ρ L hC => by
      show evalSub f1 ρ L k₁ = (f1 m1).evalLen ρ L * evalSub f1 ρ L (walkQ spec) + (f1 q1).evalLen ρ L ↔
        evalSub f2 ρ L k₂ = (f2 m2).evalLen ρ L * evalSub f2 ρ L (walkQ spec) + (f2 q2).evalLen ρ L
      rw [hf1 hb1.2.1, hf2 hb2.2.1, hf1 (Nat.le_trans hT.2.1 hb1.1),
          hf2 (Nat.le_trans hT.2.1 hb2.1), hm1, hm2, hq1, hq2, hk ρ L hC, hQ ρ L hC],
    fun ρ L hC => by
      show evalSub f1 ρ L u₁ = (f1 q1).evalLen ρ L * evalSub f1 ρ L (walkM spec) + (f1 m1).evalLen ρ L ↔
        evalSub f2 ρ L u₂ = (f2 q2).evalLen ρ L * evalSub f2 ρ L (walkM spec) + (f2 m2).evalLen ρ L
      rw [hf1 hb1.2.2, hf2 hb2.2.2, hf1 (Nat.le_trans hT.1 hb1.1),
          hf2 (Nat.le_trans hT.1 hb2.1), hm1, hm2, hq1, hq2, hu ρ L hC, hM ρ L hC]⟩

/-- `SameArithShapeEnv` congruence for `walkStepBody`. -/
theorem sameArithShapeEnv_walkStep {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) {u₁ v₁ u₂ v₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂ (walkStepBody spec u₁ v₁) (walkStepBody spec u₂ v₂) := by
  have hT := walkTerms_maxVar_le spec
  let b1 := max (bfvBMax spec) (max u₁.maxVar v₁.maxVar)
  let rem1 := b1 + 1; let mj1 := b1 + 2; let q81 := b1 + 3; let r81 := b1 + 4; let mjp1 := b1 + 5
  let b2 := max (bfvBMax spec) (max u₂.maxVar v₂.maxVar)
  let rem2 := b2 + 1; let mj2 := b2 + 2; let q82 := b2 + 3; let r82 := b2 + 4; let mjp2 := b2 + 5
  have hb1 : bfvBMax spec ≤ b1 ∧ u₁.maxVar ≤ b1 ∧ v₁.maxVar ≤ b1 := by
    dsimp only [b1]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  have hb2 : bfvBMax spec ≤ b2 ∧ u₂.maxVar ≤ b2 ∧ v₂.maxVar ≤ b2 := by
    dsimp only [b2]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  have hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkM spec) = evalSub s₂ ρ L (walkM spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkM spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkQ spec) = evalSub s₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨hQ, fun srem => ⟨fun ρ L hC => by
      have h1 := evalSub_congr_maxVar (updateEnv s₁ rem1 srem) s₁ ρ L (walkM spec) fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [rem1]; omega)]
      have h2 := evalSub_congr_maxVar (updateEnv s₂ rem2 srem) s₂ ρ L (walkM spec) fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [rem2]; omega)]
      rw [h1, h2, hM ρ L hC],
    fun smj => ?_⟩⟩
  let e1 := updateEnv (updateEnv s₁ rem1 srem) mj1 smj
  let e2 := updateEnv (updateEnv s₂ rem2 srem) mj2 smj
  have he1 : ∀ {t : NumTerm}, t.maxVar ≤ b1 → ∀ ρ L, evalSub e1 ρ L t = evalSub s₁ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e1 s₁ ρ L _ fun y hy => by
      dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [mj1]; omega),
        updateEnv_ne _ _ (by dsimp only [rem1]; omega)]
  have he2 : ∀ {t : NumTerm}, t.maxVar ≤ b2 → ∀ ρ L, evalSub e2 ρ L t = evalSub s₂ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e2 s₂ ρ L _ fun y hy => by
      dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [mj2]; omega),
        updateEnv_ne _ _ (by dsimp only [rem2]; omega)]
  have hrem1 : e1 rem1 = srem := by
    dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [mj1, rem1]; omega), updateEnv_same]
  have hrem2 : e2 rem2 = srem := by
    dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [mj2, rem2]; omega), updateEnv_same]
  have hmj1 : e1 mj1 = smj := updateEnv_same _ _ _
  have hmj2 : e2 mj2 = smj := updateEnv_same _ _ _
  refine ⟨fun ρ L hC => by
      show evalSub e1 ρ L u₁ = (e1 rem1).evalLen ρ L * evalSub e1 ρ L (walkM spec) + (e1 mj1).evalLen ρ L ↔
        evalSub e2 ρ L u₂ = (e2 rem2).evalLen ρ L * evalSub e2 ρ L (walkM spec) + (e2 mj2).evalLen ρ L
      rw [he1 hb1.2.1, he2 hb2.2.1, he1 (Nat.le_trans hT.1 hb1.1),
          he2 (Nat.le_trans hT.1 hb2.1), hrem1, hrem2, hmj1, hmj2, hu ρ L hC, hM ρ L hC],
    ⟨⟨fun _ _ _ => by show (e1 rem1).evalLen _ _ ≤ 1 ↔ (e2 rem2).evalLen _ _ ≤ 1; rw [hrem1, hrem2],
      fun ρ L hC => by
        show evalSub e1 ρ L v₁ = evalSub e1 ρ L u₁ ↔ evalSub e2 ρ L v₂ = evalSub e2 ρ L u₂
        rw [he1 hb1.2.2, he2 hb2.2.2, he1 hb1.2.1, he2 hb2.2.1, hv ρ L hC, hu ρ L hC]⟩,
     ⟨fun _ _ _ => by show 1 < (e1 rem1).evalLen _ _ ↔ 1 < (e2 rem2).evalLen _ _; rw [hrem1, hrem2],
      ⟨fun ρ L hC => by
        show evalSub e1 ρ L (walkQ spec) = evalSub e2 ρ L (walkQ spec)
        rw [he1 (Nat.le_trans hT.2.1 hb1.1), he2 (Nat.le_trans hT.2.1 hb2.1), hQ ρ L hC],
       fun sq8 => ⟨fun ρ L _ => by
          have h1 : evalSub (updateEnv e1 q81 sq8) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          have h2 : evalSub (updateEnv e2 q82 sq8) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          exact h1.trans h2.symm,
        fun sr8 => ⟨fun ρ L hC => by
            have h1 := evalSub_congr_maxVar (updateEnv (updateEnv e1 q81 sq8) r81 sr8) e1 ρ L (walkM spec)
              fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [r81]; omega),
                updateEnv_ne _ _ (by dsimp only [q81]; omega)]
            have h2 := evalSub_congr_maxVar (updateEnv (updateEnv e2 q82 sq8) r82 sr8) e2 ρ L (walkM spec)
              fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [r82]; omega),
                updateEnv_ne _ _ (by dsimp only [q82]; omega)]
            rw [h1, h2, he1 (Nat.le_trans hT.1 hb1.1), he2 (Nat.le_trans hT.1 hb2.1), hM ρ L hC],
          fun smjp => ?_⟩⟩⟩⟩⟩⟩
  let g1 := updateEnv (updateEnv (updateEnv e1 q81 sq8) r81 sr8) mjp1 smjp
  let g2 := updateEnv (updateEnv (updateEnv e2 q82 sq8) r82 sr8) mjp2 smjp
  have hg1 : ∀ {t : NumTerm}, t.maxVar ≤ b1 → ∀ ρ L, evalSub g1 ρ L t = evalSub s₁ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar g1 s₁ ρ L _ fun y hy => by
      dsimp only [g1, e1]
      rw [updateEnv_ne _ _ (by dsimp only [mjp1]; omega),
          updateEnv_ne _ _ (by dsimp only [r81]; omega),
          updateEnv_ne _ _ (by dsimp only [q81]; omega),
          updateEnv_ne _ _ (by dsimp only [mj1]; omega),
          updateEnv_ne _ _ (by dsimp only [rem1]; omega)]
  have hg2 : ∀ {t : NumTerm}, t.maxVar ≤ b2 → ∀ ρ L, evalSub g2 ρ L t = evalSub s₂ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar g2 s₂ ρ L _ fun y hy => by
      dsimp only [g2, e2]
      rw [updateEnv_ne _ _ (by dsimp only [mjp2]; omega),
          updateEnv_ne _ _ (by dsimp only [r82]; omega),
          updateEnv_ne _ _ (by dsimp only [q82]; omega),
          updateEnv_ne _ _ (by dsimp only [mj2]; omega),
          updateEnv_ne _ _ (by dsimp only [rem2]; omega)]
  have hg1_rem : g1 rem1 = srem := by
    dsimp only [g1]; rw [updateEnv_ne _ _ (by dsimp only [mjp1, rem1]; omega),
      updateEnv_ne _ _ (by dsimp only [r81, rem1]; omega),
      updateEnv_ne _ _ (by dsimp only [q81, rem1]; omega), hrem1]
  have hg2_rem : g2 rem2 = srem := by
    dsimp only [g2]; rw [updateEnv_ne _ _ (by dsimp only [mjp2, rem2]; omega),
      updateEnv_ne _ _ (by dsimp only [r82, rem2]; omega),
      updateEnv_ne _ _ (by dsimp only [q82, rem2]; omega), hrem2]
  have hg1_mj : g1 mj1 = smj := by
    dsimp only [g1]; rw [updateEnv_ne _ _ (by dsimp only [mjp1, mj1]; omega),
      updateEnv_ne _ _ (by dsimp only [r81, mj1]; omega),
      updateEnv_ne _ _ (by dsimp only [q81, mj1]; omega), hmj1]
  have hg2_mj : g2 mj2 = smj := by
    dsimp only [g2]; rw [updateEnv_ne _ _ (by dsimp only [mjp2, mj2]; omega),
      updateEnv_ne _ _ (by dsimp only [r82, mj2]; omega),
      updateEnv_ne _ _ (by dsimp only [q82, mj2]; omega), hmj2]
  have hg1_q8 : g1 q81 = sq8 := by
    dsimp only [g1]; rw [updateEnv_ne _ _ (by dsimp only [mjp1, q81]; omega),
      updateEnv_ne _ _ (by dsimp only [r81, q81]; omega), updateEnv_same]
  have hg2_q8 : g2 q82 = sq8 := by
    dsimp only [g2]; rw [updateEnv_ne _ _ (by dsimp only [mjp2, q82]; omega),
      updateEnv_ne _ _ (by dsimp only [r82, q82]; omega), updateEnv_same]
  have hg1_r8 : g1 r81 = sr8 := by
    dsimp only [g1]; rw [updateEnv_ne _ _ (by dsimp only [mjp1, r81]; omega), updateEnv_same]
  have hg2_r8 : g2 r82 = sr8 := by
    dsimp only [g2]; rw [updateEnv_ne _ _ (by dsimp only [mjp2, r82]; omega), updateEnv_same]
  have hg1_mjp : g1 mjp1 = smjp := updateEnv_same _ _ _
  have hg2_mjp : g2 mjp2 = smjp := updateEnv_same _ _ _
  refine ⟨fun ρ L _ => by
      have hc1 : evalSub g1 ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      have hc2 : evalSub g2 ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      show (g1 rem1).evalLen ρ L = (g1 q81).evalLen ρ L * evalSub g1 ρ L (numConst 8) + (g1 r81).evalLen ρ L ↔
        (g2 rem2).evalLen ρ L = (g2 q82).evalLen ρ L * evalSub g2 ρ L (numConst 8) + (g2 r82).evalLen ρ L
      rw [hc1, hc2, hg1_rem, hg2_rem, hg1_q8, hg2_q8, hg1_r8, hg2_r8],
    ⟨sameArithShapeEnv_bfvTapDest (s₁ := g1) (s₂ := g2) spec
        (fun y hy ρ L hC => by
          dsimp only [g1, g2, e1, e2]
          rw [updateEnv_ne _ _ (by dsimp only [mjp1]; omega),
              updateEnv_ne _ _ (by dsimp only [r81]; omega),
              updateEnv_ne _ _ (by dsimp only [q81]; omega),
              updateEnv_ne _ _ (by dsimp only [mj1]; omega),
              updateEnv_ne _ _ (by dsimp only [rem1]; omega),
              updateEnv_ne _ _ (by dsimp only [mjp2]; omega),
              updateEnv_ne _ _ (by dsimp only [r82]; omega),
              updateEnv_ne _ _ (by dsimp only [q82]; omega),
              updateEnv_ne _ _ (by dsimp only [mj2]; omega),
              updateEnv_ne _ _ (by dsimp only [rem2]; omega)]
          exact hSpec y hy ρ L hC)
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hg1_mj, hg2_mj])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hg1_r8, hg2_r8])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hg1_mjp, hg2_mjp]),
      fun ρ L hC => by
        show evalSub g1 ρ L v₁ = (g1 q81).evalLen ρ L * evalSub g1 ρ L (walkM spec) + (g1 mjp1).evalLen ρ L ↔
          evalSub g2 ρ L v₂ = (g2 q82).evalLen ρ L * evalSub g2 ρ L (walkM spec) + (g2 mjp2).evalLen ρ L
        rw [hg1 hb1.2.2, hg2 hb2.2.2, hg1 (Nat.le_trans hT.1 hb1.1),
            hg2 (Nat.le_trans hT.1 hb2.1), hg1_q8, hg2_q8, hg1_mjp, hg2_mjp,
            hv ρ L hC, hM ρ L hC]⟩⟩

/-! ## Section 2: `V⁰` Totality & Functionality of `walkJobSpec`, & `vl_bfv_walk` -/

private theorem walkInit_subK_shape (spec : BFVSpec) (k : Nat)
    (hk : (walkJobSpec spec).maxNumVar < k) (su : NumTerm) :
    let job := walkJobSpec spec
    SameArithShapeEnv [] (updateEnv NumTerm.var job.uVar su) (updateEnv NumTerm.var job.uVar su)
      (job.init.substNum job.kVar (.var k))
      (walkInitBody spec (.var k) (.var job.uVar)) := by
  let job := walkJobSpec spec
  have hb := bfvBMax_add3_le_walkJobMax spec
  have hkv : job.kVar = bfvBMax spec + 1 := rfl
  have huv : job.uVar = bfvBMax spec + 2 := rfl
  have hu_ne_k : k ≠ job.uVar := by omega
  have h1 := sameArithShapeEnv_substVar (A := []) job.kVar k job.init
    (updateEnv NumTerm.var job.uVar su)
  rw [updateEnv_ne _ _ hu_ne_k] at h1
  have h2 : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k))
      (updateEnv NumTerm.var job.uVar su)
      job.init (walkInitBody spec (.var k) (.var job.uVar)) :=
    sameArithShapeEnv_walkInit spec
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k) job.kVar).evalLen _ _ =
          (updateEnv NumTerm.var job.uVar su k).evalLen _ _
        rw [updateEnv_same, updateEnv_ne _ _ hu_ne_k])
      (fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k) job.uVar).evalLen _ _ =
          (updateEnv NumTerm.var job.uVar su job.uVar).evalLen _ _
        rw [updateEnv_ne _ _ (by omega), updateEnv_same])
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2

private theorem walkInitAt_shape (spec : BFVSpec) (k u : Nat)
    (hk : (walkJobSpec spec).maxNumVar < k) (_hu : (walkJobSpec spec).maxNumVar < u) :
    SameArithShapeEnv [] NumTerm.var NumTerm.var
      ((walkJobSpec spec).initAt k u) (walkInitBody spec (.var k) (.var u)) := by
  let job := walkJobSpec spec
  have hb := bfvBMax_add3_le_walkJobMax spec
  have hkv : job.kVar = bfvBMax spec + 1 := rfl
  have huv : job.uVar = bfvBMax spec + 2 := rfl
  have h1 := job.initAt_shape (A := []) k u hk
  have h2 : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
      NumTerm.var job.init (walkInitBody spec (.var k) (.var u)) :=
    sameArithShapeEnv_walkInit spec
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u) job.kVar).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
      (fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u) job.uVar).evalLen _ _ = _
        rw [updateEnv_same]; rfl)
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2

private theorem walkStep_subKU_shape (spec : BFVSpec) (k u : Nat)
    (hk : (walkJobSpec spec).maxNumVar < k) (hu : (walkJobSpec spec).maxNumVar < u)
    (sv : NumTerm) :
    let job := walkJobSpec spec
    SameArithShapeEnv [] (updateEnv NumTerm.var job.vVar sv) (updateEnv NumTerm.var job.vVar sv)
      ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
      (walkStepBody spec (.var u) (.var job.vVar)) := by
  let job := walkJobSpec spec
  have hb := bfvBMax_add3_le_walkJobMax spec
  have hkv : job.kVar = bfvBMax spec + 1 := rfl
  have huv : job.uVar = bfvBMax spec + 2 := rfl
  have hvv : job.vVar = bfvBMax spec + 3 := rfl
  have hu_ne_v : u ≠ job.vVar := by omega
  have hk_ne_v : k ≠ job.vVar := by omega
  have hk_ne_u : k ≠ job.uVar := by omega
  have h1 := sameArithShapeEnv_substVar (A := []) job.uVar u
    (job.step.substNum job.kVar (.var k)) (updateEnv NumTerm.var job.vVar sv)
  rw [updateEnv_ne _ _ hu_ne_v] at h1
  have h2 := sameArithShapeEnv_substVar (A := []) job.kVar k job.step
    (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u))
  rw [updateEnv_ne _ _ hk_ne_u, updateEnv_ne _ _ hk_ne_v] at h2
  have h3 : SameArithShapeEnv []
      (updateEnv (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u)) job.kVar (.var k))
      (updateEnv NumTerm.var job.vVar sv)
      job.step (walkStepBody spec (.var u) (.var job.vVar)) :=
    sameArithShapeEnv_walkStep spec
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u))
              job.kVar (.var k) job.uVar).evalLen _ _ =
          (updateEnv NumTerm.var job.vVar sv u).evalLen _ _
        rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ hu_ne_v])
      (fun _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u))
              job.kVar (.var k) job.vVar).evalLen _ _ =
          (updateEnv NumTerm.var job.vVar sv job.vVar).evalLen _ _
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same])
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
    (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2) h3)

private theorem walkStepAt_shape (spec : BFVSpec) (k u v : Nat)
    (hk : (walkJobSpec spec).maxNumVar < k) (hu : (walkJobSpec spec).maxNumVar < u) :
    SameArithShapeEnv [] NumTerm.var NumTerm.var
      ((walkJobSpec spec).stepAt k u v) (walkStepBody spec (.var u) (.var v)) := by
  let job := walkJobSpec spec
  have hb := bfvBMax_add3_le_walkJobMax spec
  have hkv : job.kVar = bfvBMax spec + 1 := rfl
  have huv : job.uVar = bfvBMax spec + 2 := rfl
  have hvv : job.vVar = bfvBMax spec + 3 := rfl
  have h1 := job.stepAt_shape (A := []) k u v hk hu
  have h2 : SameArithShapeEnv []
      (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
        job.vVar (.var v))
      NumTerm.var job.step (walkStepBody spec (.var u) (.var v)) :=
    sameArithShapeEnv_walkStep spec
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
              job.vVar (.var v) job.uVar).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
      (fun _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
              job.vVar (.var v) job.vVar).evalLen _ _ = _
        rw [updateEnv_same]; rfl)
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2

private def v0_walkInitBody_intro {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (kT uT : NumTerm) (mj0 q : Nat)
    (hmj0 : max (bfvBMax spec) (max kT.maxVar uT.maxVar) + 2 < mj0)
    (_hq : max (bfvBMax spec) (max kT.maxVar uT.maxVar) + 2 < q)
    (hmj0Lt : V0ExtProof Γ (.lt (.var mj0) (walkM spec) :: Δ))
    (hqLt : V0ExtProof Γ (.lt (.var q) (walkQ spec) :: Δ))
    (hkEq : V0ExtProof Γ (.eq kT (.add (.mul (.var mj0) (walkQ spec)) (.var q)) :: Δ))
    (huEq : V0ExtProof Γ (.eq uT (.add (.mul (.var q) (walkM spec)) (.var mj0)) :: Δ)) :
    V0ExtProof Γ (walkInitBody spec kT uT :: Δ) := by
  have hT := walkTerms_maxVar_le spec
  let base := max (bfvBMax spec) (max kT.maxVar uT.maxVar)
  let mj0V := base + 1; let qV := base + 2
  have hb : bfvBMax spec ≤ base ∧ kT.maxVar ≤ base ∧ uT.maxVar ≤ base := by
    dsimp only [base]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  dsimp only [walkInitBody]
  refine v0BExWit mj0V (walkM spec) (.var mj0)
    (.bEx qV (walkQ spec)
      (.and (.eq kT (.add (.mul (.var mj0V) (walkQ spec)) (.var qV)))
            (.eq uT (.add (.mul (.var qV) (walkM spec)) (.var mj0V)))))
    (.bEx qV (walkQ spec)
      (.and (.eq kT (.add (.mul (.var mj0) (walkQ spec)) (.var qV)))
            (.eq uT (.add (.mul (.var qV) (walkM spec)) (.var mj0)))))
    ⟨fun ρ L _ => evalSub_upd_fresh mj0V (t := walkQ spec) (by dsimp only [mj0V]; omega) (.var mj0) ρ L,
     fun sq => ⟨fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var mj0V (.var mj0)) qV sq
        let eR := updateEnv NumTerm.var qV sq
        have hk1 := evalSub_congr_maxVar eL eR ρ L kT fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [qV]; omega),
            updateEnv_ne _ _ (by dsimp only [mj0V]; omega),
            updateEnv_ne _ _ (by dsimp only [qV]; omega)]
        have hQ1 := evalSub_congr_maxVar eL eR ρ L (walkQ spec) fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [qV]; omega),
            updateEnv_ne _ _ (by dsimp only [mj0V]; omega),
            updateEnv_ne _ _ (by dsimp only [qV]; omega)]
        show evalSub eL ρ L kT = (eL mj0V).evalLen ρ L * evalSub eL ρ L (walkQ spec) + (eL qV).evalLen ρ L ↔
          evalSub eR ρ L kT = (eR mj0).evalLen ρ L * evalSub eR ρ L (walkQ spec) + (eR qV).evalLen ρ L
        dsimp only [eL, eR] at hk1 hQ1 ⊢
        rw [hk1, hQ1, updateEnv_ne _ _ (by dsimp only [qV, mj0V]; omega), updateEnv_same,
            updateEnv_same, updateEnv_ne _ _ (by dsimp only [qV]; omega), updateEnv_same],
      fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var mj0V (.var mj0)) qV sq
        let eR := updateEnv NumTerm.var qV sq
        have hu1 := evalSub_congr_maxVar eL eR ρ L uT fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [qV]; omega),
            updateEnv_ne _ _ (by dsimp only [mj0V]; omega),
            updateEnv_ne _ _ (by dsimp only [qV]; omega)]
        have hM1 := evalSub_congr_maxVar eL eR ρ L (walkM spec) fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [qV]; omega),
            updateEnv_ne _ _ (by dsimp only [mj0V]; omega),
            updateEnv_ne _ _ (by dsimp only [qV]; omega)]
        show evalSub eL ρ L uT = (eL qV).evalLen ρ L * evalSub eL ρ L (walkM spec) + (eL mj0V).evalLen ρ L ↔
          evalSub eR ρ L uT = (eR qV).evalLen ρ L * evalSub eR ρ L (walkM spec) + (eR mj0).evalLen ρ L
        dsimp only [eL, eR] at hu1 hM1 ⊢
        rw [hu1, hM1, updateEnv_same, updateEnv_ne _ _ (by dsimp only [qV, mj0V]; omega),
            updateEnv_same, updateEnv_same, updateEnv_ne _ _ (by dsimp only [qV]; omega)]⟩⟩
    hmj0Lt ?_
  exact v0BExWit qV (walkQ spec) (.var q)
    (.and (.eq kT (.add (.mul (.var mj0) (walkQ spec)) (.var qV)))
          (.eq uT (.add (.mul (.var qV) (walkM spec)) (.var mj0))))
    (.and (.eq kT (.add (.mul (.var mj0) (walkQ spec)) (.var q)))
          (.eq uT (.add (.mul (.var q) (walkM spec)) (.var mj0))))
    ⟨fun ρ L _ => by
      have hk1 := evalSub_upd_fresh qV (t := kT) (by dsimp only [qV]; omega) (.var q) ρ L
      have hQ1 := evalSub_upd_fresh qV (t := walkQ spec) (by dsimp only [qV]; omega) (.var q) ρ L
      show evalSub (updateEnv NumTerm.var qV (.var q)) ρ L kT =
          (updateEnv NumTerm.var qV (.var q) mj0).evalLen ρ L *
            evalSub (updateEnv NumTerm.var qV (.var q)) ρ L (walkQ spec) +
            (updateEnv NumTerm.var qV (.var q) qV).evalLen ρ L ↔ _
      rw [hk1, hQ1, updateEnv_ne _ _ (by dsimp only [qV]; omega), updateEnv_same]; rfl,
     fun ρ L _ => by
      have hu1 := evalSub_upd_fresh qV (t := uT) (by dsimp only [qV]; omega) (.var q) ρ L
      have hM1 := evalSub_upd_fresh qV (t := walkM spec) (by dsimp only [qV]; omega) (.var q) ρ L
      show evalSub (updateEnv NumTerm.var qV (.var q)) ρ L uT =
          (updateEnv NumTerm.var qV (.var q) qV).evalLen ρ L *
            evalSub (updateEnv NumTerm.var qV (.var q)) ρ L (walkM spec) +
            (updateEnv NumTerm.var qV (.var q) mj0).evalLen ρ L ↔ _
      rw [hu1, hM1, updateEnv_same, updateEnv_ne _ _ (by dsimp only [qV]; omega)]; rfl⟩
    hqLt (.andR _ _ hkEq huEq)

private def v0_walkInitBody_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (kT uT : NumTerm) (bound : Nat)
    (h : ∀ mj0 q : Nat,
      max bound (max (bfvBMax spec) (max kT.maxVar uT.maxVar) + 3) < mj0 → mj0 < q →
      V0ExtProof (.lt (.var mj0) (walkM spec) :: .lt (.var q) (walkQ spec) ::
        .eq kT (.add (.mul (.var mj0) (walkQ spec)) (.var q)) ::
        .eq uT (.add (.mul (.var q) (walkM spec)) (.var mj0)) :: Γ) Δ) :
    V0ExtProof (walkInitBody spec kT uT :: Γ) Δ := by
  have hT := walkTerms_maxVar_le spec
  let base := max (bfvBMax spec) (max kT.maxVar uT.maxVar)
  let mj0V := base + 1; let qV := base + 2
  let b0 := max bound (base + 3)
  have hb : bfvBMax spec ≤ base ∧ kT.maxVar ≤ base ∧ uT.maxVar ≤ base := by
    dsimp only [base]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  dsimp only [walkInitBody]
  refine v0BExElimBnd mj0V (walkM spec) _ b0
    (fun mj0 => .bEx qV (walkQ spec)
      (.and (.eq kT (.add (.mul (.var mj0) (walkQ spec)) (.var qV)))
            (.eq uT (.add (.mul (.var qV) (walkM spec)) (.var mj0)))))
    (fun mj0 hmj0 => ⟨fun ρ L _ => evalSub_upd_fresh mj0V (t := walkQ spec)
        (by omega) (.var mj0) ρ L,
      fun sq => ⟨fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var mj0V (.var mj0)) qV sq
        let eR := updateEnv NumTerm.var qV sq
        have hk1 := evalSub_congr_maxVar eL eR ρ L kT fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        have hQ1 := evalSub_congr_maxVar eL eR ρ L (walkQ spec) fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        show evalSub eL ρ L kT = (eL mj0V).evalLen ρ L * evalSub eL ρ L (walkQ spec) + (eL qV).evalLen ρ L ↔
          evalSub eR ρ L kT = (eR mj0).evalLen ρ L * evalSub eR ρ L (walkQ spec) + (eR qV).evalLen ρ L
        dsimp only [eL, eR] at hk1 hQ1 ⊢
        rw [hk1, hQ1, updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [b0] at hmj0; omega), updateEnv_same],
       fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var mj0V (.var mj0)) qV sq
        let eR := updateEnv NumTerm.var qV sq
        have hu1 := evalSub_congr_maxVar eL eR ρ L uT fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        have hM1 := evalSub_congr_maxVar eL eR ρ L (walkM spec) fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        show evalSub eL ρ L uT = (eL qV).evalLen ρ L * evalSub eL ρ L (walkM spec) + (eL mj0V).evalLen ρ L ↔
          evalSub eR ρ L uT = (eR qV).evalLen ρ L * evalSub eR ρ L (walkM spec) + (eR mj0).evalLen ρ L
        dsimp only [eL, eR] at hu1 hM1 ⊢
        rw [hu1, hM1, updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same,
            updateEnv_same, updateEnv_ne _ _ (by dsimp only [b0] at hmj0; omega)]⟩⟩)
    fun mj0 hmj0 => v0SwapL _ _ ?_
  refine v0BExElimBnd qV (walkQ spec) _ mj0
    (fun q => .and (.eq kT (.add (.mul (.var mj0) (walkQ spec)) (.var q)))
                   (.eq uT (.add (.mul (.var q) (walkM spec)) (.var mj0))))
    (fun q _hq => ⟨fun ρ L _ => by
      have hk1 := evalSub_upd_fresh qV (t := kT) (by omega) (.var q) ρ L
      have hQ1 := evalSub_upd_fresh qV (t := walkQ spec) (by omega) (.var q) ρ L
      show evalSub (updateEnv NumTerm.var qV (.var q)) ρ L kT =
          (updateEnv NumTerm.var qV (.var q) mj0).evalLen ρ L *
            evalSub (updateEnv NumTerm.var qV (.var q)) ρ L (walkQ spec) +
            (updateEnv NumTerm.var qV (.var q) qV).evalLen ρ L ↔ _
      rw [hk1, hQ1, updateEnv_ne _ _ (by dsimp only [b0] at hmj0; omega), updateEnv_same]; rfl,
     fun ρ L _ => by
      have hu1 := evalSub_upd_fresh qV (t := uT) (by omega) (.var q) ρ L
      have hM1 := evalSub_upd_fresh qV (t := walkM spec) (by omega) (.var q) ρ L
      show evalSub (updateEnv NumTerm.var qV (.var q)) ρ L uT =
          (updateEnv NumTerm.var qV (.var q) qV).evalLen ρ L *
            evalSub (updateEnv NumTerm.var qV (.var q)) ρ L (walkM spec) +
            (updateEnv NumTerm.var qV (.var q) mj0).evalLen ρ L ↔ _
      rw [hu1, hM1, updateEnv_same, updateEnv_ne _ _ (by dsimp only [b0] at hmj0; omega)]; rfl⟩)
    fun q hq => v0SwapL _ _ (v0AndL _ _ (v0WL (h mj0 q hmj0 hq) (by v0m)))

/-- Totality of `(walkJobSpec spec).init` in `V⁰`. -/
def v0_walkInit_tot (spec : BFVSpec) (k : Nat) (hk : (walkJobSpec spec).maxNumVar < k) :
    let job := walkJobSpec spec
    V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
      [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))] := by
  let job := walkJobSpec spec
  have hT := walkTerms_maxVar_le spec
  have hb := bfvBMax_lt_walkJobMax spec
  let m0 := max (NumTerm.var k).maxVar (max (walkM spec).maxVar (walkQ spec).maxVar) + 1
  let q0 := m0 + 1
  refine v0CutW (.bEx m0 (walkM spec) (.bEx q0 (walkQ spec)
      (.eq (.var k) (.add (.mul (.var m0) (walkQ spec)) (.var q0)))))
    (v0_pair_decode (.var k) (walkM spec) (walkQ spec)) (by v0m) ?_
  refine v0BExElimBnd m0 (walkM spec) _ (max (k + 5) q0 + 1)
    (fun mj0 => .bEx q0 (walkQ spec) (.eq (.var k) (.add (.mul (.var mj0) (walkQ spec)) (.var q0))))
    (fun mj0 _ => ⟨fun ρ L _ => evalSub_upd_fresh m0 (t := walkQ spec)
        (by dsimp only [m0]; omega) (.var mj0) ρ L,
      fun sq ρ L _ => by
        have hQ := evalSub_congr_maxVar
          (updateEnv (updateEnv NumTerm.var m0 (.var mj0)) q0 sq)
          (updateEnv NumTerm.var q0 sq) ρ L (walkQ spec) fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [q0, m0]; omega),
                updateEnv_ne _ _ (by dsimp only [m0]; omega),
                updateEnv_ne _ _ (by dsimp only [q0, m0]; omega)]
        show (updateEnv (updateEnv NumTerm.var m0 (.var mj0)) q0 sq k).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var m0 (.var mj0)) q0 sq m0).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var m0 (.var mj0)) q0 sq) ρ L (walkQ spec) +
              (updateEnv (updateEnv NumTerm.var m0 (.var mj0)) q0 sq q0).evalLen ρ L ↔
          (updateEnv NumTerm.var q0 sq k).evalLen ρ L =
            (updateEnv NumTerm.var q0 sq mj0).evalLen ρ L *
              evalSub (updateEnv NumTerm.var q0 sq) ρ L (walkQ spec) +
              (updateEnv NumTerm.var q0 sq q0).evalLen ρ L
        rw [hQ, updateEnv_ne _ _ (by dsimp only [q0, m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [q0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [q0, m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun mj0 hmj0 => v0SwapL _ _ ?_
  refine v0BExElimBnd q0 (walkQ spec) _ (mj0 + 1)
    (fun q => .eq (.var k) (.add (.mul (.var mj0) (walkQ spec)) (.var q)))
    (fun q _ ρ L _ => by
      have hQ := evalSub_upd_fresh q0 (t := walkQ spec) (by dsimp only [q0, m0]; omega) (.var q) ρ L
      show (updateEnv NumTerm.var q0 (.var q) k).evalLen ρ L =
          (updateEnv NumTerm.var q0 (.var q) mj0).evalLen ρ L *
            evalSub (updateEnv NumTerm.var q0 (.var q)) ρ L (walkQ spec) +
            (updateEnv NumTerm.var q0 (.var q) q0).evalLen ρ L ↔ _
      rw [hQ, updateEnv_ne _ _ (by dsimp only [q0, m0, NumTerm.maxVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun q hq => ?_
  let uExpr := NumTerm.add (.mul (.var q) (walkM spec)) (.var mj0)
  refine v0LetTerm uExpr (q + 1) fun u hu => ?_
  refine v0CutW (.lt uExpr (walkV spec))
    (v0_pair_lt (.var q) (.var mj0) (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0Cut1 (.lt (.var u) job.vTerm)
    (v0Arith2 (.eq (.var u) uExpr) (.lt uExpr (walkV spec)) (.lt (.var u) job.vTerm)
      rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, job, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  -- Rename `(mj0, q)` above `u + 3` so `v0_walkInitBody_intro` applies cleanly
  refine v0LetTerm (.var mj0) (u + 4) fun mj0' hmj0' => ?_
  refine v0LetTerm (.var q) mj0' fun q' hq' => ?_
  have hBody : V0ExtProof
      [.eq (.var mj0') (.var mj0), .lt (.var mj0) (walkM spec),
       .eq (.var q') (.var q), .lt (.var q) (walkQ spec),
       .eq (.var k) (.add (.mul (.var mj0) (walkQ spec)) (.var q)),
       .eq (.var u) uExpr]
      [walkInitBody spec (.var k) (.var u)] :=
    v0_walkInitBody_intro spec (.var k) (.var u) mj0' q'
      (by dsimp only [NumTerm.maxVar]; omega) (by dsimp only [NumTerm.maxVar]; omega)
      (v0Arith2 (.eq (.var mj0') (.var mj0)) (.lt (.var mj0) (walkM spec))
        (.lt (.var mj0') (walkM spec)) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (v0Arith2 (.eq (.var q') (.var q)) (.lt (.var q) (walkQ spec))
        (.lt (.var q') (walkQ spec)) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (v0Arith3 (.eq (.var mj0') (.var mj0)) (.eq (.var q') (.var q))
        (.eq (.var k) (.add (.mul (.var mj0) (walkQ spec)) (.var q)))
        (.eq (.var k) (.add (.mul (.var mj0') (walkQ spec)) (.var q')))
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
      (v0Arith3 (.eq (.var mj0') (.var mj0)) (.eq (.var q') (.var q)) (.eq (.var u) uExpr)
        (.eq (.var u) (.add (.mul (.var q') (walkM spec)) (.var mj0')))
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, uExpr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
  refine v0CutW (walkInitBody spec (.var k) (.var u)) hBody (by v0m) ?_
  have hb3 := bfvBMax_add3_le_walkJobMax spec
  have huv : job.uVar = bfvBMax spec + 2 := rfl
  exact v0BExWit job.uVar job.vTerm (.var u)
    (job.init.substNum job.kVar (.var k))
    (walkInitBody spec (.var k) (.var u))
    (sameArithShapeEnv_trans (walkInit_subK_shape spec k hk (.var u))
      (sameArithShapeEnv_walkInit spec
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by rw [huv]; omega)])
        (fun _ _ _ => by
          show (updateEnv NumTerm.var job.uVar (.var u) k).evalLen _ _ = _
          rw [updateEnv_ne _ _ (by rw [huv]; omega)]; rfl)
        (fun _ _ _ => by
          show (updateEnv NumTerm.var job.uVar (.var u) job.uVar).evalLen _ _ = _
          rw [updateEnv_same]; rfl)))
    (v0W (.ax (.lt (.var u) job.vTerm)) (by v0m) (by v0m))
    (v0W (.ax (walkInitBody spec (.var k) (.var u))) (by v0m) (by v0m))

/-- Functionality of `(walkJobSpec spec).init` in `V⁰`. -/
def v0_walkInit_fun (spec : BFVSpec) (k u₁ u₂ : Nat)
    (hk : (walkJobSpec spec).maxNumVar < k)
    (hu1 : (walkJobSpec spec).maxNumVar < u₁) (hu2 : (walkJobSpec spec).maxNumVar < u₂) :
    let job := walkJobSpec spec
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u₁) job.vTerm, .lt (.var u₂) job.vTerm,
      job.initAt k u₁, job.initAt k u₂] [.eq (.var u₁) (.var u₂)] := by
  let job := walkJobSpec spec
  refine v0CutW (walkInitBody spec (.var k) (.var u₁))
    (v0ShapeEq _ _ (walkInitAt_shape spec k u₁ hk hu1)).1 (by v0m) ?_
  refine v0CutW (walkInitBody spec (.var k) (.var u₂))
    (v0ShapeEq _ _ (walkInitAt_shape spec k u₂ hk hu2)).1 (by v0m) ?_
  refine v0WL (Γ := [walkInitBody spec (.var k) (.var u₁), walkInitBody spec (.var k) (.var u₂)])
    ?_ (by v0m)
  refine v0_walkInitBody_elim spec (.var k) (.var u₁) (max k (max u₁ u₂) + 1)
    fun mj₁ q₁ hmj₁ hq₁ => ?_
  refine v0WL (Γ := [walkInitBody spec (.var k) (.var u₂),
      .lt (.var q₁) (walkQ spec),
      .eq (.var k) (.add (.mul (.var mj₁) (walkQ spec)) (.var q₁)),
      .eq (.var u₁) (.add (.mul (.var q₁) (walkM spec)) (.var mj₁))]) ?_ (by v0m)
  refine v0_walkInitBody_elim spec (.var k) (.var u₂) (q₁ + 1) fun mj₂ q₂ _hmj₂ _hq₂ => ?_
  refine v0Cut1 (.eq (.add (.mul (.var mj₁) (walkQ spec)) (.var q₁))
      (.add (.mul (.var mj₂) (walkQ spec)) (.var q₂)))
    (v0Arith2 (.eq (.var k) (.add (.mul (.var mj₁) (walkQ spec)) (.var q₁)))
      (.eq (.var k) (.add (.mul (.var mj₂) (walkQ spec)) (.var q₂)))
      (.eq (.add (.mul (.var mj₁) (walkQ spec)) (.var q₁))
        (.add (.mul (.var mj₂) (walkQ spec)) (.var q₂))) rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  refine v0CutW (.and (.eq (.var mj₁) (.var mj₂)) (.eq (.var q₁) (.var q₂)))
    (v0_divMod_unique (.var mj₁) (.var q₁) (.var mj₂) (.var q₂) (walkQ spec)) (by v0m) ?_
  refine v0AndL _ _ ?_
  exact v0Arith4 (.eq (.var mj₁) (.var mj₂)) (.eq (.var q₁) (.var q₂))
    (.eq (.var u₁) (.add (.mul (.var q₁) (walkM spec)) (.var mj₁)))
    (.eq (.var u₂) (.add (.mul (.var q₂) (walkM spec)) (.var mj₂)))
    (.eq (.var u₁) (.var u₂)) rfl rfl rfl rfl rfl
    (fun _ _ h1 h2 h3 h4 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 h4 ⊢; rw [h3, h4, h1, h2])
    (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)

/-- Unquantified outer body of `walkStepBody` at explicit `(rem, mj)` and inner `(q8, r8, mj')`
quantifier variables. -/
def walkStepOuterAt (spec : BFVSpec) (uT vT : NumTerm) (rem mj q8V r8V mj'V : Nat) : SigmaB0Form :=
  .and (.eq uT (.add (.mul (.var rem) (walkM spec)) (.var mj)))
    (.or
      (.and (.le (.var rem) .one) (.eq vT uT))
      (.and (.lt .one (.var rem))
        (.bEx q8V (walkQ spec)
          (.bEx r8V (numConst 8)
            (.bEx mj'V (walkM spec)
              (.and (.eq (.var rem) (.add (.mul (.var q8V) (numConst 8)) (.var r8V)))
                (.and (bfvTapDestForm spec (.var mj) (.var r8V) (.var mj'V))
                      (.eq vT (.add (.mul (.var q8V) (walkM spec)) (.var mj'V))))))))))

private theorem walkStepOuterAt_shape {C : List SigmaB0Form} {f₁ f₂ : Nat → NumTerm}
    (spec : BFVSpec) {uT vT : NumTerm} {rem₁ mj₁ q8₁ r8₁ mjp₁ rem₂ mj₂ q8₂ r8₂ mjp₂ : Nat}
    (hq81 : bfvBMax spec < q8₁) (hr81 : q8₁ < r8₁) (hmjp1 : r8₁ < mjp₁)
    (hq82 : bfvBMax spec < q8₂) (hr82 : q8₂ < r8₂) (hmjp2 : r8₂ < mjp₂)
    (_hu_1 : uT.maxVar < q8₁) (hv_1 : vT.maxVar < q8₁)
    (_hu_2 : uT.maxVar < q8₂) (hv_2 : vT.maxVar < q8₂)
    (hrem_1 : rem₁ < q8₁ ∨ mjp₁ < rem₁) (hmj_1 : mj₁ < q8₁ ∨ mjp₁ < mj₁)
    (hrem_2 : rem₂ < q8₂ ∨ mjp₂ < rem₂) (hmj_2 : mj₂ < q8₂ ∨ mjp₂ < mj₂)
    (hSpec : ∀ y ≤ bfvBMax spec, f₁ y = f₂ y)
    (hu : ∀ ρ L, evalSub f₁ ρ L uT = evalSub f₂ ρ L uT)
    (hv : ∀ ρ L, evalSub f₁ ρ L vT = evalSub f₂ ρ L vT)
    (hremEq : f₁ rem₁ = f₂ rem₂) (hmjEq : f₁ mj₁ = f₂ mj₂) :
    SameArithShapeEnv C f₁ f₂
      (walkStepOuterAt spec uT vT rem₁ mj₁ q8₁ r8₁ mjp₁)
      (walkStepOuterAt spec uT vT rem₂ mj₂ q8₂ r8₂ mjp₂) := by
  have hT := walkTerms_maxVar_le spec
  have hM : ∀ ρ L, evalSub f₁ ρ L (walkM spec) = evalSub f₂ ρ L (walkM spec) := fun ρ L =>
    evalSub_congr_maxVar f₁ f₂ ρ L (walkM spec) fun y hy => by rw [hSpec y (by omega)]
  have hQ : ∀ ρ L, evalSub f₁ ρ L (walkQ spec) = evalSub f₂ ρ L (walkQ spec) := fun ρ L =>
    evalSub_congr_maxVar f₁ f₂ ρ L (walkQ spec) fun y hy => by rw [hSpec y (by omega)]
  refine ⟨fun ρ L _ => by
      show evalSub f₁ ρ L uT = (f₁ rem₁).evalLen ρ L * evalSub f₁ ρ L (walkM spec) + (f₁ mj₁).evalLen ρ L ↔
        evalSub f₂ ρ L uT = (f₂ rem₂).evalLen ρ L * evalSub f₂ ρ L (walkM spec) + (f₂ mj₂).evalLen ρ L
      rw [hu ρ L, hM ρ L, hremEq, hmjEq],
    ⟨⟨fun _ _ _ => by show (f₁ rem₁).evalLen _ _ ≤ 1 ↔ (f₂ rem₂).evalLen _ _ ≤ 1; rw [hremEq],
      fun ρ L _ => by
        show evalSub f₁ ρ L vT = evalSub f₁ ρ L uT ↔ evalSub f₂ ρ L vT = evalSub f₂ ρ L uT
        rw [hv ρ L, hu ρ L]⟩,
     ⟨fun _ _ _ => by show 1 < (f₁ rem₁).evalLen _ _ ↔ 1 < (f₂ rem₂).evalLen _ _; rw [hremEq],
      ⟨fun ρ L _ => hQ ρ L,
       fun sq8 => ⟨fun ρ L _ => by
          have h1 : evalSub (updateEnv f₁ q8₁ sq8) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          have h2 : evalSub (updateEnv f₂ q8₂ sq8) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          exact h1.trans h2.symm,
        fun sr8 => ⟨fun ρ L _ => by
            have h1 := evalSub_congr_maxVar (updateEnv (updateEnv f₁ q8₁ sq8) r8₁ sr8) f₁ ρ L (walkM spec)
              fun y hy => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
            have h2 := evalSub_congr_maxVar (updateEnv (updateEnv f₂ q8₂ sq8) r8₂ sr8) f₂ ρ L (walkM spec)
              fun y hy => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
            rw [h1, h2, hM ρ L],
          fun smjp => ?_⟩⟩⟩⟩⟩⟩
  let g1 := updateEnv (updateEnv (updateEnv f₁ q8₁ sq8) r8₁ sr8) mjp₁ smjp
  let g2 := updateEnv (updateEnv (updateEnv f₂ q8₂ sq8) r8₂ sr8) mjp₂ smjp
  have hg1_rem : g1 rem₁ = f₁ rem₁ := by
    dsimp only [g1]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hg2_rem : g2 rem₂ = f₂ rem₂ := by
    dsimp only [g2]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hg1_mj : g1 mj₁ = f₁ mj₁ := by
    dsimp only [g1]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hg2_mj : g2 mj₂ = f₂ mj₂ := by
    dsimp only [g2]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hg1_q8 : g1 q8₁ = sq8 := by
    dsimp only [g1]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
  have hg2_q8 : g2 q8₂ = sq8 := by
    dsimp only [g2]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
  have hg1_r8 : g1 r8₁ = sr8 := by
    dsimp only [g1]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]
  have hg2_r8 : g2 r8₂ = sr8 := by
    dsimp only [g2]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]
  have hg1_mjp : g1 mjp₁ = smjp := updateEnv_same _ _ _
  have hg2_mjp : g2 mjp₂ = smjp := updateEnv_same _ _ _
  have hg1_v : ∀ ρ L, evalSub g1 ρ L vT = evalSub f₁ ρ L vT := fun ρ L =>
    evalSub_congr_maxVar g1 f₁ ρ L vT fun y hy => by
      dsimp only [g1]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hg2_v : ∀ ρ L, evalSub g2 ρ L vT = evalSub f₂ ρ L vT := fun ρ L =>
    evalSub_congr_maxVar g2 f₂ ρ L vT fun y hy => by
      dsimp only [g2]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hg1_M : ∀ ρ L, evalSub g1 ρ L (walkM spec) = evalSub f₁ ρ L (walkM spec) := fun ρ L =>
    evalSub_congr_maxVar g1 f₁ ρ L (walkM spec) fun y hy => by
      dsimp only [g1]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hg2_M : ∀ ρ L, evalSub g2 ρ L (walkM spec) = evalSub f₂ ρ L (walkM spec) := fun ρ L =>
    evalSub_congr_maxVar g2 f₂ ρ L (walkM spec) fun y hy => by
      dsimp only [g2]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  exact ⟨fun ρ L _ => by
      have hc1 : evalSub g1 ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      have hc2 : evalSub g2 ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      show (g1 rem₁).evalLen ρ L = (g1 q8₁).evalLen ρ L * evalSub g1 ρ L (numConst 8) + (g1 r8₁).evalLen ρ L ↔
        (g2 rem₂).evalLen ρ L = (g2 q8₂).evalLen ρ L * evalSub g2 ρ L (numConst 8) + (g2 r8₂).evalLen ρ L
      rw [hc1, hc2, hg1_rem, hg2_rem, hremEq, hg1_q8, hg2_q8, hg1_r8, hg2_r8],
    ⟨sameArithShapeEnv_bfvTapDest (s₁ := g1) (s₂ := g2) spec
        (fun y hy _ _ _ => by
          dsimp only [g1, g2]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              hSpec y hy])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hg1_mj, hg2_mj, hmjEq])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hg1_r8, hg2_r8])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hg1_mjp, hg2_mjp]),
      fun ρ L _ => by
        show evalSub g1 ρ L vT = (g1 q8₁).evalLen ρ L * evalSub g1 ρ L (walkM spec) + (g1 mjp₁).evalLen ρ L ↔
          evalSub g2 ρ L vT = (g2 q8₂).evalLen ρ L * evalSub g2 ρ L (walkM spec) + (g2 mjp₂).evalLen ρ L
        rw [hg1_v, hg2_v, hg1_M, hg2_M, hg1_q8, hg2_q8, hg1_mjp, hg2_mjp, hv ρ L, hM ρ L]⟩⟩

private def v0_walkStepBody_selfLoop {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (uT vT : NumTerm) (rem mj : Nat)
    (hrem : max (bfvBMax spec) (max uT.maxVar vT.maxVar) + 5 < rem) (hmj : rem < mj)
    (hremLt : V0ExtProof Γ (.lt (.var rem) (walkQ spec) :: Δ))
    (hmjLt : V0ExtProof Γ (.lt (.var mj) (walkM spec) :: Δ))
    (huEq : V0ExtProof Γ (.eq uT (.add (.mul (.var rem) (walkM spec)) (.var mj)) :: Δ))
    (hle1 : V0ExtProof Γ (.le (.var rem) .one :: Δ))
    (hvEq : V0ExtProof Γ (.eq vT uT :: Δ)) :
    V0ExtProof Γ (walkStepBody spec uT vT :: Δ) := by
  have hT := walkTerms_maxVar_le spec
  let base := max (bfvBMax spec) (max uT.maxVar vT.maxVar)
  let remV := base + 1; let mjV := base + 2; let q8V := base + 3; let r8V := base + 4; let mj'V := base + 5
  have hb : bfvBMax spec ≤ base ∧ uT.maxVar ≤ base ∧ vT.maxVar ≤ base := by
    dsimp only [base]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  dsimp only [walkStepBody]
  refine v0BExWit remV (walkQ spec) (.var rem)
    (.bEx mjV (walkM spec) (walkStepOuterAt spec uT vT remV mjV q8V r8V mj'V))
    (.bEx mjV (walkM spec) (walkStepOuterAt spec uT vT rem mjV q8V r8V mj'V))
    ⟨fun ρ L _ => evalSub_upd_fresh remV (t := walkM spec) (by dsimp only [remV]; omega) (.var rem) ρ L,
     fun smj => walkStepOuterAt_shape spec
      (by dsimp only [q8V]; omega) (by dsimp only [q8V, r8V]; omega) (by dsimp only [r8V, mj'V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V, r8V]; omega) (by dsimp only [r8V, mj'V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V]; omega)
      (Or.inl (by dsimp only [remV, q8V]; omega)) (Or.inl (by dsimp only [mjV, q8V]; omega))
      (Or.inr (by dsimp only [mj'V]; omega)) (Or.inl (by dsimp only [mjV, q8V]; omega))
      (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega),
        updateEnv_ne _ _ (by dsimp only [remV]; omega),
        updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (fun ρ L => evalSub_congr_maxVar _ _ ρ L uT fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega),
            updateEnv_ne _ _ (by dsimp only [remV]; omega),
            updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (fun ρ L => evalSub_congr_maxVar _ _ ρ L vT fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega),
            updateEnv_ne _ _ (by dsimp only [remV]; omega),
            updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (by rw [updateEnv_ne _ _ (by dsimp only [mjV, remV]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (by rw [updateEnv_same, updateEnv_same])⟩
    hremLt ?_
  exact v0BExWit mjV (walkM spec) (.var mj)
    (walkStepOuterAt spec uT vT rem mjV q8V r8V mj'V)
    (walkStepOuterAt spec uT vT rem mj q8V r8V mj'V)
    (walkStepOuterAt_shape spec
      (by dsimp only [q8V]; omega) (by dsimp only [q8V, r8V]; omega) (by dsimp only [r8V, mj'V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V, r8V]; omega) (by dsimp only [r8V, mj'V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V]; omega)
      (Or.inr (by dsimp only [mj'V]; omega)) (Or.inl (by dsimp only [mjV, q8V]; omega))
      (Or.inr (by dsimp only [mj'V]; omega)) (Or.inr (by dsimp only [mj'V]; omega))
      (fun y hy => updateEnv_ne _ _ (by dsimp only [mjV]; omega))
      (fun ρ L => evalSub_upd_fresh mjV (t := uT) (by dsimp only [mjV]; omega) (.var mj) ρ L)
      (fun ρ L => evalSub_upd_fresh mjV (t := vT) (by dsimp only [mjV]; omega) (.var mj) ρ L)
      (updateEnv_ne _ _ (by dsimp only [mjV]; omega))
      (updateEnv_same _ _ _))
    hmjLt (.andR _ _ huEq (.orR₁ _ _ (.andR _ _ hle1 hvEq)))

private def v0_walkStepBody_div8 {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (uT vT : NumTerm) (rem mj q8 r8 mj' : Nat)
    (hrem : max (bfvBMax spec) (max uT.maxVar vT.maxVar) + 5 < rem)
    (hmj : rem < mj) (hq8 : mj < q8) (hr8 : q8 < r8) (_hmj' : r8 < mj')
    (hremLt : V0ExtProof Γ (.lt (.var rem) (walkQ spec) :: Δ))
    (hmjLt : V0ExtProof Γ (.lt (.var mj) (walkM spec) :: Δ))
    (hq8Lt : V0ExtProof Γ (.lt (.var q8) (walkQ spec) :: Δ))
    (hr8Lt : V0ExtProof Γ (.lt (.var r8) (numConst 8) :: Δ))
    (hmj'Lt : V0ExtProof Γ (.lt (.var mj') (walkM spec) :: Δ))
    (huEq : V0ExtProof Γ (.eq uT (.add (.mul (.var rem) (walkM spec)) (.var mj)) :: Δ))
    (hlt1 : V0ExtProof Γ (.lt .one (.var rem) :: Δ))
    (hremEq : V0ExtProof Γ (.eq (.var rem) (.add (.mul (.var q8) (numConst 8)) (.var r8)) :: Δ))
    (hTap : V0ExtProof Γ (bfvTapDestForm spec (.var mj) (.var r8) (.var mj') :: Δ))
    (hvEq : V0ExtProof Γ (.eq vT (.add (.mul (.var q8) (walkM spec)) (.var mj')) :: Δ)) :
    V0ExtProof Γ (walkStepBody spec uT vT :: Δ) := by
  have hT := walkTerms_maxVar_le spec
  let base := max (bfvBMax spec) (max uT.maxVar vT.maxVar)
  let remV := base + 1; let mjV := base + 2; let q8V := base + 3; let r8V := base + 4; let mj'V := base + 5
  have hb : bfvBMax spec ≤ base ∧ uT.maxVar ≤ base ∧ vT.maxVar ≤ base := by
    dsimp only [base]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  dsimp only [walkStepBody]
  refine v0BExWit remV (walkQ spec) (.var rem)
    (.bEx mjV (walkM spec) (walkStepOuterAt spec uT vT remV mjV q8V r8V mj'V))
    (.bEx mjV (walkM spec) (walkStepOuterAt spec uT vT rem mjV q8V r8V mj'V))
    ⟨fun ρ L _ => evalSub_upd_fresh remV (t := walkM spec) (by dsimp only [remV]; omega) (.var rem) ρ L,
     fun smj => walkStepOuterAt_shape spec
      (by dsimp only [q8V]; omega) (by dsimp only [q8V, r8V]; omega) (by dsimp only [r8V, mj'V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V, r8V]; omega) (by dsimp only [r8V, mj'V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V]; omega)
      (Or.inl (by dsimp only [remV, q8V]; omega)) (Or.inl (by dsimp only [mjV, q8V]; omega))
      (Or.inr (by dsimp only [mj'V]; omega)) (Or.inl (by dsimp only [mjV, q8V]; omega))
      (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega),
        updateEnv_ne _ _ (by dsimp only [remV]; omega),
        updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (fun ρ L => evalSub_congr_maxVar _ _ ρ L uT fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega),
            updateEnv_ne _ _ (by dsimp only [remV]; omega),
            updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (fun ρ L => evalSub_congr_maxVar _ _ ρ L vT fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega),
            updateEnv_ne _ _ (by dsimp only [remV]; omega),
            updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (by rw [updateEnv_ne _ _ (by dsimp only [mjV, remV]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (by rw [updateEnv_same, updateEnv_same])⟩
    hremLt ?_
  refine v0BExWit mjV (walkM spec) (.var mj)
    (walkStepOuterAt spec uT vT rem mjV q8V r8V mj'V)
    (walkStepOuterAt spec uT vT rem mj q8V r8V mj'V)
    (walkStepOuterAt_shape spec
      (by dsimp only [q8V]; omega) (by dsimp only [q8V, r8V]; omega) (by dsimp only [r8V, mj'V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V, r8V]; omega) (by dsimp only [r8V, mj'V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V]; omega)
      (by dsimp only [q8V]; omega) (by dsimp only [q8V]; omega)
      (Or.inr (by dsimp only [mj'V]; omega)) (Or.inl (by dsimp only [mjV, q8V]; omega))
      (Or.inr (by dsimp only [mj'V]; omega)) (Or.inr (by dsimp only [mj'V]; omega))
      (fun y hy => updateEnv_ne _ _ (by dsimp only [mjV]; omega))
      (fun ρ L => evalSub_upd_fresh mjV (t := uT) (by dsimp only [mjV]; omega) (.var mj) ρ L)
      (fun ρ L => evalSub_upd_fresh mjV (t := vT) (by dsimp only [mjV]; omega) (.var mj) ρ L)
      (updateEnv_ne _ _ (by dsimp only [mjV]; omega))
      (updateEnv_same _ _ _))
    hmjLt (.andR _ _ huEq (.orR₂ _ _ (.andR _ _ hlt1 ?_)))
  -- Inner 3 existential witnesses `q8V, r8V, mj'V`
  let innerAt (a b c : Nat) : SigmaB0Form :=
    .and (.eq (.var rem) (.add (.mul (.var a) (numConst 8)) (.var b)))
      (.and (bfvTapDestForm spec (.var mj) (.var b) (.var c))
            (.eq vT (.add (.mul (.var a) (walkM spec)) (.var c))))
  have innerShape : ∀ (g₁ g₂ : Nat → NumTerm) (a₁ b₁ c₁ a₂ b₂ c₂ : Nat),
      (∀ y ≤ bfvBMax spec, g₁ y = g₂ y) →
      (∀ ρ L, evalSub g₁ ρ L vT = evalSub g₂ ρ L vT) →
      g₁ rem = g₂ rem → g₁ mj = g₂ mj →
      g₁ a₁ = g₂ a₂ → g₁ b₁ = g₂ b₂ → g₁ c₁ = g₂ c₂ →
      SameArithShapeEnv [] g₁ g₂ (innerAt a₁ b₁ c₁) (innerAt a₂ b₂ c₂) :=
    fun g₁ g₂ a₁ b₁ c₁ a₂ b₂ c₂ hSp hvE hre hmjE haE hbE hcE => ⟨fun ρ L _ => by
      have hc1 : evalSub g₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      have hc2 : evalSub g₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      show (g₁ rem).evalLen ρ L = (g₁ a₁).evalLen ρ L * evalSub g₁ ρ L (numConst 8) + (g₁ b₁).evalLen ρ L ↔
        (g₂ rem).evalLen ρ L = (g₂ a₂).evalLen ρ L * evalSub g₂ ρ L (numConst 8) + (g₂ b₂).evalLen ρ L
      rw [hc1, hc2, hre, haE, hbE],
     ⟨sameArithShapeEnv_bfvTapDest (s₁ := g₁) (s₂ := g₂) spec
        (fun y hy _ _ _ => by rw [hSp y hy])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hmjE])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hbE])
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hcE]),
      fun ρ L _ => by
        have hM1 : evalSub g₁ ρ L (walkM spec) = evalSub g₂ ρ L (walkM spec) :=
          evalSub_congr_maxVar g₁ g₂ ρ L (walkM spec) fun y hy => by rw [hSp y (by omega)]
        show evalSub g₁ ρ L vT = (g₁ a₁).evalLen ρ L * evalSub g₁ ρ L (walkM spec) + (g₁ c₁).evalLen ρ L ↔
          evalSub g₂ ρ L vT = (g₂ a₂).evalLen ρ L * evalSub g₂ ρ L (walkM spec) + (g₂ c₂).evalLen ρ L
        rw [hvE ρ L, hM1, haE, hcE]⟩⟩
  refine v0BExWit q8V (walkQ spec) (.var q8)
    (.bEx r8V (numConst 8) (.bEx mj'V (walkM spec) (innerAt q8V r8V mj'V)))
    (.bEx r8V (numConst 8) (.bEx mj'V (walkM spec) (innerAt q8 r8V mj'V)))
    ⟨fun ρ L _ => by
        have h1 : evalSub (updateEnv NumTerm.var q8V (.var q8)) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        exact h1.trans (evalLen_numConst 8 ρ L).symm,
     fun sr8 => ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L (walkM spec) fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [r8V]; omega),
              updateEnv_ne _ _ (by dsimp only [q8V]; omega),
              updateEnv_ne _ _ (by dsimp only [r8V]; omega)],
        fun smjp => innerShape _ _ q8V r8V mj'V q8 r8V mj'V
          (fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                updateEnv_ne _ _ (by dsimp only [r8V]; omega),
                updateEnv_ne _ _ (by dsimp only [q8V]; omega),
                updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                updateEnv_ne _ _ (by dsimp only [r8V]; omega)])
          (fun ρ L => evalSub_congr_maxVar _ _ ρ L vT fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                updateEnv_ne _ _ (by dsimp only [r8V]; omega),
                updateEnv_ne _ _ (by dsimp only [q8V]; omega),
                updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                updateEnv_ne _ _ (by dsimp only [r8V]; omega)])
          (by rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                  updateEnv_ne _ _ (by dsimp only [r8V]; omega),
                  updateEnv_ne _ _ (by dsimp only [q8V]; omega),
                  updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                  updateEnv_ne _ _ (by dsimp only [r8V]; omega)])
          (by rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                  updateEnv_ne _ _ (by dsimp only [r8V]; omega),
                  updateEnv_ne _ _ (by dsimp only [q8V]; omega),
                  updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                  updateEnv_ne _ _ (by dsimp only [r8V]; omega)])
          (by rw [updateEnv_ne _ _ (by dsimp only [mj'V, q8V]; omega),
                  updateEnv_ne _ _ (by dsimp only [r8V, q8V]; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
                  updateEnv_ne _ _ (by dsimp only [r8V]; omega)])
          (by rw [updateEnv_ne _ _ (by dsimp only [mj'V, r8V]; omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp only [mj'V, r8V]; omega), updateEnv_same])
          (by rw [updateEnv_same, updateEnv_same])⟩⟩
    hq8Lt ?_
  refine v0BExWit r8V (numConst 8) (.var r8)
    (.bEx mj'V (walkM spec) (innerAt q8 r8V mj'V))
    (.bEx mj'V (walkM spec) (innerAt q8 r8 mj'V))
    ⟨fun ρ L _ => evalSub_upd_fresh r8V (t := walkM spec) (by dsimp only [r8V]; omega) (.var r8) ρ L,
     fun smjp => innerShape _ _ q8 r8V mj'V q8 r8 mj'V
      (fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
            updateEnv_ne _ _ (by dsimp only [r8V]; omega),
            updateEnv_ne _ _ (by dsimp only [mj'V]; omega)])
      (fun ρ L => evalSub_congr_maxVar _ _ ρ L vT fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
            updateEnv_ne _ _ (by dsimp only [r8V]; omega),
            updateEnv_ne _ _ (by dsimp only [mj'V]; omega)])
      (by rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
              updateEnv_ne _ _ (by dsimp only [r8V]; omega),
              updateEnv_ne _ _ (by dsimp only [mj'V]; omega)])
      (by rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
              updateEnv_ne _ _ (by dsimp only [r8V]; omega),
              updateEnv_ne _ _ (by dsimp only [mj'V]; omega)])
      (by rw [updateEnv_ne _ _ (by dsimp only [mj'V]; omega),
              updateEnv_ne _ _ (by dsimp only [r8V]; omega),
              updateEnv_ne _ _ (by dsimp only [mj'V]; omega)])
      (by rw [updateEnv_ne _ _ (by dsimp only [mj'V, r8V]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [mj'V]; omega)])
      (by rw [updateEnv_same, updateEnv_same])⟩
    hr8Lt ?_
  exact v0BExWit mj'V (walkM spec) (.var mj')
    (innerAt q8 r8 mj'V) (innerAt q8 r8 mj')
    (innerShape _ _ q8 r8 mj'V q8 r8 mj'
      (fun y hy => updateEnv_ne _ _ (by dsimp only [mj'V]; omega))
      (fun ρ L => evalSub_upd_fresh mj'V (t := vT) (by dsimp only [mj'V]; omega) (.var mj') ρ L)
      (updateEnv_ne _ _ (by dsimp only [mj'V]; omega))
      (updateEnv_ne _ _ (by dsimp only [mj'V]; omega))
      (updateEnv_ne _ _ (by dsimp only [mj'V]; omega))
      (updateEnv_ne _ _ (by dsimp only [mj'V]; omega))
      (updateEnv_same _ _ _))
    hmj'Lt (.andR _ _ hremEq (.andR _ _ hTap hvEq))

private def v0_walkStepBody_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (uT vT : NumTerm) (bound : Nat)
    (hLoop : ∀ rem mj : Nat,
      max bound (max (bfvBMax spec) (max uT.maxVar vT.maxVar) + 6) < rem → rem < mj →
      V0ExtProof (.lt (.var rem) (walkQ spec) :: .lt (.var mj) (walkM spec) ::
        .eq uT (.add (.mul (.var rem) (walkM spec)) (.var mj)) ::
        .le (.var rem) .one :: .eq vT uT :: Γ) Δ)
    (hDiv8 : ∀ rem mj q8 r8 mj' : Nat,
      max bound (max (bfvBMax spec) (max uT.maxVar vT.maxVar) + 6) < rem →
      rem < mj → mj < q8 → q8 < r8 → r8 < mj' →
      V0ExtProof (.lt (.var rem) (walkQ spec) :: .lt (.var mj) (walkM spec) ::
        .lt (.var q8) (walkQ spec) :: .lt (.var r8) (numConst 8) :: .lt (.var mj') (walkM spec) ::
        .eq uT (.add (.mul (.var rem) (walkM spec)) (.var mj)) ::
        .lt .one (.var rem) ::
        .eq (.var rem) (.add (.mul (.var q8) (numConst 8)) (.var r8)) ::
        bfvTapDestForm spec (.var mj) (.var r8) (.var mj') ::
        .eq vT (.add (.mul (.var q8) (walkM spec)) (.var mj')) :: Γ) Δ) :
    V0ExtProof (walkStepBody spec uT vT :: Γ) Δ := by
  have hT := walkTerms_maxVar_le spec
  let base := max (bfvBMax spec) (max uT.maxVar vT.maxVar)
  let remV := base + 1; let mjV := base + 2; let q8V := base + 3; let r8V := base + 4; let mj'V := base + 5
  let b0 := max bound (base + 6)
  have hb : bfvBMax spec ≤ base ∧ uT.maxVar ≤ base ∧ vT.maxVar ≤ base := by
    dsimp only [base]
    exact ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  dsimp only [walkStepBody]
  refine v0BExElimBnd remV (walkQ spec) _ b0
    (fun rem => .bEx mjV (walkM spec) (walkStepOuterAt spec uT vT rem mjV q8V r8V mj'V))
    (fun rem hrem => ⟨fun ρ L _ => evalSub_upd_fresh remV (t := walkM spec)
        (by omega) (.var rem) ρ L,
      fun smj => walkStepOuterAt_shape spec
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inr (by dsimp only [b0] at hrem; omega)) (Or.inl (by omega))
        (fun y hy => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L uT fun y hy => by
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
        (fun ρ L => evalSub_congr_maxVar _ _ ρ L vT fun y hy => by
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
        (by rw [updateEnv_ne _ _ (by omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega)])
        (by rw [updateEnv_same, updateEnv_same])⟩)
    fun rem hrem => v0SwapL _ _ ?_
  refine v0BExElimBnd mjV (walkM spec) _ rem
    (fun mj => walkStepOuterAt spec uT vT rem mj q8V r8V mj'V)
    (fun mj _hmj => walkStepOuterAt_shape spec
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by dsimp only [b0] at hrem; omega)) (Or.inl (by omega))
      (Or.inr (by dsimp only [b0] at hrem; omega)) (Or.inr (by dsimp only [b0] at hrem; omega))
      (fun y hy => updateEnv_ne _ _ (by omega))
      (fun ρ L => evalSub_upd_fresh mjV (t := uT) (by omega) (.var mj) ρ L)
      (fun ρ L => evalSub_upd_fresh mjV (t := vT) (by omega) (.var mj) ρ L)
      (updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega))
      (updateEnv_same _ _ _))
    fun mj hmj => v0SwapL _ _ ?_
  dsimp only [walkStepOuterAt]
  refine v0AndL _ _ (v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0SwapL _ _ ?_))))
  · exact v0WL (hLoop rem mj hrem hmj) (by v0m)
  · let innerAt (a b c : Nat) : SigmaB0Form :=
      .and (.eq (.var rem) (.add (.mul (.var a) (numConst 8)) (.var b)))
        (.and (bfvTapDestForm spec (.var mj) (.var b) (.var c))
              (.eq vT (.add (.mul (.var a) (walkM spec)) (.var c))))
    have innerShape : ∀ (g₁ g₂ : Nat → NumTerm) (a₁ b₁ c₁ a₂ b₂ c₂ : Nat),
        (∀ y ≤ bfvBMax spec, g₁ y = g₂ y) →
        (∀ ρ L, evalSub g₁ ρ L vT = evalSub g₂ ρ L vT) →
        g₁ rem = g₂ rem → g₁ mj = g₂ mj →
        g₁ a₁ = g₂ a₂ → g₁ b₁ = g₂ b₂ → g₁ c₁ = g₂ c₂ →
        SameArithShapeEnv [] g₁ g₂ (innerAt a₁ b₁ c₁) (innerAt a₂ b₂ c₂) :=
      fun g₁ g₂ a₁ b₁ c₁ a₂ b₂ c₂ hSp hvE hre hmjE haE hbE hcE => ⟨fun ρ L _ => by
        have hc1 : evalSub g₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        have hc2 : evalSub g₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        show (g₁ rem).evalLen ρ L = (g₁ a₁).evalLen ρ L * evalSub g₁ ρ L (numConst 8) + (g₁ b₁).evalLen ρ L ↔
          (g₂ rem).evalLen ρ L = (g₂ a₂).evalLen ρ L * evalSub g₂ ρ L (numConst 8) + (g₂ b₂).evalLen ρ L
        rw [hc1, hc2, hre, haE, hbE],
       ⟨sameArithShapeEnv_bfvTapDest (s₁ := g₁) (s₂ := g₂) spec
          (fun y hy _ _ _ => by rw [hSp y hy])
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hmjE])
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hbE])
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hcE]),
        fun ρ L _ => by
          have hM1 : evalSub g₁ ρ L (walkM spec) = evalSub g₂ ρ L (walkM spec) :=
            evalSub_congr_maxVar g₁ g₂ ρ L (walkM spec) fun y hy => by rw [hSp y (by omega)]
          show evalSub g₁ ρ L vT = (g₁ a₁).evalLen ρ L * evalSub g₁ ρ L (walkM spec) + (g₁ c₁).evalLen ρ L ↔
            evalSub g₂ ρ L vT = (g₂ a₂).evalLen ρ L * evalSub g₂ ρ L (walkM spec) + (g₂ c₂).evalLen ρ L
          rw [hvE ρ L, hM1, haE, hcE]⟩⟩
    refine v0BExElimBnd q8V (walkQ spec) _ mj
      (fun q8 => .bEx r8V (numConst 8) (.bEx mj'V (walkM spec) (innerAt q8 r8V mj'V)))
      (fun q8 _hq8 => ⟨fun ρ L _ => by
          have h1 : evalSub (updateEnv NumTerm.var q8V (.var q8)) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          exact h1.trans (evalLen_numConst 8 ρ L).symm,
        fun sr8 => ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L (walkM spec) fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)],
          fun smjp => innerShape _ _ q8V r8V mj'V q8 r8V mj'V
            (fun y hy => by
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by omega)])
            (fun ρ L => evalSub_congr_maxVar _ _ ρ L vT fun y hy => by
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by omega)])
            (by rw [updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega)])
            (by rw [updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega)])
            (by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same,
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                    updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega)])
            (by rw [updateEnv_ne _ _ (by omega), updateEnv_same,
                    updateEnv_ne _ _ (by omega), updateEnv_same])
            (by rw [updateEnv_same, updateEnv_same])⟩⟩)
      fun q8 hq8 => v0SwapL _ _ ?_
    refine v0BExElimBnd r8V (numConst 8) _ q8
      (fun r8 => .bEx mj'V (walkM spec) (innerAt q8 r8 mj'V))
      (fun r8 _hr8 => ⟨fun ρ L _ => evalSub_upd_fresh r8V (t := walkM spec) (by omega) (.var r8) ρ L,
        fun smjp => innerShape _ _ q8 r8V mj'V q8 r8 mj'V
          (fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
          (fun ρ L => evalSub_congr_maxVar _ _ ρ L vT fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
          (by rw [updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                  updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                  updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega)])
          (by rw [updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                  updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                  updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega)])
          (by rw [updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                  updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega),
                  updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega)])
          (by rw [updateEnv_ne _ _ (by omega), updateEnv_same,
                  updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega)])
          (by rw [updateEnv_same, updateEnv_same])⟩)
      fun r8 hr8 => v0SwapL _ _ ?_
    refine v0BExElimBnd mj'V (walkM spec) _ r8
      (fun mj' => innerAt q8 r8 mj')
      (fun mj' _hmj' => innerShape _ _ q8 r8 mj'V q8 r8 mj'
        (fun y hy => updateEnv_ne _ _ (by omega))
        (fun ρ L => evalSub_upd_fresh mj'V (t := vT) (by omega) (.var mj') ρ L)
        (updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega))
        (updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega))
        (updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega))
        (updateEnv_ne _ _ (by dsimp only [b0] at hrem; omega))
        (updateEnv_same _ _ _))
      fun mj' hmj' => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
        (v0WL (hDiv8 rem mj q8 r8 mj' hrem hmj hq8 hr8 hmj') (by v0m)))))

private def v0_arith_eq_lt (x : Nat) (y Z₁ Z₂ : NumTerm) (hZ : Z₁ = Z₂ := by rfl) :
    V0ExtProof [.eq (.var x) y, .lt y Z₁] [.lt (.var x) Z₂] :=
  v0Arith2 (.eq (.var x) y) (.lt y Z₁) (.lt (.var x) Z₂) rfl rfl rfl
    (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, ← hZ]; exact h2)
    v0InHead (v0InTail v0InHead) v0InHead

private def v0_tapDest_transfer (spec : BFVSpec) (a₁ b₁ c₁ a₂ b₂ c₂ : NumTerm) :
    V0ExtProof [.eq a₂ a₁, .eq b₂ b₁, .eq c₂ c₁, bfvTapDestForm spec a₁ b₁ c₁]
      [bfvTapDestForm spec a₂ b₂ c₂] :=
  let A : List SigmaB0Form := [.eq a₂ a₁, .eq b₂ b₁, .eq c₂ c₁]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rfl
      · rcases List.mem_singleton.mp h3 with rfl; rfl
  (v0ShapeEqCond A hA _ _
    (sameArithShapeEnv_bfvTapDest spec
      (fun _ _ _ _ _ => rfl)
      (fun _ _ hsat => (of_decide_eq_true (hsat (.eq a₂ a₁) (.head _))).symm)
      (fun _ _ hsat => (of_decide_eq_true (hsat (.eq b₂ b₁) (.tail _ (.head _)))).symm)
      (fun _ _ hsat => (of_decide_eq_true (hsat (.eq c₂ c₁) (.tail _ (.tail _ (.head _))))).symm))).1

/-- Totality of `(walkJobSpec spec).step` in `V⁰`. -/
def v0_walkStep_tot (spec : BFVSpec) (k u : Nat)
    (hk : (walkJobSpec spec).maxNumVar < k) (hu : (walkJobSpec spec).maxNumVar < u) :
    let job := walkJobSpec spec
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
      [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))] := by
  let job := walkJobSpec spec
  have hT := walkTerms_maxVar_le spec
  have hb3 := bfvBMax_add3_le_walkJobMax spec
  have hvv : job.vVar = bfvBMax spec + 3 := rfl
  have witV : ∀ {Γ : List SigmaB0Form} (v : Nat),
      V0ExtProof Γ [.lt (.var v) job.vTerm] →
      V0ExtProof Γ [walkStepBody spec (.var u) (.var v)] →
      V0ExtProof Γ [.bEx job.vVar job.vTerm
        ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))] :=
    fun v hvLt hvBody =>
      v0BExWit job.vVar job.vTerm (.var v)
        ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
        (walkStepBody spec (.var u) (.var v))
        (sameArithShapeEnv_trans (walkStep_subKU_shape spec k u hk hu (.var v))
          (sameArithShapeEnv_walkStep spec
            (fun y hy _ _ _ => by
              rw [updateEnv_ne _ _ (Nat.ne_of_lt (hvv ▸
                Nat.lt_of_le_of_lt hy (Nat.lt_add_of_pos_right (by decide : 0 < 3))))])
            (fun _ _ _ => by
              show (updateEnv NumTerm.var job.vVar (.var v) u).evalLen _ _ = _
              rw [updateEnv_ne _ _ (Nat.ne_of_lt (hvv ▸ Nat.lt_of_le_of_lt hb3 hu)).symm]; rfl)
            (fun _ _ _ => by
              show (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen _ _ = _
              rw [updateEnv_same]; rfl)))
        hvLt hvBody
  let rem0 := max (NumTerm.var u).maxVar (max (walkQ spec).maxVar (walkM spec).maxVar) + 1
  let mj0 := rem0 + 1
  have hrem0_u : u < rem0 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hrem0_M : (walkM spec).maxVar < rem0 :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hmj0_M : (walkM spec).maxVar < mj0 := Nat.lt_succ_of_lt hrem0_M
  refine v0CutW (.bEx rem0 (walkQ spec) (.bEx mj0 (walkM spec)
      (.eq (.var u) (.add (.mul (.var rem0) (walkM spec)) (.var mj0)))))
    (v0_pair_decode (.var u) (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0BExElimBnd rem0 (walkQ spec) _ (max (max k u + 8) mj0 + 1)
    (fun rem => .bEx mj0 (walkM spec) (.eq (.var u) (.add (.mul (.var rem) (walkM spec)) (.var mj0))))
    (fun rem hrem => ⟨fun ρ L _ => evalSub_upd_fresh rem0 (t := walkM spec) hrem0_M (.var rem) ρ L,
      fun smj ρ L _ => by
        have hM := evalSub_congr_maxVar
          (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mj0 smj)
          (updateEnv NumTerm.var mj0 smj) ρ L (walkM spec) fun y hy => by
            have hy1 : y < rem0 := Nat.lt_of_le_of_lt hy hrem0_M
            have hy2 : y < mj0 := Nat.lt_succ_of_lt hy1
            rw [updateEnv_ne _ _ (Nat.ne_of_lt hy2), updateEnv_ne _ _ (Nat.ne_of_lt hy1),
                updateEnv_ne _ _ (Nat.ne_of_lt hy2)]
        have hur : u ≠ rem0 := Nat.ne_of_lt hrem0_u
        have hum : u ≠ mj0 := Nat.ne_of_lt (Nat.lt_succ_of_lt hrem0_u)
        have hmj0_lt_rem : mj0 < rem :=
          Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _)) hrem
        have hrem0_lt_rem : rem0 < rem := Nat.lt_trans (Nat.lt_succ_self _) hmj0_lt_rem
        show (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mj0 smj u).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mj0 smj rem0).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mj0 smj) ρ L (walkM spec) +
              (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mj0 smj mj0).evalLen ρ L ↔
          (updateEnv NumTerm.var mj0 smj u).evalLen ρ L =
            (updateEnv NumTerm.var mj0 smj rem).evalLen ρ L *
              evalSub (updateEnv NumTerm.var mj0 smj) ρ L (walkM spec) +
              (updateEnv NumTerm.var mj0 smj mj0).evalLen ρ L
        rw [hM, updateEnv_ne _ _ hum, updateEnv_ne _ _ hur,
            updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self rem0)), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ hum, updateEnv_ne _ _ (Nat.ne_of_lt hmj0_lt_rem).symm, updateEnv_same]⟩)
    fun rem hrem => v0SwapL _ _ ?_
  have hrem_J : job.maxNumVar < rem := Nat.lt_trans hu
    (Nat.lt_of_le_of_lt (Nat.le_max_right k u) (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ 8)
      (Nat.lt_succ_of_le (Nat.le_max_left _ _))) hrem))
  refine v0BExElimBnd mj0 (walkM spec) _ (rem + 1)
    (fun mj => .eq (.var u) (.add (.mul (.var rem) (walkM spec)) (.var mj)))
    (fun mj hmj ρ L _ => by
      have hM := evalSub_upd_fresh mj0 (t := walkM spec) hmj0_M (.var mj) ρ L
      have hmj0_lt_rem : mj0 < rem :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _)) hrem
      show (updateEnv NumTerm.var mj0 (.var mj) u).evalLen ρ L =
          (updateEnv NumTerm.var mj0 (.var mj) rem).evalLen ρ L *
            evalSub (updateEnv NumTerm.var mj0 (.var mj)) ρ L (walkM spec) +
            (updateEnv NumTerm.var mj0 (.var mj) mj0).evalLen ρ L ↔ _
      rw [hM, updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hrem0_u)),
          updateEnv_ne _ _ (Nat.ne_of_lt hmj0_lt_rem).symm,
          updateEnv_same]; rfl)
    fun mj hmj => ?_
  have hmj_J : job.maxNumVar < mj := Nat.lt_trans hrem_J (Nat.lt_trans (Nat.lt_succ_self _) hmj)
  have hb_u : bfvBMax spec < u :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hb3) hu
  have hu8_rem : u + 8 < rem := Nat.lt_trans (Nat.lt_succ_of_le
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right k u) 8) (Nat.le_max_left _ mj0))) hrem
  have hu_rem : u < rem := Nat.lt_of_le_of_lt (Nat.le_add_right u 8) hu8_rem
  have hu5_rem : u + 5 < rem := Nat.lt_trans (Nat.add_lt_add_left (by decide : 5 < 8) u) hu8_rem
  have hrem_mj : rem < mj := Nat.lt_trans (Nat.lt_succ_self _) hmj
  refine v0ArithOr (.le (.var rem) .one) (.lt .one (.var rem)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.lt_or_ge 1 (ρ rem)).symm.imp decide_eq_true decide_eq_true) ?_ ?_
  · -- Self-loop (`rem ≤ 1`): witness `v := u`
    exact witV u
      (v0W (.ax (.lt (.var u) job.vTerm)) (by v0m) (by v0m))
      (v0_walkStepBody_selfLoop spec (.var u) (.var u) rem mj
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.max_le.mpr
          ⟨Nat.le_of_lt hb_u, Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩⟩) 5) hu5_rem)
        hrem_mj
        (v0W (.ax (.lt (.var rem) (walkQ spec))) (by v0m) (by v0m))
        (v0W (.ax (.lt (.var mj) (walkM spec))) (by v0m) (by v0m))
        (v0W (.ax (.eq (.var u) (.add (.mul (.var rem) (walkM spec)) (.var mj)))) (by v0m) (by v0m))
        (v0W (.ax (.le (.var rem) .one)) (by v0m) (by v0m))
        (v0WL (v0ArithTrue (.eq (.var u) (.var u)) rfl fun _ _ => by simp [satArithAtom])
          (fun _ h => nomatch h)))
  · -- Active step (`1 < rem`): decode `rem = q8 * 8 + r8` and query `bfvTapDest_tot`
    refine v0Cut1 (.lt (.var rem) (.mul (.var rem) (numConst 8)))
      (v0Arith1 (.lt .one (.var rem)) (.lt (.var rem) (.mul (.var rem) (numConst 8)))
        rfl rfl fun ρ L h => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢
          rw [evalLen_numConst]; omega) ?_
    let q80 := max (NumTerm.var rem).maxVar (max (NumTerm.var rem).maxVar (numConst 8).maxVar) + 1
    let r80 := q80 + 1
    refine v0CutW (.bEx q80 (.var rem) (.bEx r80 (numConst 8)
        (.eq (.var rem) (.add (.mul (.var q80) (numConst 8)) (.var r80)))))
      (v0_pair_decode (.var rem) (.var rem) (numConst 8)) (by v0m) ?_
    refine v0BExElimBnd q80 (.var rem) _ (max mj r80 + 1)
      (fun q8 => .bEx r80 (numConst 8) (.eq (.var rem) (.add (.mul (.var q8) (numConst 8)) (.var r80))))
      (fun q8 _ => ⟨fun ρ L _ => by
          have h1 : evalSub (updateEnv NumTerm.var q80 (.var q8)) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          exact h1.trans (evalLen_numConst 8 ρ L).symm,
        fun sr8 ρ L _ => by
          have hc1 : evalSub (updateEnv (updateEnv NumTerm.var q80 (.var q8)) r80 sr8) ρ L (numConst 8) = 8 :=
            evalLen_numConst 8 _ L
          have hc2 : evalSub (updateEnv NumTerm.var r80 sr8) ρ L (numConst 8) = 8 :=
            evalLen_numConst 8 _ L
          show (updateEnv (updateEnv NumTerm.var q80 (.var q8)) r80 sr8 rem).evalLen ρ L =
              (updateEnv (updateEnv NumTerm.var q80 (.var q8)) r80 sr8 q80).evalLen ρ L *
                evalSub (updateEnv (updateEnv NumTerm.var q80 (.var q8)) r80 sr8) ρ L (numConst 8) +
                (updateEnv (updateEnv NumTerm.var q80 (.var q8)) r80 sr8 r80).evalLen ρ L ↔
            (updateEnv NumTerm.var r80 sr8 rem).evalLen ρ L =
              (updateEnv NumTerm.var r80 sr8 q8).evalLen ρ L *
                evalSub (updateEnv NumTerm.var r80 sr8) ρ L (numConst 8) +
                (updateEnv NumTerm.var r80 sr8 r80).evalLen ρ L
          rw [hc1, hc2, updateEnv_ne _ _ (by dsimp only [r80, q80, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [q80, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [r80]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [r80, q80, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
      fun q8 hq8 => v0SwapL _ _ ?_
    refine v0BExElimBnd r80 (numConst 8) _ (q8 + 1)
      (fun r8 => .eq (.var rem) (.add (.mul (.var q8) (numConst 8)) (.var r8)))
      (fun r8 _ ρ L _ => by
        have hc1 : evalSub (updateEnv NumTerm.var r80 (.var r8)) ρ L (numConst 8) = 8 :=
          evalLen_numConst 8 _ L
        have hc2 : evalSub NumTerm.var ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        show (updateEnv NumTerm.var r80 (.var r8) rem).evalLen ρ L =
            (updateEnv NumTerm.var r80 (.var r8) q8).evalLen ρ L *
              evalSub (updateEnv NumTerm.var r80 (.var r8)) ρ L (numConst 8) +
              (updateEnv NumTerm.var r80 (.var r8) r80).evalLen ρ L ↔
          ρ rem = ρ q8 * evalSub NumTerm.var ρ L (numConst 8) + ρ r8
        rw [hc1, hc2, updateEnv_ne _ _ (by dsimp only [r80, q80, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
      fun r8 hr8 => ?_
    refine v0Cut1 (.lt (.var q8) (walkQ spec))
      (v0Arith2 (.lt (.var q8) (.var rem)) (.lt (.var rem) (walkQ spec))
        (.lt (.var q8) (walkQ spec)) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    let mjp0 := max (max (bfvBMax spec) mj) (NumTerm.var r8).maxVar + 1
    have hB_mp : bfvBMax spec < mjp0 :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hmj_mp : mj < mjp0 :=
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hr8_mp : r8 < mjp0 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
    refine v0CutW (.bEx mjp0 (walkM spec) (bfvTapDestForm spec (.var mj) (.var r8) (.var mjp0)))
      (v0_bfvTapDest_tot spec mj (.var r8)
        (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hb3) hmj_J))
      (by v0m) ?_
    refine v0BExElimBnd mjp0 (walkM spec) _ (r8 + 2)
      (fun mj' => bfvTapDestForm spec (.var mj) (.var r8) (.var mj'))
      (fun mj' hmj' => sameArithShapeEnv_bfvTapDest spec
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hB_mp))])
        (fun _ _ _ => by
          show (updateEnv NumTerm.var mjp0 (.var mj') mj).evalLen _ _ = _
          rw [updateEnv_ne _ _ (Nat.ne_of_lt hmj_mp)]; rfl)
        (fun _ _ _ => by
          show (updateEnv NumTerm.var mjp0 (.var mj') r8).evalLen _ _ = _
          rw [updateEnv_ne _ _ (Nat.ne_of_lt hr8_mp)]; rfl)
        (fun _ _ _ => by
          show (updateEnv NumTerm.var mjp0 (.var mj') mjp0).evalLen _ _ = _
          rw [updateEnv_same]; rfl))
      fun mj' hmj' => ?_
    let vExpr := NumTerm.add (.mul (.var q8) (walkM spec)) (.var mj')
    refine v0LetTerm vExpr (mj' + 1) fun v hv => ?_
    refine v0CutW (.lt vExpr (walkV spec))
      (v0_pair_lt (.var q8) (.var mj') (walkQ spec) (walkM spec)) (by v0m) ?_
    refine v0Cut1 (.lt (.var v) job.vTerm)
      (v0Arith2 (.eq (.var v) vExpr) (.lt vExpr (walkV spec)) (.lt (.var v) job.vTerm)
        rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, job, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    -- Rename `(rem, mj, q8, r8, mj')` above `v + 6` for `v0_walkStepBody_div8`
    refine v0LetTerm (.var rem) (v + 6) fun rem' hrem' => ?_
    refine v0LetTerm (.var mj) rem' fun mj1 hmj1 => ?_
    refine v0LetTerm (.var q8) mj1 fun q8' hq8' => ?_
    refine v0LetTerm (.var r8) q8' fun r8' hr8' => ?_
    refine v0LetTerm (.var mj') r8' fun mj1' hmj1' => ?_
    have hu_v : u < v := Nat.lt_trans hu_rem (Nat.lt_trans hrem_mj (Nat.lt_trans
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_succ_self _)) hq8)
      (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) hr8) (Nat.lt_trans
        (Nat.lt_of_le_of_lt (Nat.le_add_right r8 2) hmj') (Nat.lt_trans (Nat.lt_succ_self _) hv)))))
    have h_div8_rem' :
        max (bfvBMax spec) (max (NumTerm.var u).maxVar (NumTerm.var v).maxVar) + 5 < rem' :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.max_le.mpr
        ⟨Nat.le_of_lt (Nat.lt_trans hb_u hu_v), Nat.max_le.mpr ⟨Nat.le_of_lt hu_v, Nat.le_refl _⟩⟩) 5)
        (Nat.lt_trans (Nat.lt_succ_self (v + 5)) hrem')
    refine v0CutW (bfvTapDestForm spec (.var mj1) (.var r8') (.var mj1'))
      (v0_tapDest_transfer spec (.var mj) (.var r8) (.var mj') (.var mj1) (.var r8') (.var mj1')) (by v0m) ?_
    have hStepB : V0ExtProof
        [.eq (.var rem') (.var rem), .lt (.var rem) (walkQ spec),
         .eq (.var mj1) (.var mj), .lt (.var mj) (walkM spec),
         .eq (.var q8') (.var q8), .lt (.var q8) (walkQ spec),
         .eq (.var r8') (.var r8), .lt (.var r8) (numConst 8),
         .eq (.var mj1') (.var mj'), .lt (.var mj') (walkM spec),
         .eq (.var u) (.add (.mul (.var rem) (walkM spec)) (.var mj)),
         .lt .one (.var rem),
         .eq (.var rem) (.add (.mul (.var q8) (numConst 8)) (.var r8)),
         bfvTapDestForm spec (.var mj1) (.var r8') (.var mj1'),
         .eq (.var v) vExpr]
        [walkStepBody spec (.var u) (.var v)] :=
      v0_walkStepBody_div8 spec (.var u) (.var v) rem' mj1 q8' r8' mj1'
        h_div8_rem' hmj1 hq8' hr8' hmj1'
        (v0WL (v0_arith_eq_lt rem' (.var rem) (walkQ spec) (walkQ spec)) (by v0m))
        (v0WL (v0_arith_eq_lt mj1 (.var mj) (walkM spec) (walkM spec)) (by v0m))
        (v0WL (v0_arith_eq_lt q8' (.var q8) (walkQ spec) (walkQ spec)) (by v0m))
        (v0WL (v0_arith_eq_lt r8' (.var r8) (numConst 8) (numConst 8)) (by v0m))
        (v0WL (v0_arith_eq_lt mj1' (.var mj') (walkM spec) (walkM spec)) (by v0m))
        (v0Arith3 (.eq (.var rem') (.var rem)) (.eq (.var mj1) (.var mj))
          (.eq (.var u) (.add (.mul (.var rem) (walkM spec)) (.var mj)))
          (.eq (.var u) (.add (.mul (.var rem') (walkM spec)) (.var mj1)))
          rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
        (v0Arith2 (.eq (.var rem') (.var rem)) (.lt .one (.var rem))
          (.lt .one (.var rem')) rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (v0Arith4 (.eq (.var rem') (.var rem)) (.eq (.var q8') (.var q8))
          (.eq (.var r8') (.var r8)) (.eq (.var rem) (.add (.mul (.var q8) (numConst 8)) (.var r8)))
          (.eq (.var rem') (.add (.mul (.var q8') (numConst 8)) (.var r8')))
          rfl rfl rfl rfl rfl
          (fun _ _ h1 h2 h3 h4 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
            rw [h1, h2, h3]; exact h4)
          (by v0m) (by v0m) (by v0m) (by v0m) (by v0m))
        (v0W (.ax (bfvTapDestForm spec (.var mj1) (.var r8') (.var mj1'))) (by v0m) (by v0m))
        (v0Arith3 (.eq (.var q8') (.var q8)) (.eq (.var mj1') (.var mj')) (.eq (.var v) vExpr)
          (.eq (.var v) (.add (.mul (.var q8') (walkM spec)) (.var mj1')))
          rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
            dsimp only [satArithAtomP, vExpr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
    refine v0CutW (walkStepBody spec (.var u) (.var v)) hStepB (by v0m) ?_
    exact witV v
      (v0W (.ax (.lt (.var v) job.vTerm)) (by v0m) (by v0m))
      (v0W (.ax (walkStepBody spec (.var u) (.var v))) (by v0m) (by v0m))

/-- Bidirectional `V⁰` bridge between `(walkJobSpec spec).stepAt k u v` and
`walkStepBody spec (.var u) (.var v)`. -/
def v0_walkStepAt_bridge (spec : BFVSpec) (k u v : Nat)
    (hk : (walkJobSpec spec).maxNumVar < k) (hu : (walkJobSpec spec).maxNumVar < u)
    (_hv : (walkJobSpec spec).maxNumVar < v) :
    V0ExtProof [(walkJobSpec spec).stepAt k u v] [walkStepBody spec (.var u) (.var v)] ×
    V0ExtProof [walkStepBody spec (.var u) (.var v)] [(walkJobSpec spec).stepAt k u v] :=
  v0SubstShape (walkJobSpec spec).vVar (.var v)
    (((walkJobSpec spec).step.substNum (walkJobSpec spec).kVar (.var k)).substNum
      (walkJobSpec spec).uVar (.var u))
    (walkStepBody spec (.var u) (.var v))
    (sameArithShapeEnv_trans (walkStep_subKU_shape spec k u hk hu (.var v))
      (sameArithShapeEnv_walkStep spec
        (fun y hy _ _ _ => by
          have := bfvBMax_add3_le_walkJobMax spec
          show (updateEnv NumTerm.var (bfvBMax spec + 3) (.var v) y).evalLen _ _ = _
          rw [updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by
          have := bfvBMax_add3_le_walkJobMax spec
          show (updateEnv NumTerm.var (bfvBMax spec + 3) (.var v) u).evalLen _ _ = _
          rw [updateEnv_ne _ _ (by omega)]; rfl)
        (fun _ _ _ => by
          show (updateEnv NumTerm.var (bfvBMax spec + 3) (.var v) (bfvBMax spec + 3)).evalLen _ _ = _
          rw [updateEnv_same]; rfl)))

/-- Functionality of `(walkJobSpec spec).step` in `V⁰`. -/
def v0_walkStep_fun (spec : BFVSpec) (k u v₁ v₂ : Nat)
    (hk : (walkJobSpec spec).maxNumVar < k) (hu : (walkJobSpec spec).maxNumVar < u)
    (hv1 : (walkJobSpec spec).maxNumVar < v₁) (hv2 : (walkJobSpec spec).maxNumVar < v₂) :
    V0ExtProof [.lt (.var k) (walkJobSpec spec).kTerm, .lt (.var u) (walkJobSpec spec).vTerm,
      .lt (.var v₁) (walkJobSpec spec).vTerm, .lt (.var v₂) (walkJobSpec spec).vTerm,
      (walkJobSpec spec).stepAt k u v₁, (walkJobSpec spec).stepAt k u v₂]
      [.eq (.var v₁) (.var v₂)] := by
  refine v0WL (Γ := [(walkJobSpec spec).stepAt k u v₁, (walkJobSpec spec).stepAt k u v₂]) ?_
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) v0MemNil))
  refine v0Cut1 (walkStepBody spec (.var u) (.var v₁))
    (v0WL (v0_walkStepAt_bridge spec k u v₁ hk hu hv1).1
      (v0MemCons (.head _) v0MemNil)) ?_
  refine v0WL (Γ := [(walkJobSpec spec).stepAt k u v₂, walkStepBody spec (.var u) (.var v₁)]) ?_
    (v0MemCons (.tail _ (.tail _ (.head _))) (v0MemCons (.head _) v0MemNil))
  refine v0Cut1 (walkStepBody spec (.var u) (.var v₂))
    (v0WL (v0_walkStepAt_bridge spec k u v₂ hk hu hv2).1
      (v0MemCons (.head _) v0MemNil)) ?_
  refine v0WL (Γ := [walkStepBody spec (.var u) (.var v₁), walkStepBody spec (.var u) (.var v₂)])
    ?_ (v0MemCons (.tail _ (.tail _ (.head _))) (v0MemCons (.head _) v0MemNil))
  let bnd0 := max u (max v₁ v₂) + 1
  refine v0_walkStepBody_elim spec (.var u) (.var v₁) bnd0
    (fun rem₁ mj₁ hrem₁ hmj₁ => ?_)
    (fun rem₁ mj₁ q8₁ r8₁ mjp₁ hrem₁ hmj₁ hq8₁ hr8₁ hmjp₁ => ?_)
  · -- `v₁` is self-loop (`rem₁ ≤ 1`)
    refine v0WL (Γ := [walkStepBody spec (.var u) (.var v₂),
        .lt (.var mj₁) (walkM spec),
        .eq (.var u) (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁)),
        .le (.var rem₁) .one, .eq (.var v₁) (.var u)]) ?_ (by v0m)
    refine v0_walkStepBody_elim spec (.var u) (.var v₂) (mj₁ + 1)
      (fun _rem₂ _mj₂ _ _ => v0Arith2 (.eq (.var v₁) (.var u)) (.eq (.var v₂) (.var u))
        (.eq (.var v₁) (.var v₂)) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (fun rem₂ mj₂ _q8₂ _r8₂ _mjp₂ _ _ _ _ _ => ?_)
    refine v0Cut1 (.eq (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁))
        (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂)))
      (v0Arith2 (.eq (.var u) (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁)))
        (.eq (.var u) (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂)))
        (.eq (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁))
          (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂))) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
    refine v0CutW (.and (.eq (.var rem₁) (.var rem₂)) (.eq (.var mj₁) (.var mj₂)))
      (v0_divMod_unique (.var rem₁) (.var mj₁) (.var rem₂) (.var mj₂) (walkM spec)) (by v0m) ?_
    refine v0AndL _ _ ?_
    exact v0ArithBot3 (.le (.var rem₁) .one) (.lt .one (.var rem₂)) (.eq (.var rem₁) (.var rem₂))
      rfl rfl rfl (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
      (by v0m) (by v0m) (by v0m)
  · -- `v₁` is active step (`1 < rem₁`)
    refine v0WL (Γ := [walkStepBody spec (.var u) (.var v₂),
        .lt (.var mj₁) (walkM spec), .lt (.var r8₁) (numConst 8),
        .eq (.var u) (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁)),
        .lt .one (.var rem₁),
        .eq (.var rem₁) (.add (.mul (.var q8₁) (numConst 8)) (.var r8₁)),
        bfvTapDestForm spec (.var mj₁) (.var r8₁) (.var mjp₁),
        .eq (.var v₁) (.add (.mul (.var q8₁) (walkM spec)) (.var mjp₁))]) ?_ (by v0m)
    refine v0_walkStepBody_elim spec (.var u) (.var v₂) (mjp₁ + 1)
      (fun rem₂ mj₂ _ _ => ?_)
      (fun rem₂ mj₂ q8₂ r8₂ mjp₂ _ _ _ _ _ => ?_)
    · refine v0Cut1 (.eq (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁))
          (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂)))
        (v0Arith2 (.eq (.var u) (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁)))
          (.eq (.var u) (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂)))
          (.eq (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁))
            (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂))) rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
      refine v0CutW (.and (.eq (.var rem₁) (.var rem₂)) (.eq (.var mj₁) (.var mj₂)))
        (v0_divMod_unique (.var rem₁) (.var mj₁) (.var rem₂) (.var mj₂) (walkM spec)) (by v0m) ?_
      refine v0AndL _ _ ?_
      exact v0ArithBot3 (.lt .one (.var rem₁)) (.le (.var rem₂) .one) (.eq (.var rem₁) (.var rem₂))
        rfl rfl rfl (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
        (by v0m) (by v0m) (by v0m)
    · refine v0Cut1 (.eq (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁))
          (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂)))
        (v0Arith2 (.eq (.var u) (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁)))
          (.eq (.var u) (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂)))
          (.eq (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁))
            (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂))) rfl rfl rfl fun _ _ h1 h2 => by
            dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
      refine v0CutW (.and (.eq (.var rem₁) (.var rem₂)) (.eq (.var mj₁) (.var mj₂)))
        (v0_divMod_unique (.var rem₁) (.var mj₁) (.var rem₂) (.var mj₂) (walkM spec)) (by v0m) ?_
      refine v0AndL _ _ ?_
      refine v0Cut1 (.eq (.add (.mul (.var q8₁) (numConst 8)) (.var r8₁))
          (.add (.mul (.var q8₂) (numConst 8)) (.var r8₂)))
        (v0Arith3 (.eq (.var rem₁) (.var rem₂))
          (.eq (.var rem₁) (.add (.mul (.var q8₁) (numConst 8)) (.var r8₁)))
          (.eq (.var rem₂) (.add (.mul (.var q8₂) (numConst 8)) (.var r8₂)))
          (.eq (.add (.mul (.var q8₁) (numConst 8)) (.var r8₁))
            (.add (.mul (.var q8₂) (numConst 8)) (.var r8₂)))
          rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega) ?_
      refine v0CutW (.and (.eq (.var q8₁) (.var q8₂)) (.eq (.var r8₁) (.var r8₂)))
        (v0_divMod_unique (.var q8₁) (.var r8₁) (.var q8₂) (.var r8₂) (numConst 8)) (by v0m) ?_
      refine v0AndL _ _ ?_
      let A : List SigmaB0Form := [.eq (.var mj₁) (.var mj₂), .eq (.var r8₁) (.var r8₂)]
      have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h2
        · rfl
        · rcases List.mem_singleton.mp h2 with rfl; rfl
      have hTap2 : V0ExtProof
          (A ++ [bfvTapDestForm spec (.var mj₂) (.var r8₂) (.var mjp₂)])
          [bfvTapDestForm spec (.var mj₁) (.var r8₁) (.var mjp₂)] :=
        (v0ShapeEqCond A hA _ _
          (sameArithShapeEnv_bfvTapDest spec
            (fun _ _ _ _ _ => rfl)
            (fun _ _ hsat => (of_decide_eq_true (hsat (.eq (.var mj₁) (.var mj₂)) (.head _))).symm)
            (fun _ _ hsat => (of_decide_eq_true (hsat (.eq (.var r8₁) (.var r8₂)) (.tail _ (.head _)))).symm)
            (fun _ _ _ => rfl))).1
      refine v0CutW (bfvTapDestForm spec (.var mj₁) (.var r8₁) (.var mjp₂)) hTap2
        (by v0m) ?_
      refine v0CutW (.eq (.var mjp₁) (.var mjp₂))
        (v0_bfvTapDest_fun spec (.var mj₁) (.var r8₁) mjp₁ mjp₂) (by v0m) ?_
      exact v0Arith4 (.eq (.var q8₁) (.var q8₂)) (.eq (.var mjp₁) (.var mjp₂))
        (.eq (.var v₁) (.add (.mul (.var q8₁) (walkM spec)) (.var mjp₁)))
        (.eq (.var v₂) (.add (.mul (.var q8₂) (walkM spec)) (.var mjp₂)))
        (.eq (.var v₁) (.var v₂)) rfl rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 h4 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 h4 ⊢; rw [h3, h4, h1, h2])
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)

/-- **`VL` Multi-Job Root-to-Node `Walk` Executor (`vl_bfv_walk`):**
In `VL`, for any `BFVSpec` and fresh string variable `W_walk`, there exists the trajectory bitstring
`W_walk` of length `(M * Q) * (2 * a + 1) * (Q * M)` satisfying `multiRunForm (walkJobSpec spec) W_walk`. -/
def vl_bfv_walk (spec : BFVSpec) (W_walk : Nat) (hW : spec.hasStrVar W_walk = false)
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form) :
    VLProof L Γ (.bExStr W_walk (walkJobSpec spec).lenTerm
      (multiRunForm (walkJobSpec spec) W_walk) :: Δ) :=
  vl_multi_run (walkJobSpec spec) W_walk (walkJobSpec_hasStrVar spec W_walk hW)
    (v0_walkInit_tot spec) (v0_walkInit_fun spec)
    (v0_walkStep_tot spec) (v0_walkStep_fun spec) L Γ Δ

/-! ## Section 3: Endpoint Query `posMJForm` & Halting / Shift Predicates `walkHaltsForm` -/

/-- Endpoint query `posMJForm spec W_walk mj0T qT mjT`: job `(mj0T, qT)` is at flat node-bit `mjT`
(with some residual `rem < Q`) at horizon `2 * a` in `W_walk`. -/
def posMJForm (spec : BFVSpec) (W_walk : Nat) (mj0T qT mjT : NumTerm) : SigmaB0Form :=
  let remV := max (bfvBMax spec) (max mj0T.maxVar (max qT.maxVar mjT.maxVar)) + 1
  .bEx remV (walkQ spec)
    (.mem ((walkJobSpec spec).cellIdx
      (.add (.mul mj0T (walkQ spec)) qT)
      (walkS spec)
      (.add (.mul (.var remV) (walkM spec)) mjT)) W_walk)

/-- `posMJForm` preserves absence of string variable `Z ≠ W_walk`. -/
theorem posMJForm_hasStrVar (spec : BFVSpec) (W_walk Z : Nat) (mj0T qT mjT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hmj0 : mj0T.hasStrVar Z = false) (hq : qT.hasStrVar Z = false)
    (hmj : mjT.hasStrVar Z = false) :
    (posMJForm spec W_walk mj0T qT mjT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  dsimp only [posMJForm, walkJobSpec, VLJobSpec.cellIdx, walkQ, walkS, walkV, walkM,
    bfvTwoA, BFVSpec.lenTerm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hA, hW, hmj0, hq, hmj, numConst_hasStrVar, hne]

/-- `SameArithShapeEnv` congruence for `posMJForm`. -/
theorem sameArithShapeEnv_posMJ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat) {mj0₁ q₁ mj₁ mj0₂ q₂ mj₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hmj0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L mj0₁ = evalSub s₂ ρ L mj0₂)
    (hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂)
    (hmj : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L mj₁ = evalSub s₂ ρ L mj₂) :
    SameArithShapeEnv C s₁ s₂
      (posMJForm spec W_walk mj0₁ q₁ mj₁)
      (posMJForm spec W_walk mj0₂ q₂ mj₂) := by
  have hT := walkTerms_maxVar_le spec
  let r1 := max (bfvBMax spec) (max mj0₁.maxVar (max q₁.maxVar mj₁.maxVar)) + 1
  let r2 := max (bfvBMax spec) (max mj0₂.maxVar (max q₂.maxVar mj₂.maxVar)) + 1
  have hb1 : bfvBMax spec < r1 ∧ mj0₁.maxVar < r1 ∧ q₁.maxVar < r1 ∧ mj₁.maxVar < r1 := by
    dsimp only [r1]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hb2 : bfvBMax spec < r2 ∧ mj0₂.maxVar < r2 ∧ q₂.maxVar < r2 ∧ mj₂.maxVar < r2 := by
    dsimp only [r2]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkM spec) = evalSub s₂ ρ L (walkM spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkM spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkQ spec) = evalSub s₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  have hS : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkS spec) = evalSub s₂ ρ L (walkS spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkS spec) fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨hQ, fun srem => ⟨rfl, fun ρ L hC => ?_⟩⟩
  let e1 := updateEnv s₁ r1 srem
  let e2 := updateEnv s₂ r2 srem
  have u1 : ∀ {t : NumTerm}, t.maxVar < r1 → evalSub e1 ρ L t = evalSub s₁ ρ L t :=
    fun ht => evalSub_congr_maxVar e1 s₁ ρ L _ fun y hy => by dsimp only [e1]; rw [updateEnv_ne _ _ (by omega)]
  have u2 : ∀ {t : NumTerm}, t.maxVar < r2 → evalSub e2 ρ L t = evalSub s₂ ρ L t :=
    fun ht => evalSub_congr_maxVar e2 s₂ ρ L _ fun y hy => by dsimp only [e2]; rw [updateEnv_ne _ _ (by omega)]
  have hV1 : evalSub e1 ρ L (walkV spec) = evalSub s₁ ρ L (walkV spec) := u1 (by omega)
  have hV2 : evalSub e2 ρ L (walkV spec) = evalSub s₂ ρ L (walkV spec) := u2 (by omega)
  have hV : evalSub s₁ ρ L (walkV spec) = evalSub s₂ ρ L (walkV spec) :=
    evalSub_congr_maxVar s₁ s₂ ρ L (walkV spec) fun y hy => hSpec y (by omega) ρ L hC
  show ((evalSub e1 ρ L mj0₁ * evalSub e1 ρ L (walkQ spec) + evalSub e1 ρ L q₁) *
        (evalSub e1 ρ L (walkS spec) + 1) + evalSub e1 ρ L (walkS spec)) *
      evalSub e1 ρ L (walkV spec) +
      ((e1 r1).evalLen ρ L * evalSub e1 ρ L (walkM spec) + evalSub e1 ρ L mj₁) =
    ((evalSub e2 ρ L mj0₂ * evalSub e2 ρ L (walkQ spec) + evalSub e2 ρ L q₂) *
        (evalSub e2 ρ L (walkS spec) + 1) + evalSub e2 ρ L (walkS spec)) *
      evalSub e2 ρ L (walkV spec) +
      ((e2 r2).evalLen ρ L * evalSub e2 ρ L (walkM spec) + evalSub e2 ρ L mj₂)
  rw [u1 hb1.2.1, u2 hb2.2.1, u1 hb1.2.2.1, u2 hb2.2.2.1, u1 hb1.2.2.2, u2 hb2.2.2.2,
      u1 (show (walkQ spec).maxVar < r1 by omega), u2 (show (walkQ spec).maxVar < r2 by omega),
      u1 (show (walkS spec).maxVar < r1 by omega), u2 (show (walkS spec).maxVar < r2 by omega),
      u1 (show (walkM spec).maxVar < r1 by omega), u2 (show (walkM spec).maxVar < r2 by omega),
      hV1, hV2, show e1 r1 = srem from updateEnv_same _ _ _, show e2 r2 = srem from updateEnv_same _ _ _,
      hmj0 ρ L hC, hq ρ L hC, hmj ρ L hC, hQ ρ L hC, hS ρ L hC, hV, hM ρ L hC]

/-- Totality of `posMJForm` in `V⁰`: for every `mj₀ < M` and `q < Q`, there exists `mj < M`
satisfying `posMJForm spec W_walk (.var mj₀) (.var q) (.var mj)`. -/
def v0_posMJ_tot (spec : BFVSpec) (W_walk mj0 q : Nat)
    (hmj0 : bfvBMax spec < mj0) (hq : bfvBMax spec < q) :
    let mjV := max (bfvBMax spec) (max mj0 q) + 1
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt (.var mj0) (walkM spec), .lt (.var q) (walkQ spec)]
      [.bEx mjV (walkM spec) (posMJForm spec W_walk (.var mj0) (.var q) (.var mjV))] := by
  let job := walkJobSpec spec
  have hT := walkTerms_maxVar_le spec
  let mjV := max (bfvBMax spec) (max mj0 q) + 1
  let kExpr := NumTerm.add (.mul (.var mj0) (walkQ spec)) (.var q)
  refine v0LetTerm kExpr (max (job.maxNumVar + 2) mjV + 1) fun k hk => ?_
  refine v0CutW (.lt kExpr (walkK spec))
    (v0_pair_lt (.var mj0) (.var q) (walkM spec) (walkQ spec)) (by v0m) ?_
  refine v0Cut1 (.lt (.var k) job.kTerm)
    (v0Arith2 (.eq (.var k) kExpr) (.lt kExpr (walkK spec)) (.lt (.var k) job.kTerm)
      rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, job, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.lt .zero job.vTerm)
    (v0Arith2 (.lt (.var mj0) (walkM spec)) (.lt (.var q) (walkQ spec)) (.lt .zero job.vTerm)
      rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, job, walkJobSpec, walkV, NumTerm.evalLen] at h1 h2 ⊢
        exact Nat.mul_pos (by omega) (by omega)) ?_
  refine v0Cut1 (.le (walkS spec) job.sTerm)
    (v0WL (v0ArithTrue (.le (walkS spec) job.sTerm) rfl fun _ _ => by
      simp [satArithAtom, job, walkJobSpec]) (fun _ h => nomatch h)) ?_
  let u0 := max (max (job.maxNumVar + 2) k) (walkS spec).maxVar + 1
  refine v0CutW (.bEx u0 job.vTerm (.mem (job.cellIdx (.var k) (walkS spec) (.var u0)) W_walk))
    (v0_multiRun_exists job W_walk k (v0_walkInit_tot spec) (v0_walkStep_tot spec) (by omega) (walkS spec))
    (by v0m) ?_
  refine v0BExElimBnd u0 job.vTerm _ (max k u0 + 1)
    (fun u => .mem (job.cellIdx (.var k) (walkS spec) (.var u)) W_walk)
    (fun u _ => ⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh u0 (t := job.sTerm)
        (by change (walkS spec).maxVar < u0; dsimp only [u0]; omega) (.var u) ρ L
      have hV := evalSub_upd_fresh u0 (t := job.vTerm)
        (by
          change (walkV spec).maxVar < u0
          dsimp only [u0, job]; have := hT.2.2.2.2; have := bfvBMax_lt_walkJobMax spec; omega)
        (.var u) ρ L
      have hS' := evalSub_upd_fresh u0 (t := walkS spec) (by dsimp only [u0]; omega) (.var u) ρ L
      show ((updateEnv NumTerm.var u0 (.var u) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var u0 (.var u)) ρ L job.sTerm + 1) +
            evalSub (updateEnv NumTerm.var u0 (.var u)) ρ L (walkS spec)) *
          evalSub (updateEnv NumTerm.var u0 (.var u)) ρ L job.vTerm +
          (updateEnv NumTerm.var u0 (.var u) u0).evalLen ρ L = _
      rw [hS, hV, hS', updateEnv_ne _ _ (by dsimp only [u0]; omega), updateEnv_same]; rfl⟩)
    fun u hu => ?_
  let rem0 := max (NumTerm.var u).maxVar (max (walkQ spec).maxVar (walkM spec).maxVar) + 1
  let mjp0 := rem0 + 1
  refine v0CutW (.bEx rem0 (walkQ spec) (.bEx mjp0 (walkM spec)
      (.eq (.var u) (.add (.mul (.var rem0) (walkM spec)) (.var mjp0)))))
    (v0_pair_decode (.var u) (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0BExElimBnd rem0 (walkQ spec) _ (max u mjp0 + 1)
    (fun rem => .bEx mjp0 (walkM spec) (.eq (.var u) (.add (.mul (.var rem) (walkM spec)) (.var mjp0))))
    (fun rem _ => ⟨fun ρ L _ => evalSub_upd_fresh rem0 (t := walkM spec)
        (by dsimp only [rem0]; omega) (.var rem) ρ L,
      fun smj ρ L _ => by
        have hM := evalSub_congr_maxVar
          (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mjp0 smj)
          (updateEnv NumTerm.var mjp0 smj) ρ L (walkM spec) fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [mjp0, rem0]; omega),
                updateEnv_ne _ _ (by dsimp only [rem0]; omega),
                updateEnv_ne _ _ (by dsimp only [mjp0, rem0]; omega)]
        show (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mjp0 smj u).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mjp0 smj rem0).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mjp0 smj) ρ L (walkM spec) +
              (updateEnv (updateEnv NumTerm.var rem0 (.var rem)) mjp0 smj mjp0).evalLen ρ L ↔
          (updateEnv NumTerm.var mjp0 smj u).evalLen ρ L =
            (updateEnv NumTerm.var mjp0 smj rem).evalLen ρ L *
              evalSub (updateEnv NumTerm.var mjp0 smj) ρ L (walkM spec) +
              (updateEnv NumTerm.var mjp0 smj mjp0).evalLen ρ L
        rw [hM, updateEnv_ne _ _ (by dsimp only [mjp0, rem0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [rem0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [mjp0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [mjp0, rem0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun rem hrem => v0SwapL _ _ ?_
  refine v0BExElimBnd mjp0 (walkM spec) _ (rem + 1)
    (fun mj => .eq (.var u) (.add (.mul (.var rem) (walkM spec)) (.var mj)))
    (fun mj _ ρ L _ => by
      have hM := evalSub_upd_fresh mjp0 (t := walkM spec)
        (by dsimp only [mjp0, rem0]; omega) (.var mj) ρ L
      show (updateEnv NumTerm.var mjp0 (.var mj) u).evalLen ρ L =
          (updateEnv NumTerm.var mjp0 (.var mj) rem).evalLen ρ L *
            evalSub (updateEnv NumTerm.var mjp0 (.var mj)) ρ L (walkM spec) +
            (updateEnv NumTerm.var mjp0 (.var mj) mjp0).evalLen ρ L ↔ _
      rw [hM, updateEnv_ne _ _ (by dsimp only [mjp0, rem0, NumTerm.maxVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun mj hmj => ?_
  let idxExpr := job.cellIdx kExpr (walkS spec) (.add (.mul (.var rem) (walkM spec)) (.var mj))
  refine v0Cut1 (.eq (job.cellIdx (.var k) (walkS spec) (.var u)) idxExpr)
    (v0Arith2 (.eq (.var k) kExpr) (.eq (.var u) (.add (.mul (.var rem) (walkM spec)) (.var mj)))
      (.eq (job.cellIdx (.var k) (walkS spec) (.var u)) idxExpr)
      rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, VLJobSpec.cellIdx, idxExpr, NumTerm.evalLen] at h1 h2 ⊢
        rw [h1, h2]) ?_
  refine v0Cut1 (.mem idxExpr W_walk)
    (v0IffMP (.mem (job.cellIdx (.var k) (walkS spec) (.var u)) W_walk) (.mem idxExpr W_walk)
      (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
      (v0W (.ax (.mem (job.cellIdx (.var k) (walkS spec) (.var u)) W_walk)) (by v0m) (by v0m))) ?_
  let remV := max (bfvBMax spec) (max (NumTerm.var mj0).maxVar (max (NumTerm.var q).maxVar (NumTerm.var mj).maxVar)) + 1
  have hPos : V0ExtProof [.lt (.var rem) (walkQ spec), .mem idxExpr W_walk]
      [posMJForm spec W_walk (.var mj0) (.var q) (.var mj)] :=
    v0BExWit remV (walkQ spec) (.var rem)
      (.mem (job.cellIdx kExpr (walkS spec) (.add (.mul (.var remV) (walkM spec)) (.var mj))) W_walk)
      (.mem idxExpr W_walk)
      ⟨rfl, fun ρ L _ => by
        have hM := evalSub_upd_fresh remV (t := walkM spec) (by dsimp only [remV]; omega) (.var rem) ρ L
        have hQ := evalSub_upd_fresh remV (t := walkQ spec) (by dsimp only [remV]; omega) (.var rem) ρ L
        have hS := evalSub_upd_fresh remV (t := walkS spec) (by dsimp only [remV]; omega) (.var rem) ρ L
        have hJS := evalSub_upd_fresh remV (t := job.sTerm)
          (by dsimp only [remV, job, walkJobSpec]; omega) (.var rem) ρ L
        have hJV := evalSub_upd_fresh remV (t := job.vTerm)
          (by dsimp only [remV, job, walkJobSpec]; omega) (.var rem) ρ L
        show (((updateEnv NumTerm.var remV (.var rem) mj0).evalLen ρ L *
                evalSub (updateEnv NumTerm.var remV (.var rem)) ρ L (walkQ spec) +
                (updateEnv NumTerm.var remV (.var rem) q).evalLen ρ L) *
              (evalSub (updateEnv NumTerm.var remV (.var rem)) ρ L job.sTerm + 1) +
              evalSub (updateEnv NumTerm.var remV (.var rem)) ρ L (walkS spec)) *
            evalSub (updateEnv NumTerm.var remV (.var rem)) ρ L job.vTerm +
            ((updateEnv NumTerm.var remV (.var rem) remV).evalLen ρ L *
              evalSub (updateEnv NumTerm.var remV (.var rem)) ρ L (walkM spec) +
              (updateEnv NumTerm.var remV (.var rem) mj).evalLen ρ L) = _
        rw [hM, hQ, hS, hJS, hJV,
            updateEnv_ne _ _ (by dsimp only [remV, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [remV, NumTerm.maxVar]; omega),
            updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [remV, NumTerm.maxVar]; omega)]; rfl⟩
      (v0W (.ax (.lt (.var rem) (walkQ spec))) (by v0m) (by v0m))
      (v0W (.ax (.mem idxExpr W_walk)) (by v0m) (by v0m))
  refine v0CutW (posMJForm spec W_walk (.var mj0) (.var q) (.var mj)) hPos (by v0m) ?_
  exact v0BExWit mjV (walkM spec) (.var mj)
    (posMJForm spec W_walk (.var mj0) (.var q) (.var mjV))
    (posMJForm spec W_walk (.var mj0) (.var q) (.var mj))
    (sameArithShapeEnv_posMJ spec W_walk
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega)]; rfl)
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega)]; rfl)
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
    (v0W (.ax (.lt (.var mj) (walkM spec))) (by v0m) (by v0m))
    (v0W (.ax (posMJForm spec W_walk (.var mj0) (.var q) (.var mj))) (by v0m) (by v0m))

/-- Functionality of `posMJForm` in `V⁰`: for any `(mj₀, q) ∈ M × Q`, the endpoint `mj < M` is unique. -/
def v0_posMJ_fun (spec : BFVSpec) (W_walk : Nat) (mj0T qT : NumTerm) (mj₁ mj₂ : Nat) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt mj0T (walkM spec), .lt qT (walkQ spec),
      .lt (.var mj₁) (walkM spec), .lt (.var mj₂) (walkM spec),
      posMJForm spec W_walk mj0T qT (.var mj₁),
      posMJForm spec W_walk mj0T qT (.var mj₂)]
      [.eq (.var mj₁) (.var mj₂)] := by
  let job := walkJobSpec spec
  have hT := walkTerms_maxVar_le spec
  let r1V := max (bfvBMax spec) (max mj0T.maxVar (max qT.maxVar (NumTerm.var mj₁).maxVar)) + 1
  let r2V := max (bfvBMax spec) (max mj0T.maxVar (max qT.maxVar (NumTerm.var mj₂).maxVar)) + 1
  let kExpr := NumTerm.add (.mul mj0T (walkQ spec)) qT
  refine v0WL (Γ := [posMJForm spec W_walk mj0T qT (.var mj₁),
      posMJForm spec W_walk mj0T qT (.var mj₂),
      multiRunForm job W_walk, .lt mj0T (walkM spec), .lt qT (walkQ spec),
      .lt (.var mj₁) (walkM spec), .lt (.var mj₂) (walkM spec)]) ?_ (by v0m)
  dsimp only [posMJForm]
  refine v0BExElimBnd r1V (walkQ spec) _ (max (max r1V r2V) (max mj₁ mj₂) + 2)
    (fun rem₁ => .mem (job.cellIdx kExpr (walkS spec) (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁))) W_walk)
    (fun rem₁ _ => ⟨rfl, fun ρ L _ => by
      have u := fun {t : NumTerm} (ht : t.maxVar < r1V) => evalSub_upd_fresh r1V (t := t) ht (.var rem₁) ρ L
      show ((evalSub _ ρ L mj0T * evalSub _ ρ L (walkQ spec) + evalSub _ ρ L qT) *
            (evalSub _ ρ L job.sTerm + 1) + evalSub _ ρ L (walkS spec)) *
          evalSub _ ρ L job.vTerm +
          ((updateEnv NumTerm.var r1V (.var rem₁) r1V).evalLen ρ L * evalSub _ ρ L (walkM spec) +
            (updateEnv NumTerm.var r1V (.var rem₁) mj₁).evalLen ρ L) = _
      rw [u (by dsimp only [r1V]; omega), u (by dsimp only [r1V]; omega),
          u (by dsimp only [r1V]; omega), u (by dsimp only [r1V, job, walkJobSpec]; omega),
          u (by dsimp only [r1V]; omega), u (by dsimp only [r1V, job, walkJobSpec]; omega),
          u (by dsimp only [r1V]; omega), updateEnv_same,
          updateEnv_ne _ _ (by dsimp only [r1V, NumTerm.maxVar]; omega)]; rfl⟩)
    fun rem₁ hrem₁ => ?_
  refine v0WL (Γ := [SigmaB0Form.bEx r2V (walkQ spec)
        (.mem (job.cellIdx kExpr (walkS spec) (.add (.mul (.var r2V) (walkM spec)) (.var mj₂))) W_walk),
      .lt (.var rem₁) (walkQ spec),
      .mem (job.cellIdx kExpr (walkS spec) (.add (.mul (.var rem₁) (walkM spec)) (.var mj₁))) W_walk,
      multiRunForm job W_walk, .lt mj0T (walkM spec), .lt qT (walkQ spec),
      .lt (.var mj₁) (walkM spec), .lt (.var mj₂) (walkM spec)]) ?_ (by v0m)
  refine v0BExElimBnd r2V (walkQ spec) _ (rem₁ + 1)
    (fun rem₂ => .mem (job.cellIdx kExpr (walkS spec) (.add (.mul (.var rem₂) (walkM spec)) (.var mj₂))) W_walk)
    (fun rem₂ _ => ⟨rfl, fun ρ L _ => by
      have u := fun {t : NumTerm} (ht : t.maxVar < r2V) => evalSub_upd_fresh r2V (t := t) ht (.var rem₂) ρ L
      show ((evalSub _ ρ L mj0T * evalSub _ ρ L (walkQ spec) + evalSub _ ρ L qT) *
            (evalSub _ ρ L job.sTerm + 1) + evalSub _ ρ L (walkS spec)) *
          evalSub _ ρ L job.vTerm +
          ((updateEnv NumTerm.var r2V (.var rem₂) r2V).evalLen ρ L * evalSub _ ρ L (walkM spec) +
            (updateEnv NumTerm.var r2V (.var rem₂) mj₂).evalLen ρ L) = _
      rw [u (by dsimp only [r2V]; omega), u (by dsimp only [r2V]; omega),
          u (by dsimp only [r2V]; omega), u (by dsimp only [r2V, job, walkJobSpec]; omega),
          u (by dsimp only [r2V]; omega), u (by dsimp only [r2V, job, walkJobSpec]; omega),
          u (by dsimp only [r2V]; omega), updateEnv_same,
          updateEnv_ne _ _ (by dsimp only [r2V, NumTerm.maxVar]; omega)]; rfl⟩)
    fun rem₂ hrem₂ => ?_
  refine v0LetTerm kExpr (max (job.maxNumVar + 2) rem₂ + 1) fun k hk => ?_
  refine v0CutW (.lt kExpr (walkK spec))
    (v0_pair_lt mj0T qT (walkM spec) (walkQ spec)) (by v0m) ?_
  refine v0Cut1 (.lt (.var k) job.kTerm)
    (v0Arith2 (.eq (.var k) kExpr) (.lt kExpr (walkK spec)) (.lt (.var k) job.kTerm)
      rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, job, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  let u1T := NumTerm.add (.mul (.var rem₁) (walkM spec)) (.var mj₁)
  let u2T := NumTerm.add (.mul (.var rem₂) (walkM spec)) (.var mj₂)
  refine v0CutW (.lt u1T (walkV spec))
    (v0_pair_lt (.var rem₁) (.var mj₁) (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0CutW (.lt u2T (walkV spec))
    (v0_pair_lt (.var rem₂) (.var mj₂) (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0Cut1 (.eq (job.cellIdx kExpr (walkS spec) u1T) (job.cellIdx (.var k) (walkS spec) u1T))
    (v0Arith1 (.eq (.var k) kExpr)
      (.eq (job.cellIdx kExpr (walkS spec) u1T) (job.cellIdx (.var k) (walkS spec) u1T))
      rfl rfl fun _ _ h1 => by dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1]) ?_
  refine v0Cut1 (.mem (job.cellIdx (.var k) (walkS spec) u1T) W_walk)
    (v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
      (v0W (.ax (.mem (job.cellIdx kExpr (walkS spec) u1T) W_walk)) (by v0m) (by v0m))) ?_
  refine v0Cut1 (.eq (job.cellIdx kExpr (walkS spec) u2T) (job.cellIdx (.var k) (walkS spec) u2T))
    (v0Arith1 (.eq (.var k) kExpr)
      (.eq (job.cellIdx kExpr (walkS spec) u2T) (job.cellIdx (.var k) (walkS spec) u2T))
      rfl rfl fun _ _ h1 => by dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1]) ?_
  refine v0Cut1 (.mem (job.cellIdx (.var k) (walkS spec) u2T) W_walk)
    (v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
      (v0W (.ax (.mem (job.cellIdx kExpr (walkS spec) u2T) W_walk)) (by v0m) (by v0m))) ?_
  refine v0Cut1 (.le (walkS spec) job.sTerm)
    (v0WL (v0ArithTrue (.le (walkS spec) job.sTerm) rfl fun _ _ => by
      simp [satArithAtom, job, walkJobSpec]) (fun _ h => nomatch h)) ?_
  refine v0CutW (.eq u1T u2T)
    (v0_multiRun_unique job W_walk k (v0_walkInit_fun spec) (v0_walkStep_fun spec)
      (by omega) (walkS spec) u1T u2T) (by v0m) ?_
  refine v0CutW (.and (.eq (.var rem₁) (.var rem₂)) (.eq (.var mj₁) (.var mj₂)))
    (v0_divMod_unique (.var rem₁) (.var mj₁) (.var rem₂) (.var mj₂) (walkM spec)) (by v0m) ?_
  exact v0AndL _ _ (v0W (.ax (.eq (.var mj₁) (.var mj₂))) (by v0m) (by v0m))

/-- Exact halting predicate `walkHaltsForm spec W_walk mj0T qT dT mjT`: job `(mj0T, qT)` reaches
halted state `1 * M + mjT` (`rem = 1, pos = mjT`) at exact step `dT`. -/
def walkHaltsForm (spec : BFVSpec) (W_walk : Nat) (mj0T qT dT mjT : NumTerm) : SigmaB0Form :=
  .mem ((walkJobSpec spec).cellIdx
    (.add (.mul mj0T (walkQ spec)) qT)
    dT
    (.add (.mul .one (walkM spec)) mjT)) W_walk

/-- `SameArithShapeEnv` congruence for `walkHaltsForm`. -/
theorem sameArithShapeEnv_walkHalts {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat) {mj0₁ q₁ d₁ mj₁ mj0₂ q₂ d₂ mj₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hmj0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L mj0₁ = evalSub s₂ ρ L mj0₂)
    (hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂)
    (hd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hmj : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L mj₁ = evalSub s₂ ρ L mj₂) :
    SameArithShapeEnv C s₁ s₂
      (walkHaltsForm spec W_walk mj0₁ q₁ d₁ mj₁)
      (walkHaltsForm spec W_walk mj0₂ q₂ d₂ mj₂) := by
  have hT := walkTerms_maxVar_le spec
  refine ⟨rfl, fun ρ L hC => ?_⟩
  have hM := evalSub_congr_maxVar s₁ s₂ ρ L (walkM spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ := evalSub_congr_maxVar s₁ s₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  have hS := evalSub_congr_maxVar s₁ s₂ ρ L (walkS spec) fun y hy => hSpec y (by omega) ρ L hC
  have hV := evalSub_congr_maxVar s₁ s₂ ρ L (walkV spec) fun y hy => hSpec y (by omega) ρ L hC
  show ((evalSub s₁ ρ L mj0₁ * evalSub s₁ ρ L (walkQ spec) + evalSub s₁ ρ L q₁) *
        (evalSub s₁ ρ L (walkS spec) + 1) + evalSub s₁ ρ L d₁) *
      evalSub s₁ ρ L (walkV spec) + (1 * evalSub s₁ ρ L (walkM spec) + evalSub s₁ ρ L mj₁) =
    ((evalSub s₂ ρ L mj0₂ * evalSub s₂ ρ L (walkQ spec) + evalSub s₂ ρ L q₂) *
        (evalSub s₂ ρ L (walkS spec) + 1) + evalSub s₂ ρ L d₂) *
      evalSub s₂ ρ L (walkV spec) + (1 * evalSub s₂ ρ L (walkM spec) + evalSub s₂ ρ L mj₂)
  rw [hmj0 ρ L hC, hq ρ L hC, hd ρ L hC, hmj ρ L hC, hM, hQ, hS, hV]

private def v0_one_lt_walkQ (spec : BFVSpec) (mj0T : NumTerm) :
    V0ExtProof [.lt mj0T (walkM spec)] [.lt .one (walkQ spec)] :=
  v0Arith1 (.lt mj0T (walkM spec)) (.lt .one (walkQ spec)) rfl rfl fun ρ L h => by
    dsimp only [satArithAtomP, walkM, BFVSpec.lenTerm, bfvTwoA, walkQ, NumTerm.evalLen] at h ⊢
    rw [evalLen_numConst]
    rcases Nat.eq_zero_or_pos (spec.aTerm.evalLen ρ L) with ha0 | hap
    · rw [ha0] at h; simp at h
    · have h1 : 1 ≤ spec.aTerm.evalLen ρ L * (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L) :=
        Nat.mul_pos hap (Nat.mul_pos hap hap)
      omega

/-- Root halting base (`q = 1, d = 0`): job `(mj₀, 1)` is already halted at `mj₀` at step `0`. -/
def v0_walkHalts_root (spec : BFVSpec) (W_walk mj0 : Nat) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk, .lt (.var mj0) (walkM spec)]
      [walkHaltsForm spec W_walk (.var mj0) .one .zero (.var mj0)] := by
  have hb3 := bfvBMax_add3_le_walkJobMax spec
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0WL (v0_one_lt_walkQ spec (.var mj0))
      (fun _ h => match h with | .head _ => .tail _ (.head _))) ?_
  let kExpr := NumTerm.add (.mul (.var mj0) (walkQ spec)) .one
  let uExpr := NumTerm.add (.mul .one (walkM spec)) (.var mj0)
  refine v0LetTerm kExpr (max ((walkJobSpec spec).maxNumVar + 2) mj0 + 1) fun k hk => ?_
  refine v0LetTerm uExpr k fun u hu => ?_
  refine v0LetTerm (.var mj0) (u + 4) fun mj0' hmj0' => ?_
  refine v0LetTerm .one mj0' fun q' hq' => ?_
  refine v0Cut1 (.lt kExpr (walkK spec))
    (v0WL (v0_pair_lt (.var mj0) .one (walkM spec) (walkQ spec))
      (fun _ h => match h with
        | .head _ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        | .tail _ (.head _) => .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_
  refine v0Cut1 (.lt uExpr (walkV spec))
    (v0WL (v0_pair_lt .one (.var mj0) (walkQ spec) (walkM spec))
      (fun _ h => match h with
        | .head _ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        | .tail _ (.head _) => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) ?_
  refine v0Cut1 (.lt (.var k) (walkJobSpec spec).kTerm)
    (v0Arith2 (.eq (.var k) kExpr) (.lt kExpr (walkK spec)) (.lt (.var k) (walkJobSpec spec).kTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _))) ?_
  refine v0Cut1 (.lt (.var u) (walkJobSpec spec).vTerm)
    (v0Arith2 (.eq (.var u) uExpr) (.lt uExpr (walkV spec)) (.lt (.var u) (walkJobSpec spec).vTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.tail _ (.head _))) ?_
  have hInitB : V0ExtProof
      [.eq (.var mj0') (.var mj0), .lt (.var mj0) (walkM spec),
       .eq (.var q') .one, .lt .one (walkQ spec),
       .eq (.var k) kExpr, .eq (.var u) uExpr]
      [walkInitBody spec (.var k) (.var u)] :=
    v0_walkInitBody_intro spec (.var k) (.var u) mj0' q'
      (by dsimp only [NumTerm.maxVar]; omega) (by dsimp only [NumTerm.maxVar]; omega)
      (v0Arith2 (.eq (.var mj0') (.var mj0)) (.lt (.var mj0) (walkM spec))
        (.lt (.var mj0') (walkM spec)) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (v0Arith2 (.eq (.var q') .one) (.lt .one (walkQ spec))
        (.lt (.var q') (walkQ spec)) rfl rfl rfl fun _ _ h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (v0Arith3 (.eq (.var mj0') (.var mj0)) (.eq (.var q') .one) (.eq (.var k) kExpr)
        (.eq (.var k) (.add (.mul (.var mj0') (walkQ spec)) (.var q')))
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, kExpr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
      (v0Arith3 (.eq (.var mj0') (.var mj0)) (.eq (.var q') .one) (.eq (.var u) uExpr)
        (.eq (.var u) (.add (.mul (.var q') (walkM spec)) (.var mj0')))
        rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, uExpr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
  refine v0Cut1 (walkInitBody spec (.var k) (.var u))
    (v0WL hInitB (by v0m)) ?_
  refine v0Cut1 ((walkJobSpec spec).initAt k u)
    (v0WL (v0ShapeEq ((walkJobSpec spec).initAt k u) (walkInitBody spec (.var k) (.var u))
      (walkInitAt_shape spec k u (by omega) (by omega))).2
      (v0MemCons (.head _) v0MemNil)) ?_
  have hMemKU : V0ExtProof
      [(walkJobSpec spec).initAt k u, multiRunForm (walkJobSpec spec) W_walk,
       .lt (.var k) (walkJobSpec spec).kTerm, .lt (.var u) (walkJobSpec spec).vTerm]
      [.mem ((walkJobSpec spec).cellIdx (.var k) .zero (.var u)) W_walk] :=
    v0IffMPR _ _
      (v0WL (v0_multiRun_base (walkJobSpec spec) W_walk k u (by omega) (by omega))
        (v0MemCons (.tail _ (.head _))
          (v0MemCons (.tail _ (.tail _ (.head _)))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil))))
      (v0W (.ax ((walkJobSpec spec).initAt k u))
        (v0MemCons (.head _) v0MemNil) (v0MemCons (.head _) v0MemNil))
  refine v0Cut1 (.mem ((walkJobSpec spec).cellIdx (.var k) .zero (.var u)) W_walk)
    (v0WL hMemKU
      (by
        refine v0MemCons v0InHead ?_
        v0m)) ?_
  refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k) .zero (.var u))
      ((walkJobSpec spec).cellIdx kExpr .zero uExpr))
    (v0Arith2 (.eq (.var k) kExpr) (.eq (.var u) uExpr)
      (.eq ((walkJobSpec spec).cellIdx (.var k) .zero (.var u))
        ((walkJobSpec spec).cellIdx kExpr .zero uExpr))
      rfl rfl rfl (fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])
      (by v0m) (by v0m)) ?_
  exact v0IffMP (.mem ((walkJobSpec spec).cellIdx (.var k) .zero (.var u)) W_walk)
    (walkHaltsForm spec W_walk (.var mj0) .one .zero (.var mj0))
    (v0WL (v0_memCong_iff _ _ W_walk) (v0MemCons (.head _) v0MemNil))
    (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k) .zero (.var u)) W_walk))
      (v0MemCons (.tail _ (.head _)) v0MemNil) (v0MemCons (.head _) v0MemNil))

private def v0_walk_init_mem (spec : BFVSpec) (W_walk mj0 q k u : Nat)
    (hk : (walkJobSpec spec).maxNumVar + 1 < k) (hu : (walkJobSpec spec).maxNumVar + 1 < u) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt (.var mj0) (walkM spec), .lt (.var q) (walkQ spec),
      .lt (.var k) (walkJobSpec spec).kTerm, .lt (.var u) (walkJobSpec spec).vTerm,
      .eq (.var k) (.add (.mul (.var mj0) (walkQ spec)) (.var q)),
      .eq (.var u) (.add (.mul (.var q) (walkM spec)) (.var mj0))]
      [.mem ((walkJobSpec spec).cellIdx (.var k) .zero (.var u)) W_walk] := by
  have hb3 := bfvBMax_add3_le_walkJobMax spec
  refine v0LetTerm (.var mj0) (max k u + 4) fun mj0' hmj0' => ?_
  refine v0LetTerm (.var q) mj0' fun q' hq' => ?_
  have hInitB : V0ExtProof
      [.eq (.var mj0') (.var mj0), .lt (.var mj0) (walkM spec),
       .eq (.var q') (.var q), .lt (.var q) (walkQ spec),
       .eq (.var k) (.add (.mul (.var mj0) (walkQ spec)) (.var q)),
       .eq (.var u) (.add (.mul (.var q) (walkM spec)) (.var mj0))]
      [walkInitBody spec (.var k) (.var u)] :=
    v0_walkInitBody_intro spec (.var k) (.var u) mj0' q'
      (by dsimp only [NumTerm.maxVar]; omega) (by dsimp only [NumTerm.maxVar]; omega)
      (v0Arith2 (.eq (.var mj0') (.var mj0)) (.lt (.var mj0) (walkM spec))
        (.lt (.var mj0') (walkM spec)) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m))
      (v0Arith2 (.eq (.var q') (.var q)) (.lt (.var q) (walkQ spec))
        (.lt (.var q') (walkQ spec)) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m))
      (v0Arith3 (.eq (.var mj0') (.var mj0)) (.eq (.var q') (.var q))
        (.eq (.var k) (.add (.mul (.var mj0) (walkQ spec)) (.var q)))
        (.eq (.var k) (.add (.mul (.var mj0') (walkQ spec)) (.var q')))
        rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
        (by v0m) (by v0m) (by v0m) (by v0m))
      (v0Arith3 (.eq (.var mj0') (.var mj0)) (.eq (.var q') (.var q))
        (.eq (.var u) (.add (.mul (.var q) (walkM spec)) (.var mj0)))
        (.eq (.var u) (.add (.mul (.var q') (walkM spec)) (.var mj0')))
        rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
        (by v0m) (by v0m) (by v0m) (by v0m))
  refine v0Cut1 (walkInitBody spec (.var k) (.var u)) (v0WL hInitB (by v0m)) ?_
  refine v0Cut1 ((walkJobSpec spec).initAt k u)
    (v0WL (v0ShapeEq ((walkJobSpec spec).initAt k u) (walkInitBody spec (.var k) (.var u))
      (walkInitAt_shape spec k u (by omega) (by omega))).2
      (v0MemCons (.head _) v0MemNil)) ?_
  have hMemKU : V0ExtProof
      [(walkJobSpec spec).initAt k u, multiRunForm (walkJobSpec spec) W_walk,
       .lt (.var k) (walkJobSpec spec).kTerm, .lt (.var u) (walkJobSpec spec).vTerm]
      [.mem ((walkJobSpec spec).cellIdx (.var k) .zero (.var u)) W_walk] :=
    v0IffMPR _ _
      (v0WL (v0_multiRun_base (walkJobSpec spec) W_walk k u hk hu)
        (v0MemCons (.tail _ (.head _))
          (v0MemCons (.tail _ (.tail _ (.head _)))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil))))
      (v0W (.ax ((walkJobSpec spec).initAt k u))
        (v0MemCons (.head _) v0MemNil) (v0MemCons (.head _) v0MemNil))
  exact v0WL hMemKU
    (v0MemCons (.head _)
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
            v0MemNil))))

private def v0_walk_step_mem (spec : BFVSpec) (W_walk k t u v : Nat)
    (hk : (walkJobSpec spec).maxNumVar + 1 < k) (ht : (walkJobSpec spec).maxNumVar + 1 < t)
    (hu : (walkJobSpec spec).maxNumVar + 1 < u) (hv : (walkJobSpec spec).maxNumVar + 1 < v) :
    V0ExtProof [walkStepBody spec (.var u) (.var v),
      multiRunForm (walkJobSpec spec) W_walk,
      .lt (.var k) (walkJobSpec spec).kTerm, .lt (.var t) (walkJobSpec spec).sTerm,
      .lt (.var u) (walkJobSpec spec).vTerm, .lt (.var v) (walkJobSpec spec).vTerm,
      .mem ((walkJobSpec spec).cellIdx (.var k) (.var t) (.var u)) W_walk]
      [.mem ((walkJobSpec spec).cellIdx (.var k) (.add (.var t) .one) (.var v)) W_walk] := by
  refine v0Cut1 ((walkJobSpec spec).stepAt k u v)
    (v0WL (v0_walkStepAt_bridge spec k u v (by omega) (by omega) (by omega)).2
      (v0MemCons (.head _) v0MemNil)) ?_
  exact v0WL (v0_multiRun_step_bwd_y (walkJobSpec spec) W_walk k t u v hk ht hu hv)
    (v0MemCons (.tail _ (.tail _ (.head _)))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
              (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
                (v0MemCons (.head _) v0MemNil)))))))

private theorem cellIdx_maxVar_le (spec : BFVSpec) {B : Nat} {k t u : NumTerm}
    (hS : (walkS spec).maxVar ≤ B) (hV : (walkV spec).maxVar ≤ B)
    (hk : k.maxVar ≤ B) (ht : t.maxVar ≤ B) (hu : u.maxVar ≤ B) :
    ((walkJobSpec spec).cellIdx k t u).maxVar ≤ B := by
  simp only [VLJobSpec.cellIdx, walkJobSpec, NumTerm.maxVar]
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr
    ⟨Nat.max_le.mpr ⟨hk, Nat.max_le.mpr ⟨hS, Nat.zero_le _⟩⟩, ht⟩, hV⟩, hu⟩

private theorem cellIdx_upd_var_mem (spec : BFVSpec) (W_walk V u k : Nat) (τ : NumTerm)
    (hS : (walkS spec).maxVar < V) (hV : (walkV spec).maxVar < V)
    (hk : k < V) (hτ : τ.maxVar < V) :
    SameArithShapeEnv [] (updateEnv NumTerm.var V (.var u)) NumTerm.var
      (.mem ((walkJobSpec spec).cellIdx (.var k) τ (.var V)) W_walk)
      (.mem ((walkJobSpec spec).cellIdx (.var k) τ (.var u)) W_walk) := by
  refine ⟨rfl, fun ρ L _ => ?_⟩
  have hs := evalSub_upd_fresh V (t := walkS spec) hS (.var u) ρ L
  have hv := evalSub_upd_fresh V (t := walkV spec) hV (.var u) ρ L
  have ht := evalSub_upd_fresh V (t := τ) hτ (.var u) ρ L
  have hk_ne : updateEnv NumTerm.var V (.var u) k = .var k := updateEnv_ne _ _ (Nat.ne_of_lt hk)
  change ((updateEnv NumTerm.var V (.var u) k).evalLen ρ L *
      (evalSub (updateEnv NumTerm.var V (.var u)) ρ L (walkS spec) + 1) +
      evalSub (updateEnv NumTerm.var V (.var u)) ρ L τ) *
      evalSub (updateEnv NumTerm.var V (.var u)) ρ L (walkV spec) +
      (updateEnv NumTerm.var V (.var u) V).evalLen ρ L = _
  rw [hs, hv, ht, hk_ne, updateEnv_same]; rfl

private theorem cellIdx_pred_shape_mem (spec : BFVSpec) {C : List SigmaB0Form}
    {s₁ s₂ : Nat → NumTerm} {v₁ v₂ : Nat} {su τ₁ τ₂ : NumTerm} {k : Nat}
    (hS : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkS spec) = evalSub s₂ ρ L (walkS spec))
    (hV : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkV spec) = evalSub s₂ ρ L (walkV spec))
    (hS1 : (walkS spec).maxVar < v₁) (hS2 : (walkS spec).maxVar < v₂)
    (hV1 : (walkV spec).maxVar < v₁) (hV2 : (walkV spec).maxVar < v₂)
    (hτ1 : τ₁.maxVar < v₁) (hτ2 : τ₂.maxVar < v₂)
    (hk1 : k < v₁) (hk2 : k < v₂)
    (hk : ∀ ρ L, satArithList C ρ L → (s₁ k).evalLen ρ L = (s₂ k).evalLen ρ L)
    (hτ : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L τ₁ = evalSub s₂ ρ L τ₂) :
    ∀ W_walk, SameArithShapeEnv C (updateEnv s₁ v₁ su) (updateEnv s₂ v₂ su)
      (.mem ((walkJobSpec spec).cellIdx (.var k) τ₁ (.var v₁)) W_walk)
      (.mem ((walkJobSpec spec).cellIdx (.var k) τ₂ (.var v₂)) W_walk) := by
  intro W_walk
  refine ⟨rfl, fun ρ L hC => ?_⟩
  let e1 := updateEnv s₁ v₁ su
  let e2 := updateEnv s₂ v₂ su
  have u1 : ∀ {t : NumTerm}, t.maxVar < v₁ → evalSub e1 ρ L t = evalSub s₁ ρ L t := fun ht =>
    evalSub_congr_maxVar e1 s₁ ρ L _ fun y hy => congrArg (NumTerm.evalLen ρ L)
      (updateEnv_ne s₁ su (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy ht)))
  have u2 : ∀ {t : NumTerm}, t.maxVar < v₂ → evalSub e2 ρ L t = evalSub s₂ ρ L t := fun ht =>
    evalSub_congr_maxVar e2 s₂ ρ L _ fun y hy => congrArg (NumTerm.evalLen ρ L)
      (updateEnv_ne s₂ su (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy ht)))
  change ((e1 k).evalLen ρ L * (evalSub e1 ρ L (walkS spec) + 1) + evalSub e1 ρ L τ₁) *
      evalSub e1 ρ L (walkV spec) + (e1 v₁).evalLen ρ L =
    ((e2 k).evalLen ρ L * (evalSub e2 ρ L (walkS spec) + 1) + evalSub e2 ρ L τ₂) *
      evalSub e2 ρ L (walkV spec) + (e2 v₂).evalLen ρ L
  rw [show e1 k = s₁ k from updateEnv_ne _ _ (Nat.ne_of_lt hk1),
      show e2 k = s₂ k from updateEnv_ne _ _ (Nat.ne_of_lt hk2),
      show e1 v₁ = su from updateEnv_same _ _ _, show e2 v₂ = su from updateEnv_same _ _ _,
      u1 hS1, u2 hS2, u1 hτ1, u2 hτ2, u1 hV1, u2 hV2, hk ρ L hC, hS ρ L hC, hτ ρ L hC, hV ρ L hC]

/-- Halting persistence to horizon: if job `(mj0T, qT)` reaches halted state `1 * M + mjT` at step
`dT ≤ 2 * a`, then its endpoint at horizon `2 * a` satisfies `posMJForm spec W_walk mj0T qT mjT`. -/
def v0_walkHalts_to_posMJ (spec : BFVSpec) (W_walk : Nat) (mj0T qT dT mjT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt mj0T (walkM spec), .lt qT (walkQ spec),
      .le dT (walkS spec), .lt mjT (walkM spec),
      walkHaltsForm spec W_walk mj0T qT dT mjT]
      [posMJForm spec W_walk mj0T qT mjT] := by
  have hT := walkTerms_maxVar_le spec
  have hb := bfvBMax_lt_walkJobMax spec
  refine v0CutW (.lt .one (walkQ spec)) (v0_one_lt_walkQ spec mj0T) (by v0m) ?_
  let kExpr := NumTerm.add (.mul mj0T (walkQ spec)) qT
  let uExpr := NumTerm.add (.mul .one (walkM spec)) mjT
  let bnd0 := max ((walkJobSpec spec).maxNumVar + 2)
    (max mj0T.maxVar (max qT.maxVar (max dT.maxVar mjT.maxVar))) + 1
  refine v0LetTerm kExpr bnd0 fun k hk => ?_
  refine v0LetTerm uExpr k fun u hu => ?_
  refine v0LetTerm dT u fun d hd => ?_
  refine v0LetTerm .one (d + 6) fun rem1 hrem1 => ?_
  refine v0LetTerm mjT rem1 fun mj1 hmj1 => ?_
  refine v0CutW (.lt kExpr (walkK spec))
    (v0_pair_lt mj0T qT (walkM spec) (walkQ spec)) (by v0m) ?_
  refine v0CutW (.lt uExpr (walkV spec))
    (v0_pair_lt .one mjT (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0CutW (.lt (.var k) (walkJobSpec spec).kTerm)
    (v0_arith_eq_lt k kExpr (walkK spec) (walkJobSpec spec).kTerm) (by v0m) ?_
  refine v0CutW (.lt (.var u) (walkJobSpec spec).vTerm)
    (v0_arith_eq_lt u uExpr (walkV spec) (walkJobSpec spec).vTerm) (by v0m) ?_
  refine v0Cut1 (.le (.var d) (walkS spec))
    (v0Arith2 (.eq (.var d) dT) (.le dT (walkS spec)) (.le (.var d) (walkS spec))
      rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx kExpr dT uExpr)
      ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u)))
    (v0Arith3 (.eq (.var k) kExpr) (.eq (.var d) dT) (.eq (.var u) uExpr)
      (.eq ((walkJobSpec spec).cellIdx kExpr dT uExpr)
        ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u)))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 h2 h3 ⊢
        rw [h1, h2, h3])
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.mem ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u)) W_walk)
    (v0IffMP (walkHaltsForm spec W_walk mj0T qT dT mjT) _
      (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
      (v0W (.ax (walkHaltsForm spec W_walk mj0T qT dT mjT)) (by v0m) (by v0m))) ?_
  have hSelfB : V0ExtProof
      [.eq (.var rem1) .one, .lt .one (walkQ spec),
       .eq (.var mj1) mjT, .lt mjT (walkM spec), .eq (.var u) uExpr]
      [walkStepBody spec (.var u) (.var u)] :=
    v0_walkStepBody_selfLoop spec (.var u) (.var u) rem1 mj1
      (by dsimp only [NumTerm.maxVar]; omega) (by omega)
      (v0Arith2 (.eq (.var rem1) .one) (.lt .one (walkQ spec)) (.lt (.var rem1) (walkQ spec))
        rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m))
      (v0Arith2 (.eq (.var mj1) mjT) (.lt mjT (walkM spec)) (.lt (.var mj1) (walkM spec))
        rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m))
      (v0Arith3 (.eq (.var rem1) .one) (.eq (.var mj1) mjT) (.eq (.var u) uExpr)
        (.eq (.var u) (.add (.mul (.var rem1) (walkM spec)) (.var mj1)))
        rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, uExpr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
        (by v0m) (by v0m) (by v0m) (by v0m))
      (v0Arith1 (.eq (.var rem1) .one) (.le (.var rem1) .one) rfl rfl
        (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (by v0m) (by v0m))
      (v0WL (v0ArithTrue (.eq (.var u) (.var u)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
  refine v0CutW (walkStepBody spec (.var u) (.var u)) hSelfB (by v0m) ?_
  let B := max ((walkJobSpec spec).maxNumVar + 2) mj1
  have hJ_B : (walkJobSpec spec).maxNumVar + 2 ≤ B := Nat.le_max_left _ _
  have hSB : (walkS spec).maxVar ≤ B := Nat.le_trans hT.2.2.1 (Nat.le_trans (Nat.le_of_lt hb)
    (Nat.le_trans (Nat.le_add_right _ 2) hJ_B))
  have hVB : (walkV spec).maxVar ≤ B := Nat.le_trans hT.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hb)
    (Nat.le_trans (Nat.le_add_right _ 2) hJ_B))
  have hk1_J : (walkJobSpec spec).maxNumVar + 1 < k := Nat.lt_trans (Nat.lt_succ_self _)
    (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) hk))
  have hk_J : (walkJobSpec spec).maxNumVar < k := Nat.lt_trans (Nat.lt_succ_self _) hk1_J
  have hu1_J : (walkJobSpec spec).maxNumVar + 1 < u := Nat.lt_trans hk1_J hu
  have hu_J : (walkJobSpec spec).maxNumVar < u := Nat.lt_trans (Nat.lt_succ_self _) hu1_J
  have hdB : d ≤ B := Nat.le_of_lt (Nat.lt_of_lt_of_le
    (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right d 6) hrem1) hmj1) (Nat.le_max_right _ _))
  have huB : u ≤ B := Nat.le_trans (Nat.le_of_lt hd) hdB
  have hkB : k ≤ B := Nat.le_trans (Nat.le_of_lt hu) huB
  let mkP (τ : NumTerm) : SigmaB0Form :=
    .imp (.and (.le (.var d) τ) (.le τ (walkS spec)))
      (.mem ((walkJobSpec spec).cellIdx (.var k) τ (.var u)) W_walk)
  let Pr : TermPredForm :=
    { boundVar := B + 1
      pred := mkP
      pred_maxVar := fun τ => by
        let M := B + 1 + τ.maxVar
        have hBM : B ≤ M := Nat.le_trans (Nat.le_succ B) (Nat.le_add_right _ _)
        dsimp only [mkP, SigmaB0Form.maxVar]
        exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans hdB hBM, Nat.le_add_left _ _⟩,
          Nat.max_le.mpr ⟨Nat.le_add_left _ _, Nat.le_trans hSB hBM⟩⟩,
          cellIdx_maxVar_le spec (Nat.le_trans hSB hBM) (Nat.le_trans hVB hBM)
            (Nat.le_trans hkB hBM) (Nat.le_add_left _ _) (Nat.le_trans huB hBM)⟩
      pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
        have hB1_le : B ≤ B + 1 := Nat.le_succ B
        have hS : ∀ ρ L, satArithList C ρ L →
            evalSub s₁ ρ L (walkS spec) = evalSub s₂ ρ L (walkS spec) := fun ρ L hC =>
          evalSub_congr_maxVar s₁ s₂ ρ L (walkS spec) fun y hy =>
            hf y (Nat.le_trans hy (Nat.le_trans hSB hB1_le)) ρ L hC
        have hV : ∀ ρ L, satArithList C ρ L →
            evalSub s₁ ρ L (walkV spec) = evalSub s₂ ρ L (walkV spec) := fun ρ L hC =>
          evalSub_congr_maxVar s₁ s₂ ρ L (walkV spec) fun y hy =>
            hf y (Nat.le_trans hy (Nat.le_trans hVB hB1_le)) ρ L hC
        refine ⟨⟨fun ρ L hC => by
            show (s₁ d).evalLen ρ L ≤ evalSub s₁ ρ L τ₁ ↔ (s₂ d).evalLen ρ L ≤ evalSub s₂ ρ L τ₂
            rw [hf d (Nat.le_trans hdB hB1_le) ρ L hC, hτ ρ L hC],
          fun ρ L hC => by
            show evalSub s₁ ρ L τ₁ ≤ evalSub s₁ ρ L (walkS spec) ↔
              evalSub s₂ ρ L τ₂ ≤ evalSub s₂ ρ L (walkS spec)
            rw [hτ ρ L hC, hS ρ L hC]⟩,
          ⟨rfl, fun ρ L hC => by
            show ((s₁ k).evalLen ρ L * (evalSub s₁ ρ L (walkS spec) + 1) + evalSub s₁ ρ L τ₁) *
                evalSub s₁ ρ L (walkV spec) + (s₁ u).evalLen ρ L =
              ((s₂ k).evalLen ρ L * (evalSub s₂ ρ L (walkS spec) + 1) + evalSub s₂ ρ L τ₂) *
                evalSub s₂ ρ L (walkV spec) + (s₂ u).evalLen ρ L
            rw [hf k (Nat.le_trans hkB hB1_le) ρ L hC, hf u (Nat.le_trans huB hB1_le) ρ L hC,
                hS ρ L hC, hV ρ L hC, hτ ρ L hC]⟩⟩ }
  let Γ_ind : List SigmaB0Form :=
    [walkStepBody spec (.var u) (.var u),
     multiRunForm (walkJobSpec spec) W_walk,
     .lt (.var k) (walkJobSpec spec).kTerm,
     .lt (.var u) (walkJobSpec spec).vTerm,
     .mem ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u)) W_walk]
  have hInd : V0ExtProof Γ_ind [mkP (walkS spec)] :=
    v0IndPred Pr Γ_ind [] (walkS spec)
      (by
        dsimp only [Pr, mkP]
        refine v0ImpR _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u))
            ((walkJobSpec spec).cellIdx (.var k) .zero (.var u)))
          (v0Arith1 (.le (.var d) .zero)
            (.eq ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u))
              ((walkJobSpec spec).cellIdx (.var k) .zero (.var u)))
            rfl rfl
            (fun ρ L h1 => by
              dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢
              rw [show ρ d = 0 by omega])
            (by v0m) (by v0m)) ?_
        exact v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
          (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u)) W_walk))
            (by v0m) (by v0m)))
      (fun z hz => by
        have hzB : B + 1 < z := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz
        dsimp only [Pr, mkP]
        refine v0ImpR _ _ (v0AndL _ _ ?_)
        refine v0ArithOr (.le (.add (.var z) .one) (.var d)) (.le (.var d) (.var z)) rfl rfl
          (fun ρ L => by
            simp only [satArithAtom, NumTerm.evalLen]
            exact (Nat.lt_or_ge (ρ d) (ρ z + 1)).symm.imp decide_eq_true
              (fun h => decide_eq_true (by omega))) ?_ ?_
        · refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u))
              ((walkJobSpec spec).cellIdx (.var k) (.add (.var z) .one) (.var u)))
            (v0Arith2 (.le (.var d) (.add (.var z) .one)) (.le (.add (.var z) .one) (.var d))
              (.eq ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u))
                ((walkJobSpec spec).cellIdx (.var k) (.add (.var z) .one) (.var u)))
              rfl rfl rfl
              (fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 h2 ⊢
                rw [show ρ d = ρ z + 1 by omega])
              (by v0m) (by v0m) (by v0m)) ?_
          exact v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
            (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k) (.var d) (.var u)) W_walk))
              (by v0m) (by v0m))
        · refine v0Cut1 (.le (.var z) (walkS spec))
            (v0Arith1 (.le (.add (.var z) .one) (walkS spec)) (.le (.var z) (walkS spec))
              rfl rfl
              (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
              (by v0m) (by v0m)) ?_
          refine v0Cut1 (.lt (.var z) (walkJobSpec spec).sTerm)
            (v0Arith1 (.le (.add (.var z) .one) (walkS spec)) (.lt (.var z) (walkJobSpec spec).sTerm)
              rfl rfl
              (fun _ _ h1 => by
                dsimp only [satArithAtomP, walkJobSpec, NumTerm.evalLen] at h1 ⊢; omega)
              (by v0m) (by v0m)) ?_
          refine v0WL (Γ := [mkP (.var z), .le (.var d) (.var z), .le (.var z) (walkS spec),
              walkStepBody spec (.var u) (.var u), multiRunForm (walkJobSpec spec) W_walk,
              .lt (.var k) (walkJobSpec spec).kTerm, .lt (.var z) (walkJobSpec spec).sTerm,
              .lt (.var u) (walkJobSpec spec).vTerm]) ?_ (by v0m)
          refine v0ImpL _ _
            (.andR _ _
              (v0W (.ax (.le (.var d) (.var z))) (by v0m) (by v0m))
              (v0W (.ax (.le (.var z) (walkS spec))) (by v0m) (by v0m))) ?_
          exact v0WL (v0_walk_step_mem spec W_walk k z u u hk1_J
            (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_of_le_of_lt hJ_B (Nat.lt_trans (Nat.lt_succ_self B) hzB)))
            hu1_J hu1_J) (by v0m))
  refine v0CutW (mkP (walkS spec)) hInd (by v0m) ?_
  refine v0Cut1 (.le (walkS spec) (walkS spec))
    (v0WL (v0ArithTrue (.le (walkS spec) (walkS spec)) rfl fun _ _ => by simp [satArithAtom])
      v0MemNil) ?_
  refine v0WL (Γ := [mkP (walkS spec), .le (.var d) (walkS spec), .le (walkS spec) (walkS spec),
      .eq (.var k) kExpr, .eq (.var u) uExpr, .lt .one (walkQ spec)]) ?_ (by v0m)
  refine v0ImpL _ _
    (.andR _ _
      (v0W (.ax (.le (.var d) (walkS spec))) (by v0m) (by v0m))
      (v0W (.ax (.le (walkS spec) (walkS spec))) (by v0m) (by v0m))) ?_
  refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k) (walkS spec) (.var u))
      ((walkJobSpec spec).cellIdx kExpr (walkS spec) uExpr))
    (v0Arith2 (.eq (.var k) kExpr) (.eq (.var u) uExpr)
      (.eq ((walkJobSpec spec).cellIdx (.var k) (walkS spec) (.var u))
        ((walkJobSpec spec).cellIdx kExpr (walkS spec) uExpr))
      rfl rfl rfl
      (fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.mem ((walkJobSpec spec).cellIdx kExpr (walkS spec) uExpr) W_walk)
    (v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
      (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k) (walkS spec) (.var u)) W_walk))
        (by v0m) (by v0m))) ?_
  let remV := max (bfvBMax spec) (max mj0T.maxVar (max qT.maxVar mjT.maxVar)) + 1
  have hB_r : bfvBMax spec < remV := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hS_r : (walkS spec).maxVar < remV := Nat.lt_of_le_of_lt hT.2.2.1 hB_r
  have hV_r : (walkV spec).maxVar < remV := Nat.lt_of_le_of_lt hT.2.2.2.2 hB_r
  have hQ_r : (walkQ spec).maxVar < remV := Nat.lt_of_le_of_lt hT.2.1 hB_r
  have hM_r : (walkM spec).maxVar < remV := Nat.lt_of_le_of_lt hT.1 hB_r
  have hmj0_r : mj0T.maxVar < remV :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hq_r : qT.maxVar < remV := Nat.lt_succ_of_le
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hmj_r : mjT.maxVar < remV := Nat.lt_succ_of_le
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  exact v0BExWit remV (walkQ spec) .one
    (.mem ((walkJobSpec spec).cellIdx kExpr (walkS spec)
      (.add (.mul (.var remV) (walkM spec)) mjT)) W_walk)
    (.mem ((walkJobSpec spec).cellIdx kExpr (walkS spec) uExpr) W_walk)
    ⟨rfl, fun ρ L _ => by
      have u := fun {t : NumTerm} (ht : t.maxVar < remV) => evalSub_upd_fresh remV (t := t) ht .one ρ L
      show ((evalSub _ ρ L mj0T * evalSub _ ρ L (walkQ spec) + evalSub _ ρ L qT) *
            (evalSub _ ρ L (walkS spec) + 1) + evalSub _ ρ L (walkS spec)) *
          evalSub _ ρ L (walkV spec) +
          ((updateEnv NumTerm.var remV .one remV).evalLen ρ L * evalSub _ ρ L (walkM spec) +
            evalSub _ ρ L mjT) = _
      rw [u hmj0_r, u hQ_r, u hq_r, u hS_r, u hV_r, u hM_r, u hmj_r, updateEnv_same]; rfl⟩
    (v0W (.ax (.lt .one (walkQ spec))) (by v0m) (by v0m))
    (v0W (.ax (.mem ((walkJobSpec spec).cellIdx kExpr (walkS spec) uExpr) W_walk)) (by v0m) (by v0m))

private def v0_walkHalts_shift_ind (spec : BFVSpec) (W_walk k1 k0 u1 uh d : Nat)
    (hk1 : (walkJobSpec spec).maxNumVar + 1 < k1)
    (hk0 : k1 < k0) (hu1 : k0 < u1) (huh : u1 < uh) (hd : d < k1)
    (hdJ : (walkJobSpec spec).maxNumVar + 1 < d) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt (.var k1) (walkJobSpec spec).kTerm,
      .lt (.var k0) (walkJobSpec spec).kTerm,
      .lt .zero (walkJobSpec spec).vTerm,
      .lt (.var u1) (walkJobSpec spec).vTerm,
      .lt (.var uh) (walkV spec),
      .lt (.var d) (walkS spec),
      .mem ((walkJobSpec spec).cellIdx (.var k1) .zero (.var u1)) W_walk,
      .mem ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u1)) W_walk,
      .mem ((walkJobSpec spec).cellIdx (.var k1) (.var d) (.var uh)) W_walk]
      [.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var d) .one) (.var uh)) W_walk] := by
  have hT := walkTerms_maxVar_le spec
  have hb := bfvBMax_lt_walkJobMax spec
  let B := max ((walkJobSpec spec).maxNumVar + 2) uh
  have hJ_B : (walkJobSpec spec).maxNumVar + 2 ≤ B := Nat.le_max_left _ _
  have hJ1_B : (walkJobSpec spec).maxNumVar + 1 < B := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hJ_B
  have huh_B : uh ≤ B := Nat.le_max_right _ _
  have hk0_B : k0 ≤ B := Nat.le_of_lt (Nat.lt_trans hu1 (Nat.lt_of_lt_of_le huh huh_B))
  have hk1_B : k1 ≤ B := Nat.le_of_lt (Nat.lt_trans hk0 (Nat.lt_trans hu1 (Nat.lt_of_lt_of_le huh huh_B)))
  have hd_B : d ≤ B := Nat.le_of_lt (Nat.lt_trans hd (Nat.lt_trans hk0
    (Nat.lt_trans hu1 (Nat.lt_of_lt_of_le huh huh_B))))
  have hk0J : (walkJobSpec spec).maxNumVar + 1 < k0 := Nat.lt_trans hk1 hk0
  have hSB : (walkS spec).maxVar ≤ B :=
    Nat.le_trans hT.2.2.1 (Nat.le_trans (Nat.le_of_lt hb) (Nat.le_trans (Nat.le_add_right _ 2) hJ_B))
  have hVB : (walkV spec).maxVar ≤ B :=
    Nat.le_trans hT.2.2.2.2 (Nat.le_trans (Nat.le_of_lt hb) (Nat.le_trans (Nat.le_add_right _ 2) hJ_B))
  let mkShiftP (τ : NumTerm) : SigmaB0Form :=
    let uV := max B τ.maxVar + 1
    .imp (.le τ (.var d))
      (.bAll uV (walkV spec)
        (.imp (.mem ((walkJobSpec spec).cellIdx (.var k1) τ (.var uV)) W_walk)
              (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add τ .one) (.var uV)) W_walk)))
  let Pr : TermPredForm :=
    { boundVar := B + 2
      pred := mkShiftP
      pred_maxVar := fun τ => by
        let uV := max B τ.maxVar + 1
        let M := B + 2 + τ.maxVar
        have huV_M : uV ≤ M := by dsimp only [uV, M]; omega
        have hBM : B ≤ M := Nat.le_trans (Nat.le_add_right B 2) (Nat.le_add_right _ _)
        have hτ_M : τ.maxVar ≤ M := Nat.le_add_left _ _
        have hτ1_M : (NumTerm.add τ .one).maxVar ≤ M := by
          dsimp only [NumTerm.maxVar]; exact Nat.max_le.mpr ⟨hτ_M, Nat.zero_le _⟩
        have hS_M : (walkS spec).maxVar ≤ M := Nat.le_trans hSB hBM
        have hV_M : (walkV spec).maxVar ≤ M := Nat.le_trans hVB hBM
        dsimp only [mkShiftP, SigmaB0Form.maxVar]
        refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hτ_M, Nat.le_trans hd_B hBM⟩,
          Nat.max_le.mpr ⟨huV_M, Nat.max_le.mpr ⟨hV_M, Nat.max_le.mpr
            ⟨cellIdx_maxVar_le spec hS_M hV_M (Nat.le_trans hk1_B hBM) hτ_M huV_M,
             cellIdx_maxVar_le spec hS_M hV_M (Nat.le_trans hk0_B hBM) hτ1_M huV_M⟩⟩⟩⟩
      pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
        let v1 := max B τ₁.maxVar + 1
        let v2 := max B τ₂.maxVar + 1
        have hB1 : B < v1 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hB2 : B < v2 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hτ1v : τ₁.maxVar < v1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hτ2v : τ₂.maxVar < v2 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hB2_le : B ≤ B + 2 := Nat.le_add_right B 2
        have hS : ∀ ρ L, satArithList C ρ L →
            evalSub s₁ ρ L (walkS spec) = evalSub s₂ ρ L (walkS spec) := fun ρ L hC =>
          evalSub_congr_maxVar s₁ s₂ ρ L (walkS spec) fun y hy =>
            hf y (Nat.le_trans hy (Nat.le_trans hSB hB2_le)) ρ L hC
        have hV : ∀ ρ L, satArithList C ρ L →
            evalSub s₁ ρ L (walkV spec) = evalSub s₂ ρ L (walkV spec) := fun ρ L hC =>
          evalSub_congr_maxVar s₁ s₂ ρ L (walkV spec) fun y hy =>
            hf y (Nat.le_trans hy (Nat.le_trans hVB hB2_le)) ρ L hC
        refine ⟨fun ρ L hC => by
            show evalSub s₁ ρ L τ₁ ≤ (s₁ d).evalLen ρ L ↔ evalSub s₂ ρ L τ₂ ≤ (s₂ d).evalLen ρ L
            rw [hτ ρ L hC, hf d (Nat.le_trans hd_B hB2_le) ρ L hC],
          ⟨hV, fun su => ?_⟩⟩
        have hS1 := Nat.lt_of_le_of_lt hSB hB1
        have hS2 := Nat.lt_of_le_of_lt hSB hB2
        have hV1 := Nat.lt_of_le_of_lt hVB hB1
        have hV2 := Nat.lt_of_le_of_lt hVB hB2
        have hτ1p : (NumTerm.add τ₁ .one).maxVar < v1 := by
          dsimp only [NumTerm.maxVar]; exact max_lt hτ1v (Nat.lt_of_le_of_lt (Nat.zero_le _) hB1)
        have hτ2p : (NumTerm.add τ₂ .one).maxVar < v2 := by
          dsimp only [NumTerm.maxVar]; exact max_lt hτ2v (Nat.lt_of_le_of_lt (Nat.zero_le _) hB2)
        have hτp : ∀ ρ L, satArithList C ρ L →
            evalSub s₁ ρ L (NumTerm.add τ₁ .one) = evalSub s₂ ρ L (NumTerm.add τ₂ .one) := fun ρ L hC => by
          show evalSub s₁ ρ L τ₁ + 1 = evalSub s₂ ρ L τ₂ + 1; rw [hτ ρ L hC]
        exact ⟨cellIdx_pred_shape_mem spec hS hV hS1 hS2 hV1 hV2 hτ1v hτ2v
            (Nat.lt_of_le_of_lt hk1_B hB1) (Nat.lt_of_le_of_lt hk1_B hB2)
            (fun ρ L hC => hf k1 (Nat.le_trans hk1_B hB2_le) ρ L hC) hτ W_walk,
          cellIdx_pred_shape_mem spec hS hV hS1 hS2 hV1 hV2 hτ1p hτ2p
            (Nat.lt_of_le_of_lt hk0_B hB1) (Nat.lt_of_le_of_lt hk0_B hB2)
            (fun ρ L hC => hf k0 (Nat.le_trans hk0_B hB2_le) ρ L hC) hτp W_walk⟩ }
  let Γ_ind : List SigmaB0Form :=
    [multiRunForm (walkJobSpec spec) W_walk,
     .lt (.var k1) (walkJobSpec spec).kTerm,
     .lt (.var k0) (walkJobSpec spec).kTerm,
     .lt .zero (walkJobSpec spec).vTerm,
     .lt (.var u1) (walkJobSpec spec).vTerm,
     .lt (.var d) (walkS spec),
     .mem ((walkJobSpec spec).cellIdx (.var k1) .zero (.var u1)) W_walk,
     .mem ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u1)) W_walk]
  have hInd : V0ExtProof Γ_ind [mkShiftP (.var d)] :=
    v0IndPred Pr Γ_ind [] (.var d)
      (by
        dsimp only [Pr, mkShiftP]
        let uV0 := max B NumTerm.zero.maxVar + 1
        have hBu0 : B < uV0 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hSu0 : (walkS spec).maxVar < uV0 := Nat.lt_of_le_of_lt hSB hBu0
        have hVu0 : (walkV spec).maxVar < uV0 := Nat.lt_of_le_of_lt hVB hBu0
        have h0u0 : (0 : Nat) < uV0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hBu0
        refine v0ImpR _ _ ?_
        refine v0BAllIntroBnd uV0 (walkV spec) _ (B + 2)
          (fun u => .imp (.mem ((walkJobSpec spec).cellIdx (.var k1) .zero (.var u)) W_walk)
                         (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u)) W_walk))
          (fun u _ => ⟨cellIdx_upd_var_mem spec W_walk uV0 u k1 .zero hSu0 hVu0
              (Nat.lt_of_le_of_lt hk1_B hBu0) h0u0,
            cellIdx_upd_var_mem spec W_walk uV0 u k0 (.add .zero .one) hSu0 hVu0
              (Nat.lt_of_le_of_lt hk0_B hBu0) h0u0⟩)
          fun u hu => v0ImpR _ _ ?_
        refine v0Cut1 (.lt (.var u) (walkJobSpec spec).vTerm)
          (v0Arith1 (.lt (.var u) (walkV spec)) (.lt (.var u) (walkJobSpec spec).vTerm)
            rfl rfl (fun _ _ h1 => h1) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.le .zero (walkJobSpec spec).sTerm)
          (v0WL (v0ArithTrue (.le .zero (walkJobSpec spec).sTerm) rfl fun _ _ => by simp [satArithAtom])
            v0MemNil) ?_
        refine v0CutW (.eq (.var u) (.var u1))
          (v0_multiRun_unique (walkJobSpec spec) W_walk k1 (v0_walkInit_fun spec) (v0_walkStep_fun spec)
            hk1 .zero (.var u) (.var u1)) (by v0m) ?_
        refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u1))
            ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u)))
          (v0Arith1 (.eq (.var u) (.var u1))
            (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u1))
              ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u)))
            rfl rfl
            (fun _ _ h1 => by
              dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1])
            (by v0m) (by v0m)) ?_
        exact v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
          (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u1)) W_walk))
            (by v0m) (by v0m)))
      (fun z hz => by
        have hzB : B + 2 < z := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz
        have hBz : B < z := Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_succ B)) hzB
        have hzJ : (walkJobSpec spec).maxNumVar + 1 < z := Nat.lt_trans hJ1_B hBz
        have hzJ0 : (walkJobSpec spec).maxNumVar < z := Nat.lt_trans (Nat.lt_succ_self _) hzJ
        dsimp only [Pr, mkShiftP]
        let uVz1 := max B (NumTerm.add (.var z) .one).maxVar + 1
        have hBu1 : B < uVz1 := Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hSu1 : (walkS spec).maxVar < uVz1 := Nat.lt_of_le_of_lt hSB hBu1
        have hVu1 : (walkV spec).maxVar < uVz1 := Nat.lt_of_le_of_lt hVB hBu1
        have hz1_u1 : (NumTerm.add (.var z) .one).maxVar < uVz1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hz11_u1 : (NumTerm.add (.add (.var z) .one) .one).maxVar < uVz1 := by
          dsimp only [NumTerm.maxVar] at hz1_u1 ⊢
          exact Nat.max_lt.mpr ⟨hz1_u1, Nat.lt_of_le_of_lt (Nat.zero_le _) hBu1⟩
        refine v0ImpR _ _ ?_
        refine v0BAllIntroBnd uVz1 (walkV spec) _ (z + 2)
          (fun v =>
            .imp (.mem ((walkJobSpec spec).cellIdx (.var k1) (.add (.var z) .one) (.var v)) W_walk)
              (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.add (.var z) .one) .one) (.var v))
                W_walk))
          (fun v _ => ⟨cellIdx_upd_var_mem spec W_walk uVz1 v k1 (.add (.var z) .one) hSu1 hVu1
              (Nat.lt_of_le_of_lt hk1_B hBu1) hz1_u1,
            cellIdx_upd_var_mem spec W_walk uVz1 v k0 (.add (.add (.var z) .one) .one) hSu1 hVu1
              (Nat.lt_of_le_of_lt hk0_B hBu1) hz11_u1⟩)
          fun v hv => v0ImpR _ _ ?_
        refine v0Cut1 (.le (.var z) (.var d))
          (v0Arith1 (.le (.add (.var z) .one) (.var d)) (.le (.var z) (.var d))
            rfl rfl (fun _ _ h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; exact Nat.le_trans (Nat.le_succ _) h1)
            (by v0m) (by v0m)) ?_
        refine v0Cut1 (.le (.var z) (walkJobSpec spec).sTerm)
          (v0Arith2 (.le (.add (.var z) .one) (.var d)) (.lt (.var d) (walkS spec))
            (.le (.var z) (walkJobSpec spec).sTerm) rfl rfl rfl (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢
              exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) h1) h2))
            (by v0m) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.lt (.var z) (walkJobSpec spec).sTerm)
          (v0Arith2 (.le (.add (.var z) .one) (.var d)) (.lt (.var d) (walkS spec))
            (.lt (.var z) (walkJobSpec spec).sTerm) rfl rfl rfl (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢
              exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) h1) h2)
            (by v0m) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.le (.add (.var z) .one) (walkJobSpec spec).sTerm)
          (v0Arith2 (.le (.add (.var z) .one) (.var d)) (.lt (.var d) (walkS spec))
            (.le (.add (.var z) .one) (walkJobSpec spec).sTerm) rfl rfl rfl (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢
              exact Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h2)) (by v0m) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.lt (.add (.var z) .one) (walkJobSpec spec).sTerm)
          (v0Arith2 (.le (.add (.var z) .one) (.var d)) (.lt (.var d) (walkS spec))
            (.lt (.add (.var z) .one) (walkJobSpec spec).sTerm) rfl rfl rfl (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢
              exact Nat.lt_of_le_of_lt h1 h2) (by v0m) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.lt (.var v) (walkJobSpec spec).vTerm)
          (v0Arith1 (.lt (.var v) (walkV spec)) (.lt (.var v) (walkJobSpec spec).vTerm)
            rfl rfl (fun _ _ h1 => h1) (by v0m) (by v0m)) ?_
        let uEx := max (max ((walkJobSpec spec).maxNumVar + 2) k1) (NumTerm.var z).maxVar + 1
        have hJ_uEx : (walkJobSpec spec).maxNumVar + 2 < uEx :=
          Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        have hk1_uEx : k1 < uEx :=
          Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hz_uEx : z < uEx := Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hJ_uEx1 : (walkJobSpec spec).maxNumVar < uEx :=
          Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hJ_uEx
        refine v0CutW (.bEx uEx (walkJobSpec spec).vTerm
            (.mem ((walkJobSpec spec).cellIdx (.var k1) (.var z) (.var uEx)) W_walk))
          (v0_multiRun_exists (walkJobSpec spec) W_walk k1
            (v0_walkInit_tot spec) (v0_walkStep_tot spec) hk1 (.var z)) (by v0m) ?_
        refine v0BExElimBnd uEx (walkJobSpec spec).vTerm _ (max v uEx + 1)
          (fun u => .mem ((walkJobSpec spec).cellIdx (.var k1) (.var z) (.var u)) W_walk)
          (fun u _ => cellIdx_upd_var_mem spec W_walk uEx u k1 (.var z)
            (Nat.lt_of_le_of_lt hT.2.2.1 (Nat.lt_trans hb hJ_uEx1))
            (Nat.lt_of_le_of_lt hT.2.2.2.2 (Nat.lt_trans hb hJ_uEx1)) hk1_uEx hz_uEx)
          fun u hu => ?_
        have huJ : (walkJobSpec spec).maxNumVar + 1 < u := Nat.lt_trans hzJ (Nat.lt_trans hz_uEx
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)) hu))
        have huJ0 : (walkJobSpec spec).maxNumVar < u := Nat.lt_trans (Nat.lt_succ_self _) huJ
        refine v0Cut1 (.lt (.var u) (walkV spec))
          (v0Arith1 (.lt (.var u) (walkJobSpec spec).vTerm) (.lt (.var u) (walkV spec))
            rfl rfl (fun _ _ h1 => h1) (by v0m) (by v0m)) ?_
        let uVz := max B (NumTerm.var z).maxVar + 1
        have hBu : B < uVz := Nat.lt_succ_of_le (Nat.le_max_left _ _)
        have hSu : (walkS spec).maxVar < uVz := Nat.lt_of_le_of_lt hSB hBu
        have hVu : (walkV spec).maxVar < uVz := Nat.lt_of_le_of_lt hVB hBu
        have hzu : z < uVz := Nat.lt_succ_of_le (Nat.le_max_right _ _)
        have hz1u : (NumTerm.add (.var z) .one).maxVar < uVz := by
          dsimp only [NumTerm.maxVar]; exact Nat.max_lt.mpr ⟨hzu, Nat.lt_of_le_of_lt (Nat.zero_le _) hBu⟩
        have hUseIH : V0ExtProof
            [.imp (.le (.var z) (.var d))
               (.bAll uVz (walkV spec)
                 (.imp (.mem ((walkJobSpec spec).cellIdx (.var k1) (.var z) (.var uVz)) W_walk)
                       (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var uVz))
                         W_walk))),
             .le (.var z) (.var d), .lt (.var u) (walkV spec),
             .mem ((walkJobSpec spec).cellIdx (.var k1) (.var z) (.var u)) W_walk]
            [.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var u)) W_walk] :=
          v0ImpL _ _
            (v0W (.ax (.le (.var z) (.var d))) (by v0m) (by v0m))
            (v0BAllUse uVz (walkV spec) (.var u) _
              (.imp (.mem ((walkJobSpec spec).cellIdx (.var k1) (.var z) (.var u)) W_walk)
                    (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var u)) W_walk))
              ⟨cellIdx_upd_var_mem spec W_walk uVz u k1 (.var z) hSu hVu (Nat.lt_of_le_of_lt hk1_B hBu) hzu,
               cellIdx_upd_var_mem spec W_walk uVz u k0 (.add (.var z) .one) hSu hVu
                 (Nat.lt_of_le_of_lt hk0_B hBu) hz1u⟩
              (v0W (.ax (.lt (.var u) (walkV spec))) (by v0m) (by v0m))
              (v0ImpL _ _
                (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k1) (.var z) (.var u)) W_walk))
                  (by v0m) (by v0m))
                (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var u))
                  W_walk)) (by v0m) (by v0m))))
        refine v0CutW (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var u)) W_walk)
          hUseIH (by v0m) ?_
        refine v0CutW (.bEx (walkJobSpec spec).vVar (walkJobSpec spec).vTerm
            (((walkJobSpec spec).step.substNum (walkJobSpec spec).kVar (.var k1)).substNum
              (walkJobSpec spec).uVar (.var u)))
          (v0_walkStep_tot spec k1 u (Nat.lt_trans (Nat.lt_succ_self _) hk1) huJ0) (by v0m) ?_
        refine v0BExElimBnd (walkJobSpec spec).vVar (walkJobSpec spec).vTerm _ (u + 2)
          (fun v' => (walkJobSpec spec).stepAt k1 u v')
          (fun v' _ => sameArithShapeEnv_substVar (A := []) (walkJobSpec spec).vVar v'
            (((walkJobSpec spec).step.substNum (walkJobSpec spec).kVar (.var k1)).substNum
              (walkJobSpec spec).uVar (.var u)) NumTerm.var)
          fun v' hv' => ?_
        have hv'J : (walkJobSpec spec).maxNumVar + 1 < v' :=
          Nat.lt_trans huJ (Nat.lt_of_le_of_lt (Nat.le_add_right u 2) hv')
        have hv'J0 : (walkJobSpec spec).maxNumVar < v' := Nat.lt_trans (Nat.lt_succ_self _) hv'J
        refine v0Cut1 (walkStepBody spec (.var u) (.var v'))
          (v0WL (v0_walkStepAt_bridge spec k1 u v'
            (Nat.lt_trans (Nat.lt_succ_self _) hk1) huJ0 hv'J0).1
            (v0MemCons (.tail _ (.head _)) v0MemNil)) ?_
        refine v0WL (Γ := [walkStepBody spec (.var u) (.var v'),
            .lt (.var v') (walkJobSpec spec).vTerm,
            .mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var u)) W_walk,
            .lt (.var u) (walkJobSpec spec).vTerm,
            .mem ((walkJobSpec spec).cellIdx (.var k1) (.var z) (.var u)) W_walk,
            .lt (.var v) (walkJobSpec spec).vTerm,
            .lt (.add (.var z) .one) (walkJobSpec spec).sTerm,
            .le (.add (.var z) .one) (walkJobSpec spec).sTerm,
            .lt (.var z) (walkJobSpec spec).sTerm,
            .mem ((walkJobSpec spec).cellIdx (.var k1) (.add (.var z) .one) (.var v)) W_walk,
            multiRunForm (walkJobSpec spec) W_walk,
            .lt (.var k1) (walkJobSpec spec).kTerm,
            .lt (.var k0) (walkJobSpec spec).kTerm]) ?_
          (by
            refine v0MemCons v0InHead (v0MemCons (v0InTail v0InHead) ?_)
            refine v0MemCons (v0InTail (v0InTail (v0InTail v0InHead))) ?_
            refine v0MemCons (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail v0InHead))))) ?_
            v0m)
        refine v0CutW (.mem ((walkJobSpec spec).cellIdx (.var k1) (.add (.var z) .one) (.var v')) W_walk)
          (v0_walk_step_mem spec W_walk k1 z u v' hk1 hzJ huJ hv'J) (by v0m) ?_
        refine v0CutW (.eq (.var v) (.var v'))
          (v0_multiRun_unique (walkJobSpec spec) W_walk k1 (v0_walkInit_fun spec) (v0_walkStep_fun spec)
            hk1 (.add (.var z) .one) (.var v) (.var v')) (by v0m) ?_
        refine v0LetTerm (.add (.var z) .one) (v' + 1) fun z1 hz1 => ?_
        have hz1J : (walkJobSpec spec).maxNumVar + 1 < z1 :=
          Nat.lt_trans hv'J (Nat.lt_trans (Nat.lt_succ_self _) hz1)
        refine v0Cut1 (.lt (.var z1) (walkJobSpec spec).sTerm)
          (v0Arith2 (.eq (.var z1) (.add (.var z) .one))
            (.lt (.add (.var z) .one) (walkJobSpec spec).sTerm) (.lt (.var z1) (walkJobSpec spec).sTerm)
            rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (by v0m) (by v0m) (by v0m)) ?_
        refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var u))
            ((walkJobSpec spec).cellIdx (.var k0) (.var z1) (.var u)))
          (v0Arith1 (.eq (.var z1) (.add (.var z) .one))
            (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var u))
              ((walkJobSpec spec).cellIdx (.var k0) (.var z1) (.var u)))
            rfl rfl
            (fun _ _ h1 => by
              dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1])
            (by v0m) (by v0m)) ?_
        refine v0Cut1 (.mem ((walkJobSpec spec).cellIdx (.var k0) (.var z1) (.var u)) W_walk)
          (v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
            (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z) .one) (.var u)) W_walk))
              (by v0m) (by v0m))) ?_
        refine v0CutW (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z1) .one) (.var v')) W_walk)
          (v0_walk_step_mem spec W_walk k0 z1 u v' hk0J hz1J huJ hv'J) (by v0m) ?_
        refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z1) .one) (.var v'))
            ((walkJobSpec spec).cellIdx (.var k0) (.add (.add (.var z) .one) .one) (.var v)))
          (v0Arith2 (.eq (.var z1) (.add (.var z) .one)) (.eq (.var v) (.var v'))
            (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z1) .one) (.var v'))
              ((walkJobSpec spec).cellIdx (.var k0) (.add (.add (.var z) .one) .one) (.var v)))
            rfl rfl rfl
            (fun _ _ h1 h2 => by
              dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])
            (by v0m) (by v0m) (by v0m)) ?_
        exact v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
          (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z1) .one) (.var v')) W_walk))
            (by v0m) (by v0m)))
  refine v0CutW (mkShiftP (.var d)) hInd (by v0m) ?_
  refine v0Cut1 (.le (.var d) (.var d))
    (v0WL (v0ArithTrue (.le (.var d) (.var d)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0SwapL _ _ ?_
  dsimp only [mkShiftP]
  let uVd := max B (NumTerm.var d).maxVar + 1
  have hBud : B < uVd := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hSud : (walkS spec).maxVar < uVd := Nat.lt_of_le_of_lt hSB hBud
  have hVud : (walkV spec).maxVar < uVd := Nat.lt_of_le_of_lt hVB hBud
  have hd_ud : d < uVd := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  have hd1_ud : (NumTerm.add (.var d) .one).maxVar < uVd := by
    dsimp only [NumTerm.maxVar]; exact Nat.max_lt.mpr ⟨hd_ud, Nat.lt_of_le_of_lt (Nat.zero_le _) hBud⟩
  exact v0ImpL _ _
    (v0W (.ax (.le (.var d) (.var d))) (by v0m) (by v0m))
    (v0BAllUse uVd (walkV spec) (.var uh) _
      (.imp (.mem ((walkJobSpec spec).cellIdx (.var k1) (.var d) (.var uh)) W_walk)
            (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var d) .one) (.var uh)) W_walk))
      ⟨cellIdx_upd_var_mem spec W_walk uVd uh k1 (.var d) hSud hVud (Nat.lt_of_le_of_lt hk1_B hBud) hd_ud,
       cellIdx_upd_var_mem spec W_walk uVd uh k0 (.add (.var d) .one) hSud hVud (Nat.lt_of_le_of_lt hk0_B hBud) hd1_ud⟩
      (v0W (.ax (.lt (.var uh) (walkV spec))) (by v0m) (by v0m))
      (v0ImpL _ _
        (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k1) (.var d) (.var uh)) W_walk))
          (by v0m) (by v0m))
        (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var d) .one) (.var uh)) W_walk))
          (by v0m) (by v0m))))

/-- LSB-first path shift (`q' = 8 * q + r`): if `tapDest(mj₀, r) = mj₁`, `1 ≤ q`, `8 * q + r < Q`,
and inner walk `(mj₁, q)` halts at `mj` in `d < 2 * a` steps, then outer walk `(mj₀, 8 * q + r)`
halts at `mj` in `d + 1` steps. -/
def v0_walkHalts_shift (spec : BFVSpec) (W_walk : Nat)
    (mj0T rT mj1T qT dT mjT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt mj0T (walkM spec), .lt rT (numConst 8), .lt mj1T (walkM spec),
      bfvTapDestForm spec mj0T rT mj1T,
      .le .one qT, .lt (.add (.mul (numConst 8) qT) rT) (walkQ spec),
      .lt dT (walkS spec), .lt mjT (walkM spec),
      walkHaltsForm spec W_walk mj1T qT dT mjT]
      [walkHaltsForm spec W_walk mj0T (.add (.mul (numConst 8) qT) rT) (.add dT .one) mjT] := by
  have hT := walkTerms_maxVar_le spec
  have hb := bfvBMax_lt_walkJobMax spec
  refine v0CutW (.lt .one (walkQ spec)) (v0_one_lt_walkQ spec mj0T) (by v0m) ?_
  let qOutT := NumTerm.add (.mul (numConst 8) qT) rT
  let bnd0 := max ((walkJobSpec spec).maxNumVar + 2)
    (max mj0T.maxVar (max rT.maxVar (max mj1T.maxVar
      (max qT.maxVar (max dT.maxVar mjT.maxVar))))) + 1
  refine v0LetTerm mj0T bnd0 fun mj0 hmj0 => ?_
  refine v0LetTerm rT mj0 fun r hr => ?_
  refine v0LetTerm mj1T r fun mj1 hmj1 => ?_
  refine v0LetTerm qT mj1 fun q hq => ?_
  refine v0LetTerm dT q fun d hd => ?_
  refine v0LetTerm mjT d fun mj hmj => ?_
  refine v0LetTerm qOutT mj fun q0 hq0 => ?_
  let k1Expr := NumTerm.add (.mul (.var mj1) (walkQ spec)) (.var q)
  let k0Expr := NumTerm.add (.mul (.var mj0) (walkQ spec)) (.var q0)
  let u0Expr := NumTerm.add (.mul (.var q0) (walkM spec)) (.var mj0)
  let u1Expr := NumTerm.add (.mul (.var q) (walkM spec)) (.var mj1)
  let uhExpr := NumTerm.add (.mul .one (walkM spec)) (.var mj)
  refine v0LetTerm k1Expr q0 fun k1 hk1 => ?_
  refine v0LetTerm k0Expr k1 fun k0 hk0 => ?_
  refine v0LetTerm u0Expr k0 fun u0 hu0 => ?_
  refine v0LetTerm u1Expr u0 fun u1 hu1 => ?_
  refine v0LetTerm uhExpr u1 fun uh huh => ?_
  refine v0LetTerm .zero uh fun z0 hz0 => ?_
  have hJ1_mj0 : (walkJobSpec spec).maxNumVar + 1 < mj0 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_succ _) (Nat.lt_succ_of_le (Nat.le_max_left _ _))) hmj0
  have hd_J1 : (walkJobSpec spec).maxNumVar + 1 < d :=
    Nat.lt_trans hJ1_mj0 (Nat.lt_trans hr (Nat.lt_trans hmj1 (Nat.lt_trans hq hd)))
  have hJ1_k1 : (walkJobSpec spec).maxNumVar + 1 < k1 :=
    Nat.lt_trans hd_J1 (Nat.lt_trans hmj (Nat.lt_trans hq0 hk1))
  have hJ1_k0 : (walkJobSpec spec).maxNumVar + 1 < k0 := Nat.lt_trans hJ1_k1 hk0
  have hJ1_u0 : (walkJobSpec spec).maxNumVar + 1 < u0 := Nat.lt_trans hJ1_k0 hu0
  have hJ1_u1 : (walkJobSpec spec).maxNumVar + 1 < u1 := Nat.lt_trans hJ1_u0 hu1
  have hJ_u1 : (walkJobSpec spec).maxNumVar < u1 := Nat.lt_trans (Nat.lt_succ_self _) hJ1_u1
  have hd_k1 : d < k1 := Nat.lt_trans hmj (Nat.lt_trans hq0 hk1)
  -- Arithmetic transfers to fresh variables
  refine v0CutW (.lt (.var mj0) (walkM spec)) (v0_arith_eq_lt mj0 mj0T (walkM spec) (walkM spec)) (by v0m) ?_
  refine v0CutW (.lt (.var r) (numConst 8)) (v0_arith_eq_lt r rT (numConst 8) (numConst 8)) (by v0m) ?_
  refine v0CutW (.lt (.var mj1) (walkM spec)) (v0_arith_eq_lt mj1 mj1T (walkM spec) (walkM spec)) (by v0m) ?_
  refine v0CutW (.lt (.var q0) (walkQ spec)) (v0_arith_eq_lt q0 qOutT (walkQ spec) (walkQ spec)) (by v0m) ?_
  refine v0Cut1 (.lt (.var q) (walkQ spec))
    (v0Arith4 (.eq (.var q0) qOutT) (.eq (.var q) qT) (.eq (.var r) rT)
      (.lt (.var q0) (walkQ spec)) (.lt (.var q) (walkQ spec))
      rfl rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 h4 => by
        dsimp only [satArithAtomP, qOutT, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
        rw [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .one (.var q0))
    (v0Arith4 (.eq (.var q0) qOutT) (.eq (.var q) qT) (.eq (.var r) rT)
      (.le .one qT) (.lt .one (.var q0))
      rfl rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 h4 => by
        dsimp only [satArithAtomP, qOutT, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
        rw [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.var q0) (.add (.mul (.var q) (numConst 8)) (.var r)))
    (v0Arith3 (.eq (.var q0) qOutT) (.eq (.var q) qT) (.eq (.var r) rT)
      (.eq (.var q0) (.add (.mul (.var q) (numConst 8)) (.var r)))
      rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, qOutT, NumTerm.evalLen] at h1 h2 h3 ⊢
        rw [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.lt (.var d) (walkS spec)) (v0_arith_eq_lt d dT (walkS spec) (walkS spec)) (by v0m) ?_
  refine v0CutW (.lt (.var mj) (walkM spec)) (v0_arith_eq_lt mj mjT (walkM spec) (walkM spec)) (by v0m) ?_
  refine v0Cut1 (.lt .zero (walkJobSpec spec).vTerm)
    (v0Arith2 (.lt (.var q) (walkQ spec)) (.lt (.var mj) (walkM spec))
      (.lt .zero (walkJobSpec spec).vTerm) rfl rfl rfl
      (fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, walkJobSpec, walkV, NumTerm.evalLen] at h1 h2 ⊢
        exact Nat.mul_pos (by omega) (by omega))
      (by v0m) (by v0m) (by v0m)) ?_
  -- Pair bounds for `k1, k0, u0, u1, uh`
  refine v0CutW (.lt k1Expr (walkK spec))
    (v0_pair_lt (.var mj1) (.var q) (walkM spec) (walkQ spec)) (by v0m) ?_
  refine v0CutW (.lt (.var k1) (walkJobSpec spec).kTerm)
    (v0_arith_eq_lt k1 k1Expr (walkK spec) (walkJobSpec spec).kTerm) (by v0m) ?_
  refine v0CutW (.lt k0Expr (walkK spec))
    (v0_pair_lt (.var mj0) (.var q0) (walkM spec) (walkQ spec)) (by v0m) ?_
  refine v0CutW (.lt (.var k0) (walkJobSpec spec).kTerm)
    (v0_arith_eq_lt k0 k0Expr (walkK spec) (walkJobSpec spec).kTerm) (by v0m) ?_
  refine v0CutW (.lt u0Expr (walkV spec))
    (v0_pair_lt (.var q0) (.var mj0) (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0CutW (.lt (.var u0) (walkJobSpec spec).vTerm)
    (v0_arith_eq_lt u0 u0Expr (walkV spec) (walkJobSpec spec).vTerm) (by v0m) ?_
  refine v0CutW (.lt u1Expr (walkV spec))
    (v0_pair_lt (.var q) (.var mj1) (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0CutW (.lt (.var u1) (walkJobSpec spec).vTerm)
    (v0_arith_eq_lt u1 u1Expr (walkV spec) (walkJobSpec spec).vTerm) (by v0m) ?_
  refine v0CutW (.lt uhExpr (walkV spec))
    (v0_pair_lt .one (.var mj) (walkQ spec) (walkM spec)) (by v0m) ?_
  refine v0CutW (.lt (.var uh) (walkV spec)) (v0_arith_eq_lt uh uhExpr (walkV spec) (walkV spec)) (by v0m) ?_
  -- Transfer `bfvTapDestForm` and `walkHaltsForm` to variable form
  refine v0CutW (bfvTapDestForm spec (.var mj0) (.var r) (.var mj1))
    (v0_tapDest_transfer spec mj0T rT mj1T (.var mj0) (.var r) (.var mj1)) (by v0m) ?_
  refine v0Cut1 (.eq (.var k1) (.add (.mul mj1T (walkQ spec)) qT))
    (v0Arith3 (.eq (.var k1) k1Expr) (.eq (.var mj1) mj1T) (.eq (.var q) qT)
      (.eq (.var k1) (.add (.mul mj1T (walkQ spec)) qT))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, k1Expr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2, h3])
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.var uh) (.add (.mul .one (walkM spec)) mjT))
    (v0Arith2 (.eq (.var uh) uhExpr) (.eq (.var mj) mjT)
      (.eq (.var uh) (.add (.mul .one (walkM spec)) mjT))
      rfl rfl rfl
      (fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, uhExpr, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.add (.mul mj1T (walkQ spec)) qT) dT
        (.add (.mul .one (walkM spec)) mjT))
      ((walkJobSpec spec).cellIdx (.var k1) (.var d) (.var uh)))
    (v0Arith3 (.eq (.var k1) (.add (.mul mj1T (walkQ spec)) qT)) (.eq (.var d) dT)
      (.eq (.var uh) (.add (.mul .one (walkM spec)) mjT))
      (.eq ((walkJobSpec spec).cellIdx (.add (.mul mj1T (walkQ spec)) qT) dT
          (.add (.mul .one (walkM spec)) mjT))
        ((walkJobSpec spec).cellIdx (.var k1) (.var d) (.var uh)))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 h2 h3 ⊢
        rw [← h1, ← h2, ← h3])
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.mem ((walkJobSpec spec).cellIdx (.var k1) (.var d) (.var uh)) W_walk)
    (v0IffMP (walkHaltsForm spec W_walk mj1T qT dT mjT) _
      (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
      (v0W (.ax (walkHaltsForm spec W_walk mj1T qT dT mjT)) (by v0m) (by v0m))) ?_
  -- Initial states `W_walk[k1, 0, u1]` and `W_walk[k0, 0, u0]`
  refine v0CutW (.mem ((walkJobSpec spec).cellIdx (.var k1) .zero (.var u1)) W_walk)
    (v0_walk_init_mem spec W_walk mj1 q k1 u1 hJ1_k1 hJ1_u1) (by v0m) ?_
  refine v0CutW (.mem ((walkJobSpec spec).cellIdx (.var k0) .zero (.var u0)) W_walk)
    (v0_walk_init_mem spec W_walk mj0 q0 k0 u0 hJ1_k0 hJ1_u0) (by v0m) ?_
  -- First step of `k0`: `u0 -> u1` via `v0_walkStepBody_div8`
  refine v0LetTerm (.var q0) (z0 + 6) fun rem' hrem' => ?_
  refine v0LetTerm (.var mj0) rem' fun mja hmja => ?_
  refine v0LetTerm (.var q) mja fun q8' hq8' => ?_
  refine v0LetTerm (.var r) q8' fun r8' hr8' => ?_
  refine v0LetTerm (.var mj1) r8' fun mjb hmjb => ?_
  have hJ_rem' : (walkJobSpec spec).maxNumVar < rem' :=
    Nat.lt_trans hJ_u1 (Nat.lt_trans huh (Nat.lt_trans hz0 (Nat.lt_of_le_of_lt (Nat.le_add_right _ 6) hrem')))
  have h_div8_rem' : max (bfvBMax spec) (max (NumTerm.var u0).maxVar (NumTerm.var u1).maxVar) + 5 < rem' :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.max_lt.mpr
      ⟨Nat.lt_trans hb (Nat.lt_trans hJ_u1 (Nat.lt_trans huh hz0)),
       Nat.max_lt.mpr ⟨Nat.lt_trans hu1 (Nat.lt_trans huh hz0), Nat.lt_trans huh hz0⟩⟩) 5)
      (Nat.lt_trans (Nat.lt_succ_self (z0 + 5)) hrem')
  refine v0CutW (bfvTapDestForm spec (.var mja) (.var r8') (.var mjb))
    (v0_tapDest_transfer spec (.var mj0) (.var r) (.var mj1) (.var mja) (.var r8') (.var mjb)) (by v0m) ?_
  have hStep0 : V0ExtProof
      [.eq (.var rem') (.var q0), .lt (.var q0) (walkQ spec),
       .eq (.var mja) (.var mj0), .lt (.var mj0) (walkM spec),
       .eq (.var q8') (.var q), .lt (.var q) (walkQ spec),
       .eq (.var r8') (.var r), .lt (.var r) (numConst 8),
       .eq (.var mjb) (.var mj1), .lt (.var mj1) (walkM spec),
       .eq (.var u0) u0Expr, .lt .one (.var q0),
       .eq (.var q0) (.add (.mul (.var q) (numConst 8)) (.var r)),
       bfvTapDestForm spec (.var mja) (.var r8') (.var mjb),
       .eq (.var u1) u1Expr]
      [walkStepBody spec (.var u0) (.var u1)] :=
    v0_walkStepBody_div8 spec (.var u0) (.var u1) rem' mja q8' r8' mjb
      h_div8_rem' hmja hq8' hr8' hmjb
      (v0WL (v0_arith_eq_lt rem' (.var q0) (walkQ spec) (walkQ spec)) (by v0m))
      (v0WL (v0_arith_eq_lt mja (.var mj0) (walkM spec) (walkM spec)) (by v0m))
      (v0WL (v0_arith_eq_lt q8' (.var q) (walkQ spec) (walkQ spec)) (by v0m))
      (v0WL (v0_arith_eq_lt r8' (.var r) (numConst 8) (numConst 8)) (by v0m))
      (v0WL (v0_arith_eq_lt mjb (.var mj1) (walkM spec) (walkM spec)) (by v0m))
      (v0Arith3 (.eq (.var rem') (.var q0)) (.eq (.var mja) (.var mj0)) (.eq (.var u0) u0Expr)
        (.eq (.var u0) (.add (.mul (.var rem') (walkM spec)) (.var mja)))
        rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, u0Expr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
        (by v0m) (by v0m) (by v0m) (by v0m))
      (v0Arith2 (.eq (.var rem') (.var q0)) (.lt .one (.var q0)) (.lt .one (.var rem'))
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m))
      (v0Arith4 (.eq (.var rem') (.var q0)) (.eq (.var q8') (.var q)) (.eq (.var r8') (.var r))
        (.eq (.var q0) (.add (.mul (.var q) (numConst 8)) (.var r)))
        (.eq (.var rem') (.add (.mul (.var q8') (numConst 8)) (.var r8')))
        rfl rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 h4 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3]; exact h4)
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m))
      (v0W (.ax (bfvTapDestForm spec (.var mja) (.var r8') (.var mjb))) (by v0m) (by v0m))
      (v0Arith3 (.eq (.var q8') (.var q)) (.eq (.var mjb) (.var mj1)) (.eq (.var u1) u1Expr)
        (.eq (.var u1) (.add (.mul (.var q8') (walkM spec)) (.var mjb)))
        rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, u1Expr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
        (by v0m) (by v0m) (by v0m) (by v0m))
  refine v0CutW (walkStepBody spec (.var u0) (.var u1)) hStep0 (by v0m) ?_
  refine v0Cut1 (.lt (.var z0) (walkJobSpec spec).sTerm)
    (v0Arith2 (.eq (.var z0) .zero) (.lt (.var d) (walkS spec))
      (.lt (.var z0) (walkJobSpec spec).sTerm) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, walkJobSpec, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k0) .zero (.var u0))
      ((walkJobSpec spec).cellIdx (.var k0) (.var z0) (.var u0)))
    (v0Arith1 (.eq (.var z0) .zero)
      (.eq ((walkJobSpec spec).cellIdx (.var k0) .zero (.var u0))
        ((walkJobSpec spec).cellIdx (.var k0) (.var z0) (.var u0)))
      rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1])
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.mem ((walkJobSpec spec).cellIdx (.var k0) (.var z0) (.var u0)) W_walk)
    (v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
      (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k0) .zero (.var u0)) W_walk))
        (by v0m) (by v0m))) ?_
  refine v0CutW (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z0) .one) (.var u1)) W_walk)
    (v0_walk_step_mem spec W_walk k0 z0 u0 u1 hJ1_k0
      (Nat.lt_trans hJ1_u1 (Nat.lt_trans huh hz0))
      hJ1_u0 hJ1_u1) (by v0m) ?_
  refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z0) .one) (.var u1))
      ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u1)))
    (v0Arith1 (.eq (.var z0) .zero)
      (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z0) .one) (.var u1))
        ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u1)))
      rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1])
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add .zero .one) (.var u1)) W_walk)
    (v0IffMP _ _ (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
      (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var z0) .one) (.var u1)) W_walk))
        (by v0m) (by v0m))) ?_
  refine v0CutW (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var d) .one) (.var uh)) W_walk)
    (v0_walkHalts_shift_ind spec W_walk k1 k0 u1 uh d hJ1_k1 hk0
      (Nat.lt_trans hu0 hu1) huh hd_k1 hd_J1) (by v0m; v0step6) ?_
  refine v0Cut1 (.eq (.var k0) (.add (.mul mj0T (walkQ spec)) qOutT))
    (v0Arith3 (.eq (.var k0) k0Expr) (.eq (.var mj0) mj0T) (.eq (.var q0) qOutT)
      (.eq (.var k0) (.add (.mul mj0T (walkQ spec)) qOutT))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, k0Expr, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2, h3])
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add (.var d) .one) (.var uh))
      ((walkJobSpec spec).cellIdx (.add (.mul mj0T (walkQ spec)) qOutT) (.add dT .one)
        (.add (.mul .one (walkM spec)) mjT)))
    (v0Arith3 (.eq (.var k0) (.add (.mul mj0T (walkQ spec)) qOutT)) (.eq (.var d) dT)
      (.eq (.var uh) (.add (.mul .one (walkM spec)) mjT))
      (.eq ((walkJobSpec spec).cellIdx (.var k0) (.add (.var d) .one) (.var uh))
        ((walkJobSpec spec).cellIdx (.add (.mul mj0T (walkQ spec)) qOutT) (.add dT .one)
          (.add (.mul .one (walkM spec)) mjT)))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 h2 h3 ⊢
        rw [h1, h2, h3])
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  exact v0IffMP _ (walkHaltsForm spec W_walk mj0T qOutT (.add dT .one) mjT)
    (v0WL (v0_memCong_iff _ _ W_walk) (by v0m))
    (v0W (.ax (.mem ((walkJobSpec spec).cellIdx (.var k0) (.add (.var d) .one) (.var uh)) W_walk))
      (by v0m) (by v0m))

end PNP.VLVNLSecondOrder
