/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToVLWalkExec

/-!
# `VNC¹ ⊆ VL` Phase 2a: Stackless Iterative `BFV` Tree-Walk `DFS` Primitives

This module builds the state codec, 7-bit child-mask algebra, and modular transition primitives
for stackless iterative `BFV` tree-walk evaluation inside Cook–Nguyen's `VL`
(`VLProof = CookNguyenProof .vl`) atop `PNP.VNC1ToVLWalkExec`:

1. **Mixed-Radix `DFS` State Codec (`dfsQ3`, `dfsS`, `dfsV`, `dfsPack`):**
   Encodes `(s < Q, p < Q, vs < Q^3, mode < 3)` into `dfsPack(s, p, vs, mode) < dfsV`, where
   `mode = 0` explores downward, `mode = 1` returns `false`, and `mode = 2` returns `true`.
2. **7-Bit Child Mask & Gate Primitives (`maskAddModeForm`, `bitTestForm`, `dfsGateForm`):**
   Accumulates 7 child truth values into `newMask = ∑_{r=0}^6 b_r * 2^r < 128` and evaluates the
   10-input universal `BFV` gate schema via `bfvBindMJ` and `bitTestForm`.
3. **Endpoint Lookup, Downward Step, & Parent-Gate Pop (`dfsLookupMJ`, `dfsDownAt`, `dfsPopGateAt`):**
   Proves `V⁰` totality, functionality, introduction, and elimination for decoded `(m, j)` walk
   endpoint queries, downward (`mode = 0`) steps, and upward (`c = 6`) parent-gate pops.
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
  v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6; v0step6))

private theorem evalLen_numConst (k : Nat) (ρ L : Nat → Nat) :
    (numConst k).evalLen ρ L = k := by
  induction k with
  | zero => rfl
  | succ _ _ => simp

private theorem maxVar_numConst (k : Nat) : (numConst k).maxVar = 0 := by
  induction k with
  | zero => rfl
  | succ _ _ => simp

/-! ## Section 1: `DFS` Parameters & Mixed-Radix State Codec (`dfsPack`) -/

/-- Value-stack bound `Q^3` (`Q = 16 * a^3`). -/
def dfsQ3 (spec : BFVSpec) : NumTerm :=
  .mul (walkQ spec) (.mul (walkQ spec) (walkQ spec))

/-- Step horizon `S_dfs = 72 * a^3` for balanced binary-tree `DFS` jobs. -/
def dfsS (spec : BFVSpec) : NumTerm :=
  .mul (numConst 72) (.mul spec.aTerm (.mul spec.aTerm spec.aTerm))

/-- Per-job state bound `V_dfs = ((Q * Q) * Q^3) * 3`. -/
def dfsV (spec : BFVSpec) : NumTerm :=
  .mul (.mul (.mul (walkQ spec) (walkQ spec)) (dfsQ3 spec)) (numConst 3)

/-- Mixed-radix packing `(((s * Q + p) * Q^3 + vs) * 3 + mode)` for `(s, p, vs, mode)`. -/
def dfsPack (spec : BFVSpec) (sT pT vsT modeT : NumTerm) : NumTerm :=
  .add (.mul (.add (.mul (.add (.mul sT (walkQ spec)) pT) (dfsQ3 spec)) vsT) (numConst 3)) modeT

/-- Parameter `maxVar` bounds for `dfsQ3`, `dfsS`, and `dfsV`. -/
theorem dfsTerms_maxVar_le (spec : BFVSpec) :
    (dfsQ3 spec).maxVar ≤ bfvBMax spec ∧
    (dfsS spec).maxVar ≤ bfvBMax spec ∧
    (dfsV spec).maxVar ≤ bfvBMax spec := by
  have hp := bfvBMax_props spec
  have hT := walkTerms_maxVar_le spec
  dsimp only [dfsQ3, dfsS, dfsV, NumTerm.maxVar]
  rw [maxVar_numConst 72, maxVar_numConst 3]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- `dfsQ3`, `dfsS`, and `dfsV` preserve absence of string variable `Z`. -/
theorem dfsTerms_hasStrVar (spec : BFVSpec) (Z : Nat) (hZ : spec.hasStrVar Z = false) :
    (dfsQ3 spec).hasStrVar Z = false ∧
    (dfsS spec).hasStrVar Z = false ∧
    (dfsV spec).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  dsimp only [dfsQ3, dfsS, dfsV, NumTerm.hasStrVar]
  simp [hA, hQ, numConst_hasStrVar]

/-- `V⁰` upper bound `dfsPack spec s p vs mode < dfsV spec` from component bounds. -/
def v0_dfsPack_lt (spec : BFVSpec) (sT pT vsT modeT : NumTerm) :
    V0ExtProof [.lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3)]
      [.lt (dfsPack spec sT pT vsT modeT) (dfsV spec)] := by
  let sp := NumTerm.add (.mul sT (walkQ spec)) pT
  let spv := NumTerm.add (.mul sp (dfsQ3 spec)) vsT
  refine v0CutW (.lt sp (.mul (walkQ spec) (walkQ spec)))
    (v0_pair_lt sT pT (walkQ spec) (walkQ spec)) (by v0m) ?_
  refine v0CutW (.lt spv (.mul (.mul (walkQ spec) (walkQ spec)) (dfsQ3 spec)))
    (v0_pair_lt sp vsT (.mul (walkQ spec) (walkQ spec)) (dfsQ3 spec)) (by v0m) ?_
  exact v0WL (v0_pair_lt spv modeT (.mul (.mul (walkQ spec) (walkQ spec)) (dfsQ3 spec)) (numConst 3))
    (by v0m)

/-- `V⁰` mixed-radix decoder for `uT < dfsV spec`: introduces fresh variables `s, p, vs, mode`
above `bound` with `s < Q, p < Q, vs < Q^3, mode < 3` and `uT = dfsPack spec s p vs mode`. -/
def v0_dfsPack_decode_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (uT : NumTerm) (bound : Nat)
    (h : ∀ s p vs mode : Nat,
      bound < s → s < p → p < vs → vs < mode →
      V0ExtProof (.lt (.var s) (walkQ spec) :: .lt (.var p) (walkQ spec) ::
        .lt (.var vs) (dfsQ3 spec) :: .lt (.var mode) (numConst 3) ::
        .eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode)) :: Γ) Δ) :
    V0ExtProof (.lt uT (dfsV spec) :: Γ) Δ := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  let QQ := NumTerm.mul (walkQ spec) (walkQ spec)
  let QQQ3 := NumTerm.mul QQ (dfsQ3 spec)
  -- Layer 1: `uT = q1 * 3 + mode` (`q1 < QQQ3, mode < 3`)
  let q10 := max uT.maxVar (max QQQ3.maxVar (numConst 3).maxVar) + 1
  let m0 := q10 + 1
  refine v0CutW (.bEx q10 QQQ3 (.bEx m0 (numConst 3)
      (.eq uT (.add (.mul (.var q10) (numConst 3)) (.var m0)))))
    (v0_pair_decode uT QQQ3 (numConst 3)) (by v0m) ?_
  refine v0BExElimBnd q10 QQQ3 _ (max bound m0 + 1)
    (fun q1 => .bEx m0 (numConst 3) (.eq uT (.add (.mul (.var q1) (numConst 3)) (.var m0))))
    (fun q1 _ => ⟨fun ρ L _ => by
        have h1 : evalSub (updateEnv NumTerm.var q10 (.var q1)) ρ L (numConst 3) = 3 :=
          evalLen_numConst 3 _ L
        exact h1.trans (evalLen_numConst 3 ρ L).symm,
      fun sm ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var q10 (.var q1)) m0 sm
        let eR := updateEnv NumTerm.var m0 sm
        have hu := evalSub_congr_maxVar eL eR ρ L uT fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [m0, q10]; omega),
            updateEnv_ne _ _ (by dsimp only [q10]; omega),
            updateEnv_ne _ _ (by dsimp only [m0, q10]; omega)]
        have hcL : evalSub eL ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
        have hcR : evalSub eR ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
        show evalSub eL ρ L uT = (eL q10).evalLen ρ L * evalSub eL ρ L (numConst 3) + (eL m0).evalLen ρ L ↔
          evalSub eR ρ L uT = (eR q1).evalLen ρ L * evalSub eR ρ L (numConst 3) + (eR m0).evalLen ρ L
        dsimp only [eL, eR] at hu ⊢
        rw [hu, hcL, hcR, updateEnv_ne _ _ (by dsimp only [m0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun q1 hq1 => v0SwapL _ _ ?_
  refine v0BExElimBnd m0 (numConst 3) _ (q1 + 1)
    (fun mode1 => .eq uT (.add (.mul (.var q1) (numConst 3)) (.var mode1)))
    (fun mode1 _ ρ L _ => by
      have hu := evalSub_upd_fresh m0 (t := uT) (by dsimp only [m0, q10]; omega) (.var mode1) ρ L
      have hc1 : evalSub (updateEnv NumTerm.var m0 (.var mode1)) ρ L (numConst 3) = 3 :=
        evalLen_numConst 3 _ L
      have hc2 : evalSub NumTerm.var ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
      show evalSub (updateEnv NumTerm.var m0 (.var mode1)) ρ L uT =
          (updateEnv NumTerm.var m0 (.var mode1) q1).evalLen ρ L *
            evalSub (updateEnv NumTerm.var m0 (.var mode1)) ρ L (numConst 3) +
            (updateEnv NumTerm.var m0 (.var mode1) m0).evalLen ρ L ↔
        evalSub NumTerm.var ρ L uT =
          (NumTerm.var q1).evalLen ρ L * evalSub NumTerm.var ρ L (numConst 3) +
            (NumTerm.var mode1).evalLen ρ L
      rw [hu, hc1, hc2, updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun mode1 hmode1 => ?_
  -- Layer 2: `q1 = q2 * Q3 + vs1` (`q2 < QQ, vs1 < Q3`)
  let q20 := max (NumTerm.var q1).maxVar (max QQ.maxVar (dfsQ3 spec).maxVar) + 1
  let vs0 := q20 + 1
  refine v0CutW (.bEx q20 QQ (.bEx vs0 (dfsQ3 spec)
      (.eq (.var q1) (.add (.mul (.var q20) (dfsQ3 spec)) (.var vs0)))))
    (v0_pair_decode (.var q1) QQ (dfsQ3 spec)) (by v0m) ?_
  refine v0BExElimBnd q20 QQ _ (max mode1 vs0 + 1)
    (fun q2 => .bEx vs0 (dfsQ3 spec) (.eq (.var q1) (.add (.mul (.var q2) (dfsQ3 spec)) (.var vs0))))
    (fun q2 _ => ⟨fun ρ L _ => evalSub_upd_fresh q20 (t := dfsQ3 spec)
        (by dsimp only [q20]; omega) (.var q2) ρ L,
      fun svs ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var q20 (.var q2)) vs0 svs
        let eR := updateEnv NumTerm.var vs0 svs
        have hQ3 := evalSub_congr_maxVar eL eR ρ L (dfsQ3 spec) fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [vs0, q20]; omega),
            updateEnv_ne _ _ (by dsimp only [q20]; omega),
            updateEnv_ne _ _ (by dsimp only [vs0, q20]; omega)]
        show (eL q1).evalLen ρ L = (eL q20).evalLen ρ L * evalSub eL ρ L (dfsQ3 spec) + (eL vs0).evalLen ρ L ↔
          (eR q1).evalLen ρ L = (eR q2).evalLen ρ L * evalSub eR ρ L (dfsQ3 spec) + (eR vs0).evalLen ρ L
        dsimp only [eL, eR] at hQ3 ⊢
        rw [hQ3, updateEnv_ne _ _ (by dsimp only [vs0, q20, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [q20, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [vs0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [vs0, q20, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun q2 hq2 => v0SwapL _ _ ?_
  refine v0BExElimBnd vs0 (dfsQ3 spec) _ (q2 + 1)
    (fun vs1 => .eq (.var q1) (.add (.mul (.var q2) (dfsQ3 spec)) (.var vs1)))
    (fun vs1 _ ρ L _ => by
      have hQ3 := evalSub_upd_fresh vs0 (t := dfsQ3 spec) (by dsimp only [vs0, q20]; omega) (.var vs1) ρ L
      show (updateEnv NumTerm.var vs0 (.var vs1) q1).evalLen ρ L =
          (updateEnv NumTerm.var vs0 (.var vs1) q2).evalLen ρ L *
            evalSub (updateEnv NumTerm.var vs0 (.var vs1)) ρ L (dfsQ3 spec) +
            (updateEnv NumTerm.var vs0 (.var vs1) vs0).evalLen ρ L ↔ _
      rw [hQ3, updateEnv_ne _ _ (by dsimp only [vs0, q20, NumTerm.maxVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun vs1 hvs1 => ?_
  -- Layer 3: `q2 = s * Q + p` (`s < Q, p < Q`), then rename `(vs1, mode1)` above `p`
  let s0 := max (NumTerm.var q2).maxVar (max (walkQ spec).maxVar (walkQ spec).maxVar) + 1
  let p0 := s0 + 1
  refine v0CutW (.bEx s0 (walkQ spec) (.bEx p0 (walkQ spec)
      (.eq (.var q2) (.add (.mul (.var s0) (walkQ spec)) (.var p0)))))
    (v0_pair_decode (.var q2) (walkQ spec) (walkQ spec)) (by v0m) ?_
  refine v0BExElimBnd s0 (walkQ spec) _ (max vs1 p0 + 1)
    (fun s => .bEx p0 (walkQ spec) (.eq (.var q2) (.add (.mul (.var s) (walkQ spec)) (.var p0))))
    (fun s _ => ⟨fun ρ L _ => evalSub_upd_fresh s0 (t := walkQ spec)
        (by dsimp only [s0]; omega) (.var s) ρ L,
      fun sp ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var s0 (.var s)) p0 sp
        let eR := updateEnv NumTerm.var p0 sp
        have hQ := evalSub_congr_maxVar eL eR ρ L (walkQ spec) fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [p0, s0]; omega),
            updateEnv_ne _ _ (by dsimp only [s0]; omega),
            updateEnv_ne _ _ (by dsimp only [p0, s0]; omega)]
        show (eL q2).evalLen ρ L = (eL s0).evalLen ρ L * evalSub eL ρ L (walkQ spec) + (eL p0).evalLen ρ L ↔
          (eR q2).evalLen ρ L = (eR s).evalLen ρ L * evalSub eR ρ L (walkQ spec) + (eR p0).evalLen ρ L
        dsimp only [eL, eR] at hQ ⊢
        rw [hQ, updateEnv_ne _ _ (by dsimp only [p0, s0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [s0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [p0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [p0, s0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun s hs => v0SwapL _ _ ?_
  refine v0BExElimBnd p0 (walkQ spec) _ (s + 1)
    (fun p => .eq (.var q2) (.add (.mul (.var s) (walkQ spec)) (.var p)))
    (fun p _ ρ L _ => by
      have hQ := evalSub_upd_fresh p0 (t := walkQ spec) (by dsimp only [p0, s0]; omega) (.var p) ρ L
      show (updateEnv NumTerm.var p0 (.var p) q2).evalLen ρ L =
          (updateEnv NumTerm.var p0 (.var p) s).evalLen ρ L *
            evalSub (updateEnv NumTerm.var p0 (.var p)) ρ L (walkQ spec) +
            (updateEnv NumTerm.var p0 (.var p) p0).evalLen ρ L ↔ _
      rw [hQ, updateEnv_ne _ _ (by dsimp only [p0, s0, NumTerm.maxVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun p hp => ?_
  refine v0LetTerm (.var vs1) p fun vs hvs => ?_
  refine v0LetTerm (.var mode1) vs fun mode hmode => ?_
  refine v0Cut1 (.lt (.var vs) (dfsQ3 spec))
    (v0Arith2 (.eq (.var vs) (.var vs1)) (.lt (.var vs1) (dfsQ3 spec)) (.lt (.var vs) (dfsQ3 spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var mode) (numConst 3))
    (v0Arith2 (.eq (.var mode) (.var mode1)) (.lt (.var mode1) (numConst 3))
      (.lt (.var mode) (numConst 3)) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.var q1)
      (.add (.mul (.add (.mul (.var s) (walkQ spec)) (.var p)) (dfsQ3 spec)) (.var vs)))
    (v0Arith3 (.eq (.var q1) (.add (.mul (.var q2) (dfsQ3 spec)) (.var vs1)))
      (.eq (.var q2) (.add (.mul (.var s) (walkQ spec)) (.var p)))
      (.eq (.var vs) (.var vs1))
      (.eq (.var q1)
        (.add (.mul (.add (.mul (.var s) (walkQ spec)) (.var p)) (dfsQ3 spec)) (.var vs)))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2, h3])
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode)))
    (v0Arith3 (.eq uT (.add (.mul (.var q1) (numConst 3)) (.var mode1)))
      (.eq (.var q1)
        (.add (.mul (.add (.mul (.var s) (walkQ spec)) (.var p)) (dfsQ3 spec)) (.var vs)))
      (.eq (.var mode) (.var mode1))
      (.eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode)))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, dfsPack, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2, h3])
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  exact v0WL (h s p vs mode (by omega) (by omega) hvs hmode) (by v0m)

/-- `V⁰` injectivity of `dfsPack` under component bounds. -/
def v0_dfsPack_inj (spec : BFVSpec) (s₁ p₁ vs₁ m₁ s₂ p₂ vs₂ m₂ : NumTerm) :
    V0ExtProof [.lt p₁ (walkQ spec), .lt vs₁ (dfsQ3 spec), .lt m₁ (numConst 3),
      .lt p₂ (walkQ spec), .lt vs₂ (dfsQ3 spec), .lt m₂ (numConst 3),
      .eq (dfsPack spec s₁ p₁ vs₁ m₁) (dfsPack spec s₂ p₂ vs₂ m₂)]
      [.and (.eq s₁ s₂) (.and (.eq p₁ p₂) (.and (.eq vs₁ vs₂) (.eq m₁ m₂)))] := by
  let sp1 := NumTerm.add (.mul s₁ (walkQ spec)) p₁
  let sp2 := NumTerm.add (.mul s₂ (walkQ spec)) p₂
  let spv1 := NumTerm.add (.mul sp1 (dfsQ3 spec)) vs₁
  let spv2 := NumTerm.add (.mul sp2 (dfsQ3 spec)) vs₂
  refine v0CutW (.and (.eq spv1 spv2) (.eq m₁ m₂))
    (v0_divMod_unique spv1 m₁ spv2 m₂ (numConst 3)) (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0CutW (.and (.eq sp1 sp2) (.eq vs₁ vs₂))
    (v0_divMod_unique sp1 vs₁ sp2 vs₂ (dfsQ3 spec)) (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0CutW (.and (.eq s₁ s₂) (.eq p₁ p₂))
    (v0_divMod_unique s₁ p₁ s₂ p₂ (walkQ spec)) (by v0m) ?_
  refine v0AndL _ _ ?_
  exact .andR _ _ (v0W (.ax (.eq s₁ s₂)) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (.eq p₁ p₂)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (.eq vs₁ vs₂)) (by v0m) (by v0m))
        (v0W (.ax (.eq m₁ m₂)) (by v0m) (by v0m))))

/-! ## Section 2: 7-Bit Child Mask Update & Gate Primitives (`maskAddModeForm`, `bitTestForm`, `dfsGateForm`) -/

/-- Quantifier-free child-mask update `maskAddModeForm modeT cT oldMaskT newMaskT`:
when `modeT = 1` (`false`), `newMaskT = oldMaskT`; when `modeT = 2` (`true`), adds `2^cT` for
`cT < 7` (and `0` if `7 ≤ cT`). -/
def maskAddModeForm (modeT cT oldMaskT newMaskT : NumTerm) : SigmaB0Form :=
  .or (.and (.eq modeT .one) (.eq newMaskT oldMaskT))
    (.and (.eq modeT (numConst 2))
      (.or (.and (.le (numConst 7) cT) (.eq newMaskT oldMaskT))
        (tapOr7 fun r =>
          .and (.eq cT (numConst r.val))
               (.eq newMaskT (.add oldMaskT (numConst (2 ^ r.val)))))))

/-- `maskAddModeForm` preserves absence of string variable `Z`. -/
theorem maskAddModeForm_hasStrVar (modeT cT oldMaskT newMaskT : NumTerm) (Z : Nat)
    (hm : modeT.hasStrVar Z = false) (hc : cT.hasStrVar Z = false)
    (ho : oldMaskT.hasStrVar Z = false) (hn : newMaskT.hasStrVar Z = false) :
    (maskAddModeForm modeT cT oldMaskT newMaskT).hasStrVar Z = false := by
  dsimp only [maskAddModeForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [tapOr7_hasStrVar _ Z fun r => by
    dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    simp [hc, ho, hn, numConst_hasStrVar]]
  simp [hm, hc, ho, hn, numConst_hasStrVar]

/-- `SameArithShapeEnv` congruence for `maskAddModeForm`. -/
theorem sameArithShapeEnv_maskAddMode {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {m₁ c₁ om₁ nm₁ m₂ c₂ om₂ nm₂ : NumTerm}
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂)
    (hom : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L om₁ = evalSub s₂ ρ L om₂)
    (hnm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nm₁ = evalSub s₂ ρ L nm₂) :
    SameArithShapeEnv C s₁ s₂
      (maskAddModeForm m₁ c₁ om₁ nm₁)
      (maskAddModeForm m₂ c₂ om₂ nm₂) := by
  refine ⟨⟨fun ρ L hC => by
      show evalSub s₁ ρ L m₁ = 1 ↔ evalSub s₂ ρ L m₂ = 1; rw [hm ρ L hC],
    fun ρ L hC => by
      show evalSub s₁ ρ L nm₁ = evalSub s₁ ρ L om₁ ↔ evalSub s₂ ρ L nm₂ = evalSub s₂ ρ L om₂
      rw [hnm ρ L hC, hom ρ L hC]⟩,
    ⟨fun ρ L hC => by
      have k1 : evalSub s₁ ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
      have k2 : evalSub s₂ ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
      show evalSub s₁ ρ L m₁ = evalSub s₁ ρ L (numConst 2) ↔
        evalSub s₂ ρ L m₂ = evalSub s₂ ρ L (numConst 2)
      rw [k1, k2, hm ρ L hC],
    ⟨⟨fun ρ L hC => by
        have k1 : evalSub s₁ ρ L (numConst 7) = 7 := evalLen_numConst 7 _ L
        have k2 : evalSub s₂ ρ L (numConst 7) = 7 := evalLen_numConst 7 _ L
        show evalSub s₁ ρ L (numConst 7) ≤ evalSub s₁ ρ L c₁ ↔
          evalSub s₂ ρ L (numConst 7) ≤ evalSub s₂ ρ L c₂
        rw [k1, k2, hc ρ L hC],
      fun ρ L hC => by
        show evalSub s₁ ρ L nm₁ = evalSub s₁ ρ L om₁ ↔ evalSub s₂ ρ L nm₂ = evalSub s₂ ρ L om₂
        rw [hnm ρ L hC, hom ρ L hC]⟩,
     sameArithShapeEnv_tapOr7 fun r => ⟨fun ρ L hC => by
        have k1 : evalSub s₁ ρ L (numConst r.val) = r.val := evalLen_numConst r.val _ L
        have k2 : evalSub s₂ ρ L (numConst r.val) = r.val := evalLen_numConst r.val _ L
        show evalSub s₁ ρ L c₁ = evalSub s₁ ρ L (numConst r.val) ↔
          evalSub s₂ ρ L c₂ = evalSub s₂ ρ L (numConst r.val)
        rw [k1, k2, hc ρ L hC],
      fun ρ L hC => by
        have k1 : evalSub s₁ ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
        have k2 : evalSub s₂ ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
        show evalSub s₁ ρ L nm₁ = evalSub s₁ ρ L om₁ + evalSub s₁ ρ L (numConst (2 ^ r.val)) ↔
          evalSub s₂ ρ L nm₂ = evalSub s₂ ρ L om₂ + evalSub s₂ ρ L (numConst (2 ^ r.val))
        rw [k1, k2, hnm ρ L hC, hom ρ L hC]⟩⟩⟩⟩

/-- Totality of `maskAddModeForm`: for `1 ≤ mode < 3` and `oldMask < 512`, there exists
`newMask < 1024` satisfying `maskAddModeForm mode c oldMask (.var nmV)`. -/
def v0_maskAddMode_tot (modeT cT oldMaskT : NumTerm) :
    let nmV := max modeT.maxVar (max cT.maxVar oldMaskT.maxVar) + 1
    V0ExtProof [.le .one modeT, .lt modeT (numConst 3), .lt oldMaskT (numConst 512)]
      [.bEx nmV (numConst 1024) (maskAddModeForm modeT cT oldMaskT (.var nmV))] := by
  let nmV := max modeT.maxVar (max cT.maxVar oldMaskT.maxVar) + 1
  have witNM : ∀ {Γ : List SigmaB0Form} (nmT : NumTerm),
      V0ExtProof Γ [.lt nmT (numConst 1024)] →
      V0ExtProof Γ [maskAddModeForm modeT cT oldMaskT nmT] →
      V0ExtProof Γ [.bEx nmV (numConst 1024) (maskAddModeForm modeT cT oldMaskT (.var nmV))] :=
    fun nmT hLt hBody =>
      v0BExWit nmV (numConst 1024) nmT
        (maskAddModeForm modeT cT oldMaskT (.var nmV))
        (maskAddModeForm modeT cT oldMaskT nmT)
        (sameArithShapeEnv_maskAddMode
          (fun ρ L _ => evalSub_upd_fresh nmV (t := modeT) (by dsimp only [nmV]; omega) nmT ρ L)
          (fun ρ L _ => evalSub_upd_fresh nmV (t := cT) (by dsimp only [nmV]; omega) nmT ρ L)
          (fun ρ L _ => evalSub_upd_fresh nmV (t := oldMaskT) (by dsimp only [nmV]; omega) nmT ρ L)
          (fun ρ L _ => by
            show (updateEnv NumTerm.var nmV nmT nmV).evalLen ρ L = nmT.evalLen ρ L
            rw [updateEnv_same]))
        hLt hBody
  refine v0ArithOr (.le modeT .one) (.le (numConst 2) modeT) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, evalLen_numConst, NumTerm.evalLen]
      exact (Nat.lt_or_ge 1 (modeT.evalLen ρ L)).symm.imp decide_eq_true decide_eq_true) ?_ ?_
  · refine v0Cut1 (.eq modeT .one)
      (v0Arith2 (.le modeT .one) (.le .one modeT) (.eq modeT .one) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.lt oldMaskT (numConst 1024))
      (v0Arith1 (.lt oldMaskT (numConst 512)) (.lt oldMaskT (numConst 1024)) rfl rfl
        (fun ρ L h1 => by
          dsimp only [satArithAtomP] at h1 ⊢
          rw [evalLen_numConst] at h1 ⊢; omega)
        (by v0m) (by v0m)) ?_
    exact witNM oldMaskT
      (v0W (.ax (.lt oldMaskT (numConst 1024))) (by v0m) (by v0m))
      (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.eq modeT .one)) (by v0m) (by v0m))
        (v0WL (v0ArithTrue (.eq oldMaskT oldMaskT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))
  · refine v0Cut1 (.eq modeT (numConst 2))
      (v0Arith2 (.le (numConst 2) modeT) (.lt modeT (numConst 3)) (.eq modeT (numConst 2))
        rfl rfl rfl
        (fun ρ L h1 h2 => by
          dsimp only [satArithAtomP] at h1 h2 ⊢
          rw [evalLen_numConst] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)) ?_
    refine v0ArithOr (.le (numConst 7) cT) (.lt cT (numConst 7)) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom, evalLen_numConst]
        exact (Nat.lt_or_ge (cT.evalLen ρ L) 7).symm.imp decide_eq_true decide_eq_true) ?_ ?_
    · refine v0Cut1 (.lt oldMaskT (numConst 1024))
        (v0Arith1 (.lt oldMaskT (numConst 512)) (.lt oldMaskT (numConst 1024)) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP] at h1 ⊢
            rw [evalLen_numConst] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
      exact witNM oldMaskT
        (v0W (.ax (.lt oldMaskT (numConst 1024))) (by v0m) (by v0m))
        (.orR₂ _ _ (.andR _ _
          (v0W (.ax (.eq modeT (numConst 2))) (by v0m) (by v0m))
          (.orR₁ _ _ (.andR _ _
            (v0W (.ax (.le (numConst 7) cT)) (by v0m) (by v0m))
            (v0WL (v0ArithTrue (.eq oldMaskT oldMaskT) rfl fun _ _ => by simp [satArithAtom])
              v0MemNil)))))
    · refine v0_lt7_cases cT fun r => ?_
      let nmExpr := NumTerm.add oldMaskT (numConst (2 ^ r.val))
      refine v0Cut1 (.lt nmExpr (numConst 1024))
        (v0Arith1 (.lt oldMaskT (numConst 512)) (.lt nmExpr (numConst 1024)) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP, nmExpr, NumTerm.evalLen] at h1 ⊢
            rw [evalLen_numConst] at h1
            rw [evalLen_numConst, evalLen_numConst]
            have hr := r.isLt
            have hp2 : 2 ^ r.val ≤ 64 := by
              have : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
                  r.val = 4 ∨ r.val = 5 ∨ r.val = 6 := by omega
              rcases this with h | h | h | h | h | h | h <;> rw [h] <;> omega
            omega)
          (by v0m) (by v0m)) ?_
      exact witNM nmExpr
        (v0W (.ax (.lt nmExpr (numConst 1024))) (by v0m) (by v0m))
        (.orR₂ _ _ (.andR _ _
          (v0W (.ax (.eq modeT (numConst 2))) (by v0m) (by v0m))
          (.orR₂ _ _ (v0_tapOr7_intro _ r (.andR _ _
            (v0W (.ax (.eq cT (numConst r.val))) (by v0m) (by v0m))
            (v0WL (v0ArithTrue (.eq nmExpr nmExpr) rfl fun _ _ => by simp [satArithAtom])
              v0MemNil))))))

/-- Functionality of `maskAddModeForm` in `V⁰`. -/
def v0_maskAddMode_fun (modeT cT oldMaskT nm₁ nm₂ : NumTerm) :
    V0ExtProof [maskAddModeForm modeT cT oldMaskT nm₁,
      maskAddModeForm modeT cT oldMaskT nm₂]
      [.eq nm₁ nm₂] := by
  dsimp only [maskAddModeForm]
  refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
  · -- `nm₁` in `mode = 1`
    refine v0WL (Γ := [.or (.and (.eq modeT .one) (.eq nm₂ oldMaskT)) _,
        .eq modeT .one, .eq nm₁ oldMaskT]) ?_ (by v0m)
    refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
    · exact v0Arith2 (.eq nm₁ oldMaskT) (.eq nm₂ oldMaskT) (.eq nm₁ nm₂) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)
    · exact v0ArithBot2 (.eq modeT .one) (.eq modeT (numConst 2)) rfl rfl
        (fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2
          rw [evalLen_numConst] at h2; omega)
        (by v0m) (by v0m)
  · -- `nm₁` in `mode = 2`
    let sub2 (nm : NumTerm) := SigmaB0Form.or (.and (.le (numConst 7) cT) (.eq nm oldMaskT))
      (tapOr7 fun r => .and (.eq cT (numConst r.val)) (.eq nm (.add oldMaskT (numConst (2 ^ r.val)))))
    refine v0WL (Γ := [.or (.and (.eq modeT .one) (.eq nm₂ oldMaskT))
          (.and (.eq modeT (numConst 2)) (sub2 nm₂)),
        .eq modeT (numConst 2), sub2 nm₁]) ?_ (by v0m)
    refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
    · exact v0ArithBot2 (.eq modeT .one) (.eq modeT (numConst 2)) rfl rfl
        (fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2
          rw [evalLen_numConst] at h2; omega)
        (by v0m) (by v0m)
    · refine v0WL (Γ := [sub2 nm₁, sub2 nm₂]) ?_ (by v0m)
      dsimp only [sub2]
      refine .orL _ _ (v0AndL _ _ ?_) ?_
      · refine v0WL (Γ := [.or (.and (.le (numConst 7) cT) (.eq nm₂ oldMaskT)) _,
            .le (numConst 7) cT, .eq nm₁ oldMaskT]) ?_ (by v0m)
        refine .orL _ _ (v0AndL _ _ ?_) ?_
        · exact v0Arith2 (.eq nm₁ oldMaskT) (.eq nm₂ oldMaskT) (.eq nm₁ nm₂) rfl rfl rfl
            (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
            (by v0m) (by v0m) (by v0m)
        · refine v0_tapOr7_elim _ fun r => v0AndL _ _ ?_
          exact v0ArithBot2 (.le (numConst 7) cT) (.eq cT (numConst r.val)) rfl rfl
            (fun ρ L h1 h2 => by
              dsimp only [satArithAtomP] at h1 h2
              rw [evalLen_numConst] at h1; rw [evalLen_numConst] at h2
              have := r.isLt; omega)
            (by v0m) (by v0m)
      · refine v0_tapOr7_elim _ fun r₁ => v0AndL _ _ ?_
        refine v0WL (Γ := [.or (.and (.le (numConst 7) cT) (.eq nm₂ oldMaskT)) _,
            .eq cT (numConst r₁.val), .eq nm₁ (.add oldMaskT (numConst (2 ^ r₁.val)))]) ?_ (by v0m)
        refine .orL _ _ (v0AndL _ _ ?_) ?_
        · exact v0ArithBot2 (.le (numConst 7) cT) (.eq cT (numConst r₁.val)) rfl rfl
            (fun ρ L h1 h2 => by
              dsimp only [satArithAtomP] at h1 h2
              rw [evalLen_numConst] at h1; rw [evalLen_numConst] at h2
              have := r₁.isLt; omega)
            (by v0m) (by v0m)
        · refine v0_tapOr7_elim _ fun r₂ => v0AndL _ _ ?_
          by_cases hrEq : r₁ = r₂
          · subst hrEq
            exact v0Arith2 (.eq nm₁ (.add oldMaskT (numConst (2 ^ r₁.val))))
              (.eq nm₂ (.add oldMaskT (numConst (2 ^ r₁.val)))) (.eq nm₁ nm₂) rfl rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
              (by v0m) (by v0m) (by v0m)
          · exact v0ArithBot2 (.eq cT (numConst r₁.val)) (.eq cT (numConst r₂.val)) rfl rfl
              (fun ρ L h1 h2 => by
                dsimp only [satArithAtomP] at h1 h2
                rw [evalLen_numConst] at h1; rw [evalLen_numConst] at h2
                exact hrEq (Fin.ext (h1.symm.trans h2)))
              (by v0m) (by v0m)

/-- Tests whether bit `r : Fin 7` of `maskT < 1024` is `1` (`maskT = (hi * 2 + 1) * 2^r + lo`
with `hi < 512, lo < 2^r`). -/
def bitTestForm (r : Fin 7) (maskT : NumTerm) : SigmaB0Form :=
  let hiV := maskT.maxVar + 1
  let loV := hiV + 1
  .bEx hiV (numConst 512)
    (.bEx loV (numConst (2 ^ r.val))
      (.eq maskT (.add (.mul (.add (.mul (.var hiV) (numConst 2)) .one)
        (numConst (2 ^ r.val))) (.var loV))))

/-- `bitTestForm` preserves absence of string variable `Z`. -/
theorem bitTestForm_hasStrVar (r : Fin 7) (maskT : NumTerm) (Z : Nat)
    (hm : maskT.hasStrVar Z = false) :
    (bitTestForm r maskT).hasStrVar Z = false := by
  dsimp only [bitTestForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hm, numConst_hasStrVar]

/-- `SameArithShapeEnv` congruence for `bitTestForm`. -/
theorem sameArithShapeEnv_bitTest {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (r : Fin 7) {m₁ m₂ : NumTerm}
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂ (bitTestForm r m₁) (bitTestForm r m₂) := by
  let h1 := m₁.maxVar + 1; let l1 := h1 + 1
  let h2 := m₂.maxVar + 1; let l2 := h2 + 1
  refine ⟨fun ρ L _ => by
      have c1 : evalSub s₁ ρ L (numConst 512) = 512 := evalLen_numConst 512 _ L
      have c2 : evalSub s₂ ρ L (numConst 512) = 512 := evalLen_numConst 512 _ L
      exact c1.trans c2.symm,
    fun shi => ⟨fun ρ L _ => by
      have c1 : evalSub (updateEnv s₁ h1 shi) ρ L (numConst (2 ^ r.val)) = 2 ^ r.val :=
        evalLen_numConst _ _ L
      have c2 : evalSub (updateEnv s₂ h2 shi) ρ L (numConst (2 ^ r.val)) = 2 ^ r.val :=
        evalLen_numConst _ _ L
      exact c1.trans c2.symm,
    fun slo ρ L hC => by
      let e1 := updateEnv (updateEnv s₁ h1 shi) l1 slo
      let e2 := updateEnv (updateEnv s₂ h2 shi) l2 slo
      have hm1 := evalSub_congr_maxVar e1 s₁ ρ L m₁ fun y hy => by
        dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [l1, h1]; omega),
          updateEnv_ne _ _ (by dsimp only [h1]; omega)]
      have hm2 := evalSub_congr_maxVar e2 s₂ ρ L m₂ fun y hy => by
        dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [l2, h2]; omega),
          updateEnv_ne _ _ (by dsimp only [h2]; omega)]
      have k2_1 : evalSub e1 ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
      have k2_2 : evalSub e2 ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
      have kr_1 : evalSub e1 ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
      have kr_2 : evalSub e2 ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
      show evalSub e1 ρ L m₁ =
          ((e1 h1).evalLen ρ L * evalSub e1 ρ L (numConst 2) + 1) *
            evalSub e1 ρ L (numConst (2 ^ r.val)) + (e1 l1).evalLen ρ L ↔
        evalSub e2 ρ L m₂ =
          ((e2 h2).evalLen ρ L * evalSub e2 ρ L (numConst 2) + 1) *
            evalSub e2 ρ L (numConst (2 ^ r.val)) + (e2 l2).evalLen ρ L
      rw [hm1, hm2, k2_1, k2_2, kr_1, kr_2,
          show e1 h1 = shi by dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [l1, h1]; omega), updateEnv_same],
          show e2 h2 = shi by dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [l2, h2]; omega), updateEnv_same],
          show e1 l1 = slo from updateEnv_same _ _ _,
          show e2 l2 = slo from updateEnv_same _ _ _,
          hm ρ L hC]⟩⟩

/-- Weighted binary sum `b₀ + 2*b₁ + 4*b₂ + 8*b₃ + 16*b₄ + 32*b₅ + 64*b₆`. -/
def mask7Expr (b0 b1 b2 b3 b4 b5 b6 : NumTerm) : NumTerm :=
  .add b0 (.add (.mul (numConst 2) b1)
    (.add (.mul (numConst 4) b2)
      (.add (.mul (numConst 8) b3)
        (.add (.mul (numConst 16) b4)
          (.add (.mul (numConst 32) b5) (.mul (numConst 64) b6))))))

private def mask7HiLo (r : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : NumTerm) : NumTerm × NumTerm :=
  match r.val with
  | 0 =>
    (.add b1 (.add (.mul (numConst 2) b2) (.add (.mul (numConst 4) b3)
       (.add (.mul (numConst 8) b4) (.add (.mul (numConst 16) b5) (.mul (numConst 32) b6))))),
     .zero)
  | 1 =>
    (.add b2 (.add (.mul (numConst 2) b3) (.add (.mul (numConst 4) b4)
       (.add (.mul (numConst 8) b5) (.mul (numConst 16) b6)))),
     b0)
  | 2 =>
    (.add b3 (.add (.mul (numConst 2) b4) (.add (.mul (numConst 4) b5) (.mul (numConst 8) b6))),
     .add b0 (.mul (numConst 2) b1))
  | 3 =>
    (.add b4 (.add (.mul (numConst 2) b5) (.mul (numConst 4) b6)),
     .add b0 (.add (.mul (numConst 2) b1) (.mul (numConst 4) b2)))
  | 4 =>
    (.add b5 (.mul (numConst 2) b6),
     .add b0 (.add (.mul (numConst 2) b1) (.add (.mul (numConst 4) b2) (.mul (numConst 8) b3))))
  | 5 =>
    (b6,
     .add b0 (.add (.mul (numConst 2) b1) (.add (.mul (numConst 4) b2)
       (.add (.mul (numConst 8) b3) (.mul (numConst 16) b4)))))
  | _ =>
    (.zero,
     .add b0 (.add (.mul (numConst 2) b1) (.add (.mul (numConst 4) b2)
       (.add (.mul (numConst 8) b3) (.add (.mul (numConst 16) b4) (.mul (numConst 32) b5))))))

private def mask7Pick (r : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : NumTerm) : NumTerm :=
  match r.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6

private theorem mask7Pick_eval (r : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : NumTerm) (ρ L : Nat → Nat) :
    (mask7Pick r b0 b1 b2 b3 b4 b5 b6).evalLen ρ L =
      match r.val with
      | 0 => b0.evalLen ρ L | 1 => b1.evalLen ρ L | 2 => b2.evalLen ρ L
      | 3 => b3.evalLen ρ L | 4 => b4.evalLen ρ L | 5 => b5.evalLen ρ L
      | _ => b6.evalLen ρ L := by
  rcases r with ⟨rv, hrv⟩
  have hrc : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem mask7_bit_forward (r : Fin 7) (m hi lo b0 b1 b2 b3 b4 b5 b6 : Nat)
    (h1 : m = (hi * 2 + 1) * 2 ^ r.val + lo) (hlo : lo < 2 ^ r.val)
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2) (hb3 : b3 < 2)
    (hb4 : b4 < 2) (hb5 : b5 < 2) (hb6 : b6 < 2)
    (h2 : m = b0 + (2 * b1 + (4 * b2 + (8 * b3 + (16 * b4 + (32 * b5 + 64 * b6)))))) :
    (match r.val with
     | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6) = 1 := by
  rcases r with ⟨rv, hrv⟩
  have hrc : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp at h1 hlo ⊢; omega)

private theorem mask7HiLo_props (r : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : NumTerm) (ρ L : Nat → Nat)
    (ebr : (mask7Pick r b0 b1 b2 b3 b4 b5 b6).evalLen ρ L = 1)
    (e0 : b0.evalLen ρ L < 2) (e1 : b1.evalLen ρ L < 2) (e2 : b2.evalLen ρ L < 2)
    (e3 : b3.evalLen ρ L < 2) (e4 : b4.evalLen ρ L < 2) (e5 : b5.evalLen ρ L < 2)
    (e6 : b6.evalLen ρ L < 2) :
    let hl := mask7HiLo r b0 b1 b2 b3 b4 b5 b6
    hl.1.evalLen ρ L < 512 ∧
    hl.2.evalLen ρ L < 2 ^ r.val ∧
    (mask7Expr b0 b1 b2 b3 b4 b5 b6).evalLen ρ L =
      (hl.1.evalLen ρ L * 2 + 1) * 2 ^ r.val + hl.2.evalLen ρ L := by
  rcases r with ⟨rv, hrv⟩
  have hrc : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [mask7Pick] at ebr;
     simp [mask7HiLo, mask7Expr, NumTerm.evalLen];
     omega)

/-- Exact `V⁰` bit-extraction equivalence `bitTestForm r maskT ↔ b_r = 1` for any 7 binary digits
`b₀..b₆ < 2` packed in `maskT = mask7Expr b₀..b₆`. -/
def v0_bitTest_iff_of_bits7 (r : Fin 7) (maskT b0 b1 b2 b3 b4 b5 b6 : NumTerm) :
    V0ExtProof [.lt b0 (numConst 2), .lt b1 (numConst 2), .lt b2 (numConst 2),
      .lt b3 (numConst 2), .lt b4 (numConst 2), .lt b5 (numConst 2), .lt b6 (numConst 2),
      .eq maskT (mask7Expr b0 b1 b2 b3 b4 b5 b6)]
      [.iff (bitTestForm r maskT) (.eq (mask7Pick r b0 b1 b2 b3 b4 b5 b6) .one)] := by
  let br := mask7Pick r b0 b1 b2 b3 b4 b5 b6
  let hilo := mask7HiLo r b0 b1 b2 b3 b4 b5 b6
  let hiV := maskT.maxVar + 1
  let loV := hiV + 1
  refine v0IffR (bitTestForm r maskT) (.eq br .one) ?_ ?_
  · -- Forward: `bitTestForm r maskT → br = 1`
    dsimp only [bitTestForm]
    let bnd := max loV (max b0.maxVar (max b1.maxVar (max b2.maxVar
      (max b3.maxVar (max b4.maxVar (max b5.maxVar b6.maxVar)))))) + 1
    refine v0BExElimBnd hiV (numConst 512) _ bnd
      (fun hi => .bEx loV (numConst (2 ^ r.val))
        (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
          (numConst (2 ^ r.val))) (.var loV))))
      (fun hi _ => ⟨fun ρ L _ => by
          have c1 : evalSub (updateEnv NumTerm.var hiV (.var hi)) ρ L (numConst (2 ^ r.val)) = 2 ^ r.val :=
            evalLen_numConst _ _ L
          exact c1.trans (evalLen_numConst _ ρ L).symm,
        fun slo ρ L _ => by
          let eL := updateEnv (updateEnv NumTerm.var hiV (.var hi)) loV slo
          let eR := updateEnv NumTerm.var loV slo
          have hm := evalSub_congr_maxVar eL eR ρ L maskT fun y hy => by
            dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [loV, hiV]; omega),
              updateEnv_ne _ _ (by dsimp only [hiV]; omega),
              updateEnv_ne _ _ (by dsimp only [loV, hiV]; omega)]
          have c2L : evalSub eL ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
          have c2R : evalSub eR ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
          have crL : evalSub eL ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
          have crR : evalSub eR ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
          show evalSub eL ρ L maskT =
              ((eL hiV).evalLen ρ L * evalSub eL ρ L (numConst 2) + 1) *
                evalSub eL ρ L (numConst (2 ^ r.val)) + (eL loV).evalLen ρ L ↔
            evalSub eR ρ L maskT =
              ((eR hi).evalLen ρ L * evalSub eR ρ L (numConst 2) + 1) *
                evalSub eR ρ L (numConst (2 ^ r.val)) + (eR loV).evalLen ρ L
          dsimp only [eL, eR] at hm ⊢
          rw [hm, c2L, c2R, crL, crR, updateEnv_ne _ _ (by dsimp only [loV]; omega),
              updateEnv_same, updateEnv_same, updateEnv_ne _ _ (by dsimp only [bnd] at *; omega),
              updateEnv_same]⟩)
      fun hi hhi => v0SwapL _ _ ?_
    refine v0BExElimBnd loV (numConst (2 ^ r.val)) _ (hi + 1)
      (fun lo => .eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
        (numConst (2 ^ r.val))) (.var lo)))
      (fun lo _ ρ L _ => by
        have hm := evalSub_upd_fresh loV (t := maskT) (by dsimp only [loV, hiV]; omega) (.var lo) ρ L
        have c2L : evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
        have c2R : evalSub NumTerm.var ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
        have crL : evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L (numConst (2 ^ r.val)) = 2 ^ r.val :=
          evalLen_numConst _ _ L
        have crR : evalSub NumTerm.var ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
        show evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L maskT =
            ((updateEnv NumTerm.var loV (.var lo) hi).evalLen ρ L *
              evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L (numConst 2) + 1) *
              evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L (numConst (2 ^ r.val)) +
              (updateEnv NumTerm.var loV (.var lo) loV).evalLen ρ L ↔
          evalSub NumTerm.var ρ L maskT =
            ((NumTerm.var hi).evalLen ρ L * evalSub NumTerm.var ρ L (numConst 2) + 1) *
              evalSub NumTerm.var ρ L (numConst (2 ^ r.val)) +
              (NumTerm.var lo).evalLen ρ L
        rw [hm, c2L, c2R, crL, crR, updateEnv_ne _ _ (by dsimp only [bnd] at hhi; omega),
            updateEnv_same]; rfl)
      fun lo hlo => ?_
    let Γa : List SigmaB0Form :=
      [.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one) (numConst (2 ^ r.val))) (.var lo)),
       .lt (.var lo) (numConst (2 ^ r.val)),
       .lt b0 (numConst 2), .lt b1 (numConst 2), .lt b2 (numConst 2), .lt b3 (numConst 2),
       .lt b4 (numConst 2), .lt b5 (numConst 2), .lt b6 (numConst 2),
       .eq maskT (mask7Expr b0 b1 b2 b3 b4 b5 b6)]
    exact v0W (V0ExtProof.basicArith (Γ := Γa) (Δ := [.eq br .one])
      (fun φ hφ => by
        simp only [Γa, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> rfl)
      fun ρ L hall => ⟨.eq br .one, .head _, by
        have eM1 := of_decide_eq_true (hall _ (.head _))
        have eLo := of_decide_eq_true (hall _ (.tail _ (.head _)))
        have e0 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.head _))))
        have e1 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.head _)))))
        have e2 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        have e3 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        have e4 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        have e5 := of_decide_eq_true (hall _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        have e6 := of_decide_eq_true (hall _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        have eM2 := of_decide_eq_true (hall _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
        dsimp only [mask7Expr, NumTerm.evalLen] at eM1 eLo e0 e1 e2 e3 e4 e5 e6 eM2
        rw [evalLen_numConst] at e0 e1 e2 e3 e4 e5 e6 eLo
        rw [evalLen_numConst 2, evalLen_numConst (2 ^ r.val)] at eM1
        rw [evalLen_numConst 2, evalLen_numConst 4, evalLen_numConst 8,
            evalLen_numConst 16, evalLen_numConst 32, evalLen_numConst 64] at eM2
        simp only [satArithAtom, br, mask7Pick_eval, NumTerm.evalLen]
        exact decide_eq_true (mask7_bit_forward r _ _ _ _ _ _ _ _ _ _
          eM1 eLo e0 e1 e2 e3 e4 e5 e6 eM2)⟩)
      (by v0m) (by v0m)
  · -- Backward: `br = 1 → bitTestForm r maskT`
    let Γb : List SigmaB0Form :=
      [.eq br .one, .lt b0 (numConst 2), .lt b1 (numConst 2), .lt b2 (numConst 2),
       .lt b3 (numConst 2), .lt b4 (numConst 2), .lt b5 (numConst 2), .lt b6 (numConst 2),
       .eq maskT (mask7Expr b0 b1 b2 b3 b4 b5 b6)]
    have hArith (goal : SigmaB0Form) (hg : goal.isArithAtom = true)
        (hsem : ∀ ρ L,
          ((mask7HiLo r b0 b1 b2 b3 b4 b5 b6).1.evalLen ρ L < 512 ∧
           (mask7HiLo r b0 b1 b2 b3 b4 b5 b6).2.evalLen ρ L < 2 ^ r.val ∧
           maskT.evalLen ρ L =
             ((mask7HiLo r b0 b1 b2 b3 b4 b5 b6).1.evalLen ρ L * 2 + 1) * 2 ^ r.val +
               (mask7HiLo r b0 b1 b2 b3 b4 b5 b6).2.evalLen ρ L) →
          satArithAtom ρ L goal = true) :
        V0ExtProof Γb [goal] :=
      V0ExtProof.basicArith (Γ := Γb) (Δ := [goal])
        (fun φ hφ => by
          simp only [Γb, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
          rcases hφ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact hg)
        fun ρ L hall => ⟨goal, .head _, by
          have ebr := of_decide_eq_true (hall _ (.head _))
          have e0 := of_decide_eq_true (hall _ (.tail _ (.head _)))
          have e1 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.head _))))
          have e2 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.head _)))))
          have e3 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          have e4 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
          have e5 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          have e6 := of_decide_eq_true (hall _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
          have eM2 := of_decide_eq_true (hall _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
          rw [evalLen_numConst] at e0 e1 e2 e3 e4 e5 e6
          have hp := mask7HiLo_props r b0 b1 b2 b3 b4 b5 b6 ρ L ebr e0 e1 e2 e3 e4 e5 e6
          exact hsem ρ L ⟨hp.1, hp.2.1, eM2.trans hp.2.2⟩⟩
    have hHiLt : V0ExtProof Γb [.lt hilo.1 (numConst 512)] := hArith _ rfl fun ρ L hp => by
      simp only [satArithAtom, evalLen_numConst]; exact decide_eq_true hp.1
    have hLoLt : V0ExtProof Γb [.lt hilo.2 (numConst (2 ^ r.val))] := hArith _ rfl fun ρ L hp => by
      simp only [satArithAtom, evalLen_numConst]; exact decide_eq_true hp.2.1
    have hEq : V0ExtProof Γb
        [.eq maskT (.add (.mul (.add (.mul hilo.1 (numConst 2)) .one)
          (numConst (2 ^ r.val))) hilo.2)] := hArith _ rfl fun ρ L hp => by
      simp only [satArithAtom, evalLen_numConst, NumTerm.evalLen]; exact decide_eq_true hp.2.2
    -- Introduce `hiV := hilo.1, loV := hilo.2` via fresh variables above `loV`
    let bnd := max loV (max hilo.1.maxVar hilo.2.maxVar) + 1
    refine v0LetTerm hilo.1 bnd fun hi hhi => ?_
    refine v0LetTerm hilo.2 hi fun lo hlo => ?_
    refine v0CutW (.lt hilo.1 (numConst 512)) hHiLt (by v0m) ?_
    refine v0CutW (.lt hilo.2 (numConst (2 ^ r.val))) hLoLt (by v0m) ?_
    refine v0CutW (.eq maskT (.add (.mul (.add (.mul hilo.1 (numConst 2)) .one)
        (numConst (2 ^ r.val))) hilo.2)) hEq (by v0m) ?_
    refine v0Cut1 (.lt (.var hi) (numConst 512))
      (v0Arith2 (.eq (.var hi) hilo.1) (.lt hilo.1 (numConst 512)) (.lt (.var hi) (numConst 512))
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.lt (.var lo) (numConst (2 ^ r.val)))
      (v0Arith2 (.eq (.var lo) hilo.2) (.lt hilo.2 (numConst (2 ^ r.val)))
        (.lt (.var lo) (numConst (2 ^ r.val)))
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
        (numConst (2 ^ r.val))) (.var lo)))
      (v0Arith3 (.eq (.var hi) hilo.1) (.eq (.var lo) hilo.2)
        (.eq maskT (.add (.mul (.add (.mul hilo.1 (numConst 2)) .one)
          (numConst (2 ^ r.val))) hilo.2))
        (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
          (numConst (2 ^ r.val))) (.var lo)))
        rfl rfl rfl rfl
        (fun _ _ h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2]; exact h3)
        (by v0m) (by v0m) (by v0m) (by v0m)) ?_
    dsimp only [bitTestForm]
    refine v0BExWit hiV (numConst 512) (.var hi)
      (.bEx loV (numConst (2 ^ r.val))
        (.eq maskT (.add (.mul (.add (.mul (.var hiV) (numConst 2)) .one)
          (numConst (2 ^ r.val))) (.var loV))))
      (.bEx loV (numConst (2 ^ r.val))
        (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
          (numConst (2 ^ r.val))) (.var loV))))
      ⟨fun ρ L _ => by
          have c1 : evalSub (updateEnv NumTerm.var hiV (.var hi)) ρ L (numConst (2 ^ r.val)) = 2 ^ r.val :=
            evalLen_numConst _ _ L
          exact c1.trans (evalLen_numConst _ ρ L).symm,
        fun slo ρ L _ => by
          let eL := updateEnv (updateEnv NumTerm.var hiV (.var hi)) loV slo
          let eR := updateEnv NumTerm.var loV slo
          have hm := evalSub_congr_maxVar eL eR ρ L maskT fun y hy => by
            dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [loV, hiV]; omega),
              updateEnv_ne _ _ (by dsimp only [hiV]; omega),
              updateEnv_ne _ _ (by dsimp only [loV, hiV]; omega)]
          have c2L : evalSub eL ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
          have c2R : evalSub eR ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
          have crL : evalSub eL ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
          have crR : evalSub eR ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
          show evalSub eL ρ L maskT =
              ((eL hiV).evalLen ρ L * evalSub eL ρ L (numConst 2) + 1) *
                evalSub eL ρ L (numConst (2 ^ r.val)) + (eL loV).evalLen ρ L ↔
            evalSub eR ρ L maskT =
              ((eR hi).evalLen ρ L * evalSub eR ρ L (numConst 2) + 1) *
                evalSub eR ρ L (numConst (2 ^ r.val)) + (eR loV).evalLen ρ L
          dsimp only [eL, eR] at hm ⊢
          rw [hm, c2L, c2R, crL, crR, updateEnv_ne _ _ (by dsimp only [loV]; omega),
              updateEnv_same, updateEnv_same, updateEnv_ne _ _ (by dsimp only [bnd] at hhi; omega),
              updateEnv_same]⟩
      (v0W (.ax (.lt (.var hi) (numConst 512))) (by v0m) (by v0m)) ?_
    exact v0BExWit loV (numConst (2 ^ r.val)) (.var lo)
      (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
        (numConst (2 ^ r.val))) (.var loV)))
      (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
        (numConst (2 ^ r.val))) (.var lo)))
      (fun ρ L _ => by
        have hm := evalSub_upd_fresh loV (t := maskT) (by dsimp only [loV, hiV]; omega) (.var lo) ρ L
        have c2L : evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
        have c2R : evalSub NumTerm.var ρ L (numConst 2) = 2 := evalLen_numConst 2 _ L
        have crL : evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L (numConst (2 ^ r.val)) = 2 ^ r.val :=
          evalLen_numConst _ _ L
        have crR : evalSub NumTerm.var ρ L (numConst (2 ^ r.val)) = 2 ^ r.val := evalLen_numConst _ _ L
        show evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L maskT =
            ((updateEnv NumTerm.var loV (.var lo) hi).evalLen ρ L *
              evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L (numConst 2) + 1) *
              evalSub (updateEnv NumTerm.var loV (.var lo)) ρ L (numConst (2 ^ r.val)) +
              (updateEnv NumTerm.var loV (.var lo) loV).evalLen ρ L ↔
          evalSub NumTerm.var ρ L maskT =
            ((NumTerm.var hi).evalLen ρ L * evalSub NumTerm.var ρ L (numConst 2) + 1) *
              evalSub NumTerm.var ρ L (numConst (2 ^ r.val)) +
              (NumTerm.var lo).evalLen ρ L
        rw [hm, c2L, c2R, crL, crR, updateEnv_ne _ _ (by dsimp only [bnd] at hhi; omega),
            updateEnv_same]; rfl)
      (v0W (.ax (.lt (.var lo) (numConst (2 ^ r.val)))) (by v0m) (by v0m))
      (v0W (.ax (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
        (numConst (2 ^ r.val))) (.var lo)))) (by v0m) (by v0m))

/-- Evaluates the 10-input universal `BFV` gate schema at internal node `(m, j)` (`bfvBindMJ`) on
packed 7-bit child mask `maskT`. -/
def dfsGateForm (spec : BFVSpec) (m j : Nat) (maskT : NumTerm) : SigmaB0Form :=
  bfvGateForm
    (bfvBindMJ spec (.var m) (.var j) spec.g0)
    (bfvBindMJ spec (.var m) (.var j) spec.g1)
    (bfvBindMJ spec (.var m) (.var j) spec.g2)
    (bitTestForm 0 maskT) (bitTestForm 1 maskT) (bitTestForm 2 maskT) (bitTestForm 3 maskT)
    (bitTestForm 4 maskT) (bitTestForm 5 maskT) (bitTestForm 6 maskT)

/-- `dfsGateForm` preserves absence of string variable `Z`. -/
theorem dfsGateForm_hasStrVar (spec : BFVSpec) (m j : Nat) (maskT : NumTerm) (Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hm : maskT.hasStrVar Z = false) :
    (dfsGateForm spec m j maskT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hg0 : spec.g0.hasStrVar Z = false := hZ'.1.1.1.2
  have hg1 : spec.g1.hasStrVar Z = false := hZ'.1.1.2
  have hg2 : spec.g2.hasStrVar Z = false := hZ'.1.2
  exact bfvGateForm_hasStrVar Z _ _ _ _ _ _ _ _ _ _
    ⟨bfvBindMJ_hasStrVar spec (.var m) (.var j) spec.g0 Z rfl rfl hg0,
     bfvBindMJ_hasStrVar spec (.var m) (.var j) spec.g1 Z rfl rfl hg1,
     bfvBindMJ_hasStrVar spec (.var m) (.var j) spec.g2 Z rfl rfl hg2,
     bitTestForm_hasStrVar 0 maskT Z hm, bitTestForm_hasStrVar 1 maskT Z hm,
     bitTestForm_hasStrVar 2 maskT Z hm, bitTestForm_hasStrVar 3 maskT Z hm,
     bitTestForm_hasStrVar 4 maskT Z hm, bitTestForm_hasStrVar 5 maskT Z hm,
     bitTestForm_hasStrVar 6 maskT Z hm⟩

/-- `SameArithShapeEnv` congruence for `dfsGateForm`. -/
theorem sameArithShapeEnv_dfsGate {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) {m₁ j₁ m₂ j₂ : Nat} {mask₁ mask₂ : NumTerm}
    (hm1 : bfvBMax spec < m₁) (hj1 : bfvBMax spec < j₁)
    (hm2 : bfvBMax spec < m₂) (hj2 : bfvBMax spec < j₂)
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hmEq : ∀ ρ L, satArithList C ρ L → (s₁ m₁).evalLen ρ L = (s₂ m₂).evalLen ρ L)
    (hjEq : ∀ ρ L, satArithList C ρ L → (s₁ j₁).evalLen ρ L = (s₂ j₂).evalLen ρ L)
    (hmask : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L mask₁ = evalSub s₂ ρ L mask₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsGateForm spec m₁ j₁ mask₁)
      (dfsGateForm spec m₂ j₂ mask₂) := by
  have hgMax : spec.g0.maxVar ≤ bfvBMax spec ∧ spec.g1.maxVar ≤ bfvBMax spec ∧
      spec.g2.maxVar ≤ bfvBMax spec := by
    have hgBlk : max spec.leaf.maxVar (max spec.g0.maxVar (max spec.g1.maxVar spec.g2.maxVar)) ≤
        bfvBMax spec := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hg12 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hgBlk)
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hgBlk),
      Nat.le_trans (Nat.le_max_left _ _) hg12, Nat.le_trans (Nat.le_max_right _ _) hg12⟩
  have hBind (g : SigmaB0Form) (hg : g.maxVar ≤ bfvBMax spec) :
      SameArithShapeEnv C s₁ s₂
        (bfvBindMJ spec (.var m₁) (.var j₁) g)
        (bfvBindMJ spec (.var m₂) (.var j₂) g) :=
    sameArithShapeEnv_bfvBindMJ spec hm1 hj1 hm2 hj2 hmEq hjEq fun sm sj =>
      sameArithShapeEnv_self C g _ _ fun y hy ρ L hC => by
        rcases Decidable.em (y = spec.jVar) with rfl | hyj
        · simp [updateEnv]
        · rcases Decidable.em (y = spec.mVar) with rfl | hym
          · simp [updateEnv, hyj]
          · rw [updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
                updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym]
            exact hSpec y (Nat.le_trans hy hg) ρ L hC
  dsimp only [dfsGateForm, bfvGateForm]
  exact sameArithShapeEnv_propSchema C s₁ s₂ _ _
    (fun k => match k with
      | 0 => hBind spec.g0 hgMax.1
      | 1 => hBind spec.g1 hgMax.2.1
      | 2 => hBind spec.g2 hgMax.2.2
      | 3 => sameArithShapeEnv_bitTest 0 hmask
      | 4 => sameArithShapeEnv_bitTest 1 hmask
      | 5 => sameArithShapeEnv_bitTest 2 hmask
      | 6 => sameArithShapeEnv_bitTest 3 hmask
      | 7 => sameArithShapeEnv_bitTest 4 hmask
      | 8 => sameArithShapeEnv_bitTest 5 hmask
      | 9 => sameArithShapeEnv_bitTest 6 hmask
      | _ + 10 => by
          dsimp only [v0EnvOf, List.getD, List.getElem?_cons_succ, List.getElem?_nil,
            Option.getD_none]
          rfl)
    bfvGateSchema

/-! ## Section 3: Modular `DFS` Transition Sub-Relations & `vl_bfv_dfs` -/

private theorem sameArithShapeEnv_bfvLeaf {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) {m₁ j₁ m₂ j₂ : Nat}
    (hm1 : bfvBMax spec < m₁) (hj1 : bfvBMax spec < j₁)
    (hm2 : bfvBMax spec < m₂) (hj2 : bfvBMax spec < j₂)
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hmEq : ∀ ρ L, satArithList C ρ L → (s₁ m₁).evalLen ρ L = (s₂ m₂).evalLen ρ L)
    (hjEq : ∀ ρ L, satArithList C ρ L → (s₁ j₁).evalLen ρ L = (s₂ j₂).evalLen ρ L) :
    SameArithShapeEnv C s₁ s₂
      (bfvBindMJ spec (.var m₁) (.var j₁) spec.leaf)
      (bfvBindMJ spec (.var m₂) (.var j₂) spec.leaf) := by
  have hgBlk : max spec.leaf.maxVar (max spec.g0.maxVar (max spec.g1.maxVar spec.g2.maxVar)) ≤
      bfvBMax spec := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hLeafMax : spec.leaf.maxVar ≤ bfvBMax spec := Nat.le_trans (Nat.le_max_left _ _) hgBlk
  exact sameArithShapeEnv_bfvBindMJ spec hm1 hj1 hm2 hj2 hmEq hjEq fun sm sj =>
    sameArithShapeEnv_self C spec.leaf _ _ fun y hy ρ L hC => by
      rcases Decidable.em (y = spec.jVar) with rfl | hyj
      · simp [updateEnv]
      · rcases Decidable.em (y = spec.mVar) with rfl | hym
        · simp [updateEnv, hyj]
        · rw [updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym,
              updateEnv_ne _ _ hyj, updateEnv_ne _ _ hym]
          exact hSpec y (Nat.le_trans hy hLeafMax) ρ L hC

/-- Decoded `(m, j)` endpoint lookup `dfsLookupMJ spec W_walk kT qT mT jT`: asserts there exists
`mj < M` reached by `Walk(kT, qT)` at horizon `2 * a` with `mj = mT * W + jT`. -/
def dfsLookupMJ (spec : BFVSpec) (W_walk : Nat) (kT qT mT jT : NumTerm) : SigmaB0Form :=
  let mjV := max (bfvBMax spec) (max kT.maxVar (max qT.maxVar (max mT.maxVar jT.maxVar))) + 1
  .bEx mjV (walkM spec)
    (.and (posMJForm spec W_walk kT qT (.var mjV))
          (.eq (.var mjV) (.add (.mul mT spec.wTerm) jT)))

/-- `dfsLookupMJ` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsLookupMJ_hasStrVar (spec : BFVSpec) (W_walk Z : Nat) (kT qT mT jT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hq : qT.hasStrVar Z = false)
    (hm : mT.hasStrVar Z = false) (hj : jT.hasStrVar Z = false) :
    (dfsLookupMJ spec W_walk kT qT mT jT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  dsimp only [dfsLookupMJ, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [posMJForm_hasStrVar spec W_walk Z kT qT _ hZ hne hk hq rfl]
  dsimp only [walkM, BFVSpec.lenTerm, bfvTwoA, NumTerm.hasStrVar]
  simp [hA, hW, hm, hj]

/-- `SameArithShapeEnv` congruence for `dfsLookupMJ`. -/
theorem sameArithShapeEnv_dfsLookupMJ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat) {k₁ q₁ m₁ j₁ k₂ q₂ m₂ j₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hq : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂)
    (hj : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L j₁ = evalSub s₂ ρ L j₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsLookupMJ spec W_walk k₁ q₁ m₁ j₁)
      (dfsLookupMJ spec W_walk k₂ q₂ m₂ j₂) := by
  have hT := walkTerms_maxVar_le spec
  have hp := bfvBMax_props spec
  let v1 := max (bfvBMax spec) (max k₁.maxVar (max q₁.maxVar (max m₁.maxVar j₁.maxVar))) + 1
  let v2 := max (bfvBMax spec) (max k₂.maxVar (max q₂.maxVar (max m₂.maxVar j₂.maxVar))) + 1
  have hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkM spec) = evalSub s₂ ρ L (walkM spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkM spec) fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨hM, fun smj => ?_⟩
  let e1 := updateEnv s₁ v1 smj
  let e2 := updateEnv s₂ v2 smj
  have u1 : ∀ {t : NumTerm}, t.maxVar < v1 → ∀ ρ L, evalSub e1 ρ L t = evalSub s₁ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e1 s₁ ρ L _ fun y hy => by
      dsimp only [e1]; rw [updateEnv_ne _ _ (by omega)]
  have u2 : ∀ {t : NumTerm}, t.maxVar < v2 → ∀ ρ L, evalSub e2 ρ L t = evalSub s₂ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e2 s₂ ρ L _ fun y hy => by
      dsimp only [e2]; rw [updateEnv_ne _ _ (by omega)]
  exact ⟨sameArithShapeEnv_posMJ spec W_walk
      (fun y hy ρ L hC => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        exact hSpec y hy ρ L hC)
      (fun ρ L hC => by
        rw [u1 (t := k₁) (by dsimp only [v1]; omega), u2 (t := k₂) (by dsimp only [v2]; omega)]
        exact hk ρ L hC)
      (fun ρ L hC => by
        rw [u1 (t := q₁) (by dsimp only [v1]; omega), u2 (t := q₂) (by dsimp only [v2]; omega)]
        exact hq ρ L hC)
      (fun _ _ _ => by
        show (e1 v1).evalLen _ _ = (e2 v2).evalLen _ _
        dsimp only [e1, e2]; rw [updateEnv_same, updateEnv_same]),
    fun ρ L hC => by
      have hW1 := u1 (t := spec.wTerm) (by dsimp only [v1]; omega) ρ L
      have hW2 := u2 (t := spec.wTerm) (by dsimp only [v2]; omega) ρ L
      have hW : evalSub s₁ ρ L spec.wTerm = evalSub s₂ ρ L spec.wTerm :=
        evalSub_congr_maxVar s₁ s₂ ρ L spec.wTerm fun y hy => hSpec y (by omega) ρ L hC
      show (e1 v1).evalLen ρ L = evalSub e1 ρ L m₁ * evalSub e1 ρ L spec.wTerm + evalSub e1 ρ L j₁ ↔
        (e2 v2).evalLen ρ L = evalSub e2 ρ L m₂ * evalSub e2 ρ L spec.wTerm + evalSub e2 ρ L j₂
      rw [show e1 v1 = smj from updateEnv_same _ _ _, show e2 v2 = smj from updateEnv_same _ _ _,
          u1 (t := m₁) (by dsimp only [v1]; omega), u2 (t := m₂) (by dsimp only [v2]; omega),
          u1 (t := j₁) (by dsimp only [v1]; omega), u2 (t := j₂) (by dsimp only [v2]; omega),
          hW1, hW2, hW, hm ρ L hC, hj ρ L hC]⟩

/-- Introduces `dfsLookupMJ` from `mjT < M`, `posMJForm spec W_walk kT qT mjT`, and `mjT = mT * W + jT`. -/
def v0_dfsLookupMJ_intro (spec : BFVSpec) (W_walk : Nat) (kT qT mT jT mjT : NumTerm) :
    V0ExtProof [.lt mjT (walkM spec), posMJForm spec W_walk kT qT mjT,
      .eq mjT (.add (.mul mT spec.wTerm) jT)]
      [dfsLookupMJ spec W_walk kT qT mT jT] := by
  have hp := bfvBMax_props spec
  let mjV := max (bfvBMax spec) (max kT.maxVar (max qT.maxVar (max mT.maxVar jT.maxVar))) + 1
  exact v0BExWit mjV (walkM spec) mjT
    (.and (posMJForm spec W_walk kT qT (.var mjV)) (.eq (.var mjV) (.add (.mul mT spec.wTerm) jT)))
    (.and (posMJForm spec W_walk kT qT mjT) (.eq mjT (.add (.mul mT spec.wTerm) jT)))
    ⟨sameArithShapeEnv_posMJ spec W_walk
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (fun ρ L _ => evalSub_upd_fresh mjV (by dsimp only [mjV]; omega) mjT ρ L)
      (fun ρ L _ => evalSub_upd_fresh mjV (by dsimp only [mjV]; omega) mjT ρ L)
      (fun _ _ _ => by show (updateEnv NumTerm.var mjV mjT mjV).evalLen _ _ = _; rw [updateEnv_same]; rfl),
     fun ρ L _ => by
      have um := evalSub_upd_fresh mjV (t := mT) (by dsimp only [mjV]; omega) mjT ρ L
      have uw := evalSub_upd_fresh mjV (t := spec.wTerm) (by dsimp only [mjV]; omega) mjT ρ L
      have uj := evalSub_upd_fresh mjV (t := jT) (by dsimp only [mjV]; omega) mjT ρ L
      show (updateEnv NumTerm.var mjV mjT mjV).evalLen ρ L =
          evalSub (updateEnv NumTerm.var mjV mjT) ρ L mT *
            evalSub (updateEnv NumTerm.var mjV mjT) ρ L spec.wTerm +
            evalSub (updateEnv NumTerm.var mjV mjT) ρ L jT ↔
        evalSub NumTerm.var ρ L mjT =
          evalSub NumTerm.var ρ L mT * evalSub NumTerm.var ρ L spec.wTerm +
            evalSub NumTerm.var ρ L jT
      rw [um, uw, uj, updateEnv_same]; rfl⟩
    (v0W (.ax (.lt mjT (walkM spec))) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (posMJForm spec W_walk kT qT mjT)) (by v0m) (by v0m))
      (v0W (.ax (.eq mjT (.add (.mul mT spec.wTerm) jT))) (by v0m) (by v0m)))

/-- Eliminates `dfsLookupMJ` into a fresh `mj > bound` with `mj < M`, `posMJForm`, and `mj = mT * W + jT`. -/
def v0_dfsLookupMJ_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT qT mT jT : NumTerm) (bound : Nat)
    (h : ∀ mj : Nat, bound < mj →
      V0ExtProof (.lt (.var mj) (walkM spec) :: posMJForm spec W_walk kT qT (.var mj) ::
        .eq (.var mj) (.add (.mul mT spec.wTerm) jT) :: Γ) Δ) :
    V0ExtProof (dfsLookupMJ spec W_walk kT qT mT jT :: Γ) Δ := by
  have hp := bfvBMax_props spec
  let mjV := max (bfvBMax spec) (max kT.maxVar (max qT.maxVar (max mT.maxVar jT.maxVar))) + 1
  dsimp only [dfsLookupMJ]
  refine v0BExElimBnd mjV (walkM spec) _ (max bound mjV + 1)
    (fun mj => .and (posMJForm spec W_walk kT qT (.var mj))
      (.eq (.var mj) (.add (.mul mT spec.wTerm) jT)))
    (fun mj _ => ⟨sameArithShapeEnv_posMJ spec W_walk
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
        (fun ρ L _ => evalSub_upd_fresh mjV (by dsimp only [mjV]; omega) (.var mj) ρ L)
        (fun ρ L _ => evalSub_upd_fresh mjV (by dsimp only [mjV]; omega) (.var mj) ρ L)
        (fun _ _ _ => by show (updateEnv NumTerm.var mjV (.var mj) mjV).evalLen _ _ = _; rw [updateEnv_same]; rfl),
      fun ρ L _ => by
        have um := evalSub_upd_fresh mjV (t := mT) (by dsimp only [mjV]; omega) (.var mj) ρ L
        have uw := evalSub_upd_fresh mjV (t := spec.wTerm) (by dsimp only [mjV]; omega) (.var mj) ρ L
        have uj := evalSub_upd_fresh mjV (t := jT) (by dsimp only [mjV]; omega) (.var mj) ρ L
        show (updateEnv NumTerm.var mjV (.var mj) mjV).evalLen ρ L =
            evalSub (updateEnv NumTerm.var mjV (.var mj)) ρ L mT *
              evalSub (updateEnv NumTerm.var mjV (.var mj)) ρ L spec.wTerm +
              evalSub (updateEnv NumTerm.var mjV (.var mj)) ρ L jT ↔
          (NumTerm.var mj).evalLen ρ L =
            evalSub NumTerm.var ρ L mT * evalSub NumTerm.var ρ L spec.wTerm +
              evalSub NumTerm.var ρ L jT
        rw [um, uw, uj, updateEnv_same]; rfl⟩)
    fun mj hmj => v0SwapL _ _ (v0AndL _ _ ?_)
  exact v0WL (h mj (by omega)) (by v0m)

/-- Totality of `dfsLookupMJ`: given `multiRunForm`, `kT < M`, and `qT < Q`, there exist
`m < 2 * a` and `j < W` satisfying `dfsLookupMJ spec W_walk kT qT (.var m) (.var j)`. -/
def v0_dfsLookupMJ_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT qT : NumTerm) (bound : Nat)
    (hRun : multiRunForm (walkJobSpec spec) W_walk ∈ Γ)
    (hkLt : .lt kT (walkM spec) ∈ Γ) (hqLt : .lt qT (walkQ spec) ∈ Γ)
    (h : ∀ m j : Nat, bound < m → m < j →
      V0ExtProof (.lt (.var m) (bfvTwoA spec) :: .lt (.var j) spec.wTerm ::
        dfsLookupMJ spec W_walk kT qT (.var m) (.var j) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  have hp := bfvBMax_props spec
  let bnd0 := max bound (max (bfvBMax spec) (max kT.maxVar qT.maxVar)) + 1
  refine v0LetTerm kT bnd0 fun kv hkv => ?_
  refine v0LetTerm qT kv fun qv hqv => ?_
  refine v0Cut1 (.lt (.var kv) (walkM spec))
    (v0Arith2 (.eq (.var kv) kT) (.lt kT (walkM spec)) (.lt (.var kv) (walkM spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (.tail _ (.tail _ hkLt)) (by v0m)) ?_
  refine v0Cut1 (.lt (.var qv) (walkQ spec))
    (v0Arith2 (.eq (.var qv) qT) (.lt qT (walkQ spec)) (.lt (.var qv) (walkQ spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (.tail _ (.tail _ (.tail _ hqLt))) (by v0m)) ?_
  let mjV := max (bfvBMax spec) (max kv qv) + 1
  refine v0CutW (.bEx mjV (walkM spec) (posMJForm spec W_walk (.var kv) (.var qv) (.var mjV)))
    (v0_posMJ_tot spec W_walk kv qv (by dsimp only [bnd0] at hkv; omega) (by dsimp only [bnd0] at hkv; omega))
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ hRun))))
      (v0MemCons (.tail _ (.head _)) (v0MemCons (.head _) v0MemNil))) ?_
  refine v0BExElimBnd mjV (walkM spec) _ (max qv mjV + 1)
    (fun mj => posMJForm spec W_walk (.var kv) (.var qv) (.var mj))
    (fun mj _ => sameArithShapeEnv_posMJ spec W_walk
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [mjV]; omega)])
      (fun _ _ _ => by
        show (updateEnv NumTerm.var mjV (.var mj) kv).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega)]; rfl)
      (fun _ _ _ => by
        show (updateEnv NumTerm.var mjV (.var mj) qv).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega)]; rfl)
      (fun _ _ _ => by show (updateEnv NumTerm.var mjV (.var mj) mjV).evalLen _ _ = _; rw [updateEnv_same]; rfl))
    fun mj hmj => v0SwapL _ _ ?_
  -- Rewrite `posMJForm (.var kv) (.var qv)` to `posMJForm kT qT`
  let A : List SigmaB0Form := [.eq (.var kv) kT, .eq (.var qv) qT]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl
  have hPosK : V0ExtProof (A ++ [posMJForm spec W_walk (.var kv) (.var qv) (.var mj)])
      [posMJForm spec W_walk kT qT (.var mj)] :=
    (v0ShapeEqCond A hA _ _
      (sameArithShapeEnv_posMJ spec W_walk
        (fun _ _ _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat (.eq (.var kv) kT) (.head _)))
        (fun _ _ hsat => of_decide_eq_true (hsat (.eq (.var qv) qT) (.tail _ (.head _))))
        (fun _ _ _ => rfl))).1
  refine v0CutW (posMJForm spec W_walk kT qT (.var mj)) hPosK (by v0m) ?_
  -- Decode `mj = m * W + j` (`m < 2 * a, j < W`)
  let m0 := max (NumTerm.var mj).maxVar (max (bfvTwoA spec).maxVar spec.wTerm.maxVar) + 1
  let j0 := m0 + 1
  refine v0CutW (.bEx m0 (bfvTwoA spec) (.bEx j0 spec.wTerm
      (.eq (.var mj) (.add (.mul (.var m0) spec.wTerm) (.var j0)))))
    (v0_pair_decode (.var mj) (bfvTwoA spec) spec.wTerm) (by v0m) ?_
  refine v0BExElimBnd m0 (bfvTwoA spec) _ (max mj j0 + 1)
    (fun m => .bEx j0 spec.wTerm (.eq (.var mj) (.add (.mul (.var m) spec.wTerm) (.var j0))))
    (fun m _ => ⟨fun ρ L _ => evalSub_upd_fresh m0 (t := spec.wTerm) (by dsimp only [m0]; omega) (.var m) ρ L,
      fun sj ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var m0 (.var m)) j0 sj
        let eR := updateEnv NumTerm.var j0 sj
        have hW := evalSub_congr_maxVar eL eR ρ L spec.wTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [j0, m0]; omega),
            updateEnv_ne _ _ (by dsimp only [m0]; omega),
            updateEnv_ne _ _ (by dsimp only [j0, m0]; omega)]
        show (eL mj).evalLen ρ L = (eL m0).evalLen ρ L * evalSub eL ρ L spec.wTerm + (eL j0).evalLen ρ L ↔
          (eR mj).evalLen ρ L = (eR m).evalLen ρ L * evalSub eR ρ L spec.wTerm + (eR j0).evalLen ρ L
        dsimp only [eL, eR] at hW ⊢
        rw [hW, updateEnv_ne _ _ (by dsimp only [j0, m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [j0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [j0, m0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun m hm => v0SwapL _ _ ?_
  refine v0BExElimBnd j0 spec.wTerm _ (m + 1)
    (fun j => .eq (.var mj) (.add (.mul (.var m) spec.wTerm) (.var j)))
    (fun j _ ρ L _ => by
      have hW := evalSub_upd_fresh j0 (t := spec.wTerm) (by dsimp only [j0, m0]; omega) (.var j) ρ L
      show (updateEnv NumTerm.var j0 (.var j) mj).evalLen ρ L =
          (updateEnv NumTerm.var j0 (.var j) m).evalLen ρ L *
            evalSub (updateEnv NumTerm.var j0 (.var j)) ρ L spec.wTerm +
            (updateEnv NumTerm.var j0 (.var j) j0).evalLen ρ L ↔
        (NumTerm.var mj).evalLen ρ L =
          (NumTerm.var m).evalLen ρ L * evalSub NumTerm.var ρ L spec.wTerm +
            (NumTerm.var j).evalLen ρ L
      rw [hW, updateEnv_ne _ _ (by dsimp only [j0, m0, NumTerm.maxVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun j hj => ?_
  refine v0CutW (dfsLookupMJ spec W_walk kT qT (.var m) (.var j))
    (v0_dfsLookupMJ_intro spec W_walk kT qT (.var m) (.var j) (.var mj)) (by v0m) ?_
  exact v0WL (h m j (by dsimp only [bnd0] at hkv; omega) (by omega))
    (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
      (v0MemCons (.tail _ (.head _))
        (v0MemCons (.head _)
          fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ hφ)))))))))))))

/-- Functionality of `dfsLookupMJ`: under `multiRunForm`, `kT < M`, `qT < Q`, `j₁ < W`, `j₂ < W`,
two lookups yield equal `(m₁, j₁) = (m₂, j₂)`. -/
def v0_dfsLookupMJ_fun (spec : BFVSpec) (W_walk : Nat) (kT qT m₁ j₁ m₂ j₂ : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt qT (walkQ spec),
      .lt j₁ spec.wTerm, .lt j₂ spec.wTerm,
      dfsLookupMJ spec W_walk kT qT m₁ j₁,
      dfsLookupMJ spec W_walk kT qT m₂ j₂]
      [.and (.eq m₁ m₂) (.eq j₁ j₂)] := by
  refine v0WL (Γ := [dfsLookupMJ spec W_walk kT qT m₁ j₁,
      dfsLookupMJ spec W_walk kT qT m₂ j₂,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt qT (walkQ spec),
      .lt j₁ spec.wTerm, .lt j₂ spec.wTerm]) ?_ (by v0m)
  refine v0_dfsLookupMJ_elim spec W_walk kT qT m₁ j₁ 0 fun mj₁ _ => ?_
  refine v0WL (Γ := [dfsLookupMJ spec W_walk kT qT m₂ j₂,
      .lt (.var mj₁) (walkM spec), posMJForm spec W_walk kT qT (.var mj₁),
      .eq (.var mj₁) (.add (.mul m₁ spec.wTerm) j₁),
      multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt qT (walkQ spec),
      .lt j₁ spec.wTerm, .lt j₂ spec.wTerm]) ?_ (by v0m)
  refine v0_dfsLookupMJ_elim spec W_walk kT qT m₂ j₂ mj₁ fun mj₂ _ => ?_
  refine v0CutW (.eq (.var mj₁) (.var mj₂))
    (v0_posMJ_fun spec W_walk kT qT mj₁ mj₂) (by v0m) ?_
  refine v0Cut1 (.eq (.add (.mul m₁ spec.wTerm) j₁) (.add (.mul m₂ spec.wTerm) j₂))
    (v0Arith3 (.eq (.var mj₁) (.var mj₂))
      (.eq (.var mj₁) (.add (.mul m₁ spec.wTerm) j₁))
      (.eq (.var mj₂) (.add (.mul m₂ spec.wTerm) j₂))
      (.eq (.add (.mul m₁ spec.wTerm) j₁) (.add (.mul m₂ spec.wTerm) j₂))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP] at h1 h2 h3 ⊢; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  exact v0WL (v0_divMod_unique m₁ j₁ m₂ j₂ spec.wTerm) (by v0m)

/-- Branch selector inside `dfsDownMJBody` at decoded node `(m, j)`. -/
def dfsDownCaseBody (spec : BFVSpec) (uT vT sT pT vsT : NumTerm) (m j : Nat) : SigmaB0Form :=
  .or (.and (.eq (.var m) .zero) (.eq vT (dfsPack spec sT pT vsT .one)))
    (.or (.and (.le spec.aTerm (.var m))
           (.or (.and (bfvBindMJ spec (.var m) (.var j) spec.leaf)
                      (.eq vT (dfsPack spec sT pT vsT (numConst 2))))
                (.and (.neg (bfvBindMJ spec (.var m) (.var j) spec.leaf))
                      (.eq vT (dfsPack spec sT pT vsT .one)))))
         (.and (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm))
           (.or (.and (.lt (.mul (numConst 8) sT) (walkQ spec))
                      (.eq vT (dfsPack spec (.mul (numConst 8) sT) pT vsT .zero)))
                (.and (.le (walkQ spec) (.mul (numConst 8) sT))
                      (.eq vT uT)))))

/-- Quantifier-free body inside `dfsDownAt` at decoded node `(m, j)`. -/
def dfsDownMJBody (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT : NumTerm) (m j : Nat) : SigmaB0Form :=
  .and (dfsLookupMJ spec W_walk kT (.add sT pT) (.var m) (.var j))
    (dfsDownCaseBody spec uT vT sT pT vsT m j)

/-- Downward (`mode = 0`) transition sub-formula for `(sT, pT, vsT, 0)` from `uT` to `vT`. -/
def dfsDownAt (spec : BFVSpec) (W_walk : Nat) (kT uT vT sT pT vsT : NumTerm) : SigmaB0Form :=
  let mV := max (bfvBMax spec)
    (max kT.maxVar (max uT.maxVar (max vT.maxVar (max sT.maxVar (max pT.maxVar vsT.maxVar))))) + 1
  let jV := mV + 1
  .or (.and (.le (walkQ spec) (.add sT pT)) (.eq vT uT))
    (.and (.lt (.add sT pT) (walkQ spec))
      (.bEx mV (bfvTwoA spec)
        (.bEx jV spec.wTerm
          (dfsDownMJBody spec W_walk kT uT vT sT pT vsT mV jV))))

/-- `dfsDownAt` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsDownAt_hasStrVar (spec : BFVSpec) (W_walk Z : Nat) (kT uT vT sT pT vsT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hu : uT.hasStrVar Z = false) (hv : vT.hasStrVar Z = false)
    (hs : sT.hasStrVar Z = false) (hp : pT.hasStrVar Z = false) (hvs : vsT.hasStrVar Z = false) :
    (dfsDownAt spec W_walk kT uT vT sT pT vsT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  have hLeaf : spec.leaf.hasStrVar Z = false := hZ'.1.1.1.1.2
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  have hQ3 : (dfsQ3 spec).hasStrVar Z = false := (dfsTerms_hasStrVar spec Z hZ).1
  dsimp only [dfsDownAt, dfsDownMJBody, dfsDownCaseBody, bfvTwoA, dfsPack,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [dfsLookupMJ_hasStrVar spec W_walk Z kT (.add sT pT) _ _ hZ hne hk
        (by dsimp only [NumTerm.hasStrVar]; simp [hs, hp]) rfl rfl,
      bfvBindMJ_hasStrVar spec _ _ spec.leaf Z rfl rfl hLeaf]
  simp [hA, hW, hQ, hQ3, hu, hv, hs, hp, hvs, numConst_hasStrVar]

/-- `SameArithShapeEnv` congruence for `dfsDownMJBody`. -/
theorem sameArithShapeEnv_dfsDownMJBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat) {k₁ u₁ v₁ st₁ pt₁ vst₁ k₂ u₂ v₂ st₂ pt₂ vst₂ : NumTerm}
    {m₁ j₁ m₂ j₂ : Nat}
    (hm1 : bfvBMax spec < m₁) (hj1 : bfvBMax spec < j₁)
    (hm2 : bfvBMax spec < m₂) (hj2 : bfvBMax spec < j₂)
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L st₁ = evalSub s₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pt₁ = evalSub s₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vst₁ = evalSub s₂ ρ L vst₂)
    (hm : ∀ ρ L, satArithList C ρ L → (s₁ m₁).evalLen ρ L = (s₂ m₂).evalLen ρ L)
    (hj : ∀ ρ L, satArithList C ρ L → (s₁ j₁).evalLen ρ L = (s₂ j₂).evalLen ρ L) :
    SameArithShapeEnv C s₁ s₂
      (dfsDownMJBody spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ m₁ j₁)
      (dfsDownMJBody spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ m₂ j₂) := by
  have hbp := bfvBMax_props spec
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hQ : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkQ spec) = evalSub s₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ3 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (dfsQ3 spec) = evalSub s₂ ρ L (dfsQ3 spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC
  have hA : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L spec.aTerm = evalSub s₂ ρ L spec.aTerm :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L spec.aTerm fun y hy => hSpec y (by omega) ρ L hC
  have hPack (sa₁ md₁ sa₂ md₂ : NumTerm)
      (hsa : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L sa₁ = evalSub s₂ ρ L sa₂)
      (hmd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L md₁ = evalSub s₂ ρ L md₂) :
      ∀ ρ L, satArithList C ρ L →
        (evalSub s₁ ρ L v₁ = evalSub s₁ ρ L (dfsPack spec sa₁ pt₁ vst₁ md₁) ↔
         evalSub s₂ ρ L v₂ = evalSub s₂ ρ L (dfsPack spec sa₂ pt₂ vst₂ md₂)) := fun ρ L hC => by
    have c3_1 : evalSub s₁ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
    have c3_2 : evalSub s₂ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
    show evalSub s₁ ρ L v₁ =
        (((evalSub s₁ ρ L sa₁ * evalSub s₁ ρ L (walkQ spec) + evalSub s₁ ρ L pt₁) *
          evalSub s₁ ρ L (dfsQ3 spec) + evalSub s₁ ρ L vst₁) *
          evalSub s₁ ρ L (numConst 3) + evalSub s₁ ρ L md₁) ↔
      evalSub s₂ ρ L v₂ =
        (((evalSub s₂ ρ L sa₂ * evalSub s₂ ρ L (walkQ spec) + evalSub s₂ ρ L pt₂) *
          evalSub s₂ ρ L (dfsQ3 spec) + evalSub s₂ ρ L vst₂) *
          evalSub s₂ ρ L (numConst 3) + evalSub s₂ ρ L md₂)
    rw [hv ρ L hC, hsa ρ L hC, hQ ρ L hC, hp ρ L hC, hQ3 ρ L hC, hvs ρ L hC, c3_1, c3_2, hmd ρ L hC]
  have hLf := sameArithShapeEnv_bfvLeaf spec hm1 hj1 hm2 hj2 hSpec hm hj
  refine ⟨sameArithShapeEnv_dfsLookupMJ spec W_walk hSpec hk
      (fun ρ L hC => by
        show evalSub s₁ ρ L st₁ + evalSub s₁ ρ L pt₁ = evalSub s₂ ρ L st₂ + evalSub s₂ ρ L pt₂
        rw [hs ρ L hC, hp ρ L hC])
      hm hj,
    ⟨⟨fun ρ L hC => by show (s₁ m₁).evalLen ρ L = 0 ↔ (s₂ m₂).evalLen ρ L = 0; rw [hm ρ L hC],
      hPack st₁ .one st₂ .one hs (fun _ _ _ => rfl)⟩,
     ⟨⟨fun ρ L hC => by
         show evalSub s₁ ρ L spec.aTerm ≤ (s₁ m₁).evalLen ρ L ↔
           evalSub s₂ ρ L spec.aTerm ≤ (s₂ m₂).evalLen ρ L
         rw [hA ρ L hC, hm ρ L hC],
       ⟨⟨hLf, hPack st₁ (numConst 2) st₂ (numConst 2) hs fun _ L _ =>
           (evalLen_numConst 2 _ L).trans (evalLen_numConst 2 _ L).symm⟩,
        ⟨hLf, hPack st₁ .one st₂ .one hs (fun _ _ _ => rfl)⟩⟩⟩,
      ⟨⟨fun ρ L hC => by show 0 < (s₁ m₁).evalLen ρ L ↔ 0 < (s₂ m₂).evalLen ρ L; rw [hm ρ L hC],
        fun ρ L hC => by
          show (s₁ m₁).evalLen ρ L < evalSub s₁ ρ L spec.aTerm ↔
            (s₂ m₂).evalLen ρ L < evalSub s₂ ρ L spec.aTerm
          rw [hm ρ L hC, hA ρ L hC]⟩,
       ⟨⟨fun ρ L hC => by
           have c8_1 : evalSub s₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
           have c8_2 : evalSub s₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
           show evalSub s₁ ρ L (numConst 8) * evalSub s₁ ρ L st₁ < evalSub s₁ ρ L (walkQ spec) ↔
             evalSub s₂ ρ L (numConst 8) * evalSub s₂ ρ L st₂ < evalSub s₂ ρ L (walkQ spec)
           rw [c8_1, c8_2, hs ρ L hC, hQ ρ L hC],
         hPack (.mul (numConst 8) st₁) .zero (.mul (numConst 8) st₂) .zero
           (fun ρ L hC => by
             have c8_1 : evalSub s₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
             have c8_2 : evalSub s₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
             show evalSub s₁ ρ L (numConst 8) * evalSub s₁ ρ L st₁ =
               evalSub s₂ ρ L (numConst 8) * evalSub s₂ ρ L st₂
             rw [c8_1, c8_2, hs ρ L hC])
           (fun _ _ _ => rfl)⟩,
        ⟨fun ρ L hC => by
           have c8_1 : evalSub s₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
           have c8_2 : evalSub s₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
           show evalSub s₁ ρ L (walkQ spec) ≤ evalSub s₁ ρ L (numConst 8) * evalSub s₁ ρ L st₁ ↔
             evalSub s₂ ρ L (walkQ spec) ≤ evalSub s₂ ρ L (numConst 8) * evalSub s₂ ρ L st₂
           rw [c8_1, c8_2, hs ρ L hC, hQ ρ L hC],
         fun ρ L hC => by
           show evalSub s₁ ρ L v₁ = evalSub s₁ ρ L u₁ ↔ evalSub s₂ ρ L v₂ = evalSub s₂ ρ L u₂
           rw [hv ρ L hC, hu ρ L hC]⟩⟩⟩⟩⟩⟩

/-- `SameArithShapeEnv` congruence for `dfsDownAt`. -/
theorem sameArithShapeEnv_dfsDownAt {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat) {k₁ u₁ v₁ st₁ pt₁ vst₁ k₂ u₂ v₂ st₂ pt₂ vst₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L st₁ = evalSub s₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pt₁ = evalSub s₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L vst₁ = evalSub s₂ ρ L vst₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsDownAt spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁)
      (dfsDownAt spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂) := by
  have hbp := bfvBMax_props spec
  have hT := walkTerms_maxVar_le spec
  have hQ : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkQ spec) = evalSub s₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  let m1 := max (bfvBMax spec)
    (max k₁.maxVar (max u₁.maxVar (max v₁.maxVar (max st₁.maxVar (max pt₁.maxVar vst₁.maxVar))))) + 1
  let j1 := m1 + 1
  let m2 := max (bfvBMax spec)
    (max k₂.maxVar (max u₂.maxVar (max v₂.maxVar (max st₂.maxVar (max pt₂.maxVar vst₂.maxVar))))) + 1
  let j2 := m2 + 1
  refine ⟨⟨fun ρ L hC => by
      show evalSub s₁ ρ L (walkQ spec) ≤ evalSub s₁ ρ L st₁ + evalSub s₁ ρ L pt₁ ↔
        evalSub s₂ ρ L (walkQ spec) ≤ evalSub s₂ ρ L st₂ + evalSub s₂ ρ L pt₂
      rw [hQ ρ L hC, hs ρ L hC, hp ρ L hC],
    fun ρ L hC => by
      show evalSub s₁ ρ L v₁ = evalSub s₁ ρ L u₁ ↔ evalSub s₂ ρ L v₂ = evalSub s₂ ρ L u₂
      rw [hv ρ L hC, hu ρ L hC]⟩,
   ⟨fun ρ L hC => by
      show evalSub s₁ ρ L st₁ + evalSub s₁ ρ L pt₁ < evalSub s₁ ρ L (walkQ spec) ↔
        evalSub s₂ ρ L st₂ + evalSub s₂ ρ L pt₂ < evalSub s₂ ρ L (walkQ spec)
      rw [hs ρ L hC, hp ρ L hC, hQ ρ L hC],
    ⟨fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (bfvTwoA spec) fun y hy =>
        hSpec y (by dsimp only [bfvTwoA, NumTerm.maxVar] at hy; omega) ρ L hC,
     fun sm => ⟨fun ρ L hC => evalSub_congr_maxVar
         (updateEnv s₁ m1 sm) (updateEnv s₂ m2 sm) ρ L spec.wTerm fun y hy => by
         rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
         exact hSpec y (by omega) ρ L hC,
      fun sj => ?_⟩⟩⟩⟩
  let e1 := updateEnv (updateEnv s₁ m1 sm) j1 sj
  let e2 := updateEnv (updateEnv s₂ m2 sm) j2 sj
  have u1 : ∀ {t : NumTerm}, t.maxVar < m1 → ∀ ρ L, evalSub e1 ρ L t = evalSub s₁ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e1 s₁ ρ L _ fun y hy => by
      dsimp only [e1]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have u2 : ∀ {t : NumTerm}, t.maxVar < m2 → ∀ ρ L, evalSub e2 ρ L t = evalSub s₂ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e2 s₂ ρ L _ fun y hy => by
      dsimp only [e2]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  exact sameArithShapeEnv_dfsDownMJBody spec W_walk
    (by omega) (by omega) (by omega) (by omega)
    (fun y hy ρ L hC => by
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
          updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      exact hSpec y hy ρ L hC)
    (fun ρ L hC => by rw [u1 (t := k₁) (by omega), u2 (t := k₂) (by omega)]; exact hk ρ L hC)
    (fun ρ L hC => by rw [u1 (t := u₁) (by omega), u2 (t := u₂) (by omega)]; exact hu ρ L hC)
    (fun ρ L hC => by rw [u1 (t := v₁) (by omega), u2 (t := v₂) (by omega)]; exact hv ρ L hC)
    (fun ρ L hC => by rw [u1 (t := st₁) (by omega), u2 (t := st₂) (by omega)]; exact hs ρ L hC)
    (fun ρ L hC => by rw [u1 (t := pt₁) (by omega), u2 (t := pt₂) (by omega)]; exact hp ρ L hC)
    (fun ρ L hC => by rw [u1 (t := vst₁) (by omega), u2 (t := vst₂) (by omega)]; exact hvs ρ L hC)
    (fun _ _ _ => by
      rw [updateEnv_ne _ _ (by omega), updateEnv_same,
          updateEnv_ne _ _ (by omega), updateEnv_same])
    (fun _ _ _ => by rw [updateEnv_same, updateEnv_same])

/-- Introduces the active (`s + p < Q`) branch of `dfsDownAt` from `(m, j)` above `bfvBMax`. -/
def v0_dfsDownAt_intro_active (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT : NumTerm) (m j : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    V0ExtProof [.lt (.add sT pT) (walkQ spec),
      .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm,
      dfsDownMJBody spec W_walk kT uT vT sT pT vsT m j]
      [dfsDownAt spec W_walk kT uT vT sT pT vsT] := by
  have hbp := bfvBMax_props spec
  let mV := max (bfvBMax spec)
    (max kT.maxVar (max uT.maxVar (max vT.maxVar (max sT.maxVar (max pT.maxVar vsT.maxVar))))) + 1
  let jV := mV + 1
  dsimp only [dfsDownAt]
  refine .orR₂ _ _ (.andR _ _
    (v0W (.ax (.lt (.add sT pT) (walkQ spec))) (by v0m) (by v0m)) ?_)
  refine v0LetTerm (.var m) (max jV (max m j) + 1) fun m' hm' => ?_
  refine v0LetTerm (.var j) m' fun j' hj' => ?_
  let A : List SigmaB0Form := [.eq (.var m') (.var m), .eq (.var j') (.var j)]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl
  have hRew : V0ExtProof (A ++ [dfsDownMJBody spec W_walk kT uT vT sT pT vsT m j])
      [dfsDownMJBody spec W_walk kT uT vT sT pT vsT m' j'] :=
    (v0ShapeEqCond A hA _ _
      (sameArithShapeEnv_dfsDownMJBody spec W_walk hm hj (by omega) (by omega)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm))).1
  refine v0CutW (dfsDownMJBody spec W_walk kT uT vT sT pT vsT m' j') hRew (by v0m) ?_
  refine v0Cut1 (.lt (.var m') (bfvTwoA spec))
    (v0Arith2 (.eq (.var m') (.var m)) (.lt (.var m) (bfvTwoA spec)) (.lt (.var m') (bfvTwoA spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var j') spec.wTerm)
    (v0Arith2 (.eq (.var j') (.var j)) (.lt (.var j) spec.wTerm) (.lt (.var j') spec.wTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0BExWit mV (bfvTwoA spec) (.var m')
    (.bEx jV spec.wTerm (dfsDownMJBody spec W_walk kT uT vT sT pT vsT mV jV))
    (.bEx jV spec.wTerm (dfsDownMJBody spec W_walk kT uT vT sT pT vsT m' jV))
    ⟨fun ρ L _ => evalSub_upd_fresh mV (t := spec.wTerm) (by omega) (.var m') ρ L,
     fun sj => ?_⟩
    (v0W (.ax (.lt (.var m') (bfvTwoA spec))) (by v0m) (by v0m)) ?_
  · let eL := updateEnv (updateEnv NumTerm.var mV (.var m')) jV sj
    let eR := updateEnv NumTerm.var jV sj
    have uL : ∀ {t : NumTerm}, t.maxVar < mV → ∀ ρ L, evalSub eL ρ L t = evalSub eR ρ L t :=
      fun ht ρ L => evalSub_congr_maxVar eL eR ρ L _ fun y hy => by
        dsimp only [eL, eR]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
    exact sameArithShapeEnv_dfsDownMJBody spec W_walk
      (by omega) (by omega) (by omega) (by omega)
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun ρ L _ => uL (t := kT) (by omega) ρ L)
      (fun ρ L _ => uL (t := uT) (by omega) ρ L)
      (fun ρ L _ => uL (t := vT) (by omega) ρ L)
      (fun ρ L _ => uL (t := sT) (by omega) ρ L)
      (fun ρ L _ => uL (t := pT) (by omega) ρ L)
      (fun ρ L _ => uL (t := vsT) (by omega) ρ L)
      (fun _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by rw [updateEnv_same, updateEnv_same])
  · exact v0BExWit jV spec.wTerm (.var j')
      (dfsDownMJBody spec W_walk kT uT vT sT pT vsT m' jV)
      (dfsDownMJBody spec W_walk kT uT vT sT pT vsT m' j')
      (sameArithShapeEnv_dfsDownMJBody spec W_walk
        (by omega) (by omega) (by omega) (by omega)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j') ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j') ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j') ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j') ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j') ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j') ρ L)
        (fun _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by rw [updateEnv_same]))
      (v0W (.ax (.lt (.var j') spec.wTerm)) (by v0m) (by v0m))
      (v0W (.ax (dfsDownMJBody spec W_walk kT uT vT sT pT vsT m' j')) (by v0m) (by v0m))

/-- Eliminates `dfsDownAt` into either the `Q ≤ s + p` self-loop or fresh `(m, j)` above `bound`. -/
def v0_dfsDownAt_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT : NumTerm) (bound : Nat)
    (hOverflow : V0ExtProof (.le (walkQ spec) (.add sT pT) :: .eq vT uT :: Γ) Δ)
    (hActive : ∀ m j : Nat, bfvBMax spec < m → bound < m → m < j →
      V0ExtProof (.lt (.add sT pT) (walkQ spec) ::
        .lt (.var m) (bfvTwoA spec) :: .lt (.var j) spec.wTerm ::
        dfsDownMJBody spec W_walk kT uT vT sT pT vsT m j :: Γ) Δ) :
    V0ExtProof (dfsDownAt spec W_walk kT uT vT sT pT vsT :: Γ) Δ := by
  have hbp := bfvBMax_props spec
  let mV := max (bfvBMax spec)
    (max kT.maxVar (max uT.maxVar (max vT.maxVar (max sT.maxVar (max pT.maxVar vsT.maxVar))))) + 1
  let jV := mV + 1
  dsimp only [dfsDownAt]
  refine .orL _ _
    (v0AndL _ _ (v0WL hOverflow (by v0m)))
    (v0AndL _ _ (v0SwapL _ _ ?_))
  refine v0BExElimBnd mV (bfvTwoA spec) _ (max bound jV + 1)
    (fun m => .bEx jV spec.wTerm (dfsDownMJBody spec W_walk kT uT vT sT pT vsT m jV))
    (fun m hm => ⟨fun ρ L _ => evalSub_upd_fresh mV (t := spec.wTerm) (by omega) (.var m) ρ L,
      fun sj => ?_⟩)
    fun m hm => v0SwapL _ _ ?_
  · let eL := updateEnv (updateEnv NumTerm.var mV (.var m)) jV sj
    let eR := updateEnv NumTerm.var jV sj
    have uL : ∀ {t : NumTerm}, t.maxVar < mV → ∀ ρ L, evalSub eL ρ L t = evalSub eR ρ L t :=
      fun ht ρ L => evalSub_congr_maxVar eL eR ρ L _ fun y hy => by
        dsimp only [eL, eR]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
    exact sameArithShapeEnv_dfsDownMJBody spec W_walk
      (by omega) (by omega) (by omega) (by omega)
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun ρ L _ => uL (t := kT) (by omega) ρ L)
      (fun ρ L _ => uL (t := uT) (by omega) ρ L)
      (fun ρ L _ => uL (t := vT) (by omega) ρ L)
      (fun ρ L _ => uL (t := sT) (by omega) ρ L)
      (fun ρ L _ => uL (t := pT) (by omega) ρ L)
      (fun ρ L _ => uL (t := vsT) (by omega) ρ L)
      (fun _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by rw [updateEnv_same, updateEnv_same])
  · refine v0BExElimBnd jV spec.wTerm _ (m + 1)
      (fun j => dfsDownMJBody spec W_walk kT uT vT sT pT vsT m j)
      (fun j _ => sameArithShapeEnv_dfsDownMJBody spec W_walk
        (by omega) (by omega) (by omega) (by omega)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j) ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j) ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j) ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j) ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j) ρ L)
        (fun ρ L _ => evalSub_upd_fresh jV (by omega) (.var j) ρ L)
        (fun _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by rw [updateEnv_same]))
      fun j hj => ?_
    exact v0WL (hActive m j (by omega) (by omega) (by omega)) (by v0m)

private def v0LEM {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hPos : V0ExtProof (φ :: Γ) Δ) (hNeg : V0ExtProof (.neg φ :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  .cut (.neg φ) (.negR φ hPos) hNeg

/-- Totality of `dfsDownAt` under `multiRunForm`, `kT < M`, `uT < V_dfs`, and `(sT, pT, vsT)` bounds. -/
def v0_dfsDownAt_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT sT pT vsT : NumTerm) (bound : Nat)
    (hRun : multiRunForm (walkJobSpec spec) W_walk ∈ Γ)
    (hkLt : .lt kT (walkM spec) ∈ Γ) (huLt : .lt uT (dfsV spec) ∈ Γ)
    (hsLt : .lt sT (walkQ spec) ∈ Γ) (hpLt : .lt pT (walkQ spec) ∈ Γ)
    (hvsLt : .lt vsT (dfsQ3 spec) ∈ Γ)
    (h : ∀ v : Nat, bound < v →
      V0ExtProof (.lt (.var v) (dfsV spec) ::
        dfsDownAt spec W_walk kT uT (.var v) sT pT vsT :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0ArithOr (.le (walkQ spec) (.add sT pT)) (.lt (.add sT pT) (walkQ spec)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.lt_or_ge (sT.evalLen ρ L + pT.evalLen ρ L)
        ((walkQ spec).evalLen ρ L)).symm.imp decide_eq_true decide_eq_true) ?_ ?_
  · -- Overflow self-loop `v := uT`
    refine v0LetTerm uT bound fun v hv => ?_
    refine v0Cut1 (.lt (.var v) (dfsV spec))
      (v0Arith2 (.eq (.var v) uT) (.lt uT (dfsV spec)) (.lt (.var v) (dfsV spec))
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (.head _) (.tail _ (.tail _ huLt)) (by v0m)) ?_
    refine v0Cut1 (dfsDownAt spec W_walk kT uT (.var v) sT pT vsT)
      (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.le (walkQ spec) (.add sT pT)))
          (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil) (by v0m))
        (v0W (.ax (.eq (.var v) uT))
          (v0MemCons (.tail _ (.head _)) v0MemNil) (by v0m)))) ?_
    exact v0WL (h v hv)
      (v0MemCons (.tail _ (.head _))
        (v0MemCons (.head _)
          fun _ hφ => .tail _ (.tail _ (.tail _ (.tail _ hφ)))))
  · -- Active `s + p < Q`: look up `(m, j)`
    refine v0_dfsLookupMJ_tot spec W_walk kT (.add sT pT) (max bound (bfvBMax spec) + 1)
      (.tail _ hRun) (.tail _ hkLt) (.head _) fun m j hm hj => ?_
    have hmB : bfvBMax spec < m := by omega
    have hjB : bfvBMax spec < j := by omega
    have finishV : ∀ {Γ' : List SigmaB0Form} (vExpr : NumTerm),
        (∀ φ ∈ Γ, φ ∈ Γ') →
        (.lt (.add sT pT) (walkQ spec) ∈ Γ') →
        (.lt (.var m) (bfvTwoA spec) ∈ Γ') →
        (.lt (.var j) spec.wTerm ∈ Γ') →
        V0ExtProof Γ' [.lt vExpr (dfsV spec)] →
        V0ExtProof Γ' [dfsDownMJBody spec W_walk kT uT vExpr sT pT vsT m j] →
        V0ExtProof Γ' Δ := fun {Γ'} vExpr hSub hsp hmL hjL hvLt hBody => by
      refine v0Cut1 (.lt vExpr (dfsV spec)) hvLt ?_
      refine v0Cut1 (dfsDownMJBody spec W_walk kT uT vExpr sT pT vsT m j)
        (v0WL hBody fun _ hx => .tail _ hx) ?_
      refine v0LetTerm vExpr (max bound j + 1) fun v hv => ?_
      refine v0Cut1 (.lt (.var v) (dfsV spec))
        (v0Arith2 (.eq (.var v) vExpr) (.lt vExpr (dfsV spec)) (.lt (.var v) (dfsV spec))
          rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (.head _) (.tail _ (.tail _ (.head _))) (by v0m)) ?_
      let Av : List SigmaB0Form := [.eq (.var v) vExpr]
      have hAv : ∀ γ ∈ Av, γ.isArithAtom = true := fun γ hγ => by
        rcases List.mem_singleton.mp hγ with rfl; rfl
      have hRewV : V0ExtProof (Av ++ [dfsDownMJBody spec W_walk kT uT vExpr sT pT vsT m j])
          [dfsDownMJBody spec W_walk kT uT (.var v) sT pT vsT m j] :=
        (v0ShapeEqCond Av hAv _ _
          (sameArithShapeEnv_dfsDownMJBody spec W_walk hmB hjB hmB hjB
            (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
      refine v0CutW (dfsDownMJBody spec W_walk kT uT (.var v) sT pT vsT m j) hRewV
        (v0MemCons (.tail _ (.head _))
          (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil)) ?_
      refine v0CutW (dfsDownAt spec W_walk kT uT (.var v) sT pT vsT)
        (v0_dfsDownAt_intro_active spec W_walk kT uT (.var v) sT pT vsT m j hmB hjB)
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hsp)))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hmL)))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hjL)))))
              (v0MemCons (.head _) v0MemNil)))) ?_
      exact v0WL (h v (by omega))
        (v0MemCons (.tail _ (.tail _ (.head _)))
          (v0MemCons (.head _)
            fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hSub φ hφ))))))))
    have hSub0 : ∀ φ ∈ Γ, φ ∈ (.lt (.var m) (bfvTwoA spec) :: .lt (.var j) spec.wTerm ::
        dfsLookupMJ spec W_walk kT (.add sT pT) (.var m) (.var j) ::
        .lt (.add sT pT) (walkQ spec) :: Γ) :=
      fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ hx)))
    have hPack1 : ∀ {Γ' : List SigmaB0Form}, (∀ φ ∈ Γ, φ ∈ Γ') →
        V0ExtProof Γ' [.lt (dfsPack spec sT pT vsT .one) (dfsV spec)] := fun hS =>
      v0Cut1 (.lt .one (numConst 3))
        (v0WL (v0ArithTrue (.lt .one (numConst 3)) rfl fun _ _ => by
          simp [satArithAtom]) v0MemNil)
        (v0WL (v0_dfsPack_lt spec sT pT vsT .one)
          (v0MemCons (.tail _ (hS _ hsLt))
            (v0MemCons (.tail _ (hS _ hpLt))
              (v0MemCons (.tail _ (hS _ hvsLt))
                (v0MemCons (.head _) v0MemNil)))))
    have hPack2 : ∀ {Γ' : List SigmaB0Form}, (∀ φ ∈ Γ, φ ∈ Γ') →
        V0ExtProof Γ' [.lt (dfsPack spec sT pT vsT (numConst 2)) (dfsV spec)] := fun hS =>
      v0Cut1 (.lt (numConst 2) (numConst 3))
        (v0WL (v0ArithTrue (.lt (numConst 2) (numConst 3)) rfl fun _ _ => by
          simp [satArithAtom]) v0MemNil)
        (v0WL (v0_dfsPack_lt spec sT pT vsT (numConst 2))
          (v0MemCons (.tail _ (hS _ hsLt))
            (v0MemCons (.tail _ (hS _ hpLt))
              (v0MemCons (.tail _ (hS _ hvsLt))
                (v0MemCons (.head _) v0MemNil)))))
    refine v0ArithOr (.eq (.var m) .zero) (.lt .zero (.var m)) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom, NumTerm.evalLen]
        exact (Nat.eq_zero_or_pos (ρ m)).imp decide_eq_true decide_eq_true) ?_ ?_
    · -- `m = 0`
      let vE := dfsPack spec sT pT vsT .one
      exact finishV vE (fun φ hx => .tail _ (hSub0 φ hx))
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
        (hPack1 fun φ hx => .tail _ (hSub0 φ hx))
        (.andR _ _
          (v0W (.ax (dfsLookupMJ spec W_walk kT (.add sT pT) (.var m) (.var j))) (by v0m) (by v0m))
          (.orR₁ _ _ (.andR _ _
            (v0W (.ax (.eq (.var m) .zero)) (by v0m) (by v0m))
            (v0WL (v0ArithTrue (.eq vE vE) rfl fun _ _ => by simp [satArithAtom]) v0MemNil))))
    · -- `0 < m`: split `a ≤ m` vs `m < a`
      refine v0ArithOr (.le spec.aTerm (.var m)) (.lt (.var m) spec.aTerm) rfl rfl
        (fun ρ L => by
          simp only [satArithAtom, NumTerm.evalLen]
          exact (Nat.lt_or_ge (ρ m) (spec.aTerm.evalLen ρ L)).symm.imp
            decide_eq_true decide_eq_true) ?_ ?_
      · -- Leaf `a ≤ m`: split on `bfvBindMJ`
        refine v0LEM (bfvBindMJ spec (.var m) (.var j) spec.leaf) ?_ ?_
        · let vE := dfsPack spec sT pT vsT (numConst 2)
          exact finishV vE (fun φ hx => .tail _ (.tail _ (.tail _ (hSub0 φ hx))))
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
            (.tail _ (.tail _ (.tail _ (.head _))))
            (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
            (hPack2 fun φ hx => .tail _ (.tail _ (.tail _ (hSub0 φ hx))))
            (.andR _ _
              (v0W (.ax (dfsLookupMJ spec W_walk kT (.add sT pT) (.var m) (.var j))) (by v0m) (by v0m))
              (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
                (v0W (.ax (.le spec.aTerm (.var m))) (by v0m) (by v0m))
                (.orR₁ _ _ (.andR _ _
                  (v0W (.ax (bfvBindMJ spec (.var m) (.var j) spec.leaf)) (by v0m) (by v0m))
                  (v0WL (v0ArithTrue (.eq vE vE) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))))))
        · let vE := dfsPack spec sT pT vsT .one
          exact finishV vE (fun φ hx => .tail _ (.tail _ (.tail _ (hSub0 φ hx))))
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
            (.tail _ (.tail _ (.tail _ (.head _))))
            (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
            (hPack1 fun φ hx => .tail _ (.tail _ (.tail _ (hSub0 φ hx))))
            (.andR _ _
              (v0W (.ax (dfsLookupMJ spec W_walk kT (.add sT pT) (.var m) (.var j))) (by v0m) (by v0m))
              (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
                (v0W (.ax (.le spec.aTerm (.var m))) (by v0m) (by v0m))
                (.orR₂ _ _ (.andR _ _
                  (v0W (.ax (.neg (bfvBindMJ spec (.var m) (.var j) spec.leaf))) (by v0m) (by v0m))
                  (v0WL (v0ArithTrue (.eq vE vE) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))))))
      · -- Internal `0 < m < a`: split on `8 * s < Q` vs `Q ≤ 8 * s`
        refine v0ArithOr (.lt (.mul (numConst 8) sT) (walkQ spec))
          (.le (walkQ spec) (.mul (numConst 8) sT)) rfl rfl
          (fun ρ L => by
            simp only [satArithAtom, NumTerm.evalLen]
            exact (Nat.lt_or_ge ((numConst 8).evalLen ρ L * sT.evalLen ρ L)
              ((walkQ spec).evalLen ρ L)).imp decide_eq_true decide_eq_true) ?_ ?_
        · let vE := dfsPack spec (.mul (numConst 8) sT) pT vsT .zero
          exact finishV vE (fun φ hx => .tail _ (.tail _ (.tail _ (hSub0 φ hx))))
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
            (.tail _ (.tail _ (.tail _ (.head _))))
            (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
            (v0Cut1 (.lt .zero (numConst 3))
              (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by
                simp [satArithAtom]) v0MemNil)
              (v0WL (v0_dfsPack_lt spec (.mul (numConst 8) sT) pT vsT .zero)
                (v0MemCons (.tail _ (.head _))
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (hSub0 _ hpLt)))))
                    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (hSub0 _ hvsLt)))))
                      (v0MemCons (.head _) v0MemNil))))))
            (.andR _ _
              (v0W (.ax (dfsLookupMJ spec W_walk kT (.add sT pT) (.var m) (.var j))) (by v0m) (by v0m))
              (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
                (.andR _ _
                  (v0W (.ax (.lt .zero (.var m))) (by v0m) (by v0m))
                  (v0W (.ax (.lt (.var m) spec.aTerm)) (by v0m) (by v0m)))
                (.orR₁ _ _ (.andR _ _
                  (v0W (.ax (.lt (.mul (numConst 8) sT) (walkQ spec))) (by v0m) (by v0m))
                  (v0WL (v0ArithTrue (.eq vE vE) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))))))
        · exact finishV uT (fun φ hx => .tail _ (.tail _ (.tail _ (hSub0 φ hx))))
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
            (.tail _ (.tail _ (.tail _ (.head _))))
            (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
            (v0W (.ax (.lt uT (dfsV spec)))
              (v0MemCons (.tail _ (.tail _ (.tail _ (hSub0 _ huLt)))) v0MemNil) (by v0m))
            (.andR _ _
              (v0W (.ax (dfsLookupMJ spec W_walk kT (.add sT pT) (.var m) (.var j))) (by v0m) (by v0m))
              (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
                (.andR _ _
                  (v0W (.ax (.lt .zero (.var m))) (by v0m) (by v0m))
                  (v0W (.ax (.lt (.var m) spec.aTerm)) (by v0m) (by v0m)))
                (.orR₂ _ _ (.andR _ _
                  (v0W (.ax (.le (walkQ spec) (.mul (numConst 8) sT))) (by v0m) (by v0m))
                  (v0WL (v0ArithTrue (.eq uT uT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))))))

/-- Functionality of `dfsDownAt` under `multiRunForm` and `kT < M`. -/
def v0_dfsDownAt_fun (spec : BFVSpec) (W_walk : Nat) (kT uT v₁ v₂ sT pT vsT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec),
      dfsDownAt spec W_walk kT uT v₁ sT pT vsT,
      dfsDownAt spec W_walk kT uT v₂ sT pT vsT]
      [.eq v₁ v₂] := by
  refine v0WL (Γ := [dfsDownAt spec W_walk kT uT v₁ sT pT vsT,
      dfsDownAt spec W_walk kT uT v₂ sT pT vsT,
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  refine v0_dfsDownAt_elim spec W_walk kT uT v₁ sT pT vsT 0 ?_ fun m₁ j₁ hm1 _ hj1 => ?_
  · refine v0WL (Γ := [dfsDownAt spec W_walk kT uT v₂ sT pT vsT,
        .le (walkQ spec) (.add sT pT), .eq v₁ uT,
        multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
    refine v0_dfsDownAt_elim spec W_walk kT uT v₂ sT pT vsT 0 ?_ fun _ _ _ _ _ => ?_
    · exact v0Arith2 (.eq v₁ uT) (.eq v₂ uT) (.eq v₁ v₂) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)
    · exact v0ArithBot2 (.le (walkQ spec) (.add sT pT)) (.lt (.add sT pT) (walkQ spec)) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
        (by v0m) (by v0m)
  · refine v0WL (Γ := [dfsDownAt spec W_walk kT uT v₂ sT pT vsT,
        .lt (.add sT pT) (walkQ spec), .lt (.var m₁) (bfvTwoA spec), .lt (.var j₁) spec.wTerm,
        dfsDownMJBody spec W_walk kT uT v₁ sT pT vsT m₁ j₁,
        multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
    refine v0_dfsDownAt_elim spec W_walk kT uT v₂ sT pT vsT j₁ ?_ fun m₂ j₂ hm2 hm2g hj2 => ?_
    · exact v0ArithBot2 (.le (walkQ spec) (.add sT pT)) (.lt (.add sT pT) (walkQ spec)) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
        (by v0m) (by v0m)
    · have hj1B : bfvBMax spec < j₁ := by omega
      have hj2B : bfvBMax spec < j₂ := by omega
      refine v0WL (Γ := [dfsDownMJBody spec W_walk kT uT v₂ sT pT vsT m₂ j₂,
          dfsDownMJBody spec W_walk kT uT v₁ sT pT vsT m₁ j₁,
          .lt (.add sT pT) (walkQ spec), .lt (.var j₁) spec.wTerm, .lt (.var j₂) spec.wTerm,
          multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
      dsimp only [dfsDownMJBody]
      refine v0AndL _ _ ?_
      refine v0WL (Γ := [.and (dfsLookupMJ spec W_walk kT (.add sT pT) (.var m₁) (.var j₁))
            (dfsDownCaseBody spec uT v₁ sT pT vsT m₁ j₁),
          dfsLookupMJ spec W_walk kT (.add sT pT) (.var m₂) (.var j₂),
          dfsDownCaseBody spec uT v₂ sT pT vsT m₂ j₂,
          .lt (.add sT pT) (walkQ spec), .lt (.var j₁) spec.wTerm, .lt (.var j₂) spec.wTerm,
          multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
      refine v0AndL _ _ ?_
      refine v0CutW (.and (.eq (.var m₁) (.var m₂)) (.eq (.var j₁) (.var j₂)))
        (v0_dfsLookupMJ_fun spec W_walk kT (.add sT pT) (.var m₁) (.var j₁) (.var m₂) (.var j₂))
        (by v0m) ?_
      refine v0AndL _ _ ?_
      let A : List SigmaB0Form := [.eq (.var m₁) (.var m₂), .eq (.var j₁) (.var j₂)]
      have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h2
        · rfl
        · rcases List.mem_singleton.mp h2 with rfl; rfl
      have hRew2 : V0ExtProof
          (A ++ [dfsDownMJBody spec W_walk kT uT v₂ sT pT vsT m₂ j₂])
          [dfsDownMJBody spec W_walk kT uT v₂ sT pT vsT m₁ j₁] :=
        (v0ShapeEqCond A hA _ _
          (sameArithShapeEnv_dfsDownMJBody spec W_walk hm2 hj2B hm1 hj1B
            (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm))).1
      have hCase2 : V0ExtProof
          [.eq (.var m₁) (.var m₂), .eq (.var j₁) (.var j₂),
           dfsLookupMJ spec W_walk kT (.add sT pT) (.var m₂) (.var j₂),
           dfsDownCaseBody spec uT v₂ sT pT vsT m₂ j₂]
          [dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁] :=
        v0Cut1 (dfsDownMJBody spec W_walk kT uT v₂ sT pT vsT m₂ j₂)
          (.andR _ _
            (v0W (.ax (dfsLookupMJ spec W_walk kT (.add sT pT) (.var m₂) (.var j₂))) (by v0m) (by v0m))
            (v0W (.ax (dfsDownCaseBody spec uT v₂ sT pT vsT m₂ j₂)) (by v0m) (by v0m)))
          (v0CutW (dfsDownMJBody spec W_walk kT uT v₂ sT pT vsT m₁ j₁) hRew2 (by v0m)
            (v0AndL _ _ (v0W (.ax (dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁)) (by v0m) (by v0m))))
      refine v0CutW (dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁) hCase2 (by v0m) ?_
      -- Now both `dfsDownCaseBody`s are at `(m₁, j₁)` and `m₁ < 2 * a` (`<==> a > 0`)!
      -- Also `kT < M = 2 * a * W` implies `0 < a`!
      refine v0Cut1 (.lt .zero spec.aTerm)
        (v0Arith1 (.lt kT (walkM spec)) (.lt .zero spec.aTerm) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP, walkM, BFVSpec.lenTerm, bfvTwoA, NumTerm.evalLen] at h1 ⊢
            rcases Nat.eq_zero_or_pos (spec.aTerm.evalLen ρ L) with ha0 | hap
            · rw [ha0] at h1; simp at h1
            · exact hap)
          (by v0m) (by v0m)) ?_
      let Lf := bfvBindMJ spec (.var m₁) (.var j₁) spec.leaf
      let eqV (t : NumTerm) : V0ExtProof [.eq v₁ t, .eq v₂ t] [.eq v₁ v₂] :=
        v0Arith2 (.eq v₁ t) (.eq v₂ t) (.eq v₁ v₂) rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
          (by v0m) (by v0m) (by v0m)
      refine v0WL (Γ := [dfsDownCaseBody spec uT v₁ sT pT vsT m₁ j₁,
          dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁, .lt .zero spec.aTerm]) ?_ (by v0m)
      dsimp only [dfsDownCaseBody]
      refine .orL _ _ (v0AndL _ _ ?_) (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_)))
      · -- `m₁ = 0`
        refine v0WL (Γ := [dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁,
            .eq (.var m₁) .zero, .eq v₁ (dfsPack spec sT pT vsT .one),
            .lt .zero spec.aTerm]) ?_ (by v0m)
        dsimp only [dfsDownCaseBody]
        refine .orL _ _ (v0AndL _ _ (v0WL (eqV _) (by v0m)))
          (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_)))
        · exact v0ArithBot3 (.eq (.var m₁) .zero) (.le spec.aTerm (.var m₁)) (.lt .zero spec.aTerm)
            rfl rfl rfl (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
            (by v0m) (by v0m) (by v0m)
        · exact v0ArithBot2 (.eq (.var m₁) .zero) (.lt .zero (.var m₁)) rfl rfl
            (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
            (by v0m) (by v0m)
      · -- `a ≤ m₁`
        refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
        · refine v0WL (Γ := [dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁,
              Lf, .eq v₁ (dfsPack spec sT pT vsT (numConst 2)),
              .le spec.aTerm (.var m₁), .lt .zero spec.aTerm]) ?_ (by v0m)
          dsimp only [dfsDownCaseBody]
          refine .orL _ _ (v0AndL _ _ ?_) (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_)))
          · exact v0ArithBot3 (.eq (.var m₁) .zero) (.le spec.aTerm (.var m₁)) (.lt .zero spec.aTerm)
              rfl rfl rfl (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
              (by v0m) (by v0m) (by v0m)
          · refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ (v0WL (eqV _) (by v0m))) (v0AndL _ _ ?_))
            exact v0W (.negL Lf (.ax Lf)) (by v0m) v0MemNil
          · exact v0ArithBot2 (.le spec.aTerm (.var m₁)) (.lt (.var m₁) spec.aTerm) rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0m) (by v0m)
        · refine v0WL (Γ := [dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁,
              .neg Lf, .eq v₁ (dfsPack spec sT pT vsT .one),
              .le spec.aTerm (.var m₁), .lt .zero spec.aTerm]) ?_ (by v0m)
          dsimp only [dfsDownCaseBody]
          refine .orL _ _ (v0AndL _ _ ?_) (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_)))
          · exact v0ArithBot3 (.eq (.var m₁) .zero) (.le spec.aTerm (.var m₁)) (.lt .zero spec.aTerm)
              rfl rfl rfl (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
              (by v0m) (by v0m) (by v0m)
          · refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0WL (eqV _) (by v0m))))
            exact v0W (.negL Lf (.ax Lf)) (by v0m) v0MemNil
          · exact v0ArithBot2 (.le spec.aTerm (.var m₁)) (.lt (.var m₁) spec.aTerm) rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0m) (by v0m)
      · -- `0 < m₁ < a`
        refine v0WL (Γ := [.or (.and (.lt (.mul (numConst 8) sT) (walkQ spec))
              (.eq v₁ (dfsPack spec (.mul (numConst 8) sT) pT vsT .zero)))
            (.and (.le (walkQ spec) (.mul (numConst 8) sT)) (.eq v₁ uT)),
          dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁,
          .lt .zero (.var m₁), .lt (.var m₁) spec.aTerm]) ?_ (by v0m)
        refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
        · refine v0WL (Γ := [dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁,
              .lt (.mul (numConst 8) sT) (walkQ spec),
              .eq v₁ (dfsPack spec (.mul (numConst 8) sT) pT vsT .zero),
              .lt .zero (.var m₁), .lt (.var m₁) spec.aTerm]) ?_ (by v0m)
          dsimp only [dfsDownCaseBody]
          refine .orL _ _ (v0AndL _ _ ?_) (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_)))
          · exact v0ArithBot2 (.eq (.var m₁) .zero) (.lt .zero (.var m₁)) rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0m) (by v0m)
          · exact v0ArithBot2 (.le spec.aTerm (.var m₁)) (.lt (.var m₁) spec.aTerm) rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0m) (by v0m)
          · refine v0WL (Γ := [.or (.and (.lt (.mul (numConst 8) sT) (walkQ spec))
                  (.eq v₂ (dfsPack spec (.mul (numConst 8) sT) pT vsT .zero)))
                (.and (.le (walkQ spec) (.mul (numConst 8) sT)) (.eq v₂ uT)),
              .lt (.mul (numConst 8) sT) (walkQ spec),
              .eq v₁ (dfsPack spec (.mul (numConst 8) sT) pT vsT .zero)]) ?_ (by v0m)
            refine .orL _ _ (v0AndL _ _ (v0WL (eqV _) (by v0m))) (v0AndL _ _ ?_)
            exact v0ArithBot2 (.lt (.mul (numConst 8) sT) (walkQ spec))
              (.le (walkQ spec) (.mul (numConst 8) sT)) rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
              (by v0m) (by v0m)
        · refine v0WL (Γ := [dfsDownCaseBody spec uT v₂ sT pT vsT m₁ j₁,
              .le (walkQ spec) (.mul (numConst 8) sT), .eq v₁ uT,
              .lt .zero (.var m₁), .lt (.var m₁) spec.aTerm]) ?_ (by v0m)
          dsimp only [dfsDownCaseBody]
          refine .orL _ _ (v0AndL _ _ ?_) (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_)))
          · exact v0ArithBot2 (.eq (.var m₁) .zero) (.lt .zero (.var m₁)) rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0m) (by v0m)
          · exact v0ArithBot2 (.le spec.aTerm (.var m₁)) (.lt (.var m₁) spec.aTerm) rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
              (by v0m) (by v0m)
          · refine v0WL (Γ := [.or (.and (.lt (.mul (numConst 8) sT) (walkQ spec))
                  (.eq v₂ (dfsPack spec (.mul (numConst 8) sT) pT vsT .zero)))
                (.and (.le (walkQ spec) (.mul (numConst 8) sT)) (.eq v₂ uT)),
              .le (walkQ spec) (.mul (numConst 8) sT), .eq v₁ uT]) ?_ (by v0m)
            refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0WL (eqV _) (by v0m)))
            exact v0ArithBot2 (.lt (.mul (numConst 8) sT) (walkQ spec))
              (.le (walkQ spec) (.mul (numConst 8) sT)) rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
              (by v0m) (by v0m)

/-- Gate-outcome selector inside `dfsPopGateMJBody` at parent `(pm, pj)`. -/
def dfsPopGateCaseBody (spec : BFVSpec) (vT s0T p0T ancT nmT : NumTerm) (pm pj : Nat) :
    SigmaB0Form :=
  .or (.and (dfsGateForm spec pm pj nmT) (.eq vT (dfsPack spec s0T p0T ancT (numConst 2))))
      (.and (.neg (dfsGateForm spec pm pj nmT)) (.eq vT (dfsPack spec s0T p0T ancT .one)))

/-- Body inside `dfsPopGateAt` at parent `(pm, pj)`. -/
def dfsPopGateMJBody (spec : BFVSpec) (W_walk : Nat)
    (kT vT s0T p0T ancT nmT : NumTerm) (pm pj : Nat) : SigmaB0Form :=
  .and (dfsLookupMJ spec W_walk kT (.add s0T p0T) (.var pm) (.var pj))
    (dfsPopGateCaseBody spec vT s0T p0T ancT nmT pm pj)

/-- Parent-gate pop sub-formula (`c ≥ 6` on UP): looks up parent `(pm, pj)` at `(s₀, p₀)` and
returns `(s₀, p₀, anc, 2)` if `dfsGateForm` holds, else `(s₀, p₀, anc, 1)`. -/
def dfsPopGateAt (spec : BFVSpec) (W_walk : Nat)
    (kT vT s0T p0T ancT nmT : NumTerm) : SigmaB0Form :=
  let pmV := max (bfvBMax spec)
    (max kT.maxVar (max vT.maxVar (max s0T.maxVar (max p0T.maxVar (max ancT.maxVar nmT.maxVar))))) + 1
  let pjV := pmV + 1
  .bEx pmV (bfvTwoA spec)
    (.bEx pjV spec.wTerm
      (dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pmV pjV))

/-- `dfsPopGateAt` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsPopGateAt_hasStrVar (spec : BFVSpec) (W_walk Z : Nat)
    (kT vT s0T p0T ancT nmT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hv : vT.hasStrVar Z = false)
    (hs0 : s0T.hasStrVar Z = false) (hp0 : p0T.hasStrVar Z = false)
    (hanc : ancT.hasStrVar Z = false) (hnm : nmT.hasStrVar Z = false) :
    (dfsPopGateAt spec W_walk kT vT s0T p0T ancT nmT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  have hQ3 : (dfsQ3 spec).hasStrVar Z = false := (dfsTerms_hasStrVar spec Z hZ).1
  dsimp only [dfsPopGateAt, dfsPopGateMJBody, dfsPopGateCaseBody, bfvTwoA, dfsPack,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [dfsLookupMJ_hasStrVar spec W_walk Z kT (.add s0T p0T) _ _ hZ hne hk
        (by dsimp only [NumTerm.hasStrVar]; simp [hs0, hp0]) rfl rfl,
      dfsGateForm_hasStrVar spec _ _ nmT Z hZ hnm]
  simp [hA, hW, hQ, hQ3, hv, hs0, hp0, hanc, numConst_hasStrVar]

/-- `SameArithShapeEnv` congruence for `dfsPopGateMJBody`. -/
theorem sameArithShapeEnv_dfsPopGateMJBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ v₁ s0₁ p0₁ anc₁ nm₁ k₂ v₂ s0₂ p0₂ anc₂ nm₂ : NumTerm}
    {pm₁ pj₁ pm₂ pj₂ : Nat}
    (hpm1 : bfvBMax spec < pm₁) (hpj1 : bfvBMax spec < pj₁)
    (hpm2 : bfvBMax spec < pm₂) (hpj2 : bfvBMax spec < pj₂)
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂)
    (hs0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L s0₁ = evalSub s₂ ρ L s0₂)
    (hp0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p0₁ = evalSub s₂ ρ L p0₂)
    (hanc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L anc₁ = evalSub s₂ ρ L anc₂)
    (hnm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nm₁ = evalSub s₂ ρ L nm₂)
    (hpm : ∀ ρ L, satArithList C ρ L → (s₁ pm₁).evalLen ρ L = (s₂ pm₂).evalLen ρ L)
    (hpj : ∀ ρ L, satArithList C ρ L → (s₁ pj₁).evalLen ρ L = (s₂ pj₂).evalLen ρ L) :
    SameArithShapeEnv C s₁ s₂
      (dfsPopGateMJBody spec W_walk k₁ v₁ s0₁ p0₁ anc₁ nm₁ pm₁ pj₁)
      (dfsPopGateMJBody spec W_walk k₂ v₂ s0₂ p0₂ anc₂ nm₂ pm₂ pj₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hQ : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (walkQ spec) = evalSub s₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ3 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (dfsQ3 spec) = evalSub s₂ ρ L (dfsQ3 spec) :=
    fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC
  have hPack (md₁ md₂ : NumTerm)
      (hmd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L md₁ = evalSub s₂ ρ L md₂) :
      ∀ ρ L, satArithList C ρ L →
        (evalSub s₁ ρ L v₁ = evalSub s₁ ρ L (dfsPack spec s0₁ p0₁ anc₁ md₁) ↔
         evalSub s₂ ρ L v₂ = evalSub s₂ ρ L (dfsPack spec s0₂ p0₂ anc₂ md₂)) := fun ρ L hC => by
    have c3_1 : evalSub s₁ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
    have c3_2 : evalSub s₂ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
    show evalSub s₁ ρ L v₁ =
        (((evalSub s₁ ρ L s0₁ * evalSub s₁ ρ L (walkQ spec) + evalSub s₁ ρ L p0₁) *
          evalSub s₁ ρ L (dfsQ3 spec) + evalSub s₁ ρ L anc₁) *
          evalSub s₁ ρ L (numConst 3) + evalSub s₁ ρ L md₁) ↔
      evalSub s₂ ρ L v₂ =
        (((evalSub s₂ ρ L s0₂ * evalSub s₂ ρ L (walkQ spec) + evalSub s₂ ρ L p0₂) *
          evalSub s₂ ρ L (dfsQ3 spec) + evalSub s₂ ρ L anc₂) *
          evalSub s₂ ρ L (numConst 3) + evalSub s₂ ρ L md₂)
    rw [hv ρ L hC, hs0 ρ L hC, hQ ρ L hC, hp0 ρ L hC, hQ3 ρ L hC, hanc ρ L hC,
        c3_1, c3_2, hmd ρ L hC]
  have hGate := sameArithShapeEnv_dfsGate spec hpm1 hpj1 hpm2 hpj2 hSpec hpm hpj hnm
  exact ⟨sameArithShapeEnv_dfsLookupMJ spec W_walk hSpec hk
      (fun ρ L hC => by
        show evalSub s₁ ρ L s0₁ + evalSub s₁ ρ L p0₁ = evalSub s₂ ρ L s0₂ + evalSub s₂ ρ L p0₂
        rw [hs0 ρ L hC, hp0 ρ L hC])
      hpm hpj,
    ⟨⟨hGate, hPack (numConst 2) (numConst 2) fun _ L _ =>
        (evalLen_numConst 2 _ L).trans (evalLen_numConst 2 _ L).symm⟩,
     ⟨hGate, hPack .one .one (fun _ _ _ => rfl)⟩⟩⟩

/-- `SameArithShapeEnv` congruence for `dfsPopGateAt`. -/
theorem sameArithShapeEnv_dfsPopGateAt {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ v₁ s0₁ p0₁ anc₁ nm₁ k₂ v₂ s0₂ p0₂ anc₂ nm₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂)
    (hs0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L s0₁ = evalSub s₂ ρ L s0₂)
    (hp0 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p0₁ = evalSub s₂ ρ L p0₂)
    (hanc : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L anc₁ = evalSub s₂ ρ L anc₂)
    (hnm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L nm₁ = evalSub s₂ ρ L nm₂) :
    SameArithShapeEnv C s₁ s₂
      (dfsPopGateAt spec W_walk k₁ v₁ s0₁ p0₁ anc₁ nm₁)
      (dfsPopGateAt spec W_walk k₂ v₂ s0₂ p0₂ anc₂ nm₂) := by
  have hbp := bfvBMax_props spec
  let m1 := max (bfvBMax spec)
    (max k₁.maxVar (max v₁.maxVar (max s0₁.maxVar (max p0₁.maxVar (max anc₁.maxVar nm₁.maxVar))))) + 1
  let j1 := m1 + 1
  let m2 := max (bfvBMax spec)
    (max k₂.maxVar (max v₂.maxVar (max s0₂.maxVar (max p0₂.maxVar (max anc₂.maxVar nm₂.maxVar))))) + 1
  let j2 := m2 + 1
  refine ⟨fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (bfvTwoA spec) fun y hy =>
      hSpec y (by dsimp only [bfvTwoA, NumTerm.maxVar] at hy; omega) ρ L hC,
    fun sm => ⟨fun ρ L hC => evalSub_congr_maxVar
        (updateEnv s₁ m1 sm) (updateEnv s₂ m2 sm) ρ L spec.wTerm fun y hy => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        exact hSpec y (by omega) ρ L hC,
      fun sj => ?_⟩⟩
  let e1 := updateEnv (updateEnv s₁ m1 sm) j1 sj
  let e2 := updateEnv (updateEnv s₂ m2 sm) j2 sj
  have u1 : ∀ {t : NumTerm}, t.maxVar < m1 → ∀ ρ L, evalSub e1 ρ L t = evalSub s₁ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e1 s₁ ρ L _ fun y hy => by
      dsimp only [e1]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have u2 : ∀ {t : NumTerm}, t.maxVar < m2 → ∀ ρ L, evalSub e2 ρ L t = evalSub s₂ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e2 s₂ ρ L _ fun y hy => by
      dsimp only [e2]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  exact sameArithShapeEnv_dfsPopGateMJBody spec W_walk
    (by omega) (by omega) (by omega) (by omega)
    (fun y hy ρ L hC => by
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
          updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      exact hSpec y hy ρ L hC)
    (fun ρ L hC => by rw [u1 (t := k₁) (by omega), u2 (t := k₂) (by omega)]; exact hk ρ L hC)
    (fun ρ L hC => by rw [u1 (t := v₁) (by omega), u2 (t := v₂) (by omega)]; exact hv ρ L hC)
    (fun ρ L hC => by rw [u1 (t := s0₁) (by omega), u2 (t := s0₂) (by omega)]; exact hs0 ρ L hC)
    (fun ρ L hC => by rw [u1 (t := p0₁) (by omega), u2 (t := p0₂) (by omega)]; exact hp0 ρ L hC)
    (fun ρ L hC => by rw [u1 (t := anc₁) (by omega), u2 (t := anc₂) (by omega)]; exact hanc ρ L hC)
    (fun ρ L hC => by rw [u1 (t := nm₁) (by omega), u2 (t := nm₂) (by omega)]; exact hnm ρ L hC)
    (fun _ _ _ => by
      rw [updateEnv_ne _ _ (by omega), updateEnv_same,
          updateEnv_ne _ _ (by omega), updateEnv_same])
    (fun _ _ _ => by rw [updateEnv_same, updateEnv_same])

/-- Introduces `dfsPopGateAt` from `(pm, pj)` above `bfvBMax`. -/
def v0_dfsPopGateAt_intro (spec : BFVSpec) (W_walk : Nat)
    (kT vT s0T p0T ancT nmT : NumTerm) (pm pj : Nat)
    (hpm : bfvBMax spec < pm) (hpj : bfvBMax spec < pj) :
    V0ExtProof [.lt (.var pm) (bfvTwoA spec), .lt (.var pj) spec.wTerm,
      dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm pj]
      [dfsPopGateAt spec W_walk kT vT s0T p0T ancT nmT] := by
  have hbp := bfvBMax_props spec
  let pmV := max (bfvBMax spec)
    (max kT.maxVar (max vT.maxVar (max s0T.maxVar (max p0T.maxVar (max ancT.maxVar nmT.maxVar))))) + 1
  let pjV := pmV + 1
  dsimp only [dfsPopGateAt]
  refine v0LetTerm (.var pm) (max pjV (max pm pj) + 1) fun pm' hpm' => ?_
  refine v0LetTerm (.var pj) pm' fun pj' hpj' => ?_
  let A : List SigmaB0Form := [.eq (.var pm') (.var pm), .eq (.var pj') (.var pj)]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl
  have hRew : V0ExtProof (A ++ [dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm pj])
      [dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm' pj'] :=
    (v0ShapeEqCond A hA _ _
      (sameArithShapeEnv_dfsPopGateMJBody spec W_walk hpm hpj (by omega) (by omega)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm))).1
  refine v0CutW (dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm' pj') hRew (by v0m) ?_
  refine v0Cut1 (.lt (.var pm') (bfvTwoA spec))
    (v0Arith2 (.eq (.var pm') (.var pm)) (.lt (.var pm) (bfvTwoA spec)) (.lt (.var pm') (bfvTwoA spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var pj') spec.wTerm)
    (v0Arith2 (.eq (.var pj') (.var pj)) (.lt (.var pj) spec.wTerm) (.lt (.var pj') spec.wTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0BExWit pmV (bfvTwoA spec) (.var pm')
    (.bEx pjV spec.wTerm (dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pmV pjV))
    (.bEx pjV spec.wTerm (dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm' pjV))
    ⟨fun ρ L _ => evalSub_upd_fresh pmV (t := spec.wTerm) (by omega) (.var pm') ρ L,
     fun sj => ?_⟩
    (v0W (.ax (.lt (.var pm') (bfvTwoA spec))) (by v0m) (by v0m)) ?_
  · let eL := updateEnv (updateEnv NumTerm.var pmV (.var pm')) pjV sj
    let eR := updateEnv NumTerm.var pjV sj
    have uL : ∀ {t : NumTerm}, t.maxVar < pmV → ∀ ρ L, evalSub eL ρ L t = evalSub eR ρ L t :=
      fun ht ρ L => evalSub_congr_maxVar eL eR ρ L _ fun y hy => by
        dsimp only [eL, eR]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
    exact sameArithShapeEnv_dfsPopGateMJBody spec W_walk
      (by omega) (by omega) (by omega) (by omega)
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun ρ L _ => uL (t := kT) (by omega) ρ L)
      (fun ρ L _ => uL (t := vT) (by omega) ρ L)
      (fun ρ L _ => uL (t := s0T) (by omega) ρ L)
      (fun ρ L _ => uL (t := p0T) (by omega) ρ L)
      (fun ρ L _ => uL (t := ancT) (by omega) ρ L)
      (fun ρ L _ => uL (t := nmT) (by omega) ρ L)
      (fun _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by rw [updateEnv_same, updateEnv_same])
  · exact v0BExWit pjV spec.wTerm (.var pj')
      (dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm' pjV)
      (dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm' pj')
      (sameArithShapeEnv_dfsPopGateMJBody spec W_walk
        (by omega) (by omega) (by omega) (by omega)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj') ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj') ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj') ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj') ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj') ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj') ρ L)
        (fun _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by rw [updateEnv_same]))
      (v0W (.ax (.lt (.var pj') spec.wTerm)) (by v0m) (by v0m))
      (v0W (.ax (dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm' pj')) (by v0m) (by v0m))

/-- Eliminates `dfsPopGateAt` into fresh `(pm, pj)` above `bound` and `bfvBMax`. -/
def v0_dfsPopGateAt_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT vT s0T p0T ancT nmT : NumTerm) (bound : Nat)
    (h : ∀ pm pj : Nat, bfvBMax spec < pm → bound < pm → pm < pj →
      V0ExtProof (.lt (.var pm) (bfvTwoA spec) :: .lt (.var pj) spec.wTerm ::
        dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm pj :: Γ) Δ) :
    V0ExtProof (dfsPopGateAt spec W_walk kT vT s0T p0T ancT nmT :: Γ) Δ := by
  have hbp := bfvBMax_props spec
  let pmV := max (bfvBMax spec)
    (max kT.maxVar (max vT.maxVar (max s0T.maxVar (max p0T.maxVar (max ancT.maxVar nmT.maxVar))))) + 1
  let pjV := pmV + 1
  dsimp only [dfsPopGateAt]
  refine v0BExElimBnd pmV (bfvTwoA spec) _ (max bound pjV + 1)
    (fun pm => .bEx pjV spec.wTerm (dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm pjV))
    (fun pm hpm => ⟨fun ρ L _ => evalSub_upd_fresh pmV (t := spec.wTerm) (by omega) (.var pm) ρ L,
      fun sj => ?_⟩)
    fun pm hpm => v0SwapL _ _ ?_
  · let eL := updateEnv (updateEnv NumTerm.var pmV (.var pm)) pjV sj
    let eR := updateEnv NumTerm.var pjV sj
    have uL : ∀ {t : NumTerm}, t.maxVar < pmV → ∀ ρ L, evalSub eL ρ L t = evalSub eR ρ L t :=
      fun ht ρ L => evalSub_congr_maxVar eL eR ρ L _ fun y hy => by
        dsimp only [eL, eR]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
    exact sameArithShapeEnv_dfsPopGateMJBody spec W_walk
      (by omega) (by omega) (by omega) (by omega)
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun ρ L _ => uL (t := kT) (by omega) ρ L)
      (fun ρ L _ => uL (t := vT) (by omega) ρ L)
      (fun ρ L _ => uL (t := s0T) (by omega) ρ L)
      (fun ρ L _ => uL (t := p0T) (by omega) ρ L)
      (fun ρ L _ => uL (t := ancT) (by omega) ρ L)
      (fun ρ L _ => uL (t := nmT) (by omega) ρ L)
      (fun _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by rw [updateEnv_same, updateEnv_same])
  · refine v0BExElimBnd pjV spec.wTerm _ (pm + 1)
      (fun pj => dfsPopGateMJBody spec W_walk kT vT s0T p0T ancT nmT pm pj)
      (fun pj _ => sameArithShapeEnv_dfsPopGateMJBody spec W_walk
        (by omega) (by omega) (by omega) (by omega)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj) ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj) ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj) ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj) ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj) ρ L)
        (fun ρ L _ => evalSub_upd_fresh pjV (by omega) (.var pj) ρ L)
        (fun _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by rw [updateEnv_same]))
      fun pj hpj => ?_
    exact v0WL (h pm pj (by omega) (by omega) (by omega)) (by v0m)

/-- Totality of `dfsPopGateAt` under `multiRunForm`, `kT < M`, `s0T + p0T < Q`, and component bounds. -/
def v0_dfsPopGateAt_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT s0T p0T ancT nmT : NumTerm) (bound : Nat)
    (hRun : multiRunForm (walkJobSpec spec) W_walk ∈ Γ)
    (hkLt : .lt kT (walkM spec) ∈ Γ)
    (hq0Lt : .lt (.add s0T p0T) (walkQ spec) ∈ Γ)
    (hs0Lt : .lt s0T (walkQ spec) ∈ Γ) (hp0Lt : .lt p0T (walkQ spec) ∈ Γ)
    (hancLt : .lt ancT (dfsQ3 spec) ∈ Γ)
    (h : ∀ v : Nat, bound < v →
      V0ExtProof (.lt (.var v) (dfsV spec) ::
        dfsPopGateAt spec W_walk kT (.var v) s0T p0T ancT nmT :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0_dfsLookupMJ_tot spec W_walk kT (.add s0T p0T) (max bound (bfvBMax spec) + 1)
    hRun hkLt hq0Lt fun pm pj hpm hpj => ?_
  have hpmB : bfvBMax spec < pm := by omega
  have hpjB : bfvBMax spec < pj := by omega
  have finishV : ∀ {Γ' : List SigmaB0Form} (vExpr : NumTerm),
      (∀ φ ∈ Γ, φ ∈ Γ') →
      (.lt (.var pm) (bfvTwoA spec) ∈ Γ') →
      (.lt (.var pj) spec.wTerm ∈ Γ') →
      V0ExtProof Γ' [.lt vExpr (dfsV spec)] →
      V0ExtProof Γ' [dfsPopGateMJBody spec W_walk kT vExpr s0T p0T ancT nmT pm pj] →
      V0ExtProof Γ' Δ := fun {Γ'} vExpr hSub hpmL hpjL hvLt hBody => by
    refine v0Cut1 (.lt vExpr (dfsV spec)) hvLt ?_
    refine v0Cut1 (dfsPopGateMJBody spec W_walk kT vExpr s0T p0T ancT nmT pm pj)
      (v0WL hBody fun _ hx => .tail _ hx) ?_
    refine v0LetTerm vExpr (max bound pj + 1) fun v hv => ?_
    refine v0Cut1 (.lt (.var v) (dfsV spec))
      (v0Arith2 (.eq (.var v) vExpr) (.lt vExpr (dfsV spec)) (.lt (.var v) (dfsV spec))
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (.head _) (.tail _ (.tail _ (.head _))) (by v0m)) ?_
    let Av : List SigmaB0Form := [.eq (.var v) vExpr]
    have hAv : ∀ γ ∈ Av, γ.isArithAtom = true := fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl; rfl
    have hRewV : V0ExtProof (Av ++ [dfsPopGateMJBody spec W_walk kT vExpr s0T p0T ancT nmT pm pj])
        [dfsPopGateMJBody spec W_walk kT (.var v) s0T p0T ancT nmT pm pj] :=
      (v0ShapeEqCond Av hAv _ _
        (sameArithShapeEnv_dfsPopGateMJBody spec W_walk hpmB hpjB hpmB hpjB
          (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
    refine v0CutW (dfsPopGateMJBody spec W_walk kT (.var v) s0T p0T ancT nmT pm pj) hRewV
      (v0MemCons (.tail _ (.head _))
        (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil)) ?_
    refine v0CutW (dfsPopGateAt spec W_walk kT (.var v) s0T p0T ancT nmT)
      (v0_dfsPopGateAt_intro spec W_walk kT (.var v) s0T p0T ancT nmT pm pj hpmB hpjB)
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hpmL)))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hpjL)))))
          (v0MemCons (.head _) v0MemNil))) ?_
    exact v0WL (h v (by omega))
      (v0MemCons (.tail _ (.tail _ (.head _)))
        (v0MemCons (.head _)
          fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hSub φ hφ))))))))
  refine v0LEM (dfsGateForm spec pm pj nmT) ?_ ?_
  · let vE := dfsPack spec s0T p0T ancT (numConst 2)
    exact finishV vE (fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ hx))))
      (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
      (v0Cut1 (.lt (numConst 2) (numConst 3))
        (v0WL (v0ArithTrue (.lt (numConst 2) (numConst 3)) rfl fun _ _ => by
          simp [satArithAtom]) v0MemNil)
        (v0WL (v0_dfsPack_lt spec s0T p0T ancT (numConst 2))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hs0Lt)))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp0Lt)))))
              (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hancLt)))))
                (v0MemCons (.head _) v0MemNil))))))
      (.andR _ _
        (v0W (.ax (dfsLookupMJ spec W_walk kT (.add s0T p0T) (.var pm) (.var pj))) (by v0m) (by v0m))
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (dfsGateForm spec pm pj nmT)) (by v0m) (by v0m))
          (v0WL (v0ArithTrue (.eq vE vE) rfl fun _ _ => by simp [satArithAtom]) v0MemNil))))
  · let vE := dfsPack spec s0T p0T ancT .one
    exact finishV vE (fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ hx))))
      (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
      (v0Cut1 (.lt .one (numConst 3))
        (v0WL (v0ArithTrue (.lt .one (numConst 3)) rfl fun _ _ => by
          simp [satArithAtom]) v0MemNil)
        (v0WL (v0_dfsPack_lt spec s0T p0T ancT .one)
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hs0Lt)))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp0Lt)))))
              (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hancLt)))))
                (v0MemCons (.head _) v0MemNil))))))
      (.andR _ _
        (v0W (.ax (dfsLookupMJ spec W_walk kT (.add s0T p0T) (.var pm) (.var pj))) (by v0m) (by v0m))
        (.orR₂ _ _ (.andR _ _
          (v0W (.ax (.neg (dfsGateForm spec pm pj nmT))) (by v0m) (by v0m))
          (v0WL (v0ArithTrue (.eq vE vE) rfl fun _ _ => by simp [satArithAtom]) v0MemNil))))

/-- Functionality of `dfsPopGateAt` under `multiRunForm`, `kT < M`, and `s0T + p0T < Q`. -/
def v0_dfsPopGateAt_fun (spec : BFVSpec) (W_walk : Nat)
    (kT v₁ v₂ s0T p0T ancT nmT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt (.add s0T p0T) (walkQ spec),
      dfsPopGateAt spec W_walk kT v₁ s0T p0T ancT nmT,
      dfsPopGateAt spec W_walk kT v₂ s0T p0T ancT nmT]
      [.eq v₁ v₂] := by
  refine v0WL (Γ := [dfsPopGateAt spec W_walk kT v₁ s0T p0T ancT nmT,
      dfsPopGateAt spec W_walk kT v₂ s0T p0T ancT nmT,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt (.add s0T p0T) (walkQ spec)]) ?_ (by v0m)
  refine v0_dfsPopGateAt_elim spec W_walk kT v₁ s0T p0T ancT nmT 0 fun pm₁ pj₁ hpm1 _ hpj1 => ?_
  refine v0WL (Γ := [dfsPopGateAt spec W_walk kT v₂ s0T p0T ancT nmT,
      .lt (.var pm₁) (bfvTwoA spec), .lt (.var pj₁) spec.wTerm,
      dfsPopGateMJBody spec W_walk kT v₁ s0T p0T ancT nmT pm₁ pj₁,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt (.add s0T p0T) (walkQ spec)]) ?_ (by v0m)
  refine v0_dfsPopGateAt_elim spec W_walk kT v₂ s0T p0T ancT nmT pj₁ fun pm₂ pj₂ hpm2 _ hpj2 => ?_
  have hpj1B : bfvBMax spec < pj₁ := by omega
  have hpj2B : bfvBMax spec < pj₂ := by omega
  refine v0WL (Γ := [dfsPopGateMJBody spec W_walk kT v₂ s0T p0T ancT nmT pm₂ pj₂,
      dfsPopGateMJBody spec W_walk kT v₁ s0T p0T ancT nmT pm₁ pj₁,
      .lt (.add s0T p0T) (walkQ spec), .lt (.var pj₁) spec.wTerm, .lt (.var pj₂) spec.wTerm,
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  dsimp only [dfsPopGateMJBody]
  refine v0AndL _ _ ?_
  refine v0WL (Γ := [.and (dfsLookupMJ spec W_walk kT (.add s0T p0T) (.var pm₁) (.var pj₁))
        (dfsPopGateCaseBody spec v₁ s0T p0T ancT nmT pm₁ pj₁),
      dfsLookupMJ spec W_walk kT (.add s0T p0T) (.var pm₂) (.var pj₂),
      dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₂ pj₂,
      .lt (.add s0T p0T) (walkQ spec), .lt (.var pj₁) spec.wTerm, .lt (.var pj₂) spec.wTerm,
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  refine v0AndL _ _ ?_
  refine v0CutW (.and (.eq (.var pm₁) (.var pm₂)) (.eq (.var pj₁) (.var pj₂)))
    (v0_dfsLookupMJ_fun spec W_walk kT (.add s0T p0T) (.var pm₁) (.var pj₁) (.var pm₂) (.var pj₂))
    (by v0m) ?_
  refine v0AndL _ _ ?_
  let A : List SigmaB0Form := [.eq (.var pm₁) (.var pm₂), .eq (.var pj₁) (.var pj₂)]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl
  have hRew2 : V0ExtProof
      (A ++ [dfsPopGateMJBody spec W_walk kT v₂ s0T p0T ancT nmT pm₂ pj₂])
      [dfsPopGateMJBody spec W_walk kT v₂ s0T p0T ancT nmT pm₁ pj₁] :=
    (v0ShapeEqCond A hA _ _
      (sameArithShapeEnv_dfsPopGateMJBody spec W_walk hpm2 hpj2B hpm1 hpj1B
        (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm))).1
  have hCase2 : V0ExtProof
      [.eq (.var pm₁) (.var pm₂), .eq (.var pj₁) (.var pj₂),
       dfsLookupMJ spec W_walk kT (.add s0T p0T) (.var pm₂) (.var pj₂),
       dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₂ pj₂]
      [dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₁ pj₁] :=
    v0Cut1 (dfsPopGateMJBody spec W_walk kT v₂ s0T p0T ancT nmT pm₂ pj₂)
      (.andR _ _
        (v0W (.ax (dfsLookupMJ spec W_walk kT (.add s0T p0T) (.var pm₂) (.var pj₂))) (by v0m) (by v0m))
        (v0W (.ax (dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₂ pj₂)) (by v0m) (by v0m)))
      (v0CutW (dfsPopGateMJBody spec W_walk kT v₂ s0T p0T ancT nmT pm₁ pj₁) hRew2 (by v0m)
        (v0AndL _ _ (v0W (.ax (dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₁ pj₁)) (by v0m) (by v0m))))
  refine v0CutW (dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₁ pj₁) hCase2 (by v0m) ?_
  let Gt := dfsGateForm spec pm₁ pj₁ nmT
  refine v0WL (Γ := [dfsPopGateCaseBody spec v₁ s0T p0T ancT nmT pm₁ pj₁,
      dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₁ pj₁]) ?_ (by v0m)
  refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
  · refine v0WL (Γ := [dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₁ pj₁,
        Gt, .eq v₁ (dfsPack spec s0T p0T ancT (numConst 2))]) ?_ (by v0m)
    dsimp only [dfsPopGateCaseBody]
    refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
    · exact v0Arith2 (.eq v₁ (dfsPack spec s0T p0T ancT (numConst 2)))
        (.eq v₂ (dfsPack spec s0T p0T ancT (numConst 2))) (.eq v₁ v₂) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)
    · exact v0W (.negL Gt (.ax Gt)) (by v0m) v0MemNil
  · refine v0WL (Γ := [dfsPopGateCaseBody spec v₂ s0T p0T ancT nmT pm₁ pj₁,
        .neg Gt, .eq v₁ (dfsPack spec s0T p0T ancT .one)]) ?_ (by v0m)
    dsimp only [dfsPopGateCaseBody]
    refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
    · exact v0W (.negL Gt (.ax Gt)) (by v0m) v0MemNil
    · exact v0Arith2 (.eq v₁ (dfsPack spec s0T p0T ancT .one))
        (.eq v₂ (dfsPack spec s0T p0T ancT .one)) (.eq v₁ v₂) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)

end PNP.VLVNLSecondOrder
