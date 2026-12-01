/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToVLTreeWalkExec

/-!
# `VNC¹ ⊆ VL` Phase 2c: Standalone `DFS` Invariants & Inner-to-Outer Subtree Lockstep

This module establishes the `V⁰` invariant and subtree-simulation machinery for `vl_bfv_dfs`
atop `PNP.VNC1ToVLTreeWalkExec`:

1. **Shifted State Packing (`dfsShiftPack`, `v0_dfsShiftPack_bounds`):**
   Embeds an inner subtree configuration `(s, p, vs, mode)` into outer child slot `r < 8` with
   accumulated bitmask `mask < 512` via `(8 * s, p * 8 + r, vs * 512 + mask, mode)`.
2. **Standalone `DFS` Run Invariant (`dfsStepGoodAt`, `dfsRunGoodForm`):**
   Packages per-step scale divisibility (`s = 1 ∨ ∃ s₀ < Q, s = s₀ * 8`), `s * effM^3 ≤ 8 * a^3`,
   active non-halting (`τ < T → mode = 0 ∨ 1 < s`), and `walkHaltsForm` alignment (`d + effM ≤ 2 * a`).
3. **Dummy, Leaf & Subtree Lockstep Theorems (`v0_dfsRunGood_dummy`, `v0_dfsRunGood_leaf`, `v0_dfs_lockstep`):**
   Proves 1-step `dfsRunGoodForm` certificates for dummy (`m = 0`) and leaf (`a ≤ m < 2 * a`)
   roots, and proves by `Σ^B_0`-induction that outer `DFS(mj₀)` simulates all `0 ≤ τ ≤ T_r` steps
   of any child `DFS(mj_r)` in exact lockstep.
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

private theorem maxVar_numConst (k : Nat) : (numConst k).maxVar = 0 := by
  induction k with
  | zero => rfl
  | succ _ _ => simp

private def v0Pull2 {a b c : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    (h : V0ExtProof (c :: a :: b :: Γ) Δ) : V0ExtProof (a :: b :: c :: Γ) Δ :=
  v0WL h (v0MemCons (.tail _ (.tail _ (.head _)))
    (v0MemCons (.head _)
      (v0MemCons (.tail _ (.head _)) fun _ hx => .tail _ (.tail _ (.tail _ hx)))))

private def v0_dfsCell_congrL (spec : BFVSpec) (W_walk W_dfs : Nat)
    (k₁ t₁ u₁ k₂ t₂ u₂ : NumTerm) :
    V0ExtProof [.eq k₁ k₂, .eq t₁ t₂, .eq u₁ u₂,
      .mem ((dfsJobSpec spec W_walk).cellIdx k₁ t₁ u₁) W_dfs]
      [.mem ((dfsJobSpec spec W_walk).cellIdx k₂ t₂ u₂) W_dfs] := by
  let A : List SigmaB0Form := [.eq k₁ k₂, .eq t₁ t₂, .eq u₁ u₂]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl | rfl <;> rfl
  exact (v0ShapeEqCond A hA
    (.mem ((dfsJobSpec spec W_walk).cellIdx k₁ t₁ u₁) W_dfs)
    (.mem ((dfsJobSpec spec W_walk).cellIdx k₂ t₂ u₂) W_dfs)
    ⟨rfl, fun ρ L hsat => by
      have hk : k₁.evalLen ρ L = k₂.evalLen ρ L := of_decide_eq_true (hsat _ (.head _))
      have ht : t₁.evalLen ρ L = t₂.evalLen ρ L := of_decide_eq_true (hsat _ (.tail _ (.head _)))
      have hu : u₁.evalLen ρ L = u₂.evalLen ρ L :=
        of_decide_eq_true (hsat _ (.tail _ (.tail _ (.head _))))
      dsimp only [dfsJobSpec, VLJobSpec.cellIdx, evalSub, NumTerm.evalLen]
      rw [hk, ht, hu]⟩).1

/-! ## Section 1: Shifted State Packing & Scale Divisibility (`dfsShiftPack`, `dfsScaleStepForm`) -/

/-- Shifted outer scale `8 * sT`. -/
def dfsShiftS (sT : NumTerm) : NumTerm := .mul (numConst 8) sT

/-- Shifted outer path `pT * 8 + rT`. -/
def dfsShiftP (rT pT : NumTerm) : NumTerm := .add (.mul pT (numConst 8)) rT

/-- Shifted outer value stack `vsT * 512 + maskT`. -/
def dfsShiftVS (maskT vsT : NumTerm) : NumTerm := .add (.mul vsT (numConst 512)) maskT

/-- Shifted packed state `dfsPack spec (8 * sT) (pT * 8 + rT) (vsT * 512 + maskT) modeT`. -/
def dfsShiftPack (spec : BFVSpec) (rT maskT sT pT vsT modeT : NumTerm) : NumTerm :=
  dfsPack spec (dfsShiftS sT) (dfsShiftP rT pT) (dfsShiftVS maskT vsT) modeT

/-- Component bounds for `dfsShiftPack` whenever `sT ≤ a^3`, `0 < a`, `pT < sT`, `vsT < sT^3`,
`rT < 8`, `maskT < 512`, `modeT < 3`. -/
def v0_dfsShiftPack_lt (spec : BFVSpec) (rT maskT sT pT vsT modeT : NumTerm) :
    V0ExtProof [.lt .zero spec.aTerm, .le sT (dfsCube spec.aTerm),
      .lt pT sT, .lt vsT (dfsCube sT),
      .lt rT (numConst 8), .lt maskT (numConst 512), .lt modeT (numConst 3)]
      [.lt (dfsShiftPack spec rT maskT sT pT vsT modeT) (dfsV spec)] := by
  refine v0Cut1 (.lt (dfsShiftS sT) (walkQ spec))
    (v0Arith2 (.lt .zero spec.aTerm) (.le sT (dfsCube spec.aTerm))
      (.lt (dfsShiftS sT) (walkQ spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsShiftS, dfsCube, walkQ, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst]
        have ha3 : 1 ≤ spec.aTerm.evalLen ρ L * (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (dfsShiftP rT pT) (dfsShiftS sT))
    (v0Arith2 (.lt pT sT) (.lt rT (numConst 8)) (.lt (dfsShiftP rT pT) (dfsShiftS sT))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsShiftP, dfsShiftS, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (dfsShiftP rT pT) (walkQ spec))
    (v0Arith2 (.lt (dfsShiftP rT pT) (dfsShiftS sT)) (.lt (dfsShiftS sT) (walkQ spec))
      (.lt (dfsShiftP rT pT) (walkQ spec)) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.lt (dfsShiftVS maskT vsT) (.mul (dfsCube sT) (numConst 512)))
    (v0_pair_lt vsT maskT (dfsCube sT) (numConst 512)) (by v0m) ?_
  refine v0Cut1 (.lt (dfsShiftVS maskT vsT) (dfsQ3 spec))
    (v0Arith2 (.lt (dfsShiftVS maskT vsT) (.mul (dfsCube sT) (numConst 512)))
      (.lt (dfsShiftS sT) (walkQ spec))
      (.lt (dfsShiftVS maskT vsT) (dfsQ3 spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsShiftS, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 h2
        have hEq : (sT.evalLen ρ L * (sT.evalLen ρ L * sT.evalLen ρ L)) * 512 =
            (8 * sT.evalLen ρ L) * ((8 * sT.evalLen ρ L) * (8 * sT.evalLen ρ L)) := by ring_nf
        have hLe : (8 * sT.evalLen ρ L) * ((8 * sT.evalLen ρ L) * (8 * sT.evalLen ρ L)) ≤
            (walkQ spec).evalLen ρ L * ((walkQ spec).evalLen ρ L * (walkQ spec).evalLen ρ L) :=
          Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  exact v0WL (v0_dfsPack_lt spec (dfsShiftS sT) (dfsShiftP rT pT) (dfsShiftVS maskT vsT) modeT)
    (by v0m)

/-- Scale divisibility invariant `s = 1 ∨ ∃ s₀ < Q, s = s₀ * 8`. -/
def dfsScaleStepForm (spec : BFVSpec) (sT : NumTerm) : SigmaB0Form :=
  let s0V := max (bfvBMax spec) sT.maxVar + 1
  .or (.eq sT .one) (.bEx s0V (walkQ spec) (.eq sT (.mul (.var s0V) (numConst 8))))

/-- `SameArithShapeEnv` congruence for `dfsScaleStepForm`. -/
theorem sameArithShapeEnv_dfsScaleStep {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) {s₁ s₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L s₁ = evalSub sub₂ ρ L s₂) :
    SameArithShapeEnv C sub₁ sub₂ (dfsScaleStepForm spec s₁) (dfsScaleStepForm spec s₂) := by
  have hT := walkTerms_maxVar_le spec
  let v1 := max (bfvBMax spec) s₁.maxVar + 1
  let v2 := max (bfvBMax spec) s₂.maxVar + 1
  refine ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L s₁ = 1 ↔ evalSub sub₂ ρ L s₂ = 1; rw [hs ρ L hC],
    ⟨fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
        hSpec y (by omega) ρ L hC,
     fun ss0 ρ L hC => by
      have u1 := evalSub_congr_maxVar (updateEnv sub₁ v1 ss0) sub₁ ρ L s₁ fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [v1]; omega)]
      have u2 := evalSub_congr_maxVar (updateEnv sub₂ v2 ss0) sub₂ ρ L s₂ fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [v2]; omega)]
      have c1 : evalSub (updateEnv sub₁ v1 ss0) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      have c2 : evalSub (updateEnv sub₂ v2 ss0) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      show evalSub (updateEnv sub₁ v1 ss0) ρ L s₁ =
          (updateEnv sub₁ v1 ss0 v1).evalLen ρ L * evalSub (updateEnv sub₁ v1 ss0) ρ L (numConst 8) ↔
        evalSub (updateEnv sub₂ v2 ss0) ρ L s₂ =
          (updateEnv sub₂ v2 ss0 v2).evalLen ρ L * evalSub (updateEnv sub₂ v2 ss0) ρ L (numConst 8)
      rw [u1, u2, c1, c2, updateEnv_same, updateEnv_same, hs ρ L hC]⟩⟩

/-- Introduces `dfsScaleStepForm spec (8 * sT)` from `sT < Q`. -/
def v0_dfsScaleStep_mul8 (spec : BFVSpec) (sT : NumTerm) :
    V0ExtProof [.lt sT (walkQ spec)] [dfsScaleStepForm spec (dfsShiftS sT)] := by
  let s0V := max (bfvBMax spec) (dfsShiftS sT).maxVar + 1
  have hsLt : sT.maxVar < s0V := by
    dsimp only [s0V, dfsShiftS, NumTerm.maxVar]; rw [maxVar_numConst 8]; omega
  refine .orR₂ _ _ (v0BExWit s0V (walkQ spec) sT
    (.eq (dfsShiftS sT) (.mul (.var s0V) (numConst 8)))
    (.eq (dfsShiftS sT) (.mul sT (numConst 8)))
    (fun ρ L _ => by
      have u := evalSub_upd_fresh s0V (t := dfsShiftS sT)
        (by dsimp only [s0V]; omega) sT ρ L
      have c1 : evalSub (updateEnv NumTerm.var s0V sT) ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      have c2 : evalSub NumTerm.var ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      show evalSub (updateEnv NumTerm.var s0V sT) ρ L (dfsShiftS sT) =
          (updateEnv NumTerm.var s0V sT s0V).evalLen ρ L *
            evalSub (updateEnv NumTerm.var s0V sT) ρ L (numConst 8) ↔
        evalSub NumTerm.var ρ L (dfsShiftS sT) = sT.evalLen ρ L * evalSub NumTerm.var ρ L (numConst 8)
      rw [u, c1, c2, updateEnv_same]; rfl)
    (v0W (.ax (.lt sT (walkQ spec))) (by v0m) (by v0m)) ?_)
  exact v0WL (v0ArithTrue (.eq (dfsShiftS sT) (.mul sT (numConst 8))) rfl fun ρ L => by
    simp only [satArithAtom, dfsShiftS, NumTerm.evalLen, evalLen_numConst]
    exact decide_eq_true (Nat.mul_comm 8 _)) v0MemNil

private def v0_dfsUpGuard_contraL {Δ : List SigmaB0Form} (spec : BFVSpec)
    (sT pT vsT s0T : NumTerm) :
    V0ExtProof [dfsUpGuardBad spec sT pT vsT,
      .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT), .eq sT (.mul s0T (numConst 8))] Δ := by
  dsimp only [dfsUpGuardBad]
  refine .orL _ _
    (v0ArithBot2 (.le sT .one) (.lt .one sT) rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (by v0m) (by v0m))
    (.orL _ _
      (v0ArithBot2 (.le sT pT) (.lt pT sT) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
        (by v0m) (by v0m))
      (.orL _ _
        (v0ArithBot2 (.le (dfsCube sT) vsT) (.lt vsT (dfsCube sT)) rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
          (by v0m) (by v0m))
        ?_))
  refine v0_dfsBEx2_elim (max (bfvBMax spec) sT.maxVar) (walkQ spec) (numConst 8)
    (fun q8 r8 => .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8)))
    0
    (fun {C s₁ s₂ x₁ y₁ x₂ y₂} hsE hx hy => ⟨fun ρ L hC => by
        show 0 < evalSub s₁ ρ L y₁ ↔ 0 < evalSub s₂ ρ L y₂; rw [hy ρ L hC],
      fun ρ L hC => by
        have us := evalSub_congr_maxVar s₁ s₂ ρ L sT fun z hz => hsE z (by omega) ρ L hC
        have c8_1 : evalSub s₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        have c8_2 : evalSub s₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        show evalSub s₁ ρ L sT = evalSub s₁ ρ L x₁ * evalSub s₁ ρ L (numConst 8) + evalSub s₁ ρ L y₁ ↔
          evalSub s₂ ρ L sT = evalSub s₂ ρ L x₂ * evalSub s₂ ρ L (numConst 8) + evalSub s₂ ρ L y₂
        rw [us, c8_1, c8_2, hx ρ L hC, hy ρ L hC]⟩)
    fun q8 r8 _ _ _ => ?_
  refine v0WL (Γ := [.and (.lt .zero (.var r8))
        (.eq sT (.add (.mul (.var q8) (numConst 8)) (.var r8))),
      .lt (.var r8) (numConst 8), .eq sT (.mul s0T (numConst 8))]) ?_ (by v0m)
  refine v0AndL _ _ ?_
  exact v0W
    (V0ExtProof.basicArith
      (Γ := [.lt .zero (.var r8), .lt (.var r8) (numConst 8),
             .eq sT (.add (.mul (.var q8) (numConst 8)) (.var r8)),
             .eq sT (.mul s0T (numConst 8))])
      (Δ := [])
      (fun φ hφ => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl | rfl <;> rfl)
      fun ρ L hall => by
        have h1 := of_decide_eq_true (hall _ (.head _))
        have h2 := of_decide_eq_true (hall _ (.tail _ (.head _)))
        have h3 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.head _))))
        have h4 := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.head _)))))
        dsimp only [NumTerm.evalLen] at h1 h2 h3 h4
        simp only [evalLen_numConst] at h2 h3 h4
        omega)
    (by v0m) v0MemNil

/-- Refutes `dfsUpGuardBad spec sT pT vsT` whenever `1 < sT`, `pT < sT`, `vsT < sT^3`, and
`dfsScaleStepForm spec sT`. -/
def v0_dfsScaleStep_not_guardBad (spec : BFVSpec) (sT pT vsT : NumTerm) :
    V0ExtProof [.lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
      dfsScaleStepForm spec sT, dfsUpGuardBad spec sT pT vsT] [] := by
  have hT := walkTerms_maxVar_le spec
  let s0V := max (bfvBMax spec) sT.maxVar + 1
  refine v0WL (Γ := [dfsScaleStepForm spec sT, .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
      dfsUpGuardBad spec sT pT vsT]) ?_ (by v0m)
  dsimp only [dfsScaleStepForm]
  refine .orL _ _ ?_ ?_
  · exact v0ArithBot2 (.eq sT .one) (.lt .one sT) rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (by v0m) (by v0m)
  · refine v0BExElimBnd s0V (walkQ spec) _ (s0V + 1)
      (fun s0 => .eq sT (.mul (.var s0) (numConst 8)))
      (fun s0 _ ρ L _ => by
        have u := evalSub_upd_fresh s0V (t := sT) (by dsimp only [s0V]; omega) (.var s0) ρ L
        have c1 : evalSub (updateEnv NumTerm.var s0V (.var s0)) ρ L (numConst 8) = 8 :=
          evalLen_numConst 8 _ L
        have c2 : evalSub NumTerm.var ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        show evalSub (updateEnv NumTerm.var s0V (.var s0)) ρ L sT =
            (updateEnv NumTerm.var s0V (.var s0) s0V).evalLen ρ L *
              evalSub (updateEnv NumTerm.var s0V (.var s0)) ρ L (numConst 8) ↔
          evalSub NumTerm.var ρ L sT = ρ s0 * evalSub NumTerm.var ρ L (numConst 8)
        rw [u, c1, c2, updateEnv_same]; rfl)
      fun s0 _ => ?_
    exact v0WL (v0_dfsUpGuard_contraL spec sT pT vsT (.var s0)) (by v0m)

/-! ## Section 2: Standalone `DFS` Step & Run Invariants (`dfsStepGoodAt`, `dfsRunGoodForm`) -/

/-- Unquantified core of `dfsStepGoodAt` on `(sT, pT, vsT, modeT, dT, mjCurT)`. -/
def dfsStepGoodCore (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT τT sT pT vsT modeT dT mjCurT : NumTerm) : SigmaB0Form :=
  .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjT τT (dfsPack spec sT pT vsT modeT)) W_dfs)
    (.and (.and (.le .one sT) (.and (.lt pT sT) (.lt vsT (dfsCube sT))))
      (.and (dfsScaleStepForm spec sT)
        (.and (.le (.mul sT (dfsCube effMT)) (.mul (numConst 8) (dfsCube spec.aTerm)))
          (.and (.imp (.lt τT TT) (.or (.eq modeT .zero) (.lt .one sT)))
            (.and (.le (.add dT effMT) (bfvTwoA spec))
                  (walkHaltsForm spec W_walk mjT (.add sT pT) dT mjCurT))))))

/-- `SameArithShapeEnv` congruence for `dfsStepGoodCore`. -/
theorem sameArithShapeEnv_dfsStepGoodCore {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk W_dfs : Nat)
    {mj₁ ef₁ t₁ τ₁ s₁ p₁ vs₁ md₁ d₁ mc₁ mj₂ ef₂ t₂ τ₂ s₂ p₂ vs₂ md₂ d₂ mc₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hmj : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L mj₁ = evalSub sub₂ ρ L mj₂)
    (hef : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L ef₁ = evalSub sub₂ ρ L ef₂)
    (ht : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L t₁ = evalSub sub₂ ρ L t₂)
    (hτ : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L τ₁ = evalSub sub₂ ρ L τ₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L s₁ = evalSub sub₂ ρ L s₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L p₁ = evalSub sub₂ ρ L p₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vs₁ = evalSub sub₂ ρ L vs₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂)
    (hd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L d₁ = evalSub sub₂ ρ L d₂)
    (hmc : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L mc₁ = evalSub sub₂ ρ L mc₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsStepGoodCore spec W_walk W_dfs mj₁ ef₁ t₁ τ₁ s₁ p₁ vs₁ md₁ d₁ mc₁)
      (dfsStepGoodCore spec W_walk W_dfs mj₂ ef₂ t₂ τ₂ s₂ p₂ vs₂ md₂ d₂ mc₂) := by
  have hbp := bfvBMax_props spec
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hA : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L spec.aTerm = evalSub sub₂ ρ L spec.aTerm :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L spec.aTerm fun y hy => hSpec y (by omega) ρ L hC
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ3 : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsQ3 spec) = evalSub sub₂ ρ L (dfsQ3 spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC
  have hSD : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsS spec) = evalSub sub₂ ρ L (dfsS spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsS spec) fun y hy => hSpec y (by omega) ρ L hC
  have hVD : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsV spec) = evalSub sub₂ ρ L (dfsV spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsV spec) fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨⟨rfl, fun ρ L hC => by
      dsimp only [dfsJobSpec, VLJobSpec.cellIdx, dfsPack]
      have c3_1 : evalSub sub₁ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
      have c3_2 : evalSub sub₂ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
      show ((evalSub sub₁ ρ L mj₁ * (evalSub sub₁ ρ L (dfsS spec) + 1) + evalSub sub₁ ρ L τ₁) *
            evalSub sub₁ ρ L (dfsV spec)) +
          (((evalSub sub₁ ρ L s₁ * evalSub sub₁ ρ L (walkQ spec) + evalSub sub₁ ρ L p₁) *
            evalSub sub₁ ρ L (dfsQ3 spec) + evalSub sub₁ ρ L vs₁) *
            evalSub sub₁ ρ L (numConst 3) + evalSub sub₁ ρ L md₁) =
        ((evalSub sub₂ ρ L mj₂ * (evalSub sub₂ ρ L (dfsS spec) + 1) + evalSub sub₂ ρ L τ₂) *
            evalSub sub₂ ρ L (dfsV spec)) +
          (((evalSub sub₂ ρ L s₂ * evalSub sub₂ ρ L (walkQ spec) + evalSub sub₂ ρ L p₂) *
            evalSub sub₂ ρ L (dfsQ3 spec) + evalSub sub₂ ρ L vs₂) *
            evalSub sub₂ ρ L (numConst 3) + evalSub sub₂ ρ L md₂)
      rw [c3_1, c3_2, hmj ρ L hC, hSD ρ L hC, hτ ρ L hC, hVD ρ L hC,
          hs ρ L hC, hQ ρ L hC, hp ρ L hC, hQ3 ρ L hC, hvs ρ L hC, hmd ρ L hC]⟩,
    ⟨⟨fun ρ L hC => by show 1 ≤ evalSub sub₁ ρ L s₁ ↔ 1 ≤ evalSub sub₂ ρ L s₂; rw [hs ρ L hC],
      ⟨fun ρ L hC => by
          show evalSub sub₁ ρ L p₁ < evalSub sub₁ ρ L s₁ ↔
            evalSub sub₂ ρ L p₂ < evalSub sub₂ ρ L s₂
          rw [hp ρ L hC, hs ρ L hC],
       fun ρ L hC => by
          dsimp only [dfsCube]
          show evalSub sub₁ ρ L vs₁ <
              evalSub sub₁ ρ L s₁ * (evalSub sub₁ ρ L s₁ * evalSub sub₁ ρ L s₁) ↔
            evalSub sub₂ ρ L vs₂ <
              evalSub sub₂ ρ L s₂ * (evalSub sub₂ ρ L s₂ * evalSub sub₂ ρ L s₂)
          rw [hvs ρ L hC, hs ρ L hC]⟩⟩,
     ⟨sameArithShapeEnv_dfsScaleStep spec hSpec hs,
      ⟨fun ρ L hC => by
          dsimp only [dfsCube]
          have c8_1 : evalSub sub₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          have c8_2 : evalSub sub₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          show evalSub sub₁ ρ L s₁ *
                (evalSub sub₁ ρ L ef₁ * (evalSub sub₁ ρ L ef₁ * evalSub sub₁ ρ L ef₁)) ≤
              evalSub sub₁ ρ L (numConst 8) *
                (evalSub sub₁ ρ L spec.aTerm *
                  (evalSub sub₁ ρ L spec.aTerm * evalSub sub₁ ρ L spec.aTerm)) ↔
            evalSub sub₂ ρ L s₂ *
                (evalSub sub₂ ρ L ef₂ * (evalSub sub₂ ρ L ef₂ * evalSub sub₂ ρ L ef₂)) ≤
              evalSub sub₂ ρ L (numConst 8) *
                (evalSub sub₂ ρ L spec.aTerm *
                  (evalSub sub₂ ρ L spec.aTerm * evalSub sub₂ ρ L spec.aTerm))
          rw [c8_1, c8_2, hs ρ L hC, hef ρ L hC, hA ρ L hC],
       ⟨⟨fun ρ L hC => by
            show evalSub sub₁ ρ L τ₁ < evalSub sub₁ ρ L t₁ ↔
              evalSub sub₂ ρ L τ₂ < evalSub sub₂ ρ L t₂
            rw [hτ ρ L hC, ht ρ L hC],
         ⟨fun ρ L hC => by
            show evalSub sub₁ ρ L md₁ = 0 ↔ evalSub sub₂ ρ L md₂ = 0; rw [hmd ρ L hC],
          fun ρ L hC => by
            show 1 < evalSub sub₁ ρ L s₁ ↔ 1 < evalSub sub₂ ρ L s₂; rw [hs ρ L hC]⟩⟩,
        ⟨fun ρ L hC => by
            dsimp only [bfvTwoA]
            show evalSub sub₁ ρ L d₁ + evalSub sub₁ ρ L ef₁ ≤
                evalSub sub₁ ρ L spec.aTerm + evalSub sub₁ ρ L spec.aTerm ↔
              evalSub sub₂ ρ L d₂ + evalSub sub₂ ρ L ef₂ ≤
                evalSub sub₂ ρ L spec.aTerm + evalSub sub₂ ρ L spec.aTerm
            rw [hd ρ L hC, hef ρ L hC, hA ρ L hC],
          sameArithShapeEnv_walkHalts spec W_walk hSpec hmj
            (fun ρ L hC => by
              show evalSub sub₁ ρ L s₁ + evalSub sub₁ ρ L p₁ =
                evalSub sub₂ ρ L s₂ + evalSub sub₂ ρ L p₂
              rw [hs ρ L hC, hp ρ L hC])
            hd hmc⟩⟩⟩⟩⟩⟩

private def dfsStepGoodBase (spec : BFVSpec) (mjT effMT TT τT : NumTerm) : Nat :=
  max (bfvBMax spec) (max mjT.maxVar (max effMT.maxVar (max TT.maxVar τT.maxVar)))

/-- Per-step `DFS` invariant `dfsStepGoodAt spec W_walk W_dfs mjT effMT TT τT` via three nested
`dfsBEx2` quantifier pairs `(s, p)`, `(vs, mode)`, `(d, mjCur)`. -/
def dfsStepGoodAt (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT τT : NumTerm) : SigmaB0Form :=
  let b0 := dfsStepGoodBase spec mjT effMT TT τT
  dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
    dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
      dfsBEx2 (max b0 (max s.maxVar (max p.maxVar (max vs.maxVar mode.maxVar))))
        (walkS spec) (walkM spec) fun d mjCur =>
        dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT s p vs mode d mjCur

/-- `SameArithShapeEnv` congruence for `dfsStepGoodAt`. -/
theorem sameArithShapeEnv_dfsStepGoodAt {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk W_dfs : Nat)
    {mj₁ ef₁ t₁ τ₁ mj₂ ef₂ t₂ τ₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hmj : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L mj₁ = evalSub sub₂ ρ L mj₂)
    (hef : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L ef₁ = evalSub sub₂ ρ L ef₂)
    (ht : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L t₁ = evalSub sub₂ ρ L t₂)
    (hτ : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L τ₁ = evalSub sub₂ ρ L τ₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsStepGoodAt spec W_walk W_dfs mj₁ ef₁ t₁ τ₁)
      (dfsStepGoodAt spec W_walk W_dfs mj₂ ef₂ t₂ τ₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  let b1 := dfsStepGoodBase spec mj₁ ef₁ t₁ τ₁
  let b2 := dfsStepGoodBase spec mj₂ ef₂ t₂ τ₂
  have hb1 : bfvBMax spec ≤ b1 ∧ mj₁.maxVar ≤ b1 ∧ ef₁.maxVar ≤ b1 ∧ t₁.maxVar ≤ b1 ∧ τ₁.maxVar ≤ b1 := by
    dsimp only [b1, dfsStepGoodBase]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hb2 : bfvBMax spec ≤ b2 ∧ mj₂.maxVar ≤ b2 ∧ ef₂.maxVar ≤ b2 ∧ t₂.maxVar ≤ b2 ∧ τ₂.maxVar ≤ b2 := by
    dsimp only [b2, dfsStepGoodBase]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  dsimp only [dfsStepGoodAt]
  refine sameArithShapeEnv_dfsBEx2 hQ hQ fun {sa₁ sa₂ s₁ p₁ s₂ p₂} hsa1 hsa2 hs hp => ?_
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sa₁ sub₁ ρ L (dfsQ3 spec) fun z hz => by rw [hsa1 z (by omega)],
          evalSub_congr_maxVar sa₂ sub₂ ρ L (dfsQ3 spec) fun z hz => by rw [hsa2 z (by omega)]]
      exact evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC)
    (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
    fun {sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsb1 hsb2 hvs hmd => ?_
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sb₁ sub₁ ρ L (walkS spec) fun z hz => by
            rw [hsb1 z (by omega), hsa1 z (by omega)],
          evalSub_congr_maxVar sb₂ sub₂ ρ L (walkS spec) fun z hz => by
            rw [hsb2 z (by omega), hsa2 z (by omega)]]
      exact evalSub_congr_maxVar sub₁ sub₂ ρ L (walkS spec) fun y hy => hSpec y (by omega) ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sb₁ sub₁ ρ L (walkM spec) fun z hz => by
            rw [hsb1 z (by omega), hsa1 z (by omega)],
          evalSub_congr_maxVar sb₂ sub₂ ρ L (walkM spec) fun z hz => by
            rw [hsb2 z (by omega), hsa2 z (by omega)]]
      exact evalSub_congr_maxVar sub₁ sub₂ ρ L (walkM spec) fun y hy => hSpec y (by omega) ρ L hC)
    fun {sc₁ sc₂ d₁ mc₁ d₂ mc₂} hsc1 hsc2 hd hmc => ?_
  have r1 (t : NumTerm) (htB : t.maxVar ≤ b1) (ρ L : Nat → Nat) :
      evalSub sc₁ ρ L t = evalSub sub₁ ρ L t :=
    evalSub_congr_maxVar sc₁ sub₁ ρ L t fun z hz => by
      rw [hsc1 z (by omega), hsb1 z (by omega), hsa1 z (by omega)]
  have r2 (t : NumTerm) (htB : t.maxVar ≤ b2) (ρ L : Nat → Nat) :
      evalSub sc₂ ρ L t = evalSub sub₂ ρ L t :=
    evalSub_congr_maxVar sc₂ sub₂ ρ L t fun z hz => by
      rw [hsc2 z (by omega), hsb2 z (by omega), hsa2 z (by omega)]
  exact sameArithShapeEnv_dfsStepGoodCore spec W_walk W_dfs
    (fun y hy ρ L hC => by
      rw [hsc1 y (by omega), hsb1 y (by omega), hsa1 y (by omega),
          hsc2 y (by omega), hsb2 y (by omega), hsa2 y (by omega)]
      exact hSpec y hy ρ L hC)
    (fun ρ L hC => by rw [r1 mj₁ hb1.2.1, r2 mj₂ hb2.2.1]; exact hmj ρ L hC)
    (fun ρ L hC => by rw [r1 ef₁ hb1.2.2.1, r2 ef₂ hb2.2.2.1]; exact hef ρ L hC)
    (fun ρ L hC => by rw [r1 t₁ hb1.2.2.2.1, r2 t₂ hb2.2.2.2.1]; exact ht ρ L hC)
    (fun ρ L hC => by rw [r1 τ₁ hb1.2.2.2.2, r2 τ₂ hb2.2.2.2.2]; exact hτ ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sc₁ sa₁ ρ L s₁ fun z hz => by rw [hsc1 z (by omega), hsb1 z (by omega)],
          evalSub_congr_maxVar sc₂ sa₂ ρ L s₂ fun z hz => by rw [hsc2 z (by omega), hsb2 z (by omega)]]
      exact hs ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sc₁ sa₁ ρ L p₁ fun z hz => by rw [hsc1 z (by omega), hsb1 z (by omega)],
          evalSub_congr_maxVar sc₂ sa₂ ρ L p₂ fun z hz => by rw [hsc2 z (by omega), hsb2 z (by omega)]]
      exact hp ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sc₁ sb₁ ρ L vs₁ fun z hz => by rw [hsc1 z (by omega)],
          evalSub_congr_maxVar sc₂ sb₂ ρ L vs₂ fun z hz => by rw [hsc2 z (by omega)]]
      exact hvs ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sc₁ sb₁ ρ L md₁ fun z hz => by rw [hsc1 z (by omega)],
          evalSub_congr_maxVar sc₂ sb₂ ρ L md₂ fun z hz => by rw [hsc2 z (by omega)]]
      exact hmd ρ L hC)
    hd hmc

/-- Introduces `dfsStepGoodAt` from witness terms `(sT, pT, vsT, modeT, dT, mjCurT)`. -/
def v0_dfsStepGoodAt_intro (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT τT sT pT vsT modeT dT mjCurT : NumTerm) :
    V0ExtProof [.lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      .lt dT (walkS spec), .lt mjCurT (walkM spec),
      dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vsT modeT dT mjCurT]
      [dfsStepGoodAt spec W_walk W_dfs mjT effMT TT τT] := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  let b0 := dfsStepGoodBase spec mjT effMT TT τT
  have hb0 : bfvBMax spec ≤ b0 ∧ mjT.maxVar ≤ b0 ∧ effMT.maxVar ≤ b0 ∧ TT.maxVar ≤ b0 ∧ τT.maxVar ≤ b0 := by
    dsimp only [b0, dfsStepGoodBase]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  let b1 := max b0 (max sT.maxVar pT.maxVar)
  let b2 := max b0 (max sT.maxVar (max pT.maxVar (max vsT.maxVar modeT.maxVar)))
  dsimp only [dfsStepGoodAt]
  have hL3 : V0ExtProof
      [.lt dT (walkS spec), .lt mjCurT (walkM spec),
       dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vsT modeT dT mjCurT]
      [dfsBEx2 b2 (walkS spec) (walkM spec) fun d mjCur =>
        dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vsT modeT d mjCur] :=
    v0_dfsBEx2_intro b2 (walkS spec) (walkM spec) dT mjCurT
      (fun d mjCur => dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vsT modeT d mjCur)
      fun {C sc₁ sc₂ d₁ mc₁ d₂ mc₂} hsE hd hmc => by
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b2) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t :=
          evalSub_congr_maxVar sc₁ sc₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        exact sameArithShapeEnv_dfsStepGoodCore spec W_walk W_dfs
          (fun y hy => hsE y (by omega))
          (eqB mjT (by omega)) (eqB effMT (by omega)) (eqB TT (by omega)) (eqB τT (by omega))
          (eqB sT (by omega)) (eqB pT (by omega)) (eqB vsT (by omega)) (eqB modeT (by omega))
          hd hmc
  refine v0CutW _ hL3 (by v0m) ?_
  have hL2 : V0ExtProof
      [.lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
       dfsBEx2 b2 (walkS spec) (walkM spec) fun d mjCur =>
         dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vsT modeT d mjCur]
      [dfsBEx2 b1 (dfsQ3 spec) (numConst 3) fun vs mode =>
        dfsBEx2 (max b0 (max sT.maxVar (max pT.maxVar (max vs.maxVar mode.maxVar))))
          (walkS spec) (walkM spec) fun d mjCur =>
          dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vs mode d mjCur] :=
    v0_dfsBEx2_intro b1 (dfsQ3 spec) (numConst 3) vsT modeT
      (fun vs mode =>
        dfsBEx2 (max b0 (max sT.maxVar (max pT.maxVar (max vs.maxVar mode.maxVar))))
          (walkS spec) (walkM spec) fun d mjCur =>
          dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vs mode d mjCur)
      fun {C sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsE hvs hmd => by
        refine sameArithShapeEnv_dfsBEx2
          (fun ρ L hC => evalSub_congr_maxVar sb₁ sb₂ ρ L (walkS spec) fun z hz =>
            hsE z (by omega) ρ L hC)
          (fun ρ L hC => evalSub_congr_maxVar sb₁ sb₂ ρ L (walkM spec) fun z hz =>
            hsE z (by omega) ρ L hC)
          fun {sc₁ sc₂ d₁ mc₁ d₂ mc₂} hsc1 hsc2 hd hmc => ?_
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t := by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L t fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L t fun z hz => by rw [hsc2 z (by omega)]]
          exact evalSub_congr_maxVar sb₁ sb₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        exact sameArithShapeEnv_dfsStepGoodCore spec W_walk W_dfs
          (fun y hy ρ L hC => by
            rw [hsc1 y (by omega), hsc2 y (by omega)]; exact hsE y (by omega) ρ L hC)
          (eqB mjT (by omega)) (eqB effMT (by omega)) (eqB TT (by omega)) (eqB τT (by omega))
          (eqB sT (by omega)) (eqB pT (by omega))
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sb₁ ρ L vs₁ fun z hz => by rw [hsc1 z (by omega)],
                evalSub_congr_maxVar sc₂ sb₂ ρ L vs₂ fun z hz => by rw [hsc2 z (by omega)]]
            exact hvs ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sb₁ ρ L md₁ fun z hz => by rw [hsc1 z (by omega)],
                evalSub_congr_maxVar sc₂ sb₂ ρ L md₂ fun z hz => by rw [hsc2 z (by omega)]]
            exact hmd ρ L hC)
          hd hmc
  refine v0CutW _ hL2 (by v0m) ?_
  have hL1 : V0ExtProof
      [.lt sT (walkQ spec), .lt pT (walkQ spec),
       dfsBEx2 b1 (dfsQ3 spec) (numConst 3) fun vs mode =>
         dfsBEx2 (max b0 (max sT.maxVar (max pT.maxVar (max vs.maxVar mode.maxVar))))
           (walkS spec) (walkM spec) fun d mjCur =>
           dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vs mode d mjCur]
      [dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          dfsBEx2 (max b0 (max s.maxVar (max p.maxVar (max vs.maxVar mode.maxVar))))
            (walkS spec) (walkM spec) fun d mjCur =>
            dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT s p vs mode d mjCur] :=
    v0_dfsBEx2_intro b0 (walkQ spec) (walkQ spec) sT pT
      (fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          dfsBEx2 (max b0 (max s.maxVar (max p.maxVar (max vs.maxVar mode.maxVar))))
            (walkS spec) (walkM spec) fun d mjCur =>
            dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT s p vs mode d mjCur)
      fun {C sa₁ sa₂ s₁ p₁ s₂ p₂} hsE hs hp => by
        refine sameArithShapeEnv_dfsBEx2
          (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L (dfsQ3 spec) fun z hz =>
            hsE z (by omega) ρ L hC)
          (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
          fun {sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsb1 hsb2 hvs hmd => ?_
        refine sameArithShapeEnv_dfsBEx2
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sb₁ sa₁ ρ L (walkS spec) fun z hz => by rw [hsb1 z (by omega)],
                evalSub_congr_maxVar sb₂ sa₂ ρ L (walkS spec) fun z hz => by rw [hsb2 z (by omega)]]
            exact evalSub_congr_maxVar sa₁ sa₂ ρ L (walkS spec) fun z hz => hsE z (by omega) ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sb₁ sa₁ ρ L (walkM spec) fun z hz => by rw [hsb1 z (by omega)],
                evalSub_congr_maxVar sb₂ sa₂ ρ L (walkM spec) fun z hz => by rw [hsb2 z (by omega)]]
            exact evalSub_congr_maxVar sa₁ sa₂ ρ L (walkM spec) fun z hz => hsE z (by omega) ρ L hC)
          fun {sc₁ sc₂ d₁ mc₁ d₂ mc₂} hsc1 hsc2 hd hmc => ?_
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t := by
          rw [evalSub_congr_maxVar sc₁ sa₁ ρ L t fun z hz => by
                rw [hsc1 z (by omega), hsb1 z (by omega)],
              evalSub_congr_maxVar sc₂ sa₂ ρ L t fun z hz => by
                rw [hsc2 z (by omega), hsb2 z (by omega)]]
          exact evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        exact sameArithShapeEnv_dfsStepGoodCore spec W_walk W_dfs
          (fun y hy ρ L hC => by
            rw [hsc1 y (by omega), hsb1 y (by omega), hsc2 y (by omega), hsb2 y (by omega)]
            exact hsE y (by omega) ρ L hC)
          (eqB mjT hb0.2.1) (eqB effMT hb0.2.2.1) (eqB TT hb0.2.2.2.1) (eqB τT hb0.2.2.2.2)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sa₁ ρ L s₁ fun z hz => by
                  rw [hsc1 z (by omega), hsb1 z (by omega)],
                evalSub_congr_maxVar sc₂ sa₂ ρ L s₂ fun z hz => by
                  rw [hsc2 z (by omega), hsb2 z (by omega)]]
            exact hs ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sa₁ ρ L p₁ fun z hz => by
                  rw [hsc1 z (by omega), hsb1 z (by omega)],
                evalSub_congr_maxVar sc₂ sa₂ ρ L p₂ fun z hz => by
                  rw [hsc2 z (by omega), hsb2 z (by omega)]]
            exact hp ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sb₁ ρ L vs₁ fun z hz => by rw [hsc1 z (by omega)],
                evalSub_congr_maxVar sc₂ sb₂ ρ L vs₂ fun z hz => by rw [hsc2 z (by omega)]]
            exact hvs ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sb₁ ρ L md₁ fun z hz => by rw [hsc1 z (by omega)],
                evalSub_congr_maxVar sc₂ sb₂ ρ L md₂ fun z hz => by rw [hsc2 z (by omega)]]
            exact hmd ρ L hC)
          hd hmc
  exact v0WL hL1 (by v0m)

/-- Eliminates `dfsStepGoodAt` into fresh `(s, p, vs, mode, d, mjCur)` above `bound` and `bfvBMax`. -/
def v0_dfsStepGoodAt_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT τT : NumTerm) (bound : Nat)
    (h : ∀ s p vs mode d mjCur : Nat,
      bfvBMax spec < s → bound < s → s < p → p < vs → vs < mode → mode < d → d < mjCur →
      V0ExtProof (.lt (.var s) (walkQ spec) :: .lt (.var p) (walkQ spec) ::
        .lt (.var vs) (dfsQ3 spec) :: .lt (.var mode) (numConst 3) ::
        .lt (.var d) (walkS spec) :: .lt (.var mjCur) (walkM spec) ::
        dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT
          (.var s) (.var p) (.var vs) (.var mode) (.var d) (.var mjCur) :: Γ) Δ) :
    V0ExtProof (dfsStepGoodAt spec W_walk W_dfs mjT effMT TT τT :: Γ) Δ := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  let b0 := dfsStepGoodBase spec mjT effMT TT τT
  have hb0 : bfvBMax spec ≤ b0 ∧ mjT.maxVar ≤ b0 ∧ effMT.maxVar ≤ b0 ∧ TT.maxVar ≤ b0 ∧ τT.maxVar ≤ b0 := by
    dsimp only [b0, dfsStepGoodBase]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  dsimp only [dfsStepGoodAt]
  refine v0_dfsBEx2_elim b0 (walkQ spec) (walkQ spec)
    (fun s p =>
      dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
        dfsBEx2 (max b0 (max s.maxVar (max p.maxVar (max vs.maxVar mode.maxVar))))
          (walkS spec) (walkM spec) fun d mjCur =>
          dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT s p vs mode d mjCur)
    bound
    (fun {C sa₁ sa₂ s₁ p₁ s₂ p₂} hsE hs hp => by
      refine sameArithShapeEnv_dfsBEx2
        (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L (dfsQ3 spec) fun z hz =>
          hsE z (by omega) ρ L hC)
        (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
        fun {sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsb1 hsb2 hvs hmd => ?_
      refine sameArithShapeEnv_dfsBEx2
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sb₁ sa₁ ρ L (walkS spec) fun z hz => by rw [hsb1 z (by omega)],
              evalSub_congr_maxVar sb₂ sa₂ ρ L (walkS spec) fun z hz => by rw [hsb2 z (by omega)]]
          exact evalSub_congr_maxVar sa₁ sa₂ ρ L (walkS spec) fun z hz => hsE z (by omega) ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sb₁ sa₁ ρ L (walkM spec) fun z hz => by rw [hsb1 z (by omega)],
              evalSub_congr_maxVar sb₂ sa₂ ρ L (walkM spec) fun z hz => by rw [hsb2 z (by omega)]]
          exact evalSub_congr_maxVar sa₁ sa₂ ρ L (walkM spec) fun z hz => hsE z (by omega) ρ L hC)
        fun {sc₁ sc₂ d₁ mc₁ d₂ mc₂} hsc1 hsc2 hd hmc => ?_
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t := by
        rw [evalSub_congr_maxVar sc₁ sa₁ ρ L t fun z hz => by
              rw [hsc1 z (by omega), hsb1 z (by omega)],
            evalSub_congr_maxVar sc₂ sa₂ ρ L t fun z hz => by
              rw [hsc2 z (by omega), hsb2 z (by omega)]]
        exact evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      exact sameArithShapeEnv_dfsStepGoodCore spec W_walk W_dfs
        (fun y hy ρ L hC => by
          rw [hsc1 y (by omega), hsb1 y (by omega), hsc2 y (by omega), hsb2 y (by omega)]
          exact hsE y (by omega) ρ L hC)
        (eqB mjT hb0.2.1) (eqB effMT hb0.2.2.1) (eqB TT hb0.2.2.2.1) (eqB τT hb0.2.2.2.2)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sa₁ ρ L s₁ fun z hz => by
                rw [hsc1 z (by omega), hsb1 z (by omega)],
              evalSub_congr_maxVar sc₂ sa₂ ρ L s₂ fun z hz => by
                rw [hsc2 z (by omega), hsb2 z (by omega)]]
          exact hs ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sa₁ ρ L p₁ fun z hz => by
                rw [hsc1 z (by omega), hsb1 z (by omega)],
              evalSub_congr_maxVar sc₂ sa₂ ρ L p₂ fun z hz => by
                rw [hsc2 z (by omega), hsb2 z (by omega)]]
          exact hp ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L vs₁ fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L vs₂ fun z hz => by rw [hsc2 z (by omega)]]
          exact hvs ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L md₁ fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L md₂ fun z hz => by rw [hsc2 z (by omega)]]
          exact hmd ρ L hC)
        hd hmc)
    fun s p hsB hs hp => v0Pull2 ?_
  let b1 := max b0 (max (NumTerm.var s).maxVar (NumTerm.var p).maxVar)
  refine v0_dfsBEx2_elim b1 (dfsQ3 spec) (numConst 3)
    (fun vs mode =>
      dfsBEx2 (max b0 (max (NumTerm.var s).maxVar (max (NumTerm.var p).maxVar
          (max vs.maxVar mode.maxVar))))
        (walkS spec) (walkM spec) fun d mjCur =>
        dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT (.var s) (.var p) vs mode d mjCur)
    p
    (fun {C sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsE hvs hmd => by
      refine sameArithShapeEnv_dfsBEx2
        (fun ρ L hC => evalSub_congr_maxVar sb₁ sb₂ ρ L (walkS spec) fun z hz =>
          hsE z (by omega) ρ L hC)
        (fun ρ L hC => evalSub_congr_maxVar sb₁ sb₂ ρ L (walkM spec) fun z hz =>
          hsE z (by omega) ρ L hC)
        fun {sc₁ sc₂ d₁ mc₁ d₂ mc₂} hsc1 hsc2 hd hmc => ?_
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t := by
        rw [evalSub_congr_maxVar sc₁ sb₁ ρ L t fun z hz => by rw [hsc1 z (by omega)],
            evalSub_congr_maxVar sc₂ sb₂ ρ L t fun z hz => by rw [hsc2 z (by omega)]]
        exact evalSub_congr_maxVar sb₁ sb₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      exact sameArithShapeEnv_dfsStepGoodCore spec W_walk W_dfs
        (fun y hy ρ L hC => by
          rw [hsc1 y (by omega), hsc2 y (by omega)]; exact hsE y (by omega) ρ L hC)
        (eqB mjT (by omega)) (eqB effMT (by omega)) (eqB TT (by omega)) (eqB τT (by omega))
        (eqB (.var s) (by dsimp only [b1, NumTerm.maxVar]; omega))
        (eqB (.var p) (by dsimp only [b1, NumTerm.maxVar]; omega))
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L vs₁ fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L vs₂ fun z hz => by rw [hsc2 z (by omega)]]
          exact hvs ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L md₁ fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L md₂ fun z hz => by rw [hsc2 z (by omega)]]
          exact hmd ρ L hC)
        hd hmc)
    fun vs mode _ hvs hmode => v0Pull2 ?_
  let b2 := max b0 (max (NumTerm.var s).maxVar (max (NumTerm.var p).maxVar
    (max (NumTerm.var vs).maxVar (NumTerm.var mode).maxVar)))
  refine v0_dfsBEx2_elim b2 (walkS spec) (walkM spec)
    (fun d mjCur =>
      dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT
        (.var s) (.var p) (.var vs) (.var mode) d mjCur)
    mode
    (fun {C sc₁ sc₂ d₁ mc₁ d₂ mc₂} hsE hd hmc => by
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b2) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t :=
        evalSub_congr_maxVar sc₁ sc₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      exact sameArithShapeEnv_dfsStepGoodCore spec W_walk W_dfs
        (fun y hy => hsE y (by omega))
        (eqB mjT (by omega)) (eqB effMT (by omega)) (eqB TT (by omega)) (eqB τT (by omega))
        (eqB (.var s) (by dsimp only [b2, NumTerm.maxVar]; omega))
        (eqB (.var p) (by dsimp only [b2, NumTerm.maxVar]; omega))
        (eqB (.var vs) (by dsimp only [b2, NumTerm.maxVar]; omega))
        (eqB (.var mode) (by dsimp only [b2, NumTerm.maxVar]; omega))
        hd hmc)
    fun d mjCur _ hd hmc => ?_
  exact v0WL (h s p vs mode d mjCur (by omega) hs hp hvs hmode hd hmc) (by v0m)

/-- Full standalone `DFS` run certificate `dfsRunGoodForm spec W_walk W_dfs mjT effMT TT retModeT`:
asserts `1 ≤ TT`, `(TT + 8) * effMT^3 ≤ S_dfs`, `1 ≤ retModeT < 3`, halting at
`(1, 0, 0, retModeT)` at step `TT`, and `dfsStepGoodAt` for all `τ < TT + 1`. -/
def dfsRunGoodForm (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT retModeT : NumTerm) : SigmaB0Form :=
  let τV := max (bfvBMax spec)
    (max mjT.maxVar (max effMT.maxVar (max TT.maxVar retModeT.maxVar))) + 1
  .and (.le .one TT)
    (.and (.le (.mul (.add TT (numConst 8)) (dfsCube effMT)) (dfsS spec))
      (.and (.and (.le .one retModeT) (.lt retModeT (numConst 3)))
        (.and (.mem ((dfsJobSpec spec W_walk).cellIdx mjT TT
                (dfsPack spec .one .zero .zero retModeT)) W_dfs)
              (.bAll τV (.add TT .one)
                (dfsStepGoodAt spec W_walk W_dfs mjT effMT TT (.var τV))))))

/-- `SameArithShapeEnv` congruence for `dfsRunGoodForm`. -/
theorem sameArithShapeEnv_dfsRunGood {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk W_dfs : Nat)
    {mj₁ ef₁ t₁ rm₁ mj₂ ef₂ t₂ rm₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hmj : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L mj₁ = evalSub sub₂ ρ L mj₂)
    (hef : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L ef₁ = evalSub sub₂ ρ L ef₂)
    (ht : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L t₁ = evalSub sub₂ ρ L t₂)
    (hrm : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L rm₁ = evalSub sub₂ ρ L rm₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsRunGoodForm spec W_walk W_dfs mj₁ ef₁ t₁ rm₁)
      (dfsRunGoodForm spec W_walk W_dfs mj₂ ef₂ t₂ rm₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  let τ1 := max (bfvBMax spec) (max mj₁.maxVar (max ef₁.maxVar (max t₁.maxVar rm₁.maxVar))) + 1
  let τ2 := max (bfvBMax spec) (max mj₂.maxVar (max ef₂.maxVar (max t₂.maxVar rm₂.maxVar))) + 1
  have hSD : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsS spec) = evalSub sub₂ ρ L (dfsS spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsS spec) fun y hy => hSpec y (by omega) ρ L hC
  have hVD : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsV spec) = evalSub sub₂ ρ L (dfsV spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsV spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ3 : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsQ3 spec) = evalSub sub₂ ρ L (dfsQ3 spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨fun ρ L hC => by show 1 ≤ evalSub sub₁ ρ L t₁ ↔ 1 ≤ evalSub sub₂ ρ L t₂; rw [ht ρ L hC],
    ⟨fun ρ L hC => by
        dsimp only [dfsCube]
        have c8_1 : evalSub sub₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        have c8_2 : evalSub sub₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
        show (evalSub sub₁ ρ L t₁ + evalSub sub₁ ρ L (numConst 8)) *
              (evalSub sub₁ ρ L ef₁ * (evalSub sub₁ ρ L ef₁ * evalSub sub₁ ρ L ef₁)) ≤
            evalSub sub₁ ρ L (dfsS spec) ↔
          (evalSub sub₂ ρ L t₂ + evalSub sub₂ ρ L (numConst 8)) *
              (evalSub sub₂ ρ L ef₂ * (evalSub sub₂ ρ L ef₂ * evalSub sub₂ ρ L ef₂)) ≤
            evalSub sub₂ ρ L (dfsS spec)
        rw [c8_1, c8_2, ht ρ L hC, hef ρ L hC, hSD ρ L hC],
     ⟨⟨fun ρ L hC => by show 1 ≤ evalSub sub₁ ρ L rm₁ ↔ 1 ≤ evalSub sub₂ ρ L rm₂; rw [hrm ρ L hC],
       fun ρ L hC => by
          have c3_1 : evalSub sub₁ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
          have c3_2 : evalSub sub₂ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
          show evalSub sub₁ ρ L rm₁ < evalSub sub₁ ρ L (numConst 3) ↔
            evalSub sub₂ ρ L rm₂ < evalSub sub₂ ρ L (numConst 3)
          rw [c3_1, c3_2, hrm ρ L hC]⟩,
      ⟨⟨rfl, fun ρ L hC => by
          dsimp only [dfsJobSpec, VLJobSpec.cellIdx, dfsPack]
          have c3_1 : evalSub sub₁ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
          have c3_2 : evalSub sub₂ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
          show ((evalSub sub₁ ρ L mj₁ * (evalSub sub₁ ρ L (dfsS spec) + 1) + evalSub sub₁ ρ L t₁) *
                evalSub sub₁ ρ L (dfsV spec)) +
              (((1 * evalSub sub₁ ρ L (walkQ spec) + 0) * evalSub sub₁ ρ L (dfsQ3 spec) + 0) *
                evalSub sub₁ ρ L (numConst 3) + evalSub sub₁ ρ L rm₁) =
            ((evalSub sub₂ ρ L mj₂ * (evalSub sub₂ ρ L (dfsS spec) + 1) + evalSub sub₂ ρ L t₂) *
                evalSub sub₂ ρ L (dfsV spec)) +
              (((1 * evalSub sub₂ ρ L (walkQ spec) + 0) * evalSub sub₂ ρ L (dfsQ3 spec) + 0) *
                evalSub sub₂ ρ L (numConst 3) + evalSub sub₂ ρ L rm₂)
          rw [c3_1, c3_2, hmj ρ L hC, hSD ρ L hC, ht ρ L hC, hVD ρ L hC,
              hQ ρ L hC, hQ3 ρ L hC, hrm ρ L hC]⟩,
       ⟨fun ρ L hC => by
          show evalSub sub₁ ρ L t₁ + 1 = evalSub sub₂ ρ L t₂ + 1; rw [ht ρ L hC],
        fun sτ => sameArithShapeEnv_dfsStepGoodAt spec W_walk W_dfs
          (fun y hy ρ L hC => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
            exact hSpec y hy ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar _ sub₁ ρ L mj₁ fun z hz => by rw [updateEnv_ne _ _ (by omega)],
                evalSub_congr_maxVar _ sub₂ ρ L mj₂ fun z hz => by rw [updateEnv_ne _ _ (by omega)]]
            exact hmj ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar _ sub₁ ρ L ef₁ fun z hz => by rw [updateEnv_ne _ _ (by omega)],
                evalSub_congr_maxVar _ sub₂ ρ L ef₂ fun z hz => by rw [updateEnv_ne _ _ (by omega)]]
            exact hef ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar _ sub₁ ρ L t₁ fun z hz => by rw [updateEnv_ne _ _ (by omega)],
                evalSub_congr_maxVar _ sub₂ ρ L t₂ fun z hz => by rw [updateEnv_ne _ _ (by omega)]]
            exact ht ρ L hC)
          (fun _ _ _ => by
            show (updateEnv sub₁ τ1 sτ τ1).evalLen _ _ = (updateEnv sub₂ τ2 sτ τ2).evalLen _ _
            rw [updateEnv_same, updateEnv_same])⟩⟩⟩⟩⟩

/-- Introduces `dfsRunGoodForm` from endpoint bounds and a `V⁰` proof of `dfsStepGoodAt` at a
fresh variable `τ < TT + 1`. -/
def v0_dfsRunGood_intro {Γ : List SigmaB0Form} (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT retModeT : NumTerm) (bound : Nat)
    (h1T : V0ExtProof Γ [.le .one TT])
    (hTime : V0ExtProof Γ [.le (.mul (.add TT (numConst 8)) (dfsCube effMT)) (dfsS spec)])
    (hrmGe : V0ExtProof Γ [.le .one retModeT])
    (hrmLt : V0ExtProof Γ [.lt retModeT (numConst 3)])
    (hEnd : V0ExtProof Γ [.mem ((dfsJobSpec spec W_walk).cellIdx mjT TT
      (dfsPack spec .one .zero .zero retModeT)) W_dfs])
    (hStep : ∀ τ : Nat, bound < τ →
      V0ExtProof (.lt (.var τ) (.add TT .one) :: Γ)
        [dfsStepGoodAt spec W_walk W_dfs mjT effMT TT (.var τ)]) :
    V0ExtProof Γ [dfsRunGoodForm spec W_walk W_dfs mjT effMT TT retModeT] := by
  let τV := max (bfvBMax spec)
    (max mjT.maxVar (max effMT.maxVar (max TT.maxVar retModeT.maxVar))) + 1
  dsimp only [dfsRunGoodForm]
  refine .andR _ _ h1T (.andR _ _ hTime (.andR _ _ (.andR _ _ hrmGe hrmLt) (.andR _ _ hEnd ?_)))
  exact v0BAllIntroBnd τV (.add TT .one) _ (max bound τV + 1)
    (fun τ => dfsStepGoodAt spec W_walk W_dfs mjT effMT TT (.var τ))
    (fun τ _ => sameArithShapeEnv_dfsStepGoodAt spec W_walk W_dfs
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
      (fun ρ L _ => evalSub_upd_fresh τV (by omega) (.var τ) ρ L)
      (fun ρ L _ => evalSub_upd_fresh τV (by omega) (.var τ) ρ L)
      (fun ρ L _ => evalSub_upd_fresh τV (by omega) (.var τ) ρ L)
      (fun _ _ _ => by
        show (updateEnv NumTerm.var τV (.var τ) τV).evalLen _ _ = _
        rw [updateEnv_same]; rfl))
    fun τ hτ => hStep τ (by omega)

/-- Instantiates `dfsRunGoodForm` at any `τT ≤ TT` to extract `dfsStepGoodAt ... τT`. -/
def v0_dfsRunGood_useStep (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT retModeT τT : NumTerm) :
    V0ExtProof [dfsRunGoodForm spec W_walk W_dfs mjT effMT TT retModeT, .le τT TT]
      [dfsStepGoodAt spec W_walk W_dfs mjT effMT TT τT] := by
  let τV := max (bfvBMax spec)
    (max mjT.maxVar (max effMT.maxVar (max TT.maxVar retModeT.maxVar))) + 1
  dsimp only [dfsRunGoodForm]
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_)))))))
  refine v0Cut1 (.lt τT (.add TT .one))
    (v0Arith1 (.le τT TT) (.lt τT (.add TT .one)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0SwapL _ _ ?_
  exact v0BAllUse τV (.add TT .one) τT
    (dfsStepGoodAt spec W_walk W_dfs mjT effMT TT (.var τV))
    (dfsStepGoodAt spec W_walk W_dfs mjT effMT TT τT)
    (sameArithShapeEnv_dfsStepGoodAt spec W_walk W_dfs
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
      (fun ρ L _ => evalSub_upd_fresh τV (by omega) τT ρ L)
      (fun ρ L _ => evalSub_upd_fresh τV (by omega) τT ρ L)
      (fun ρ L _ => evalSub_upd_fresh τV (by omega) τT ρ L)
      (fun _ _ _ => by
        show (updateEnv NumTerm.var τV τT τV).evalLen _ _ = _
        rw [updateEnv_same]; rfl))
    (v0W (.ax (.lt τT (.add TT .one))) (by v0m) (by v0m))
    (v0W (.ax (dfsStepGoodAt spec W_walk W_dfs mjT effMT TT τT)) (by v0m) (by v0m))

/-! ## Section 3: Walk-Lookup Alignment, 1-Step Base Runs, & Shifted Invariant Transfer -/

/-- Aligns `dfsLookupMJ` from inner `(mjrT, qT)` to outer `(mj0T, 8 * qT + rT)` via
`walkHaltsForm` + `v0_walkHalts_shift`. -/
def v0_walkLookup_align (spec : BFVSpec) (W_walk : Nat)
    (mj0T rT mjrT qT dT mjCurT mT jT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt mj0T (walkM spec), .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le .one qT, .lt (.add (.mul (numConst 8) qT) rT) (walkQ spec),
      .lt dT (walkS spec), .lt mjCurT (walkM spec),
      walkHaltsForm spec W_walk mjrT qT dT mjCurT,
      .lt jT spec.wTerm,
      dfsLookupMJ spec W_walk mjrT qT mT jT]
      [dfsLookupMJ spec W_walk mj0T (.add (.mul (numConst 8) qT) rT) mT jT] := by
  have qLt : V0ExtProof [.lt (.add (.mul (numConst 8) qT) rT) (walkQ spec)] [.lt qT (walkQ spec)] :=
    v0Arith1 (.lt (.add (.mul (numConst 8) qT) rT) (walkQ spec)) (.lt qT (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)
  refine v0CutW (.lt qT (walkQ spec)) qLt (by v0m) ?_
  refine v0Cut1 (.le dT (walkS spec))
    (v0Arith1 (.lt dT (walkS spec)) (.le dT (walkS spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; omega) (by v0m) (by v0m)) ?_
  refine v0CutW (posMJForm spec W_walk mjrT qT mjCurT)
    (v0_walkHalts_to_posMJ spec W_walk mjrT qT dT mjCurT) (by v0m) ?_
  -- Eliminate `dfsLookupMJ` on inner `(mjrT, qT)`
  refine v0WL (Γ := [dfsLookupMJ spec W_walk mjrT qT mT jT,
      posMJForm spec W_walk mjrT qT mjCurT,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt mj0T (walkM spec), .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le .one qT, .lt qT (walkQ spec), .lt (.add (.mul (numConst 8) qT) rT) (walkQ spec),
      .lt dT (walkS spec), .lt mjCurT (walkM spec),
      walkHaltsForm spec W_walk mjrT qT dT mjCurT]) ?_ (by v0m)
  refine v0_dfsLookupMJ_elim spec W_walk mjrT qT mT jT 0 fun mj1 hmj1 => ?_
  refine v0LetTerm mjCurT (max (bfvBMax spec) mj1 + 1) fun mj2 hmj2 => ?_
  let A2 : List SigmaB0Form := [.eq (.var mj2) mjCurT]
  have hA2 : ∀ γ ∈ A2, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl; rfl
  have hPos2 : V0ExtProof (A2 ++ [posMJForm spec W_walk mjrT qT mjCurT])
      [posMJForm spec W_walk mjrT qT (.var mj2)] :=
    (v0ShapeEqCond A2 hA2 _ _
      (sameArithShapeEnv_posMJ spec W_walk
        (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm))).1
  refine v0CutW (posMJForm spec W_walk mjrT qT (.var mj2)) hPos2 (by v0m) ?_
  refine v0Cut1 (.lt (.var mj2) (walkM spec))
    (v0Arith2 (.eq (.var mj2) mjCurT) (.lt mjCurT (walkM spec)) (.lt (.var mj2) (walkM spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.eq (.var mj1) (.var mj2))
    (v0_posMJ_fun spec W_walk mjrT qT mj1 mj2) (by v0m) ?_
  refine v0Cut1 (.eq mjCurT (.add (.mul mT spec.wTerm) jT))
    (v0Arith3 (.eq (.var mj1) (.var mj2)) (.eq (.var mj2) mjCurT)
      (.eq (.var mj1) (.add (.mul mT spec.wTerm) jT))
      (.eq mjCurT (.add (.mul mT spec.wTerm) jT))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP] at h1 h2 h3 ⊢; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (walkHaltsForm spec W_walk mj0T (.add (.mul (numConst 8) qT) rT) (.add dT .one) mjCurT)
    (v0_walkHalts_shift spec W_walk mj0T rT mjrT qT dT mjCurT) (by v0m) ?_
  refine v0Cut1 (.le (.add dT .one) (walkS spec))
    (v0Arith1 (.lt dT (walkS spec)) (.le (.add dT .one) (walkS spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (posMJForm spec W_walk mj0T (.add (.mul (numConst 8) qT) rT) mjCurT)
    (v0_walkHalts_to_posMJ spec W_walk mj0T (.add (.mul (numConst 8) qT) rT) (.add dT .one) mjCurT)
    (by v0m) ?_
  exact v0WL (v0_dfsLookupMJ_intro spec W_walk mj0T (.add (.mul (numConst 8) qT) rT) mT jT mjCurT)
    (by v0m)

/-- Generic 1-step `dfsRunGoodForm` builder: whenever root `mjT < M` transitions in one `dfsDownAt`
step from `(1, 0, 0, 0)` to `(1, 0, 0, retModeT)` with `1 ≤ effMT ≤ 2 * a`, `dfsRunGoodForm` holds
at `TT = 1`. -/
def v0_dfsRunGood_oneStep (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT retModeT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt .zero spec.aTerm, .lt mjT (walkM spec),
      .le .one effMT, .le effMT (bfvTwoA spec),
      .le .one retModeT, .lt retModeT (numConst 3),
      dfsDownAt spec W_walk mjT (dfsInitPack spec)
        (dfsPack spec .one .zero .zero retModeT) .one .zero .zero]
      [dfsRunGoodForm spec W_walk W_dfs mjT effMT .one retModeT] := by
  let u0 := dfsInitPack spec
  let u1 := dfsPack spec .one .zero .zero retModeT
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt .one (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have : 1 ≤ spec.aTerm.evalLen ρ L * (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
        omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (walkQ spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (walkQ spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (dfsQ3 spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (dfsQ3 spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsQ3, NumTerm.evalLen] at h1 ⊢
        exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (numConst 3))
    (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.lt .zero (walkS spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt .zero (walkS spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, walkS, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (dfsS spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt .zero (dfsS spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsS, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        exact Nat.mul_pos (by omega) (Nat.mul_pos h1 (Nat.mul_pos h1 h1)))
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt u0 (dfsV spec)) (v0_dfsInitPack_lt_of_aPos spec) (by v0m) ?_
  refine v0CutW (.lt u1 (dfsV spec)) (v0_dfsPack_lt spec .one .zero .zero retModeT) (by v0m) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjT .zero u0) W_dfs)
    (v0_dfs_init_mem spec W_walk W_dfs mjT) (by v0m) ?_
  -- Step `0 -> 1`
  refine v0Cut1 (dfsStepInnerCase spec W_walk mjT u0 u1 .one .zero .zero .zero)
    (.andR _ _
      (v0WL (v0ArithTrue (.eq u0 (dfsPack spec .one .zero .zero .zero)) rfl
        fun _ _ => by simp [satArithAtom, u0, dfsInitPack]) v0MemNil)
      (.orR₁ _ _ (.andR _ _
        (v0WL (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
        (v0W (.ax (dfsDownAt spec W_walk mjT u0 u1 .one .zero .zero)) (by v0m) (by v0m))))) ?_
  refine v0CutW (dfsStepActive spec W_walk mjT u0 u1)
    (v0_dfsStepActive_intro spec W_walk mjT u0 u1 .one .zero .zero .zero) (by v0m) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjT (.add .zero .one) u1) W_dfs)
    (v0_dfs_step_fwd spec W_walk W_dfs mjT .zero u0 u1) (by v0m) ?_
  refine v0Cut1 (.eq (.add .zero .one) .one)
    (v0WL (v0ArithTrue (.eq (.add .zero .one) .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq mjT mjT)
    (v0WL (v0ArithTrue (.eq mjT mjT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq u1 u1)
    (v0WL (v0ArithTrue (.eq u1 u1) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjT .one u1) W_dfs)
    (v0_dfsCell_congrL spec W_walk W_dfs mjT (.add .zero .one) u1 mjT .one u1) (by v0m) ?_
  -- WalkHalts root at `mjT`: `walkHaltsForm spec W_walk mjT (1 + 0) 0 mjT`
  refine v0LetTerm mjT (max (bfvBMax spec) mjT.maxVar + 1) fun mj0 _ => ?_
  refine v0Cut1 (.lt (.var mj0) (walkM spec))
    (v0Arith2 (.eq (.var mj0) mjT) (.lt mjT (walkM spec)) (.lt (.var mj0) (walkM spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (walkHaltsForm spec W_walk (.var mj0) .one .zero (.var mj0))
    (v0_walkHalts_root spec W_walk mj0) (by v0m) ?_
  let A0 : List SigmaB0Form := [.eq (.var mj0) mjT]
  have hA0 : ∀ γ ∈ A0, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl; rfl
  have hWH : V0ExtProof (A0 ++ [walkHaltsForm spec W_walk (.var mj0) .one .zero (.var mj0)])
      [walkHaltsForm spec W_walk mjT (.add .one .zero) .zero mjT] :=
    (v0ShapeEqCond A0 hA0
      (walkHaltsForm spec W_walk (.var mj0) .one .zero (.var mj0))
      (walkHaltsForm spec W_walk mjT (.add .one .zero) .zero mjT)
      (sameArithShapeEnv_walkHalts spec W_walk
        (fun _ _ _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _)))
        (fun _ _ _ => rfl)
        (fun _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _))))).1
  refine v0CutW (walkHaltsForm spec W_walk mjT (.add .one .zero) .zero mjT) hWH (by v0m) ?_
  -- Assemble `v0_dfsRunGood_intro`!
  refine v0_dfsRunGood_intro spec W_walk W_dfs mjT effMT .one retModeT mj0
    (v0WL (v0ArithTrue (.le .one .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
    (v0Arith1 (.le effMT (bfvTwoA spec))
      (.le (.mul (.add .one (numConst 8)) (dfsCube effMT)) (dfsS spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, bfvTwoA, dfsCube, dfsS, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have h2a : effMT.evalLen ρ L ≤ 2 * spec.aTerm.evalLen ρ L := by omega
        have hc : effMT.evalLen ρ L * (effMT.evalLen ρ L * effMT.evalLen ρ L) ≤
            (2 * spec.aTerm.evalLen ρ L) *
              ((2 * spec.aTerm.evalLen ρ L) * (2 * spec.aTerm.evalLen ρ L)) :=
          Nat.mul_le_mul h2a (Nat.mul_le_mul h2a h2a)
        have heq : 9 * ((2 * spec.aTerm.evalLen ρ L) *
            ((2 * spec.aTerm.evalLen ρ L) * (2 * spec.aTerm.evalLen ρ L))) =
            72 * (spec.aTerm.evalLen ρ L *
              (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L)) := by ring_nf
        omega)
      (by v0m) (by v0m))
    (v0W (.ax (.le .one retModeT)) (by v0m) (by v0m))
    (v0W (.ax (.lt retModeT (numConst 3))) (by v0m) (by v0m))
    (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mjT .one u1) W_dfs)) (by v0m) (by v0m))
    fun τ _ => ?_
  -- Common bounds for `(s = 1, p = 0, vs = 0)`
  refine v0Cut1 (.le (.mul .one (dfsCube effMT)) (.mul (numConst 8) (dfsCube spec.aTerm)))
    (v0Arith1 (.le effMT (bfvTwoA spec))
      (.le (.mul .one (dfsCube effMT)) (.mul (numConst 8) (dfsCube spec.aTerm))) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, bfvTwoA, dfsCube, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have h2a : effMT.evalLen ρ L ≤ 2 * spec.aTerm.evalLen ρ L := by omega
        have hc := Nat.mul_le_mul h2a (Nat.mul_le_mul h2a h2a)
        have heq : (2 * spec.aTerm.evalLen ρ L) *
            ((2 * spec.aTerm.evalLen ρ L) * (2 * spec.aTerm.evalLen ρ L)) =
            8 * (spec.aTerm.evalLen ρ L *
              (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L)) := by ring_nf
        omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (.add .zero effMT) (bfvTwoA spec))
    (v0Arith1 (.le effMT (bfvTwoA spec)) (.le (.add .zero effMT) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (dfsScaleStepForm spec .one)
    (.orR₁ _ _ (v0WL (v0ArithTrue (.eq .one .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)) ?_
  refine v0ArithOr (.eq (.var τ) .zero) (.le .one (.var τ)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.eq_zero_or_pos (ρ τ)).imp decide_eq_true decide_eq_true) ?_ ?_
  · -- `τ = 0`: witness `(1, 0, 0, 0, 0, mjT)`
    refine v0Cut1 (.eq .zero (.var τ))
      (v0Arith1 (.eq (.var τ) .zero) (.eq .zero (.var τ)) rfl rfl
        (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (by v0m) (by v0m)) ?_
    refine v0Cut1 (.eq u0 (dfsPack spec .one .zero .zero .zero))
      (v0WL (v0ArithTrue (.eq u0 (dfsPack spec .one .zero .zero .zero)) rfl
        fun _ _ => by simp [satArithAtom, u0, dfsInitPack]) v0MemNil) ?_
    refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjT (.var τ)
          (dfsPack spec .one .zero .zero .zero)) W_dfs)
      (v0_dfsCell_congrL spec W_walk W_dfs mjT .zero u0 mjT (.var τ)
        (dfsPack spec .one .zero .zero .zero)) (by v0m) ?_
    refine v0Cut1 (dfsStepGoodCore spec W_walk W_dfs mjT effMT .one (.var τ)
        .one .zero .zero .zero .zero mjT)
      (.andR _ _
        (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mjT (.var τ)
          (dfsPack spec .one .zero .zero .zero)) W_dfs)) (by v0m) (by v0m))
        (.andR _ _
          (.andR _ _
            (v0WL (v0ArithTrue (.le .one .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
            (.andR _ _
              (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
              (v0WL (v0ArithTrue (.lt .zero (dfsCube .one)) rfl
                fun _ _ => by simp [satArithAtom, dfsCube]) v0MemNil)))
          (.andR _ _
            (v0W (.ax (dfsScaleStepForm spec .one)) (by v0m) (by v0m))
            (.andR _ _
              (v0W (.ax (.le (.mul .one (dfsCube effMT)) (.mul (numConst 8) (dfsCube spec.aTerm))))
                (by v0m) (by v0m))
              (.andR _ _
                (v0ImpR _ _ (.orR₁ _ _
                  (v0WL (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))
                (.andR _ _
                  (v0W (.ax (.le (.add .zero effMT) (bfvTwoA spec))) (by v0m) (by v0m))
                  (v0W (.ax (walkHaltsForm spec W_walk mjT (.add .one .zero) .zero mjT))
                    (by v0m) (by v0m)))))))) ?_
    exact v0WL (v0_dfsStepGoodAt_intro spec W_walk W_dfs mjT effMT .one (.var τ)
      .one .zero .zero .zero .zero mjT) (by v0m)
  · -- `1 ≤ τ` and `τ < 2` -> `τ = 1`: witness `(1, 0, 0, retModeT, 0, mjT)`
    refine v0Cut1 (.eq .one (.var τ))
      (v0Arith2 (.le .one (.var τ)) (.lt (.var τ) (.add .one .one)) (.eq .one (.var τ))
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)) ?_
    refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjT (.var τ) u1) W_dfs)
      (v0_dfsCell_congrL spec W_walk W_dfs mjT .one u1 mjT (.var τ) u1) (by v0m) ?_
    refine v0Cut1 (dfsStepGoodCore spec W_walk W_dfs mjT effMT .one (.var τ)
        .one .zero .zero retModeT .zero mjT)
      (.andR _ _
        (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mjT (.var τ) u1) W_dfs)) (by v0m) (by v0m))
        (.andR _ _
          (.andR _ _
            (v0WL (v0ArithTrue (.le .one .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
            (.andR _ _
              (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
              (v0WL (v0ArithTrue (.lt .zero (dfsCube .one)) rfl
                fun _ _ => by simp [satArithAtom, dfsCube]) v0MemNil)))
          (.andR _ _
            (v0W (.ax (dfsScaleStepForm spec .one)) (by v0m) (by v0m))
            (.andR _ _
              (v0W (.ax (.le (.mul .one (dfsCube effMT)) (.mul (numConst 8) (dfsCube spec.aTerm))))
                (by v0m) (by v0m))
              (.andR _ _
                (v0ImpR _ _
                  (v0ArithBot2 (.lt (.var τ) .one) (.le .one (.var τ)) rfl rfl
                    (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
                    (by v0m) (by v0m)))
                (.andR _ _
                  (v0W (.ax (.le (.add .zero effMT) (bfvTwoA spec))) (by v0m) (by v0m))
                  (v0W (.ax (walkHaltsForm spec W_walk mjT (.add .one .zero) .zero mjT))
                    (by v0m) (by v0m)))))))) ?_
    exact v0WL (v0_dfsStepGoodAt_intro spec W_walk W_dfs mjT effMT .one (.var τ)
      .one .zero .zero retModeT .zero mjT) (by v0m)

private def v0_dfsLookupMJ_root (spec : BFVSpec) (W_walk m j : Nat) (mjT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt .zero spec.aTerm, .lt mjT (walkM spec),
      .eq mjT (.add (.mul (.var m) spec.wTerm) (.var j))]
      [dfsLookupMJ spec W_walk mjT (.add .one .zero) (.var m) (.var j)] := by
  refine v0Cut1 (.lt (.add .one .zero) (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt (.add .one .zero) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0LetTerm mjT (max (bfvBMax spec) mjT.maxVar + 1) fun mj0 _ => ?_
  refine v0Cut1 (.lt (.var mj0) (walkM spec))
    (v0Arith2 (.eq (.var mj0) mjT) (.lt mjT (walkM spec)) (.lt (.var mj0) (walkM spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (walkHaltsForm spec W_walk (.var mj0) .one .zero (.var mj0))
    (v0_walkHalts_root spec W_walk mj0) (by v0m) ?_
  let A0 : List SigmaB0Form := [.eq (.var mj0) mjT]
  have hA0 : ∀ γ ∈ A0, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl; rfl
  have hWH : V0ExtProof (A0 ++ [walkHaltsForm spec W_walk (.var mj0) .one .zero (.var mj0)])
      [walkHaltsForm spec W_walk mjT (.add .one .zero) .zero mjT] :=
    (v0ShapeEqCond A0 hA0
      (walkHaltsForm spec W_walk (.var mj0) .one .zero (.var mj0))
      (walkHaltsForm spec W_walk mjT (.add .one .zero) .zero mjT)
      (sameArithShapeEnv_walkHalts spec W_walk
        (fun _ _ _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _)))
        (fun _ _ _ => rfl)
        (fun _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _))))).1
  refine v0CutW (walkHaltsForm spec W_walk mjT (.add .one .zero) .zero mjT) hWH (by v0m) ?_
  refine v0Cut1 (.le .zero (walkS spec))
    (v0WL (v0ArithTrue (.le .zero (walkS spec)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0CutW (posMJForm spec W_walk mjT (.add .one .zero) mjT)
    (v0_walkHalts_to_posMJ spec W_walk mjT (.add .one .zero) .zero mjT) (by v0m) ?_
  exact v0WL (v0_dfsLookupMJ_intro spec W_walk mjT (.add .one .zero) (.var m) (.var j) mjT) (by v0m)

/-- Standalone `dfsRunGoodForm` certificate for dummy root `mj = 0` (`effM = 2 * a`, `T = 1`, `retMode = 1`). -/
def v0_dfsRunGood_dummy (spec : BFVSpec) (W_walk W_dfs : Nat) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt .zero spec.aTerm, .lt .zero spec.wTerm]
      [dfsRunGoodForm spec W_walk W_dfs .zero (bfvTwoA spec) .one .one] := by
  refine v0Cut1 (.lt .zero (walkM spec))
    (v0Arith2 (.lt .zero spec.aTerm) (.lt .zero spec.wTerm) (.lt .zero (walkM spec))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, walkM, BFVSpec.lenTerm, bfvTwoA, NumTerm.evalLen] at h1 h2 ⊢
        exact Nat.mul_pos (by omega) h2)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.add .one .zero) (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt (.add .one .zero) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0LetTerm .zero (bfvBMax spec + 2) fun m hm => ?_
  refine v0LetTerm .zero m fun j hj => ?_
  refine v0Cut1 (.lt (.var m) (bfvTwoA spec))
    (v0Arith2 (.eq (.var m) .zero) (.lt .zero spec.aTerm) (.lt (.var m) (bfvTwoA spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var j) spec.wTerm)
    (v0Arith2 (.eq (.var j) .zero) (.lt .zero spec.wTerm) (.lt (.var j) spec.wTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq .zero (.add (.mul (.var m) spec.wTerm) (.var j)))
    (v0Arith2 (.eq (.var m) .zero) (.eq (.var j) .zero)
      (.eq .zero (.add (.mul (.var m) spec.wTerm) (.var j))) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2]; simp)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (dfsLookupMJ spec W_walk .zero (.add .one .zero) (.var m) (.var j))
    (v0_dfsLookupMJ_root spec W_walk m j .zero) (by v0m) ?_
  let u1 := dfsPack spec .one .zero .zero .one
  refine v0Cut1 (dfsDownMJBody spec W_walk .zero (dfsInitPack spec) u1 .one .zero .zero m j)
    (.andR _ _
      (v0W (.ax (dfsLookupMJ spec W_walk .zero (.add .one .zero) (.var m) (.var j))) (by v0m) (by v0m))
      (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.eq (.var m) .zero)) (by v0m) (by v0m))
        (v0WL (v0ArithTrue (.eq u1 u1) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))) ?_
  refine v0CutW (dfsDownAt spec W_walk .zero (dfsInitPack spec) u1 .one .zero .zero)
    (v0_dfsDownAt_intro_active spec W_walk .zero (dfsInitPack spec) u1 .one .zero .zero m j
      (by omega) (by omega)) (by v0m) ?_
  refine v0Cut1 (.le .one (bfvTwoA spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.le .one (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (bfvTwoA spec) (bfvTwoA spec))
    (v0WL (v0ArithTrue (.le (bfvTwoA spec) (bfvTwoA spec)) rfl fun _ _ => by simp [satArithAtom])
      v0MemNil) ?_
  refine v0Cut1 (.le .one .one)
    (v0WL (v0ArithTrue (.le .one .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.lt .one (numConst 3))
    (v0WL (v0ArithTrue (.lt .one (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  exact v0WL (v0_dfsRunGood_oneStep spec W_walk W_dfs .zero (bfvTwoA spec) .one) (by v0m)

/-- Standalone `dfsRunGoodForm` certificate for true leaf `(m, j)` (`a ≤ m < 2 * a`, `retMode = 2`). -/
def v0_dfsRunGood_leaf_true (spec : BFVSpec) (W_walk W_dfs m j : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt .zero spec.aTerm,
      .le spec.aTerm (.var m), .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm,
      bfvSubMJ spec m j spec.leaf]
      [dfsRunGoodForm spec W_walk W_dfs (bfvCellIdx spec m j) (.var m) .one (numConst 2)] := by
  let mjT := bfvCellIdx spec m j
  let u2 := dfsPack spec .one .zero .zero (numConst 2)
  refine v0CutW (.lt mjT (walkM spec))
    (v0_pair_lt (.var m) (.var j) (bfvTwoA spec) spec.wTerm) (by v0m) ?_
  refine v0Cut1 (.lt (.add .one .zero) (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt (.add .one .zero) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq mjT (.add (.mul (.var m) spec.wTerm) (.var j)))
    (v0WL (v0ArithTrue (.eq mjT (.add (.mul (.var m) spec.wTerm) (.var j))) rfl
      fun _ _ => by simp [satArithAtom, mjT, bfvCellIdx]) v0MemNil) ?_
  refine v0CutW (dfsLookupMJ spec W_walk mjT (.add .one .zero) (.var m) (.var j))
    (v0_dfsLookupMJ_root spec W_walk m j mjT) (by v0m) ?_
  refine v0CutW (bfvBindMJ spec (.var m) (.var j) spec.leaf)
    (v0_bfvBindMJ_intro spec m j spec.leaf hm hj) (by v0m) ?_
  refine v0Cut1 (dfsDownMJBody spec W_walk mjT (dfsInitPack spec) u2 .one .zero .zero m j)
    (.andR _ _
      (v0W (.ax (dfsLookupMJ spec W_walk mjT (.add .one .zero) (.var m) (.var j))) (by v0m) (by v0m))
      (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.le spec.aTerm (.var m))) (by v0m) (by v0m))
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (bfvBindMJ spec (.var m) (.var j) spec.leaf)) (by v0m) (by v0m))
          (v0WL (v0ArithTrue (.eq u2 u2) rfl fun _ _ => by simp [satArithAtom]) v0MemNil))))))) ?_
  refine v0CutW (dfsDownAt spec W_walk mjT (dfsInitPack spec) u2 .one .zero .zero)
    (v0_dfsDownAt_intro_active spec W_walk mjT (dfsInitPack spec) u2 .one .zero .zero m j hm hj)
    (by v0m) ?_
  refine v0Cut1 (.le .one (.var m))
    (v0Arith2 (.lt .zero spec.aTerm) (.le spec.aTerm (.var m)) (.le .one (.var m))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (.var m) (bfvTwoA spec))
    (v0Arith1 (.lt (.var m) (bfvTwoA spec)) (.le (.var m) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le .one (numConst 2))
    (v0WL (v0ArithTrue (.le .one (numConst 2)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.lt (numConst 2) (numConst 3))
    (v0WL (v0ArithTrue (.lt (numConst 2) (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  exact v0WL (v0_dfsRunGood_oneStep spec W_walk W_dfs mjT (.var m) (numConst 2)) (by v0m)

/-- Standalone `dfsRunGoodForm` certificate for false leaf `(m, j)` (`a ≤ m < 2 * a`, `retMode = 1`). -/
def v0_dfsRunGood_leaf_false (spec : BFVSpec) (W_walk W_dfs m j : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt .zero spec.aTerm,
      .le spec.aTerm (.var m), .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm,
      .neg (bfvSubMJ spec m j spec.leaf)]
      [dfsRunGoodForm spec W_walk W_dfs (bfvCellIdx spec m j) (.var m) .one .one] := by
  let mjT := bfvCellIdx spec m j
  let u1 := dfsPack spec .one .zero .zero .one
  refine v0CutW (.lt mjT (walkM spec))
    (v0_pair_lt (.var m) (.var j) (bfvTwoA spec) spec.wTerm) (by v0m) ?_
  refine v0Cut1 (.lt (.add .one .zero) (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt (.add .one .zero) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq mjT (.add (.mul (.var m) spec.wTerm) (.var j)))
    (v0WL (v0ArithTrue (.eq mjT (.add (.mul (.var m) spec.wTerm) (.var j))) rfl
      fun _ _ => by simp [satArithAtom, mjT, bfvCellIdx]) v0MemNil) ?_
  refine v0CutW (dfsLookupMJ spec W_walk mjT (.add .one .zero) (.var m) (.var j))
    (v0_dfsLookupMJ_root spec W_walk m j mjT) (by v0m) ?_
  refine v0Cut1 (.neg (bfvBindMJ spec (.var m) (.var j) spec.leaf))
    (.negR _ (v0CutW (bfvSubMJ spec m j spec.leaf)
      (v0_bfvBindMJ_elim spec m j spec.leaf hm hj) (by v0m)
      (v0W (.negL (bfvSubMJ spec m j spec.leaf) (.ax (bfvSubMJ spec m j spec.leaf)))
        (by v0m) v0MemNil))) ?_
  refine v0Cut1 (dfsDownMJBody spec W_walk mjT (dfsInitPack spec) u1 .one .zero .zero m j)
    (.andR _ _
      (v0W (.ax (dfsLookupMJ spec W_walk mjT (.add .one .zero) (.var m) (.var j))) (by v0m) (by v0m))
      (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.le spec.aTerm (.var m))) (by v0m) (by v0m))
        (.orR₂ _ _ (.andR _ _
          (v0W (.ax (.neg (bfvBindMJ spec (.var m) (.var j) spec.leaf))) (by v0m) (by v0m))
          (v0WL (v0ArithTrue (.eq u1 u1) rfl fun _ _ => by simp [satArithAtom]) v0MemNil))))))) ?_
  refine v0CutW (dfsDownAt spec W_walk mjT (dfsInitPack spec) u1 .one .zero .zero)
    (v0_dfsDownAt_intro_active spec W_walk mjT (dfsInitPack spec) u1 .one .zero .zero m j hm hj)
    (by v0m) ?_
  refine v0Cut1 (.le .one (.var m))
    (v0Arith2 (.lt .zero spec.aTerm) (.le spec.aTerm (.var m)) (.le .one (.var m))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (.var m) (bfvTwoA spec))
    (v0Arith1 (.lt (.var m) (bfvTwoA spec)) (.le (.var m) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le .one .one)
    (v0WL (v0ArithTrue (.le .one .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.lt .one (numConst 3))
    (v0WL (v0ArithTrue (.lt .one (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  exact v0WL (v0_dfsRunGood_oneStep spec W_walk W_dfs mjT (.var m) .one) (by v0m)

/-- Transfers inner `dfsStepGoodCore` at `(sT, pT, vsT, modeT, dT, mjCurT)` + outer membership
`W_dfs[mj0T, tOutT, dfsShiftPack ...]` into outer `dfsStepGoodAt` at `(mj0T, m0T, TOutT, tOutT)`. -/
def v0_dfsStepGood_shift (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mj0T m0T rT mjrT effMrT maskT TInT τInT TOutT tOutT
     sT pT vsT modeT dT mjCurT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT,
      .lt maskT (numConst 512),
      .lt modeT (numConst 3), .lt mjCurT (walkM spec),
      dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT τInT sT pT vsT modeT dT mjCurT,
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T tOutT
        (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs]
      [dfsStepGoodAt spec W_walk W_dfs mj0T m0T TOutT tOutT] := by
  refine v0WL (Γ := [dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT τInT
        sT pT vsT modeT dT mjCurT,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT,
      .lt maskT (numConst 512),
      .lt modeT (numConst 3), .lt mjCurT (walkM spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T tOutT
        (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs]) ?_ (by v0m)
  dsimp only [dfsStepGoodCore]
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
      (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))))))))
  refine v0WL (Γ := [.and (.le .one sT) (.and (.lt pT sT) (.lt vsT (dfsCube sT))),
      .le (.mul sT (dfsCube effMrT)) (.mul (numConst 8) (dfsCube spec.aTerm)),
      .le (.add dT effMrT) (bfvTwoA spec),
      walkHaltsForm spec W_walk mjrT (.add sT pT) dT mjCurT,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT,
      .lt maskT (numConst 512),
      .lt modeT (numConst 3), .lt mjCurT (walkM spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T tOutT
        (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs]) ?_ (by v0m)
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
  -- Deduce `sT ≤ a^3` and `sT < Q`
  refine v0Cut1 (.le sT (dfsCube spec.aTerm))
    (v0Arith3 (.lt .zero m0T) (.le (.add m0T m0T) effMrT)
      (.le (.mul sT (dfsCube effMrT)) (.mul (numConst 8) (dfsCube spec.aTerm)))
      (.le sT (dfsCube spec.aTerm)) rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 h3 ⊢
        simp only [evalLen_numConst] at h3
        have h2e : 2 ≤ effMrT.evalLen ρ L := by omega
        have h8 : 8 ≤ effMrT.evalLen ρ L * (effMrT.evalLen ρ L * effMrT.evalLen ρ L) :=
          Nat.mul_le_mul h2e (Nat.mul_le_mul h2e h2e)
        have hs8 : sT.evalLen ρ L * 8 ≤
            sT.evalLen ρ L * (effMrT.evalLen ρ L * (effMrT.evalLen ρ L * effMrT.evalLen ρ L)) :=
          Nat.mul_le_mul_left _ h8
        omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt m0T spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt sT (walkQ spec))
    (v0Arith2 (.lt .zero spec.aTerm) (.le sT (dfsCube spec.aTerm)) (.lt sT (walkQ spec))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, walkQ, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m) (by v0m)) ?_
  let sO := dfsShiftS sT
  let pO := dfsShiftP rT pT
  let vsO := dfsShiftVS maskT vsT
  refine v0Cut1 (.lt sO (walkQ spec))
    (v0Arith2 (.lt .zero spec.aTerm) (.le sT (dfsCube spec.aTerm)) (.lt sO (walkQ spec))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, sO, dfsShiftS, dfsCube, walkQ, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt pO sO)
    (v0Arith2 (.lt pT sT) (.lt rT (numConst 8)) (.lt pO sO) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, pO, sO, dfsShiftP, dfsShiftS, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt pO (walkQ spec))
    (v0Arith2 (.lt pO sO) (.lt sO (walkQ spec)) (.lt pO (walkQ spec)) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.lt vsO (.mul (dfsCube sT) (numConst 512)))
    (v0_pair_lt vsT maskT (dfsCube sT) (numConst 512)) (by v0m) ?_
  refine v0Cut1 (.lt vsO (dfsCube sO))
    (v0Arith1 (.lt vsO (.mul (dfsCube sT) (numConst 512))) (.lt vsO (dfsCube sO)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, sO, dfsShiftS, dfsCube, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢
        have : (sT.evalLen ρ L * (sT.evalLen ρ L * sT.evalLen ρ L)) * 512 =
            (8 * sT.evalLen ρ L) * ((8 * sT.evalLen ρ L) * (8 * sT.evalLen ρ L)) := by ring_nf
        omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt vsO (dfsQ3 spec))
    (v0Arith2 (.lt vsO (dfsCube sO)) (.lt sO (walkQ spec)) (.lt vsO (dfsQ3 spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
        have := Nat.mul_le_mul (Nat.le_of_lt h2)
          (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (dfsScaleStepForm spec sO) (v0_dfsScaleStep_mul8 spec sT) (by v0m) ?_
  refine v0Cut1 (.lt .one sO)
    (v0Arith1 (.le .one sT) (.lt .one sO) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, sO, dfsShiftS, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le .one sO)
    (v0Arith1 (.lt .one sO) (.le .one sO) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (.mul sO (dfsCube m0T)) (.mul (numConst 8) (dfsCube spec.aTerm)))
    (v0Arith2 (.le (.add m0T m0T) effMrT)
      (.le (.mul sT (dfsCube effMrT)) (.mul (numConst 8) (dfsCube spec.aTerm)))
      (.le (.mul sO (dfsCube m0T)) (.mul (numConst 8) (dfsCube spec.aTerm))) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, sO, dfsShiftS, dfsCube, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h2 ⊢
        have hc : (m0T.evalLen ρ L + m0T.evalLen ρ L) *
              ((m0T.evalLen ρ L + m0T.evalLen ρ L) * (m0T.evalLen ρ L + m0T.evalLen ρ L)) ≤
            effMrT.evalLen ρ L * (effMrT.evalLen ρ L * effMrT.evalLen ρ L) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
        have heq : (8 * sT.evalLen ρ L) *
            (m0T.evalLen ρ L * (m0T.evalLen ρ L * m0T.evalLen ρ L)) =
          sT.evalLen ρ L * ((m0T.evalLen ρ L + m0T.evalLen ρ L) *
            ((m0T.evalLen ρ L + m0T.evalLen ρ L) * (m0T.evalLen ρ L + m0T.evalLen ρ L))) := by
          ring_nf
        have hle := Nat.mul_le_mul_left (sT.evalLen ρ L) hc
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  -- WalkHalts shift: `d < 2 * a`, `(d + 1) + m0 ≤ 2 * a`, and `8 * (s + p) + r = sO + pO < Q`
  refine v0Cut1 (.lt dT (walkS spec))
    (v0Arith3 (.lt .zero m0T) (.le (.add m0T m0T) effMrT) (.le (.add dT effMrT) (bfvTwoA spec))
      (.lt dT (walkS spec)) rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, walkS, bfvTwoA, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.add dT .one) (walkS spec))
    (v0Arith3 (.lt .zero m0T) (.le (.add m0T m0T) effMrT) (.le (.add dT effMrT) (bfvTwoA spec))
      (.lt (.add dT .one) (walkS spec)) rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, walkS, bfvTwoA, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (.add (.add dT .one) m0T) (bfvTwoA spec))
    (v0Arith3 (.lt .zero m0T) (.le (.add m0T m0T) effMrT) (.le (.add dT effMrT) (bfvTwoA spec))
      (.le (.add (.add dT .one) m0T) (bfvTwoA spec)) rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le .one (.add sT pT))
    (v0Arith1 (.le .one sT) (.le .one (.add sT pT)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.add (.mul (numConst 8) (.add sT pT)) rT) (walkQ spec))
    (v0Arith4 (.lt .zero spec.aTerm) (.le sT (dfsCube spec.aTerm)) (.lt pT sT) (.lt rT (numConst 8))
      (.lt (.add (.mul (numConst 8) (.add sT pT)) rT) (walkQ spec)) rfl rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 h4 => by
        dsimp only [satArithAtomP, dfsCube, walkQ, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
        simp only [evalLen_numConst] at h4 ⊢
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (walkHaltsForm spec W_walk mj0T (.add (.mul (numConst 8) (.add sT pT)) rT)
        (.add dT .one) mjCurT)
    (v0_walkHalts_shift spec W_walk mj0T rT mjrT (.add sT pT) dT mjCurT) (by v0m) ?_
  have hWHO : V0ExtProof
      [walkHaltsForm spec W_walk mj0T (.add (.mul (numConst 8) (.add sT pT)) rT)
        (.add dT .one) mjCurT]
      [walkHaltsForm spec W_walk mj0T (.add sO pO) (.add dT .one) mjCurT] :=
    (v0ShapeEq _ _
      (sameArithShapeEnv_walkHalts spec W_walk
        (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ρ L _ => by
          dsimp only [sO, pO, dfsShiftS, dfsShiftP, evalSub, NumTerm.evalLen]
          simp only [evalLen_numConst]; omega)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
  refine v0CutW (walkHaltsForm spec W_walk mj0T (.add sO pO) (.add dT .one) mjCurT) hWHO
    (by v0m) ?_
  refine v0Cut1 (dfsStepGoodCore spec W_walk W_dfs mj0T m0T TOutT tOutT
      sO pO vsO modeT (.add dT .one) mjCurT)
    (.andR _ _
      (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T tOutT
        (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs)) (by v0m) (by v0m))
      (.andR _ _
        (.andR _ _
          (v0W (.ax (.le .one sO)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (.ax (.lt pO sO)) (by v0m) (by v0m))
            (v0W (.ax (.lt vsO (dfsCube sO))) (by v0m) (by v0m))))
        (.andR _ _
          (v0W (.ax (dfsScaleStepForm spec sO)) (by v0m) (by v0m))
          (.andR _ _
            (v0W (.ax (.le (.mul sO (dfsCube m0T)) (.mul (numConst 8) (dfsCube spec.aTerm))))
              (by v0m) (by v0m))
            (.andR _ _
              (v0ImpR _ _ (.orR₂ _ _ (v0W (.ax (.lt .one sO)) (by v0m) (by v0m))))
              (.andR _ _
                (v0W (.ax (.le (.add (.add dT .one) m0T) (bfvTwoA spec))) (by v0m) (by v0m))
                (v0W (.ax (walkHaltsForm spec W_walk mj0T (.add sO pO) (.add dT .one) mjCurT))
                  (by v0m) (by v0m)))))))) ?_
  exact v0WL (v0_dfsStepGoodAt_intro spec W_walk W_dfs mj0T m0T TOutT tOutT
    sO pO vsO modeT (.add dT .one) mjCurT) (by v0m)

/-! ## Section 4: Bounded Subtraction `v0_sub_exists` & Subtree Lockstep `v0_dfs_lockstep` -/

private def subExPred (aT : NumTerm) : TermPredForm :=
  let B := aT.maxVar
  { boundVar := B + 2
    pred := fun z =>
      .imp (.le aT z)
        (dfsBEx2 (max B z.maxVar) (.add z .one) .one fun d _ => .eq z (.add aT d))
    pred_maxVar := fun z => by
      dsimp only [dfsBEx2, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, B]
      omega
    pred_shape := fun C s₁ s₂ z₁ z₂ hf hz => by
      have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L aT = evalSub s₂ ρ L aT :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L aT fun y hy => hf y (by dsimp only [B]; omega) ρ L hC
      refine ⟨fun ρ L hC => by
          show evalSub s₁ ρ L aT ≤ evalSub s₁ ρ L z₁ ↔ evalSub s₂ ρ L aT ≤ evalSub s₂ ρ L z₂
          rw [ha ρ L hC, hz ρ L hC],
        sameArithShapeEnv_dfsBEx2
          (fun ρ L hC => by
            show evalSub s₁ ρ L z₁ + 1 = evalSub s₂ ρ L z₂ + 1; rw [hz ρ L hC])
          (fun _ _ _ => rfl)
          fun {sa₁ sa₂ d₁ _ d₂ _} hsa1 hsa2 hd _ ρ L hC => by
            have uz1 := evalSub_congr_maxVar sa₁ s₁ ρ L z₁ fun y hy => by rw [hsa1 y (by omega)]
            have uz2 := evalSub_congr_maxVar sa₂ s₂ ρ L z₂ fun y hy => by rw [hsa2 y (by omega)]
            have ua1 := evalSub_congr_maxVar sa₁ s₁ ρ L aT fun y hy => by
              rw [hsa1 y (by dsimp only [B]; omega)]
            have ua2 := evalSub_congr_maxVar sa₂ s₂ ρ L aT fun y hy => by
              rw [hsa2 y (by dsimp only [B]; omega)]
            show evalSub sa₁ ρ L z₁ = evalSub sa₁ ρ L aT + evalSub sa₁ ρ L d₁ ↔
              evalSub sa₂ ρ L z₂ = evalSub sa₂ ρ L aT + evalSub sa₂ ρ L d₂
            rw [uz1, uz2, ua1, ua2, hz ρ L hC, ha ρ L hC, hd ρ L hC]⟩ }

/-- Bounded subtraction in `V⁰`: from `aT ≤ bT`, introduces a fresh `d > bound` with `d < bT + 1`
and `bT = aT + d`. -/
def v0_sub_exists {Γ Δ : List SigmaB0Form} (aT bT : NumTerm) (bound : Nat)
    (hle : .le aT bT ∈ Γ)
    (h : ∀ d : Nat, bound < d →
      V0ExtProof (.lt (.var d) (.add bT .one) :: .eq bT (.add aT (.var d)) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let Pr := subExPred aT
  have hind : V0ExtProof [] [Pr.pred bT] :=
    v0IndPred Pr [] [] bT
      (by
        dsimp only [Pr, subExPred]
        refine v0ImpR _ _ ?_
        refine v0Cut1 (.lt .zero (.add .zero .one))
          (v0WL (v0ArithTrue (.lt .zero (.add .zero .one)) rfl fun _ _ => by simp [satArithAtom])
            v0MemNil) ?_
        refine v0Cut1 (.lt .zero .one)
          (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
        refine v0Cut1 (.eq .zero (.add aT .zero))
          (v0Arith1 (.le aT .zero) (.eq .zero (.add aT .zero)) rfl rfl
            (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (by v0m) (by v0m)) ?_
        exact v0WL (v0_dfsBEx2_intro (max aT.maxVar NumTerm.zero.maxVar) (.add .zero .one) .one
          .zero .zero (fun d _ => .eq .zero (.add aT d))
          fun {C s₁ s₂ d₁ _ d₂ _} hsE hd _ ρ L hC => by
            have ua := evalSub_congr_maxVar s₁ s₂ ρ L aT fun y hy => hsE y (by omega) ρ L hC
            show 0 = evalSub s₁ ρ L aT + evalSub s₁ ρ L d₁ ↔
              0 = evalSub s₂ ρ L aT + evalSub s₂ ρ L d₂
            rw [ua, hd ρ L hC]) (by v0m))
      (fun z _ => by
        dsimp only [Pr, subExPred]
        refine v0ImpR _ _ ?_
        refine v0ArithOr (.lt (.var z) aT) (.le aT (.var z)) rfl rfl
          (fun ρ L => by
            simp only [satArithAtom, NumTerm.evalLen]
            exact (Nat.lt_or_ge (ρ z) (aT.evalLen ρ L)).imp decide_eq_true decide_eq_true) ?_ ?_
        · refine v0Cut1 (.eq (.add (.var z) .one) (.add aT .zero))
            (v0Arith2 (.lt (.var z) aT) (.le aT (.add (.var z) .one))
              (.eq (.add (.var z) .one) (.add aT .zero)) rfl rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (by v0m) (by v0m) (by v0m)) ?_
          refine v0Cut1 (.lt .zero (.add (.add (.var z) .one) .one))
            (v0WL (v0ArithTrue (.lt .zero (.add (.add (.var z) .one) .one)) rfl
              fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
          refine v0Cut1 (.lt .zero .one)
            (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
          exact v0WL (v0_dfsBEx2_intro (max aT.maxVar (NumTerm.add (.var z) .one).maxVar)
            (.add (.add (.var z) .one) .one) .one .zero .zero
            (fun d _ => .eq (.add (.var z) .one) (.add aT d))
            fun {C s₁ s₂ d₁ _ d₂ _} hsE hd _ ρ L hC => by
              have ua := evalSub_congr_maxVar s₁ s₂ ρ L aT fun y hy => hsE y (by omega) ρ L hC
              have uz := evalSub_congr_maxVar s₁ s₂ ρ L (.add (.var z) .one)
                fun y hy => hsE y (by omega) ρ L hC
              show evalSub s₁ ρ L (.add (.var z) .one) = evalSub s₁ ρ L aT + evalSub s₁ ρ L d₁ ↔
                evalSub s₂ ρ L (.add (.var z) .one) = evalSub s₂ ρ L aT + evalSub s₂ ρ L d₂
              rw [uz, ua, hd ρ L hC]) (by v0m)
        · refine v0Pull2 (v0ImpL _ _ (v0W (.ax (.le aT (.var z))) (by v0m) (by v0m)) ?_)
          refine v0_dfsBEx2_elim (max aT.maxVar (NumTerm.var z).maxVar) (.add (.var z) .one) .one
            (fun d _ => .eq (.var z) (.add aT d)) 0
            (fun {C s₁ s₂ d₁ _ d₂ _} hsE hd _ ρ L hC => by
              have ua := evalSub_congr_maxVar s₁ s₂ ρ L aT fun y hy => hsE y (by omega) ρ L hC
              have uz := evalSub_congr_maxVar s₁ s₂ ρ L (.var z)
                fun y hy => hsE y (by omega) ρ L hC
              show evalSub s₁ ρ L (.var z) = evalSub s₁ ρ L aT + evalSub s₁ ρ L d₁ ↔
                evalSub s₂ ρ L (.var z) = evalSub s₂ ρ L aT + evalSub s₂ ρ L d₂
              rw [uz, ua, hd ρ L hC])
            fun d _ _ _ _ => ?_
          refine v0Cut1 (.lt (.add (.var d) .one) (.add (.add (.var z) .one) .one))
            (v0Arith1 (.lt (.var d) (.add (.var z) .one))
              (.lt (.add (.var d) .one) (.add (.add (.var z) .one) .one)) rfl rfl
              (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
              (by v0m) (by v0m)) ?_
          refine v0Cut1 (.lt .zero .one)
            (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
          refine v0Cut1 (.eq (.add (.var z) .one) (.add aT (.add (.var d) .one)))
            (v0Arith1 (.eq (.var z) (.add aT (.var d)))
              (.eq (.add (.var z) .one) (.add aT (.add (.var d) .one))) rfl rfl
              (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
              (by v0m) (by v0m)) ?_
          exact v0WL (v0_dfsBEx2_intro (max aT.maxVar (NumTerm.add (.var z) .one).maxVar)
            (.add (.add (.var z) .one) .one) .one (.add (.var d) .one) .zero
            (fun d' _ => .eq (.add (.var z) .one) (.add aT d'))
            fun {C s₁ s₂ d₁ _ d₂ _} hsE hd _ ρ L hC => by
              have ua := evalSub_congr_maxVar s₁ s₂ ρ L aT fun y hy => hsE y (by omega) ρ L hC
              have uz := evalSub_congr_maxVar s₁ s₂ ρ L (.add (.var z) .one)
                fun y hy => hsE y (by omega) ρ L hC
              show evalSub s₁ ρ L (.add (.var z) .one) = evalSub s₁ ρ L aT + evalSub s₁ ρ L d₁ ↔
                evalSub s₂ ρ L (.add (.var z) .one) = evalSub s₂ ρ L aT + evalSub s₂ ρ L d₂
              rw [uz, ua, hd ρ L hC]) (by v0m))
  refine v0CutW (Pr.pred bT) hind v0MemNil ?_
  dsimp only [Pr, subExPred]
  refine v0ImpL _ _ (v0W (.ax (.le aT bT)) (v0MemCons hle v0MemNil) (by v0m)) ?_
  refine v0_dfsBEx2_elim (max aT.maxVar bT.maxVar) (.add bT .one) .one
    (fun d _ => .eq bT (.add aT d)) bound
    (fun {C s₁ s₂ d₁ _ d₂ _} hsE hd _ ρ L hC => by
      have ua := evalSub_congr_maxVar s₁ s₂ ρ L aT fun y hy => hsE y (by omega) ρ L hC
      have ub := evalSub_congr_maxVar s₁ s₂ ρ L bT fun y hy => hsE y (by omega) ρ L hC
      show evalSub s₁ ρ L bT = evalSub s₁ ρ L aT + evalSub s₁ ρ L d₁ ↔
        evalSub s₂ ρ L bT = evalSub s₂ ρ L aT + evalSub s₂ ρ L d₂
      rw [ub, ua, hd ρ L hC])
    fun d _ _ hd _ => ?_
  exact v0WL (h d hd)
    (v0MemCons (.head _)
      (v0MemCons (.tail _ (.tail _ (.head _)))
        fun _ hx => .tail _ (.tail _ (.tail _ hx))))

/-- Downward (`mode = 0`) lockstep transfer from inner `dfsDownAt` to outer `dfsStepActive`. -/
private def v0_lockstep_down (spec : BFVSpec) (W_walk : Nat)
    (mj0T rT mjrT maskT sT pT vsT s'T p'T vs'T mode'T dT mjCurT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt .zero spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .lt maskT (numConst 512),
      .le .one sT, .le sT (dfsCube spec.aTerm), .lt pT sT, .lt vsT (dfsCube sT),
      .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
      .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
      .lt dT (walkS spec), .lt mjCurT (walkM spec),
      walkHaltsForm spec W_walk mjrT (.add sT pT) dT mjCurT,
      dfsDownAt spec W_walk mjrT (dfsPack spec sT pT vsT .zero)
        (dfsPack spec s'T p'T vs'T mode'T) sT pT vsT]
      [dfsStepActive spec W_walk mj0T
        (dfsShiftPack spec rT maskT sT pT vsT .zero)
        (dfsShiftPack spec rT maskT s'T p'T vs'T mode'T)] := by
  let uIn := dfsPack spec sT pT vsT .zero
  let vIn := dfsPack spec s'T p'T vs'T mode'T
  let sO := dfsShiftS sT
  let pO := dfsShiftP rT pT
  let vsO := dfsShiftVS maskT vsT
  let uOut := dfsShiftPack spec rT maskT sT pT vsT .zero
  let vOut := dfsShiftPack spec rT maskT s'T p'T vs'T mode'T
  -- Precompute outer component bounds (`sO < Q, pO < Q, vsO < Q^3, sO + pO < Q, 8 * sT < Q`)
  refine v0Cut1 (.lt (.mul (numConst 8) sT) (walkQ spec))
    (v0Arith2 (.lt .zero spec.aTerm) (.le sT (dfsCube spec.aTerm))
      (.lt (.mul (numConst 8) sT) (walkQ spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, walkQ, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.add (.mul (numConst 8) (.add sT pT)) rT) (walkQ spec))
    (v0Arith4 (.lt .zero spec.aTerm) (.le sT (dfsCube spec.aTerm)) (.lt pT sT) (.lt rT (numConst 8))
      (.lt (.add (.mul (numConst 8) (.add sT pT)) rT) (walkQ spec)) rfl rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 h4 => by
        dsimp only [satArithAtomP, dfsCube, walkQ, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
        simp only [evalLen_numConst] at h4 ⊢
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.add sT pT) (walkQ spec))
    (v0Arith1 (.lt (.add (.mul (numConst 8) (.add sT pT)) rT) (walkQ spec))
      (.lt (.add sT pT) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.add sO pO) (walkQ spec))
    (v0Arith1 (.lt (.add (.mul (numConst 8) (.add sT pT)) rT) (walkQ spec))
      (.lt (.add sO pO) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, sO, pO, dfsShiftS, dfsShiftP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt pO (walkQ spec))
    (v0Arith1 (.lt (.add sO pO) (walkQ spec)) (.lt pO (walkQ spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt vsO (.mul (dfsCube sT) (numConst 512)))
    (v0_pair_lt vsT maskT (dfsCube sT) (numConst 512)) (by v0m) ?_
  refine v0Cut1 (.lt vsO (dfsQ3 spec))
    (v0Arith2 (.lt vsO (.mul (dfsCube sT) (numConst 512)))
      (.lt (.mul (numConst 8) sT) (walkQ spec))
      (.lt vsO (dfsQ3 spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 h2
        have heq : (sT.evalLen ρ L * (sT.evalLen ρ L * sT.evalLen ρ L)) * 512 =
            (8 * sT.evalLen ρ L) * ((8 * sT.evalLen ρ L) * (8 * sT.evalLen ρ L)) := by ring_nf
        have hle := Nat.mul_le_mul (Nat.le_of_lt h2)
          (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt pT (walkQ spec))
    (v0Arith1 (.lt (.add sT pT) (walkQ spec)) (.lt pT (walkQ spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt vsT (dfsQ3 spec))
    (v0Arith1 (.lt vsO (dfsQ3 spec)) (.lt vsT (dfsQ3 spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, vsO, dfsShiftVS, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  -- Eliminate `dfsDownAt` on `mjrT`
  refine v0WL (Γ := [dfsDownAt spec W_walk mjrT uIn vIn sT pT vsT,
      .lt (.add sT pT) (walkQ spec),
      multiRunForm (walkJobSpec spec) W_walk,
      .lt .zero spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le .one sT, .lt (.add (.mul (numConst 8) (.add sT pT)) rT) (walkQ spec),
      .lt dT (walkS spec), .lt mjCurT (walkM spec),
      walkHaltsForm spec W_walk mjrT (.add sT pT) dT mjCurT,
      .lt (.mul (numConst 8) sT) (walkQ spec), .lt (.add sO pO) (walkQ spec),
      .lt pO (walkQ spec), .lt vsO (dfsQ3 spec),
      .lt pT (walkQ spec), .lt vsT (dfsQ3 spec),
      .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
      .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3)]) ?_ (by v0m)
  refine v0_dfsDownAt_elim spec W_walk mjrT uIn vIn sT pT vsT 0 ?_ fun m j hm _ hj => ?_
  · exact v0ArithBot2 (.le (walkQ spec) (.add sT pT)) (.lt (.add sT pT) (walkQ spec)) rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
      (by v0m) (by v0m)
  · have hjB : bfvBMax spec < j := by omega
    refine v0WL (Γ := [dfsDownMJBody spec W_walk mjrT uIn vIn sT pT vsT m j,
        .lt (.add sT pT) (walkQ spec), .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm,
        multiRunForm (walkJobSpec spec) W_walk,
        .lt .zero spec.aTerm, .lt mj0T (walkM spec),
        .lt rT (numConst 8), .lt mjrT (walkM spec),
        bfvTapDestForm spec mj0T rT mjrT,
        .le .one sT, .lt (.add (.mul (numConst 8) (.add sT pT)) rT) (walkQ spec),
        .lt dT (walkS spec), .lt mjCurT (walkM spec),
        walkHaltsForm spec W_walk mjrT (.add sT pT) dT mjCurT,
        .lt (.mul (numConst 8) sT) (walkQ spec), .lt (.add sO pO) (walkQ spec),
        .lt pO (walkQ spec), .lt vsO (dfsQ3 spec),
        .lt pT (walkQ spec), .lt vsT (dfsQ3 spec),
        .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
        .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3)]) ?_ (by v0m)
    refine v0AndL _ _ ?_
    -- Align `dfsLookupMJ` to `(mj0T, sO + pO)`!
    refine v0Cut1 (.le .one (.add sT pT))
      (v0Arith1 (.le .one sT) (.le .one (.add sT pT)) rfl rfl
        (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (by v0m) (by v0m)) ?_
    refine v0CutW (dfsLookupMJ spec W_walk mj0T (.add (.mul (numConst 8) (.add sT pT)) rT)
          (.var m) (.var j))
      (v0_walkLookup_align spec W_walk mj0T rT mjrT (.add sT pT) dT mjCurT (.var m) (.var j))
      (by v0m) ?_
    have hLkO : V0ExtProof
        [dfsLookupMJ spec W_walk mj0T (.add (.mul (numConst 8) (.add sT pT)) rT) (.var m) (.var j)]
        [dfsLookupMJ spec W_walk mj0T (.add sO pO) (.var m) (.var j)] :=
      (v0ShapeEq _ _
        (sameArithShapeEnv_dfsLookupMJ spec W_walk
          (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L _ => by
            dsimp only [sO, pO, dfsShiftS, dfsShiftP, evalSub, NumTerm.evalLen]
            simp only [evalLen_numConst]; omega)
          (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
    refine v0CutW (dfsLookupMJ spec W_walk mj0T (.add sO pO) (.var m) (.var j)) hLkO (by v0m) ?_
    -- Helper finishing `dfsStepActive` from `dfsDownCaseBody` on outer `mj0T`
    have finishDown : ∀ {Γ' : List SigmaB0Form},
        (.lt (.add sO pO) (walkQ spec) ∈ Γ') →
        (.lt (.var m) (bfvTwoA spec) ∈ Γ') →
        (.lt (.var j) spec.wTerm ∈ Γ') →
        (dfsLookupMJ spec W_walk mj0T (.add sO pO) (.var m) (.var j) ∈ Γ') →
        (.lt sO (walkQ spec) ∈ Γ') →
        (.lt pO (walkQ spec) ∈ Γ') →
        (.lt vsO (dfsQ3 spec) ∈ Γ') →
        V0ExtProof Γ' [dfsDownCaseBody spec uOut vOut sO pO vsO m j] →
        V0ExtProof Γ' [dfsStepActive spec W_walk mj0T uOut vOut] :=
      fun hspO hmL hjL hLk hsOL hpOL hvsOL hCase => by
        refine v0Cut1 (dfsDownMJBody spec W_walk mj0T uOut vOut sO pO vsO m j)
          (.andR _ _
            (v0W (.ax (dfsLookupMJ spec W_walk mj0T (.add sO pO) (.var m) (.var j)))
              (v0MemCons hLk v0MemNil) (by v0m))
            hCase) ?_
        refine v0CutW (dfsDownAt spec W_walk mj0T uOut vOut sO pO vsO)
          (v0_dfsDownAt_intro_active spec W_walk mj0T uOut vOut sO pO vsO m j hm hjB)
          (v0MemCons (.tail _ hspO)
            (v0MemCons (.tail _ hmL)
              (v0MemCons (.tail _ hjL)
                (v0MemCons (.head _) v0MemNil)))) ?_
        refine v0Cut1 (.lt .zero (numConst 3))
          (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by simp [satArithAtom])
            v0MemNil) ?_
        refine v0Cut1 (dfsStepInnerCase spec W_walk mj0T uOut vOut sO pO vsO .zero)
          (.andR _ _
            (v0WL (v0ArithTrue (.eq uOut (dfsPack spec sO pO vsO .zero)) rfl
              fun _ _ => by simp [satArithAtom, uOut, dfsShiftPack, sO, pO, vsO]) v0MemNil)
            (.orR₁ _ _ (.andR _ _
              (v0WL (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
              (v0W (.ax (dfsDownAt spec W_walk mj0T uOut vOut sO pO vsO)) (by v0m) (by v0m))))) ?_
        exact v0WL (v0_dfsStepActive_intro spec W_walk mj0T uOut vOut sO pO vsO .zero)
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ hsOL))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ hpOL))))
              (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ hvsOL))))
                (v0MemCons (.tail _ (.head _))
                  (v0MemCons (.head _) v0MemNil)))))
    -- Case split `dfsDownCaseBody` on inner `(m, j)`
    refine v0WL (Γ := [dfsDownCaseBody spec uIn vIn sT pT vsT m j,
        .lt (.add sO pO) (walkQ spec), .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm,
        dfsLookupMJ spec W_walk mj0T (.add sO pO) (.var m) (.var j),
        .lt (.mul (numConst 8) sT) (walkQ spec),
        .lt pO (walkQ spec), .lt vsO (dfsQ3 spec),
        .lt .zero spec.aTerm,
        .lt pT (walkQ spec), .lt vsT (dfsQ3 spec),
        .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
        .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3)]) ?_ (by v0m)
    dsimp only [dfsDownCaseBody]
    refine .orL _ _ (v0AndL _ _ ?_) (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0AndL _ _ ?_)))
    · -- `m = 0`: `vIn = dfsPack sT pT vsT .one`
      refine v0Cut1 (.lt .one (numConst 3))
        (v0WL (v0ArithTrue (.lt .one (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      refine v0CutW (.and (.eq s'T sT) (.and (.eq p'T pT) (.and (.eq vs'T vsT) (.eq mode'T .one))))
        (v0_dfsPack_inj spec s'T p'T vs'T mode'T sT pT vsT .one) (by v0m) ?_
      refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
      exact finishDown (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (.eq (.var m) .zero)) (by v0m) (by v0m))
          (v0Arith4 (.eq s'T sT) (.eq p'T pT) (.eq vs'T vsT) (.eq mode'T .one)
            (.eq vOut (dfsPack spec sO pO vsO .one)) rfl rfl rfl rfl rfl
            (fun _ _ h1 h2 h3 h4 => by
              dsimp only [satArithAtomP, vOut, dfsShiftPack, dfsPack, sO, pO, vsO,
                dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
              rw [h1, h2, h3, h4])
            (by v0m) (by v0m) (by v0m) (by v0m) (by v0m))))
    · -- `a ≤ m`: split on `leaf` vs `¬leaf`
      refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
      · refine v0Cut1 (.lt (numConst 2) (numConst 3))
          (v0WL (v0ArithTrue (.lt (numConst 2) (numConst 3)) rfl fun _ _ => by simp [satArithAtom])
            v0MemNil) ?_
        refine v0CutW (.and (.eq s'T sT) (.and (.eq p'T pT)
            (.and (.eq vs'T vsT) (.eq mode'T (numConst 2)))))
          (v0_dfsPack_inj spec s'T p'T vs'T mode'T sT pT vsT (numConst 2)) (by v0m) ?_
        refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
        exact finishDown (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
          (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
            (v0W (.ax (.le spec.aTerm (.var m))) (by v0m) (by v0m))
            (.orR₁ _ _ (.andR _ _
              (v0W (.ax (bfvBindMJ spec (.var m) (.var j) spec.leaf)) (by v0m) (by v0m))
              (v0Arith4 (.eq s'T sT) (.eq p'T pT) (.eq vs'T vsT) (.eq mode'T (numConst 2))
                (.eq vOut (dfsPack spec sO pO vsO (numConst 2))) rfl rfl rfl rfl rfl
                (fun _ _ h1 h2 h3 h4 => by
                  dsimp only [satArithAtomP, vOut, dfsShiftPack, dfsPack, sO, pO, vsO,
                    dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
                  rw [h1, h2, h3, h4])
                (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)))))))
      · refine v0Cut1 (.lt .one (numConst 3))
          (v0WL (v0ArithTrue (.lt .one (numConst 3)) rfl fun _ _ => by simp [satArithAtom])
            v0MemNil) ?_
        refine v0CutW (.and (.eq s'T sT) (.and (.eq p'T pT) (.and (.eq vs'T vsT) (.eq mode'T .one))))
          (v0_dfsPack_inj spec s'T p'T vs'T mode'T sT pT vsT .one) (by v0m) ?_
        refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
        exact finishDown (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
          (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
            (v0W (.ax (.le spec.aTerm (.var m))) (by v0m) (by v0m))
            (.orR₂ _ _ (.andR _ _
              (v0W (.ax (.neg (bfvBindMJ spec (.var m) (.var j) spec.leaf))) (by v0m) (by v0m))
              (v0Arith4 (.eq s'T sT) (.eq p'T pT) (.eq vs'T vsT) (.eq mode'T .one)
                (.eq vOut (dfsPack spec sO pO vsO .one)) rfl rfl rfl rfl rfl
                (fun _ _ h1 h2 h3 h4 => by
                  dsimp only [satArithAtomP, vOut, dfsShiftPack, dfsPack, sO, pO, vsO,
                    dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
                  rw [h1, h2, h3, h4])
                (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)))))))
    · -- `0 < m < a`: split on `8 * sT < Q` vs `Q ≤ 8 * sT`
      refine v0Pull2 (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
      · refine v0Cut1 (.lt .zero (numConst 3))
          (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by simp [satArithAtom])
            v0MemNil) ?_
        refine v0CutW (.and (.eq s'T (.mul (numConst 8) sT))
            (.and (.eq p'T pT) (.and (.eq vs'T vsT) (.eq mode'T .zero))))
          (v0_dfsPack_inj spec s'T p'T vs'T mode'T (.mul (numConst 8) sT) pT vsT .zero) (by v0m) ?_
        refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
        -- Deduce `8 * sO < Q` from `s'T = 8 * sT` and `s'T ≤ a^3`!
        refine v0Cut1 (.lt (.mul (numConst 8) sO) (walkQ spec))
          (v0Arith3 (.lt .zero spec.aTerm) (.eq s'T (.mul (numConst 8) sT))
            (.le s'T (dfsCube spec.aTerm)) (.lt (.mul (numConst 8) sO) (walkQ spec))
            rfl rfl rfl rfl
            (fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, sO, dfsShiftS, dfsCube, walkQ, NumTerm.evalLen] at h1 h2 h3 ⊢
              simp only [evalLen_numConst] at h2 ⊢
              have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
            (by v0m) (by v0m) (by v0m) (by v0m)) ?_
        exact finishDown (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
          (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
            (.andR _ _
              (v0W (.ax (.lt .zero (.var m))) (by v0m) (by v0m))
              (v0W (.ax (.lt (.var m) spec.aTerm)) (by v0m) (by v0m)))
            (.orR₁ _ _ (.andR _ _
              (v0W (.ax (.lt (.mul (numConst 8) sO) (walkQ spec))) (by v0m) (by v0m))
              (v0Arith4 (.eq s'T (.mul (numConst 8) sT)) (.eq p'T pT) (.eq vs'T vsT) (.eq mode'T .zero)
                (.eq vOut (dfsPack spec (.mul (numConst 8) sO) pO vsO .zero)) rfl rfl rfl rfl rfl
                (fun _ _ h1 h2 h3 h4 => by
                  dsimp only [satArithAtomP, vOut, dfsShiftPack, dfsPack, sO, pO, vsO,
                    dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
                  rw [h1, h2, h3, h4])
                (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)))))))
      · exact v0ArithBot2 (.lt (.mul (numConst 8) sT) (walkQ spec))
          (.le (walkQ spec) (.mul (numConst 8) sT)) rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
          (by v0m) (by v0m)

/-- Pop (`6 ≤ c`) branch of `v0_lockstep_up`: transfers inner `dfsPopGateAt` to outer `dfsPopGateAt`. -/
private def v0_lockstep_up_pop (spec : BFVSpec) (W_walk : Nat)
    (mj0T rT mjrT maskT sT pT vsT modeT s'T p'T vs'T mode'T d'T mjCur'T : NumTerm)
    (s0 c p0 nm anc : Nat) :
    V0ExtProof [dfsPopGateAt spec W_walk mjrT (dfsPack spec s'T p'T vs'T mode'T)
        (.var s0) (.var p0) (.var anc) (.var nm),
      .le (numConst 6) (.var c),
      .lt (dfsShiftP rT (.var p0)) (dfsShiftS (.var s0)),
      .eq sT (.mul (.var s0) (numConst 8)),
      .lt (dfsShiftS sT) (walkQ spec),
      .lt (dfsShiftS (.var s0)) (walkQ spec),
      .lt (dfsShiftP rT (.var p0)) (walkQ spec),
      .lt (dfsShiftVS maskT (.var anc)) (dfsQ3 spec),
      .lt (.var nm) (numConst 1024),
      .lt p'T (walkQ spec), .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
      .le .one s'T, .le s'T (dfsCube spec.aTerm),
      .lt .zero spec.aTerm,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt mj0T (walkM spec), .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
      walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T]
      [dfsUpStepCase spec W_walk mj0T
        (dfsShiftPack spec rT maskT sT pT vsT modeT)
        (dfsShiftPack spec rT maskT s'T p'T vs'T mode'T)
        (dfsShiftS sT) (dfsShiftP rT pT)
        (dfsShiftS (.var s0)) (.var c) (dfsShiftP rT (.var p0))
        (.var nm) (dfsShiftVS maskT (.var anc))] := by
  let vIn := dfsPack spec s'T p'T vs'T mode'T
  let vOut := dfsShiftPack spec rT maskT s'T p'T vs'T mode'T
  let sO := dfsShiftS sT
  let s0O := dfsShiftS (.var s0)
  let p0O := dfsShiftP rT (.var p0)
  let ancO := dfsShiftVS maskT (.var anc)
  refine v0_dfsPopGateAt_elim spec W_walk mjrT vIn (.var s0) (.var p0) (.var anc) (.var nm) 0
    fun pm pj hpm _ hpj => ?_
  have hpjB : bfvBMax spec < pj := by omega
  refine v0Pull2 (v0AndL _ _ ?_)
  refine v0Cut1 (.lt (.add (.mul (numConst 8) (.add (.var s0) (.var p0))) rT) (walkQ spec))
    (v0Arith3 (.lt p0O s0O) (.eq sT (.mul (.var s0) (numConst 8))) (.lt sO (walkQ spec))
      (.lt (.add (.mul (numConst 8) (.add (.var s0) (.var p0))) rT) (walkQ spec))
      rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, sO, s0O, p0O, dfsShiftS, dfsShiftP, NumTerm.evalLen] at h1 h2 h3 ⊢
        simp only [evalLen_numConst] at h1 h2 h3 ⊢; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var s0) (walkQ spec))
    (v0Arith1 (.lt s0O (walkQ spec)) (.lt (.var s0) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, s0O, dfsShiftS, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var p0) (walkQ spec))
    (v0Arith1 (.lt p0O (walkQ spec)) (.lt (.var p0) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, p0O, dfsShiftP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var anc) (dfsQ3 spec))
    (v0Arith1 (.lt ancO (dfsQ3 spec)) (.lt (.var anc) (dfsQ3 spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, ancO, dfsShiftVS, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  have alignPop : ∀ {Γ' : List SigmaB0Form},
      (.eq s'T (.var s0) ∈ Γ') → (.eq p'T (.var p0) ∈ Γ') →
      (.le .one s'T ∈ Γ') →
      (.lt (.add (.mul (numConst 8) (.add (.var s0) (.var p0))) rT) (walkQ spec) ∈ Γ') →
      (multiRunForm (walkJobSpec spec) W_walk ∈ Γ') →
      (.lt mj0T (walkM spec) ∈ Γ') → (.lt rT (numConst 8) ∈ Γ') →
      (.lt mjrT (walkM spec) ∈ Γ') → (bfvTapDestForm spec mj0T rT mjrT ∈ Γ') →
      (.lt d'T (walkS spec) ∈ Γ') → (.lt mjCur'T (walkM spec) ∈ Γ') →
      (walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T ∈ Γ') →
      (.lt (.var pj) spec.wTerm ∈ Γ') →
      (dfsLookupMJ spec W_walk mjrT (.add (.var s0) (.var p0)) (.var pm) (.var pj) ∈ Γ') →
      V0ExtProof Γ' [dfsLookupMJ spec W_walk mj0T (.add s0O p0O) (.var pm) (.var pj)] :=
    fun hsEq hpEq h1s' hq8L hRun hmj0L hrL hmjrL hTap hd'L hmc'L hWH' hpjL hLkIn => by
      let Aqp : List SigmaB0Form := [.eq s'T (.var s0), .eq p'T (.var p0)]
      have hAqp : ∀ γ ∈ Aqp, γ.isArithAtom = true := fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h2
        · rfl
        · rcases List.mem_singleton.mp h2 with rfl; rfl
      have hWH0 : V0ExtProof
          (Aqp ++ [walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T])
          [walkHaltsForm spec W_walk mjrT (.add (.var s0) (.var p0)) d'T mjCur'T] :=
        (v0ShapeEqCond Aqp hAqp
          (walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T)
          (walkHaltsForm spec W_walk mjrT (.add (.var s0) (.var p0)) d'T mjCur'T)
          (sameArithShapeEnv_walkHalts spec W_walk
            (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L hsat => by
              have h1 : s'T.evalLen ρ L = ρ s0 := of_decide_eq_true (hsat _ (.head _))
              have h2 : p'T.evalLen ρ L = ρ p0 := of_decide_eq_true (hsat _ (.tail _ (.head _)))
              dsimp only [evalSub, NumTerm.evalLen]; rw [h1, h2])
            (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
      refine v0CutW (walkHaltsForm spec W_walk mjrT (.add (.var s0) (.var p0)) d'T mjCur'T) hWH0
        (v0MemCons hsEq (v0MemCons hpEq (v0MemCons hWH' v0MemNil))) ?_
      refine v0Cut1 (.le .one (.add (.var s0) (.var p0)))
        (v0Arith2 (.eq s'T (.var s0)) (.le .one s'T) (.le .one (.add (.var s0) (.var p0)))
          rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (.tail _ hsEq) (.tail _ h1s') (by v0m)) ?_
      refine v0CutW (dfsLookupMJ spec W_walk mj0T
            (.add (.mul (numConst 8) (.add (.var s0) (.var p0))) rT) (.var pm) (.var pj))
        (v0_walkLookup_align spec W_walk mj0T rT mjrT (.add (.var s0) (.var p0))
          d'T mjCur'T (.var pm) (.var pj))
        (v0MemCons (.tail _ (.tail _ hRun))
          (v0MemCons (.tail _ (.tail _ hmj0L))
            (v0MemCons (.tail _ (.tail _ hrL))
              (v0MemCons (.tail _ (.tail _ hmjrL))
                (v0MemCons (.tail _ (.tail _ hTap))
                  (v0MemCons (.head _)
                    (v0MemCons (.tail _ (.tail _ hq8L))
                      (v0MemCons (.tail _ (.tail _ hd'L))
                        (v0MemCons (.tail _ (.tail _ hmc'L))
                          (v0MemCons (.tail _ (.head _))
                            (v0MemCons (.tail _ (.tail _ hpjL))
                              (v0MemCons (.tail _ (.tail _ hLkIn)) v0MemNil)))))))))))) ?_
      have hLkO : V0ExtProof
          [dfsLookupMJ spec W_walk mj0T
            (.add (.mul (numConst 8) (.add (.var s0) (.var p0))) rT) (.var pm) (.var pj)]
          [dfsLookupMJ spec W_walk mj0T (.add s0O p0O) (.var pm) (.var pj)] :=
        (v0ShapeEq _ _
          (sameArithShapeEnv_dfsLookupMJ spec W_walk
            (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L _ => by
              dsimp only [s0O, p0O, dfsShiftS, dfsShiftP, evalSub, NumTerm.evalLen]
              simp only [evalLen_numConst]; omega)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
      exact v0WL hLkO (v0MemCons (.head _) v0MemNil)
  -- Move `dfsPopGateCaseBody` (currently at index 5 after 4 cuts + `dfsLookupMJ`) to head
  refine v0WL (Γ := [dfsPopGateCaseBody spec vIn (.var s0) (.var p0) (.var anc) (.var nm) pm pj,
      dfsLookupMJ spec W_walk mjrT (.add (.var s0) (.var p0)) (.var pm) (.var pj),
      .lt (.var pm) (bfvTwoA spec), .lt (.var pj) spec.wTerm,
      .lt (.add (.mul (numConst 8) (.add (.var s0) (.var p0))) rT) (walkQ spec),
      .lt (.var s0) (walkQ spec), .lt (.var p0) (walkQ spec), .lt (.var anc) (dfsQ3 spec),
      .le (numConst 6) (.var c),
      .lt s0O (walkQ spec), .lt p0O (walkQ spec), .lt ancO (dfsQ3 spec),
      .lt (.var nm) (numConst 1024),
      .lt p'T (walkQ spec), .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
      .le .one s'T,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt mj0T (walkM spec), .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
      walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T]) ?_ (by v0lhs6; v0m)
  dsimp only [dfsPopGateCaseBody]
  refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
  · refine v0Cut1 (.lt (numConst 2) (numConst 3))
      (v0WL (v0ArithTrue (.lt (numConst 2) (numConst 3)) rfl fun _ _ => by simp [satArithAtom])
        v0MemNil) ?_
    refine v0CutW (.and (.eq s'T (.var s0)) (.and (.eq p'T (.var p0))
        (.and (.eq vs'T (.var anc)) (.eq mode'T (numConst 2)))))
      (v0_dfsPack_inj spec s'T p'T vs'T mode'T (.var s0) (.var p0) (.var anc) (numConst 2))
      (by v0m) ?_
    refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    refine v0Cut1 (dfsLookupMJ spec W_walk mj0T (.add s0O p0O) (.var pm) (.var pj))
      (alignPop (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (by v0m) (by v0m) (by v0m) (by v0m)
        (by v0m) (by v0m) (by v0m) (by v0m)) ?_
    refine v0Cut1 (dfsPopGateMJBody spec W_walk mj0T vOut s0O p0O ancO (.var nm) pm pj)
      (.andR _ _
        (v0W (.ax (dfsLookupMJ spec W_walk mj0T (.add s0O p0O) (.var pm) (.var pj)))
          (by v0m) (by v0m))
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (dfsGateForm spec pm pj (.var nm))) (by v0m) (by v0m))
          (v0Arith4 (.eq s'T (.var s0)) (.eq p'T (.var p0))
            (.eq vs'T (.var anc)) (.eq mode'T (numConst 2))
            (.eq vOut (dfsPack spec s0O p0O ancO (numConst 2))) rfl rfl rfl rfl rfl
            (fun _ _ h1 h2 h3 h4 => by
              dsimp only [satArithAtomP, vOut, dfsShiftPack, dfsPack, s0O, p0O, ancO,
                dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
              rw [h1, h2, h3, h4])
            (by v0m) (by v0m) (by v0m) (by v0m) (by v0m))))) ?_
    refine v0CutW (dfsPopGateAt spec W_walk mj0T vOut s0O p0O ancO (.var nm))
      (v0_dfsPopGateAt_intro spec W_walk mj0T vOut s0O p0O ancO (.var nm) pm pj hpm hpjB)
      (by v0m) ?_
    exact .orR₂ _ _ (.andR _ _
      (v0W (.ax (.le (numConst 6) (.var c))) (by v0m) (by v0m))
      (v0W (.ax (dfsPopGateAt spec W_walk mj0T vOut s0O p0O ancO (.var nm))) (by v0m) (by v0m)))
  · refine v0Cut1 (.lt .one (numConst 3))
      (v0WL (v0ArithTrue (.lt .one (numConst 3)) rfl fun _ _ => by simp [satArithAtom])
        v0MemNil) ?_
    refine v0CutW (.and (.eq s'T (.var s0)) (.and (.eq p'T (.var p0))
        (.and (.eq vs'T (.var anc)) (.eq mode'T .one))))
      (v0_dfsPack_inj spec s'T p'T vs'T mode'T (.var s0) (.var p0) (.var anc) .one)
      (by v0m) ?_
    refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    refine v0Cut1 (dfsLookupMJ spec W_walk mj0T (.add s0O p0O) (.var pm) (.var pj))
      (alignPop (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (by v0m) (by v0m) (by v0m) (by v0m)
        (by v0m) (by v0m) (by v0m) (by v0m)) ?_
    refine v0Cut1 (dfsPopGateMJBody spec W_walk mj0T vOut s0O p0O ancO (.var nm) pm pj)
      (.andR _ _
        (v0W (.ax (dfsLookupMJ spec W_walk mj0T (.add s0O p0O) (.var pm) (.var pj)))
          (by v0m) (by v0m))
        (.orR₂ _ _ (.andR _ _
          (v0W (.ax (.neg (dfsGateForm spec pm pj (.var nm)))) (by v0m) (by v0m))
          (v0Arith4 (.eq s'T (.var s0)) (.eq p'T (.var p0))
            (.eq vs'T (.var anc)) (.eq mode'T .one)
            (.eq vOut (dfsPack spec s0O p0O ancO .one)) rfl rfl rfl rfl rfl
            (fun _ _ h1 h2 h3 h4 => by
              dsimp only [satArithAtomP, vOut, dfsShiftPack, dfsPack, s0O, p0O, ancO,
                dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
              rw [h1, h2, h3, h4])
            (by v0m) (by v0m) (by v0m) (by v0m) (by v0m))))) ?_
    refine v0CutW (dfsPopGateAt spec W_walk mj0T vOut s0O p0O ancO (.var nm))
      (v0_dfsPopGateAt_intro spec W_walk mj0T vOut s0O p0O ancO (.var nm) pm pj hpm hpjB)
      (by v0m) ?_
    exact .orR₂ _ _ (.andR _ _
      (v0W (.ax (.le (numConst 6) (.var c))) (by v0m) (by v0m))
      (v0W (.ax (dfsPopGateAt spec W_walk mj0T vOut s0O p0O ancO (.var nm))) (by v0m) (by v0m)))

/-- Upward (`0 < mode < 3`, `1 < s`) lockstep transfer from inner `dfsUpAt` to outer `dfsStepActive`. -/
private def v0_lockstep_up (spec : BFVSpec) (W_walk : Nat)
    (mj0T rT mjrT maskT sT pT vsT modeT s'T p'T vs'T mode'T d'T mjCur'T : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt .zero spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .lt maskT (numConst 512),
      .lt .one sT, .le sT (dfsCube spec.aTerm), .lt pT sT, .lt vsT (dfsCube sT),
      dfsScaleStepForm spec sT, .lt .zero modeT, .lt modeT (numConst 3),
      .le .one s'T, .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
      .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
      .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
      walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T,
      dfsUpAt spec W_walk mjrT (dfsPack spec sT pT vsT modeT)
        (dfsPack spec s'T p'T vs'T mode'T) sT pT vsT modeT]
      [dfsStepActive spec W_walk mj0T
        (dfsShiftPack spec rT maskT sT pT vsT modeT)
        (dfsShiftPack spec rT maskT s'T p'T vs'T mode'T)] := by
  let uIn := dfsPack spec sT pT vsT modeT
  let vIn := dfsPack spec s'T p'T vs'T mode'T
  let sO := dfsShiftS sT
  let pO := dfsShiftP rT pT
  let vsO := dfsShiftVS maskT vsT
  let uOut := dfsShiftPack spec rT maskT sT pT vsT modeT
  let vOut := dfsShiftPack spec rT maskT s'T p'T vs'T mode'T
  refine v0Cut1 (.lt sO (walkQ spec))
    (v0Arith2 (.lt .zero spec.aTerm) (.le sT (dfsCube spec.aTerm)) (.lt sO (walkQ spec))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, sO, dfsShiftS, dfsCube, walkQ, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .one sO)
    (v0Arith1 (.lt .one sT) (.lt .one sO) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, sO, dfsShiftS, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt pO sO)
    (v0Arith2 (.lt pT sT) (.lt rT (numConst 8)) (.lt pO sO) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, pO, sO, dfsShiftP, dfsShiftS, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt pO (walkQ spec))
    (v0Arith2 (.lt pO sO) (.lt sO (walkQ spec)) (.lt pO (walkQ spec)) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt vsO (.mul (dfsCube sT) (numConst 512)))
    (v0_pair_lt vsT maskT (dfsCube sT) (numConst 512)) (by v0m) ?_
  refine v0Cut1 (.lt vsO (dfsCube sO))
    (v0Arith1 (.lt vsO (.mul (dfsCube sT) (numConst 512))) (.lt vsO (dfsCube sO)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, sO, dfsShiftS, dfsCube, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢
        have : (sT.evalLen ρ L * (sT.evalLen ρ L * sT.evalLen ρ L)) * 512 =
            (8 * sT.evalLen ρ L) * ((8 * sT.evalLen ρ L) * (8 * sT.evalLen ρ L)) := by ring_nf
        omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt vsO (dfsQ3 spec))
    (v0Arith2 (.lt vsO (dfsCube sO)) (.lt sO (walkQ spec)) (.lt vsO (dfsQ3 spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
        have := Nat.mul_le_mul (Nat.le_of_lt h2)
          (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt pT (walkQ spec))
    (v0Arith1 (.lt pO (walkQ spec)) (.lt pT (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, pO, dfsShiftP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt vsT (dfsQ3 spec))
    (v0Arith1 (.lt vsO (dfsQ3 spec)) (.lt vsT (dfsQ3 spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, vsO, dfsShiftVS, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  -- Eliminate `dfsUpAt` on `mjrT`
  refine v0WL (Γ := [dfsUpAt spec W_walk mjrT uIn vIn sT pT vsT modeT,
      .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT), dfsScaleStepForm spec sT,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt .zero spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .lt maskT (numConst 512), .lt .zero modeT, .lt modeT (numConst 3),
      .lt sO (walkQ spec), .lt .one sO, .lt pO sO, .lt pO (walkQ spec),
      .lt vsO (dfsCube sO), .lt vsO (dfsQ3 spec),
      .lt pT (walkQ spec), .lt vsT (dfsQ3 spec),
      .le .one s'T, .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
      .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
      .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
      walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T]) ?_ (by v0lhs6; v0m)
  refine v0_dfsUpAt_elim spec W_walk mjrT uIn vIn sT pT vsT modeT 0 ?_
    fun s0 c p0 nm anc _ _ _ _ _ _ => ?_
  · exact v0WR (v0WL (v0_dfsScaleStep_not_guardBad spec sT pT vsT) (by v0m)) v0MemNil
  · refine v0WL (Γ := [dfsUpInnerBody spec W_walk mjrT uIn vIn sT pT vsT modeT
          (.var s0) (.var c) (.var p0) (.var nm) (.var anc),
        .lt (.var s0) (walkQ spec), .lt (.var c) (numConst 8),
        .lt (.var p0) (walkQ spec), .lt (.var nm) (numConst 1024), .lt (.var anc) (dfsQ3 spec),
        multiRunForm (walkJobSpec spec) W_walk,
        .lt .zero spec.aTerm, .lt mj0T (walkM spec),
        .lt rT (numConst 8), .lt mjrT (walkM spec),
        bfvTapDestForm spec mj0T rT mjrT,
        .lt maskT (numConst 512), .lt .zero modeT, .lt modeT (numConst 3),
        .lt sO (walkQ spec), .lt .one sO, .lt pO sO, .lt pO (walkQ spec),
        .lt vsO (dfsCube sO), .lt vsO (dfsQ3 spec),
        .lt pT (walkQ spec), .lt vsT (dfsQ3 spec),
        .le .one s'T, .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
        .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
        .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
        walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T]) ?_ (by v0lhs6; v0m)
    dsimp only [dfsUpInnerBody]
    refine v0AndL _ _ ?_
    refine v0_dfsUpDecomp_elim sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) anc
      fun om _ => ?_
    let s0O := dfsShiftS (.var s0)
    let p0O := dfsShiftP rT (.var p0)
    let ancO := dfsShiftVS maskT (.var anc)
    -- Prove outer `dfsUpDecompForm` at `(s0O, c, p0O, nm, ancO)` via `v0_dfsUpDecomp_intro`
    refine v0Cut1 (.eq sO (.mul s0O (numConst 8)))
      (v0Arith1 (.eq sT (.mul (.var s0) (numConst 8))) (.eq sO (.mul s0O (numConst 8))) rfl rfl
        (fun ρ L h1 => by
          dsimp only [satArithAtomP, sO, s0O, dfsShiftS, NumTerm.evalLen] at h1 ⊢
          simp only [evalLen_numConst] at h1 ⊢; omega)
        (by v0m) (by v0m)) ?_
    refine v0Cut1 (.lt s0O (walkQ spec))
      (v0Arith2 (.eq sO (.mul s0O (numConst 8))) (.lt sO (walkQ spec)) (.lt s0O (walkQ spec))
        rfl rfl rfl
        (fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
          simp only [evalLen_numConst] at h1; omega)
        (by v0m) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.lt p0O s0O)
      (v0Arith2 (.lt (.var p0) (.var s0)) (.lt rT (numConst 8)) (.lt p0O s0O) rfl rfl rfl
        (fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, p0O, s0O, dfsShiftP, dfsShiftS, NumTerm.evalLen] at h1 h2 ⊢
          simp only [evalLen_numConst] at h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.lt p0O (walkQ spec))
      (v0Arith2 (.lt p0O s0O) (.lt s0O (walkQ spec)) (.lt p0O (walkQ spec)) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
        (by v0m) (by v0m)) ?_
    refine v0Cut1 (.eq pO (.add (.mul (.var c) s0O) p0O))
      (v0Arith1 (.eq pT (.add (.mul (.var c) (.var s0)) (.var p0)))
        (.eq pO (.add (.mul (.var c) s0O) p0O)) rfl rfl
        (fun ρ L h1 => by
          dsimp only [satArithAtomP, pO, s0O, p0O, dfsShiftP, dfsShiftS, NumTerm.evalLen] at h1 ⊢
          simp only [evalLen_numConst]; rw [h1]; ring_nf)
        (by v0m) (by v0m)) ?_
    refine v0CutW (.lt ancO (.mul (dfsCube (.var s0)) (numConst 512)))
      (v0_pair_lt (.var anc) maskT (dfsCube (.var s0)) (numConst 512)) (by v0m) ?_
    refine v0Cut1 (.lt ancO (dfsCube s0O))
      (v0Arith1 (.lt ancO (.mul (dfsCube (.var s0)) (numConst 512))) (.lt ancO (dfsCube s0O))
        rfl rfl
        (fun ρ L h1 => by
          dsimp only [satArithAtomP, s0O, dfsShiftS, dfsCube, NumTerm.evalLen] at h1 ⊢
          simp only [evalLen_numConst] at h1 ⊢
          have : (ρ s0 * (ρ s0 * ρ s0)) * 512 =
              (8 * ρ s0) * ((8 * ρ s0) * (8 * ρ s0)) := by ring_nf
          omega)
        (by v0m) (by v0m)) ?_
    refine v0Cut1 (.lt ancO (dfsQ3 spec))
      (v0Arith2 (.lt ancO (dfsCube s0O)) (.lt s0O (walkQ spec)) (.lt ancO (dfsQ3 spec))
        rfl rfl rfl
        (fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
          have := Nat.mul_le_mul (Nat.le_of_lt h2)
            (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
          omega)
        (by v0m) (by v0m) (by v0m)) ?_
    refine v0Cut1 (.eq vsO (.add (.mul (.var om) (dfsCube s0O)) ancO))
      (v0Arith1 (.eq vsT (.add (.mul (.var om) (dfsCube (.var s0))) (.var anc)))
        (.eq vsO (.add (.mul (.var om) (dfsCube s0O)) ancO)) rfl rfl
        (fun ρ L h1 => by
          dsimp only [satArithAtomP, vsO, s0O, ancO, dfsShiftVS, dfsShiftS, dfsCube,
            NumTerm.evalLen] at h1 ⊢
          simp only [evalLen_numConst]
          rw [h1]; ring_nf)
        (by v0m) (by v0m)) ?_
    refine v0CutW (dfsUpDecompForm sO pO vsO modeT s0O (.var c) p0O (.var nm) ancO)
      (v0_dfsUpDecomp_intro sO pO vsO modeT s0O (.var c) p0O (.var nm) ancO (.var om))
      (by v0m) ?_
    -- Helper finishing `dfsStepActive` from outer `dfsUpStepCase`
    have finishUp : ∀ {Γ' : List SigmaB0Form},
        (.lt .one sO ∈ Γ') → (.lt pO sO ∈ Γ') → (.lt vsO (dfsCube sO) ∈ Γ') →
        (.lt sO (walkQ spec) ∈ Γ') → (.lt pO (walkQ spec) ∈ Γ') → (.lt vsO (dfsQ3 spec) ∈ Γ') →
        (.lt .zero modeT ∈ Γ') → (.lt modeT (numConst 3) ∈ Γ') →
        (.lt s0O (walkQ spec) ∈ Γ') → (.lt (.var c) (numConst 8) ∈ Γ') →
        (.lt p0O (walkQ spec) ∈ Γ') → (.lt (.var nm) (numConst 1024) ∈ Γ') →
        (.lt ancO (dfsQ3 spec) ∈ Γ') →
        (dfsUpDecompForm sO pO vsO modeT s0O (.var c) p0O (.var nm) ancO ∈ Γ') →
        V0ExtProof Γ' [dfsUpStepCase spec W_walk mj0T uOut vOut sO pO
          s0O (.var c) p0O (.var nm) ancO] →
        V0ExtProof Γ' [dfsStepActive spec W_walk mj0T uOut vOut] :=
      fun h1sO hpOsO hvsOsO hsOL hpOL hvsOL hmPos hmLt hs0OL hcL hp0OL hnmL hancOL hDec hCase => by
        refine v0Cut1 (dfsUpInnerBody spec W_walk mj0T uOut vOut sO pO vsO modeT
            s0O (.var c) p0O (.var nm) ancO)
          (.andR _ _
            (v0W (.ax (dfsUpDecompForm sO pO vsO modeT s0O (.var c) p0O (.var nm) ancO))
              (v0MemCons hDec v0MemNil) (by v0m))
            hCase) ?_
        refine v0CutW (dfsUpAt spec W_walk mj0T uOut vOut sO pO vsO modeT)
          (v0_dfsUpAt_intro_active spec W_walk mj0T uOut vOut sO pO vsO modeT
            s0O (.var c) p0O (.var nm) ancO)
          (v0MemCons (.tail _ h1sO)
            (v0MemCons (.tail _ hpOsO)
              (v0MemCons (.tail _ hvsOsO)
                (v0MemCons (.tail _ hs0OL)
                  (v0MemCons (.tail _ hcL)
                    (v0MemCons (.tail _ hp0OL)
                      (v0MemCons (.tail _ hnmL)
                        (v0MemCons (.tail _ hancOL)
                          (v0MemCons (.head _) v0MemNil))))))))) ?_
        refine v0Cut1 (dfsStepInnerCase spec W_walk mj0T uOut vOut sO pO vsO modeT)
          (.andR _ _
            (v0WL (v0ArithTrue (.eq uOut (dfsPack spec sO pO vsO modeT)) rfl
              fun _ _ => by simp [satArithAtom, uOut, dfsShiftPack, sO, pO, vsO]) v0MemNil)
            (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
              (v0W (.ax (.lt .zero modeT))
                (v0MemCons (.tail _ (.tail _ hmPos)) v0MemNil) (by v0m))
              (.andR _ _
                (v0W (.ax (.lt .one sO))
                  (v0MemCons (.tail _ (.tail _ h1sO)) v0MemNil) (by v0m))
                (v0W (.ax (dfsUpAt spec W_walk mj0T uOut vOut sO pO vsO modeT))
                  (v0MemCons (.head _) v0MemNil) (by v0m))))))) ?_
        exact v0WL (v0_dfsStepActive_intro spec W_walk mj0T uOut vOut sO pO vsO modeT)
          (v0MemCons (.tail _ (.tail _ (.tail _ hsOL)))
            (v0MemCons (.tail _ (.tail _ (.tail _ hpOL)))
              (v0MemCons (.tail _ (.tail _ (.tail _ hvsOL)))
                (v0MemCons (.tail _ (.tail _ (.tail _ hmLt)))
                  (v0MemCons (.head _) v0MemNil)))))
    -- Case split inner `dfsUpStepCase`
    refine v0WL (Γ := [dfsUpStepCase spec W_walk mjrT uIn vIn sT pT
          (.var s0) (.var c) (.var p0) (.var nm) (.var anc),
        dfsUpDecompForm sO pO vsO modeT s0O (.var c) p0O (.var nm) ancO,
        .lt s0O (walkQ spec), .lt (.var c) (numConst 8),
        .lt p0O (walkQ spec), .lt (.var nm) (numConst 1024), .lt ancO (dfsQ3 spec),
        .lt (.var s0) (walkQ spec), .lt (.var p0) (.var s0),
        .lt (.var anc) (dfsCube (.var s0)),
        .lt (.var p0) (walkQ spec), .lt (.var anc) (dfsQ3 spec),
        .eq sT (.mul (.var s0) (numConst 8)),
        .eq pT (.add (.mul (.var c) (.var s0)) (.var p0)),
        .lt .one sO, .lt pO sO, .lt vsO (dfsCube sO),
        .lt sO (walkQ spec), .lt pO (walkQ spec), .lt vsO (dfsQ3 spec),
        .lt .zero modeT, .lt modeT (numConst 3),
        .lt pT (walkQ spec), .lt vsT (dfsQ3 spec),
        .le .one s'T, .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
        .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
        multiRunForm (walkJobSpec spec) W_walk,
        .lt .zero spec.aTerm, .lt mj0T (walkM spec),
        .lt rT (numConst 8), .lt mjrT (walkM spec),
        bfvTapDestForm spec mj0T rT mjrT,
        .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
        walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T]) ?_
      (by v0lhs6; v0lhs6; v0m)
    dsimp only [dfsUpStepCase]
    refine .orL _ _ (v0AndL _ _ (v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))))
      (v0AndL _ _ (v0SwapL _ _ ?_))
    · -- `c < 6 ∧ nm < 512`
      refine v0Cut1 (.lt (.add pT (.var s0)) sT)
        (v0Arith4 (.lt (.var c) (numConst 6)) (.lt (.var p0) (.var s0))
          (.eq pT (.add (.mul (.var c) (.var s0)) (.var p0)))
          (.eq sT (.mul (.var s0) (numConst 8)))
          (.lt (.add pT (.var s0)) sT) rfl rfl rfl rfl rfl
          (fun ρ L h1 h2 h3 h4 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
            simp only [evalLen_numConst] at h1 h4
            have hc5 : ρ c ≤ 5 := by omega
            have hcs : ρ c * ρ s0 ≤ 5 * ρ s0 := Nat.mul_le_mul_right _ hc5
            omega)
          (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt (.add pT (.var s0)) (walkQ spec))
        (v0Arith2 (.lt (.add pT (.var s0)) sT) (.lt sO (walkQ spec))
          (.lt (.add pT (.var s0)) (walkQ spec)) rfl rfl rfl
          (fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, sO, dfsShiftS, NumTerm.evalLen] at h1 h2 ⊢
            simp only [evalLen_numConst] at h2; omega)
          (by v0m) (by v0m) (by v0m)) ?_
      refine v0CutW (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc))
          (.mul (numConst 512) (dfsCube (.var s0))))
        (v0_pair_lt (.var nm) (.var anc) (numConst 512) (dfsCube (.var s0))) (by v0m) ?_
      refine v0Cut1 (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) (dfsQ3 spec))
        (v0Arith3 (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc))
            (.mul (numConst 512) (dfsCube (.var s0))))
          (.eq sT (.mul (.var s0) (numConst 8))) (.lt sO (walkQ spec))
          (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) (dfsQ3 spec))
          rfl rfl rfl rfl
          (fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, sO, dfsShiftS, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 h3 ⊢
            simp only [evalLen_numConst] at h1 h2 h3
            have hEq : 512 * (ρ s0 * (ρ s0 * ρ s0)) =
                (ρ s0 * 8) * ((ρ s0 * 8) * (ρ s0 * 8)) := by ring_nf
            rw [← h2] at hEq
            have hst : sT.evalLen ρ L < (walkQ spec).evalLen ρ L := by omega
            have hLe := Nat.mul_le_mul (Nat.le_of_lt hst)
              (Nat.mul_le_mul (Nat.le_of_lt hst) (Nat.le_of_lt hst))
            omega)
          (by v0m) (by v0m) (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt .zero (numConst 3))
        (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      refine v0CutW (.and (.eq s'T sT) (.and (.eq p'T (.add pT (.var s0)))
          (.and (.eq vs'T (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)))
                (.eq mode'T .zero))))
        (v0_dfsPack_inj spec s'T p'T vs'T mode'T
          sT (.add pT (.var s0)) (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) .zero)
        (by v0m) ?_
      refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
      -- Put `.lt (.var nm) (numConst 1024)` at head so it precedes `.lt (.var nm) (numConst 512)`!
      refine v0Cut1 (.lt (.var nm) (numConst 1024))
        (v0Arith1 (.lt (.var nm) (numConst 512)) (.lt (.var nm) (numConst 1024)) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP] at h1 ⊢
            simp only [evalLen_numConst] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
      exact finishUp
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (by v0m) (by v0m) (by v0m) (.head _) (by v0m) (by v0m)
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (.lt (.var c) (numConst 6))) (by v0m) (by v0m))
          (.orR₁ _ _ (.andR _ _
            (v0W (.ax (.lt (.var nm) (numConst 512)))
              (v0MemCons (.tail _ (by v0m)) v0MemNil) (by v0m))
            (v0Arith4 (.eq s'T sT) (.eq p'T (.add pT (.var s0)))
              (.eq vs'T (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)))
              (.eq mode'T .zero)
              (.eq vOut (dfsPack spec sO (.add pO s0O)
                (.add (.mul (.var nm) (dfsCube s0O)) ancO) .zero))
              rfl rfl rfl rfl rfl
              (fun ρ L h1 h2 h3 h4 => by
                dsimp only [satArithAtomP, vOut, dfsShiftPack, dfsPack, sO, pO, s0O, ancO,
                  dfsShiftS, dfsShiftP, dfsShiftVS, dfsCube, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
                simp only [evalLen_numConst]
                rw [h1, h2, h3, h4]; ring_nf)
              (by v0m) (by v0m) (by v0m) (by v0m) (by v0m))))))
    · -- `c < 6 ∧ 512 ≤ nm`
      refine v0CutW (.and (.eq s'T sT) (.and (.eq p'T pT)
          (.and (.eq vs'T vsT) (.eq mode'T modeT))))
        (v0_dfsPack_inj spec s'T p'T vs'T mode'T sT pT vsT modeT) (by v0m) ?_
      refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
      exact finishUp
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (.lt (.var c) (numConst 6))) (by v0m) (by v0m))
          (.orR₂ _ _ (.andR _ _
            (v0W (.ax (.le (numConst 512) (.var nm))) (by v0m) (by v0m))
            (v0Arith4 (.eq s'T sT) (.eq p'T pT) (.eq vs'T vsT) (.eq mode'T modeT)
              (.eq vOut uOut) rfl rfl rfl rfl rfl
              (fun _ _ h1 h2 h3 h4 => by
                dsimp only [satArithAtomP, vOut, uOut, dfsShiftPack, dfsPack,
                  dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
                rw [h1, h2, h3, h4])
              (by v0m) (by v0m) (by v0m) (by v0m) (by v0m))))))
    · -- `6 ≤ c`: delegate to `v0_lockstep_up_pop`!
      refine v0Cut1 (.lt p0O s0O)
        (v0Arith2 (.lt (.var p0) (.var s0)) (.lt rT (numConst 8)) (.lt p0O s0O) rfl rfl rfl
          (fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, p0O, s0O, dfsShiftP, dfsShiftS, NumTerm.evalLen] at h1 h2 ⊢
            simp only [evalLen_numConst] at h2 ⊢; omega)
          (by v0m) (by v0m) (by v0m)) ?_
      refine v0CutW (dfsUpStepCase spec W_walk mj0T uOut vOut sO pO
            s0O (.var c) p0O (.var nm) ancO)
        (v0_lockstep_up_pop spec W_walk mj0T rT mjrT maskT sT pT vsT modeT
          s'T p'T vs'T mode'T d'T mjCur'T s0 c p0 nm anc)
        (by v0lhs6; v0m) ?_
      exact finishUp
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (v0W (.ax (dfsUpStepCase spec W_walk mj0T uOut vOut sO pO s0O (.var c) p0O (.var nm) ancO))
          (v0MemCons (.head _) v0MemNil) (by v0m))

private def v0_dfsStepGoodCore_unpack {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT τT sT pT vsT modeT dT mjCurT : NumTerm)
    (k : V0ExtProof (.le .one sT :: .lt pT sT :: .lt vsT (dfsCube sT) ::
      .mem ((dfsJobSpec spec W_walk).cellIdx mjT τT (dfsPack spec sT pT vsT modeT)) W_dfs ::
      dfsScaleStepForm spec sT ::
      .le (.mul sT (dfsCube effMT)) (.mul (numConst 8) (dfsCube spec.aTerm)) ::
      .imp (.lt τT TT) (.or (.eq modeT .zero) (.lt .one sT)) ::
      .le (.add dT effMT) (bfvTwoA spec) ::
      walkHaltsForm spec W_walk mjT (.add sT pT) dT mjCurT :: Γ) Δ) :
    V0ExtProof (dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT
      sT pT vsT modeT dT mjCurT :: Γ) Δ := by
  dsimp only [dfsStepGoodCore]
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
      (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))))))))
  refine v0WL (Γ := .and (.le .one sT) (.and (.lt pT sT) (.lt vsT (dfsCube sT))) ::
      .mem ((dfsJobSpec spec W_walk).cellIdx mjT τT (dfsPack spec sT pT vsT modeT)) W_dfs ::
      dfsScaleStepForm spec sT ::
      .le (.mul sT (dfsCube effMT)) (.mul (numConst 8) (dfsCube spec.aTerm)) ::
      .imp (.lt τT TT) (.or (.eq modeT .zero) (.lt .one sT)) ::
      .le (.add dT effMT) (bfvTwoA spec) ::
      walkHaltsForm spec W_walk mjT (.add sT pT) dT mjCurT :: Γ)
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0WL k
      (v0MemCons (.tail _ (.tail _ (.head _)))
        (v0MemCons (.head _)
          (v0MemCons (.tail _ (.head _))
            fun _ hx => .tail _ (.tail _ (.tail _ hx)))))))))
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
            (v0MemCons (.tail _ (.tail _ (.head _)))
              (v0MemCons (.head _)
                (v0MemCons (.tail _ (.head _))
                  fun _ hx => .tail _ (.tail _ (.tail _ (.tail _
                    (.tail _ (.tail _ (.tail _ hx)))))))))))))

/-- Single-step lockstep simulation (`τ -> τ + 1` for `τ < TInT`): transfers `W_dfs[mj0T, tOutT, uOut]`
to `W_dfs[mj0T, tOutT + 1, vOut]` from inner `dfsStepGoodCore` at `τ` and `τ + 1`. -/
def v0_dfs_lockstep_step (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mj0T m0T rT mjrT effMrT maskT TInT τT tOutT
     sT pT vsT modeT dT mjCurT s'T p'T vs'T mode'T d'T mjCur'T : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT,
      .lt maskT (numConst 512),
      .lt τT TInT, .lt τT (dfsS spec), .lt tOutT (dfsS spec),
      .lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      .lt dT (walkS spec), .lt mjCurT (walkM spec),
      .lt s'T (walkQ spec), .lt p'T (walkQ spec),
      .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
      .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
      dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT τT sT pT vsT modeT dT mjCurT,
      dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.add τT .one)
        s'T p'T vs'T mode'T d'T mjCur'T,
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T tOutT
        (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add tOutT .one)
        (dfsShiftPack spec rT maskT s'T p'T vs'T mode'T)) W_dfs] := by
  let uIn := dfsPack spec sT pT vsT modeT
  let vIn := dfsPack spec s'T p'T vs'T mode'T
  let uOut := dfsShiftPack spec rT maskT sT pT vsT modeT
  let vOut := dfsShiftPack spec rT maskT s'T p'T vs'T mode'T
  -- Move `multiRunForm (dfsJobSpec ...)` FIRST, then unpack both `dfsStepGoodCore`s without
  -- ever looking up `multiRunForm (dfsJobSpec ...)` past `multiRunForm (walkJobSpec ...)`!
  refine v0WL (Γ := [dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT τT
        sT pT vsT modeT dT mjCurT,
      dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.add τT .one)
        s'T p'T vs'T mode'T d'T mjCur'T,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT, .lt maskT (numConst 512),
      .lt τT TInT, .lt τT (dfsS spec), .lt tOutT (dfsS spec),
      .lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      .lt dT (walkS spec), .lt mjCurT (walkM spec),
      .lt s'T (walkQ spec), .lt p'T (walkQ spec),
      .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
      .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T tOutT uOut) W_dfs,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      multiRunForm (walkJobSpec spec) W_walk]) ?_
    (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (.tail _ (.head _)) (v0MemCons (.head _) v0MemNil))))))))))))))))))))))))))))
  refine v0_dfsStepGoodCore_unpack spec W_walk W_dfs mjrT effMrT TInT τT sT pT vsT modeT dT mjCurT ?_
  refine v0WL (Γ := [dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.add τT .one)
        s'T p'T vs'T mode'T d'T mjCur'T,
      .imp (.lt τT TInT) (.or (.eq modeT .zero) (.lt .one sT)),
      .le .one sT, .lt pT sT, .lt vsT (dfsCube sT),
      .mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT uIn) W_dfs,
      dfsScaleStepForm spec sT,
      .le (.mul sT (dfsCube effMrT)) (.mul (numConst 8) (dfsCube spec.aTerm)),
      walkHaltsForm spec W_walk mjrT (.add sT pT) dT mjCurT,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT, .lt maskT (numConst 512),
      .lt τT TInT, .lt τT (dfsS spec), .lt tOutT (dfsS spec),
      .lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      .lt dT (walkS spec), .lt mjCurT (walkM spec),
      .lt s'T (walkQ spec), .lt p'T (walkQ spec),
      .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
      .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T tOutT uOut) W_dfs,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      multiRunForm (walkJobSpec spec) W_walk]) ?_
    (by
      refine v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.head _)))))))))) ?_
      v0lhs6; v0lhs6; v0lhs6; v0lhs6; v0lhs6; v0lhs6
      v0step6; v0step6; v0step6; v0step6; v0step6; v0step6)
  refine v0_dfsStepGoodCore_unpack spec W_walk W_dfs mjrT effMrT TInT (.add τT .one)
    s'T p'T vs'T mode'T d'T mjCur'T ?_
  -- Deduce `0 < a`, `sT ≤ a^3`, `s'T ≤ a^3`, `uIn < V_dfs`, `vIn < V_dfs`, `uOut < V_dfs`, `vOut < V_dfs`
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt m0T spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le sT (dfsCube spec.aTerm))
    (v0Arith3 (.lt .zero m0T) (.le (.add m0T m0T) effMrT)
      (.le (.mul sT (dfsCube effMrT)) (.mul (numConst 8) (dfsCube spec.aTerm)))
      (.le sT (dfsCube spec.aTerm)) rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 h3 ⊢
        simp only [evalLen_numConst] at h3
        have h2e : 2 ≤ effMrT.evalLen ρ L := by omega
        have h8 : 8 ≤ effMrT.evalLen ρ L * (effMrT.evalLen ρ L * effMrT.evalLen ρ L) :=
          Nat.mul_le_mul h2e (Nat.mul_le_mul h2e h2e)
        have hs8 := Nat.mul_le_mul_left (sT.evalLen ρ L) h8
        omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le s'T (dfsCube spec.aTerm))
    (v0Arith3 (.lt .zero m0T) (.le (.add m0T m0T) effMrT)
      (.le (.mul s'T (dfsCube effMrT)) (.mul (numConst 8) (dfsCube spec.aTerm)))
      (.le s'T (dfsCube spec.aTerm)) rfl rfl rfl rfl
      (fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 h3 ⊢
        simp only [evalLen_numConst] at h3
        have h2e : 2 ≤ effMrT.evalLen ρ L := by omega
        have h8 : 8 ≤ effMrT.evalLen ρ L * (effMrT.evalLen ρ L * effMrT.evalLen ρ L) :=
          Nat.mul_le_mul h2e (Nat.mul_le_mul h2e h2e)
        have hs8 := Nat.mul_le_mul_left (s'T.evalLen ρ L) h8
        omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.lt uIn (dfsV spec)) (v0_dfsPack_lt spec sT pT vsT modeT) (by v0m) ?_
  refine v0CutW (.lt vIn (dfsV spec)) (v0_dfsPack_lt spec s'T p'T vs'T mode'T) (by v0m) ?_
  refine v0CutW (.lt uOut (dfsV spec)) (v0_dfsShiftPack_lt spec rT maskT sT pT vsT modeT) (by v0m) ?_
  refine v0CutW (.lt vOut (dfsV spec)) (v0_dfsShiftPack_lt spec rT maskT s'T p'T vs'T mode'T) (by v0m) ?_
  -- Extract `dfsStepActive spec W_walk mjrT uIn vIn` via `v0_dfs_step_inv` (`dfsJobSpec` precedes `walkJobSpec`!)
  refine v0CutW (dfsStepActive spec W_walk mjrT uIn vIn)
    (v0_dfs_step_inv spec W_walk W_dfs mjrT τT uIn vIn) (by v0m) ?_
  -- Extract `modeT = 0 ∨ 1 < sT` via `v0CutW` (`v0ImpL` on 2-element context!)
  refine v0CutW (.or (.eq modeT .zero) (.lt .one sT))
    (v0ImpL (Γ := [.lt τT TInT]) (.lt τT TInT) (.or (.eq modeT .zero) (.lt .one sT))
      (v0W (.ax (.lt τT TInT)) (by v0m) (by v0m))
      (v0W (.ax (.or (.eq modeT .zero) (.lt .one sT))) (by v0m) (by v0m)))
    (by v0m) ?_
  refine v0SwapL _ _ ?_
  -- Eliminate `dfsStepActive spec W_walk mjrT uIn vIn` and equate `(s1, p1, vs1, m1) = (sT, pT, vsT, modeT)`
  refine v0_dfsStepActive_elim spec W_walk mjrT uIn vIn 0 fun s1 p1 vs1 m1 _ _ _ _ _ => ?_
  refine v0WL (Γ := dfsStepInnerCase spec W_walk mjrT uIn vIn (.var s1) (.var p1) (.var vs1) (.var m1) ::
      .lt (.var s1) (walkQ spec) :: .lt (.var p1) (walkQ spec) ::
      .lt (.var vs1) (dfsQ3 spec) :: .lt (.var m1) (numConst 3) :: _) ?_
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (v0MemCons (.head _)
        (v0MemCons (.tail _ (.head _))
          (v0MemCons (.tail _ (.tail _ (.head _)))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
              fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx)))))))))
  dsimp only [dfsStepInnerCase]
  refine v0AndL _ _ ?_
  refine v0CutW (.and (.eq sT (.var s1)) (.and (.eq pT (.var p1))
      (.and (.eq vsT (.var vs1)) (.eq modeT (.var m1)))))
    (v0_dfsPack_inj spec sT pT vsT modeT (.var s1) (.var p1) (.var vs1) (.var m1)) (by v0m) ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
  let A4 : List SigmaB0Form :=
    [.eq sT (.var s1), .eq pT (.var p1), .eq vsT (.var vs1), .eq modeT (.var m1)]
  have hA4 : ∀ γ ∈ A4, γ.isArithAtom = true := fun γ hγ => by
    simp only [A4, List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl | rfl | rfl <;> rfl
  let cIn (st pt vst mdt : NumTerm) : SigmaB0Form :=
    .or (.and (.eq mdt .zero) (dfsDownAt spec W_walk mjrT uIn vIn st pt vst))
      (.or (.and (.lt .zero mdt)
            (.and (.lt .one st) (dfsUpAt spec W_walk mjrT uIn vIn st pt vst mdt)))
           (.and (.lt .zero mdt) (.and (.le st .one) (.eq vIn uIn))))
  have hRewIn : V0ExtProof (A4 ++ [cIn (.var s1) (.var p1) (.var vs1) (.var m1)])
      [cIn sT pT vsT modeT] := by
    have hSh : SameArithShapeEnv A4 NumTerm.var NumTerm.var
        (cIn (.var s1) (.var p1) (.var vs1) (.var m1)) (cIn sT pT vsT modeT) :=
      (sameArithShapeEnv_dfsStepInnerCase (u₁ := uIn) (u₂ := uIn) spec W_walk
        (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.head _))))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.tail _ (.head _)))))).symm)).2
    exact (v0ShapeEqCond A4 hA4 _ _ hSh).1
  refine v0CutW (cIn sT pT vsT modeT) hRewIn (by v0m) ?_
  -- Now move `multiRunForm (walkJobSpec ...)` (very last element) to head ONLY for `hOuterAct`
  -- without keeping `multiRunForm (dfsJobSpec ...)` in `hOuterAct`'s context!
  have hOuterAct : V0ExtProof
      [cIn sT pT vsT modeT,
       .or (.eq modeT .zero) (.lt .one sT),
       multiRunForm (walkJobSpec spec) W_walk,
       .lt .zero spec.aTerm, .lt mj0T (walkM spec),
       .lt rT (numConst 8), .lt mjrT (walkM spec),
       bfvTapDestForm spec mj0T rT mjrT, .lt maskT (numConst 512),
       .le .one sT, .le sT (dfsCube spec.aTerm), .lt pT sT, .lt vsT (dfsCube sT),
       .lt modeT (numConst 3), dfsScaleStepForm spec sT,
       .lt dT (walkS spec), .lt mjCurT (walkM spec),
       walkHaltsForm spec W_walk mjrT (.add sT pT) dT mjCurT,
       .le .one s'T, .le s'T (dfsCube spec.aTerm), .lt p'T (walkQ spec),
       .lt vs'T (dfsQ3 spec), .lt mode'T (numConst 3),
       .lt d'T (walkS spec), .lt mjCur'T (walkM spec),
       walkHaltsForm spec W_walk mjrT (.add s'T p'T) d'T mjCur'T]
      [dfsStepActive spec W_walk mj0T uOut vOut] := by
    dsimp only [cIn]
    refine .orL _ _ (v0AndL _ _ ?_)
      (.orL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
                (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    · let Am : List SigmaB0Form := [.eq modeT .zero]
      have hAm : ∀ γ ∈ Am, γ.isArithAtom = true := fun γ hγ => by
        rcases List.mem_singleton.mp hγ with rfl; rfl
      have hDown0 : V0ExtProof (Am ++ [dfsDownAt spec W_walk mjrT uIn vIn sT pT vsT])
          [dfsDownAt spec W_walk mjrT (dfsPack spec sT pT vsT .zero) vIn sT pT vsT] :=
        (v0ShapeEqCond Am hAm _ _
          (sameArithShapeEnv_dfsDownAt spec W_walk
            (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L hsat => by
              have hm : modeT.evalLen ρ L = 0 := of_decide_eq_true (hsat _ (.head _))
              dsimp only [uIn, dfsPack, evalSub, NumTerm.evalLen]; rw [hm])
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
      refine v0CutW (dfsDownAt spec W_walk mjrT (dfsPack spec sT pT vsT .zero) vIn sT pT vsT)
        hDown0 (by v0m) ?_
      refine v0CutW (dfsStepActive spec W_walk mj0T
            (dfsShiftPack spec rT maskT sT pT vsT .zero) vOut)
        (v0_lockstep_down spec W_walk mj0T rT mjrT maskT sT pT vsT
          s'T p'T vs'T mode'T dT mjCurT) (by v0lhs6; v0m) ?_
      have hOut0 : V0ExtProof
          (Am ++ [dfsStepActive spec W_walk mj0T
            (dfsShiftPack spec rT maskT sT pT vsT .zero) vOut])
          [dfsStepActive spec W_walk mj0T uOut vOut] :=
        (v0ShapeEqCond Am hAm _ _
          (sameArithShapeEnv_dfsStepActive spec W_walk
            (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L hsat => by
              have hm : modeT.evalLen ρ L = 0 := of_decide_eq_true (hsat _ (.head _))
              dsimp only [uOut, dfsShiftPack, dfsPack, evalSub, NumTerm.evalLen]; rw [hm])
            (fun _ _ _ => rfl))).1
      exact v0WL hOut0 (by v0m)
    · exact v0WL (v0_lockstep_up spec W_walk mj0T rT mjrT maskT sT pT vsT modeT
        s'T p'T vs'T mode'T d'T mjCur'T) (by v0lhs6; v0m)
    · refine v0WL (Γ := [.or (.eq modeT .zero) (.lt .one sT), .lt .zero modeT, .le sT .one]) ?_
        (by v0m)
      refine .orL _ _ ?_ ?_
      · exact v0ArithBot2 (.eq modeT .zero) (.lt .zero modeT) rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
          (by v0m) (by v0m)
      · exact v0ArithBot2 (.lt .one sT) (.le sT .one) rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
          (by v0m) (by v0m)
  -- For `hOuterAct`'s 3rd hypothesis (`multiRunForm (walkJobSpec ...)`), note it sits at the very
  -- tail of our 55-element context; skip `multiRunForm (dfsJobSpec ...)` cleanly!
  have hWalkMem : ∀ {l : List SigmaB0Form},
      multiRunForm (walkJobSpec spec) W_walk ∈
        multiRunForm (dfsJobSpec spec W_walk) W_dfs ::
        multiRunForm (walkJobSpec spec) W_walk :: l := .tail _ (.head _)
  refine v0CutW (dfsStepActive spec W_walk mj0T uOut vOut) hOuterAct
    (by
      refine v0MemCons (.head _) (v0MemCons (by v0m) (v0MemCons ?_ ?_))
      · repeat (first | exact hWalkMem | refine v0InTail ?_)
      · v0lhs6; v0lhs6; v0lhs6; v0lhs6
        all_goals repeat (first | exact v0InHead | refine v0InTail ?_)) ?_
  exact v0WL (v0_dfs_step_fwd spec W_walk W_dfs mj0T tOutT uOut vOut)
    (by
      v0lhs6; v0lhs6
      all_goals repeat (first | exact v0InHead | refine v0InTail ?_))

private theorem evalSub_add_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) :
    evalSub s ρ L (.add a b) = evalSub s ρ L a + evalSub s ρ L b := rfl

private theorem evalSub_mul_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) :
    evalSub s ρ L (.mul a b) = evalSub s ρ L a * evalSub s ρ L b := rfl

private theorem evalSub_dfsPack_eq {sub₁ sub₂ : Nat → NumTerm} (spec : BFVSpec) {ρ L : Nat → Nat}
    {s₁ p₁ vs₁ md₁ s₂ p₂ vs₂ md₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hs : evalSub sub₁ ρ L s₁ = evalSub sub₂ ρ L s₂)
    (hp : evalSub sub₁ ρ L p₁ = evalSub sub₂ ρ L p₂)
    (hvs : evalSub sub₁ ρ L vs₁ = evalSub sub₂ ρ L vs₂)
    (hmd : evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂) :
    evalSub sub₁ ρ L (dfsPack spec s₁ p₁ vs₁ md₁) =
      evalSub sub₂ ρ L (dfsPack spec s₂ p₂ vs₂ md₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hQ : evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega)
  have hQ3 : evalSub sub₁ ρ L (dfsQ3 spec) = evalSub sub₂ ρ L (dfsQ3 spec) :=
    evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega)
  have hC3 : evalSub sub₁ ρ L (numConst 3) = evalSub sub₂ ρ L (numConst 3) :=
    evalSub_congr_maxVar sub₁ sub₂ ρ L (numConst 3) fun y hy => by
      rw [maxVar_numConst] at hy; exact hSpec y (by omega)
  dsimp only [dfsPack]
  simp only [evalSub_add_eq, evalSub_mul_eq, hs, hp, hvs, hmd, hQ, hQ3, hC3]

private theorem evalSub_dfsShiftPack_eq {sub₁ sub₂ : Nat → NumTerm} (spec : BFVSpec)
    {ρ L : Nat → Nat} {r₁ m₁ s₁ p₁ vs₁ md₁ r₂ m₂ s₂ p₂ vs₂ md₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hr : evalSub sub₁ ρ L r₁ = evalSub sub₂ ρ L r₂)
    (hm : evalSub sub₁ ρ L m₁ = evalSub sub₂ ρ L m₂)
    (hs : evalSub sub₁ ρ L s₁ = evalSub sub₂ ρ L s₂)
    (hp : evalSub sub₁ ρ L p₁ = evalSub sub₂ ρ L p₂)
    (hvs : evalSub sub₁ ρ L vs₁ = evalSub sub₂ ρ L vs₂)
    (hmd : evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂) :
    evalSub sub₁ ρ L (dfsShiftPack spec r₁ m₁ s₁ p₁ vs₁ md₁) =
      evalSub sub₂ ρ L (dfsShiftPack spec r₂ m₂ s₂ p₂ vs₂ md₂) := by
  have hC8 : evalSub sub₁ ρ L (numConst 8) = evalSub sub₂ ρ L (numConst 8) :=
    evalSub_congr_maxVar sub₁ sub₂ ρ L (numConst 8) fun y hy => by
      rw [maxVar_numConst] at hy; exact hSpec y (by omega)
  have hC5 : evalSub sub₁ ρ L (numConst 512) = evalSub sub₂ ρ L (numConst 512) :=
    evalSub_congr_maxVar sub₁ sub₂ ρ L (numConst 512) fun y hy => by
      rw [maxVar_numConst] at hy; exact hSpec y (by omega)
  exact evalSub_dfsPack_eq spec hSpec
    (by dsimp only [dfsShiftS]; simp only [evalSub_mul_eq, hC8, hs])
    (by dsimp only [dfsShiftP]; simp only [evalSub_add_eq, evalSub_mul_eq, hp, hC8, hr])
    (by dsimp only [dfsShiftVS]; simp only [evalSub_add_eq, evalSub_mul_eq, hvs, hC5, hm])
    hmd

private theorem evalSub_dfsCell_eq {sub₁ sub₂ : Nat → NumTerm} (spec : BFVSpec) (W_walk : Nat)
    {ρ L : Nat → Nat} {k₁ t₁ u₁ k₂ t₂ u₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (ht : evalSub sub₁ ρ L t₁ = evalSub sub₂ ρ L t₂)
    (hu : evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂) :
    evalSub sub₁ ρ L ((dfsJobSpec spec W_walk).cellIdx k₁ t₁ u₁) =
      evalSub sub₂ ρ L ((dfsJobSpec spec W_walk).cellIdx k₂ t₂ u₂) := by
  have hDT := dfsTerms_maxVar_le spec
  have hSD : evalSub sub₁ ρ L (dfsS spec) = evalSub sub₂ ρ L (dfsS spec) :=
    evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsS spec) fun y hy => hSpec y (by omega)
  have hVD : evalSub sub₁ ρ L (dfsV spec) = evalSub sub₂ ρ L (dfsV spec) :=
    evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsV spec) fun y hy => hSpec y (by omega)
  have hOne : evalSub sub₁ ρ L .one = evalSub sub₂ ρ L .one := rfl
  change evalSub sub₁ ρ L (.add (.mul (.add (.mul k₁ (.add (dfsS spec) .one)) t₁) (dfsV spec)) u₁) =
    evalSub sub₂ ρ L (.add (.mul (.add (.mul k₂ (.add (dfsS spec) .one)) t₂) (dfsV spec)) u₂)
  simp only [evalSub_add_eq, evalSub_mul_eq, hk, ht, hu, hSD, hVD, hOne]

/-- Shared variable-index floor for `dfsLockedAt` excluding `τT`. -/
def dfsLockedPreBase (spec : BFVSpec) (mjrT mj0T rT maskT t0T : NumTerm) : Nat :=
  max (bfvBMax spec)
    (max mjrT.maxVar (max mj0T.maxVar (max rT.maxVar (max maskT.maxVar t0T.maxVar))))

private def dfsLockedBase (spec : BFVSpec) (mjrT mj0T rT maskT t0T τT : NumTerm) : Nat :=
  max (dfsLockedPreBase spec mjrT mj0T rT maskT t0T) τT.maxVar

/-- Lockstep state-pair witness `dfsLockedAt` at inner step `τT` and outer step `t0T + τT`. -/
def dfsLockedAt (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjrT mj0T rT maskT t0T τT : NumTerm) : SigmaB0Form :=
  let b0 := dfsLockedBase spec mjrT mj0T rT maskT t0T τT
  dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
    dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
      .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec s p vs mode)) W_dfs)
           (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
             (dfsShiftPack spec rT maskT s p vs mode)) W_dfs)

/-- Congruence of `dfsLockedAt` across equal inner step terms `τ₁` and `τ₂`. -/
theorem sameArithShapeEnv_dfsLockedAt {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk W_dfs : Nat)
    {mjrT mj0T rT maskT t0T τ₁ τ₂ : NumTerm}
    (hBase : ∀ y ≤ dfsLockedPreBase spec mjrT mj0T rT maskT t0T,
      ∀ ρ L, satArithList C ρ L → (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hτ : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L τ₁ = evalSub sub₂ ρ L τ₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T τ₁)
      (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T τ₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  let B0 := dfsLockedPreBase spec mjrT mj0T rT maskT t0T
  let bL1 := dfsLockedBase spec mjrT mj0T rT maskT t0T τ₁
  let bL2 := dfsLockedBase spec mjrT mj0T rT maskT t0T τ₂
  have hb0 : bfvBMax spec ≤ B0 ∧ mjrT.maxVar ≤ B0 ∧ mj0T.maxVar ≤ B0 ∧
      rT.maxVar ≤ B0 ∧ maskT.maxVar ≤ B0 ∧ t0T.maxVar ≤ B0 := by
    dsimp only [B0, dfsLockedPreBase]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hbL1 : B0 ≤ bL1 ∧ τ₁.maxVar ≤ bL1 := by
    dsimp only [bL1, dfsLockedBase]; exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have hbL2 : B0 ≤ bL2 ∧ τ₂.maxVar ≤ bL2 := by
    dsimp only [bL2, dfsLockedBase]; exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  dsimp only [dfsLockedAt]
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
      hBase y (by omega) ρ L hC)
    (fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
      hBase y (by omega) ρ L hC)
    fun {sa₁ sa₂ s₁ p₁ s₂ p₂} hsa1 hsa2 hs hp => ?_
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sa₁ sub₁ ρ L (dfsQ3 spec) fun z hz => by rw [hsa1 z (by omega)],
          evalSub_congr_maxVar sa₂ sub₂ ρ L (dfsQ3 spec) fun z hz => by rw [hsa2 z (by omega)]]
      exact evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hBase y (by omega) ρ L hC)
    (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
    fun {sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsb1 hsb2 hvs hmd => ?_
  have hSpecB : ∀ ρ L, satArithList C ρ L →
      ∀ y ≤ bfvBMax spec, (sb₁ y).evalLen ρ L = (sb₂ y).evalLen ρ L := fun ρ L hC y hy => by
    rw [hsb1 y (by omega), hsa1 y (by omega), hsb2 y (by omega), hsa2 y (by omega)]
    exact hBase y (by omega) ρ L hC
  have rBase (t : NumTerm) (ht : t.maxVar ≤ B0) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
      evalSub sb₁ ρ L t = evalSub sb₂ ρ L t := by
    rw [evalSub_congr_maxVar sb₁ sub₁ ρ L t fun z hz => by
          rw [hsb1 z (by omega), hsa1 z (by omega)],
        evalSub_congr_maxVar sb₂ sub₂ ρ L t fun z hz => by
          rw [hsb2 z (by omega), hsa2 z (by omega)]]
    exact evalSub_congr_maxVar sub₁ sub₂ ρ L t fun y hy => hBase y (Nat.le_trans hy ht) ρ L hC
  have hτB : ∀ ρ L, satArithList C ρ L → evalSub sb₁ ρ L τ₁ = evalSub sb₂ ρ L τ₂ := fun ρ L hC => by
    rw [evalSub_congr_maxVar sb₁ sub₁ ρ L τ₁ fun z hz => by
          rw [hsb1 z (by omega), hsa1 z (by omega)],
        evalSub_congr_maxVar sb₂ sub₂ ρ L τ₂ fun z hz => by
          rw [hsb2 z (by omega), hsa2 z (by omega)]]
    exact hτ ρ L hC
  have hsB : ∀ ρ L, satArithList C ρ L → evalSub sb₁ ρ L s₁ = evalSub sb₂ ρ L s₂ := fun ρ L hC => by
    rw [evalSub_congr_maxVar sb₁ sa₁ ρ L s₁ fun z hz => by rw [hsb1 z (by omega)],
        evalSub_congr_maxVar sb₂ sa₂ ρ L s₂ fun z hz => by rw [hsb2 z (by omega)]]
    exact hs ρ L hC
  have hpB : ∀ ρ L, satArithList C ρ L → evalSub sb₁ ρ L p₁ = evalSub sb₂ ρ L p₂ := fun ρ L hC => by
    rw [evalSub_congr_maxVar sb₁ sa₁ ρ L p₁ fun z hz => by rw [hsb1 z (by omega)],
        evalSub_congr_maxVar sb₂ sa₂ ρ L p₂ fun z hz => by rw [hsb2 z (by omega)]]
    exact hp ρ L hC
  exact ⟨⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk (hSpecB ρ L hC)
      (rBase mjrT hb0.2.1 ρ L hC) (hτB ρ L hC)
      (evalSub_dfsPack_eq spec (hSpecB ρ L hC)
        (hsB ρ L hC) (hpB ρ L hC) (hvs ρ L hC) (hmd ρ L hC))⟩,
    ⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk (hSpecB ρ L hC)
      (rBase mj0T hb0.2.2.1 ρ L hC)
      (by simp only [evalSub_add_eq, rBase t0T hb0.2.2.2.2.2 ρ L hC, hτB ρ L hC])
      (evalSub_dfsShiftPack_eq spec (hSpecB ρ L hC)
        (rBase rT hb0.2.2.2.1 ρ L hC) (rBase maskT hb0.2.2.2.2.1 ρ L hC)
        (hsB ρ L hC) (hpB ρ L hC) (hvs ρ L hC) (hmd ρ L hC))⟩⟩

/-- Introduces `dfsLockedAt` from bounded `(sT, pT, vsT, modeT)` and matching inner/outer cells. -/
def v0_dfsLockedAt_intro (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjrT mj0T rT maskT t0T τT sT pT vsT modeT : NumTerm) :
    V0ExtProof [.lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      .mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec sT pT vsT modeT)) W_dfs,
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
        (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs]
      [dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T τT] := by
  have hDT := dfsTerms_maxVar_le spec
  let b0 := dfsLockedBase spec mjrT mj0T rT maskT t0T τT
  have hb0P : bfvBMax spec ≤ b0 ∧ mjrT.maxVar ≤ b0 ∧ mj0T.maxVar ≤ b0 ∧
      rT.maxVar ≤ b0 ∧ maskT.maxVar ≤ b0 ∧ t0T.maxVar ≤ b0 ∧ τT.maxVar ≤ b0 := by
    dsimp only [b0, dfsLockedBase, dfsLockedPreBase]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  let b1 := max b0 (max sT.maxVar pT.maxVar)
  dsimp only [dfsLockedAt]
  have hL2 : V0ExtProof
      [.lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
       .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec sT pT vsT modeT)) W_dfs)
            (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
              (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs)]
      [dfsBEx2 b1 (dfsQ3 spec) (numConst 3) fun vs mode =>
        .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec sT pT vs mode)) W_dfs)
             (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
               (dfsShiftPack spec rT maskT sT pT vs mode)) W_dfs)] :=
    v0_dfsBEx2_intro b1 (dfsQ3 spec) (numConst 3) vsT modeT
      (fun vs mode =>
        .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec sT pT vs mode)) W_dfs)
             (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
               (dfsShiftPack spec rT maskT sT pT vs mode)) W_dfs))
      fun {C s₁ s₂ vs₁ md₁ vs₂ md₂} hsE hvs hmd => by
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub s₁ ρ L t = evalSub s₂ ρ L t :=
          evalSub_congr_maxVar s₁ s₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        have hb1P : bfvBMax spec ≤ b1 ∧ mjrT.maxVar ≤ b1 ∧ mj0T.maxVar ≤ b1 ∧
            rT.maxVar ≤ b1 ∧ maskT.maxVar ≤ b1 ∧ t0T.maxVar ≤ b1 ∧ τT.maxVar ≤ b1 ∧
            sT.maxVar ≤ b1 ∧ pT.maxVar ≤ b1 := by
          dsimp only [b1]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
        exact ⟨⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk
            (fun y hy => hsE y (Nat.le_trans hy hb1P.1) ρ L hC)
            (eqB mjrT hb1P.2.1 ρ L hC) (eqB τT hb1P.2.2.2.2.2.2.1 ρ L hC)
            (evalSub_dfsPack_eq spec (fun y hy => hsE y (Nat.le_trans hy hb1P.1) ρ L hC)
              (eqB sT hb1P.2.2.2.2.2.2.2.1 ρ L hC) (eqB pT hb1P.2.2.2.2.2.2.2.2 ρ L hC)
              (hvs ρ L hC) (hmd ρ L hC))⟩,
          ⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk
            (fun y hy => hsE y (Nat.le_trans hy hb1P.1) ρ L hC)
            (eqB mj0T hb1P.2.2.1 ρ L hC)
            (by simp only [evalSub_add_eq, eqB t0T hb1P.2.2.2.2.2.1 ρ L hC,
                  eqB τT hb1P.2.2.2.2.2.2.1 ρ L hC])
            (evalSub_dfsShiftPack_eq spec (fun y hy => hsE y (Nat.le_trans hy hb1P.1) ρ L hC)
              (eqB rT hb1P.2.2.2.1 ρ L hC) (eqB maskT hb1P.2.2.2.2.1 ρ L hC)
              (eqB sT hb1P.2.2.2.2.2.2.2.1 ρ L hC) (eqB pT hb1P.2.2.2.2.2.2.2.2 ρ L hC)
              (hvs ρ L hC) (hmd ρ L hC))⟩⟩
  refine v0Cut1 (.and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT
        (dfsPack spec sT pT vsT modeT)) W_dfs)
      (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
        (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs))
    (.andR _ _
      (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT
        (dfsPack spec sT pT vsT modeT)) W_dfs)) (by v0m) (by v0m))
      (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
        (dfsShiftPack spec rT maskT sT pT vsT modeT)) W_dfs)) (by v0m) (by v0m))) ?_
  refine v0CutW _ hL2 (by v0m) ?_
  have hL1 : V0ExtProof
      [.lt sT (walkQ spec), .lt pT (walkQ spec),
       dfsBEx2 b1 (dfsQ3 spec) (numConst 3) fun vs mode =>
         .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec sT pT vs mode)) W_dfs)
              (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
                (dfsShiftPack spec rT maskT sT pT vs mode)) W_dfs)]
      [dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec s p vs mode)) W_dfs)
               (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
                 (dfsShiftPack spec rT maskT s p vs mode)) W_dfs)] :=
    v0_dfsBEx2_intro b0 (walkQ spec) (walkQ spec) sT pT
      (fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec s p vs mode)) W_dfs)
               (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
                 (dfsShiftPack spec rT maskT s p vs mode)) W_dfs))
      fun {C sa₁ sa₂ s₁ p₁ s₂ p₂} hsE hs hp => by
        refine sameArithShapeEnv_dfsBEx2
          (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L (dfsQ3 spec) fun z hz =>
            hsE z (by omega) ρ L hC)
          (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
          fun {sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsb1 hsb2 hvs hmd => ?_
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub sb₁ ρ L t = evalSub sb₂ ρ L t := by
          rw [evalSub_congr_maxVar sb₁ sa₁ ρ L t fun z hz => by rw [hsb1 z (by omega)],
              evalSub_congr_maxVar sb₂ sa₂ ρ L t fun z hz => by rw [hsb2 z (by omega)]]
          exact evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        have hSpecB (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
            ∀ y ≤ bfvBMax spec, (sb₁ y).evalLen ρ L = (sb₂ y).evalLen ρ L := fun y hy => by
          rw [hsb1 y (by omega), hsb2 y (by omega)]
          exact hsE y (Nat.le_trans hy hb0P.1) ρ L hC
        have hsB (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
            evalSub sb₁ ρ L s₁ = evalSub sb₂ ρ L s₂ := by
          rw [evalSub_congr_maxVar sb₁ sa₁ ρ L s₁ fun z hz => by rw [hsb1 z (by omega)],
              evalSub_congr_maxVar sb₂ sa₂ ρ L s₂ fun z hz => by rw [hsb2 z (by omega)]]
          exact hs ρ L hC
        have hpB (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
            evalSub sb₁ ρ L p₁ = evalSub sb₂ ρ L p₂ := by
          rw [evalSub_congr_maxVar sb₁ sa₁ ρ L p₁ fun z hz => by rw [hsb1 z (by omega)],
              evalSub_congr_maxVar sb₂ sa₂ ρ L p₂ fun z hz => by rw [hsb2 z (by omega)]]
          exact hp ρ L hC
        exact ⟨⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk (hSpecB ρ L hC)
            (eqB mjrT hb0P.2.1 ρ L hC) (eqB τT hb0P.2.2.2.2.2.2 ρ L hC)
            (evalSub_dfsPack_eq spec (hSpecB ρ L hC)
              (hsB ρ L hC) (hpB ρ L hC) (hvs ρ L hC) (hmd ρ L hC))⟩,
          ⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk (hSpecB ρ L hC)
            (eqB mj0T hb0P.2.2.1 ρ L hC)
            (by simp only [evalSub_add_eq, eqB t0T hb0P.2.2.2.2.2.1 ρ L hC,
                  eqB τT hb0P.2.2.2.2.2.2 ρ L hC])
            (evalSub_dfsShiftPack_eq spec (hSpecB ρ L hC)
              (eqB rT hb0P.2.2.2.1 ρ L hC) (eqB maskT hb0P.2.2.2.2.1 ρ L hC)
              (hsB ρ L hC) (hpB ρ L hC) (hvs ρ L hC) (hmd ρ L hC))⟩⟩
  exact v0WL hL1 (by v0m)

/-- Eliminates `dfsLockedAt` into fresh variables `(s, p, vs, mode)` above `bound` and `bfvBMax`. -/
def v0_dfsLockedAt_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjrT mj0T rT maskT t0T τT : NumTerm) (bound : Nat)
    (h : ∀ s p vs mode : Nat,
      bfvBMax spec < s → bound < s → s < p → p < vs → vs < mode →
      V0ExtProof (.lt (.var s) (walkQ spec) :: .lt (.var p) (walkQ spec) ::
        .lt (.var vs) (dfsQ3 spec) :: .lt (.var mode) (numConst 3) ::
        .mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT
          (dfsPack spec (.var s) (.var p) (.var vs) (.var mode))) W_dfs ::
        .mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
          (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var mode))) W_dfs :: Γ) Δ) :
    V0ExtProof (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T τT :: Γ) Δ := by
  have hDT := dfsTerms_maxVar_le spec
  let b0 := dfsLockedBase spec mjrT mj0T rT maskT t0T τT
  have hb0 : bfvBMax spec ≤ b0 ∧ mjrT.maxVar ≤ b0 ∧ mj0T.maxVar ≤ b0 ∧
      rT.maxVar ≤ b0 ∧ maskT.maxVar ≤ b0 ∧ t0T.maxVar ≤ b0 ∧ τT.maxVar ≤ b0 := by
    dsimp only [b0, dfsLockedBase, dfsLockedPreBase]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  dsimp only [dfsLockedAt]
  refine v0_dfsBEx2_elim b0 (walkQ spec) (walkQ spec)
    (fun s p =>
      dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
        .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT (dfsPack spec s p vs mode)) W_dfs)
             (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
               (dfsShiftPack spec rT maskT s p vs mode)) W_dfs))
    bound
    (fun {C sa₁ sa₂ s₁ p₁ s₂ p₂} hsE hs hp => by
      refine sameArithShapeEnv_dfsBEx2
        (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L (dfsQ3 spec) fun z hz =>
          hsE z (by omega) ρ L hC)
        (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
        fun {sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsb1 hsb2 hvs hmd => ?_
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sb₁ ρ L t = evalSub sb₂ ρ L t := by
        rw [evalSub_congr_maxVar sb₁ sa₁ ρ L t fun z hz => by rw [hsb1 z (by omega)],
            evalSub_congr_maxVar sb₂ sa₂ ρ L t fun z hz => by rw [hsb2 z (by omega)]]
        exact evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      have hSpecB (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
          ∀ y ≤ bfvBMax spec, (sb₁ y).evalLen ρ L = (sb₂ y).evalLen ρ L := fun y hy => by
        rw [hsb1 y (by omega), hsb2 y (by omega)]
        exact hsE y (Nat.le_trans hy hb0.1) ρ L hC
      have hsB (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
          evalSub sb₁ ρ L s₁ = evalSub sb₂ ρ L s₂ := by
        rw [evalSub_congr_maxVar sb₁ sa₁ ρ L s₁ fun z hz => by rw [hsb1 z (by omega)],
            evalSub_congr_maxVar sb₂ sa₂ ρ L s₂ fun z hz => by rw [hsb2 z (by omega)]]
        exact hs ρ L hC
      have hpB (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
          evalSub sb₁ ρ L p₁ = evalSub sb₂ ρ L p₂ := by
        rw [evalSub_congr_maxVar sb₁ sa₁ ρ L p₁ fun z hz => by rw [hsb1 z (by omega)],
            evalSub_congr_maxVar sb₂ sa₂ ρ L p₂ fun z hz => by rw [hsb2 z (by omega)]]
        exact hp ρ L hC
      exact ⟨⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk (hSpecB ρ L hC)
          (eqB mjrT hb0.2.1 ρ L hC) (eqB τT hb0.2.2.2.2.2.2 ρ L hC)
          (evalSub_dfsPack_eq spec (hSpecB ρ L hC)
            (hsB ρ L hC) (hpB ρ L hC) (hvs ρ L hC) (hmd ρ L hC))⟩,
        ⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk (hSpecB ρ L hC)
          (eqB mj0T hb0.2.2.1 ρ L hC)
          (by simp only [evalSub_add_eq, eqB t0T hb0.2.2.2.2.2.1 ρ L hC,
                eqB τT hb0.2.2.2.2.2.2 ρ L hC])
          (evalSub_dfsShiftPack_eq spec (hSpecB ρ L hC)
            (eqB rT hb0.2.2.2.1 ρ L hC) (eqB maskT hb0.2.2.2.2.1 ρ L hC)
            (hsB ρ L hC) (hpB ρ L hC) (hvs ρ L hC) (hmd ρ L hC))⟩⟩)
    fun s p _ hs hp => v0Pull2 ?_
  let b1 := max b0 (max (NumTerm.var s).maxVar (NumTerm.var p).maxVar)
  refine v0_dfsBEx2_elim b1 (dfsQ3 spec) (numConst 3)
    (fun vs mode =>
      .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT τT
            (dfsPack spec (.var s) (.var p) vs mode)) W_dfs)
           (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T τT)
             (dfsShiftPack spec rT maskT (.var s) (.var p) vs mode)) W_dfs))
    p
    (fun {C sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsE hvs hmd => by
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sb₁ ρ L t = evalSub sb₂ ρ L t :=
        evalSub_congr_maxVar sb₁ sb₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      have hb1P : bfvBMax spec ≤ b1 ∧ mjrT.maxVar ≤ b1 ∧ mj0T.maxVar ≤ b1 ∧
          rT.maxVar ≤ b1 ∧ maskT.maxVar ≤ b1 ∧ t0T.maxVar ≤ b1 ∧ τT.maxVar ≤ b1 ∧
          (NumTerm.var s).maxVar ≤ b1 ∧ (NumTerm.var p).maxVar ≤ b1 := by
        dsimp only [b1]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      exact ⟨⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk
          (fun y hy => hsE y (Nat.le_trans hy hb1P.1) ρ L hC)
          (eqB mjrT hb1P.2.1 ρ L hC) (eqB τT hb1P.2.2.2.2.2.2.1 ρ L hC)
          (evalSub_dfsPack_eq spec (fun y hy => hsE y (Nat.le_trans hy hb1P.1) ρ L hC)
            (eqB (.var s) hb1P.2.2.2.2.2.2.2.1 ρ L hC) (eqB (.var p) hb1P.2.2.2.2.2.2.2.2 ρ L hC)
            (hvs ρ L hC) (hmd ρ L hC))⟩,
        ⟨rfl, fun ρ L hC => evalSub_dfsCell_eq spec W_walk
          (fun y hy => hsE y (Nat.le_trans hy hb1P.1) ρ L hC)
          (eqB mj0T hb1P.2.2.1 ρ L hC)
          (by simp only [evalSub_add_eq, eqB t0T hb1P.2.2.2.2.2.1 ρ L hC,
                eqB τT hb1P.2.2.2.2.2.2.1 ρ L hC])
          (evalSub_dfsShiftPack_eq spec (fun y hy => hsE y (Nat.le_trans hy hb1P.1) ρ L hC)
            (eqB rT hb1P.2.2.2.1 ρ L hC) (eqB maskT hb1P.2.2.2.2.1 ρ L hC)
            (eqB (.var s) hb1P.2.2.2.2.2.2.2.1 ρ L hC) (eqB (.var p) hb1P.2.2.2.2.2.2.2.2 ρ L hC)
            (hvs ρ L hC) (hmd ρ L hC))⟩⟩)
    fun vs mode _ hvs hmode => v0Pull2 ?_
  refine v0AndL _ _ ?_
  exact v0WL (h s p vs mode (by omega) hs hp hvs hmode) (by v0m)

end PNP.VLVNLSecondOrder
