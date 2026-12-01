/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToVLTreeWalkCore

/-!
# `VNC¹ ⊆ VL` Phase 2b: Multi-Job Iterative `BFV` Tree-Walk `DFS` Executor

This module completes the multi-job iterative tree-walk evaluation engine (`vl_bfv_dfs`) inside
Cook–Nguyen's `VL` (`VLProof = CookNguyenProof .vl`) atop `PNP.VNC1ToVLTreeWalkCore`:

1. **Upward Child-Return Decomposition & Step (`dfsCube`, `dfsUpDecompForm`, `dfsUpAt`):**
   Unpacks child scale `s = 8 * s₀`, child index `c < 8` (`p = c * s₀ + p₀`), and value stack
   `vs = oldMask * s₀^3 + anc`, advancing to sibling `c + 1` when `c < 6` and popping via
   `dfsPopGateAt` when `6 ≤ c` (with total self-loop fallbacks on root/invalid states).
2. **Multi-Job `DFS` Specification & `VL` Executor (`dfsJobSpec`, `vl_bfv_dfs`):**
   Proves unconditional `V⁰` totality and functionality of `dfsJobSpec`, executes all
   `M = 2 * a * W` root-node evaluations simultaneously over horizon `S_dfs = 72 * a^3`, and
   proves root halting persistence (`v0_dfs_halted_persist`).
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
local macro "v0in" : tactic => `(tactic| repeat first | exact .head _ | assumption | refine .tail _ ?_)

private theorem evalLen_numConst (k : Nat) (ρ L : Nat → Nat) :
    (numConst k).evalLen ρ L = k := by
  induction k with
  | zero => rfl
  | succ _ _ => simp

private theorem maxVar_numConst (k : Nat) : (numConst k).maxVar = 0 := by
  induction k with
  | zero => rfl
  | succ _ _ => simp

private def v0LEM {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hPos : V0ExtProof (φ :: Γ) Δ) (hNeg : V0ExtProof (.neg φ :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  .cut (.neg φ) (.negR φ hPos) hNeg

private def v0Pull2 {a b c : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    (h : V0ExtProof (c :: a :: b :: Γ) Δ) : V0ExtProof (a :: b :: c :: Γ) Δ :=
  v0WL h (v0MemCons (.tail _ (.tail _ (.head _)))
    (v0MemCons (.head _)
      (v0MemCons (.tail _ (.head _)) fun _ hx => .tail _ (.tail _ (.tail _ hx)))))

/-! ## Section 1: Upward Child-Return Decomposition (`dfsCube`, `dfsUpDecompForm`, `dfsUpAt`) -/

/-- Cube `t * (t * t)` of a numeric term. -/
def dfsCube (t : NumTerm) : NumTerm := .mul t (.mul t t)

/-- Upward child-return decomposition `dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT`:
asserts `sT = s0T * 8`, `p0T < s0T`, `pT = cT * s0T + p0T`, `ancT < s0T^3`, and there exists
`oldMask < 512` with `vsT = oldMask * s0T^3 + ancT` and `maskAddModeForm modeT cT oldMask nmT`. -/
def dfsUpDecompForm (sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) : SigmaB0Form :=
  let omV := max sT.maxVar (max pT.maxVar (max vsT.maxVar (max modeT.maxVar
    (max s0T.maxVar (max cT.maxVar (max p0T.maxVar (max nmT.maxVar ancT.maxVar))))))) + 1
  .and (.eq sT (.mul s0T (numConst 8)))
    (.and (.lt p0T s0T)
      (.and (.eq pT (.add (.mul cT s0T) p0T))
        (.and (.lt ancT (dfsCube s0T))
          (.bEx omV (numConst 512)
            (.and (.eq vsT (.add (.mul (.var omV) (dfsCube s0T)) ancT))
                  (maskAddModeForm modeT cT (.var omV) nmT))))))

/-- `dfsUpDecompForm` preserves absence of string variable `Z`. -/
theorem dfsUpDecompForm_hasStrVar (sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) (Z : Nat)
    (hs : sT.hasStrVar Z = false) (hp : pT.hasStrVar Z = false)
    (hvs : vsT.hasStrVar Z = false) (hm : modeT.hasStrVar Z = false)
    (hs0 : s0T.hasStrVar Z = false) (hc : cT.hasStrVar Z = false)
    (hp0 : p0T.hasStrVar Z = false) (hnm : nmT.hasStrVar Z = false)
    (hanc : ancT.hasStrVar Z = false) :
    (dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT).hasStrVar Z = false := by
  dsimp only [dfsUpDecompForm, dfsCube, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [maskAddModeForm_hasStrVar modeT cT _ nmT Z hm hc rfl hnm]
  simp [hs, hp, hvs, hs0, hc, hp0, hanc, numConst_hasStrVar]

/-- `SameArithShapeEnv` congruence for `dfsUpDecompForm`. -/
theorem sameArithShapeEnv_dfsUpDecomp {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    {st₁ pt₁ vst₁ md₁ s0₁ ct₁ p0₁ nm₁ an₁ st₂ pt₂ vst₂ md₂ s0₂ ct₂ p0₂ nm₂ an₂ : NumTerm}
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂)
    (hs0 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L s0₁ = evalSub sub₂ ρ L s0₂)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L ct₁ = evalSub sub₂ ρ L ct₂)
    (hp0 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L p0₁ = evalSub sub₂ ρ L p0₂)
    (hnm : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L nm₁ = evalSub sub₂ ρ L nm₂)
    (han : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L an₁ = evalSub sub₂ ρ L an₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsUpDecompForm st₁ pt₁ vst₁ md₁ s0₁ ct₁ p0₁ nm₁ an₁)
      (dfsUpDecompForm st₂ pt₂ vst₂ md₂ s0₂ ct₂ p0₂ nm₂ an₂) := by
  let o1 := max st₁.maxVar (max pt₁.maxVar (max vst₁.maxVar (max md₁.maxVar
    (max s0₁.maxVar (max ct₁.maxVar (max p0₁.maxVar (max nm₁.maxVar an₁.maxVar))))))) + 1
  let o2 := max st₂.maxVar (max pt₂.maxVar (max vst₂.maxVar (max md₂.maxVar
    (max s0₂.maxVar (max ct₂.maxVar (max p0₂.maxVar (max nm₂.maxVar an₂.maxVar))))))) + 1
  refine ⟨fun ρ L hC => by
      have c8_1 : evalSub sub₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      have c8_2 : evalSub sub₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
      show evalSub sub₁ ρ L st₁ = evalSub sub₁ ρ L s0₁ * evalSub sub₁ ρ L (numConst 8) ↔
        evalSub sub₂ ρ L st₂ = evalSub sub₂ ρ L s0₂ * evalSub sub₂ ρ L (numConst 8)
      rw [c8_1, c8_2, hs ρ L hC, hs0 ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L p0₁ < evalSub sub₁ ρ L s0₁ ↔
        evalSub sub₂ ρ L p0₂ < evalSub sub₂ ρ L s0₂
      rw [hp0 ρ L hC, hs0 ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L pt₁ =
          evalSub sub₁ ρ L ct₁ * evalSub sub₁ ρ L s0₁ + evalSub sub₁ ρ L p0₁ ↔
        evalSub sub₂ ρ L pt₂ =
          evalSub sub₂ ρ L ct₂ * evalSub sub₂ ρ L s0₂ + evalSub sub₂ ρ L p0₂
      rw [hp ρ L hC, hc ρ L hC, hs0 ρ L hC, hp0 ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L an₁ <
          evalSub sub₁ ρ L s0₁ * (evalSub sub₁ ρ L s0₁ * evalSub sub₁ ρ L s0₁) ↔
        evalSub sub₂ ρ L an₂ <
          evalSub sub₂ ρ L s0₂ * (evalSub sub₂ ρ L s0₂ * evalSub sub₂ ρ L s0₂)
      rw [han ρ L hC, hs0 ρ L hC],
    ⟨fun _ L _ => (evalLen_numConst 512 _ L).trans (evalLen_numConst 512 _ L).symm,
     fun som => ?_⟩⟩⟩⟩⟩
  let e1 := updateEnv sub₁ o1 som
  let e2 := updateEnv sub₂ o2 som
  have u1 : ∀ {t : NumTerm}, t.maxVar < o1 → ∀ ρ L, evalSub e1 ρ L t = evalSub sub₁ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e1 sub₁ ρ L _ fun y hy => by
      dsimp only [e1]; rw [updateEnv_ne _ _ (by omega)]
  have u2 : ∀ {t : NumTerm}, t.maxVar < o2 → ∀ ρ L, evalSub e2 ρ L t = evalSub sub₂ ρ L t :=
    fun ht ρ L => evalSub_congr_maxVar e2 sub₂ ρ L _ fun y hy => by
      dsimp only [e2]; rw [updateEnv_ne _ _ (by omega)]
  exact ⟨fun ρ L hC => by
      have uv1 := u1 (t := vst₁) (by omega) ρ L
      have uv2 := u2 (t := vst₂) (by omega) ρ L
      have us1 := u1 (t := s0₁) (by omega) ρ L
      have us2 := u2 (t := s0₂) (by omega) ρ L
      have ua1 := u1 (t := an₁) (by omega) ρ L
      have ua2 := u2 (t := an₂) (by omega) ρ L
      show evalSub e1 ρ L vst₁ =
          (e1 o1).evalLen ρ L *
            (evalSub e1 ρ L s0₁ * (evalSub e1 ρ L s0₁ * evalSub e1 ρ L s0₁)) +
            evalSub e1 ρ L an₁ ↔
        evalSub e2 ρ L vst₂ =
          (e2 o2).evalLen ρ L *
            (evalSub e2 ρ L s0₂ * (evalSub e2 ρ L s0₂ * evalSub e2 ρ L s0₂)) +
            evalSub e2 ρ L an₂
      rw [uv1, uv2, us1, us2, ua1, ua2,
          show e1 o1 = som from updateEnv_same _ _ _,
          show e2 o2 = som from updateEnv_same _ _ _,
          hvs ρ L hC, hs0 ρ L hC, han ρ L hC],
    sameArithShapeEnv_maskAddMode
      (fun ρ L hC => by rw [u1 (t := md₁) (by omega), u2 (t := md₂) (by omega)]; exact hmd ρ L hC)
      (fun ρ L hC => by rw [u1 (t := ct₁) (by omega), u2 (t := ct₂) (by omega)]; exact hc ρ L hC)
      (fun _ _ _ => by
        show (e1 o1).evalLen _ _ = (e2 o2).evalLen _ _
        dsimp only [e1, e2]; rw [updateEnv_same, updateEnv_same])
      (fun ρ L hC => by rw [u1 (t := nm₁) (by omega), u2 (t := nm₂) (by omega)]; exact hnm ρ L hC)⟩

/-- Introduces `dfsUpDecompForm` from an explicit witness `omT < 512`. -/
def v0_dfsUpDecomp_intro (sT pT vsT modeT s0T cT p0T nmT ancT omT : NumTerm) :
    V0ExtProof [.eq sT (.mul s0T (numConst 8)), .lt p0T s0T,
      .eq pT (.add (.mul cT s0T) p0T), .lt ancT (dfsCube s0T),
      .lt omT (numConst 512),
      .eq vsT (.add (.mul omT (dfsCube s0T)) ancT),
      maskAddModeForm modeT cT omT nmT]
      [dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT] := by
  let omV := max sT.maxVar (max pT.maxVar (max vsT.maxVar (max modeT.maxVar
    (max s0T.maxVar (max cT.maxVar (max p0T.maxVar (max nmT.maxVar ancT.maxVar))))))) + 1
  dsimp only [dfsUpDecompForm]
  refine .andR _ _ (v0W (.ax (.eq sT (.mul s0T (numConst 8)))) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (.lt p0T s0T)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (.eq pT (.add (.mul cT s0T) p0T))) (by v0m) (by v0m))
        (.andR _ _ (v0W (.ax (.lt ancT (dfsCube s0T))) (by v0m) (by v0m)) ?_)))
  exact v0BExWit omV (numConst 512) omT
    (.and (.eq vsT (.add (.mul (.var omV) (dfsCube s0T)) ancT))
          (maskAddModeForm modeT cT (.var omV) nmT))
    (.and (.eq vsT (.add (.mul omT (dfsCube s0T)) ancT))
          (maskAddModeForm modeT cT omT nmT))
    ⟨fun ρ L _ => by
      have uv := evalSub_upd_fresh omV (t := vsT) (by omega) omT ρ L
      have us := evalSub_upd_fresh omV (t := s0T) (by omega) omT ρ L
      have ua := evalSub_upd_fresh omV (t := ancT) (by omega) omT ρ L
      show evalSub (updateEnv NumTerm.var omV omT) ρ L vsT =
          (updateEnv NumTerm.var omV omT omV).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var omV omT) ρ L s0T *
              (evalSub (updateEnv NumTerm.var omV omT) ρ L s0T *
                evalSub (updateEnv NumTerm.var omV omT) ρ L s0T)) +
            evalSub (updateEnv NumTerm.var omV omT) ρ L ancT ↔
        evalSub NumTerm.var ρ L vsT =
          evalSub NumTerm.var ρ L omT *
            (evalSub NumTerm.var ρ L s0T *
              (evalSub NumTerm.var ρ L s0T * evalSub NumTerm.var ρ L s0T)) +
            evalSub NumTerm.var ρ L ancT
      rw [uv, us, ua, updateEnv_same]; rfl,
     sameArithShapeEnv_maskAddMode
      (fun ρ L _ => evalSub_upd_fresh omV (by omega) omT ρ L)
      (fun ρ L _ => evalSub_upd_fresh omV (by omega) omT ρ L)
      (fun _ _ _ => by show (updateEnv NumTerm.var omV omT omV).evalLen _ _ = _; rw [updateEnv_same]; rfl)
      (fun ρ L _ => evalSub_upd_fresh omV (by omega) omT ρ L)⟩
    (v0W (.ax (.lt omT (numConst 512))) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.eq vsT (.add (.mul omT (dfsCube s0T)) ancT))) (by v0m) (by v0m))
      (v0W (.ax (maskAddModeForm modeT cT omT nmT)) (by v0m) (by v0m)))

/-- Eliminates `dfsUpDecompForm` into fresh `om > bound` (`om < 512`) and all component equations. -/
def v0_dfsUpDecomp_elim {Γ Δ : List SigmaB0Form}
    (sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) (bound : Nat)
    (h : ∀ om : Nat, bound < om →
      V0ExtProof (.eq sT (.mul s0T (numConst 8)) :: .lt p0T s0T ::
        .eq pT (.add (.mul cT s0T) p0T) :: .lt ancT (dfsCube s0T) ::
        .lt (.var om) (numConst 512) ::
        .eq vsT (.add (.mul (.var om) (dfsCube s0T)) ancT) ::
        maskAddModeForm modeT cT (.var om) nmT :: Γ) Δ) :
    V0ExtProof (dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT :: Γ) Δ := by
  let omV := max sT.maxVar (max pT.maxVar (max vsT.maxVar (max modeT.maxVar
    (max s0T.maxVar (max cT.maxVar (max p0T.maxVar (max nmT.maxVar ancT.maxVar))))))) + 1
  dsimp only [dfsUpDecompForm]
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_)))))))
  refine v0BExElimBnd omV (numConst 512) _ (max bound omV + 1)
    (fun om => .and (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) ancT))
      (maskAddModeForm modeT cT (.var om) nmT))
    (fun om _ => ⟨fun ρ L _ => by
        have uv := evalSub_upd_fresh omV (t := vsT) (by omega) (.var om) ρ L
        have us := evalSub_upd_fresh omV (t := s0T) (by omega) (.var om) ρ L
        have ua := evalSub_upd_fresh omV (t := ancT) (by omega) (.var om) ρ L
        show evalSub (updateEnv NumTerm.var omV (.var om)) ρ L vsT =
            (updateEnv NumTerm.var omV (.var om) omV).evalLen ρ L *
              (evalSub (updateEnv NumTerm.var omV (.var om)) ρ L s0T *
                (evalSub (updateEnv NumTerm.var omV (.var om)) ρ L s0T *
                  evalSub (updateEnv NumTerm.var omV (.var om)) ρ L s0T)) +
              evalSub (updateEnv NumTerm.var omV (.var om)) ρ L ancT ↔
          evalSub NumTerm.var ρ L vsT =
            (NumTerm.var om).evalLen ρ L *
              (evalSub NumTerm.var ρ L s0T *
                (evalSub NumTerm.var ρ L s0T * evalSub NumTerm.var ρ L s0T)) +
              evalSub NumTerm.var ρ L ancT
        rw [uv, us, ua, updateEnv_same]; rfl,
      sameArithShapeEnv_maskAddMode
        (fun ρ L _ => evalSub_upd_fresh omV (by omega) (.var om) ρ L)
        (fun ρ L _ => evalSub_upd_fresh omV (by omega) (.var om) ρ L)
        (fun _ _ _ => by
          show (updateEnv NumTerm.var omV (.var om) omV).evalLen _ _ = _
          rw [updateEnv_same]; rfl)
        (fun ρ L _ => evalSub_upd_fresh omV (by omega) (.var om) ρ L)⟩)
    fun om hom => v0SwapL _ _ (v0AndL _ _ ?_)
  exact v0WL (h om (by omega)) (by v0m)

/-- Totality of `dfsUpDecompForm`: given `sT = s0T * 8`, `s0T < Q`, `pT < sT`, `vsT < sT^3`, and
`1 ≤ modeT < 3`, yields fresh `(c, p0, nm, anc)` satisfying `dfsUpDecompForm` and domain bounds. -/
def v0_dfsUpDecomp_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (sT pT vsT modeT s0T : NumTerm) (bound : Nat)
    (hsEq : .eq sT (.mul s0T (numConst 8)) ∈ Γ)
    (hs0Lt : .lt s0T (walkQ spec) ∈ Γ)
    (hpLt : .lt pT sT ∈ Γ)
    (hvsLt : .lt vsT (dfsCube sT) ∈ Γ)
    (hmGe : .le .one modeT ∈ Γ)
    (hmLt : .lt modeT (numConst 3) ∈ Γ)
    (h : ∀ c p0 nm anc : Nat, bound < c → c < p0 → p0 < nm → nm < anc →
      V0ExtProof (.lt (.var c) (numConst 8) :: .lt (.var p0) (walkQ spec) ::
        .lt (.var nm) (numConst 1024) :: .lt (.var anc) (dfsQ3 spec) ::
        dfsUpDecompForm sT pT vsT modeT s0T (.var c) (.var p0) (.var nm) (.var anc) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  -- `pT < 8 * s0T`
  refine v0Cut1 (.lt pT (.mul (numConst 8) s0T))
    (v0Arith2 (.lt pT sT) (.eq sT (.mul s0T (numConst 8))) (.lt pT (.mul (numConst 8) s0T))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        rw [evalLen_numConst] at h2 ⊢; omega)
      hpLt hsEq (by v0m)) ?_
  -- `vsT < 512 * s0T^3`
  refine v0Cut1 (.lt vsT (.mul (numConst 512) (dfsCube s0T)))
    (v0Arith2 (.lt vsT (dfsCube sT)) (.eq sT (.mul s0T (numConst 8)))
      (.lt vsT (.mul (numConst 512) (dfsCube s0T)))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 ⊢
        rw [evalLen_numConst] at h2 ⊢
        rw [h2] at h1
        have hEq512 : (s0T.evalLen ρ L * 8) * ((s0T.evalLen ρ L * 8) * (s0T.evalLen ρ L * 8)) =
            512 * (s0T.evalLen ρ L * (s0T.evalLen ρ L * s0T.evalLen ρ L)) := by ring_nf
        omega)
      (.tail _ hvsLt) (.tail _ hsEq) (by v0m)) ?_
  -- Decode `pT = c * s0T + p0` (`c < 8, p0 < s0T`)
  let c0 := max pT.maxVar (max (numConst 8).maxVar s0T.maxVar) + 1
  let p00 := c0 + 1
  refine v0CutW (.bEx c0 (numConst 8) (.bEx p00 s0T
      (.eq pT (.add (.mul (.var c0) s0T) (.var p00)))))
    (v0_pair_decode pT (numConst 8) s0T) (by v0m) ?_
  refine v0BExElimBnd c0 (numConst 8) _ (max bound p00 + 1)
    (fun c => .bEx p00 s0T (.eq pT (.add (.mul (.var c) s0T) (.var p00))))
    (fun c _ => ⟨fun ρ L _ => evalSub_upd_fresh c0 (t := s0T) (by omega) (.var c) ρ L,
      fun sp0 ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var c0 (.var c)) p00 sp0
        let eR := updateEnv NumTerm.var p00 sp0
        have hpE := evalSub_congr_maxVar eL eR ρ L pT fun y hy => by
          dsimp only [eL, eR]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        have hs0E := evalSub_congr_maxVar eL eR ρ L s0T fun y hy => by
          dsimp only [eL, eR]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        show evalSub eL ρ L pT = (eL c0).evalLen ρ L * evalSub eL ρ L s0T + (eL p00).evalLen ρ L ↔
          evalSub eR ρ L pT = (eR c).evalLen ρ L * evalSub eR ρ L s0T + (eR p00).evalLen ρ L
        dsimp only [eL, eR] at hpE hs0E ⊢
        rw [hpE, hs0E, updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun c hc => v0SwapL _ _ ?_
  refine v0BExElimBnd p00 s0T _ (c + 1)
    (fun p0 => .eq pT (.add (.mul (.var c) s0T) (.var p0)))
    (fun p0 _ ρ L _ => by
      have hpE := evalSub_upd_fresh p00 (t := pT) (by omega) (.var p0) ρ L
      have hs0E := evalSub_upd_fresh p00 (t := s0T) (by omega) (.var p0) ρ L
      show evalSub (updateEnv NumTerm.var p00 (.var p0)) ρ L pT =
          (updateEnv NumTerm.var p00 (.var p0) c).evalLen ρ L *
            evalSub (updateEnv NumTerm.var p00 (.var p0)) ρ L s0T +
            (updateEnv NumTerm.var p00 (.var p0) p00).evalLen ρ L ↔
        evalSub NumTerm.var ρ L pT =
          (NumTerm.var c).evalLen ρ L * evalSub NumTerm.var ρ L s0T +
            (NumTerm.var p0).evalLen ρ L
      rw [hpE, hs0E, updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun p0 hp0 => ?_
  -- Decode `vsT = om * s0T^3 + anc` (`om < 512, anc < s0T^3`)
  let om0 := max vsT.maxVar (max (numConst 512).maxVar (dfsCube s0T).maxVar) + 1
  let anc0 := om0 + 1
  refine v0CutW (.bEx om0 (numConst 512) (.bEx anc0 (dfsCube s0T)
      (.eq vsT (.add (.mul (.var om0) (dfsCube s0T)) (.var anc0)))))
    (v0_pair_decode vsT (numConst 512) (dfsCube s0T)) (by v0m) ?_
  refine v0BExElimBnd om0 (numConst 512) _ (max p0 anc0 + 1)
    (fun om => .bEx anc0 (dfsCube s0T) (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) (.var anc0))))
    (fun om _ => ⟨fun ρ L _ => evalSub_upd_fresh om0 (t := dfsCube s0T) (by omega) (.var om) ρ L,
      fun sanc ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var om0 (.var om)) anc0 sanc
        let eR := updateEnv NumTerm.var anc0 sanc
        have hvE := evalSub_congr_maxVar eL eR ρ L vsT fun y hy => by
          dsimp only [eL, eR]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        have hcE := evalSub_congr_maxVar eL eR ρ L (dfsCube s0T) fun y hy => by
          dsimp only [eL, eR]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        show evalSub eL ρ L vsT =
            (eL om0).evalLen ρ L * evalSub eL ρ L (dfsCube s0T) + (eL anc0).evalLen ρ L ↔
          evalSub eR ρ L vsT =
            (eR om).evalLen ρ L * evalSub eR ρ L (dfsCube s0T) + (eR anc0).evalLen ρ L
        dsimp only [eL, eR] at hvE hcE ⊢
        rw [hvE, hcE, updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
    fun om hom => v0SwapL _ _ ?_
  refine v0BExElimBnd anc0 (dfsCube s0T) _ (om + 1)
    (fun anc1 => .eq vsT (.add (.mul (.var om) (dfsCube s0T)) (.var anc1)))
    (fun anc1 _ ρ L _ => by
      have hvE := evalSub_upd_fresh anc0 (t := vsT) (by omega) (.var anc1) ρ L
      have hcE := evalSub_upd_fresh anc0 (t := dfsCube s0T) (by omega) (.var anc1) ρ L
      show evalSub (updateEnv NumTerm.var anc0 (.var anc1)) ρ L vsT =
          (updateEnv NumTerm.var anc0 (.var anc1) om).evalLen ρ L *
            evalSub (updateEnv NumTerm.var anc0 (.var anc1)) ρ L (dfsCube s0T) +
            (updateEnv NumTerm.var anc0 (.var anc1) anc0).evalLen ρ L ↔
        evalSub NumTerm.var ρ L vsT =
          (NumTerm.var om).evalLen ρ L * evalSub NumTerm.var ρ L (dfsCube s0T) +
            (NumTerm.var anc1).evalLen ρ L
      rw [hvE, hcE, updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
    fun anc1 hanc1 => ?_
  -- Compute `nm < 1024` via `v0_maskAddMode_tot`
  let nmV := max modeT.maxVar (max (NumTerm.var c).maxVar (NumTerm.var om).maxVar) + 1
  refine v0CutW (.bEx nmV (numConst 1024) (maskAddModeForm modeT (.var c) (.var om) (.var nmV)))
    (v0_maskAddMode_tot modeT (.var c) (.var om))
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hmGe))))))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hmLt))))))))
        (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil))) ?_
  refine v0BExElimBnd nmV (numConst 1024) _ (max anc1 nmV + 1)
    (fun nm => maskAddModeForm modeT (.var c) (.var om) (.var nm))
    (fun nm _ => sameArithShapeEnv_maskAddMode
      (fun ρ L _ => evalSub_upd_fresh nmV (by omega) (.var nm) ρ L)
      (fun ρ L _ => evalSub_upd_fresh nmV (by omega) (.var nm) ρ L)
      (fun ρ L _ => evalSub_upd_fresh nmV (by omega) (.var nm) ρ L)
      (fun _ _ _ => by
        show (updateEnv NumTerm.var nmV (.var nm) nmV).evalLen _ _ = _
        rw [updateEnv_same]; rfl))
    fun nm hnm => ?_
  -- Rename `anc1` above `nm` so `c < p0 < nm < anc`
  refine v0LetTerm (.var anc1) nm fun anc hanc => ?_
  refine v0Cut1 (.lt (.var p0) (walkQ spec))
    (v0Arith2 (.lt (.var p0) s0T) (.lt s0T (walkQ spec)) (.lt (.var p0) (walkQ spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ hs0Lt)))))))))))
      (by v0m)) ?_
  refine v0Cut1 (.lt (.var anc) (dfsCube s0T))
    (v0Arith2 (.eq (.var anc) (.var anc1)) (.lt (.var anc1) (dfsCube s0T))
      (.lt (.var anc) (dfsCube s0T)) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var anc) (dfsQ3 spec))
    (v0Arith2 (.lt (.var anc) (dfsCube s0T)) (.lt s0T (walkQ spec)) (.lt (.var anc) (dfsQ3 spec))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
        have hmul : s0T.evalLen ρ L * (s0T.evalLen ρ L * s0T.evalLen ρ L) ≤
            (walkQ spec).evalLen ρ L * ((walkQ spec).evalLen ρ L * (walkQ spec).evalLen ρ L) :=
          Nat.mul_le_mul (Nat.le_of_lt h2)
            (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
        omega)
      (.head _)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hs0Lt)))))))))))))
      (by v0m)) ?_
  refine v0Cut1 (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) (.var anc)))
    (v0Arith2 (.eq (.var anc) (.var anc1))
      (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) (.var anc1)))
      (.eq vsT (.add (.mul (.var om) (dfsCube s0T)) (.var anc)))
      rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (dfsUpDecompForm sT pT vsT modeT s0T (.var c) (.var p0) (.var nm) (.var anc))
    (v0_dfsUpDecomp_intro sT pT vsT modeT s0T (.var c) (.var p0) (.var nm) (.var anc) (.var om))
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hsEq)))))))))))))))
      (v0MemCons (by v0m)
        (v0MemCons (by v0m)
          (v0MemCons (by v0m)
            (v0MemCons (by v0m)
              (v0MemCons (by v0m)
                (v0MemCons (by v0m) v0MemNil))))))) ?_
  exact v0WL (h c p0 nm anc (by omega) (by omega) (by omega) hanc)
    (v0MemCons (by v0m)
      (v0MemCons (by v0m)
        (v0MemCons (by v0m)
          (v0MemCons (by v0m)
            (v0MemCons (.head _)
              fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                  (.tail _ (.tail _ hφ))))))))))))))))))))

/-- Functionality of `dfsUpDecompForm` in `V⁰`: uniquely determines `(s0, c, p0, nm, anc)`. -/
def v0_dfsUpDecomp_fun (sT pT vsT modeT s0₁ c₁ p0₁ nm₁ anc₁ s0₂ c₂ p0₂ nm₂ anc₂ : NumTerm) :
    V0ExtProof [dfsUpDecompForm sT pT vsT modeT s0₁ c₁ p0₁ nm₁ anc₁,
      dfsUpDecompForm sT pT vsT modeT s0₂ c₂ p0₂ nm₂ anc₂]
      [.and (.eq s0₁ s0₂)
        (.and (.eq c₁ c₂)
          (.and (.eq p0₁ p0₂)
            (.and (.eq nm₁ nm₂) (.eq anc₁ anc₂))))] := by
  refine v0_dfsUpDecomp_elim sT pT vsT modeT s0₁ c₁ p0₁ nm₁ anc₁ 0 fun om₁ _ => ?_
  refine v0WL (Γ := [dfsUpDecompForm sT pT vsT modeT s0₂ c₂ p0₂ nm₂ anc₂,
      .eq sT (.mul s0₁ (numConst 8)), .lt p0₁ s0₁,
      .eq pT (.add (.mul c₁ s0₁) p0₁), .lt anc₁ (dfsCube s0₁),
      .eq vsT (.add (.mul (.var om₁) (dfsCube s0₁)) anc₁),
      maskAddModeForm modeT c₁ (.var om₁) nm₁]) ?_ (by v0m)
  refine v0_dfsUpDecomp_elim sT pT vsT modeT s0₂ c₂ p0₂ nm₂ anc₂ om₁ fun om₂ _ => ?_
  -- `s0₁ = s0₂` from `sT = s0₁ * 8` and `sT = s0₂ * 8`
  refine v0Cut1 (.eq s0₁ s0₂)
    (v0Arith2 (.eq sT (.mul s0₁ (numConst 8))) (.eq sT (.mul s0₂ (numConst 8))) (.eq s0₁ s0₂)
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        rw [evalLen_numConst] at h1 h2; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  -- `c₁ = c₂ ∧ p0₁ = p0₂` via `v0_divMod_unique` on `s0₁`
  refine v0Cut1 (.lt p0₂ s0₁)
    (v0Arith2 (.lt p0₂ s0₂) (.eq s0₁ s0₂) (.lt p0₂ s0₁) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.add (.mul c₁ s0₁) p0₁) (.add (.mul c₂ s0₁) p0₂))
    (v0Arith3 (.eq s0₁ s0₂) (.eq pT (.add (.mul c₁ s0₁) p0₁)) (.eq pT (.add (.mul c₂ s0₂) p0₂))
      (.eq (.add (.mul c₁ s0₁) p0₁) (.add (.mul c₂ s0₁) p0₂))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
        rw [← h1] at h3; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.and (.eq c₁ c₂) (.eq p0₁ p0₂))
    (v0_divMod_unique c₁ p0₁ c₂ p0₂ s0₁) (by v0m) ?_
  refine v0AndL _ _ ?_
  -- `om₁ = om₂ ∧ anc₁ = anc₂` via `v0_divMod_unique` on `dfsCube s0₁`
  refine v0Cut1 (.lt anc₂ (dfsCube s0₁))
    (v0Arith2 (.lt anc₂ (dfsCube s0₂)) (.eq s0₁ s0₂) (.lt anc₂ (dfsCube s0₁)) rfl rfl rfl
      (fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 ⊢
        rw [← h2] at h1; exact h1)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.add (.mul (.var om₁) (dfsCube s0₁)) anc₁)
      (.add (.mul (.var om₂) (dfsCube s0₁)) anc₂))
    (v0Arith3 (.eq s0₁ s0₂)
      (.eq vsT (.add (.mul (.var om₁) (dfsCube s0₁)) anc₁))
      (.eq vsT (.add (.mul (.var om₂) (dfsCube s0₂)) anc₂))
      (.eq (.add (.mul (.var om₁) (dfsCube s0₁)) anc₁)
        (.add (.mul (.var om₂) (dfsCube s0₁)) anc₂))
      rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 h3 ⊢
        rw [← h1] at h3; omega)
      (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.and (.eq (.var om₁) (.var om₂)) (.eq anc₁ anc₂))
    (v0_divMod_unique (.var om₁) anc₁ (.var om₂) anc₂ (dfsCube s0₁)) (by v0m) ?_
  refine v0AndL _ _ ?_
  -- `nm₁ = nm₂` via `sameArithShapeEnv_maskAddMode` + `v0_maskAddMode_fun`
  let A : List SigmaB0Form := [.eq c₁ c₂, .eq (.var om₁) (.var om₂)]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl
  have hRewM : V0ExtProof (A ++ [maskAddModeForm modeT c₂ (.var om₂) nm₂])
      [maskAddModeForm modeT c₁ (.var om₁) nm₂] :=
    (v0ShapeEqCond A hA _ _
      (sameArithShapeEnv_maskAddMode
        (fun _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
        (fun _ _ _ => rfl))).1
  refine v0CutW (maskAddModeForm modeT c₁ (.var om₁) nm₂) hRewM (by v0m) ?_
  refine v0CutW (.eq nm₁ nm₂)
    (v0_maskAddMode_fun modeT c₁ (.var om₁) nm₁ nm₂) (by v0m) ?_
  exact .andR _ _ (v0W (.ax (.eq s0₁ s0₂)) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (.eq c₁ c₂)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (.eq p0₁ p0₂)) (by v0m) (by v0m))
        (.andR _ _ (v0W (.ax (.eq nm₁ nm₂)) (by v0m) (by v0m))
          (v0W (.ax (.eq anc₁ anc₂)) (by v0m) (by v0m)))))

/-- Two-variable bounded existential `∃ v₁ < b₁, ∃ v₂ < b₂, F (.var v₁) (.var v₂)` with fresh
bound variables strictly above `base` and `b₁, b₂`. -/
def dfsBEx2 (base : Nat) (b₁ b₂ : NumTerm) (F : NumTerm → NumTerm → SigmaB0Form) : SigmaB0Form :=
  let v₁ := max base (max b₁.maxVar b₂.maxVar) + 1
  let v₂ := v₁ + 1
  .bEx v₁ b₁ (.bEx v₂ b₂ (F (.var v₁) (.var v₂)))

/-- `dfsBEx2` preserves absence of string variable `Z`. -/
theorem dfsBEx2_hasStrVar (base : Nat) (b₁ b₂ : NumTerm) (F : NumTerm → NumTerm → SigmaB0Form)
    (Z : Nat) (hb1 : b₁.hasStrVar Z = false) (hb2 : b₂.hasStrVar Z = false)
    (hF : ∀ v₁ v₂, (F (.var v₁) (.var v₂)).hasStrVar Z = false) :
    (dfsBEx2 base b₁ b₂ F).hasStrVar Z = false := by
  dsimp only [dfsBEx2, SigmaB0Form.hasStrVar]
  simp [hb1, hb2, hF]

/-- `SameArithShapeEnv` congruence for `dfsBEx2`. -/
theorem sameArithShapeEnv_dfsBEx2 {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    {base₁ base₂ : Nat} {b1₁ b2₁ b1₂ b2₂ : NumTerm}
    {F₁ F₂ : NumTerm → NumTerm → SigmaB0Form}
    (hb1 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L b1₁ = evalSub sub₂ ρ L b1₂)
    (hb2 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L b2₁ = evalSub sub₂ ρ L b2₂)
    (hF : ∀ {s₁ s₂ : Nat → NumTerm} {x₁ y₁ x₂ y₂ : NumTerm},
      (∀ z ≤ base₁, s₁ z = sub₁ z) →
      (∀ z ≤ base₂, s₂ z = sub₂ z) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
      SameArithShapeEnv C s₁ s₂ (F₁ x₁ y₁) (F₂ x₂ y₂)) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsBEx2 base₁ b1₁ b2₁ F₁)
      (dfsBEx2 base₂ b1₂ b2₂ F₂) := by
  let u1 := max base₁ (max b1₁.maxVar b2₁.maxVar) + 1; let w1 := u1 + 1
  let u2 := max base₂ (max b1₂.maxVar b2₂.maxVar) + 1; let w2 := u2 + 1
  refine ⟨hb1, fun tx => ⟨fun ρ L hC => ?_, fun ty => ?_⟩⟩
  · have e1 := evalSub_congr_maxVar (updateEnv sub₁ u1 tx) sub₁ ρ L b2₁ fun z hz => by
      rw [updateEnv_ne _ _ (by omega)]
    have e2 := evalSub_congr_maxVar (updateEnv sub₂ u2 tx) sub₂ ρ L b2₂ fun z hz => by
      rw [updateEnv_ne _ _ (by omega)]
    rw [e1, e2]; exact hb2 ρ L hC
  · exact hF
      (fun z hz => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun z hz => by rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv sub₁ u1 tx) w1 ty u1).evalLen _ _ =
          (updateEnv (updateEnv sub₂ u2 tx) w2 ty u2).evalLen _ _
        rw [updateEnv_ne _ _ (by omega), updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_same])
      (fun _ _ _ => by
        show (updateEnv (updateEnv sub₁ u1 tx) w1 ty w1).evalLen _ _ =
          (updateEnv (updateEnv sub₂ u2 tx) w2 ty w2).evalLen _ _
        rw [updateEnv_same, updateEnv_same])

/-- Introduces `dfsBEx2 base b₁ b₂ F` from arbitrary witness terms `t₁, t₂`. -/
def v0_dfsBEx2_intro (base : Nat) (b₁ b₂ t₁ t₂ : NumTerm)
    (F : NumTerm → NumTerm → SigmaB0Form)
    (hF : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {x₁ y₁ x₂ y₂ : NumTerm},
      (∀ z ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
      SameArithShapeEnv C s₁ s₂ (F x₁ y₁) (F x₂ y₂)) :
    V0ExtProof [.lt t₁ b₁, .lt t₂ b₂, F t₁ t₂] [dfsBEx2 base b₁ b₂ F] := by
  let v₁ := max base (max b₁.maxVar b₂.maxVar) + 1
  let v₂ := v₁ + 1
  dsimp only [dfsBEx2]
  refine v0LetTerm t₁ (max v₂ (max t₁.maxVar t₂.maxVar) + 1) fun a₁ ha₁ => ?_
  refine v0LetTerm t₂ a₁ fun a₂ ha₂ => ?_
  let A : List SigmaB0Form := [.eq (.var a₁) t₁, .eq (.var a₂) t₂]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_cons.mp hγ with rfl | h2
    · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl
  have hRew : V0ExtProof (A ++ [F t₁ t₂]) [F (.var a₁) (.var a₂)] :=
    (v0ShapeEqCond A hA _ _
      (hF (fun _ _ _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm))).1
  refine v0CutW (F (.var a₁) (.var a₂)) hRew (by v0m) ?_
  refine v0Cut1 (.lt (.var a₁) b₁)
    (v0Arith2 (.eq (.var a₁) t₁) (.lt t₁ b₁) (.lt (.var a₁) b₁) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var a₂) b₂)
    (v0Arith2 (.eq (.var a₂) t₂) (.lt t₂ b₂) (.lt (.var a₂) b₂) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0BExWit v₁ b₁ (.var a₁)
    (.bEx v₂ b₂ (F (.var v₁) (.var v₂)))
    (.bEx v₂ b₂ (F (.var a₁) (.var v₂)))
    ⟨fun ρ L _ => evalSub_upd_fresh v₁ (t := b₂) (by omega) (.var a₁) ρ L,
     fun sy => hF
      (fun z hz _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var v₁ (.var a₁)) v₂ sy v₁).evalLen _ _ =
          (updateEnv NumTerm.var v₂ sy a₁).evalLen _ _
        rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv NumTerm.var v₁ (.var a₁)) v₂ sy v₂).evalLen _ _ =
          (updateEnv NumTerm.var v₂ sy v₂).evalLen _ _
        rw [updateEnv_same, updateEnv_same])⟩
    (v0W (.ax (.lt (.var a₁) b₁)) (by v0m) (by v0m)) ?_
  exact v0BExWit v₂ b₂ (.var a₂)
    (F (.var a₁) (.var v₂))
    (F (.var a₁) (.var a₂))
    (hF
      (fun z hz _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv NumTerm.var v₂ (.var a₂) a₁).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega)]; rfl)
      (fun _ _ _ => by
        show (updateEnv NumTerm.var v₂ (.var a₂) v₂).evalLen _ _ = _
        rw [updateEnv_same]; rfl))
    (v0W (.ax (.lt (.var a₂) b₂)) (by v0m) (by v0m))
    (v0W (.ax (F (.var a₁) (.var a₂))) (by v0m) (by v0m))

/-- Eliminates `dfsBEx2 base b₁ b₂ F` into fresh `x₁, x₂` above `bound` and `base`. -/
def v0_dfsBEx2_elim {Γ Δ : List SigmaB0Form} (base : Nat) (b₁ b₂ : NumTerm)
    (F : NumTerm → NumTerm → SigmaB0Form) (bound : Nat)
    (hF : ∀ {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {x₁ y₁ x₂ y₂ : NumTerm},
      (∀ z ≤ base, ∀ ρ L, satArithList C ρ L → (s₁ z).evalLen ρ L = (s₂ z).evalLen ρ L) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂) →
      (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) →
      SameArithShapeEnv C s₁ s₂ (F x₁ y₁) (F x₂ y₂))
    (h : ∀ x₁ x₂ : Nat, base < x₁ → bound < x₁ → x₁ < x₂ →
      V0ExtProof (.lt (.var x₁) b₁ :: .lt (.var x₂) b₂ :: F (.var x₁) (.var x₂) :: Γ) Δ) :
    V0ExtProof (dfsBEx2 base b₁ b₂ F :: Γ) Δ := by
  let v₁ := max base (max b₁.maxVar b₂.maxVar) + 1
  let v₂ := v₁ + 1
  dsimp only [dfsBEx2]
  refine v0BExElimBnd v₁ b₁ _ (max bound v₂ + 1)
    (fun x₁ => .bEx v₂ b₂ (F (.var x₁) (.var v₂)))
    (fun x₁ _ => ⟨fun ρ L _ => evalSub_upd_fresh v₁ (t := b₂) (by omega) (.var x₁) ρ L,
      fun sy => hF
        (fun z hz _ _ _ => by
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by
          show (updateEnv (updateEnv NumTerm.var v₁ (.var x₁)) v₂ sy v₁).evalLen _ _ =
            (updateEnv NumTerm.var v₂ sy x₁).evalLen _ _
          rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by
          show (updateEnv (updateEnv NumTerm.var v₁ (.var x₁)) v₂ sy v₂).evalLen _ _ =
            (updateEnv NumTerm.var v₂ sy v₂).evalLen _ _
          rw [updateEnv_same, updateEnv_same])⟩)
    fun x₁ hx₁ => v0SwapL _ _ ?_
  refine v0BExElimBnd v₂ b₂ _ (x₁ + 1)
    (fun x₂ => F (.var x₁) (.var x₂))
    (fun x₂ _ => hF
      (fun z hz _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv NumTerm.var v₂ (.var x₂) x₁).evalLen _ _ = _
        rw [updateEnv_ne _ _ (by omega)]; rfl)
      (fun _ _ _ => by
        show (updateEnv NumTerm.var v₂ (.var x₂) v₂).evalLen _ _ = _
        rw [updateEnv_same]; rfl))
    fun x₂ hx₂ => ?_
  exact v0WL (h x₁ x₂ (by omega) (by omega) (by omega)) (by v0m)

/-- Guard for upward self-loop states (`s ≤ 1`, `s ≤ p`, `s^3 ≤ vs`, or `s % 8 ≠ 0`). -/
def dfsUpGuardBad (spec : BFVSpec) (sT pT vsT : NumTerm) : SigmaB0Form :=
  .or (.le sT .one)
    (.or (.le sT pT)
      (.or (.le (dfsCube sT) vsT)
        (dfsBEx2 (max (bfvBMax spec) sT.maxVar) (walkQ spec) (numConst 8)
          fun q8 r8 => .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8)))))

/-- `dfsUpGuardBad` preserves absence of string variable `Z`. -/
theorem dfsUpGuardBad_hasStrVar (spec : BFVSpec) (Z : Nat) (sT pT vsT : NumTerm)
    (hZ : spec.hasStrVar Z = false)
    (hs : sT.hasStrVar Z = false) (hp : pT.hasStrVar Z = false) (hvs : vsT.hasStrVar Z = false) :
    (dfsUpGuardBad spec sT pT vsT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  dsimp only [dfsUpGuardBad, dfsCube, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ (numConst_hasStrVar Z 8) fun _ _ => by
    dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hs, numConst_hasStrVar]]
  simp [hs, hp, hvs]

/-- `SameArithShapeEnv` congruence for `dfsUpGuardBad`. -/
theorem sameArithShapeEnv_dfsUpGuardBad {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) {st₁ pt₁ vst₁ st₂ pt₂ vst₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsUpGuardBad spec st₁ pt₁ vst₁)
      (dfsUpGuardBad spec st₂ pt₂ vst₂) := by
  have hT := walkTerms_maxVar_le spec
  refine ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L st₁ ≤ 1 ↔ evalSub sub₂ ρ L st₂ ≤ 1; rw [hs ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L st₁ ≤ evalSub sub₁ ρ L pt₁ ↔
        evalSub sub₂ ρ L st₂ ≤ evalSub sub₂ ρ L pt₂
      rw [hs ρ L hC, hp ρ L hC],
    ⟨fun ρ L hC => by
      show evalSub sub₁ ρ L st₁ * (evalSub sub₁ ρ L st₁ * evalSub sub₁ ρ L st₁) ≤
          evalSub sub₁ ρ L vst₁ ↔
        evalSub sub₂ ρ L st₂ * (evalSub sub₂ ρ L st₂ * evalSub sub₂ ρ L st₂) ≤
          evalSub sub₂ ρ L vst₂
      rw [hs ρ L hC, hvs ρ L hC],
    sameArithShapeEnv_dfsBEx2
      (fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
        hSpec y (by omega) ρ L hC)
      (fun _ L _ => (evalLen_numConst 8 _ L).trans (evalLen_numConst 8 _ L).symm)
      (fun {s₁ s₂ x₁ y₁ x₂ y₂} hs1 hs2 hx hy => ⟨fun ρ L hC => by
          show 0 < evalSub s₁ ρ L y₁ ↔ 0 < evalSub s₂ ρ L y₂; rw [hy ρ L hC],
        fun ρ L hC => by
          have us1 := evalSub_congr_maxVar s₁ sub₁ ρ L st₁ fun z hz => by rw [hs1 z (by omega)]
          have us2 := evalSub_congr_maxVar s₂ sub₂ ρ L st₂ fun z hz => by rw [hs2 z (by omega)]
          have c8_1 : evalSub s₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          have c8_2 : evalSub s₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
          show evalSub s₁ ρ L st₁ = evalSub s₁ ρ L x₁ * evalSub s₁ ρ L (numConst 8) + evalSub s₁ ρ L y₁ ↔
            evalSub s₂ ρ L st₂ = evalSub s₂ ρ L x₂ * evalSub s₂ ρ L (numConst 8) + evalSub s₂ ρ L y₂
          rw [us1, us2, c8_1, c8_2, hs ρ L hC, hx ρ L hC, hy ρ L hC]⟩)⟩⟩⟩

private def v0_dfsUpGuard_dichotomy {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (sT pT vsT : NumTerm) (bound : Nat)
    (hsLt : .lt sT (walkQ spec) ∈ Γ)
    (hBad : V0ExtProof (dfsUpGuardBad spec sT pT vsT :: Γ) Δ)
    (hGood : ∀ s0 : Nat, bound < s0 →
      V0ExtProof (.lt .one sT :: .lt pT sT :: .lt vsT (dfsCube sT) ::
        .lt (.var s0) (walkQ spec) :: .eq sT (.mul (.var s0) (numConst 8)) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0ArithOr (.le sT .one) (.lt .one sT) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.lt_or_ge 1 (sT.evalLen ρ L)).symm.imp decide_eq_true decide_eq_true) ?_ ?_
  · refine v0Cut1 (dfsUpGuardBad spec sT pT vsT)
      (.orR₁ _ _ (v0W (.ax (.le sT .one)) (by v0m) (by v0m))) ?_
    exact v0WL hBad (v0MemCons (.head _) fun _ hx => .tail _ (.tail _ hx))
  · refine v0ArithOr (.le sT pT) (.lt pT sT) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom]
        exact (Nat.lt_or_ge (pT.evalLen ρ L) (sT.evalLen ρ L)).symm.imp
          decide_eq_true decide_eq_true) ?_ ?_
    · refine v0Cut1 (dfsUpGuardBad spec sT pT vsT)
        (.orR₂ _ _ (.orR₁ _ _ (v0W (.ax (.le sT pT)) (by v0m) (by v0m)))) ?_
      exact v0WL hBad (v0MemCons (.head _) fun _ hx => .tail _ (.tail _ (.tail _ hx)))
    · refine v0ArithOr (.le (dfsCube sT) vsT) (.lt vsT (dfsCube sT)) rfl rfl
        (fun ρ L => by
          simp only [satArithAtom]
          exact (Nat.lt_or_ge (vsT.evalLen ρ L) ((dfsCube sT).evalLen ρ L)).symm.imp
            decide_eq_true decide_eq_true) ?_ ?_
      · refine v0Cut1 (dfsUpGuardBad spec sT pT vsT)
          (.orR₂ _ _ (.orR₂ _ _ (.orR₁ _ _ (v0W (.ax (.le (dfsCube sT) vsT)) (by v0m) (by v0m))))) ?_
        exact v0WL hBad (v0MemCons (.head _) fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ hx))))
      · refine v0Cut1 (.lt sT (.mul (walkQ spec) (numConst 8)))
          (v0Arith1 (.lt sT (walkQ spec)) (.lt sT (.mul (walkQ spec) (numConst 8))) rfl rfl
            (fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
              rw [evalLen_numConst]; omega)
            (.tail _ (.tail _ (.tail _ hsLt))) (by v0m)) ?_
        -- Decode `sT = s0 * 8 + rs` via `v0_pair_decode` + `v0_dfsBEx2_elim`
        let baseG := max (bfvBMax spec) sT.maxVar
        let s00 := max sT.maxVar (max (walkQ spec).maxVar (numConst 8).maxVar) + 1
        let rs0 := s00 + 1
        refine v0CutW (.bEx s00 (walkQ spec) (.bEx rs0 (numConst 8)
            (.eq sT (.add (.mul (.var s00) (numConst 8)) (.var rs0)))))
          (v0_pair_decode sT (walkQ spec) (numConst 8)) (by v0m) ?_
        refine v0BExElimBnd s00 (walkQ spec) _ (max bound rs0 + 1)
          (fun s0 => .bEx rs0 (numConst 8) (.eq sT (.add (.mul (.var s0) (numConst 8)) (.var rs0))))
          (fun s0 _ => ⟨fun _ L _ => (evalLen_numConst 8 _ L).trans (evalLen_numConst 8 _ L).symm,
            fun srs ρ L _ => by
              let eL := updateEnv (updateEnv NumTerm.var s00 (.var s0)) rs0 srs
              let eR := updateEnv NumTerm.var rs0 srs
              have hsE := evalSub_congr_maxVar eL eR ρ L sT fun y hy => by
                dsimp only [eL, eR]
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                    updateEnv_ne _ _ (by omega)]
              have c8L : evalSub eL ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
              have c8R : evalSub eR ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
              show evalSub eL ρ L sT =
                  (eL s00).evalLen ρ L * evalSub eL ρ L (numConst 8) + (eL rs0).evalLen ρ L ↔
                evalSub eR ρ L sT =
                  (eR s0).evalLen ρ L * evalSub eR ρ L (numConst 8) + (eR rs0).evalLen ρ L
              dsimp only [eL, eR] at hsE ⊢
              rw [hsE, c8L, c8R, updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_same,
                  updateEnv_ne _ _ (by omega), updateEnv_same]⟩)
          fun s0 hs0 => v0SwapL _ _ ?_
        refine v0BExElimBnd rs0 (numConst 8) _ (s0 + 1)
          (fun rs => .eq sT (.add (.mul (.var s0) (numConst 8)) (.var rs)))
          (fun rs _ ρ L _ => by
            have hsE := evalSub_upd_fresh rs0 (t := sT) (by omega) (.var rs) ρ L
            have c8L : evalSub (updateEnv NumTerm.var rs0 (.var rs)) ρ L (numConst 8) = 8 :=
              evalLen_numConst 8 _ L
            have c8R : evalSub NumTerm.var ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
            show evalSub (updateEnv NumTerm.var rs0 (.var rs)) ρ L sT =
                (updateEnv NumTerm.var rs0 (.var rs) s0).evalLen ρ L *
                  evalSub (updateEnv NumTerm.var rs0 (.var rs)) ρ L (numConst 8) +
                  (updateEnv NumTerm.var rs0 (.var rs) rs0).evalLen ρ L ↔
              evalSub NumTerm.var ρ L sT =
                (NumTerm.var s0).evalLen ρ L * evalSub NumTerm.var ρ L (numConst 8) +
                  (NumTerm.var rs).evalLen ρ L
            rw [hsE, c8L, c8R, updateEnv_ne _ _ (by omega), updateEnv_same]; rfl)
          fun rs hrs => ?_
        refine v0ArithOr (.eq (.var rs) .zero) (.lt .zero (.var rs)) rfl rfl
          (fun ρ L => by
            simp only [satArithAtom, NumTerm.evalLen]
            exact (Nat.eq_zero_or_pos (ρ rs)).imp decide_eq_true decide_eq_true) ?_ ?_
        · refine v0Cut1 (.eq sT (.mul (.var s0) (numConst 8)))
            (v0Arith2 (.eq (.var rs) .zero)
              (.eq sT (.add (.mul (.var s0) (numConst 8)) (.var rs)))
              (.eq sT (.mul (.var s0) (numConst 8)))
              rfl rfl rfl
              (fun _ _ h1 h2 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (by v0m) (by v0m) (by v0m)) ?_
          exact v0WL (hGood s0 (by omega))
            (v0MemCons (by v0m)
              (v0MemCons (by v0m)
                (v0MemCons (by v0m)
                  (v0MemCons (by v0m)
                    (v0MemCons (.head _)
                      fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                        (.tail _ (.tail _ (.tail _ hφ)))))))))))))
        · have hEx2 : V0ExtProof
              [.lt (.var s0) (walkQ spec), .lt (.var rs) (numConst 8),
               .and (.lt .zero (.var rs)) (.eq sT (.add (.mul (.var s0) (numConst 8)) (.var rs)))]
              [dfsBEx2 baseG (walkQ spec) (numConst 8)
                fun q8 r8 => .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8))] :=
            v0_dfsBEx2_intro baseG (walkQ spec) (numConst 8) (.var s0) (.var rs)
              (fun q8 r8 => .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8)))
              fun {C s₁ s₂ x₁ y₁ x₂ y₂} hsE hx hy => ⟨fun ρ L hC => by
                show 0 < evalSub s₁ ρ L y₁ ↔ 0 < evalSub s₂ ρ L y₂; rw [hy ρ L hC],
               fun ρ L hC => by
                have us := evalSub_congr_maxVar s₁ s₂ ρ L sT fun z hz => hsE z (by omega) ρ L hC
                have c8_1 : evalSub s₁ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
                have c8_2 : evalSub s₂ ρ L (numConst 8) = 8 := evalLen_numConst 8 _ L
                show evalSub s₁ ρ L sT = evalSub s₁ ρ L x₁ * evalSub s₁ ρ L (numConst 8) + evalSub s₁ ρ L y₁ ↔
                  evalSub s₂ ρ L sT = evalSub s₂ ρ L x₂ * evalSub s₂ ρ L (numConst 8) + evalSub s₂ ρ L y₂
                rw [us, c8_1, c8_2, hx ρ L hC, hy ρ L hC]⟩
          refine v0Cut1 (.and (.lt .zero (.var rs))
              (.eq sT (.add (.mul (.var s0) (numConst 8)) (.var rs))))
            (.andR _ _
              (v0W (.ax (.lt .zero (.var rs))) (by v0m) (by v0m))
              (v0W (.ax (.eq sT (.add (.mul (.var s0) (numConst 8)) (.var rs)))) (by v0m) (by v0m))) ?_
          refine v0CutW (dfsBEx2 baseG (walkQ spec) (numConst 8)
              fun q8 r8 => .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8)))
            hEx2 (by v0m) ?_
          refine v0Cut1 (dfsUpGuardBad spec sT pT vsT)
            (.orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (v0W (.ax (dfsBEx2 baseG (walkQ spec) (numConst 8)
              fun q8 r8 => .and (.lt .zero r8) (.eq sT (.add (.mul q8 (numConst 8)) r8))))
              (by v0m) (by v0m))))) ?_
          exact v0WL hBad
            (v0MemCons (.head _)
              fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hφ)))))))))))

private def v0_dfsUpGuard_contra {Δ : List SigmaB0Form} (spec : BFVSpec)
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
        rw [evalLen_numConst] at h2 h3 h4; omega)
    (by v0m) v0MemNil

/-- Inner step-outcome formula inside `dfsUpAt` for decomposed `(s0T, cT, p0T, nmT, ancT)`. -/
def dfsUpStepCase (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT s0T cT p0T nmT ancT : NumTerm) : SigmaB0Form :=
  .or (.and (.lt cT (numConst 6))
         (.or (.and (.lt nmT (numConst 512))
                    (.eq vT (dfsPack spec sT (.add pT s0T)
                      (.add (.mul nmT (dfsCube s0T)) ancT) .zero)))
              (.and (.le (numConst 512) nmT) (.eq vT uT))))
      (.and (.le (numConst 6) cT)
         (dfsPopGateAt spec W_walk kT vT s0T p0T ancT nmT))

/-- Combined decomposition + step body inside `dfsUpAt`. -/
def dfsUpInnerBody (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) : SigmaB0Form :=
  .and (dfsUpDecompForm sT pT vsT modeT s0T cT p0T nmT ancT)
       (dfsUpStepCase spec W_walk kT uT vT sT pT s0T cT p0T nmT ancT)

/-- `SameArithShapeEnv` congruence for `dfsUpInnerBody`. -/
theorem sameArithShapeEnv_dfsUpInnerBody {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ s0₁ ct₁ p0₁ nm₁ an₁
     k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ s0₂ ct₂ p0₂ nm₂ an₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂)
    (hs0 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L s0₁ = evalSub sub₂ ρ L s0₂)
    (hc : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L ct₁ = evalSub sub₂ ρ L ct₂)
    (hp0 : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L p0₁ = evalSub sub₂ ρ L p0₂)
    (hnm : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L nm₁ = evalSub sub₂ ρ L nm₂)
    (han : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L an₁ = evalSub sub₂ ρ L an₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsUpInnerBody spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ s0₁ ct₁ p0₁ nm₁ an₁)
      (dfsUpInnerBody spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ s0₂ ct₂ p0₂ nm₂ an₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ3 : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsQ3 spec) = evalSub sub₂ ρ L (dfsQ3 spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨sameArithShapeEnv_dfsUpDecomp hs hp hvs hmd hs0 hc hp0 hnm han,
    ⟨⟨fun ρ L hC => by
        have c6_1 : evalSub sub₁ ρ L (numConst 6) = 6 := evalLen_numConst 6 _ L
        have c6_2 : evalSub sub₂ ρ L (numConst 6) = 6 := evalLen_numConst 6 _ L
        show evalSub sub₁ ρ L ct₁ < evalSub sub₁ ρ L (numConst 6) ↔
          evalSub sub₂ ρ L ct₂ < evalSub sub₂ ρ L (numConst 6)
        rw [c6_1, c6_2, hc ρ L hC],
      ⟨⟨fun ρ L hC => by
          have c1 : evalSub sub₁ ρ L (numConst 512) = 512 := evalLen_numConst 512 _ L
          have c2 : evalSub sub₂ ρ L (numConst 512) = 512 := evalLen_numConst 512 _ L
          show evalSub sub₁ ρ L nm₁ < evalSub sub₁ ρ L (numConst 512) ↔
            evalSub sub₂ ρ L nm₂ < evalSub sub₂ ρ L (numConst 512)
          rw [c1, c2, hnm ρ L hC],
        fun ρ L hC => by
          have c3_1 : evalSub sub₁ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
          have c3_2 : evalSub sub₂ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
          show evalSub sub₁ ρ L v₁ =
              (((evalSub sub₁ ρ L st₁ * evalSub sub₁ ρ L (walkQ spec) +
                  (evalSub sub₁ ρ L pt₁ + evalSub sub₁ ρ L s0₁)) *
                evalSub sub₁ ρ L (dfsQ3 spec) +
                (evalSub sub₁ ρ L nm₁ *
                  (evalSub sub₁ ρ L s0₁ * (evalSub sub₁ ρ L s0₁ * evalSub sub₁ ρ L s0₁)) +
                  evalSub sub₁ ρ L an₁)) *
                evalSub sub₁ ρ L (numConst 3) + 0) ↔
            evalSub sub₂ ρ L v₂ =
              (((evalSub sub₂ ρ L st₂ * evalSub sub₂ ρ L (walkQ spec) +
                  (evalSub sub₂ ρ L pt₂ + evalSub sub₂ ρ L s0₂)) *
                evalSub sub₂ ρ L (dfsQ3 spec) +
                (evalSub sub₂ ρ L nm₂ *
                  (evalSub sub₂ ρ L s0₂ * (evalSub sub₂ ρ L s0₂ * evalSub sub₂ ρ L s0₂)) +
                  evalSub sub₂ ρ L an₂)) *
                evalSub sub₂ ρ L (numConst 3) + 0)
          rw [hv ρ L hC, hs ρ L hC, hQ ρ L hC, hp ρ L hC, hs0 ρ L hC,
              hQ3 ρ L hC, hnm ρ L hC, han ρ L hC, c3_1, c3_2]⟩,
       ⟨fun ρ L hC => by
          have c1 : evalSub sub₁ ρ L (numConst 512) = 512 := evalLen_numConst 512 _ L
          have c2 : evalSub sub₂ ρ L (numConst 512) = 512 := evalLen_numConst 512 _ L
          show evalSub sub₁ ρ L (numConst 512) ≤ evalSub sub₁ ρ L nm₁ ↔
            evalSub sub₂ ρ L (numConst 512) ≤ evalSub sub₂ ρ L nm₂
          rw [c1, c2, hnm ρ L hC],
        fun ρ L hC => by
          show evalSub sub₁ ρ L v₁ = evalSub sub₁ ρ L u₁ ↔
            evalSub sub₂ ρ L v₂ = evalSub sub₂ ρ L u₂
          rw [hv ρ L hC, hu ρ L hC]⟩⟩⟩,
     ⟨fun ρ L hC => by
        have c6_1 : evalSub sub₁ ρ L (numConst 6) = 6 := evalLen_numConst 6 _ L
        have c6_2 : evalSub sub₂ ρ L (numConst 6) = 6 := evalLen_numConst 6 _ L
        show evalSub sub₁ ρ L (numConst 6) ≤ evalSub sub₁ ρ L ct₁ ↔
          evalSub sub₂ ρ L (numConst 6) ≤ evalSub sub₂ ρ L ct₂
        rw [c6_1, c6_2, hc ρ L hC],
      sameArithShapeEnv_dfsPopGateAt spec W_walk hSpec hk hv hs0 hp0 han hnm⟩⟩⟩

private def dfsUpBase (spec : BFVSpec) (kT uT vT sT pT vsT modeT : NumTerm) : Nat :=
  max (bfvBMax spec)
    (max kT.maxVar (max uT.maxVar (max vT.maxVar
      (max sT.maxVar (max pT.maxVar (max vsT.maxVar modeT.maxVar))))))

/-- Upward (`1 ≤ mode < 3`) transition sub-formula from `uT = dfsPack(sT, pT, vsT, modeT)` to `vT`. -/
def dfsUpAt (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm) : SigmaB0Form :=
  let b0 := dfsUpBase spec kT uT vT sT pT vsT modeT
  .or (.and (dfsUpGuardBad spec sT pT vsT) (.eq vT uT))
      (.and (.and (.lt .one sT) (.and (.lt pT sT) (.lt vsT (dfsCube sT))))
        (dfsBEx2 b0 (walkQ spec) (numConst 8) fun s0 c =>
          dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
            dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
              (dfsQ3 spec) .one fun anc _ =>
              dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc))

/-- `dfsUpAt` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsUpAt_hasStrVar (spec : BFVSpec) (W_walk Z : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hu : uT.hasStrVar Z = false) (hv : vT.hasStrVar Z = false)
    (hs : sT.hasStrVar Z = false) (hp : pT.hasStrVar Z = false)
    (hvs : vsT.hasStrVar Z = false) (hm : modeT.hasStrVar Z = false) :
    (dfsUpAt spec W_walk kT uT vT sT pT vsT modeT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  have hQ3 : (dfsQ3 spec).hasStrVar Z = false := (dfsTerms_hasStrVar spec Z hZ).1
  dsimp only [dfsUpAt, SigmaB0Form.hasStrVar]
  rw [dfsUpGuardBad_hasStrVar spec Z sT pT vsT hZ hs hp hvs]
  rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ (numConst_hasStrVar Z 8) fun s0 c => by
    rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ (numConst_hasStrVar Z 1024) fun p0 nm => by
      rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ3 rfl fun anc _ => by
        dsimp only [dfsUpInnerBody, dfsUpStepCase, dfsPack, dfsCube,
          SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        rw [dfsUpDecompForm_hasStrVar sT pT vsT modeT _ _ _ _ _ Z
              hs hp hvs hm rfl rfl rfl rfl rfl,
            dfsPopGateAt_hasStrVar spec W_walk Z kT vT _ _ _ _ hZ hne hk hv rfl rfl rfl rfl]
        simp [hQ, hQ3, hu, hv, hs, hp, numConst_hasStrVar]]]]
  dsimp only [dfsCube, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hu, hv, hs, hp, hvs]

/-- `SameArithShapeEnv` congruence for `dfsUpAt`. -/
theorem sameArithShapeEnv_dfsUpAt {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsUpAt spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ md₁)
      (dfsUpAt spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ md₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  let b1 := dfsUpBase spec k₁ u₁ v₁ st₁ pt₁ vst₁ md₁
  let b2 := dfsUpBase spec k₂ u₂ v₂ st₂ pt₂ vst₂ md₂
  have hb1P : bfvBMax spec ≤ b1 ∧ k₁.maxVar ≤ b1 ∧ u₁.maxVar ≤ b1 ∧ v₁.maxVar ≤ b1 ∧
      st₁.maxVar ≤ b1 ∧ pt₁.maxVar ≤ b1 ∧ vst₁.maxVar ≤ b1 ∧ md₁.maxVar ≤ b1 := by
    dsimp only [b1, dfsUpBase]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hb2P : bfvBMax spec ≤ b2 ∧ k₂.maxVar ≤ b2 ∧ u₂.maxVar ≤ b2 ∧ v₂.maxVar ≤ b2 ∧
      st₂.maxVar ≤ b2 ∧ pt₂.maxVar ≤ b2 ∧ vst₂.maxVar ≤ b2 ∧ md₂.maxVar ≤ b2 := by
    dsimp only [b2, dfsUpBase]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨⟨sameArithShapeEnv_dfsUpGuardBad spec hSpec hs hp hvs, fun ρ L hC => by
      show evalSub sub₁ ρ L v₁ = evalSub sub₁ ρ L u₁ ↔ evalSub sub₂ ρ L v₂ = evalSub sub₂ ρ L u₂
      rw [hv ρ L hC, hu ρ L hC]⟩,
   ⟨⟨fun ρ L hC => by show 1 < evalSub sub₁ ρ L st₁ ↔ 1 < evalSub sub₂ ρ L st₂; rw [hs ρ L hC],
     ⟨fun ρ L hC => by
        show evalSub sub₁ ρ L pt₁ < evalSub sub₁ ρ L st₁ ↔
          evalSub sub₂ ρ L pt₂ < evalSub sub₂ ρ L st₂
        rw [hp ρ L hC, hs ρ L hC],
      fun ρ L hC => by
        show evalSub sub₁ ρ L vst₁ <
            evalSub sub₁ ρ L st₁ * (evalSub sub₁ ρ L st₁ * evalSub sub₁ ρ L st₁) ↔
          evalSub sub₂ ρ L vst₂ <
            evalSub sub₂ ρ L st₂ * (evalSub sub₂ ρ L st₂ * evalSub sub₂ ρ L st₂)
        rw [hvs ρ L hC, hs ρ L hC]⟩⟩, ?_⟩⟩
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy =>
      hSpec y (by omega) ρ L hC)
    (fun _ L _ => (evalLen_numConst 8 _ L).trans (evalLen_numConst 8 _ L).symm)
    fun {sa₁ sa₂ s0₁ c₁ s0₂ c₂} hsa1 hsa2 hs0 hc => ?_
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sa₁ sub₁ ρ L (walkQ spec) fun y hy => by rw [hsa1 y (by omega)],
          evalSub_congr_maxVar sa₂ sub₂ ρ L (walkQ spec) fun y hy => by rw [hsa2 y (by omega)]]
      exact evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC)
    (fun _ L _ => (evalLen_numConst 1024 _ L).trans (evalLen_numConst 1024 _ L).symm)
    fun {sb₁ sb₂ p0₁ nm₁ p0₂ nm₂} hsb1 hsb2 hp0 hnm => ?_
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sb₁ sub₁ ρ L (dfsQ3 spec) fun y hy => by
            rw [hsb1 y (by omega), hsa1 y (by omega)],
          evalSub_congr_maxVar sb₂ sub₂ ρ L (dfsQ3 spec) fun y hy => by
            rw [hsb2 y (by omega), hsa2 y (by omega)]]
      exact evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC)
    (fun _ _ _ => rfl)
    fun {sc₁ sc₂ anc₁ _ anc₂ _} hsc1 hsc2 hanc _ => ?_
  have r1 (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat) :
      evalSub sc₁ ρ L t = evalSub sub₁ ρ L t :=
    evalSub_congr_maxVar sc₁ sub₁ ρ L t fun z hz => by
      rw [hsc1 z (by omega), hsb1 z (by omega), hsa1 z (by omega)]
  have r2 (t : NumTerm) (ht : t.maxVar ≤ b2) (ρ L : Nat → Nat) :
      evalSub sc₂ ρ L t = evalSub sub₂ ρ L t :=
    evalSub_congr_maxVar sc₂ sub₂ ρ L t fun z hz => by
      rw [hsc2 z (by omega), hsb2 z (by omega), hsa2 z (by omega)]
  exact sameArithShapeEnv_dfsUpInnerBody spec W_walk
    (fun y hy ρ L hC => by
      rw [hsc1 y (by omega), hsb1 y (by omega), hsa1 y (by omega),
          hsc2 y (by omega), hsb2 y (by omega), hsa2 y (by omega)]
      exact hSpec y hy ρ L hC)
    (fun ρ L hC => by rw [r1 k₁ hb1P.2.1, r2 k₂ hb2P.2.1]; exact hk ρ L hC)
    (fun ρ L hC => by rw [r1 u₁ hb1P.2.2.1, r2 u₂ hb2P.2.2.1]; exact hu ρ L hC)
    (fun ρ L hC => by rw [r1 v₁ hb1P.2.2.2.1, r2 v₂ hb2P.2.2.2.1]; exact hv ρ L hC)
    (fun ρ L hC => by rw [r1 st₁ hb1P.2.2.2.2.1, r2 st₂ hb2P.2.2.2.2.1]; exact hs ρ L hC)
    (fun ρ L hC => by rw [r1 pt₁ hb1P.2.2.2.2.2.1, r2 pt₂ hb2P.2.2.2.2.2.1]; exact hp ρ L hC)
    (fun ρ L hC => by rw [r1 vst₁ hb1P.2.2.2.2.2.2.1, r2 vst₂ hb2P.2.2.2.2.2.2.1]; exact hvs ρ L hC)
    (fun ρ L hC => by rw [r1 md₁ hb1P.2.2.2.2.2.2.2, r2 md₂ hb2P.2.2.2.2.2.2.2]; exact hmd ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sc₁ sa₁ ρ L s0₁ fun z hz => by rw [hsc1 z (by omega), hsb1 z (by omega)],
          evalSub_congr_maxVar sc₂ sa₂ ρ L s0₂ fun z hz => by rw [hsc2 z (by omega), hsb2 z (by omega)]]
      exact hs0 ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sc₁ sa₁ ρ L c₁ fun z hz => by rw [hsc1 z (by omega), hsb1 z (by omega)],
          evalSub_congr_maxVar sc₂ sa₂ ρ L c₂ fun z hz => by rw [hsc2 z (by omega), hsb2 z (by omega)]]
      exact hc ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sc₁ sb₁ ρ L p0₁ fun z hz => by rw [hsc1 z (by omega)],
          evalSub_congr_maxVar sc₂ sb₂ ρ L p0₂ fun z hz => by rw [hsc2 z (by omega)]]
      exact hp0 ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sc₁ sb₁ ρ L nm₁ fun z hz => by rw [hsc1 z (by omega)],
          evalSub_congr_maxVar sc₂ sb₂ ρ L nm₂ fun z hz => by rw [hsc2 z (by omega)]]
      exact hnm ρ L hC)
    hanc

/-- Introduces the active child-return branch of `dfsUpAt`. -/
def v0_dfsUpAt_intro_active (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT s0T cT p0T nmT ancT : NumTerm) :
    V0ExtProof [.lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
      .lt s0T (walkQ spec), .lt cT (numConst 8),
      .lt p0T (walkQ spec), .lt nmT (numConst 1024), .lt ancT (dfsQ3 spec),
      dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT ancT]
      [dfsUpAt spec W_walk kT uT vT sT pT vsT modeT] := by
  let b0 := dfsUpBase spec kT uT vT sT pT vsT modeT
  have hbP : bfvBMax spec ≤ b0 ∧ kT.maxVar ≤ b0 ∧ uT.maxVar ≤ b0 ∧ vT.maxVar ≤ b0 ∧
      sT.maxVar ≤ b0 ∧ pT.maxVar ≤ b0 ∧ vsT.maxVar ≤ b0 ∧ modeT.maxVar ≤ b0 := by
    dsimp only [b0, dfsUpBase]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  dsimp only [dfsUpAt]
  refine .orR₂ _ _ (.andR _ _
    (.andR _ _ (v0W (.ax (.lt .one sT)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (.lt pT sT)) (by v0m) (by v0m))
        (v0W (.ax (.lt vsT (dfsCube sT))) (by v0m) (by v0m)))) ?_)
  refine v0Cut1 (.lt .zero .one)
    (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  let b1 := max b0 (max s0T.maxVar cT.maxVar)
  let b2 := max b0 (max s0T.maxVar (max cT.maxVar (max p0T.maxVar nmT.maxVar)))
  -- Layer 3: `(ancT, .zero)`
  have hL3 : V0ExtProof
      [.lt ancT (dfsQ3 spec), .lt .zero .one,
       dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT ancT]
      [dfsBEx2 b2 (dfsQ3 spec) .one fun anc _ =>
        dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT anc] :=
    v0_dfsBEx2_intro b2 (dfsQ3 spec) .one ancT .zero
      (fun anc _ => dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT anc)
      fun {C s₁ s₂ x₁ _ x₂ _} hsE hx _ => by
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b2) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub s₁ ρ L t = evalSub s₂ ρ L t :=
          evalSub_congr_maxVar s₁ s₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        exact sameArithShapeEnv_dfsUpInnerBody spec W_walk
          (fun y hy => hsE y (by omega))
          (eqB kT (by omega)) (eqB uT (by omega)) (eqB vT (by omega))
          (eqB sT (by omega)) (eqB pT (by omega)) (eqB vsT (by omega))
          (eqB modeT (by omega)) (eqB s0T (by omega)) (eqB cT (by omega))
          (eqB p0T (by omega)) (eqB nmT (by omega)) hx
  refine v0CutW _ hL3 (by v0m) ?_
  -- Layer 2: `(p0T, nmT)`
  have hL2 : V0ExtProof
      [.lt p0T (walkQ spec), .lt nmT (numConst 1024),
       dfsBEx2 b2 (dfsQ3 spec) .one fun anc _ =>
         dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0T nmT anc]
      [dfsBEx2 b1 (walkQ spec) (numConst 1024) fun p0 nm =>
        dfsBEx2 (max b0 (max s0T.maxVar (max cT.maxVar (max p0.maxVar nm.maxVar))))
          (dfsQ3 spec) .one fun anc _ =>
          dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0 nm anc] :=
    v0_dfsBEx2_intro b1 (walkQ spec) (numConst 1024) p0T nmT
      (fun p0 nm =>
        dfsBEx2 (max b0 (max s0T.maxVar (max cT.maxVar (max p0.maxVar nm.maxVar))))
          (dfsQ3 spec) .one fun anc _ =>
          dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0 nm anc)
      fun {C s₁ s₂ p0₁ nm₁ p0₂ nm₂} hsE hp0 hnm => by
        have hDT := dfsTerms_maxVar_le spec
        refine sameArithShapeEnv_dfsBEx2
          (fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsQ3 spec) fun z hz =>
            hsE z (by omega) ρ L hC)
          (fun _ _ _ => rfl)
          fun {sc₁ sc₂ anc₁ _ anc₂ _} hsc1 hsc2 hanc _ => ?_
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t := by
          rw [evalSub_congr_maxVar sc₁ s₁ ρ L t fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ s₂ ρ L t fun z hz => by rw [hsc2 z (by omega)]]
          exact evalSub_congr_maxVar s₁ s₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        exact sameArithShapeEnv_dfsUpInnerBody spec W_walk
          (fun y hy ρ L hC => by
            rw [hsc1 y (by omega), hsc2 y (by omega)]
            exact hsE y (by omega) ρ L hC)
          (eqB kT (by omega)) (eqB uT (by omega)) (eqB vT (by omega))
          (eqB sT (by omega)) (eqB pT (by omega)) (eqB vsT (by omega))
          (eqB modeT (by omega)) (eqB s0T (by omega)) (eqB cT (by omega))
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ s₁ ρ L p0₁ fun z hz => by rw [hsc1 z (by omega)],
                evalSub_congr_maxVar sc₂ s₂ ρ L p0₂ fun z hz => by rw [hsc2 z (by omega)]]
            exact hp0 ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ s₁ ρ L nm₁ fun z hz => by rw [hsc1 z (by omega)],
                evalSub_congr_maxVar sc₂ s₂ ρ L nm₂ fun z hz => by rw [hsc2 z (by omega)]]
            exact hnm ρ L hC)
          hanc
  refine v0CutW _ hL2 (by v0m) ?_
  -- Layer 1: `(s0T, cT)`
  have hL1 : V0ExtProof
      [.lt s0T (walkQ spec), .lt cT (numConst 8),
       dfsBEx2 b1 (walkQ spec) (numConst 1024) fun p0 nm =>
         dfsBEx2 (max b0 (max s0T.maxVar (max cT.maxVar (max p0.maxVar nm.maxVar))))
           (dfsQ3 spec) .one fun anc _ =>
           dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0T cT p0 nm anc]
      [dfsBEx2 b0 (walkQ spec) (numConst 8) fun s0 c =>
        dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
          dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
            (dfsQ3 spec) .one fun anc _ =>
            dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc] :=
    v0_dfsBEx2_intro b0 (walkQ spec) (numConst 8) s0T cT
      (fun s0 c =>
        dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
          dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
            (dfsQ3 spec) .one fun anc _ =>
            dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc)
      fun {C sa₁ sa₂ s0₁ c₁ s0₂ c₂} hsE hs0 hc => by
        have hT := walkTerms_maxVar_le spec
        have hDT := dfsTerms_maxVar_le spec
        refine sameArithShapeEnv_dfsBEx2
          (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L (walkQ spec) fun z hz =>
            hsE z (by omega) ρ L hC)
          (fun _ L _ => (evalLen_numConst 1024 _ L).trans (evalLen_numConst 1024 _ L).symm)
          fun {sb₁ sb₂ p0₁ nm₁ p0₂ nm₂} hsb1 hsb2 hp0 hnm => ?_
        refine sameArithShapeEnv_dfsBEx2
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sb₁ sa₁ ρ L (dfsQ3 spec) fun z hz => by rw [hsb1 z (by omega)],
                evalSub_congr_maxVar sb₂ sa₂ ρ L (dfsQ3 spec) fun z hz => by rw [hsb2 z (by omega)]]
            exact evalSub_congr_maxVar sa₁ sa₂ ρ L (dfsQ3 spec) fun z hz => hsE z (by omega) ρ L hC)
          (fun _ _ _ => rfl)
          fun {sc₁ sc₂ anc₁ _ anc₂ _} hsc1 hsc2 hanc _ => ?_
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t := by
          rw [evalSub_congr_maxVar sc₁ sa₁ ρ L t fun z hz => by
                rw [hsc1 z (by omega), hsb1 z (by omega)],
              evalSub_congr_maxVar sc₂ sa₂ ρ L t fun z hz => by
                rw [hsc2 z (by omega), hsb2 z (by omega)]]
          exact evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        exact sameArithShapeEnv_dfsUpInnerBody spec W_walk
          (fun y hy ρ L hC => by
            rw [hsc1 y (by omega), hsb1 y (by omega), hsc2 y (by omega), hsb2 y (by omega)]
            exact hsE y (by omega) ρ L hC)
          (eqB kT hbP.2.1) (eqB uT hbP.2.2.1) (eqB vT hbP.2.2.2.1) (eqB sT hbP.2.2.2.2.1)
          (eqB pT hbP.2.2.2.2.2.1) (eqB vsT hbP.2.2.2.2.2.2.1) (eqB modeT hbP.2.2.2.2.2.2.2)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sa₁ ρ L s0₁ fun z hz => by
                  rw [hsc1 z (by omega), hsb1 z (by omega)],
                evalSub_congr_maxVar sc₂ sa₂ ρ L s0₂ fun z hz => by
                  rw [hsc2 z (by omega), hsb2 z (by omega)]]
            exact hs0 ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sa₁ ρ L c₁ fun z hz => by
                  rw [hsc1 z (by omega), hsb1 z (by omega)],
                evalSub_congr_maxVar sc₂ sa₂ ρ L c₂ fun z hz => by
                  rw [hsc2 z (by omega), hsb2 z (by omega)]]
            exact hc ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sb₁ ρ L p0₁ fun z hz => by rw [hsc1 z (by omega)],
                evalSub_congr_maxVar sc₂ sb₂ ρ L p0₂ fun z hz => by rw [hsc2 z (by omega)]]
            exact hp0 ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sc₁ sb₁ ρ L nm₁ fun z hz => by rw [hsc1 z (by omega)],
                evalSub_congr_maxVar sc₂ sb₂ ρ L nm₂ fun z hz => by rw [hsc2 z (by omega)]]
            exact hnm ρ L hC)
          hanc
  exact v0WL hL1 (by v0m)

/-- Eliminates `dfsUpAt` into either the self-loop branch or fresh `(s0, c, p0, nm, anc)` above `bound`. -/
def v0_dfsUpAt_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm) (bound : Nat)
    (hLoop : V0ExtProof (dfsUpGuardBad spec sT pT vsT :: .eq vT uT :: Γ) Δ)
    (hActive : ∀ s0 c p0 nm anc : Nat,
      bfvBMax spec < s0 → bound < s0 → s0 < c → c < p0 → p0 < nm → nm < anc →
      V0ExtProof (.lt .one sT :: .lt pT sT :: .lt vsT (dfsCube sT) ::
        .lt (.var s0) (walkQ spec) :: .lt (.var c) (numConst 8) ::
        .lt (.var p0) (walkQ spec) :: .lt (.var nm) (numConst 1024) ::
        .lt (.var anc) (dfsQ3 spec) ::
        dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT
          (.var s0) (.var c) (.var p0) (.var nm) (.var anc) :: Γ) Δ) :
    V0ExtProof (dfsUpAt spec W_walk kT uT vT sT pT vsT modeT :: Γ) Δ := by
  let b0 := dfsUpBase spec kT uT vT sT pT vsT modeT
  have hbP : bfvBMax spec ≤ b0 ∧ kT.maxVar ≤ b0 ∧ uT.maxVar ≤ b0 ∧ vT.maxVar ≤ b0 ∧
      sT.maxVar ≤ b0 ∧ pT.maxVar ≤ b0 ∧ vsT.maxVar ≤ b0 ∧ modeT.maxVar ≤ b0 := by
    dsimp only [b0, dfsUpBase]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [dfsUpAt]
  refine .orL _ _ (v0AndL _ _ (v0WL hLoop (by v0m))) ?_
  refine v0AndL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  refine v0WL (Γ := [dfsBEx2 b0 (walkQ spec) (numConst 8) fun s0 c =>
        dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
          dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
            (dfsQ3 spec) .one fun anc _ =>
            dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc,
      .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT)] ++ Γ) ?_
    (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
      (v0MemCons (.tail _ (.tail _ (.head _)))
        (v0MemCons (.head _)
          (v0MemCons (.tail _ (.head _))
            fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ hφ)))))))
  refine v0_dfsBEx2_elim b0 (walkQ spec) (numConst 8)
    (fun s0 c =>
      dfsBEx2 (max b0 (max s0.maxVar c.maxVar)) (walkQ spec) (numConst 1024) fun p0 nm =>
        dfsBEx2 (max b0 (max s0.maxVar (max c.maxVar (max p0.maxVar nm.maxVar))))
          (dfsQ3 spec) .one fun anc _ =>
          dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT s0 c p0 nm anc)
    bound
    (fun {C sa₁ sa₂ s0₁ c₁ s0₂ c₂} hsE hs0 hc => by
      refine sameArithShapeEnv_dfsBEx2
        (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L (walkQ spec) fun z hz =>
          hsE z (by omega) ρ L hC)
        (fun _ L _ => (evalLen_numConst 1024 _ L).trans (evalLen_numConst 1024 _ L).symm)
        fun {sb₁ sb₂ p0₁ nm₁ p0₂ nm₂} hsb1 hsb2 hp0 hnm => ?_
      refine sameArithShapeEnv_dfsBEx2
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sb₁ sa₁ ρ L (dfsQ3 spec) fun z hz => by rw [hsb1 z (by omega)],
              evalSub_congr_maxVar sb₂ sa₂ ρ L (dfsQ3 spec) fun z hz => by rw [hsb2 z (by omega)]]
          exact evalSub_congr_maxVar sa₁ sa₂ ρ L (dfsQ3 spec) fun z hz => hsE z (by omega) ρ L hC)
        (fun _ _ _ => rfl)
        fun {sc₁ sc₂ anc₁ _ anc₂ _} hsc1 hsc2 hanc _ => ?_
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b0) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t := by
        rw [evalSub_congr_maxVar sc₁ sa₁ ρ L t fun z hz => by
              rw [hsc1 z (by omega), hsb1 z (by omega)],
            evalSub_congr_maxVar sc₂ sa₂ ρ L t fun z hz => by
              rw [hsc2 z (by omega), hsb2 z (by omega)]]
        exact evalSub_congr_maxVar sa₁ sa₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      exact sameArithShapeEnv_dfsUpInnerBody spec W_walk
        (fun y hy ρ L hC => by
          rw [hsc1 y (by omega), hsb1 y (by omega), hsc2 y (by omega), hsb2 y (by omega)]
          exact hsE y (by omega) ρ L hC)
        (eqB kT hbP.2.1) (eqB uT hbP.2.2.1) (eqB vT hbP.2.2.2.1) (eqB sT hbP.2.2.2.2.1)
        (eqB pT hbP.2.2.2.2.2.1) (eqB vsT hbP.2.2.2.2.2.2.1) (eqB modeT hbP.2.2.2.2.2.2.2)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sa₁ ρ L s0₁ fun z hz => by
                rw [hsc1 z (by omega), hsb1 z (by omega)],
              evalSub_congr_maxVar sc₂ sa₂ ρ L s0₂ fun z hz => by
                rw [hsc2 z (by omega), hsb2 z (by omega)]]
          exact hs0 ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sa₁ ρ L c₁ fun z hz => by
                rw [hsc1 z (by omega), hsb1 z (by omega)],
              evalSub_congr_maxVar sc₂ sa₂ ρ L c₂ fun z hz => by
                rw [hsc2 z (by omega), hsb2 z (by omega)]]
          exact hc ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L p0₁ fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L p0₂ fun z hz => by rw [hsc2 z (by omega)]]
          exact hp0 ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L nm₁ fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L nm₂ fun z hz => by rw [hsc2 z (by omega)]]
          exact hnm ρ L hC)
        hanc)
    fun s0 c hs0B hs0 hc => v0Pull2 ?_
  let b1 := max b0 (max (NumTerm.var s0).maxVar (NumTerm.var c).maxVar)
  refine v0_dfsBEx2_elim b1 (walkQ spec) (numConst 1024)
    (fun p0 nm =>
      dfsBEx2 (max b0 (max (NumTerm.var s0).maxVar (max (NumTerm.var c).maxVar
        (max p0.maxVar nm.maxVar))))
        (dfsQ3 spec) .one fun anc _ =>
        dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT (.var s0) (.var c) p0 nm anc)
    c
    (fun {C sb₁ sb₂ p0₁ nm₁ p0₂ nm₂} hsE hp0 hnm => by
      refine sameArithShapeEnv_dfsBEx2
        (fun ρ L hC => evalSub_congr_maxVar sb₁ sb₂ ρ L (dfsQ3 spec) fun z hz =>
          hsE z (by omega) ρ L hC)
        (fun _ _ _ => rfl)
        fun {sc₁ sc₂ anc₁ _ anc₂ _} hsc1 hsc2 hanc _ => ?_
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t := by
        rw [evalSub_congr_maxVar sc₁ sb₁ ρ L t fun z hz => by rw [hsc1 z (by omega)],
            evalSub_congr_maxVar sc₂ sb₂ ρ L t fun z hz => by rw [hsc2 z (by omega)]]
        exact evalSub_congr_maxVar sb₁ sb₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      exact sameArithShapeEnv_dfsUpInnerBody spec W_walk
        (fun y hy ρ L hC => by
          rw [hsc1 y (by omega), hsc2 y (by omega)]
          exact hsE y (by omega) ρ L hC)
        (eqB kT (by omega)) (eqB uT (by omega)) (eqB vT (by omega))
        (eqB sT (by omega)) (eqB pT (by omega)) (eqB vsT (by omega))
        (eqB modeT (by omega))
        (eqB (.var s0) (by dsimp only [b1, NumTerm.maxVar]; omega))
        (eqB (.var c) (by dsimp only [b1, NumTerm.maxVar]; omega))
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L p0₁ fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L p0₂ fun z hz => by rw [hsc2 z (by omega)]]
          exact hp0 ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sc₁ sb₁ ρ L nm₁ fun z hz => by rw [hsc1 z (by omega)],
              evalSub_congr_maxVar sc₂ sb₂ ρ L nm₂ fun z hz => by rw [hsc2 z (by omega)]]
          exact hnm ρ L hC)
        hanc)
    fun p0 nm _ hp0 hnm => v0Pull2 ?_
  let b2 := max b0 (max (NumTerm.var s0).maxVar
    (max (NumTerm.var c).maxVar (max (NumTerm.var p0).maxVar (NumTerm.var nm).maxVar)))
  refine v0_dfsBEx2_elim b2 (dfsQ3 spec) .one
    (fun anc _ => dfsUpInnerBody spec W_walk kT uT vT sT pT vsT modeT
      (.var s0) (.var c) (.var p0) (.var nm) anc)
    nm
    (fun {C sc₁ sc₂ anc₁ _ anc₂ _} hsE hanc _ => by
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b2) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sc₁ ρ L t = evalSub sc₂ ρ L t :=
        evalSub_congr_maxVar sc₁ sc₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      exact sameArithShapeEnv_dfsUpInnerBody spec W_walk
        (fun y hy => hsE y (by omega))
        (eqB kT (by omega)) (eqB uT (by omega)) (eqB vT (by omega))
        (eqB sT (by omega)) (eqB pT (by omega)) (eqB vsT (by omega))
        (eqB modeT (by omega))
        (eqB (.var s0) (by dsimp only [b2, NumTerm.maxVar]; omega))
        (eqB (.var c) (by dsimp only [b2, NumTerm.maxVar]; omega))
        (eqB (.var p0) (by dsimp only [b2, NumTerm.maxVar]; omega))
        (eqB (.var nm) (by dsimp only [b2, NumTerm.maxVar]; omega))
        hanc)
    fun anc _ _ hanc _ => ?_
  exact v0WL (hActive s0 c p0 nm anc (by omega) hs0 hc hp0 hnm hanc)
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
              (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
                (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
                  (v0MemCons (.head _)
                    (v0MemCons (.tail _ (.tail _ (.head _)))
                      fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                        (.tail _ (.tail _ (.tail _ (.tail _ hφ))))))))))))))))))

/-- Totality of `dfsUpAt` under `multiRunForm`, `kT < M`, `uT < V_dfs`, and `1 ≤ modeT < 3`. -/
def v0_dfsUpAt_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT sT pT vsT modeT : NumTerm) (bound : Nat)
    (hRun : multiRunForm (walkJobSpec spec) W_walk ∈ Γ)
    (hkLt : .lt kT (walkM spec) ∈ Γ) (huLt : .lt uT (dfsV spec) ∈ Γ)
    (hsLt : .lt sT (walkQ spec) ∈ Γ)
    (hmGe : .le .one modeT ∈ Γ) (hmLt : .lt modeT (numConst 3) ∈ Γ)
    (h : ∀ v : Nat, bound < v →
      V0ExtProof (.lt (.var v) (dfsV spec) ::
        dfsUpAt spec W_walk kT uT (.var v) sT pT vsT modeT :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0_dfsUpGuard_dichotomy spec sT pT vsT bound hsLt ?_ fun s0 hs0 => ?_
  · -- Bad guard: self-loop `v := uT`
    refine v0LetTerm uT bound fun v hv => ?_
    refine v0Cut1 (.lt (.var v) (dfsV spec))
      (v0Arith2 (.eq (.var v) uT) (.lt uT (dfsV spec)) (.lt (.var v) (dfsV spec))
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (.head _) (.tail _ (.tail _ huLt)) (by v0m)) ?_
    refine v0Cut1 (dfsUpAt spec W_walk kT uT (.var v) sT pT vsT modeT)
      (.orR₁ _ _ (.andR _ _
        (v0W (.ax (dfsUpGuardBad spec sT pT vsT))
          (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil) (by v0m))
        (v0W (.ax (.eq (.var v) uT))
          (v0MemCons (.tail _ (.head _)) v0MemNil) (by v0m)))) ?_
    exact v0WL (h v hv)
      (v0MemCons (.tail _ (.head _))
        (v0MemCons (.head _) fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ hx)))))
  · -- Active: decompose via `v0_dfsUpDecomp_tot`
    refine v0_dfsUpDecomp_tot spec sT pT vsT modeT (.var s0) s0
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (.tail _ (.tail _ (.tail _ (.head _))))
      (.tail _ (.head _)) (.tail _ (.tail _ (.head _)))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hmGe)))))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hmLt)))))
      fun c p0 nm anc hc hp0 hnm hanc => ?_
    have hSub0 : ∀ φ ∈ Γ, φ ∈
        (.lt (.var c) (numConst 8) :: .lt (.var p0) (walkQ spec) ::
         .lt (.var nm) (numConst 1024) :: .lt (.var anc) (dfsQ3 spec) ::
         dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) ::
         .lt .one sT :: .lt pT sT :: .lt vsT (dfsCube sT) ::
         .lt (.var s0) (walkQ spec) :: .eq sT (.mul (.var s0) (numConst 8)) :: Γ) :=
      fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx)))))))))
    have finishActive : ∀ {Γ' : List SigmaB0Form} (vExpr : NumTerm),
        (∀ φ ∈ Γ, φ ∈ Γ') →
        (.lt .one sT ∈ Γ') → (.lt pT sT ∈ Γ') → (.lt vsT (dfsCube sT) ∈ Γ') →
        (.lt (.var s0) (walkQ spec) ∈ Γ') → (.lt (.var c) (numConst 8) ∈ Γ') →
        (.lt (.var p0) (walkQ spec) ∈ Γ') → (.lt (.var nm) (numConst 1024) ∈ Γ') →
        (.lt (.var anc) (dfsQ3 spec) ∈ Γ') →
        V0ExtProof Γ' [.lt vExpr (dfsV spec)] →
        V0ExtProof Γ' [dfsUpInnerBody spec W_walk kT uT vExpr sT pT vsT modeT
          (.var s0) (.var c) (.var p0) (.var nm) (.var anc)] →
        V0ExtProof Γ' Δ :=
      fun {Γ'} vExpr hSub h1s hps hvss hs0L hcL hp0L hnmL hancL hvLt hBody => by
        refine v0Cut1 (.lt vExpr (dfsV spec)) hvLt ?_
        refine v0Cut1 (dfsUpInnerBody spec W_walk kT uT vExpr sT pT vsT modeT
            (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
          (v0WL hBody fun _ hx => .tail _ hx) ?_
        refine v0LetTerm vExpr (max bound anc + 1) fun v hv => ?_
        refine v0Cut1 (.lt (.var v) (dfsV spec))
          (v0Arith2 (.eq (.var v) vExpr) (.lt vExpr (dfsV spec)) (.lt (.var v) (dfsV spec))
            rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (.head _) (.tail _ (.tail _ (.head _))) (by v0m)) ?_
        let Av : List SigmaB0Form := [.eq (.var v) vExpr]
        have hAv : ∀ γ ∈ Av, γ.isArithAtom = true := fun γ hγ => by
          rcases List.mem_singleton.mp hγ with rfl; rfl
        have hRewV : V0ExtProof
            (Av ++ [dfsUpInnerBody spec W_walk kT uT vExpr sT pT vsT modeT
              (.var s0) (.var c) (.var p0) (.var nm) (.var anc)])
            [dfsUpInnerBody spec W_walk kT uT (.var v) sT pT vsT modeT
              (.var s0) (.var c) (.var p0) (.var nm) (.var anc)] :=
          (v0ShapeEqCond Av hAv _ _
            (sameArithShapeEnv_dfsUpInnerBody (vst₁ := vsT) (vst₂ := vsT) (md₁ := modeT) (md₂ := modeT)
            spec W_walk
              (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
              (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
              (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
              (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
              (fun _ _ _ => rfl))).1
        refine v0CutW (dfsUpInnerBody spec W_walk kT uT (.var v) sT pT vsT modeT
            (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
          hRewV
          (v0MemCons (.tail _ (.head _))
            (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil)) ?_
        refine v0CutW (dfsUpAt spec W_walk kT uT (.var v) sT pT vsT modeT)
          (v0_dfsUpAt_intro_active spec W_walk kT uT (.var v) sT pT vsT modeT
            (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h1s)))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hps)))))
              (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hvss)))))
                (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hs0L)))))
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hcL)))))
                    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hp0L)))))
                      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hnmL)))))
                        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hancL)))))
                          (v0MemCons (.head _) v0MemNil))))))))) ?_
        exact v0WL (h v (by omega))
          (v0MemCons (.tail _ (.tail _ (.head _)))
            (v0MemCons (.head _)
              fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hSub φ hφ))))))))
    -- Split `c < 6` vs `6 ≤ c`
    refine v0ArithOr (.lt (.var c) (numConst 6)) (.le (numConst 6) (.var c)) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom, NumTerm.evalLen]
        exact (Nat.lt_or_ge (ρ c) ((numConst 6).evalLen ρ L)).imp
          decide_eq_true decide_eq_true) ?_ ?_
    · -- Sibling `c < 6`: split `nm < 512` vs `512 ≤ nm`
      refine v0ArithOr (.lt (.var nm) (numConst 512)) (.le (numConst 512) (.var nm)) rfl rfl
        (fun ρ L => by
          simp only [satArithAtom, NumTerm.evalLen]
          exact (Nat.lt_or_ge (ρ nm) ((numConst 512).evalLen ρ L)).imp
            decide_eq_true decide_eq_true) ?_ ?_
      · -- `c < 6 ∧ nm < 512`: extract `p0 < s0`, `p = c * s0 + p0`, `anc < s0^3` from `dfsUpDecompForm`
        refine v0WL (Γ := [dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc),
            .lt (.var nm) (numConst 512), .lt (.var c) (numConst 6),
            .lt (.var c) (numConst 8), .lt (.var p0) (walkQ spec),
            .lt (.var nm) (numConst 1024), .lt (.var anc) (dfsQ3 spec),
            .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
            .lt (.var s0) (walkQ spec), .eq sT (.mul (.var s0) (numConst 8))] ++ Γ) ?_
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
            (v0MemCons (.head _)
              (v0MemCons (.tail _ (.head _))
                (v0MemCons (.tail _ (.tail _ (.head _)))
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
                    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
                      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
                        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _
                            (.tail _ (.tail _ (.tail _ (.head _))))))))
                          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _
                              (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
                            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                                (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
                              (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                                  (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
                                (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                                    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
                                  fun φ hφ => .tail _ (.tail _ (hSub0 φ hφ))))))))))))))
        refine v0_dfsUpDecomp_elim sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) anc
          fun om hom => ?_
        -- Reconstruct `dfsUpDecompForm` in `Γ`
        refine v0CutW (dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
          (v0_dfsUpDecomp_intro sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) (.var om))
          (by v0m) ?_
        -- Prove `p + s0 < Q` and `nm * s0^3 + anc < Q^3`
        refine v0Cut1 (.lt (.add pT (.var s0)) (.mul (.var s0) (numConst 8)))
          (v0Arith3 (.lt (.var c) (numConst 6)) (.lt (.var p0) (.var s0))
            (.eq pT (.add (.mul (.var c) (.var s0)) (.var p0)))
            (.lt (.add pT (.var s0)) (.mul (.var s0) (numConst 8)))
            rfl rfl rfl rfl
            (fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
              rw [evalLen_numConst] at h1 ⊢
              have hc5 : ρ c ≤ 5 := by omega
              have hcs : ρ c * ρ s0 ≤ 5 * ρ s0 := Nat.mul_le_mul_right _ hc5
              omega)
            (by v0in) (by v0in) (by v0in) (by v0m)) ?_
        refine v0Cut1 (.lt (.add pT (.var s0)) (walkQ spec))
          (v0Arith3 (.lt (.add pT (.var s0)) (.mul (.var s0) (numConst 8)))
            (.eq sT (.mul (.var s0) (numConst 8))) (.lt sT (walkQ spec))
            (.lt (.add pT (.var s0)) (walkQ spec))
            rfl rfl rfl rfl
            (fun _ _ h1 h2 h3 => by dsimp only [satArithAtomP] at h1 h2 h3 ⊢; omega)
            (.head _) (by v0in) (by v0in) (by v0m)) ?_
        refine v0CutW (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc))
            (.mul (numConst 512) (dfsCube (.var s0))))
          (v0_pair_lt (.var nm) (.var anc) (numConst 512) (dfsCube (.var s0))) (by v0m) ?_
        refine v0Cut1 (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) (dfsQ3 spec))
          (v0Arith3 (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc))
              (.mul (numConst 512) (dfsCube (.var s0))))
            (.eq sT (.mul (.var s0) (numConst 8))) (.lt sT (walkQ spec))
            (.lt (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) (dfsQ3 spec))
            rfl rfl rfl rfl
            (fun ρ L h1 h2 h3 => by
              dsimp only [satArithAtomP, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 h3 ⊢
              rw [evalLen_numConst] at h1 h2
              have hEq512 : 512 * (ρ s0 * (ρ s0 * ρ s0)) =
                  (ρ s0 * 8) * ((ρ s0 * 8) * (ρ s0 * 8)) := by ring_nf
              rw [← h2] at hEq512
              have hCube : sT.evalLen ρ L * (sT.evalLen ρ L * sT.evalLen ρ L) ≤
                  (walkQ spec).evalLen ρ L * ((walkQ spec).evalLen ρ L * (walkQ spec).evalLen ρ L) :=
                Nat.mul_le_mul (Nat.le_of_lt h3)
                  (Nat.mul_le_mul (Nat.le_of_lt h3) (Nat.le_of_lt h3))
              omega)
            (.head _) (by v0in) (by v0in) (by v0m)) ?_
        let vE := dfsPack spec sT (.add pT (.var s0))
          (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) .zero
        exact finishActive vE
          (fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                (.tail _ (.tail _ hφ)))))))))))))))))))))))
          (by v0in) (by v0in) (by v0in) (by v0in) (by v0in) (by v0in)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ (.head _)))))))))))))))))
          (by v0in)
          (v0Cut1 (.lt .zero (numConst 3))
            (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
            (v0WL (v0_dfsPack_lt spec sT (.add pT (.var s0))
                (.add (.mul (.var nm) (dfsCube (.var s0))) (.var anc)) .zero)
              (v0MemCons (by v0in)
                (v0MemCons (by v0in)
                  (v0MemCons (by v0in)
                    (v0MemCons (.head _) v0MemNil))))))
          (.andR _ _
            (v0W (.ax (dfsUpDecompForm sT pT vsT modeT
              (.var s0) (.var c) (.var p0) (.var nm) (.var anc))) (by v0m) (by v0m))
            (.orR₁ _ _ (.andR _ _
              (v0W (.ax (.lt (.var c) (numConst 6))) (by v0m) (by v0m))
              (.orR₁ _ _ (.andR _ _
                (v0W (.ax (.lt (.var nm) (numConst 512))) (by v0m) (by v0m))
                (v0WL (v0ArithTrue (.eq vE vE) rfl fun _ _ => by simp [satArithAtom]) v0MemNil))))))
      · -- `c < 6 ∧ 512 ≤ nm`: fallback `v := uT`
        exact finishActive uT
          (fun φ hx => .tail _ (.tail _ (hSub0 φ hx)))
          (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
          (v0W (.ax (.lt uT (dfsV spec)))
            (v0MemCons (.tail _ (.tail _ (hSub0 _ huLt))) v0MemNil) (by v0m))
          (.andR _ _
            (v0W (.ax (dfsUpDecompForm sT pT vsT modeT
              (.var s0) (.var c) (.var p0) (.var nm) (.var anc))) (by v0m) (by v0m))
            (.orR₁ _ _ (.andR _ _
              (v0W (.ax (.lt (.var c) (numConst 6))) (by v0m) (by v0m))
              (.orR₂ _ _ (.andR _ _
                (v0W (.ax (.le (numConst 512) (.var nm))) (by v0m) (by v0m))
                (v0WL (v0ArithTrue (.eq uT uT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil))))))
    · -- Pop `6 ≤ c`: unpack `p0 < s0` to deduce `s0 + p0 < Q`, then `v0_dfsPopGateAt_tot`
      refine v0WL (Γ := [dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc),
          .le (numConst 6) (.var c),
          .lt (.var c) (numConst 8), .lt (.var p0) (walkQ spec),
          .lt (.var nm) (numConst 1024), .lt (.var anc) (dfsQ3 spec),
          .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
          .lt (.var s0) (walkQ spec), .eq sT (.mul (.var s0) (numConst 8))] ++ Γ) ?_
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          (v0MemCons (.head _)
            (v0MemCons (.tail _ (.head _))
              (v0MemCons (.tail _ (.tail _ (.head _)))
                (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
                    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
                      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _
                          (.tail _ (.tail _ (.tail _ (.head _))))))))
                        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _
                            (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
                          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                              (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
                            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                                (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
                              fun φ hφ => .tail _ (hSub0 φ hφ))))))))))))
      refine v0_dfsUpDecomp_elim sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) anc
        fun om hom => ?_
      refine v0CutW (dfsUpDecompForm sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc))
        (v0_dfsUpDecomp_intro sT pT vsT modeT (.var s0) (.var c) (.var p0) (.var nm) (.var anc) (.var om))
        (by v0m) ?_
      refine v0Cut1 (.lt (.add (.var s0) (.var p0)) (walkQ spec))
        (v0Arith3 (.lt (.var p0) (.var s0)) (.eq sT (.mul (.var s0) (numConst 8)))
          (.lt sT (walkQ spec)) (.lt (.add (.var s0) (.var p0)) (walkQ spec))
          rfl rfl rfl rfl
          (fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
            rw [evalLen_numConst] at h2; omega)
          (by v0m) (by v0m)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ (.tail _ (.tail _ hsLt))))))))))))))))))
          (by v0m)) ?_
      refine v0_dfsPopGateAt_tot spec W_walk kT (.var s0) (.var p0) (.var anc) (.var nm)
        (max bound om + 1)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ hRun)))))))))))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ hkLt)))))))))))))))))))
        (.head _)
        (by v0m) (by v0m) (by v0m)
        fun vp hvp => ?_
      exact finishActive (.var vp)
        (fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hφ)))))))))))))))))))))
        (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
        (v0W (.ax (.lt (.var vp) (dfsV spec))) (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax (dfsUpDecompForm sT pT vsT modeT
            (.var s0) (.var c) (.var p0) (.var nm) (.var anc))) (by v0m) (by v0m))
          (.orR₂ _ _ (.andR _ _
            (v0W (.ax (.le (numConst 6) (.var c))) (by v0m) (by v0m))
            (v0W (.ax (dfsPopGateAt spec W_walk kT (.var vp)
              (.var s0) (.var p0) (.var anc) (.var nm))) (by v0m) (by v0m)))))

/-- Functionality of `dfsUpAt` under `multiRunForm`, `kT < M`, and `sT < Q`. -/
def v0_dfsUpAt_fun (spec : BFVSpec) (W_walk : Nat)
    (kT uT v₁ v₂ sT pT vsT modeT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt sT (walkQ spec),
      dfsUpAt spec W_walk kT uT v₁ sT pT vsT modeT,
      dfsUpAt spec W_walk kT uT v₂ sT pT vsT modeT]
      [.eq v₁ v₂] := by
  refine v0WL (Γ := [dfsUpAt spec W_walk kT uT v₁ sT pT vsT modeT,
      dfsUpAt spec W_walk kT uT v₂ sT pT vsT modeT,
      multiRunForm (walkJobSpec spec) W_walk,
      .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
  refine v0_dfsUpAt_elim spec W_walk kT uT v₁ sT pT vsT modeT 0 ?_
    fun s0₁ c₁ p0₁ nm₁ anc₁ _ _ _ _ _ hanc1 => ?_
  · -- `v₁` in self-loop
    refine v0WL (Γ := [dfsUpAt spec W_walk kT uT v₂ sT pT vsT modeT,
        dfsUpGuardBad spec sT pT vsT, .eq v₁ uT]) ?_ (by v0m)
    refine v0_dfsUpAt_elim spec W_walk kT uT v₂ sT pT vsT modeT 0 ?_
      fun s0₂ c₂ p0₂ nm₂ anc₂ _ _ _ _ _ hanc2 => ?_
    · exact v0Arith2 (.eq v₁ uT) (.eq v₂ uT) (.eq v₁ v₂) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)
    · refine v0WL (Γ := [dfsUpInnerBody spec W_walk kT uT v₂ sT pT vsT modeT
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          dfsUpGuardBad spec sT pT vsT,
          .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT)]) ?_ (by v0m)
      dsimp only [dfsUpInnerBody]
      refine v0AndL _ _ ?_
      refine v0_dfsUpDecomp_elim sT pT vsT modeT (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂)
        anc₂ fun _ _ => ?_
      exact v0WL (v0_dfsUpGuard_contra spec sT pT vsT (.var s0₂)) (by v0m)
  · -- `v₁` active
    refine v0WL (Γ := [dfsUpAt spec W_walk kT uT v₂ sT pT vsT modeT,
        dfsUpInnerBody spec W_walk kT uT v₁ sT pT vsT modeT
          (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
        .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT),
        multiRunForm (walkJobSpec spec) W_walk,
        .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
    refine v0_dfsUpAt_elim spec W_walk kT uT v₂ sT pT vsT modeT anc₁ ?_
      fun s0₂ c₂ p0₂ nm₂ anc₂ _ _ _ _ _ hanc2 => ?_
    · refine v0WL (Γ := [dfsUpInnerBody spec W_walk kT uT v₁ sT pT vsT modeT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          dfsUpGuardBad spec sT pT vsT,
          .lt .one sT, .lt pT sT, .lt vsT (dfsCube sT)]) ?_ (by v0m)
      dsimp only [dfsUpInnerBody]
      refine v0AndL _ _ ?_
      refine v0_dfsUpDecomp_elim sT pT vsT modeT (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)
        anc₁ fun _ _ => ?_
      exact v0WL (v0_dfsUpGuard_contra spec sT pT vsT (.var s0₁)) (by v0m)
    · -- Both `v₁` and `v₂` active!
      refine v0WL (Γ := [dfsUpInnerBody spec W_walk kT uT v₂ sT pT vsT modeT
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          dfsUpInnerBody spec W_walk kT uT v₁ sT pT vsT modeT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          multiRunForm (walkJobSpec spec) W_walk,
          .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
      dsimp only [dfsUpInnerBody]
      refine v0AndL _ _ ?_
      refine v0WL (Γ := [.and (dfsUpDecompForm sT pT vsT modeT
              (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁))
            (dfsUpStepCase spec W_walk kT uT v₁ sT pT
              (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)),
          dfsUpDecompForm sT pT vsT modeT (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          multiRunForm (walkJobSpec spec) W_walk,
          .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
      refine v0AndL _ _ ?_
      refine v0CutW (.and (.eq (.var s0₁) (.var s0₂))
          (.and (.eq (.var c₁) (.var c₂))
            (.and (.eq (.var p0₁) (.var p0₂))
              (.and (.eq (.var nm₁) (.var nm₂)) (.eq (.var anc₁) (.var anc₂))))))
        (v0_dfsUpDecomp_fun sT pT vsT modeT
          (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)
          (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂)) (by v0m) ?_
      refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
        (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))))
      -- Extract `s0₁ + p0₁ < Q` from `dfsUpDecompForm` + `sT < Q`
      refine v0WL (Γ := [dfsUpDecompForm sT pT vsT modeT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          .eq (.var s0₁) (.var s0₂), .eq (.var c₁) (.var c₂), .eq (.var p0₁) (.var p0₂),
          .eq (.var nm₁) (.var nm₂), .eq (.var anc₁) (.var anc₂),
          dfsUpStepCase spec W_walk kT uT v₁ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂),
          multiRunForm (walkJobSpec spec) W_walk,
          .lt kT (walkM spec), .lt sT (walkQ spec)]) ?_ (by v0m)
      refine v0_dfsUpDecomp_elim sT pT vsT modeT
        (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁) anc₂ fun _ _ => ?_
      refine v0Cut1 (.lt (.add (.var s0₁) (.var p0₁)) (walkQ spec))
        (v0Arith3 (.lt (.var p0₁) (.var s0₁)) (.eq sT (.mul (.var s0₁) (numConst 8)))
          (.lt sT (walkQ spec)) (.lt (.add (.var s0₁) (.var p0₁)) (walkQ spec))
          rfl rfl rfl rfl
          (fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
            rw [evalLen_numConst] at h2; omega)
          (by v0m) (by v0m) (by v0m) (by v0m)) ?_
      -- Rewrite `dfsUpStepCase ... v₂ ... ₂` to `₁`!
      let A5 : List SigmaB0Form :=
        [.eq (.var s0₁) (.var s0₂), .eq (.var c₁) (.var c₂), .eq (.var p0₁) (.var p0₂),
         .eq (.var nm₁) (.var nm₂), .eq (.var anc₁) (.var anc₂)]
      have hA5 : ∀ γ ∈ A5, γ.isArithAtom = true := fun γ hγ => by
        simp only [A5, List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl | rfl | rfl | rfl <;> rfl
      have hStep2Rew : V0ExtProof
          (A5 ++ [dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂)])
          [dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)] := by
        have hDummy : SameArithShapeEnv A5 NumTerm.var NumTerm.var
            (dfsUpStepCase spec W_walk kT uT v₂ sT pT
              (.var s0₂) (.var c₂) (.var p0₂) (.var nm₂) (.var anc₂))
            (dfsUpStepCase spec W_walk kT uT v₂ sT pT
              (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁)) :=
          (sameArithShapeEnv_dfsUpInnerBody (vst₁ := vsT) (vst₂ := vsT) (md₁ := modeT) (md₂ := modeT)
            spec W_walk
            (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.head _))))).symm)
            (fun _ _ hsat =>
              (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.tail _ (.head _)))))).symm)
            (fun _ _ hsat =>
              (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).symm)).2
        exact (v0ShapeEqCond A5 hA5 _ _ hDummy).1
      refine v0CutW (dfsUpStepCase spec W_walk kT uT v₂ sT pT
          (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁))
        hStep2Rew (by v0m) ?_
      -- Now both `dfsUpStepCase`s are at `(s0₁, c₁, p0₁, nm₁, anc₁)`!
      let eqV (t : NumTerm) : V0ExtProof [.eq v₁ t, .eq v₂ t] [.eq v₁ v₂] :=
        v0Arith2 (.eq v₁ t) (.eq v₂ t) (.eq v₁ v₂) rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
          (by v0m) (by v0m) (by v0m)
      refine v0WL (Γ := [dfsUpStepCase spec W_walk kT uT v₁ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          dfsUpStepCase spec W_walk kT uT v₂ sT pT
            (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
          multiRunForm (walkJobSpec spec) W_walk,
          .lt kT (walkM spec), .lt (.add (.var s0₁) (.var p0₁)) (walkQ spec)]) ?_ (by v0m)
      dsimp only [dfsUpStepCase]
      refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
      · refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
        · refine v0WL (Γ := [dfsUpStepCase spec W_walk kT uT v₂ sT pT
                (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
              .lt (.var c₁) (numConst 6), .lt (.var nm₁) (numConst 512),
              .eq v₁ (dfsPack spec sT (.add pT (.var s0₁))
                (.add (.mul (.var nm₁) (dfsCube (.var s0₁))) (.var anc₁)) .zero)]) ?_ (by v0m)
          dsimp only [dfsUpStepCase]
          refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
          · refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ (v0WL (eqV _) (by v0m))) (v0AndL _ _ ?_))
            exact v0ArithBot2 (.lt (.var nm₁) (numConst 512)) (.le (numConst 512) (.var nm₁))
              rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
              (by v0m) (by v0m)
          · exact v0ArithBot2 (.lt (.var c₁) (numConst 6)) (.le (numConst 6) (.var c₁))
              rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
              (by v0m) (by v0m)
        · refine v0WL (Γ := [dfsUpStepCase spec W_walk kT uT v₂ sT pT
                (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
              .lt (.var c₁) (numConst 6), .le (numConst 512) (.var nm₁),
              .eq v₁ uT]) ?_ (by v0m)
          dsimp only [dfsUpStepCase]
          refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
          · refine v0SwapL _ _ (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ (v0WL (eqV _) (by v0m))))
            exact v0ArithBot2 (.lt (.var nm₁) (numConst 512)) (.le (numConst 512) (.var nm₁))
              rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
              (by v0m) (by v0m)
          · exact v0ArithBot2 (.lt (.var c₁) (numConst 6)) (.le (numConst 6) (.var c₁))
              rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
              (by v0m) (by v0m)
      · refine v0WL (Γ := [dfsUpStepCase spec W_walk kT uT v₂ sT pT
              (.var s0₁) (.var c₁) (.var p0₁) (.var nm₁) (.var anc₁),
            .le (numConst 6) (.var c₁),
            dfsPopGateAt spec W_walk kT v₁ (.var s0₁) (.var p0₁) (.var anc₁) (.var nm₁),
            multiRunForm (walkJobSpec spec) W_walk,
            .lt kT (walkM spec), .lt (.add (.var s0₁) (.var p0₁)) (walkQ spec)]) ?_ (by v0m)
        dsimp only [dfsUpStepCase]
        refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
        · exact v0ArithBot2 (.lt (.var c₁) (numConst 6)) (.le (numConst 6) (.var c₁))
            rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2; omega)
            (by v0m) (by v0m)
        · exact v0WL (v0_dfsPopGateAt_fun spec W_walk kT v₁ v₂
            (.var s0₁) (.var p0₁) (.var anc₁) (.var nm₁)) (by v0m)

/-! ## Section 2: Multi-Job `DFS` Specification `dfsJobSpec`, `vl_bfv_dfs`, & Persistence -/

/-- Packed initial state `(s = 1, p = 0, vs = 0, mode = 0)` for every `DFS` job `k < M`. -/
def dfsInitPack (spec : BFVSpec) : NumTerm :=
  dfsPack spec .one .zero .zero .zero

/-- `(dfsInitPack spec).maxVar ≤ bfvBMax spec`. -/
theorem dfsInitPack_maxVar_le (spec : BFVSpec) :
    (dfsInitPack spec).maxVar ≤ bfvBMax spec := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [dfsInitPack, dfsPack, NumTerm.maxVar]
  rw [maxVar_numConst 3]
  omega

/-- `dfsInitPack` preserves absence of string variable `Z`. -/
theorem dfsInitPack_hasStrVar (spec : BFVSpec) (Z : Nat) (hZ : spec.hasStrVar Z = false) :
    (dfsInitPack spec).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  have hQ3 : (dfsQ3 spec).hasStrVar Z = false := (dfsTerms_hasStrVar spec Z hZ).1
  dsimp only [dfsInitPack, dfsPack, NumTerm.hasStrVar]
  simp [hQ, hQ3, numConst_hasStrVar]

/-- `V⁰` bound `dfsInitPack spec < dfsV spec` from `0 < dfsV spec`. -/
def v0_dfsInitPack_lt_of_vPos (spec : BFVSpec) :
    V0ExtProof [.lt .zero (dfsV spec)] [.lt (dfsInitPack spec) (dfsV spec)] := by
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0Arith1 (.lt .zero (dfsV spec)) (.lt .one (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsV, dfsQ3, walkQ, NumTerm.evalLen] at h1 ⊢
        rw [evalLen_numConst] at h1 ⊢
        rcases Nat.eq_zero_or_pos (spec.aTerm.evalLen ρ L) with ha0 | hap
        · rw [ha0] at h1; simp at h1
        · have : 1 ≤ spec.aTerm.evalLen ρ L * (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L) :=
            Nat.mul_le_mul hap (Nat.mul_le_mul hap hap)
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
  exact v0WL (v0_dfsPack_lt spec .one .zero .zero .zero) (by v0m)

/-- `V⁰` bound `dfsInitPack spec < dfsV spec` from `0 < a`. -/
def v0_dfsInitPack_lt_of_aPos (spec : BFVSpec) :
    V0ExtProof [.lt .zero spec.aTerm] [.lt (dfsInitPack spec) (dfsV spec)] :=
  v0Cut1 (.lt .zero (dfsV spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt .zero (dfsV spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsV, dfsQ3, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have hq : 0 < 16 * (spec.aTerm.evalLen ρ L * (spec.aTerm.evalLen ρ L * spec.aTerm.evalLen ρ L)) :=
          Nat.mul_pos (by omega) (Nat.mul_pos h1 (Nat.mul_pos h1 h1))
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq hq) (Nat.mul_pos hq (Nat.mul_pos hq hq)))
          (by omega))
      (by v0m) (by v0m))
    (v0WL (v0_dfsInitPack_lt_of_vPos spec) (by v0m))

/-- Base variable index above both `bfvBMax spec` and `(multiRunForm (walkJobSpec spec) W_walk).maxVar`. -/
def dfsJobBase (spec : BFVSpec) (W_walk : Nat) : Nat :=
  max (bfvBMax spec) (multiRunForm (walkJobSpec spec) W_walk).maxVar

/-- Inner 3-way dispatch of `DFS` step on unpacked `(sT, pT, vsT, modeT)`. -/
def dfsStepInnerCase (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm) : SigmaB0Form :=
  .and (.eq uT (dfsPack spec sT pT vsT modeT))
    (.or (.and (.eq modeT .zero) (dfsDownAt spec W_walk kT uT vT sT pT vsT))
      (.or (.and (.lt .zero modeT)
            (.and (.lt .one sT) (dfsUpAt spec W_walk kT uT vT sT pT vsT modeT)))
           (.and (.lt .zero modeT) (.and (.le sT .one) (.eq vT uT)))))

/-- `SameArithShapeEnv` congruence for `dfsStepInnerCase`. -/
theorem sameArithShapeEnv_dfsStepInnerCase {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ st₁ pt₁ vst₁ md₁ k₂ u₂ v₂ st₂ pt₂ vst₂ md₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L st₁ = evalSub sub₂ ρ L st₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L pt₁ = evalSub sub₂ ρ L pt₂)
    (hvs : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L vst₁ = evalSub sub₂ ρ L vst₂)
    (hmd : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L md₁ = evalSub sub₂ ρ L md₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsStepInnerCase spec W_walk k₁ u₁ v₁ st₁ pt₁ vst₁ md₁)
      (dfsStepInnerCase spec W_walk k₂ u₂ v₂ st₂ pt₂ vst₂ md₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  have hQ3 : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (dfsQ3 spec) = evalSub sub₂ ρ L (dfsQ3 spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC
  refine ⟨fun ρ L hC => by
      have c3_1 : evalSub sub₁ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
      have c3_2 : evalSub sub₂ ρ L (numConst 3) = 3 := evalLen_numConst 3 _ L
      show evalSub sub₁ ρ L u₁ =
          (((evalSub sub₁ ρ L st₁ * evalSub sub₁ ρ L (walkQ spec) + evalSub sub₁ ρ L pt₁) *
            evalSub sub₁ ρ L (dfsQ3 spec) + evalSub sub₁ ρ L vst₁) *
            evalSub sub₁ ρ L (numConst 3)) + evalSub sub₁ ρ L md₁ ↔
        evalSub sub₂ ρ L u₂ =
          (((evalSub sub₂ ρ L st₂ * evalSub sub₂ ρ L (walkQ spec) + evalSub sub₂ ρ L pt₂) *
            evalSub sub₂ ρ L (dfsQ3 spec) + evalSub sub₂ ρ L vst₂) *
            evalSub sub₂ ρ L (numConst 3)) + evalSub sub₂ ρ L md₂
      rw [c3_1, c3_2, hu ρ L hC, hs ρ L hC, hp ρ L hC, hvs ρ L hC, hmd ρ L hC, hQ ρ L hC, hQ3 ρ L hC],
    ⟨⟨fun ρ L hC => by
        show evalSub sub₁ ρ L md₁ = 0 ↔ evalSub sub₂ ρ L md₂ = 0; rw [hmd ρ L hC],
      sameArithShapeEnv_dfsDownAt spec W_walk hSpec hk hu hv hs hp hvs⟩,
     ⟨⟨fun ρ L hC => by
        show 0 < evalSub sub₁ ρ L md₁ ↔ 0 < evalSub sub₂ ρ L md₂; rw [hmd ρ L hC],
       ⟨fun ρ L hC => by
          show 1 < evalSub sub₁ ρ L st₁ ↔ 1 < evalSub sub₂ ρ L st₂; rw [hs ρ L hC],
        sameArithShapeEnv_dfsUpAt spec W_walk hSpec hk hu hv hs hp hvs hmd⟩⟩,
      ⟨fun ρ L hC => by
        show 0 < evalSub sub₁ ρ L md₁ ↔ 0 < evalSub sub₂ ρ L md₂; rw [hmd ρ L hC],
       ⟨fun ρ L hC => by
          show evalSub sub₁ ρ L st₁ ≤ 1 ↔ evalSub sub₂ ρ L st₂ ≤ 1; rw [hs ρ L hC],
        fun ρ L hC => by
          show evalSub sub₁ ρ L v₁ = evalSub sub₁ ρ L u₁ ↔ evalSub sub₂ ρ L v₂ = evalSub sub₂ ρ L u₂
          rw [hv ρ L hC, hu ρ L hC]⟩⟩⟩⟩⟩

private def dfsStepBase (spec : BFVSpec) (kT uT vT : NumTerm) : Nat :=
  max (bfvBMax spec) (max kT.maxVar (max uT.maxVar vT.maxVar))

/-- Active `DFS` step body under `multiRunForm (walkJobSpec spec) W_walk`: unpacks
`(s, p, vs, mode)` from `uT` via two `dfsBEx2` layers and dispatches `dfsStepInnerCase`. -/
def dfsStepActive (spec : BFVSpec) (W_walk : Nat) (kT uT vT : NumTerm) : SigmaB0Form :=
  let b0 := dfsStepBase spec kT uT vT
  dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
    dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
      dfsStepInnerCase spec W_walk kT uT vT s p vs mode

/-- `dfsStepActive` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsStepActive_hasStrVar (spec : BFVSpec) (W_walk Z : Nat) (kT uT vT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hu : uT.hasStrVar Z = false) (hv : vT.hasStrVar Z = false) :
    (dfsStepActive spec W_walk kT uT vT).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hQ : (walkQ spec).hasStrVar Z = false := by
    dsimp only [walkQ, NumTerm.hasStrVar]; simp [hA, numConst_hasStrVar]
  have hQ3 : (dfsQ3 spec).hasStrVar Z = false := (dfsTerms_hasStrVar spec Z hZ).1
  dsimp only [dfsStepActive]
  rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ hQ fun s p => by
    rw [dfsBEx2_hasStrVar _ _ _ _ Z hQ3 (numConst_hasStrVar Z 3) fun vs mode => by
      dsimp only [dfsStepInnerCase, dfsPack, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      rw [dfsDownAt_hasStrVar spec W_walk Z kT uT vT _ _ _ hZ hne hk hu hv rfl rfl rfl,
          dfsUpAt_hasStrVar spec W_walk Z kT uT vT _ _ _ _ hZ hne hk hu hv rfl rfl rfl rfl]
      simp [hQ, hQ3, hu, hv, numConst_hasStrVar]]]

/-- `SameArithShapeEnv` congruence for `dfsStepActive`. -/
theorem sameArithShapeEnv_dfsStepActive {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ k₂ u₂ v₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsStepActive spec W_walk k₁ u₁ v₁)
      (dfsStepActive spec W_walk k₂ u₂ v₂) := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  let b1 := dfsStepBase spec k₁ u₁ v₁
  let b2 := dfsStepBase spec k₂ u₂ v₂
  have hb1P : bfvBMax spec ≤ b1 ∧ k₁.maxVar ≤ b1 ∧ u₁.maxVar ≤ b1 ∧ v₁.maxVar ≤ b1 := by
    dsimp only [b1, dfsStepBase]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hb2P : bfvBMax spec ≤ b2 ∧ k₂.maxVar ≤ b2 ∧ u₂.maxVar ≤ b2 ∧ v₂.maxVar ≤ b2 := by
    dsimp only [b2, dfsStepBase]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hQ : ∀ ρ L, satArithList C ρ L →
      evalSub sub₁ ρ L (walkQ spec) = evalSub sub₂ ρ L (walkQ spec) :=
    fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (walkQ spec) fun y hy => hSpec y (by omega) ρ L hC
  dsimp only [dfsStepActive]
  refine sameArithShapeEnv_dfsBEx2 hQ hQ fun {sa₁ sa₂ s₁ p₁ s₂ p₂} hsa1 hsa2 hs hp => ?_
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sa₁ sub₁ ρ L (dfsQ3 spec) fun z hz => by rw [hsa1 z (by omega)],
          evalSub_congr_maxVar sa₂ sub₂ ρ L (dfsQ3 spec) fun z hz => by rw [hsa2 z (by omega)]]
      exact evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsQ3 spec) fun y hy => hSpec y (by omega) ρ L hC)
    (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
    fun {sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsb1 hsb2 hvs hmd => ?_
  have r1 (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat) :
      evalSub sb₁ ρ L t = evalSub sub₁ ρ L t :=
    evalSub_congr_maxVar sb₁ sub₁ ρ L t fun z hz => by
      rw [hsb1 z (Nat.le_trans (Nat.le_trans hz ht) (Nat.le_max_left _ _)),
          hsa1 z (Nat.le_trans hz ht)]
  have r2 (t : NumTerm) (ht : t.maxVar ≤ b2) (ρ L : Nat → Nat) :
      evalSub sb₂ ρ L t = evalSub sub₂ ρ L t :=
    evalSub_congr_maxVar sb₂ sub₂ ρ L t fun z hz => by
      rw [hsb2 z (Nat.le_trans (Nat.le_trans hz ht) (Nat.le_max_left _ _)),
          hsa2 z (Nat.le_trans hz ht)]
  exact sameArithShapeEnv_dfsStepInnerCase spec W_walk
    (fun y hy ρ L hC => by
      rw [hsb1 y (by omega), hsa1 y (by omega), hsb2 y (by omega), hsa2 y (by omega)]
      exact hSpec y hy ρ L hC)
    (fun ρ L hC => by rw [r1 k₁ hb1P.2.1, r2 k₂ hb2P.2.1]; exact hk ρ L hC)
    (fun ρ L hC => by rw [r1 u₁ hb1P.2.2.1, r2 u₂ hb2P.2.2.1]; exact hu ρ L hC)
    (fun ρ L hC => by rw [r1 v₁ hb1P.2.2.2, r2 v₂ hb2P.2.2.2]; exact hv ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sb₁ sa₁ ρ L s₁ fun z hz => by rw [hsb1 z (by omega)],
          evalSub_congr_maxVar sb₂ sa₂ ρ L s₂ fun z hz => by rw [hsb2 z (by omega)]]
      exact hs ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_congr_maxVar sb₁ sa₁ ρ L p₁ fun z hz => by rw [hsb1 z (by omega)],
          evalSub_congr_maxVar sb₂ sa₂ ρ L p₂ fun z hz => by rw [hsb2 z (by omega)]]
      exact hp ρ L hC)
    hvs hmd

/-- Introduces `dfsStepActive` from component bounds and `dfsStepInnerCase`. -/
def v0_dfsStepActive_intro (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT sT pT vsT modeT : NumTerm) :
    V0ExtProof [.lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      dfsStepInnerCase spec W_walk kT uT vT sT pT vsT modeT]
      [dfsStepActive spec W_walk kT uT vT] := by
  let b0 := dfsStepBase spec kT uT vT
  have hbP : bfvBMax spec ≤ b0 ∧ kT.maxVar ≤ b0 ∧ uT.maxVar ≤ b0 ∧ vT.maxVar ≤ b0 := by
    dsimp only [b0, dfsStepBase]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [dfsStepActive]
  let b1 := max b0 (max sT.maxVar pT.maxVar)
  have hL2 : V0ExtProof
      [.lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
       dfsStepInnerCase spec W_walk kT uT vT sT pT vsT modeT]
      [dfsBEx2 b1 (dfsQ3 spec) (numConst 3) fun vs mode =>
        dfsStepInnerCase spec W_walk kT uT vT sT pT vs mode] :=
    v0_dfsBEx2_intro b1 (dfsQ3 spec) (numConst 3) vsT modeT
      (fun vs mode => dfsStepInnerCase spec W_walk kT uT vT sT pT vs mode)
      fun {C s₁ s₂ vs₁ md₁ vs₂ md₂} hsE hvs hmd => by
        have eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat)
            (hC : satArithList C ρ L) : evalSub s₁ ρ L t = evalSub s₂ ρ L t :=
          evalSub_congr_maxVar s₁ s₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
        exact sameArithShapeEnv_dfsStepInnerCase spec W_walk
          (fun y hy => hsE y (by omega))
          (eqB kT (by omega)) (eqB uT (by omega)) (eqB vT (by omega))
          (eqB sT (by omega)) (eqB pT (by omega)) hvs hmd
  refine v0CutW _ hL2 (by v0m) ?_
  have hL1 : V0ExtProof
      [.lt sT (walkQ spec), .lt pT (walkQ spec),
       dfsBEx2 b1 (dfsQ3 spec) (numConst 3) fun vs mode =>
         dfsStepInnerCase spec W_walk kT uT vT sT pT vs mode]
      [dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          dfsStepInnerCase spec W_walk kT uT vT s p vs mode] :=
    v0_dfsBEx2_intro b0 (walkQ spec) (walkQ spec) sT pT
      (fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          dfsStepInnerCase spec W_walk kT uT vT s p vs mode)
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
        exact sameArithShapeEnv_dfsStepInnerCase spec W_walk
          (fun y hy ρ L hC => by
            rw [hsb1 y (by omega), hsb2 y (by omega)]; exact hsE y (by omega) ρ L hC)
          (eqB kT hbP.2.1) (eqB uT hbP.2.2.1) (eqB vT hbP.2.2.2)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sb₁ sa₁ ρ L s₁ fun z hz => by rw [hsb1 z (by omega)],
                evalSub_congr_maxVar sb₂ sa₂ ρ L s₂ fun z hz => by rw [hsb2 z (by omega)]]
            exact hs ρ L hC)
          (fun ρ L hC => by
            rw [evalSub_congr_maxVar sb₁ sa₁ ρ L p₁ fun z hz => by rw [hsb1 z (by omega)],
                evalSub_congr_maxVar sb₂ sa₂ ρ L p₂ fun z hz => by rw [hsb2 z (by omega)]]
            exact hp ρ L hC)
          hvs hmd
  exact v0WL hL1 (by v0m)

/-- Eliminates `dfsStepActive` into fresh `(s, p, vs, mode)` above `bound` and `bfvBMax`. -/
def v0_dfsStepActive_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT vT : NumTerm) (bound : Nat)
    (h : ∀ s p vs mode : Nat,
      bfvBMax spec < s → bound < s → s < p → p < vs → vs < mode →
      V0ExtProof (.lt (.var s) (walkQ spec) :: .lt (.var p) (walkQ spec) ::
        .lt (.var vs) (dfsQ3 spec) :: .lt (.var mode) (numConst 3) ::
        dfsStepInnerCase spec W_walk kT uT vT (.var s) (.var p) (.var vs) (.var mode) :: Γ) Δ) :
    V0ExtProof (dfsStepActive spec W_walk kT uT vT :: Γ) Δ := by
  let b0 := dfsStepBase spec kT uT vT
  have hbP : bfvBMax spec ≤ b0 ∧ kT.maxVar ≤ b0 ∧ uT.maxVar ≤ b0 ∧ vT.maxVar ≤ b0 := by
    dsimp only [b0, dfsStepBase]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [dfsStepActive]
  refine v0_dfsBEx2_elim b0 (walkQ spec) (walkQ spec)
    (fun s p =>
      dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
        dfsStepInnerCase spec W_walk kT uT vT s p vs mode)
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
      exact sameArithShapeEnv_dfsStepInnerCase spec W_walk
        (fun y hy ρ L hC => by
          rw [hsb1 y (by omega), hsb2 y (by omega)]; exact hsE y (by omega) ρ L hC)
        (eqB kT hbP.2.1) (eqB uT hbP.2.2.1) (eqB vT hbP.2.2.2)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sb₁ sa₁ ρ L s₁ fun z hz => by rw [hsb1 z (by omega)],
              evalSub_congr_maxVar sb₂ sa₂ ρ L s₂ fun z hz => by rw [hsb2 z (by omega)]]
          exact hs ρ L hC)
        (fun ρ L hC => by
          rw [evalSub_congr_maxVar sb₁ sa₁ ρ L p₁ fun z hz => by rw [hsb1 z (by omega)],
              evalSub_congr_maxVar sb₂ sa₂ ρ L p₂ fun z hz => by rw [hsb2 z (by omega)]]
          exact hp ρ L hC)
        hvs hmd)
    fun s p hsB hs hp => v0Pull2 ?_
  let b1 := max b0 (max (NumTerm.var s).maxVar (NumTerm.var p).maxVar)
  refine v0_dfsBEx2_elim b1 (dfsQ3 spec) (numConst 3)
    (fun vs mode => dfsStepInnerCase spec W_walk kT uT vT (.var s) (.var p) vs mode)
    p
    (fun {C sb₁ sb₂ vs₁ md₁ vs₂ md₂} hsE hvs hmd => by
      have eqB (t : NumTerm) (ht : t.maxVar ≤ b1) (ρ L : Nat → Nat)
          (hC : satArithList C ρ L) : evalSub sb₁ ρ L t = evalSub sb₂ ρ L t :=
        evalSub_congr_maxVar sb₁ sb₂ ρ L t fun z hz => hsE z (Nat.le_trans hz ht) ρ L hC
      exact sameArithShapeEnv_dfsStepInnerCase spec W_walk
        (fun y hy => hsE y (by omega))
        (eqB kT (by omega)) (eqB uT (by omega)) (eqB vT (by omega))
        (eqB (.var s) (by dsimp only [b1, NumTerm.maxVar]; omega))
        (eqB (.var p) (by dsimp only [b1, NumTerm.maxVar]; omega))
        hvs hmd)
    fun vs mode _ hvs hmode => ?_
  exact v0WL (h s p vs mode (by omega) hs hp hvs hmode) (by v0m)

/-- Totality of `dfsStepActive` under `multiRunForm (walkJobSpec spec) W_walk`, `kT < M`, `uT < V_dfs`. -/
def v0_dfsStepActive_tot {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk : Nat)
    (kT uT : NumTerm) (bound : Nat)
    (hRun : multiRunForm (walkJobSpec spec) W_walk ∈ Γ)
    (hkLt : .lt kT (walkM spec) ∈ Γ)
    (huLt : .lt uT (dfsV spec) ∈ Γ)
    (h : ∀ v : Nat, bound < v →
      V0ExtProof (.lt (.var v) (dfsV spec) ::
        dfsStepActive spec W_walk kT uT (.var v) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  refine v0WL (Γ := .lt uT (dfsV spec) :: Γ) ?_ (v0MemCons huLt fun _ hx => hx)
  refine v0_dfsPack_decode_elim spec uT (max bound (bfvBMax spec) + 1)
    fun s p vs mode hs hp hvs hmode => ?_
  have hSub0 : ∀ φ ∈ Γ, φ ∈ (.lt (.var s) (walkQ spec) :: .lt (.var p) (walkQ spec) ::
      .lt (.var vs) (dfsQ3 spec) :: .lt (.var mode) (numConst 3) ::
      .eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode)) :: Γ) :=
    fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx))))
  refine v0ArithOr (.eq (.var mode) .zero) (.lt .zero (.var mode)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.eq_zero_or_pos (ρ mode)).imp decide_eq_true decide_eq_true) ?_ ?_
  · -- `mode = 0`: `v0_dfsDownAt_tot`
    refine v0_dfsDownAt_tot spec W_walk kT uT (.var s) (.var p) (.var vs)
      (max bound mode + 1)
      (.tail _ (hSub0 _ hRun)) (.tail _ (hSub0 _ hkLt)) (.tail _ (hSub0 _ huLt))
      (by v0m) (by v0m) (by v0m)
      fun v hv => ?_
    refine v0Cut1 (dfsStepInnerCase spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs) (.var mode))
      (.andR _ _
        (v0W (.ax (.eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode)))) (by v0m) (by v0m))
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (.eq (.var mode) .zero)) (by v0m) (by v0m))
          (v0W (.ax (dfsDownAt spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs))) (by v0m) (by v0m))))) ?_
    refine v0CutW (dfsStepActive spec W_walk kT uT (.var v))
      (v0_dfsStepActive_intro spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs) (.var mode))
      (by v0m) ?_
    exact v0WL (h v (by omega))
      (v0MemCons (.tail _ (.tail _ (.head _)))
        (v0MemCons (.head _)
          fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hSub0 φ hφ)))))))
  · -- `0 < mode`: split on `1 < s` vs `s ≤ 1`
    refine v0ArithOr (.lt .one (.var s)) (.le (.var s) .one) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom, NumTerm.evalLen]
        exact (Nat.lt_or_ge 1 (ρ s)).imp decide_eq_true decide_eq_true) ?_ ?_
    · -- `0 < mode ∧ 1 < s`: `v0_dfsUpAt_tot`
      refine v0Cut1 (.le .one (.var mode))
        (v0Arith1 (.lt .zero (.var mode)) (.le .one (.var mode)) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
      refine v0_dfsUpAt_tot spec W_walk kT uT (.var s) (.var p) (.var vs) (.var mode)
        (max bound mode + 1)
        (.tail _ (.tail _ (.tail _ (hSub0 _ hRun))))
        (.tail _ (.tail _ (.tail _ (hSub0 _ hkLt))))
        (.tail _ (.tail _ (.tail _ (hSub0 _ huLt))))
        (by v0m) (.head _) (by v0m)
        fun v hv => ?_
      refine v0Cut1 (dfsStepInnerCase spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs) (.var mode))
        (.andR _ _
          (v0W (.ax (.eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode)))) (by v0m) (by v0m))
          (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
            (v0W (.ax (.lt .zero (.var mode))) (by v0m) (by v0m))
            (.andR _ _
              (v0W (.ax (.lt .one (.var s))) (by v0m) (by v0m))
              (v0W (.ax (dfsUpAt spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs) (.var mode)))
                (by v0m) (by v0m))))))) ?_
      refine v0CutW (dfsStepActive spec W_walk kT uT (.var v))
        (v0_dfsStepActive_intro spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs) (.var mode))
        (by v0m) ?_
      exact v0WL (h v (by omega))
        (v0MemCons (.tail _ (.tail _ (.head _)))
          (v0MemCons (.head _)
            fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ (.tail _ (hSub0 φ hφ)))))))))
    · -- `0 < mode ∧ s ≤ 1`: halted root self-loop `v := uT`
      refine v0LetTerm uT (max bound mode + 1) fun v hv => ?_
      refine v0Cut1 (.lt (.var v) (dfsV spec))
        (v0Arith2 (.eq (.var v) uT) (.lt uT (dfsV spec)) (.lt (.var v) (dfsV spec))
          rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (.head _) (.tail _ (.tail _ (.tail _ (hSub0 _ huLt)))) (by v0m)) ?_
      refine v0Cut1 (dfsStepInnerCase spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs) (.var mode))
        (.andR _ _
          (v0W (.ax (.eq uT (dfsPack spec (.var s) (.var p) (.var vs) (.var mode)))) (by v0m) (by v0m))
          (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
            (v0W (.ax (.lt .zero (.var mode))) (by v0m) (by v0m))
            (.andR _ _
              (v0W (.ax (.le (.var s) .one)) (by v0m) (by v0m))
              (v0W (.ax (.eq (.var v) uT)) (by v0m) (by v0m))))))) ?_
      refine v0CutW (dfsStepActive spec W_walk kT uT (.var v))
        (v0_dfsStepActive_intro spec W_walk kT uT (.var v) (.var s) (.var p) (.var vs) (.var mode))
        (by v0m) ?_
      exact v0WL (h v (by omega))
        (v0MemCons (.tail _ (.tail _ (.head _)))
          (v0MemCons (.head _)
            fun φ hφ => .tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ (hSub0 φ hφ))))))))

/-- Functionality of `dfsStepActive` under `multiRunForm (walkJobSpec spec) W_walk` and `kT < M`. -/
def v0_dfsStepActive_fun (spec : BFVSpec) (W_walk : Nat) (kT uT v₁ v₂ : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec),
      dfsStepActive spec W_walk kT uT v₁, dfsStepActive spec W_walk kT uT v₂]
      [.eq v₁ v₂] := by
  refine v0WL (Γ := [dfsStepActive spec W_walk kT uT v₁, dfsStepActive spec W_walk kT uT v₂,
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  refine v0_dfsStepActive_elim spec W_walk kT uT v₁ 0 fun s₁ p₁ vs₁ m₁ _ _ _ _ hmode1 => ?_
  refine v0WL (Γ := [dfsStepActive spec W_walk kT uT v₂,
      .lt (.var s₁) (walkQ spec), .lt (.var p₁) (walkQ spec),
      .lt (.var vs₁) (dfsQ3 spec), .lt (.var m₁) (numConst 3),
      dfsStepInnerCase spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁) (.var m₁),
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  refine v0_dfsStepActive_elim spec W_walk kT uT v₂ m₁ fun s₂ p₂ vs₂ m₂ _ _ _ _ _ => ?_
  dsimp only [dfsStepInnerCase]
  refine v0WL (Γ := [dfsStepInnerCase spec W_walk kT uT v₂ (.var s₂) (.var p₂) (.var vs₂) (.var m₂),
      dfsStepInnerCase spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁) (.var m₁),
      .lt (.var s₁) (walkQ spec), .lt (.var p₁) (walkQ spec),
      .lt (.var vs₁) (dfsQ3 spec), .lt (.var m₁) (numConst 3),
      .lt (.var p₂) (walkQ spec), .lt (.var vs₂) (dfsQ3 spec), .lt (.var m₂) (numConst 3),
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  dsimp only [dfsStepInnerCase]
  refine v0AndL _ _ ?_
  refine v0SwapL _ _ (v0SwapL _ _ ?_)
  refine v0WL (Γ := [.and (.eq uT (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁)))
        (.or (.and (.eq (.var m₁) .zero) (dfsDownAt spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁)))
          (.or (.and (.lt .zero (.var m₁))
                (.and (.lt .one (.var s₁))
                  (dfsUpAt spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁) (.var m₁))))
               (.and (.lt .zero (.var m₁)) (.and (.le (.var s₁) .one) (.eq v₁ uT))))),
      .eq uT (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)),
      .or (.and (.eq (.var m₂) .zero) (dfsDownAt spec W_walk kT uT v₂ (.var s₂) (.var p₂) (.var vs₂)))
        (.or (.and (.lt .zero (.var m₂))
              (.and (.lt .one (.var s₂))
                (dfsUpAt spec W_walk kT uT v₂ (.var s₂) (.var p₂) (.var vs₂) (.var m₂))))
             (.and (.lt .zero (.var m₂)) (.and (.le (.var s₂) .one) (.eq v₂ uT)))),
      .lt (.var s₁) (walkQ spec), .lt (.var p₁) (walkQ spec),
      .lt (.var vs₁) (dfsQ3 spec), .lt (.var m₁) (numConst 3),
      .lt (.var p₂) (walkQ spec), .lt (.var vs₂) (dfsQ3 spec), .lt (.var m₂) (numConst 3),
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  refine v0AndL _ _ ?_
  refine v0Cut1 (.eq (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁))
      (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)))
    (v0Arith2 (.eq uT (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁)))
      (.eq uT (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)))
      (.eq (dfsPack spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁))
        (dfsPack spec (.var s₂) (.var p₂) (.var vs₂) (.var m₂)))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.and (.eq (.var s₁) (.var s₂))
      (.and (.eq (.var p₁) (.var p₂)) (.and (.eq (.var vs₁) (.var vs₂)) (.eq (.var m₁) (.var m₂)))))
    (v0_dfsPack_inj spec (.var s₁) (.var p₁) (.var vs₁) (.var m₁)
      (.var s₂) (.var p₂) (.var vs₂) (.var m₂)) (by v0m) ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
  -- Rewrite `dfsStepInnerCase ... v₂ ... ₂` to `₁`!
  let A4 : List SigmaB0Form :=
    [.eq (.var s₁) (.var s₂), .eq (.var p₁) (.var p₂), .eq (.var vs₁) (.var vs₂), .eq (.var m₁) (.var m₂)]
  have hA4 : ∀ γ ∈ A4, γ.isArithAtom = true := fun γ hγ => by
    simp only [A4, List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl | rfl | rfl <;> rfl
  let cDisp (vT : NumTerm) (s p vs m : Nat) : SigmaB0Form :=
    .or (.and (.eq (.var m) .zero) (dfsDownAt spec W_walk kT uT vT (.var s) (.var p) (.var vs)))
      (.or (.and (.lt .zero (.var m))
            (.and (.lt .one (.var s))
              (dfsUpAt spec W_walk kT uT vT (.var s) (.var p) (.var vs) (.var m))))
           (.and (.lt .zero (.var m)) (.and (.le (.var s) .one) (.eq vT uT))))
  have hDispRew : V0ExtProof (A4 ++ [cDisp v₂ s₂ p₂ vs₂ m₂]) [cDisp v₂ s₁ p₁ vs₁ m₁] := by
    have hSh : SameArithShapeEnv A4 NumTerm.var NumTerm.var
        (cDisp v₂ s₂ p₂ vs₂ m₂) (cDisp v₂ s₁ p₁ vs₁ m₁) :=
      (sameArithShapeEnv_dfsStepInnerCase (u₁ := uT) (u₂ := uT) spec W_walk
        (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.head _))))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.tail _ (.head _)))))).symm)).2
    exact (v0ShapeEqCond A4 hA4 _ _ hSh).1
  refine v0CutW (cDisp v₂ s₁ p₁ vs₁ m₁) hDispRew (by v0m) ?_
  refine v0WL (Γ := [cDisp v₁ s₁ p₁ vs₁ m₁, cDisp v₂ s₁ p₁ vs₁ m₁,
      .lt (.var s₁) (walkQ spec),
      multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
  dsimp only [cDisp]
  refine .orL _ _ (v0AndL _ _ ?_)
    (.orL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
              (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
  · -- `m₁ = 0`
    refine v0WL (Γ := [cDisp v₂ s₁ p₁ vs₁ m₁, .eq (.var m₁) .zero,
        dfsDownAt spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁),
        multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
    dsimp only [cDisp]
    refine .orL _ _ (v0AndL _ _ ?_) (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
    · exact v0WL (v0_dfsDownAt_fun spec W_walk kT uT v₁ v₂ (.var s₁) (.var p₁) (.var vs₁)) (by v0m)
    · exact v0ArithBot2 (.eq (.var m₁) .zero) (.lt .zero (.var m₁)) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
        (by v0m) (by v0m)
    · exact v0ArithBot2 (.eq (.var m₁) .zero) (.lt .zero (.var m₁)) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
        (by v0m) (by v0m)
  · -- `0 < m₁ ∧ 1 < s₁`
    refine v0WL (Γ := [cDisp v₂ s₁ p₁ vs₁ m₁, .lt .zero (.var m₁), .lt .one (.var s₁),
        dfsUpAt spec W_walk kT uT v₁ (.var s₁) (.var p₁) (.var vs₁) (.var m₁),
        .lt (.var s₁) (walkQ spec),
        multiRunForm (walkJobSpec spec) W_walk, .lt kT (walkM spec)]) ?_ (by v0m)
    dsimp only [cDisp]
    refine .orL _ _ (v0AndL _ _ ?_)
      (.orL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
                (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    · exact v0ArithBot2 (.eq (.var m₁) .zero) (.lt .zero (.var m₁)) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
        (by v0m) (by v0m)
    · exact v0WL (v0_dfsUpAt_fun spec W_walk kT uT v₁ v₂ (.var s₁) (.var p₁) (.var vs₁) (.var m₁))
        (by v0m)
    · exact v0ArithBot2 (.lt .one (.var s₁)) (.le (.var s₁) .one) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
        (by v0m) (by v0m)
  · -- `0 < m₁ ∧ s₁ ≤ 1`
    refine v0WL (Γ := [cDisp v₂ s₁ p₁ vs₁ m₁, .lt .zero (.var m₁), .le (.var s₁) .one,
        .eq v₁ uT]) ?_ (by v0m)
    dsimp only [cDisp]
    refine .orL _ _ (v0AndL _ _ ?_)
      (.orL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
                (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    · exact v0ArithBot2 (.eq (.var m₁) .zero) (.lt .zero (.var m₁)) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
        (by v0m) (by v0m)
    · exact v0ArithBot2 (.lt .one (.var s₁)) (.le (.var s₁) .one) rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
        (by v0m) (by v0m)
    · exact v0Arith2 (.eq v₁ uT) (.eq v₂ uT) (.eq v₁ v₂) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)

/-- Unconditionally total and functional `DFS` step body `dfsStepBody spec W_walk kT uT vT`:
executes `dfsStepActive` when `multiRunForm (walkJobSpec spec) W_walk` holds, and self-loops
(`vT = uT`) otherwise. -/
def dfsStepBody (spec : BFVSpec) (W_walk : Nat) (kT uT vT : NumTerm) : SigmaB0Form :=
  .or (.and (.neg (multiRunForm (walkJobSpec spec) W_walk)) (.eq vT uT))
      (.and (multiRunForm (walkJobSpec spec) W_walk) (dfsStepActive spec W_walk kT uT vT))

/-- `dfsStepBody` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsStepBody_hasStrVar (spec : BFVSpec) (W_walk Z : Nat) (kT uT vT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z)
    (hk : kT.hasStrVar Z = false) (hu : uT.hasStrVar Z = false) (hv : vT.hasStrVar Z = false) :
    (dfsStepBody spec W_walk kT uT vT).hasStrVar Z = false := by
  have hRunZ : (multiRunForm (walkJobSpec spec) W_walk).hasStrVar Z = false :=
    multiRunForm_hasStrVar (walkJobSpec spec) W_walk Z hne.symm (walkJobSpec_hasStrVar spec Z hZ)
  dsimp only [dfsStepBody, SigmaB0Form.hasStrVar]
  rw [hRunZ, dfsStepActive_hasStrVar spec W_walk Z kT uT vT hZ hne hk hu hv]
  simp [hu, hv]

/-- `SameArithShapeEnv` congruence for `dfsStepBody` under agreement up to `dfsJobBase`. -/
theorem sameArithShapeEnv_dfsStepBody {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk : Nat)
    {k₁ u₁ v₁ k₂ u₂ v₂ : NumTerm}
    (hBase : ∀ y ≤ dfsJobBase spec W_walk, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L u₁ = evalSub sub₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L v₁ = evalSub sub₂ ρ L v₂) :
    SameArithShapeEnv C sub₁ sub₂
      (dfsStepBody spec W_walk k₁ u₁ v₁)
      (dfsStepBody spec W_walk k₂ u₂ v₂) := by
  have hbL : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have hbR : (multiRunForm (walkJobSpec spec) W_walk).maxVar ≤ dfsJobBase spec W_walk :=
    Nat.le_max_right _ _
  have hRun : SameArithShapeEnv C sub₁ sub₂
      (multiRunForm (walkJobSpec spec) W_walk)
      (multiRunForm (walkJobSpec spec) W_walk) :=
    sameArithShapeEnv_self C _ sub₁ sub₂ fun y hy => hBase y (Nat.le_trans hy hbR)
  exact ⟨⟨hRun, fun ρ L hC => by
      show evalSub sub₁ ρ L v₁ = evalSub sub₁ ρ L u₁ ↔ evalSub sub₂ ρ L v₂ = evalSub sub₂ ρ L u₂
      rw [hv ρ L hC, hu ρ L hC]⟩,
    ⟨hRun, sameArithShapeEnv_dfsStepActive spec W_walk
      (fun y hy => hBase y (Nat.le_trans hy hbL)) hk hu hv⟩⟩

/-- Multi-job specification for iterative binary-tree `DFS` across all `M = 2 * a * W` root nodes. -/
def dfsJobSpec (spec : BFVSpec) (W_walk : Nat) : VLJobSpec where
  kTerm := walkM spec
  vTerm := dfsV spec
  sTerm := dfsS spec
  kVar := dfsJobBase spec W_walk + 1
  uVar := dfsJobBase spec W_walk + 2
  vVar := dfsJobBase spec W_walk + 3
  init := .eq (.var (dfsJobBase spec W_walk + 2)) (dfsInitPack spec)
  step := dfsStepBody spec W_walk
    (.var (dfsJobBase spec W_walk + 1))
    (.var (dfsJobBase spec W_walk + 2))
    (.var (dfsJobBase spec W_walk + 3))
  vars_distinct := by omega
  kTerm_fresh := by
    have := (walkTerms_maxVar_le spec).1
    have : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
    omega
  vTerm_fresh := by
    have := (dfsTerms_maxVar_le spec).2.2
    have : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
    omega
  sTerm_fresh := by
    have := (dfsTerms_maxVar_le spec).2.1
    have : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
    omega

/-- `dfsJobBase spec W_walk + 3 ≤ (dfsJobSpec spec W_walk).maxNumVar`. -/
theorem dfsJobBase_add3_le_dfsJobMax (spec : BFVSpec) (W_walk : Nat) :
    dfsJobBase spec W_walk + 3 ≤ (dfsJobSpec spec W_walk).maxNumVar := by
  show (dfsJobSpec spec W_walk).vVar ≤ (dfsJobSpec spec W_walk).maxNumVar
  exact Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))

/-- `bfvBMax spec < (dfsJobSpec spec W_walk).maxNumVar`. -/
theorem bfvBMax_lt_dfsJobMax (spec : BFVSpec) (W_walk : Nat) :
    bfvBMax spec < (dfsJobSpec spec W_walk).maxNumVar := by
  have h1 : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have h2 := dfsJobBase_add3_le_dfsJobMax spec W_walk
  omega

/-- `dfsJobSpec` preserves absence of string variable `Z ≠ W_walk`. -/
theorem dfsJobSpec_hasStrVar (spec : BFVSpec) (W_walk Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hne : W_walk ≠ Z) :
    (dfsJobSpec spec W_walk).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff] at hZ'
  have hA : spec.aTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.1
  have hW : spec.wTerm.hasStrVar Z = false := hZ'.1.1.1.1.1.2
  have hM : (walkM spec).hasStrVar Z = false := by
    dsimp only [walkM, BFVSpec.lenTerm, NumTerm.hasStrVar]; simp [hA, hW]
  have hDT := dfsTerms_hasStrVar spec Z hZ
  have hInit := dfsInitPack_hasStrVar spec Z hZ
  have hStep := dfsStepBody_hasStrVar spec W_walk Z
    (.var (dfsJobBase spec W_walk + 1))
    (.var (dfsJobBase spec W_walk + 2))
    (.var (dfsJobBase spec W_walk + 3))
    hZ hne rfl rfl rfl
  dsimp only [dfsJobSpec, VLJobSpec.hasStrVar, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hM, hDT.2.1, hDT.2.2, hInit, hStep]

private theorem dfsInit_subK_shape (spec : BFVSpec) (W_walk k : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k) (su : NumTerm) :
    let job := dfsJobSpec spec W_walk
    SameArithShapeEnv [] (updateEnv NumTerm.var job.uVar su) (updateEnv NumTerm.var job.uVar su)
      (job.init.substNum job.kVar (.var k))
      (.eq (.var job.uVar) (dfsInitPack spec)) := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hInitM := dfsInitPack_maxVar_le spec
  have hbL : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have hkv : job.kVar = dfsJobBase spec W_walk + 1 := rfl
  have huv : job.uVar = dfsJobBase spec W_walk + 2 := rfl
  have hk_ne_u : k ≠ job.uVar := by omega
  have h1 := sameArithShapeEnv_substVar (A := []) job.kVar k job.init
    (updateEnv NumTerm.var job.uVar su)
  rw [updateEnv_ne _ _ hk_ne_u] at h1
  have h2 : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k))
      (updateEnv NumTerm.var job.uVar su)
      job.init (.eq (.var job.uVar) (dfsInitPack spec)) := by
    intro ρ L _
    have hR := evalSub_congr_maxVar
      (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k))
      (updateEnv NumTerm.var job.uVar su) ρ L (dfsInitPack spec) fun y hy => by
        rw [updateEnv_ne _ _ (by omega)]
    show (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k) job.uVar).evalLen ρ L =
        evalSub (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k)) ρ L
          (dfsInitPack spec) ↔
      (updateEnv NumTerm.var job.uVar su job.uVar).evalLen ρ L =
        evalSub (updateEnv NumTerm.var job.uVar su) ρ L (dfsInitPack spec)
    rw [hR, updateEnv_ne _ _ (by omega)]
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2

private theorem dfsInitAt_shape (spec : BFVSpec) (W_walk k u : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (_hu : (dfsJobSpec spec W_walk).maxNumVar < u) :
    SameArithShapeEnv [] NumTerm.var NumTerm.var
      ((dfsJobSpec spec W_walk).initAt k u) (.eq (.var u) (dfsInitPack spec)) := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hInitM := dfsInitPack_maxVar_le spec
  have hbL : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have hkv : job.kVar = dfsJobBase spec W_walk + 1 := rfl
  have huv : job.uVar = dfsJobBase spec W_walk + 2 := rfl
  have h1 := job.initAt_shape (A := []) k u hk
  have h2 : SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
      NumTerm.var job.init (.eq (.var u) (dfsInitPack spec)) := by
    intro ρ L _
    have hR := evalSub_congr_maxVar
      (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
      NumTerm.var ρ L (dfsInitPack spec) fun y hy => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
    show (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u) job.uVar).evalLen ρ L =
        evalSub (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u)) ρ L
          (dfsInitPack spec) ↔
      ρ u = evalSub NumTerm.var ρ L (dfsInitPack spec)
    rw [hR, updateEnv_same]; rfl
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2

/-- Totality of `(dfsJobSpec spec W_walk).init` in `V⁰`. -/
def v0_dfsInit_tot (spec : BFVSpec) (W_walk k : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k) :
    let job := dfsJobSpec spec W_walk
    V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
      [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))] := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hInitM := dfsInitPack_maxVar_le spec
  have hbL : bfvBMax spec ≤ dfsJobBase spec W_walk := Nat.le_max_left _ _
  have huv : job.uVar = dfsJobBase spec W_walk + 2 := rfl
  refine v0CutW (.lt (dfsInitPack spec) job.vTerm)
    (v0_dfsInitPack_lt_of_vPos spec) (by v0m) ?_
  exact v0BExWit job.uVar job.vTerm (dfsInitPack spec)
    (job.init.substNum job.kVar (.var k))
    (.eq (dfsInitPack spec) (dfsInitPack spec))
    (sameArithShapeEnv_trans (dfsInit_subK_shape spec W_walk k hk (dfsInitPack spec))
      (fun ρ L _ => by
        have hR := evalSub_upd_fresh job.uVar (t := dfsInitPack spec) (by omega)
          (dfsInitPack spec) ρ L
        show (updateEnv NumTerm.var job.uVar (dfsInitPack spec) job.uVar).evalLen ρ L =
            evalSub (updateEnv NumTerm.var job.uVar (dfsInitPack spec)) ρ L (dfsInitPack spec) ↔
          (dfsInitPack spec).evalLen ρ L = (dfsInitPack spec).evalLen ρ L
        rw [hR, updateEnv_same]))
    (v0W (.ax (.lt (dfsInitPack spec) job.vTerm)) (by v0m) (by v0m))
    (v0WL (v0ArithTrue (.eq (dfsInitPack spec) (dfsInitPack spec)) rfl
      fun _ _ => by simp [satArithAtom]) v0MemNil)

/-- Functionality of `(dfsJobSpec spec W_walk).init` in `V⁰`. -/
def v0_dfsInit_fun (spec : BFVSpec) (W_walk k u₁ u₂ : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu1 : (dfsJobSpec spec W_walk).maxNumVar < u₁)
    (hu2 : (dfsJobSpec spec W_walk).maxNumVar < u₂) :
    let job := dfsJobSpec spec W_walk
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u₁) job.vTerm, .lt (.var u₂) job.vTerm,
      job.initAt k u₁, job.initAt k u₂] [.eq (.var u₁) (.var u₂)] := by
  refine v0CutW (.eq (.var u₁) (dfsInitPack spec))
    (v0ShapeEq _ _ (dfsInitAt_shape spec W_walk k u₁ hk hu1)).1 (by v0m) ?_
  refine v0CutW (.eq (.var u₂) (dfsInitPack spec))
    (v0ShapeEq _ _ (dfsInitAt_shape spec W_walk k u₂ hk hu2)).1 (by v0m) ?_
  exact v0Arith2 (.eq (.var u₁) (dfsInitPack spec)) (.eq (.var u₂) (dfsInitPack spec))
    (.eq (.var u₁) (.var u₂)) rfl rfl rfl
    (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
    (by v0m) (by v0m) (by v0m)

private theorem dfsStep_subKU_shape (spec : BFVSpec) (W_walk k u : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u) (sv : NumTerm) :
    let job := dfsJobSpec spec W_walk
    SameArithShapeEnv [] (updateEnv NumTerm.var job.vVar sv) (updateEnv NumTerm.var job.vVar sv)
      ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
      (dfsStepBody spec W_walk (.var k) (.var u) (.var job.vVar)) := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hkv : job.kVar = dfsJobBase spec W_walk + 1 := rfl
  have huv : job.uVar = dfsJobBase spec W_walk + 2 := rfl
  have hvv : job.vVar = dfsJobBase spec W_walk + 3 := rfl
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
      job.step (dfsStepBody spec W_walk (.var k) (.var u) (.var job.vVar)) :=
    sameArithShapeEnv_dfsStepBody spec W_walk
      (fun y hy _ _ _ => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
      (fun _ _ _ => by
        show (updateEnv (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar (.var u))
              job.kVar (.var k) job.kVar).evalLen _ _ =
          (updateEnv NumTerm.var job.vVar sv k).evalLen _ _
        rw [updateEnv_same, updateEnv_ne _ _ hk_ne_v])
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

/-- Bidirectional `V⁰` bridge between `(dfsJobSpec spec W_walk).stepAt k u v` and
`dfsStepBody spec W_walk (.var k) (.var u) (.var v)`. -/
def v0_dfsStepAt_bridge (spec : BFVSpec) (W_walk k u v : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u)
    (_hv : (dfsJobSpec spec W_walk).maxNumVar < v) :
    V0ExtProof [(dfsJobSpec spec W_walk).stepAt k u v]
      [dfsStepBody spec W_walk (.var k) (.var u) (.var v)] ×
    V0ExtProof [dfsStepBody spec W_walk (.var k) (.var u) (.var v)]
      [(dfsJobSpec spec W_walk).stepAt k u v] := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hvv : job.vVar = dfsJobBase spec W_walk + 3 := rfl
  exact v0SubstShape job.vVar (.var v)
    ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
    (dfsStepBody spec W_walk (.var k) (.var u) (.var v))
    (sameArithShapeEnv_trans (dfsStep_subKU_shape spec W_walk k u hk hu (.var v))
      (sameArithShapeEnv_dfsStepBody spec W_walk
        (fun y hy _ _ _ => by
          show (updateEnv NumTerm.var job.vVar (.var v) y).evalLen _ _ = _
          rw [updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by
          show (updateEnv NumTerm.var job.vVar (.var v) k).evalLen _ _ = _
          rw [updateEnv_ne _ _ (by omega)]; rfl)
        (fun _ _ _ => by
          show (updateEnv NumTerm.var job.vVar (.var v) u).evalLen _ _ = _
          rw [updateEnv_ne _ _ (by omega)]; rfl)
        (fun _ _ _ => by
          show (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen _ _ = _
          rw [updateEnv_same]; rfl)))

/-- Totality of `(dfsJobSpec spec W_walk).step` in `V⁰`. -/
def v0_dfsStep_tot (spec : BFVSpec) (W_walk k u : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u) :
    let job := dfsJobSpec spec W_walk
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
      [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))] := by
  let job := dfsJobSpec spec W_walk
  have hb := dfsJobBase_add3_le_dfsJobMax spec W_walk
  have hvv : job.vVar = dfsJobBase spec W_walk + 3 := rfl
  have witV : ∀ {Γ : List SigmaB0Form} (v : Nat),
      V0ExtProof Γ [.lt (.var v) job.vTerm] →
      V0ExtProof Γ [dfsStepBody spec W_walk (.var k) (.var u) (.var v)] →
      V0ExtProof Γ [.bEx job.vVar job.vTerm
        ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))] :=
    fun v hvLt hvBody =>
      v0BExWit job.vVar job.vTerm (.var v)
        ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
        (dfsStepBody spec W_walk (.var k) (.var u) (.var v))
        (sameArithShapeEnv_trans (dfsStep_subKU_shape spec W_walk k u hk hu (.var v))
          (sameArithShapeEnv_dfsStepBody spec W_walk
            (fun y hy _ _ _ => by
              show (updateEnv NumTerm.var job.vVar (.var v) y).evalLen _ _ = _
              rw [updateEnv_ne _ _ (by omega)])
            (fun _ _ _ => by
              show (updateEnv NumTerm.var job.vVar (.var v) k).evalLen _ _ = _
              rw [updateEnv_ne _ _ (by omega)]; rfl)
            (fun _ _ _ => by
              show (updateEnv NumTerm.var job.vVar (.var v) u).evalLen _ _ = _
              rw [updateEnv_ne _ _ (by omega)]; rfl)
            (fun _ _ _ => by
              show (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen _ _ = _
              rw [updateEnv_same]; rfl)))
        hvLt hvBody
  refine v0LEM (multiRunForm (walkJobSpec spec) W_walk) ?_ ?_
  · refine v0_dfsStepActive_tot spec W_walk (.var k) (.var u) (max k u + 1)
      (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) fun v _ => ?_
    exact witV v
      (v0W (.ax (.lt (.var v) job.vTerm)) (by v0m) (by v0m))
      (.orR₂ _ _ (.andR _ _
        (v0W (.ax (multiRunForm (walkJobSpec spec) W_walk)) (by v0m) (by v0m))
        (v0W (.ax (dfsStepActive spec W_walk (.var k) (.var u) (.var v))) (by v0m) (by v0m))))
  · exact witV u
      (v0W (.ax (.lt (.var u) job.vTerm)) (by v0m) (by v0m))
      (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.neg (multiRunForm (walkJobSpec spec) W_walk))) (by v0m) (by v0m))
        (v0WL (v0ArithTrue (.eq (.var u) (.var u)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))

/-- Functionality of `(dfsJobSpec spec W_walk).step` in `V⁰`. -/
def v0_dfsStep_fun (spec : BFVSpec) (W_walk k u v₁ v₂ : Nat)
    (hk : (dfsJobSpec spec W_walk).maxNumVar < k)
    (hu : (dfsJobSpec spec W_walk).maxNumVar < u)
    (hv1 : (dfsJobSpec spec W_walk).maxNumVar < v₁)
    (hv2 : (dfsJobSpec spec W_walk).maxNumVar < v₂) :
    let job := dfsJobSpec spec W_walk
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
      .lt (.var v₁) job.vTerm, .lt (.var v₂) job.vTerm,
      job.stepAt k u v₁, job.stepAt k u v₂]
      [.eq (.var v₁) (.var v₂)] := by
  let job := dfsJobSpec spec W_walk
  refine v0WL (Γ := [job.stepAt k u v₁, job.stepAt k u v₂, .lt (.var k) job.kTerm]) ?_
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (v0MemCons (.head _) v0MemNil)))
  refine v0Cut1 (dfsStepBody spec W_walk (.var k) (.var u) (.var v₁))
    (v0WL (v0_dfsStepAt_bridge spec W_walk k u v₁ hk hu hv1).1
      (v0MemCons (.head _) v0MemNil)) ?_
  refine v0WL (Γ := [job.stepAt k u v₂, dfsStepBody spec W_walk (.var k) (.var u) (.var v₁),
      .lt (.var k) (walkM spec)]) ?_
    (v0MemCons (.tail _ (.tail _ (.head _)))
      (v0MemCons (.head _)
        (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil)))
  refine v0Cut1 (dfsStepBody spec W_walk (.var k) (.var u) (.var v₂))
    (v0WL (v0_dfsStepAt_bridge spec W_walk k u v₂ hk hu hv2).1
      (v0MemCons (.head _) v0MemNil)) ?_
  refine v0WL (Γ := [dfsStepBody spec W_walk (.var k) (.var u) (.var v₁),
      dfsStepBody spec W_walk (.var k) (.var u) (.var v₂),
      .lt (.var k) (walkM spec)]) ?_
    (v0MemCons (.tail _ (.tail _ (.head _)))
      (v0MemCons (.head _)
        (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil)))
  dsimp only [dfsStepBody]
  refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
  · refine v0Pull2 (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
    · exact v0Arith2 (.eq (.var v₁) (.var u)) (.eq (.var v₂) (.var u)) (.eq (.var v₁) (.var v₂))
        rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m)
    · exact v0W (.negL (multiRunForm (walkJobSpec spec) W_walk)
        (.ax (multiRunForm (walkJobSpec spec) W_walk))) (by v0m) v0MemNil
  · refine v0Pull2 (.orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_))
    · exact v0W (.negL (multiRunForm (walkJobSpec spec) W_walk)
        (.ax (multiRunForm (walkJobSpec spec) W_walk))) (by v0m) v0MemNil
    · exact v0WL (v0_dfsStepActive_fun spec W_walk (.var k) (.var u) (.var v₁) (.var v₂)) (by v0m)

/-- **`VL` Multi-Job Iterative `BFV` Tree-Walk `DFS` Executor (`vl_bfv_dfs`):**
In `VL`, for any `BFVSpec`, `W_walk`, and fresh string variable `W_dfs ≠ W_walk`, there exists the
trajectory bitstring `W_dfs` of length `M * (S_dfs + 1) * V_dfs` satisfying
`multiRunForm (dfsJobSpec spec W_walk) W_dfs`. -/
def vl_bfv_dfs (spec : BFVSpec) (W_walk W_dfs : Nat)
    (hW : spec.hasStrVar W_dfs = false) (hne : W_walk ≠ W_dfs)
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form) :
    VLProof L Γ (.bExStr W_dfs (dfsJobSpec spec W_walk).lenTerm
      (multiRunForm (dfsJobSpec spec W_walk) W_dfs) :: Δ) :=
  vl_multi_run (dfsJobSpec spec W_walk) W_dfs (dfsJobSpec_hasStrVar spec W_walk W_dfs hW hne)
    (v0_dfsInit_tot spec W_walk) (v0_dfsInit_fun spec W_walk)
    (v0_dfsStep_tot spec W_walk) (v0_dfsStep_fun spec W_walk) L Γ Δ

private def v0_dfsCell_congr (spec : BFVSpec) (W_walk W_dfs : Nat)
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

/-- Base-step membership: every `DFS` job `kT < M` starts at `dfsInitPack spec` at `t = 0` when `0 < a`. -/
def v0_dfs_init_mem (spec : BFVSpec) (W_walk W_dfs : Nat) (kT : NumTerm) :
    V0ExtProof [multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .lt .zero spec.aTerm]
      [.mem ((dfsJobSpec spec W_walk).cellIdx kT .zero (dfsInitPack spec)) W_dfs] := by
  let job := dfsJobSpec spec W_walk
  refine v0CutW (.lt (dfsInitPack spec) (dfsV spec))
    (v0_dfsInitPack_lt_of_aPos spec) (by v0m) ?_
  refine v0LetTerm kT (job.maxNumVar + 2) fun k hk => ?_
  refine v0LetTerm (dfsInitPack spec) k fun u hu => ?_
  refine v0Cut1 (.lt (.var k) job.kTerm)
    (v0Arith2 (.eq (.var k) kT) (.lt kT (walkM spec)) (.lt (.var k) job.kTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, job, dfsJobSpec] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var u) job.vTerm)
    (v0Arith2 (.eq (.var u) (dfsInitPack spec)) (.lt (dfsInitPack spec) (dfsV spec))
      (.lt (.var u) job.vTerm) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, job, dfsJobSpec] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  have hkM : job.maxNumVar + 1 < k := by omega
  have huM : job.maxNumVar + 1 < u := by omega
  refine v0CutW (job.initAt k u)
    (v0ShapeEq _ _ (dfsInitAt_shape spec W_walk k u
      (by dsimp only [job] at hk; omega) (by dsimp only [job] at hk; omega))).2 (by v0m) ?_
  refine v0Cut1 (.mem (job.cellIdx (.var k) .zero (.var u)) W_dfs)
    (v0IffMPR (.mem (job.cellIdx (.var k) .zero (.var u)) W_dfs) (job.initAt k u)
      (v0WL (v0_multiRun_base job W_dfs k u hkM huM) (by v0m))
      (v0W (.ax (job.initAt k u)) (by v0m) (by v0m))) ?_
  refine v0Cut1 (.eq .zero .zero)
    (v0WL (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  exact v0WL (v0_dfsCell_congr spec W_walk W_dfs (.var k) .zero (.var u) kT .zero (dfsInitPack spec))
    (by v0m)

/-- Forward `DFS` step: `W_dfs[kT, tT, uT]` and `dfsStepActive spec W_walk kT uT vT` yield
`W_dfs[kT, tT + 1, vT]`. -/
def v0_dfs_step_fwd (spec : BFVSpec) (W_walk W_dfs : Nat) (kT tT uT vT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .lt tT (dfsS spec), .lt uT (dfsV spec), .lt vT (dfsV spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx kT tT uT) W_dfs,
      dfsStepActive spec W_walk kT uT vT]
      [.mem ((dfsJobSpec spec W_walk).cellIdx kT (.add tT .one) vT) W_dfs] := by
  let job := dfsJobSpec spec W_walk
  refine v0LetTerm kT (job.maxNumVar + 2) fun k hk => ?_
  refine v0LetTerm tT k fun t ht => ?_
  refine v0LetTerm uT t fun u hu => ?_
  refine v0LetTerm vT u fun v hv => ?_
  let A : List SigmaB0Form := [.eq (.var k) kT, .eq (.var u) uT, .eq (.var v) vT]
  have hA : ∀ γ ∈ A, γ.isArithAtom = true := fun γ hγ => by
    simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl | rfl <;> rfl
  have hActRew : V0ExtProof (A ++ [dfsStepActive spec W_walk kT uT vT])
      [dfsStepActive spec W_walk (.var k) (.var u) (.var v)] :=
    (v0ShapeEqCond A hA _ _
      (sameArithShapeEnv_dfsStepActive spec W_walk
        (fun _ _ _ _ _ => rfl)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
        (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.head _))))).symm))).1
  refine v0CutW (dfsStepActive spec W_walk (.var k) (.var u) (.var v)) hActRew (by v0m) ?_
  refine v0Cut1 (dfsStepBody spec W_walk (.var k) (.var u) (.var v))
    (.orR₂ _ _ (.andR _ _
      (v0W (.ax (multiRunForm (walkJobSpec spec) W_walk)) (by v0m) (by v0m))
      (v0W (.ax (dfsStepActive spec W_walk (.var k) (.var u) (.var v))) (by v0m) (by v0m)))) ?_
  refine v0CutW (job.stepAt k u v)
    (v0_dfsStepAt_bridge spec W_walk k u v
      (by dsimp only [job] at hk; omega)
      (by dsimp only [job] at hk; omega)
      (by dsimp only [job] at hk; omega)).2 (by v0m) ?_
  refine v0Cut1 (.eq kT (.var k))
    (v0Arith1 (.eq (.var k) kT) (.eq kT (.var k)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; omega) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq tT (.var t))
    (v0Arith1 (.eq (.var t) tT) (.eq tT (.var t)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; omega) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq uT (.var u))
    (v0Arith1 (.eq (.var u) uT) (.eq uT (.var u)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; omega) (by v0m) (by v0m)) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.var t) (.var u)) W_dfs)
    (v0_dfsCell_congr spec W_walk W_dfs kT tT uT (.var k) (.var t) (.var u)) (by v0m) ?_
  refine v0Cut1 (.lt (.var k) job.kTerm)
    (v0Arith2 (.eq (.var k) kT) (.lt kT (walkM spec)) (.lt (.var k) job.kTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, job, dfsJobSpec] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var t) job.sTerm)
    (v0Arith2 (.eq (.var t) tT) (.lt tT (dfsS spec)) (.lt (.var t) job.sTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, job, dfsJobSpec] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var u) job.vTerm)
    (v0Arith2 (.eq (.var u) uT) (.lt uT (dfsV spec)) (.lt (.var u) job.vTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, job, dfsJobSpec] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var v) job.vTerm)
    (v0Arith2 (.eq (.var v) vT) (.lt vT (dfsV spec)) (.lt (.var v) job.vTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, job, dfsJobSpec] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) W_dfs)
    (v0_multiRun_step_bwd_y job W_dfs k t u v (by omega) (by omega) (by omega) (by omega))
    (by v0m) ?_
  refine v0Cut1 (.eq (.add (.var t) .one) (.add tT .one))
    (v0Arith1 (.eq (.var t) tT) (.eq (.add (.var t) .one) (.add tT .one)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  exact v0WL (v0_dfsCell_congr spec W_walk W_dfs
    (.var k) (.add (.var t) .one) (.var v) kT (.add tT .one) vT) (by v0m)

/-- Inverse `DFS` step: `W_dfs[kT, tT, uT]` and `W_dfs[kT, tT + 1, vT]` imply
`dfsStepActive spec W_walk kT uT vT`. -/
def v0_dfs_step_inv (spec : BFVSpec) (W_walk W_dfs : Nat) (kT tT uT vT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .lt tT (dfsS spec), .lt uT (dfsV spec), .lt vT (dfsV spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx kT tT uT) W_dfs,
      .mem ((dfsJobSpec spec W_walk).cellIdx kT (.add tT .one) vT) W_dfs]
      [dfsStepActive spec W_walk kT uT vT] := by
  let job := dfsJobSpec spec W_walk
  refine v0_dfsStepActive_tot spec W_walk kT uT 0
    (.head _) (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    fun v' _ => ?_
  refine v0CutW (.mem (job.cellIdx kT (.add tT .one) (.var v')) W_dfs)
    (v0_dfs_step_fwd spec W_walk W_dfs kT tT uT (.var v')) (by v0m) ?_
  refine v0LetTerm kT (max (job.maxNumVar + 2) v' + 1) fun k hk => ?_
  refine v0Cut1 (.eq kT (.var k))
    (v0Arith1 (.eq (.var k) kT) (.eq kT (.var k)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; omega) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (.add tT .one) (.add tT .one))
    (v0WL (v0ArithTrue (.eq (.add tT .one) (.add tT .one)) rfl
      fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq vT vT)
    (v0WL (v0ArithTrue (.eq vT vT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq (.var v') (.var v'))
    (v0WL (v0ArithTrue (.eq (.var v') (.var v')) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.add tT .one) vT) W_dfs)
    (v0_dfsCell_congr spec W_walk W_dfs kT (.add tT .one) vT (.var k) (.add tT .one) vT) (by v0m) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.add tT .one) (.var v')) W_dfs)
    (v0_dfsCell_congr spec W_walk W_dfs kT (.add tT .one) (.var v') (.var k) (.add tT .one) (.var v'))
    (by v0m) ?_
  refine v0Cut1 (.lt (.var k) job.kTerm)
    (v0Arith2 (.eq (.var k) kT) (.lt kT (walkM spec)) (.lt (.var k) job.kTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, job, dfsJobSpec] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (.add tT .one) job.sTerm)
    (v0Arith1 (.lt tT (dfsS spec)) (.le (.add tT .one) job.sTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, job, dfsJobSpec, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.eq vT (.var v'))
    (v0_multiRun_unique job W_dfs k
      (v0_dfsInit_fun spec W_walk) (v0_dfsStep_fun spec W_walk) (by omega)
      (.add tT .one) vT (.var v')) (by v0m) ?_
  let Av : List SigmaB0Form := [.eq vT (.var v')]
  have hAv : ∀ γ ∈ Av, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl; rfl
  exact v0WL ((v0ShapeEqCond Av hAv _ _
    (sameArithShapeEnv_dfsStepActive spec W_walk
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm))).1) (by v0m)

private def dfsPersistPred (spec : BFVSpec) (W_walk W_dfs : Nat)
    (kT t₁ uT : NumTerm) : TermPredForm :=
  let B := max (bfvBMax spec) (max kT.maxVar (max t₁.maxVar uT.maxVar))
  { boundVar := B + 1
    pred := fun τ =>
      .imp (.and (.le t₁ τ) (.le τ (dfsS spec)))
        (.mem ((dfsJobSpec spec W_walk).cellIdx kT τ uT) W_dfs)
    pred_maxVar := fun τ => by
      have hDT := dfsTerms_maxVar_le spec
      dsimp only [dfsJobSpec, VLJobSpec.cellIdx, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      have : bfvBMax spec ≤ B ∧ kT.maxVar ≤ B ∧ t₁.maxVar ≤ B ∧ uT.maxVar ≤ B := by
        dsimp only [B]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      omega
    pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
      have hDT := dfsTerms_maxVar_le spec
      have hb : bfvBMax spec ≤ B ∧ kT.maxVar ≤ B ∧ t₁.maxVar ≤ B ∧ uT.maxVar ≤ B := by
        dsimp only [B]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      have hS : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L (dfsS spec) = evalSub s₂ ρ L (dfsS spec) :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsS spec) fun y hy => hf y (by omega) ρ L hC
      have hV : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L (dfsV spec) = evalSub s₂ ρ L (dfsV spec) :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L (dfsV spec) fun y hy => hf y (by omega) ρ L hC
      have hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L kT = evalSub s₂ ρ L kT :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L kT fun y hy => hf y (by omega) ρ L hC
      have ht1 : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₁ :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L t₁ fun y hy => hf y (by omega) ρ L hC
      have hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L uT = evalSub s₂ ρ L uT :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L uT fun y hy => hf y (by omega) ρ L hC
      exact ⟨⟨fun ρ L hC => by
          show evalSub s₁ ρ L t₁ ≤ evalSub s₁ ρ L τ₁ ↔ evalSub s₂ ρ L t₁ ≤ evalSub s₂ ρ L τ₂
          rw [ht1 ρ L hC, hτ ρ L hC],
        fun ρ L hC => by
          show evalSub s₁ ρ L τ₁ ≤ evalSub s₁ ρ L (dfsS spec) ↔
            evalSub s₂ ρ L τ₂ ≤ evalSub s₂ ρ L (dfsS spec)
          rw [hτ ρ L hC, hS ρ L hC]⟩,
        ⟨rfl, fun ρ L hC => by
          dsimp only [dfsJobSpec, VLJobSpec.cellIdx]
          show ((evalSub s₁ ρ L kT * (evalSub s₁ ρ L (dfsS spec) + 1)) + evalSub s₁ ρ L τ₁) *
              evalSub s₁ ρ L (dfsV spec) + evalSub s₁ ρ L uT =
            ((evalSub s₂ ρ L kT * (evalSub s₂ ρ L (dfsS spec) + 1)) + evalSub s₂ ρ L τ₂) *
              evalSub s₂ ρ L (dfsV spec) + evalSub s₂ ρ L uT
          rw [hk ρ L hC, hS ρ L hC, hτ ρ L hC, hV ρ L hC, hu ρ L hC]⟩⟩ }

private def v0_dfs_fixedPoint_persist (spec : BFVSpec) (W_walk W_dfs : Nat)
    (kT t₁ t₂ uT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .lt uT (dfsV spec),
      dfsStepActive spec W_walk kT uT uT,
      .mem ((dfsJobSpec spec W_walk).cellIdx kT t₁ uT) W_dfs,
      .le t₁ t₂, .le t₂ (dfsS spec)]
      [.mem ((dfsJobSpec spec W_walk).cellIdx kT t₂ uT) W_dfs] := by
  let Pr := dfsPersistPred spec W_walk W_dfs kT t₁ uT
  let Γ0 : List SigmaB0Form :=
    [multiRunForm (walkJobSpec spec) W_walk,
     multiRunForm (dfsJobSpec spec W_walk) W_dfs,
     .lt kT (walkM spec), .lt uT (dfsV spec),
     dfsStepActive spec W_walk kT uT uT,
     .mem ((dfsJobSpec spec W_walk).cellIdx kT t₁ uT) W_dfs]
  have hind : V0ExtProof Γ0 [Pr.pred t₂] :=
    v0IndPred Pr Γ0 [] t₂
      (by
        dsimp only [Pr, dfsPersistPred]
        refine v0ImpR _ _ (v0AndL _ _ ?_)
        refine v0Cut1 (.eq t₁ .zero)
          (v0Arith1 (.le t₁ .zero) (.eq t₁ .zero) rfl rfl
            (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (by v0m) (by v0m)) ?_
        refine v0Cut1 (.eq kT kT)
          (v0WL (v0ArithTrue (.eq kT kT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
        refine v0Cut1 (.eq uT uT)
          (v0WL (v0ArithTrue (.eq uT uT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
        exact v0WL (v0_dfsCell_congr spec W_walk W_dfs kT t₁ uT kT .zero uT) (by v0m))
      (fun z _ => by
        dsimp only [Pr, dfsPersistPred]
        refine v0ImpR _ _ (v0AndL _ _ ?_)
        refine v0ArithOr (.lt (.var z) t₁) (.le t₁ (.var z)) rfl rfl
          (fun ρ L => by
            simp only [satArithAtom, NumTerm.evalLen]
            exact (Nat.lt_or_ge (ρ z) (t₁.evalLen ρ L)).imp decide_eq_true decide_eq_true) ?_ ?_
        · -- `z < t₁` and `t₁ ≤ z + 1` -> `t₁ = z + 1`
          refine v0Cut1 (.eq t₁ (.add (.var z) .one))
            (v0Arith2 (.lt (.var z) t₁) (.le t₁ (.add (.var z) .one))
              (.eq t₁ (.add (.var z) .one)) rfl rfl rfl
              (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (by v0m) (by v0m) (by v0m)) ?_
          refine v0Cut1 (.eq kT kT)
            (v0WL (v0ArithTrue (.eq kT kT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
          refine v0Cut1 (.eq uT uT)
            (v0WL (v0ArithTrue (.eq uT uT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
          exact v0WL (v0_dfsCell_congr spec W_walk W_dfs kT t₁ uT kT (.add (.var z) .one) uT)
            (by v0m)
        · -- `t₁ ≤ z` and `z + 1 ≤ S_dfs` -> `z ≤ S_dfs` and `z < S_dfs`
          refine v0Cut1 (.le (.var z) (dfsS spec))
            (v0Arith1 (.le (.add (.var z) .one) (dfsS spec)) (.le (.var z) (dfsS spec)) rfl rfl
              (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
              (by v0m) (by v0m)) ?_
          refine v0Cut1 (.lt (.var z) (dfsS spec))
            (v0Arith1 (.le (.add (.var z) .one) (dfsS spec)) (.lt (.var z) (dfsS spec)) rfl rfl
              (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
              (by v0m) (by v0m)) ?_
          refine v0WL (Γ := [.imp (.and (.le t₁ (.var z)) (.le (.var z) (dfsS spec)))
                (.mem ((dfsJobSpec spec W_walk).cellIdx kT (.var z) uT) W_dfs),
              .le t₁ (.var z), .le (.var z) (dfsS spec), .lt (.var z) (dfsS spec),
              multiRunForm (walkJobSpec spec) W_walk,
              multiRunForm (dfsJobSpec spec W_walk) W_dfs,
              .lt kT (walkM spec), .lt uT (dfsV spec),
              dfsStepActive spec W_walk kT uT uT]) ?_ (by v0m)
          refine v0ImpL _ _
            (.andR _ _ (v0W (.ax (.le t₁ (.var z))) (by v0m) (by v0m))
              (v0W (.ax (.le (.var z) (dfsS spec))) (by v0m) (by v0m))) ?_
          exact v0WL (v0_dfs_step_fwd spec W_walk W_dfs kT (.var z) uT uT) (by v0m))
  refine v0CutW (Pr.pred t₂) hind (by v0m) ?_
  dsimp only [Pr, dfsPersistPred]
  exact v0ImpL _ _
    (.andR _ _ (v0W (.ax (.le t₁ t₂)) (by v0m) (by v0m))
      (v0W (.ax (.le t₂ (dfsS spec))) (by v0m) (by v0m)))
    (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx kT t₂ uT) W_dfs)) (by v0m) (by v0m))

/-- Root-halted persistence: once `DFS` job `kT < M` reaches a halted root state
`dfsPack spec sT pT vsT modeT` (`sT ≤ 1`, `0 < modeT < 3`) at step `t₁`, it stays in that exact
packed state at every step `t₂` with `t₁ ≤ t₂ ≤ S_dfs`. -/
def v0_dfs_halted_persist (spec : BFVSpec) (W_walk W_dfs : Nat)
    (kT t₁ t₂ sT pT vsT modeT : NumTerm) :
    V0ExtProof [multiRunForm (walkJobSpec spec) W_walk,
      multiRunForm (dfsJobSpec spec W_walk) W_dfs,
      .lt kT (walkM spec), .le t₁ t₂, .le t₂ (dfsS spec),
      .lt sT (walkQ spec), .lt pT (walkQ spec),
      .lt vsT (dfsQ3 spec), .lt modeT (numConst 3),
      .le sT .one, .lt .zero modeT,
      .mem ((dfsJobSpec spec W_walk).cellIdx kT t₁ (dfsPack spec sT pT vsT modeT)) W_dfs]
      [.mem ((dfsJobSpec spec W_walk).cellIdx kT t₂ (dfsPack spec sT pT vsT modeT)) W_dfs] := by
  let uH := dfsPack spec sT pT vsT modeT
  refine v0CutW (.lt uH (dfsV spec)) (v0_dfsPack_lt spec sT pT vsT modeT) (by v0m) ?_
  refine v0Cut1 (dfsStepInnerCase spec W_walk kT uH uH sT pT vsT modeT)
    (.andR _ _
      (v0WL (v0ArithTrue (.eq uH uH) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
      (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
        (v0W (.ax (.lt .zero modeT)) (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax (.le sT .one)) (by v0m) (by v0m))
          (v0WL (v0ArithTrue (.eq uH uH) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)))))) ?_
  refine v0CutW (dfsStepActive spec W_walk kT uH uH)
    (v0_dfsStepActive_intro spec W_walk kT uH uH sT pT vsT modeT) (by v0m) ?_
  exact v0WL (v0_dfs_fixedPoint_persist spec W_walk W_dfs kT t₁ t₂ uH) (by v0m)

end PNP.VLVNLSecondOrder
