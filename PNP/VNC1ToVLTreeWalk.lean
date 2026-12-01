/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToVLTreeWalkInd

/-!
# `VNC¹ ⊆ VL` Completion: Bottom-Up Tree Induction, `vl_derives_bfv`, & `vnc1_sub_vl`

This module completes the syntactic proof-theoretic inclusion `VNC¹ ⊆ VL` in the 7-tier
Cook–Nguyen (2010, Chapter IX, *Logical Foundations of Proof Complexity*) bounded-arithmetic
lattice atop `PNP.VNC1ToVLTreeWalkInd`:

1. **Output-Bit & Gate Bridges (`dfsOutBit`, `v0_dfsOutBit_iff_rm2`, `v0_dfsGate_iff_bfvNodeMJ`):**
   Connects the halted `DFS` output cell `W_dfs[mj, S_dfs, dfsPack 1 0 0 2]` to `rm = 2` via
   halted persistence and packed-state uniqueness, and bridges `dfsGateForm` on packed 7-bit
   masks to `bfvNodeMJ`.
2. **Bottom-Up `Σ^B_0`-Induction (`bfvRunGoodAt`, `bfvRunGoodPref`, `v0_all_nodes_dfsRunGood`):**
   Proves in `V⁰` by `Σ^B_0`-induction over `k ≤ 2 * a` that every tree node `(m, j)` with
   `0 < m < 2 * a` and `j < W` has a valid `dfsRunGoodForm` certificate in `W_dfs`.
3. **`VL` Derivation of `BFV` & Inclusion (`vl_derives_bfv`, `vnc1_sub_vl_cn`, `vnc1_sub_vl`):**
   Runs `vl_multi_run` on `walkJobSpec` and `dfsJobSpec`, extracts the evaluation vector `Y` via
   `Σ^B_0`-comprehension (`cnCompCut`), derives `bfvForm spec Y` inside `VLProof`, and compiles
   every `VNC1Proof` (`SecondOrderProof .vnc1`) and `CookNguyenProof .vnc1` into `VLProof`.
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
  v0lhs6; v0lhs6; v0lhs6; v0lhs6; v0lhs6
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

private def v0LEM {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hPos : V0ExtProof (φ :: Γ) Δ) (hNeg : V0ExtProof (.neg φ :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  .cut (.neg φ) (.negR φ hPos) hNeg

private theorem bfvSpec_aW_hasStrVar (spec : BFVSpec) {Z : Nat} (hZ : spec.hasStrVar Z = false) :
    spec.aTerm.hasStrVar Z = false ∧ spec.wTerm.hasStrVar Z = false := by
  dsimp only [BFVSpec.hasStrVar] at hZ
  simp only [Bool.or_eq_false_iff] at hZ
  exact ⟨hZ.1.1.1.1.1.1, hZ.1.1.1.1.1.2⟩

private theorem bfvTapForm_hasStrVar' (spec : BFVSpec) (W Z : Nat) (r : Fin 7)
    (hZ : spec.hasStrVar Z = false) (hne : W ≠ Z) :
    (bfvTapForm spec W r).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ'
  have hW := hZ'.1.1.1.1.1.2
  have hsel : (spec.sel r).hasStrVar Z = false := Bool.eq_false_iff.mpr (hZ'.2 r (List.mem_finRange r))
  have hsub := sigmaB0Form_hasStrVar_substNum Z spec.dVar
    (.var (max (max spec.mVar (max spec.jVar spec.dVar))
      (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1)) (spec.sel r) hsel rfl
  dsimp only [bfvTapForm, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  rw [hW, hsel, hsub]; simp [hne]

private theorem bfvForm_hasStrVar' (spec : BFVSpec) (W Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hne : W ≠ Z) : (bfvForm spec W).hasStrVar Z = false := by
  have hZ' := hZ
  dsimp only [BFVSpec.hasStrVar] at hZ'
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hZ'
  have ha := hZ'.1.1.1.1.1.1; have hw := hZ'.1.1.1.1.1.2; have hl := hZ'.1.1.1.1.2
  have hg0 := hZ'.1.1.1.2; have hg1 := hZ'.1.1.2; have hg2 := hZ'.1.2
  have hnode : (bfvNodeForm spec W).hasStrVar Z = false :=
    bfvGateForm_hasStrVar Z _ _ _ _ _ _ _ _ _ _
      ⟨hg0, hg1, hg2,
       bfvTapForm_hasStrVar' spec W Z 0 hZ hne, bfvTapForm_hasStrVar' spec W Z 1 hZ hne,
       bfvTapForm_hasStrVar' spec W Z 2 hZ hne, bfvTapForm_hasStrVar' spec W Z 3 hZ hne,
       bfvTapForm_hasStrVar' spec W Z 4 hZ hne, bfvTapForm_hasStrVar' spec W Z 5 hZ hne,
       bfvTapForm_hasStrVar' spec W Z 6 hZ hne⟩
  dsimp only [bfvForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [ha, hw, hl, hnode, hne]

private theorem sigmaB0RenameStr_propSchema' (Y Z : Nat) (env : Nat → SigmaB0Form) :
    ∀ p : PropSchema, sigmaB0RenameStr Y Z (p.toSigmaB0 env) =
      p.toSigmaB0 (fun i => sigmaB0RenameStr Y Z (env i))
  | .const _ => rfl
  | .atom _ => rfl
  | .neg a => congrArg SigmaB0Form.neg (sigmaB0RenameStr_propSchema' Y Z env a)
  | .and a b =>
      congrArg₂ SigmaB0Form.and
        (sigmaB0RenameStr_propSchema' Y Z env a) (sigmaB0RenameStr_propSchema' Y Z env b)
  | .or a b =>
      congrArg₂ SigmaB0Form.or
        (sigmaB0RenameStr_propSchema' Y Z env a) (sigmaB0RenameStr_propSchema' Y Z env b)
  | .imp a b =>
      congrArg₂ (fun x y => SigmaB0Form.or (.neg x) y)
        (sigmaB0RenameStr_propSchema' Y Z env a) (sigmaB0RenameStr_propSchema' Y Z env b)
  | .iff a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema' Y Z env a, sigmaB0RenameStr_propSchema' Y Z env b]
  | .xorS a b => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.xorForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema' Y Z env a, sigmaB0RenameStr_propSchema' Y Z env b]
  | .majS a b c => by
      dsimp only [PropSchema.toSigmaB0, majForm, SigmaB0Form.xorForm, sigmaB0RenameStr]
      rw [sigmaB0RenameStr_propSchema' Y Z env a, sigmaB0RenameStr_propSchema' Y Z env b,
        sigmaB0RenameStr_propSchema' Y Z env c]

private theorem sigmaB0RenameStr_bfvForm' (spec : BFVSpec) (Y Z : Nat)
    (hY : spec.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (bfvForm spec Y) = bfvForm spec Z := by
  dsimp only [BFVSpec.hasStrVar] at hY
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hY
  have ha := hY.1.1.1.1.1.1; have hw := hY.1.1.1.1.1.2; have hl := hY.1.1.1.1.2
  have hg0 := hY.1.1.1.2; have hg1 := hY.1.1.2; have hg2 := hY.1.2
  have htap : ∀ r : Fin 7, sigmaB0RenameStr Y Z (bfvTapForm spec Y r) = bfvTapForm spec Z r := fun r => by
    have hsel : (spec.sel r).hasStrVar Y = false := Bool.eq_false_iff.mpr (hY.2 r (List.mem_finRange r))
    have hsub := sigmaB0Form_hasStrVar_substNum Y spec.dVar
      (.var (max (max spec.mVar (max spec.jVar spec.dVar))
        (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1)) (spec.sel r) hsel rfl
    dsimp only [bfvTapForm, sigmaB0RenameStr, numTermRenameStr]
    rw [numTermRenameStr_unused Y Z spec.wTerm hw,
      sigmaB0RenameStr_unused Y Z (spec.sel r) hsel,
      sigmaB0RenameStr_unused Y Z _ hsub]
    simp
  have hnode : sigmaB0RenameStr Y Z (bfvNodeForm spec Y) = bfvNodeForm spec Z := by
    dsimp only [bfvNodeForm, bfvGateForm]
    rw [sigmaB0RenameStr_propSchema']
    congr 1; funext i
    match i with
    | 0 => exact sigmaB0RenameStr_unused Y Z spec.g0 hg0
    | 1 => exact sigmaB0RenameStr_unused Y Z spec.g1 hg1
    | 2 => exact sigmaB0RenameStr_unused Y Z spec.g2 hg2
    | 3 => exact htap 0 | 4 => exact htap 1 | 5 => exact htap 2 | 6 => exact htap 3
    | 7 => exact htap 4 | 8 => exact htap 5 | 9 => exact htap 6
    | _ + 10 => rfl
  dsimp only [bfvForm, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  rw [numTermRenameStr_unused Y Z spec.aTerm ha, numTermRenameStr_unused Y Z spec.wTerm hw,
    sigmaB0RenameStr_unused Y Z spec.leaf hl, hnode]
  simp

private theorem dfsJobSpec_lenTerm_hasStrVar (job : VLJobSpec) {Z : Nat}
    (hZ : job.hasStrVar Z = false) : job.lenTerm.hasStrVar Z = false := by
  dsimp only [VLJobSpec.hasStrVar] at hZ
  simp only [Bool.or_eq_false_iff] at hZ
  dsimp only [VLJobSpec.lenTerm, NumTerm.hasStrVar]
  simp [hZ.1.1.1.1, hZ.1.1.1.2, hZ.1.1.2]

private theorem walkQ_hasStrVar (spec : BFVSpec) {Z : Nat} (hZ : spec.hasStrVar Z = false) :
    (walkQ spec).hasStrVar Z = false := by
  have ha := (bfvSpec_aW_hasStrVar spec hZ).1
  dsimp only [walkQ, NumTerm.hasStrVar]; simp [ha]

/-! ## Section 1: Output-Bit Bridge (`v0_dfsOutBit_iff_rm2`) & Gate Congruence -/

/-- `Σ^B_0` formula reading the halted `DFS` output bit (`retMode = 2` at final time `dfsS spec`)
for root cell `mjT`. -/
def dfsOutBit (spec : BFVSpec) (W_walk W_dfs : Nat) (mjT : NumTerm) : SigmaB0Form :=
  .mem ((dfsJobSpec spec W_walk).cellIdx mjT (dfsS spec)
    (dfsPack spec .one .zero .zero (numConst 2))) W_dfs

/-- `dfsOutBit` preserves absence of string variable `Z` whenever `Z ≠ W_dfs` and `spec` is fresh. -/
theorem dfsOutBit_hasStrVar (spec : BFVSpec) (W_walk W_dfs Z : Nat) (mjT : NumTerm)
    (hZ : spec.hasStrVar Z = false) (hne : W_dfs ≠ Z) (hmj : mjT.hasStrVar Z = false) :
    (dfsOutBit spec W_walk W_dfs mjT).hasStrVar Z = false := by
  have hQ := walkQ_hasStrVar spec hZ
  have ⟨hQ3, hS, hV⟩ := dfsTerms_hasStrVar spec Z hZ
  have hnc : ∀ k, (numConst k).hasStrVar Z = false := fun k => numConst_hasStrVar Z k
  dsimp only [dfsOutBit, dfsJobSpec, VLJobSpec.cellIdx, dfsPack, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hmj, hS, hV, hQ, hQ3, hnc, hne]

/-- Bridges a `dfsRunGoodForm` certificate at `(mjT, effMT, TT, rmT)` to `rmT = 2 ↔ dfsOutBit mjT`
via halted persistence (`v0_dfs_halted_persist`) and packed-state uniqueness (`v0_dfs_unique_pack`). -/
def v0_dfsOutBit_iff_rm2 (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT rmT : NumTerm) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero spec.aTerm, .lt mjT (walkM spec), .lt TT (.add (dfsS spec) .one),
      dfsRunGoodForm spec W_walk W_dfs mjT effMT TT rmT]
      [.iff (.eq rmT (numConst 2)) (dfsOutBit spec W_walk W_dfs mjT)] := by
  have hUnpack : V0ExtProof [dfsRunGoodForm spec W_walk W_dfs mjT effMT TT rmT]
      [.and (.le .one rmT)
        (.and (.lt rmT (numConst 3))
          (.mem ((dfsJobSpec spec W_walk).cellIdx mjT TT
            (dfsPack spec .one .zero .zero rmT)) W_dfs))] := by
    dsimp only [dfsRunGoodForm]
    refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    refine v0AndL _ _ (v0SwapL _ _ (v0SwapL _ _ ?_))
    -- Context: `[rmT < 3, 1 ≤ rmT, mem ∧ bAll, time, 1 ≤ T]`
    refine v0WL (Γ := [.and (.mem ((dfsJobSpec spec W_walk).cellIdx mjT TT
        (dfsPack spec .one .zero .zero rmT)) W_dfs) _, .le .one rmT, .lt rmT (numConst 3)])
      (v0AndL _ _ (.andR _ _
        (v0W (.ax (.le .one rmT)) (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax (.lt rmT (numConst 3))) (by v0m) (by v0m))
          (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mjT TT
            (dfsPack spec .one .zero .zero rmT)) W_dfs)) (by v0m) (by v0m)))))
      (v0MemCons (.tail _ (.tail _ (.head _)))
        (v0MemCons (.head _)
          (v0MemCons (.tail _ (.head _)) v0MemNil)))
  refine v0CutW _ hUnpack (by v0m) ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
  refine v0Cut1 (.le TT (dfsS spec))
    (v0Arith1 (.lt TT (.add (dfsS spec) .one)) (.le TT (dfsS spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (dfsS spec) (dfsS spec))
    (v0WL (v0ArithTrue (.le (dfsS spec) (dfsS spec)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt .one (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (walkQ spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (walkQ spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (dfsQ3 spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (dfsQ3 spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsQ3, NumTerm.evalLen] at h1 ⊢
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le .one .one)
    (v0WL (v0ArithTrue (.le .one .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.lt .zero rmT)
    (v0Arith1 (.le .one rmT) (.lt .zero rmT) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (numConst 2) (numConst 3))
    (v0WL (v0ArithTrue (.lt (numConst 2) (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  have hPers : V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt mjT (walkM spec), .le TT (dfsS spec), .le (dfsS spec) (dfsS spec),
      .lt .one (walkQ spec), .lt .zero (walkQ spec), .lt .zero (dfsQ3 spec),
      .lt rmT (numConst 3), .le .one .one, .lt .zero rmT,
      .mem ((dfsJobSpec spec W_walk).cellIdx mjT TT (dfsPack spec .one .zero .zero rmT)) W_dfs]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mjT (dfsS spec)
        (dfsPack spec .one .zero .zero rmT)) W_dfs] :=
    v0AndL _ _ (v0_dfs_halted_persist spec W_walk W_dfs mjT TT (dfsS spec) .one .zero .zero rmT)
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjT (dfsS spec)
      (dfsPack spec .one .zero .zero rmT)) W_dfs) hPers (by v0m) ?_
  refine v0IffR (.eq rmT (numConst 2)) (dfsOutBit spec W_walk W_dfs mjT) ?_ ?_
  · refine v0Cut1 (.eq mjT mjT)
      (v0WL (v0ArithTrue (.eq mjT mjT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
    refine v0Cut1 (.eq (dfsS spec) (dfsS spec))
      (v0WL (v0ArithTrue (.eq (dfsS spec) (dfsS spec)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
    refine v0Cut1 (.eq (dfsPack spec .one .zero .zero rmT) (dfsPack spec .one .zero .zero (numConst 2)))
      (v0Arith1 (.eq rmT (numConst 2))
        (.eq (dfsPack spec .one .zero .zero rmT) (dfsPack spec .one .zero .zero (numConst 2))) rfl rfl
        (fun _ _ h1 => by dsimp only [satArithAtomP, dfsPack, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (by v0m) (by v0m)) ?_
    exact v0WL (v0_dfsCell_congrEq spec W_walk W_dfs
      mjT (dfsS spec) (dfsPack spec .one .zero .zero rmT)
      mjT (dfsS spec) (dfsPack spec .one .zero .zero (numConst 2))) (by v0m)
  · refine v0CutW (.and (.eq .one .one) (.and (.eq .zero .zero)
        (.and (.eq .zero .zero) (.eq rmT (numConst 2)))))
      (v0_dfs_unique_pack spec W_walk W_dfs mjT (dfsS spec)
        .one .zero .zero rmT .one .zero .zero (numConst 2))
      (by v0m) ?_
    refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
    exact v0W (.ax (.eq rmT (numConst 2))) (by v0m) (by v0m)

private def mask7HiLo' (r : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : NumTerm) : NumTerm × NumTerm :=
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

private def mask7Pick' (r : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : NumTerm) : NumTerm :=
  match r.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6

private theorem mask7Pick'_eval (r : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : NumTerm) (ρ L : Nat → Nat) :
    (mask7Pick' r b0 b1 b2 b3 b4 b5 b6).evalLen ρ L =
      match r.val with
      | 0 => b0.evalLen ρ L | 1 => b1.evalLen ρ L | 2 => b2.evalLen ρ L
      | 3 => b3.evalLen ρ L | 4 => b4.evalLen ρ L | 5 => b5.evalLen ρ L
      | _ => b6.evalLen ρ L := by
  rcases r with ⟨rv, hrv⟩
  have hrc : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem mask7_bit_forward' (r : Fin 7) (m hi lo b0 b1 b2 b3 b4 b5 b6 : Nat)
    (h1 : m = (hi * 2 + 1) * 2 ^ r.val + lo) (hlo : lo < 2 ^ r.val)
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2) (hb3 : b3 < 2)
    (hb4 : b4 < 2) (hb5 : b5 < 2) (hb6 : b6 < 2)
    (h2 : m = b0 + (2 * b1 + (4 * b2 + (8 * b3 + (16 * b4 + (32 * b5 + 64 * b6)))))) :
    (match r.val with
     | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6) = 1 := by
  rcases r with ⟨rv, hrv⟩
  have hrc : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp at h1 hlo ⊢; omega)

private theorem mask7HiLo'_props (r : Fin 7) (b0 b1 b2 b3 b4 b5 b6 : NumTerm) (ρ L : Nat → Nat)
    (ebr : (mask7Pick' r b0 b1 b2 b3 b4 b5 b6).evalLen ρ L = 1)
    (e0 : b0.evalLen ρ L < 2) (e1 : b1.evalLen ρ L < 2) (e2 : b2.evalLen ρ L < 2)
    (e3 : b3.evalLen ρ L < 2) (e4 : b4.evalLen ρ L < 2) (e5 : b5.evalLen ρ L < 2)
    (e6 : b6.evalLen ρ L < 2) :
    let hl := mask7HiLo' r b0 b1 b2 b3 b4 b5 b6
    hl.1.evalLen ρ L < 512 ∧ hl.2.evalLen ρ L < 2 ^ r.val ∧
    (mask7Expr b0 b1 b2 b3 b4 b5 b6).evalLen ρ L =
      (hl.1.evalLen ρ L * 2 + 1) * 2 ^ r.val + hl.2.evalLen ρ L := by
  rcases r with ⟨rv, hrv⟩
  have hrc : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
  rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [mask7Pick'] at ebr; simp [mask7HiLo', mask7Expr, NumTerm.evalLen]; omega)

private def v0_bitTest_iff_of_bits7' (r : Fin 7) (maskT b0 b1 b2 b3 b4 b5 b6 : NumTerm) :
    V0ExtProof [.lt b0 (numConst 2), .lt b1 (numConst 2), .lt b2 (numConst 2),
      .lt b3 (numConst 2), .lt b4 (numConst 2), .lt b5 (numConst 2), .lt b6 (numConst 2),
      .eq maskT (mask7Expr b0 b1 b2 b3 b4 b5 b6)]
      [.iff (bitTestForm r maskT) (.eq (mask7Pick' r b0 b1 b2 b3 b4 b5 b6) .one)] := by
  let br := mask7Pick' r b0 b1 b2 b3 b4 b5 b6
  let hilo := mask7HiLo' r b0 b1 b2 b3 b4 b5 b6
  let hiV := maskT.maxVar + 1
  let loV := hiV + 1
  refine v0IffR (bitTestForm r maskT) (.eq br .one) ?_ ?_
  · dsimp only [bitTestForm]
    let bnd := max loV (max b0.maxVar (max b1.maxVar (max b2.maxVar
      (max b3.maxVar (max b4.maxVar (max b5.maxVar b6.maxVar)))))) + 1
    refine v0BExElimBnd hiV (numConst 512) _ bnd
      (fun hi => .bEx loV (numConst (2 ^ r.val))
        (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
          (numConst (2 ^ r.val))) (.var loV))))
      (fun hi _ => ⟨fun ρ L _ => (evalLen_numConst _ _ L).trans (evalLen_numConst _ ρ L).symm,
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
              evalSub NumTerm.var ρ L (numConst (2 ^ r.val)) + (NumTerm.var lo).evalLen ρ L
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
        have e4 := of_decide_eq_true (hall _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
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
        simp only [satArithAtom, br, mask7Pick'_eval, NumTerm.evalLen]
        exact decide_eq_true (mask7_bit_forward' r _ _ _ _ _ _ _ _ _ _
          eM1 eLo e0 e1 e2 e3 e4 e5 e6 eM2)⟩)
      (by v0m) (by v0m)
  · let Γb : List SigmaB0Form :=
      [.eq br .one, .lt b0 (numConst 2), .lt b1 (numConst 2), .lt b2 (numConst 2),
       .lt b3 (numConst 2), .lt b4 (numConst 2), .lt b5 (numConst 2), .lt b6 (numConst 2),
       .eq maskT (mask7Expr b0 b1 b2 b3 b4 b5 b6)]
    have hArith (goal : SigmaB0Form) (hg : goal.isArithAtom = true)
        (hsem : ∀ ρ L,
          ((mask7HiLo' r b0 b1 b2 b3 b4 b5 b6).1.evalLen ρ L < 512 ∧
           (mask7HiLo' r b0 b1 b2 b3 b4 b5 b6).2.evalLen ρ L < 2 ^ r.val ∧
           maskT.evalLen ρ L =
             ((mask7HiLo' r b0 b1 b2 b3 b4 b5 b6).1.evalLen ρ L * 2 + 1) * 2 ^ r.val +
               (mask7HiLo' r b0 b1 b2 b3 b4 b5 b6).2.evalLen ρ L) →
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
          have e4 := of_decide_eq_true (hall _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
          have e5 := of_decide_eq_true (hall _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          have e6 := of_decide_eq_true (hall _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
          have eM2 := of_decide_eq_true (hall _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
          rw [evalLen_numConst] at e0 e1 e2 e3 e4 e5 e6
          have hp := mask7HiLo'_props r b0 b1 b2 b3 b4 b5 b6 ρ L ebr e0 e1 e2 e3 e4 e5 e6
          exact hsem ρ L ⟨hp.1, hp.2.1, eM2.trans hp.2.2⟩⟩
    have hHiLt : V0ExtProof Γb [.lt hilo.1 (numConst 512)] := hArith _ rfl fun ρ L hp => by
      simp only [satArithAtom, evalLen_numConst]; exact decide_eq_true hp.1
    have hLoLt : V0ExtProof Γb [.lt hilo.2 (numConst (2 ^ r.val))] := hArith _ rfl fun ρ L hp => by
      simp only [satArithAtom, evalLen_numConst]; exact decide_eq_true hp.2.1
    have hEq : V0ExtProof Γb
        [.eq maskT (.add (.mul (.add (.mul hilo.1 (numConst 2)) .one)
          (numConst (2 ^ r.val))) hilo.2)] := hArith _ rfl fun ρ L hp => by
      simp only [satArithAtom, evalLen_numConst, NumTerm.evalLen]; exact decide_eq_true hp.2.2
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
      ⟨fun ρ L _ => (evalLen_numConst _ _ L).trans (evalLen_numConst _ ρ L).symm,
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
              evalSub NumTerm.var ρ L (numConst (2 ^ r.val)) + (NumTerm.var lo).evalLen ρ L
        rw [hm, c2L, c2R, crL, crR, updateEnv_ne _ _ (by dsimp only [bnd] at hhi; omega),
            updateEnv_same]; rfl)
      (v0W (.ax (.lt (.var lo) (numConst (2 ^ r.val)))) (by v0m) (by v0m))
      (v0W (.ax (.eq maskT (.add (.mul (.add (.mul (.var hi) (numConst 2)) .one)
        (numConst (2 ^ r.val))) (.var lo)))) (by v0m) (by v0m))

/-- Bridges `dfsGateForm spec m0 j0 (mask7Expr b0..b6)` to `bfvNodeMJ spec Y m0 j0` given
`b_r < 2` and `(b_r = 1 ↔ bfvTapMJ spec Y m0 j0 r)` for all `r : Fin 7`. -/
def v0_dfsGate_iff_bfvNodeMJ (spec : BFVSpec) (Y m0 j0 : Nat)
    (b0 b1 b2 b3 b4 b5 b6 : NumTerm)
    (hm0 : bfvBMax spec < m0) (hj0 : bfvBMax spec < j0) :
    V0ExtProof [.lt b0 (numConst 2), .lt b1 (numConst 2), .lt b2 (numConst 2),
      .lt b3 (numConst 2), .lt b4 (numConst 2), .lt b5 (numConst 2), .lt b6 (numConst 2),
      .iff (.eq b0 .one) (bfvTapMJ spec Y m0 j0 0),
      .iff (.eq b1 .one) (bfvTapMJ spec Y m0 j0 1),
      .iff (.eq b2 .one) (bfvTapMJ spec Y m0 j0 2),
      .iff (.eq b3 .one) (bfvTapMJ spec Y m0 j0 3),
      .iff (.eq b4 .one) (bfvTapMJ spec Y m0 j0 4),
      .iff (.eq b5 .one) (bfvTapMJ spec Y m0 j0 5),
      .iff (.eq b6 .one) (bfvTapMJ spec Y m0 j0 6)]
      [.iff (dfsGateForm spec m0 j0 (mask7Expr b0 b1 b2 b3 b4 b5 b6))
            (bfvNodeMJ spec Y m0 j0)] := by
  let mT := mask7Expr b0 b1 b2 b3 b4 b5 b6
  let Γ0 : List SigmaB0Form := [.lt b0 (numConst 2), .lt b1 (numConst 2), .lt b2 (numConst 2),
    .lt b3 (numConst 2), .lt b4 (numConst 2), .lt b5 (numConst 2), .lt b6 (numConst 2),
    .iff (.eq b0 .one) (bfvTapMJ spec Y m0 j0 0),
    .iff (.eq b1 .one) (bfvTapMJ spec Y m0 j0 1),
    .iff (.eq b2 .one) (bfvTapMJ spec Y m0 j0 2),
    .iff (.eq b3 .one) (bfvTapMJ spec Y m0 j0 3),
    .iff (.eq b4 .one) (bfvTapMJ spec Y m0 j0 4),
    .iff (.eq b5 .one) (bfvTapMJ spec Y m0 j0 5),
    .iff (.eq b6 .one) (bfvTapMJ spec Y m0 j0 6)]
  have hBindIff : ∀ body : SigmaB0Form,
      V0ExtProof Γ0 [.iff (bfvBindMJ spec (.var m0) (.var j0) body) (bfvSubMJ spec m0 j0 body)] :=
    fun body => v0IffR _ _
      (v0WL (v0_bfvBindMJ_elim spec m0 j0 body hm0 hj0) (by v0m))
      (v0WL (v0_bfvBindMJ_intro spec m0 j0 body hm0 hj0) (by v0m))
  have hTapIff : ∀ (r : Fin 7),
      V0ExtProof Γ0 [.iff (bitTestForm r mT) (bfvTapMJ spec Y m0 j0 r)] := fun r => by
    let br := mask7Pick' r b0 b1 b2 b3 b4 b5 b6
    refine v0Cut1 (.eq mT mT)
      (v0WL (v0ArithTrue (.eq mT mT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
    refine v0CutW (.iff (bitTestForm r mT) (.eq br .one))
      (v0_bitTest_iff_of_bits7' r mT b0 b1 b2 b3 b4 b5 b6) (by v0m) ?_
    have hbrMem : .iff (.eq br .one) (bfvTapMJ spec Y m0 j0 r) ∈
        .iff (bitTestForm r mT) (.eq br .one) :: .eq mT mT :: Γ0 := by
      rcases r with ⟨rv, hrv⟩
      have hc : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 ∨ rv = 6 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [br, mask7Pick', Γ0]; v0m)
    exact v0W (buildV0ExtTT
      (v0EnvOf [bitTestForm r mT, .eq br .one, bfvTapMJ spec Y m0 j0 r]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)]
      [.iff (.atom 0) (.atom 2)] rfl)
      (v0MemCons (.head _) (v0MemCons hbrMem v0MemNil))
      (v0MemCons (.head _) v0MemNil)
  let envD := v0EnvOf [bfvBindMJ spec (.var m0) (.var j0) spec.g0,
    bfvBindMJ spec (.var m0) (.var j0) spec.g1, bfvBindMJ spec (.var m0) (.var j0) spec.g2,
    bitTestForm 0 mT, bitTestForm 1 mT, bitTestForm 2 mT, bitTestForm 3 mT,
    bitTestForm 4 mT, bitTestForm 5 mT, bitTestForm 6 mT]
  let envB := v0EnvOf [bfvSubMJ spec m0 j0 spec.g0, bfvSubMJ spec m0 j0 spec.g1,
    bfvSubMJ spec m0 j0 spec.g2, bfvTapMJ spec Y m0 j0 0, bfvTapMJ spec Y m0 j0 1,
    bfvTapMJ spec Y m0 j0 2, bfvTapMJ spec Y m0 j0 3, bfvTapMJ spec Y m0 j0 4,
    bfvTapMJ spec Y m0 j0 5, bfvTapMJ spec Y m0 j0 6]
  have hrefl : ∀ ψ : SigmaB0Form, V0ExtProof Γ0 [.iff ψ ψ] := fun ψ =>
    v0W (buildV0ExtTT (v0EnvOf [ψ]) 1 [] [.iff (.atom 0) (.atom 0)] rfl) v0MemNil (by v0m)
  exact v0PropIffCong envD envB Γ0 (fun k =>
    match k with
    | 0 => hBindIff spec.g0 | 1 => hBindIff spec.g1 | 2 => hBindIff spec.g2
    | 3 => hTapIff 0 | 4 => hTapIff 1 | 5 => hTapIff 2 | 6 => hTapIff 3
    | 7 => hTapIff 4 | 8 => hTapIff 5 | 9 => hTapIff 6
    | _ + 10 => by dsimp only [envD, envB, v0EnvOf]; exact hrefl _) bfvGateSchema

/-! ## Section 2: `bfvRunGoodAt`, `bfvRunGoodPref`, & Bottom-Up `Σ^B_0`-Induction -/

private theorem dfsBEx2_maxVar_le' {base K M : Nat} {b₁ b₂ : NumTerm}
    {F : NumTerm → NumTerm → SigmaB0Form}
    (hbase : base ≤ K) (hb1 : b₁.maxVar ≤ K) (hb2 : b₂.maxVar ≤ K) (hKM : K + 2 ≤ M)
    (hF : ∀ v₁ v₂, v₁ ≤ K + 1 → v₂ ≤ K + 2 → (F (.var v₁) (.var v₂)).maxVar ≤ M) :
    (dfsBEx2 base b₁ b₂ F).maxVar ≤ M := by
  let v₁ := max base (max b₁.maxVar b₂.maxVar) + 1
  dsimp only [dfsBEx2, SigmaB0Form.maxVar]
  have hv1 : v₁ ≤ K + 1 := by dsimp only [v₁]; omega
  have hFb := hF v₁ (v₁ + 1) hv1 (by omega)
  dsimp only [v₁] at hv1 hFb
  omega

private theorem dfsCell_maxVar_le' (spec : BFVSpec) (W_walk W_dfs : Nat) {M : Nat}
    {kT tT uT : NumTerm}
    (hB : bfvBMax spec ≤ M) (hk : kT.maxVar ≤ M) (ht : tT.maxVar ≤ M) (hu : uT.maxVar ≤ M) :
    (SigmaB0Form.mem ((dfsJobSpec spec W_walk).cellIdx kT tT uT) W_dfs).maxVar ≤ M := by
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [dfsJobSpec, VLJobSpec.cellIdx, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega

private theorem walkHalts_maxVar_le (spec : BFVSpec) (W_walk : Nat) {M : Nat}
    {mj0T qT dT mjT : NumTerm}
    (hB : bfvBMax spec ≤ M) (h1 : mj0T.maxVar ≤ M) (h2 : qT.maxVar ≤ M)
    (h3 : dT.maxVar ≤ M) (h4 : mjT.maxVar ≤ M) :
    (walkHaltsForm spec W_walk mj0T qT dT mjT).maxVar ≤ M := by
  have hbp := bfvBMax_props spec
  obtain ⟨hM, hQ, hS, _, hV⟩ := walkTerms_maxVar_le spec
  dsimp only [walkHaltsForm, walkJobSpec, VLJobSpec.cellIdx, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega

private theorem maxVar_and_le {A B : SigmaB0Form} {M : Nat}
    (h1 : A.maxVar ≤ M) (h2 : B.maxVar ≤ M) : (A.and B).maxVar ≤ M :=
  Nat.max_le.mpr ⟨h1, h2⟩

private theorem maxVar_or_le {A B : SigmaB0Form} {M : Nat}
    (h1 : A.maxVar ≤ M) (h2 : B.maxVar ≤ M) : (A.or B).maxVar ≤ M :=
  Nat.max_le.mpr ⟨h1, h2⟩

private theorem maxVar_imp_le {A B : SigmaB0Form} {M : Nat}
    (h1 : A.maxVar ≤ M) (h2 : B.maxVar ≤ M) : (A.imp B).maxVar ≤ M :=
  Nat.max_le.mpr ⟨h1, h2⟩

private theorem maxVar_bAll_le {x M : Nat} {b : NumTerm} {φ : SigmaB0Form}
    (hx : x ≤ M) (hb : b.maxVar ≤ M) (hφ : φ.maxVar ≤ M) :
    (SigmaB0Form.bAll x b φ).maxVar ≤ M :=
  Nat.max_le.mpr ⟨hx, Nat.max_le.mpr ⟨hb, hφ⟩⟩

private theorem dfsStepGoodCore_unfold (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT τT sT pT vsT mdT dT mcT : NumTerm) :
    dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vsT mdT dT mcT =
      .and (.mem ((dfsJobSpec spec W_walk).cellIdx mjT τT (dfsPack spec sT pT vsT mdT)) W_dfs)
        (.and (.and (.le .one sT) (.and (.lt pT sT) (.lt vsT (dfsCube sT))))
          (.and (dfsScaleStepForm spec sT)
            (.and (.le (.mul sT (dfsCube effMT)) (.mul (numConst 8) (dfsCube spec.aTerm)))
              (.and (.imp (.lt τT TT) (.or (.eq mdT .zero) (.lt .one sT)))
                (.and (.le (.add dT effMT) (bfvTwoA spec))
                      (walkHaltsForm spec W_walk mjT (.add sT pT) dT mcT)))))) := rfl

private theorem dfsStepGoodCore_maxVar_le (spec : BFVSpec) (W_walk W_dfs : Nat) {M : Nat}
    {mjT effMT TT τT sT pT vsT mdT dT mcT : NumTerm}
    (hB : bfvBMax spec + 1 ≤ M) (h1 : mjT.maxVar ≤ M) (h2 : effMT.maxVar ≤ M)
    (h3 : TT.maxVar ≤ M) (h4 : τT.maxVar ≤ M)
    (hs : sT.maxVar + 1 ≤ M) (hp : pT.maxVar ≤ M) (hvs : vsT.maxVar ≤ M) (hmd : mdT.maxVar ≤ M)
    (hd : dT.maxVar ≤ M) (hmc : mcT.maxVar ≤ M) :
    (dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT sT pT vsT mdT dT mcT).maxVar ≤ M := by
  obtain ⟨_, hQ, _, _, _⟩ := walkTerms_maxVar_le spec
  obtain ⟨hQ3, _, _⟩ := dfsTerms_maxVar_le spec
  have hbp := bfvBMax_props spec
  have hPack : (dfsPack spec sT pT vsT mdT).maxVar ≤ M := by
    dsimp only [dfsPack, NumTerm.maxVar]; simp only [maxVar_numConst]; omega
  have hCell := dfsCell_maxVar_le' spec W_walk W_dfs (M := M) (by omega) h1 h4 hPack
  have hScale : (dfsScaleStepForm spec sT).maxVar ≤ M := by
    dsimp only [dfsScaleStepForm, SigmaB0Form.maxVar, NumTerm.maxVar]
    simp only [maxVar_numConst]; omega
  have hWH := walkHalts_maxVar_le spec W_walk (M := M)
    (mj0T := mjT) (qT := .add sT pT) (dT := dT) (mjT := mcT)
    (by omega) h1 (by dsimp [NumTerm.maxVar]; omega) hd hmc
  have hCube : (dfsCube effMT).maxVar ≤ M := by dsimp only [dfsCube, NumTerm.maxVar]; omega
  have hCubeS : (dfsCube sT).maxVar ≤ M := by dsimp only [dfsCube, NumTerm.maxVar]; omega
  have hCubeA : (dfsCube spec.aTerm).maxVar ≤ M := by dsimp only [dfsCube, NumTerm.maxVar]; omega
  have hTwoA : (bfvTwoA spec).maxVar ≤ M := by dsimp only [bfvTwoA, NumTerm.maxVar]; omega
  rw [dfsStepGoodCore_unfold]
  refine maxVar_and_le hCell (maxVar_and_le ?_ (maxVar_and_le hScale
    (maxVar_and_le ?_ (maxVar_and_le ?_ (maxVar_and_le ?_ hWH)))))
  · refine maxVar_and_le ?_ (maxVar_and_le ?_ ?_)
    · dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    · dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
    · dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  · dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; simp only [maxVar_numConst]; omega
  · refine maxVar_imp_le (by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega)
      (maxVar_or_le (by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega)
        (by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega))
  · dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega

private theorem dfsStepGoodAt_unfold (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT τT : NumTerm) :
    let b0 := max (bfvBMax spec) (max mjT.maxVar (max effMT.maxVar (max TT.maxVar τT.maxVar)))
    dfsStepGoodAt spec W_walk W_dfs mjT effMT TT τT =
      dfsBEx2 b0 (walkQ spec) (walkQ spec) fun s p =>
        dfsBEx2 (max b0 (max s.maxVar p.maxVar)) (dfsQ3 spec) (numConst 3) fun vs mode =>
          dfsBEx2 (max b0 (max s.maxVar (max p.maxVar (max vs.maxVar mode.maxVar))))
            (walkS spec) (walkM spec) fun d mjCur =>
            dfsStepGoodCore spec W_walk W_dfs mjT effMT TT τT s p vs mode d mjCur := rfl

private theorem dfsStepGoodAt_maxVar_le (spec : BFVSpec) (W_walk W_dfs : Nat) {K : Nat}
    {mjT effMT TT τT : NumTerm}
    (hB : bfvBMax spec ≤ K) (h1 : mjT.maxVar ≤ K) (h2 : effMT.maxVar ≤ K)
    (h3 : TT.maxVar ≤ K) (h4 : τT.maxVar ≤ K) :
    (dfsStepGoodAt spec W_walk W_dfs mjT effMT TT τT).maxVar ≤ K + 6 := by
  obtain ⟨hM, hQ, hS, _, _⟩ := walkTerms_maxVar_le spec
  obtain ⟨hQ3, _, _⟩ := dfsTerms_maxVar_le spec
  rw [dfsStepGoodAt_unfold]
  refine dfsBEx2_maxVar_le' (K := K) (M := K + 6)
    (by omega) (by omega) (by omega) (by omega) fun s p hs hp => ?_
  refine dfsBEx2_maxVar_le' (K := K + 2) (M := K + 6)
    (by dsimp only [NumTerm.maxVar]; omega) (by omega) (by rw [maxVar_numConst]; omega) (by omega)
    fun vs md hvs hmd => ?_
  refine dfsBEx2_maxVar_le' (K := K + 4) (M := K + 6)
    (by dsimp only [NumTerm.maxVar]; omega) (by omega) (by omega) (by omega) fun d mc hd hmc => ?_
  exact dfsStepGoodCore_maxVar_le spec W_walk W_dfs (M := K + 6)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)
    (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)
    (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)

private theorem dfsRunGoodForm_unfold (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjT effMT TT rmT : NumTerm) :
    dfsRunGoodForm spec W_walk W_dfs mjT effMT TT rmT =
      .and (.le .one TT)
        (.and (.le (.mul (.add TT (numConst 8)) (dfsCube effMT)) (dfsS spec))
          (.and (.and (.le .one rmT) (.lt rmT (numConst 3)))
            (.and (.mem ((dfsJobSpec spec W_walk).cellIdx mjT TT
                    (dfsPack spec .one .zero .zero rmT)) W_dfs)
                  (.bAll (max (bfvBMax spec)
                      (max mjT.maxVar (max effMT.maxVar (max TT.maxVar rmT.maxVar))) + 1)
                    (.add TT .one)
                    (dfsStepGoodAt spec W_walk W_dfs mjT effMT TT
                      (.var (max (bfvBMax spec)
                        (max mjT.maxVar (max effMT.maxVar (max TT.maxVar rmT.maxVar))) + 1))))))) := rfl

private theorem dfsRunGoodForm_maxVar_le (spec : BFVSpec) (W_walk W_dfs : Nat) {K : Nat}
    {mjT effMT TT rmT : NumTerm}
    (hB : bfvBMax spec ≤ K) (h1 : mjT.maxVar ≤ K) (h2 : effMT.maxVar ≤ K)
    (h3 : TT.maxVar ≤ K) (h4 : rmT.maxVar ≤ K) :
    (dfsRunGoodForm spec W_walk W_dfs mjT effMT TT rmT).maxVar ≤ K + 7 := by
  obtain ⟨_, hQ, _, _, _⟩ := walkTerms_maxVar_le spec
  obtain ⟨hQ3, hS, _⟩ := dfsTerms_maxVar_le spec
  rw [dfsRunGoodForm_unfold]
  set τV := max (bfvBMax spec) (max mjT.maxVar (max effMT.maxVar (max TT.maxVar rmT.maxVar))) + 1
  have hτ : τV ≤ K + 1 := by omega
  have hK1 : bfvBMax spec ≤ K + 1 := by omega
  have h1' : mjT.maxVar ≤ K + 1 := by omega
  have h2' : effMT.maxVar ≤ K + 1 := by omega
  have h3' : TT.maxVar ≤ K + 1 := by omega
  have hτ' : (NumTerm.var τV).maxVar ≤ K + 1 := by dsimp only [NumTerm.maxVar]; omega
  have hB7 : bfvBMax spec ≤ K + 7 := by omega
  have h17 : mjT.maxVar ≤ K + 7 := by omega
  have h37 : TT.maxVar ≤ K + 7 := by omega
  have hτ7 : τV ≤ K + 7 := by omega
  have hT17 : (NumTerm.add TT .one).maxVar ≤ K + 7 := by dsimp only [NumTerm.maxVar]; omega
  have hPack : (dfsPack spec .one .zero .zero rmT).maxVar ≤ K + 7 := by
    dsimp only [dfsPack, NumTerm.maxVar]; simp only [maxVar_numConst]; omega
  have hCube : (dfsCube effMT).maxVar ≤ K + 7 := by dsimp only [dfsCube, NumTerm.maxVar]; omega
  have hL1 : (SigmaB0Form.le .one TT).maxVar ≤ K + 7 := by
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hL2 : (SigmaB0Form.le (.mul (.add TT (numConst 8)) (dfsCube effMT)) (dfsS spec)).maxVar ≤ K + 7 := by
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; simp only [maxVar_numConst]; omega
  have hL3 : (SigmaB0Form.le .one rmT).maxVar ≤ K + 7 := by
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hL4 : (SigmaB0Form.lt rmT (numConst 3)).maxVar ≤ K + 7 := by
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; simp only [maxVar_numConst]; omega
  exact maxVar_and_le hL1 (maxVar_and_le hL2 (maxVar_and_le (maxVar_and_le hL3 hL4)
    (maxVar_and_le (dfsCell_maxVar_le' spec W_walk W_dfs (M := K + 7) hB7 h17 h37 hPack)
      (maxVar_bAll_le hτ7 hT17 (dfsStepGoodAt_maxVar_le spec W_walk W_dfs (K := K + 1)
        (mjT := mjT) (effMT := effMT) (TT := TT) (τT := .var τV) hK1 h1' h2' h3' hτ')))))

/-- Existential `DFS` certificate at tree cell `(mT, jT)`: asserts `∃ T < S_dfs + 1, ∃ rm < 3,
dfsRunGoodForm spec W_walk W_dfs (mT * W + jT) mT T rm`. -/
def bfvRunGoodAt (spec : BFVSpec) (W_walk W_dfs : Nat) (mT jT : NumTerm) : SigmaB0Form :=
  let b0 := max (bfvBMax spec) (max mT.maxVar jT.maxVar)
  dfsBEx2 b0 (.add (dfsS spec) .one) (numConst 3) fun T rm =>
    dfsRunGoodForm spec W_walk W_dfs (.add (.mul mT spec.wTerm) jT) mT T rm

/-- `SameArithShapeEnv` congruence for `bfvRunGoodAt`. -/
theorem sameArithShapeEnv_bfvRunGoodAt {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk W_dfs : Nat) {m₁ j₁ m₂ j₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L m₁ = evalSub sub₂ ρ L m₂)
    (hj : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L j₁ = evalSub sub₂ ρ L j₂) :
    SameArithShapeEnv C sub₁ sub₂
      (bfvRunGoodAt spec W_walk W_dfs m₁ j₁) (bfvRunGoodAt spec W_walk W_dfs m₂ j₂) := by
  have hDT := dfsTerms_maxVar_le spec
  have hbp := bfvBMax_props spec
  dsimp only [bfvRunGoodAt]
  refine sameArithShapeEnv_dfsBEx2
    (fun ρ L hC => by
      show evalSub sub₁ ρ L (dfsS spec) + 1 = evalSub sub₂ ρ L (dfsS spec) + 1
      rw [evalSub_congr_maxVar sub₁ sub₂ ρ L (dfsS spec) fun y hy => hSpec y (by omega) ρ L hC])
    (fun _ L _ => (evalLen_numConst 3 _ L).trans (evalLen_numConst 3 _ L).symm)
    fun {sa₁ sa₂ t₁ r₁ t₂ r₂} ha1 ha2 ht hr => ?_
  have hSpecA : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sa₁ y).evalLen ρ L = (sa₂ y).evalLen ρ L := fun y hy ρ L hC => by
    rw [ha1 y (by omega), ha2 y (by omega)]; exact hSpec y hy ρ L hC
  have hmA : ∀ ρ L, satArithList C ρ L → evalSub sa₁ ρ L m₁ = evalSub sa₂ ρ L m₂ := fun ρ L hC => by
    rw [evalSub_congr_maxVar sa₁ sub₁ ρ L m₁ fun y hy => by rw [ha1 y (by omega)],
        evalSub_congr_maxVar sa₂ sub₂ ρ L m₂ fun y hy => by rw [ha2 y (by omega)]]
    exact hm ρ L hC
  have hjA : ∀ ρ L, satArithList C ρ L → evalSub sa₁ ρ L j₁ = evalSub sa₂ ρ L j₂ := fun ρ L hC => by
    rw [evalSub_congr_maxVar sa₁ sub₁ ρ L j₁ fun y hy => by rw [ha1 y (by omega)],
        evalSub_congr_maxVar sa₂ sub₂ ρ L j₂ fun y hy => by rw [ha2 y (by omega)]]
    exact hj ρ L hC
  exact sameArithShapeEnv_dfsRunGood spec W_walk W_dfs hSpecA
    (fun ρ L hC => by
      have hW := evalSub_congr_maxVar sa₁ sa₂ ρ L spec.wTerm fun y hy => hSpecA y (by omega) ρ L hC
      show evalSub sa₁ ρ L m₁ * evalSub sa₁ ρ L spec.wTerm + evalSub sa₁ ρ L j₁ =
        evalSub sa₂ ρ L m₂ * evalSub sa₂ ρ L spec.wTerm + evalSub sa₂ ρ L j₂
      rw [hmA ρ L hC, hjA ρ L hC, hW])
    hmA ht hr

private theorem bfvRunGoodAt_maxVar_le (spec : BFVSpec) (W_walk W_dfs : Nat) {K : Nat}
    {mT jT : NumTerm} (hB : bfvBMax spec ≤ K) (hm : mT.maxVar ≤ K) (hj : jT.maxVar ≤ K) :
    (bfvRunGoodAt spec W_walk W_dfs mT jT).maxVar ≤ K + 9 := by
  have hDT := dfsTerms_maxVar_le spec
  have hbp := bfvBMax_props spec
  dsimp only [bfvRunGoodAt]
  refine dfsBEx2_maxVar_le' (K := K) (M := K + 9)
    (by omega) (by dsimp [NumTerm.maxVar]; omega) (by rw [maxVar_numConst]; omega) (by omega)
    fun T rm hT hrm => ?_
  exact dfsRunGoodForm_maxVar_le spec W_walk W_dfs (K := K + 2)
    (by omega) (by dsimp [NumTerm.maxVar]; omega) (by omega)
    (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)

/-- Introduces `bfvRunGoodAt` from bounded `(TT, rmT)` and `dfsRunGoodForm`. -/
def v0_bfvRunGoodAt_intro (spec : BFVSpec) (W_walk W_dfs : Nat) (mT jT TT rmT : NumTerm) :
    V0ExtProof [.lt TT (.add (dfsS spec) .one), .lt rmT (numConst 3),
      dfsRunGoodForm spec W_walk W_dfs (.add (.mul mT spec.wTerm) jT) mT TT rmT]
      [bfvRunGoodAt spec W_walk W_dfs mT jT] := by
  have hbp := bfvBMax_props spec
  let b0 := max (bfvBMax spec) (max mT.maxVar jT.maxVar)
  dsimp only [bfvRunGoodAt]
  exact v0_dfsBEx2_intro b0 (.add (dfsS spec) .one) (numConst 3) TT rmT
    (fun T rm => dfsRunGoodForm spec W_walk W_dfs (.add (.mul mT spec.wTerm) jT) mT T rm)
    fun {C sa₁ sa₂ t₁ r₁ t₂ r₂} hsE ht hr =>
      sameArithShapeEnv_dfsRunGood spec W_walk W_dfs
        (fun y hy ρ L hC => hsE y (by omega) ρ L hC)
        (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L (.add (.mul mT spec.wTerm) jT) fun y hy =>
          hsE y (by dsimp [NumTerm.maxVar] at hy; omega) ρ L hC)
        (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L mT fun y hy => hsE y (by omega) ρ L hC)
        ht hr

/-- Eliminates `bfvRunGoodAt` into fresh variables `(T, rm)` strictly above `bound` and `bfvBMax`. -/
def v0_bfvRunGoodAt_elim {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mT jT : NumTerm) (bound : Nat)
    (k : ∀ T rm : Nat, bfvBMax spec < T → bound < T → T < rm →
      V0ExtProof (.lt (.var T) (.add (dfsS spec) .one) :: .lt (.var rm) (numConst 3) ::
        dfsRunGoodForm spec W_walk W_dfs (.add (.mul mT spec.wTerm) jT) mT (.var T) (.var rm) :: Γ) Δ) :
    V0ExtProof (bfvRunGoodAt spec W_walk W_dfs mT jT :: Γ) Δ := by
  have hbp := bfvBMax_props spec
  let b0 := max (bfvBMax spec) (max mT.maxVar jT.maxVar)
  dsimp only [bfvRunGoodAt]
  exact v0_dfsBEx2_elim b0 (.add (dfsS spec) .one) (numConst 3)
    (fun T rm => dfsRunGoodForm spec W_walk W_dfs (.add (.mul mT spec.wTerm) jT) mT T rm)
    (max bound (bfvBMax spec))
    (fun {C sa₁ sa₂ t₁ r₁ t₂ r₂} hsE ht hr =>
      sameArithShapeEnv_dfsRunGood spec W_walk W_dfs
        (fun y hy ρ L hC => hsE y (by omega) ρ L hC)
        (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L (.add (.mul mT spec.wTerm) jT) fun y hy =>
          hsE y (by dsimp [NumTerm.maxVar] at hy; omega) ρ L hC)
        (fun ρ L hC => evalSub_congr_maxVar sa₁ sa₂ ρ L mT fun y hy => hsE y (by omega) ρ L hC)
        ht hr)
    fun T rm hT _ hTrm => k T rm (by omega) (by omega) hTrm

/-- Bottom-up induction prefix `bfvRunGoodPref`: every node `(m, j)` with `0 < m < 2 * a`, `j < W`,
and `2 * a ≤ m + kT` satisfies `bfvRunGoodAt spec W_walk W_dfs m j`. -/
def bfvRunGoodPref (spec : BFVSpec) (W_walk W_dfs : Nat) (kT : NumTerm) : SigmaB0Form :=
  let mV := max (bfvBMax spec) kT.maxVar + 1
  let jV := mV + 1
  .bAll mV (bfvTwoA spec) (.bAll jV spec.wTerm
    (.imp (.and (.lt .zero (.var mV)) (.le (bfvTwoA spec) (.add (.var mV) kT)))
      (bfvRunGoodAt spec W_walk W_dfs (.var mV) (.var jV))))

/-- `SameArithShapeEnv` congruence for `bfvRunGoodPref`. -/
theorem sameArithShapeEnv_bfvRunGoodPref {C : List SigmaB0Form} {sub₁ sub₂ : Nat → NumTerm}
    (spec : BFVSpec) (W_walk W_dfs : Nat) {k₁ k₂ : NumTerm}
    (hSpec : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (sub₁ y).evalLen ρ L = (sub₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub sub₁ ρ L k₁ = evalSub sub₂ ρ L k₂) :
    SameArithShapeEnv C sub₁ sub₂
      (bfvRunGoodPref spec W_walk W_dfs k₁) (bfvRunGoodPref spec W_walk W_dfs k₂) := by
  have hbp := bfvBMax_props spec
  let m1 := max (bfvBMax spec) k₁.maxVar + 1; let j1 := m1 + 1
  let m2 := max (bfvBMax spec) k₂.maxVar + 1; let j2 := m2 + 1
  dsimp only [bfvRunGoodPref]
  refine ⟨fun ρ L hC => evalSub_congr_maxVar sub₁ sub₂ ρ L (bfvTwoA spec) fun y hy =>
      hSpec y (by dsimp [bfvTwoA, NumTerm.maxVar] at hy; omega) ρ L hC,
    fun sm => ⟨fun ρ L hC => evalSub_congr_maxVar
        (updateEnv sub₁ m1 sm) (updateEnv sub₂ m2 sm) ρ L spec.wTerm fun y hy => by
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        exact hSpec y (by omega) ρ L hC,
      fun sj => ?_⟩⟩
  let e1 := updateEnv (updateEnv sub₁ m1 sm) j1 sj
  let e2 := updateEnv (updateEnv sub₂ m2 sm) j2 sj
  have hSpecE : ∀ y ≤ bfvBMax spec, ∀ ρ L, satArithList C ρ L →
      (e1 y).evalLen ρ L = (e2 y).evalLen ρ L := fun y hy ρ L hC => by
    dsimp only [e1, e2]
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
        updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
    exact hSpec y hy ρ L hC
  have hmE : ∀ ρ L, satArithList C ρ L → evalSub e1 ρ L (.var m1) = evalSub e2 ρ L (.var m2) :=
    fun _ _ _ => by
      dsimp only [e1, e2, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same]
  have hjE : ∀ ρ L, satArithList C ρ L → evalSub e1 ρ L (.var j1) = evalSub e2 ρ L (.var j2) :=
    fun _ _ _ => by
      dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  have hkE : ∀ ρ L, satArithList C ρ L → evalSub e1 ρ L k₁ = evalSub e2 ρ L k₂ := fun ρ L hC => by
    rw [evalSub_congr_maxVar e1 sub₁ ρ L k₁ fun y hy => by
          dsimp only [e1]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)],
        evalSub_congr_maxVar e2 sub₂ ρ L k₂ fun y hy => by
          dsimp only [e2]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]]
    exact hk ρ L hC
  refine ⟨⟨fun ρ L hC => by
      show 0 < evalSub e1 ρ L (.var m1) ↔ 0 < evalSub e2 ρ L (.var m2); rw [hmE ρ L hC],
    fun ρ L hC => by
      have h2A := evalSub_congr_maxVar e1 e2 ρ L (bfvTwoA spec) fun y hy =>
        hSpecE y (by dsimp [bfvTwoA, NumTerm.maxVar] at hy; omega) ρ L hC
      show evalSub e1 ρ L (bfvTwoA spec) ≤ evalSub e1 ρ L (.var m1) + evalSub e1 ρ L k₁ ↔
        evalSub e2 ρ L (bfvTwoA spec) ≤ evalSub e2 ρ L (.var m2) + evalSub e2 ρ L k₂
      rw [h2A, hmE ρ L hC, hkE ρ L hC]⟩,
    sameArithShapeEnv_bfvRunGoodAt spec W_walk W_dfs hSpecE hmE hjE⟩

/-- Introduces `bfvRunGoodPref spec W_walk W_dfs kT` from fresh `(m0, j0)` above `bound`. -/
def v0_bfvRunGoodPref_intro {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk W_dfs : Nat)
    (kT : NumTerm) (bound : Nat)
    (h : ∀ m0 j0 : Nat, bfvBMax spec < m0 → bound < m0 → m0 < j0 →
      V0ExtProof (.lt .zero (.var m0) :: .lt (.var m0) (bfvTwoA spec) ::
        .lt (.var j0) spec.wTerm :: .le (bfvTwoA spec) (.add (.var m0) kT) :: Γ)
        (bfvRunGoodAt spec W_walk W_dfs (.var m0) (.var j0) :: Δ)) :
    V0ExtProof Γ (bfvRunGoodPref spec W_walk W_dfs kT :: Δ) := by
  have hbp := bfvBMax_props spec
  let mV := max (bfvBMax spec) kT.maxVar + 1
  let jV := mV + 1
  dsimp only [bfvRunGoodPref]
  refine v0BAllIntroBnd mV (bfvTwoA spec) _ (max bound jV)
    (fun m0 => .bAll jV spec.wTerm
      (.imp (.and (.lt .zero (.var m0)) (.le (bfvTwoA spec) (.add (.var m0) kT)))
        (bfvRunGoodAt spec W_walk W_dfs (.var m0) (.var jV))))
    (fun m0 hm0 => ⟨fun ρ L _ => evalSub_upd_fresh mV (t := spec.wTerm) (by omega) (.var m0) ρ L,
      fun sj => ⟨⟨fun _ _ _ => by
          show 0 < (updateEnv (updateEnv NumTerm.var mV (.var m0)) jV sj mV).evalLen _ _ ↔
            0 < (updateEnv NumTerm.var jV sj m0).evalLen _ _
          rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)],
        fun ρ L _ => by
          have h2A := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var mV (.var m0)) jV sj)
            (updateEnv NumTerm.var jV sj) ρ L (bfvTwoA spec) fun y hy => by
            dsimp [bfvTwoA, NumTerm.maxVar] at hy
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          have hk := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var mV (.var m0)) jV sj)
            (updateEnv NumTerm.var jV sj) ρ L kT fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          show evalSub (updateEnv (updateEnv NumTerm.var mV (.var m0)) jV sj) ρ L (bfvTwoA spec) ≤
              (updateEnv (updateEnv NumTerm.var mV (.var m0)) jV sj mV).evalLen ρ L +
              evalSub (updateEnv (updateEnv NumTerm.var mV (.var m0)) jV sj) ρ L kT ↔
            evalSub (updateEnv NumTerm.var jV sj) ρ L (bfvTwoA spec) ≤
              (updateEnv NumTerm.var jV sj m0).evalLen ρ L + evalSub (updateEnv NumTerm.var jV sj) ρ L kT
          rw [h2A, hk, updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)]⟩,
        sameArithShapeEnv_bfvRunGoodAt spec W_walk W_dfs
          (fun y hy _ _ _ => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
          (fun _ _ _ => by
            dsimp [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)])
          (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩)
    fun m0 hm0 => ?_
  refine v0BAllIntroBnd jV spec.wTerm _ m0
    (fun j0 => .imp (.and (.lt .zero (.var m0)) (.le (bfvTwoA spec) (.add (.var m0) kT)))
      (bfvRunGoodAt spec W_walk W_dfs (.var m0) (.var j0)))
    (fun j0 hj0 => ⟨⟨fun _ _ _ => by
        show 0 < (updateEnv NumTerm.var jV (.var j0) m0).evalLen _ _ ↔ _
        rw [updateEnv_ne _ _ (by omega)]; rfl,
      fun ρ L _ => by
        have h2A := evalSub_upd_fresh jV (t := bfvTwoA spec)
          (by dsimp [bfvTwoA, NumTerm.maxVar]; omega) (.var j0) ρ L
        have hk := evalSub_upd_fresh jV (t := kT) (by omega) (.var j0) ρ L
        show evalSub (updateEnv NumTerm.var jV (.var j0)) ρ L (bfvTwoA spec) ≤
            (updateEnv NumTerm.var jV (.var j0) m0).evalLen ρ L +
            evalSub (updateEnv NumTerm.var jV (.var j0)) ρ L kT ↔ _
        rw [h2A, hk, updateEnv_ne _ _ (by omega)]; rfl⟩,
      sameArithShapeEnv_bfvRunGoodAt spec W_walk W_dfs
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl)
        (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
    fun j0 hj0 => ?_
  refine v0ImpR _ _ (v0AndL _ _ ?_)
  exact v0WL (h m0 j0 (by omega) (by omega) (by omega))
    (v0MemCons (.head _) (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
      (v0MemCons (.tail _ (.tail _ (.head _)))
        (v0MemCons (.tail _ (.head _)) fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ hx)))))))

/-- Instantiates `bfvRunGoodPref spec W_walk W_dfs kT` at arbitrary `(mT, jT)`. -/
def v0_bfvRunGoodPref_use (spec : BFVSpec) (W_walk W_dfs : Nat) (kT mT jT : NumTerm) :
    V0ExtProof [bfvRunGoodPref spec W_walk W_dfs kT,
      .lt .zero mT, .lt mT (bfvTwoA spec), .lt jT spec.wTerm,
      .le (bfvTwoA spec) (.add mT kT)]
      [bfvRunGoodAt spec W_walk W_dfs mT jT] := by
  have hbp := bfvBMax_props spec
  let mV := max (bfvBMax spec) kT.maxVar + 1
  let jV := mV + 1
  let j2 := max jV (max mT.maxVar jT.maxVar) + 1
  dsimp only [bfvRunGoodPref]
  refine v0BAllUse mV (bfvTwoA spec) mT _
    (.bAll j2 spec.wTerm
      (.imp (.and (.lt .zero mT) (.le (bfvTwoA spec) (.add mT kT)))
        (bfvRunGoodAt spec W_walk W_dfs mT (.var j2))))
    ⟨fun ρ L _ => evalSub_upd_fresh mV (t := spec.wTerm) (by omega) mT ρ L,
      fun sj => ⟨⟨fun ρ L _ => by
          have hm1 := evalSub_upd_fresh j2 (t := mT) (by omega) sj ρ L
          show 0 < (updateEnv (updateEnv NumTerm.var mV mT) jV sj mV).evalLen ρ L ↔
            0 < evalSub (updateEnv NumTerm.var j2 sj) ρ L mT
          rw [updateEnv_ne _ _ (by omega), updateEnv_same, hm1],
        fun ρ L _ => by
          have h2A := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var mV mT) jV sj)
            (updateEnv NumTerm.var j2 sj) ρ L (bfvTwoA spec) fun y hy => by
            dsimp [bfvTwoA, NumTerm.maxVar] at hy
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          have hk := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var mV mT) jV sj)
            (updateEnv NumTerm.var j2 sj) ρ L kT fun y hy => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          have hm1 := evalSub_upd_fresh j2 (t := mT) (by omega) sj ρ L
          show evalSub (updateEnv (updateEnv NumTerm.var mV mT) jV sj) ρ L (bfvTwoA spec) ≤
              (updateEnv (updateEnv NumTerm.var mV mT) jV sj mV).evalLen ρ L +
              evalSub (updateEnv (updateEnv NumTerm.var mV mT) jV sj) ρ L kT ↔
            evalSub (updateEnv NumTerm.var j2 sj) ρ L (bfvTwoA spec) ≤
              evalSub (updateEnv NumTerm.var j2 sj) ρ L mT +
              evalSub (updateEnv NumTerm.var j2 sj) ρ L kT
          rw [h2A, hk, hm1, updateEnv_ne _ _ (by omega), updateEnv_same]⟩,
        sameArithShapeEnv_bfvRunGoodAt spec W_walk W_dfs
          (fun y hy _ _ _ => by
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
          (fun ρ L _ => by
            show (updateEnv (updateEnv NumTerm.var mV mT) jV sj mV).evalLen ρ L =
              evalSub (updateEnv NumTerm.var j2 sj) ρ L mT
            rw [updateEnv_ne _ _ (by omega), updateEnv_same,
                evalSub_upd_fresh j2 (t := mT) (by omega) sj ρ L])
          (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩
    (v0W (.ax (.lt mT (bfvTwoA spec))) (by v0m) (by v0m)) ?_
  refine v0BAllUse j2 spec.wTerm jT _
    (.imp (.and (.lt .zero mT) (.le (bfvTwoA spec) (.add mT kT)))
      (bfvRunGoodAt spec W_walk W_dfs mT jT))
    ⟨⟨fun ρ L _ => by
        show 0 < evalSub (updateEnv NumTerm.var j2 jT) ρ L mT ↔ _
        rw [evalSub_upd_fresh j2 (t := mT) (by omega) jT ρ L]; rfl,
      fun ρ L _ => by
        have h2A := evalSub_upd_fresh j2 (t := bfvTwoA spec)
          (by dsimp [bfvTwoA, NumTerm.maxVar]; omega) jT ρ L
        have hm := evalSub_upd_fresh j2 (t := mT) (by omega) jT ρ L
        have hk := evalSub_upd_fresh j2 (t := kT) (by omega) jT ρ L
        show evalSub (updateEnv NumTerm.var j2 jT) ρ L (bfvTwoA spec) ≤
            evalSub (updateEnv NumTerm.var j2 jT) ρ L mT +
            evalSub (updateEnv NumTerm.var j2 jT) ρ L kT ↔ _
        rw [h2A, hm, hk]; rfl⟩,
      sameArithShapeEnv_bfvRunGoodAt spec W_walk W_dfs
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
        (fun ρ L _ => evalSub_upd_fresh j2 (t := mT) (by omega) jT ρ L)
        (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same])⟩
    (v0W (.ax (.lt jT spec.wTerm)) (by v0m) (by v0m)) ?_
  exact v0ImpL _ _
    (.andR _ _ (v0W (.ax (.lt .zero mT)) (by v0m) (by v0m))
      (v0W (.ax (.le (bfvTwoA spec) (.add mT kT))) (by v0m) (by v0m)))
    (v0W (.ax (bfvRunGoodAt spec W_walk W_dfs mT jT)) (by v0m) (by v0m))

/-- Single-tap child extractor from `bfvRunGoodPref ... kT`: produces fresh `(mjr, effMr, Tr, rmr)`
satisfying `mjr < walkM`, `bfvTapDestForm`, `2 * m0 ≤ effMr`, and `dfsRunGoodForm`. -/
private def v0_child_from_pref {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk W_dfs : Nat)
    (r : Fin 7) (m0 j0 : Nat) (kT : NumTerm) (bound : Nat)
    (hm0 : bfvBMax spec < m0) (hj0 : bfvBMax spec < j0)
    (hRuns : bfvBothRuns spec W_walk W_dfs ∈ Γ)
    (hPref : bfvRunGoodPref spec W_walk W_dfs kT ∈ Γ)
    (hmPos : .lt .zero (.var m0) ∈ Γ) (hmLt : .lt (.var m0) spec.aTerm ∈ Γ)
    (hjLt : .lt (.var j0) spec.wTerm ∈ Γ)
    (hStep : .le (bfvTwoA spec) (.add (.var m0) (.add kT .one)) ∈ Γ)
    (k : ∀ (mjr effMr Tr rmr : Nat),
      bound < mjr → mjr < effMr → effMr < Tr → Tr < rmr →
      V0ExtProof (.lt (.var mjr) (walkM spec) ::
        bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst r.val) (.var mjr) ::
        .le (.add (.var m0) (.var m0)) (.var effMr) ::
        dfsRunGoodForm spec W_walk W_dfs (.var mjr) (.var effMr) (.var Tr) (.var rmr) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let mj0 := bfvCellIdx spec m0 j0
  let B0 := max bound (max (bfvBMax spec) (max m0 (max j0 kT.maxVar))) + 1
  -- Bring needed hypotheses to head cleanly via cuts
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) hmLt (by v0m)) ?_
  refine v0Cut1 (.lt .zero spec.wTerm)
    (v0Arith1 (.lt (.var j0) spec.wTerm) (.lt .zero spec.wTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (.tail _ hjLt) (by v0m)) ?_
  refine v0Cut1 (.lt (.var m0) (bfvTwoA spec))
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt (.var m0) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (.tail _ (.tail _ hmLt)) (by v0m)) ?_
  refine v0CutW (.lt mj0 (walkM spec)) (v0_pair_lt (.var m0) (.var j0) (bfvTwoA spec) spec.wTerm)
    (v0MemCons (.head _) (v0MemCons (.tail _ (.tail _ (.tail _ hjLt))) v0MemNil)) ?_
  refine v0LetTerm mj0 B0 fun mjV hmjV => ?_
  refine v0Cut1 (.lt (.var mjV) spec.lenTerm)
    (v0Arith2 (.eq (.var mjV) mj0) (.lt mj0 (walkM spec)) (.lt (.var mjV) spec.lenTerm) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, walkM] at h1 h2 ⊢; omega)
      (.head _) (.tail _ (.head _)) (by v0m)) ?_
  refine v0CutW _ (v0_bfvTapDest_tot spec mjV (numConst r.val) (by omega))
    (v0MemCons (.head _) v0MemNil) ?_
  let mj'V := max (max (bfvBMax spec) mjV) (numConst r.val).maxVar + 1
  refine v0BExElimBnd mj'V spec.lenTerm _ mjV
    (fun mjr => bfvTapDestForm spec (.var mjV) (numConst r.val) (.var mjr))
    (fun mjr _ => sameArithShapeEnv_bfvTapDest spec
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp [mj'V]; omega)])
      (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp [mj'V]; omega)]; rfl)
      (fun _ L _ => (evalLen_numConst r.val _ L).trans (evalLen_numConst r.val _ L).symm)
      (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
    fun mjr hmjr => ?_
  -- Rewrite `bfvTapDestForm spec (.var mjV) (numConst r.val) (.var mjr)` to `mj0`
  let Aeq : List SigmaB0Form := [.eq (.var mjV) mj0]
  have hAeq : ∀ γ ∈ Aeq, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl; rfl
  refine v0CutW (bfvTapDestForm spec mj0 (numConst r.val) (.var mjr))
    (v0ShapeEqCond Aeq hAeq _ _
      (sameArithShapeEnv_bfvTapDest spec
        (fun _ _ _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _)))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
    (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
      (v0MemCons (.tail _ (.head _)) v0MemNil)) ?_
  -- Case split via `v0_bfvTapDest_internal_cases`
  have lift9 : ∀ {x a0 a1 a2 a3 a4 a5 a6 a7 a8 : SigmaB0Form} {l : List SigmaB0Form},
      x ∈ l → x ∈ a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: l :=
    fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))))
  refine v0CutW (bfvTapInnerMJ spec r m0 j0 (.var mjr))
    (v0_bfvTapDest_internal_cases spec r m0 j0 mjr hm0 hj0 (by omega))
    (v0MemCons (lift9 hmPos) (v0MemCons (lift9 hmLt)
      (v0MemCons (lift9 hjLt) (v0MemCons (.head _) v0MemNil)))) ?_
  dsimp only [bfvTapInnerMJ]
  refine .orL _ _ (v0AndL _ _ ?_) ?_
  · -- Branch 1: no match, `mjr = 0` -> dummy run `(2 * a, 1, 1)`!
    refine v0LetTerm (bfvTwoA spec) mjr fun effMr heff => ?_
    refine v0LetTerm .one effMr fun Tr hTr => ?_
    refine v0LetTerm .one Tr fun rmr hrmr => ?_
    have hDum : V0ExtProof [bfvBothRuns spec W_walk W_dfs, .lt .zero spec.aTerm, .lt .zero spec.wTerm]
        [dfsRunGoodForm spec W_walk W_dfs .zero (bfvTwoA spec) .one .one] :=
      v0AndL _ _ (v0_dfsRunGood_dummy spec W_walk W_dfs)
    refine v0CutW (dfsRunGoodForm spec W_walk W_dfs .zero (bfvTwoA spec) .one .one) hDum
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hRuns))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.head _))))))))))))) v0MemNil))) ?_
    let Ad : List SigmaB0Form := [.eq (.var mjr) .zero, .eq (.var effMr) (bfvTwoA spec),
      .eq (.var Tr) .one, .eq (.var rmr) .one]
    have hAd : ∀ γ ∈ Ad, γ.isArithAtom = true := fun γ hγ => by
      simp only [Ad, List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl | rfl | rfl <;> rfl
    refine v0CutW (dfsRunGoodForm spec W_walk W_dfs (.var mjr) (.var effMr) (.var Tr) (.var rmr))
      (v0ShapeEqCond Ad hAd _ _
        (sameArithShapeEnv_dfsRunGood spec W_walk W_dfs (fun _ _ _ _ _ => rfl)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.head _))))).symm)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.tail _ (.head _)))))).symm))).1
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
          (v0MemCons (.tail _ (.tail _ (.head _)))
            (v0MemCons (.tail _ (.head _)) (v0MemCons (.head _) v0MemNil))))) ?_
    refine v0Cut1 (.le (.add (.var m0) (.var m0)) (.var effMr))
      (v0Arith2 (.lt (.var m0) spec.aTerm) (.eq (.var effMr) (bfvTwoA spec))
        (.le (.add (.var m0) (.var m0)) (.var effMr)) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hmLt))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by v0m)) ?_
    exact v0WL (k mjr effMr Tr rmr (by omega) heff hTr hrmr)
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
          (v0MemCons (.head _) (v0MemCons (.tail _ (.head _))
            fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hx))))))))))))
  · -- Branch 2: `∃ d < 2 * W`, least match with `mjr = (2 * m0) * W + d`!
    let A1 := bfvSubMJ spec m0 j0 (spec.sel r)
    let B1 := SigmaB0Form.bAll (bfvDTap spec r) (.var spec.dVar)
      (.neg (bfvSubMJ spec m0 j0 ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r)))))
    refine v0BExElimBnd spec.dVar (bfvTwoW spec) _ mjr
      (fun d => .and (.and (A1.substNum spec.dVar (.var d)) (B1.substNum spec.dVar (.var d)))
        (.eq (.var mjr) (.add (.mul (.add (.var m0) (.var m0)) spec.wTerm) (.var d))))
      (fun d _ => ⟨⟨sameArithShapeEnv_to_substNum spec.dVar (.var d) A1,
          sameArithShapeEnv_to_substNum spec.dVar (.var d) B1⟩,
        fun ρ L _ => by
          have hw := evalSub_upd_fresh spec.dVar (t := spec.wTerm)
            (by have := spec.wTerm_fresh; omega) (.var d) ρ L
          have hbp := bfvBMax_props spec
          show (updateEnv NumTerm.var spec.dVar (.var d) mjr).evalLen ρ L =
              ((updateEnv NumTerm.var spec.dVar (.var d) m0).evalLen ρ L +
               (updateEnv NumTerm.var spec.dVar (.var d) m0).evalLen ρ L) *
              evalSub (updateEnv NumTerm.var spec.dVar (.var d)) ρ L spec.wTerm +
              (updateEnv NumTerm.var spec.dVar (.var d) spec.dVar).evalLen ρ L ↔ _
          rw [hw, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩)
      fun d hd => ?_
    refine v0SwapL _ _ (v0AndL _ _ ?_)
    -- Context: `[A1∧B1, mjr = 2*m0*W + d, d < 2*W, tapDest, mjr < lenTerm, ...]`
    -- Split `d < W` vs `W ≤ d`!
    -- Bind `effMr` above `max mjr d`, THEN `v0_bfvRunGoodAt_elim` above `effMr`!
    have useChildClean : ∀ (mC jC : NumTerm) (ΓC : List SigmaB0Form),
        (.lt .zero mC ∈ ΓC) → (.lt mC (bfvTwoA spec) ∈ ΓC) →
        (.lt jC spec.wTerm ∈ ΓC) → (.le (bfvTwoA spec) (.add mC kT) ∈ ΓC) →
        (.le (.add (.var m0) (.var m0)) mC ∈ ΓC) →
        (.eq (.var mjr) (.add (.mul mC spec.wTerm) jC) ∈ ΓC) →
        (bfvRunGoodPref spec W_walk W_dfs kT ∈ ΓC) →
        (.lt (.var mjr) (walkM spec) ∈ ΓC) →
        (bfvTapDestForm spec mj0 (numConst r.val) (.var mjr) ∈ ΓC) →
        (∀ {φ}, φ ∈ Γ → φ ∈ ΓC) →
        V0ExtProof ΓC Δ := fun mC jC ΓC h1 h2 h3 h4 h5 h6 hPr hMj hTap hG => by
      refine v0LetTerm mC (max mjr d) fun effMr heff => ?_
      refine v0CutW (bfvRunGoodAt spec W_walk W_dfs mC jC)
        (v0_bfvRunGoodPref_use spec W_walk W_dfs kT mC jC)
        (v0MemCons (.tail _ hPr) (v0MemCons (.tail _ h1) (v0MemCons (.tail _ h2)
          (v0MemCons (.tail _ h3) (v0MemCons (.tail _ h4) v0MemNil))))) ?_
      refine v0_bfvRunGoodAt_elim spec W_walk W_dfs mC jC effMr fun Tr rmr _ hTr hTrm => ?_
      let Ac : List SigmaB0Form := [.eq (.var mjr) (.add (.mul mC spec.wTerm) jC), .eq (.var effMr) mC]
      have hAc : ∀ γ ∈ Ac, γ.isArithAtom = true := fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · rfl
        · rcases List.mem_singleton.mp h' with rfl; rfl
      refine v0CutW (dfsRunGoodForm spec W_walk W_dfs (.var mjr) (.var effMr) (.var Tr) (.var rmr))
        (v0ShapeEqCond Ac hAc _ _
          (sameArithShapeEnv_dfsRunGood spec W_walk W_dfs (fun _ _ _ _ _ => rfl)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ h6))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
            (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil))) ?_
      refine v0Cut1 (.le (.add (.var m0) (.var m0)) (.var effMr))
        (v0Arith2 (.eq (.var effMr) mC) (.le (.add (.var m0) (.var m0)) mC)
          (.le (.add (.var m0) (.var m0)) (.var effMr)) rfl rfl rfl
          (fun _ _ ha hb => by dsimp only [satArithAtomP, NumTerm.evalLen] at ha hb ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h5))))) (by v0m)) ?_
      exact v0WL (k mjr effMr Tr rmr (by omega) (by omega) hTr hTrm)
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hMj))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hTap))))))
            (v0MemCons (.head _) (v0MemCons (.tail _ (.head _))
              fun _ hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hG hx))))))))))
    refine v0ArithOr (.lt (.var d) spec.wTerm) (.le spec.wTerm (.var d)) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom]
        exact (Nat.lt_or_ge (ρ d) (spec.wTerm.evalLen ρ L)).imp decide_eq_true decide_eq_true) ?_ ?_
    · -- Subcase `d < W`: child `(2 * m0, d)`
      let mC := NumTerm.add (.var m0) (.var m0)
      refine v0Cut1 (.lt .zero mC)
        (v0Arith1 (.lt .zero (.var m0)) (.lt .zero mC) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, mC, NumTerm.evalLen] at h1 ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hmPos))))) (by v0m)) ?_
      refine v0Cut1 (.lt mC (bfvTwoA spec))
        (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt mC (bfvTwoA spec)) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, mC, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hmLt)))))) (by v0m)) ?_
      refine v0Cut1 (.le (bfvTwoA spec) (.add mC kT))
        (v0Arith2 (.lt .zero (.var m0)) (.le (bfvTwoA spec) (.add (.var m0) (.add kT .one)))
          (.le (bfvTwoA spec) (.add mC kT)) rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, mC, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hmPos)))))))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hStep))))))) (by v0m)) ?_
      refine v0Cut1 (.le mC mC)
        (v0WL (v0ArithTrue (.le mC mC) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      exact useChildClean mC (.var d) _
        (.tail _ (.tail _ (.tail _ (.head _))))
        (.tail _ (.tail _ (.head _)))
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (.tail _ (.head _)) (.head _)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hPref)))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        fun hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hx))))))))
    · -- Subcase `W ≤ d`: `d = W + j2`, child `(2 * m0 + 1, j2)`
      refine v0_sub_exists spec.wTerm (.var d) (max mjr d) (.head _) fun j2 hj2 => ?_
      let mC := NumTerm.add (.add (.var m0) (.var m0)) .one
      refine v0Cut1 (.lt .zero mC)
        (v0WL (v0ArithTrue (.lt .zero mC) rfl fun _ _ => by
          dsimp only [satArithAtom, mC, NumTerm.evalLen]; exact decide_eq_true (by omega)) v0MemNil) ?_
      refine v0Cut1 (.lt mC (bfvTwoA spec))
        (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt mC (bfvTwoA spec)) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, mC, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hmLt)))))))) (by v0m)) ?_
      refine v0Cut1 (.lt (.var j2) spec.wTerm)
        (v0Arith2 (.lt (.var d) (bfvTwoW spec)) (.eq (.var d) (.add spec.wTerm (.var j2)))
          (.lt (.var j2) spec.wTerm) rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, bfvTwoW, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          (.tail _ (.tail _ (.tail _ (.head _)))) (by v0m)) ?_
      refine v0Cut1 (.le (bfvTwoA spec) (.add mC kT))
        (v0Arith2 (.lt .zero (.var m0)) (.le (bfvTwoA spec) (.add (.var m0) (.add kT .one)))
          (.le (bfvTwoA spec) (.add mC kT)) rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, mC, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hmPos))))))))))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hStep))))))))))
          (by v0m)) ?_
      refine v0Cut1 (.le (.add (.var m0) (.var m0)) mC)
        (v0WL (v0ArithTrue (.le (.add (.var m0) (.var m0)) mC) rfl fun _ _ => by
          dsimp only [satArithAtom, mC, NumTerm.evalLen]; exact decide_eq_true (by omega)) v0MemNil) ?_
      refine v0Cut1 (.eq (.var mjr) (.add (.mul mC spec.wTerm) (.var j2)))
        (v0Arith2 (.eq (.var mjr) (.add (.mul (.add (.var m0) (.var m0)) spec.wTerm) (.var d)))
          (.eq (.var d) (.add spec.wTerm (.var j2)))
          (.eq (.var mjr) (.add (.mul mC spec.wTerm) (.var j2))) rfl rfl rfl
          (fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, mC, NumTerm.evalLen] at h1 h2 ⊢
            rw [h1, h2]; simp only [Nat.add_mul, Nat.one_mul]; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by v0m)) ?_
      exact useChildClean mC (.var j2) _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (.tail _ (.tail _ (.tail _ (.head _))))
        (.tail _ (.tail _ (.head _)))
        (.tail _ (.head _)) (.head _)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hPref)))))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
        fun hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hx))))))))))))

private def bfvRunGoodIndPred (spec : BFVSpec) (W_walk W_dfs : Nat) : TermPredForm where
  boundVar := bfvBMax spec + 12
  pred := fun z => bfvRunGoodPref spec W_walk W_dfs z
  pred_maxVar := fun z => by
    have hbp := bfvBMax_props spec
    let K := bfvBMax spec + z.maxVar
    let mV := max (bfvBMax spec) z.maxVar + 1
    let jV := mV + 1
    have hAt := bfvRunGoodAt_maxVar_le spec W_walk W_dfs (K := K + 2)
      (mT := .var mV) (jT := .var jV) (by omega)
      (by dsimp [NumTerm.maxVar, mV, K]; omega) (by dsimp [NumTerm.maxVar, jV, mV, K]; omega)
    dsimp only [bfvRunGoodPref]
    change (SigmaB0Form.bAll mV (bfvTwoA spec) (.bAll jV spec.wTerm
      (.imp (.and (.lt .zero (.var mV)) (.le (bfvTwoA spec) (.add (.var mV) z)))
        (bfvRunGoodAt spec W_walk W_dfs (.var mV) (.var jV))))).maxVar ≤ _
    generalize bfvRunGoodAt spec W_walk W_dfs (.var mV) (.var jV) = rga at hAt ⊢
    dsimp only [bfvTwoA, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
    dsimp only [mV, jV, K] at hAt ⊢
    omega
  pred_shape := fun _ _ _ _ _ hf hz =>
    sameArithShapeEnv_bfvRunGoodPref spec W_walk W_dfs (fun y hy => hf y (by omega)) hz

/-- Bottom-up `Σ^B_0`-induction proving `bfvRunGoodPref spec W_walk W_dfs (bfvTwoA spec)` in `V⁰`
from `bfvBothRuns spec W_walk W_dfs` alone. -/
def v0_all_nodes_dfsRunGood (spec : BFVSpec) (W_walk W_dfs : Nat) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs]
      [bfvRunGoodPref spec W_walk W_dfs (bfvTwoA spec)] := by
  let Pr := bfvRunGoodIndPred spec W_walk W_dfs
  refine v0IndPred Pr [bfvBothRuns spec W_walk W_dfs] [] (bfvTwoA spec) ?_ fun z _ => ?_
  · -- Base `k = 0`: `m0 < 2 * a ∧ 2 * a ≤ m0 + 0` is impossible
    dsimp only [Pr, bfvRunGoodIndPred]
    refine v0_bfvRunGoodPref_intro spec W_walk W_dfs .zero 0 fun m0 _ _ _ _ => ?_
    exact v0ArithBot2 (.lt (.var m0) (bfvTwoA spec)) (.le (bfvTwoA spec) (.add (.var m0) .zero))
      rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (by v0m) (by v0m)
  · -- Step `z -> z + 1`: split `a ≤ m0` (leaf) vs `m0 < a` (internal)
    dsimp only [Pr, bfvRunGoodIndPred]
    refine v0_bfvRunGoodPref_intro spec W_walk W_dfs (.add (.var z) .one) z fun m0 j0 hm0 _ hj0 => ?_
    refine v0ArithOr (.le spec.aTerm (.var m0)) (.lt (.var m0) spec.aTerm) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom]
        exact (Nat.lt_or_ge (ρ m0) (spec.aTerm.evalLen ρ L)).symm.imp
          decide_eq_true decide_eq_true) ?_ ?_
    · -- Leaf `a ≤ m0`: split on `bfvSubMJ spec m0 j0 spec.leaf`
      refine v0Cut1 (.lt .zero spec.aTerm)
        (v0Arith1 (.lt (.var m0) (bfvTwoA spec)) (.lt .zero spec.aTerm) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt .one (.add (dfsS spec) .one))
        (v0Arith1 (.lt .zero spec.aTerm) (.lt .one (.add (dfsS spec) .one)) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP, dfsS, dfsCube, NumTerm.evalLen] at h1 ⊢
            simp only [evalLen_numConst]
            have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
          (by v0m) (by v0m)) ?_
      refine v0LEM (bfvSubMJ spec m0 j0 spec.leaf) ?_ ?_
      · have hLT : V0ExtProof [bfvBothRuns spec W_walk W_dfs, .lt .zero spec.aTerm,
            .le spec.aTerm (.var m0), .lt (.var m0) (bfvTwoA spec), .lt (.var j0) spec.wTerm,
            bfvSubMJ spec m0 j0 spec.leaf]
            [dfsRunGoodForm spec W_walk W_dfs (bfvCellIdx spec m0 j0) (.var m0) .one (numConst 2)] :=
          v0AndL _ _ (v0_dfsRunGood_leaf_true spec W_walk W_dfs m0 j0 hm0 (by omega))
        refine v0CutW _ hLT (by v0m) ?_
        refine v0Cut1 (.lt (numConst 2) (numConst 3))
          (v0WL (v0ArithTrue (.lt (numConst 2) (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
        exact v0WL (v0_bfvRunGoodAt_intro spec W_walk W_dfs (.var m0) (.var j0) .one (numConst 2)) (by v0m)
      · have hLF : V0ExtProof [bfvBothRuns spec W_walk W_dfs, .lt .zero spec.aTerm,
            .le spec.aTerm (.var m0), .lt (.var m0) (bfvTwoA spec), .lt (.var j0) spec.wTerm,
            .neg (bfvSubMJ spec m0 j0 spec.leaf)]
            [dfsRunGoodForm spec W_walk W_dfs (bfvCellIdx spec m0 j0) (.var m0) .one .one] :=
          v0AndL _ _ (v0_dfsRunGood_leaf_false spec W_walk W_dfs m0 j0 hm0 (by omega))
        refine v0CutW _ hLF (by v0m) ?_
        refine v0Cut1 (.lt .one (numConst 3))
          (v0WL (v0ArithTrue (.lt .one (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
        exact v0WL (v0_bfvRunGoodAt_intro spec W_walk W_dfs (.var m0) (.var j0) .one .one) (by v0m)
    · -- Internal `0 < m0 < a`: extract 7 children via `v0_child_from_pref`, then `v0_dfsRunGood_internal`!
      have l4 : ∀ {x a1 a2 a3 a4 : SigmaB0Form} {l : List SigmaB0Form},
          x ∈ l → x ∈ a1 :: a2 :: a3 :: a4 :: l :=
        fun h => .tail _ (.tail _ (.tail _ (.tail _ h)))
      refine v0_child_from_pref spec W_walk W_dfs 0 m0 j0 (.var z) j0 hm0 (by omega)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (.tail _ (.head _)) (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        fun mj0 eff0 T0 rm0 _ _ _ h0 => ?_
      refine v0_child_from_pref spec W_walk W_dfs 1 m0 j0 (.var z) rm0 hm0 (by omega)
        (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        (l4 (.tail _ (.head _))) (l4 (.head _)) (l4 (.tail _ (.tail _ (.tail _ (.head _)))))
        (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        fun mj1 eff1 T1 rm1 _ _ _ h1 => ?_
      refine v0_child_from_pref spec W_walk W_dfs 2 m0 j0 (.var z) rm1 hm0 (by omega)
        (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        (l4 (l4 (.tail _ (.head _)))) (l4 (l4 (.head _))) (l4 (l4 (.tail _ (.tail _ (.tail _ (.head _))))))
        (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        fun mj2 eff2 T2 rm2 _ _ _ h2 => ?_
      refine v0_child_from_pref spec W_walk W_dfs 3 m0 j0 (.var z) rm2 hm0 (by omega)
        (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        (l4 (l4 (l4 (.tail _ (.head _))))) (l4 (l4 (l4 (.head _))))
        (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.head _)))))))
        (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        fun mj3 eff3 T3 rm3 _ _ _ h3 => ?_
      refine v0_child_from_pref spec W_walk W_dfs 4 m0 j0 (.var z) rm3 hm0 (by omega)
        (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
        (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        (l4 (l4 (l4 (l4 (.tail _ (.head _)))))) (l4 (l4 (l4 (l4 (.head _)))))
        (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.head _))))))))
        (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        fun mj4 eff4 T4 rm4 _ _ _ h4 => ?_
      refine v0_child_from_pref spec W_walk W_dfs 5 m0 j0 (.var z) rm4 hm0 (by omega)
        (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
        (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
        (l4 (l4 (l4 (l4 (l4 (.tail _ (.head _))))))) (l4 (l4 (l4 (l4 (l4 (.head _))))))
        (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.head _)))))))))
        (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        fun mj5 eff5 T5 rm5 _ _ _ h5 => ?_
      refine v0_child_from_pref spec W_walk W_dfs 6 m0 j0 (.var z) rm5 hm0 (by omega)
        (l4 (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
        (l4 (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
        (l4 (l4 (l4 (l4 (l4 (l4 (.tail _ (.head _)))))))) (l4 (l4 (l4 (l4 (l4 (l4 (.head _)))))))
        (l4 (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.head _))))))))))
        (l4 (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
        fun mj6 eff6 T6 rm6 _ _ _ _ => ?_
      have mk4 : ∀ {a b c d : SigmaB0Form} {l : List SigmaB0Form},
          a ∈ a :: b :: c :: d :: l ∧ b ∈ a :: b :: c :: d :: l ∧
          c ∈ a :: b :: c :: d :: l ∧ d ∈ a :: b :: c :: d :: l :=
        ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩
      have lift4t : ∀ {a b c d : SigmaB0Form} {l l' : List SigmaB0Form},
          (∀ {x}, x ∈ l → x ∈ l') → (a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ d ∈ l) →
          (a ∈ l' ∧ b ∈ l' ∧ c ∈ l' ∧ d ∈ l') :=
        fun f h => ⟨f h.1, f h.2.1, f h.2.2.1, f h.2.2.2⟩
      exact v0_dfsRunGood_internal spec W_walk W_dfs m0 j0
        (.var mj0) (.var eff0) (.var T0) (.var rm0)
        (.var mj1) (.var eff1) (.var T1) (.var rm1)
        (.var mj2) (.var eff2) (.var T2) (.var rm2)
        (.var mj3) (.var eff3) (.var T3) (.var rm3)
        (.var mj4) (.var eff4) (.var T4) (.var rm4)
        (.var mj5) (.var eff5) (.var T5) (.var rm5)
        (.var mj6) (.var eff6) (.var T6) (.var rm6) rm6 hm0 hj0
        (l4 (l4 (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
        (l4 (l4 (l4 (l4 (l4 (l4 (l4 (.tail _ (.head _)))))))))
        (l4 (l4 (l4 (l4 (l4 (l4 (l4 (.head _))))))))
        (l4 (l4 (l4 (l4 (l4 (l4 (l4 (.tail _ (.tail _ (.tail _ (.head _)))))))))))
        (lift4t (fun h => l4 (l4 (l4 (l4 (l4 (l4 h)))))) mk4)
        (lift4t (fun h => l4 (l4 (l4 (l4 (l4 h))))) mk4)
        (lift4t (fun h => l4 (l4 (l4 (l4 h)))) mk4)
        (lift4t (fun h => l4 (l4 (l4 h))) mk4)
        (lift4t (fun h => l4 (l4 h)) mk4)
        (lift4t (fun h => l4 h) mk4)
        mk4
        fun _ _ _ _ _ _ _ TOut rmOut _ _ _ _ _ _ _ _ _ =>
          v0WL (v0_bfvRunGoodAt_intro spec W_walk W_dfs (.var m0) (.var j0) (.var TOut) (.var rmOut))
            (v0MemCons (.head _) (v0MemCons (.tail _ (.head _))
              (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                (.tail _ (.head _)))))))))))))))))) v0MemNil)))

/-! ## Section 3: `bfvForm` Derivation, `vl_derives_bfv`, & `vnc1_sub_vl` -/

/-- Comprehension definition `Y[x] ↔ dfsOutBit spec W_walk W_dfs x` for `x < spec.lenTerm`. -/
def bfvDefY (spec : BFVSpec) (W_walk W_dfs Y x : Nat) : SigmaB0Form :=
  .bAll x spec.lenTerm (.iff (.mem (.var x) Y) (dfsOutBit spec W_walk W_dfs (.var x)))

/-- Instantiates `bfvDefY` at any index term `mjT < walkM spec`. -/
def v0_bfvDefY_at (spec : BFVSpec) (W_walk W_dfs Y x : Nat) (hx : bfvBMax spec < x) (mjT : NumTerm) :
    V0ExtProof [bfvDefY spec W_walk W_dfs Y x, .lt mjT (walkM spec)]
      [.iff (.mem mjT Y) (dfsOutBit spec W_walk W_dfs mjT)] := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [bfvDefY]
  exact v0BAllUse x spec.lenTerm mjT _ (.iff (.mem mjT Y) (dfsOutBit spec W_walk W_dfs mjT))
    (sameArithShapeEnv_iff
      ⟨rfl, fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
      ⟨rfl, fun ρ L _ => by
        have hS := evalSub_upd_fresh x (t := dfsS spec) (by omega) mjT ρ L
        have hV := evalSub_upd_fresh x (t := dfsV spec) (by omega) mjT ρ L
        have hP := evalSub_upd_fresh x (t := dfsPack spec .one .zero .zero (numConst 2))
          (by dsimp [dfsPack, NumTerm.maxVar]; simp; omega) mjT ρ L
        dsimp only [dfsJobSpec, VLJobSpec.cellIdx]
        show ((updateEnv NumTerm.var x mjT x).evalLen ρ L *
              (evalSub (updateEnv NumTerm.var x mjT) ρ L (dfsS spec) + 1) +
              evalSub (updateEnv NumTerm.var x mjT) ρ L (dfsS spec)) *
              evalSub (updateEnv NumTerm.var x mjT) ρ L (dfsV spec) +
              evalSub (updateEnv NumTerm.var x mjT) ρ L (dfsPack spec .one .zero .zero (numConst 2)) = _
        rw [updateEnv_same, hS, hV, hP]; rfl⟩)
    (v0W (.ax (.lt mjT (walkM spec))) (by v0m) (by v0m))
    (v0W (.ax (.iff (.mem mjT Y) (dfsOutBit spec W_walk W_dfs mjT))) (by v0m) (by v0m))

private theorem evalSub_substNum_var (x z : Nat) (s : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ t : NumTerm,
      evalSub (updateEnv s x (s z)) ρ L t = evalSub s ρ L (t.substNum x (.var z))
  | .zero | .one | .len _ => rfl
  | .var y => by
      dsimp only [NumTerm.substNum, evalSub, NumTerm.evalLen]
      by_cases hy : y = x
      · subst hy; simp [updateEnv]
      · simp [updateEnv, hy]
  | .add a b => by
      show evalSub (updateEnv s x (s z)) ρ L a + evalSub (updateEnv s x (s z)) ρ L b =
        evalSub s ρ L (a.substNum x (.var z)) + evalSub s ρ L (b.substNum x (.var z))
      rw [evalSub_substNum_var x z s ρ L a, evalSub_substNum_var x z s ρ L b]
  | .mul a b => by
      show evalSub (updateEnv s x (s z)) ρ L a * evalSub (updateEnv s x (s z)) ρ L b =
        evalSub s ρ L (a.substNum x (.var z)) * evalSub s ρ L (b.substNum x (.var z))
      rw [evalSub_substNum_var x z s ρ L a, evalSub_substNum_var x z s ρ L b]

private theorem sameArithShapeEnv_substNumRaw_var (x z : Nat) :
    ∀ (φ : SigmaB0Form) (s : Nat → NumTerm), φ.boundVarsGe (z + 1) →
      SameArithShapeEnv [] (updateEnv s x (s z)) s φ (φ.substNumRaw x (.var z))
  | .eq a b, s, _ => fun ρ L _ => by
      show evalSub (updateEnv s x (s z)) ρ L a = evalSub (updateEnv s x (s z)) ρ L b ↔
        evalSub s ρ L (a.substNum x (.var z)) = evalSub s ρ L (b.substNum x (.var z))
      rw [evalSub_substNum_var, evalSub_substNum_var]
  | .le a b, s, _ => fun ρ L _ => by
      show evalSub (updateEnv s x (s z)) ρ L a ≤ evalSub (updateEnv s x (s z)) ρ L b ↔
        evalSub s ρ L (a.substNum x (.var z)) ≤ evalSub s ρ L (b.substNum x (.var z))
      rw [evalSub_substNum_var, evalSub_substNum_var]
  | .lt a b, s, _ => fun ρ L _ => by
      show evalSub (updateEnv s x (s z)) ρ L a < evalSub (updateEnv s x (s z)) ρ L b ↔
        evalSub s ρ L (a.substNum x (.var z)) < evalSub s ρ L (b.substNum x (.var z))
      rw [evalSub_substNum_var, evalSub_substNum_var]
  | .mem a U, s, _ => ⟨rfl, fun ρ L _ => evalSub_substNum_var x z s ρ L a⟩
  | .const _, _, _ => rfl
  | .neg a, s, hb => sameArithShapeEnv_substNumRaw_var x z a s hb
  | .and a b, s, hb =>
      ⟨sameArithShapeEnv_substNumRaw_var x z a s hb.1,
       sameArithShapeEnv_substNumRaw_var x z b s hb.2⟩
  | .or a b, s, hb =>
      ⟨sameArithShapeEnv_substNumRaw_var x z a s hb.1,
       sameArithShapeEnv_substNumRaw_var x z b s hb.2⟩
  | .bAll y b a, s, hb => by
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        refine ⟨fun ρ L _ => evalSub_substNum_var y z s ρ L b, fun t => ?_⟩
        exact sameArithShapeEnv_self [] a _ _ fun u _ _ _ _ => by
          by_cases huy : u = y <;> simp [updateEnv, huy]
      · simp only [hyx, ↓reduceIte]
        have hyz : z ≠ y := by have := hb.1; omega
        refine ⟨fun ρ L _ => evalSub_substNum_var x z s ρ L b, fun t => ?_⟩
        have hstep := sameArithShapeEnv_substNumRaw_var x z a (updateEnv s y t) hb.2
        have heq : updateEnv (updateEnv s y t) x ((updateEnv s y t) z) =
            updateEnv (updateEnv s x (s z)) y t := by
          funext u
          by_cases huy : u = y
          · subst huy; simp [updateEnv, hyx]
          · by_cases hux : u = x
            · subst hux; simp [updateEnv, huy, hyz]
            · simp [updateEnv, huy, hux]
        rw [heq] at hstep; exact hstep
  | .bEx y b a, s, hb => by
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]
        refine ⟨fun ρ L _ => evalSub_substNum_var y z s ρ L b, fun t => ?_⟩
        exact sameArithShapeEnv_self [] a _ _ fun u _ _ _ _ => by
          by_cases huy : u = y <;> simp [updateEnv, huy]
      · simp only [hyx, ↓reduceIte]
        have hyz : z ≠ y := by have := hb.1; omega
        refine ⟨fun ρ L _ => evalSub_substNum_var x z s ρ L b, fun t => ?_⟩
        have hstep := sameArithShapeEnv_substNumRaw_var x z a (updateEnv s y t) hb.2
        have heq : updateEnv (updateEnv s y t) x ((updateEnv s y t) z) =
            updateEnv (updateEnv s x (s z)) y t := by
          funext u
          by_cases huy : u = y
          · subst huy; simp [updateEnv, hyx]
          · by_cases hux : u = x
            · subst hux; simp [updateEnv, huy, hyz]
            · simp [updateEnv, huy, hux]
        rw [heq] at hstep; exact hstep

private theorem sameArithShapeEnv_freshen_self :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (s : Nat → NumTerm),
      (∀ x ≤ φ.maxVar, ren x < next) →
      SameArithShapeEnv [] (fun x => s (ren x)) s φ (φ.freshen ren next).1
  | .eq a b, ren, _, s, _ | .le a b, ren, _, s, _ | .lt a b, ren, _, s, _ => fun ρ L _ => by
      dsimp only [SigmaB0Form.freshen, evalSub]
      rw [NumTerm.evalLen_mapVar ren _ _ L a (fun _ _ => rfl),
          NumTerm.evalLen_mapVar ren _ _ L b (fun _ _ => rfl)]
  | .mem a _, ren, _, s, _ => ⟨rfl, fun ρ L _ => by
      dsimp only [SigmaB0Form.freshen, evalSub]
      rw [NumTerm.evalLen_mapVar ren _ _ L a (fun _ _ => rfl)]⟩
  | .const _, _, _, _, _ => rfl
  | .neg a, ren, next, s, hlt => sameArithShapeEnv_freshen_self a ren next s hlt
  | .and a b, ren, next, s, hlt | .or a b, ren, next, s, hlt =>
      ⟨sameArithShapeEnv_freshen_self a ren next s
          (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _))),
       sameArithShapeEnv_freshen_self b ren (a.freshen ren next).2 s
          (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _)))
            (a.freshen_le_snd ren next))⟩
  | .bAll x b a, ren, next, s, hlt | .bEx x b a, ren, next, s, hlt => by
      dsimp only [SigmaB0Form.freshen]
      refine ⟨fun ρ L _ => by
          dsimp only [evalSub]; rw [NumTerm.evalLen_mapVar ren _ _ L b (fun _ _ => rfl)],
        fun t => ?_⟩
      have hih := sameArithShapeEnv_freshen_self a (updateEnv ren x next) (next + 1)
        (updateEnv s next t) fun y hy => by
          by_cases hyx : y = x
          · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
          · rw [updateEnv_ne _ _ hyx]
            exact Nat.lt_succ_of_lt (hlt y
              (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      refine sameArithShapeEnv_trans (sameArithShapeEnv_self [] a _ _ fun y hy _ _ _ => ?_) hih
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · have hne : ren y ≠ next := Nat.ne_of_lt (hlt y
          (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        simp [updateEnv, hyx, hne]

private theorem sameArithShapeEnv_substNum_var (x z : Nat) (φ : SigmaB0Form) (s : Nat → NumTerm) :
    SameArithShapeEnv [] (updateEnv s x (s z)) s φ (φ.substNum x (.var z)) := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar (NumTerm.var z).maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (z + 1) :=
    boundVarsGe_mono (by dsimp only [next, NumTerm.maxVar]; omega) _ (φ.freshen_boundVarsGe id next)
  exact sameArithShapeEnv_trans
    (sameArithShapeEnv_freshen_self φ id next (updateEnv s x (s z))
      (fun y hy => by dsimp only [id, next]; omega))
    (sameArithShapeEnv_substNumRaw_var x z (φ.freshen id next).1 s hbv)

/-- Single-tap child extractor at full prefix `bfvRunGoodPref ... (bfvTwoA spec)`, additionally
deriving `(.eq (.var rmr) (numConst 2)).iff (bfvTapMJ spec Y m0 j0 r)`. -/
private def v0_child_with_tapIff {Γ Δ : List SigmaB0Form} (spec : BFVSpec)
    (W_walk W_dfs Y xDef : Nat) (r : Fin 7) (m0 j0 : Nat) (bound : Nat)
    (hxDef : bfvBMax spec < xDef) (hm0 : bfvBMax spec < m0) (hj0 : bfvBMax spec < j0)
    (hRuns : bfvBothRuns spec W_walk W_dfs ∈ Γ)
    (hDef : bfvDefY spec W_walk W_dfs Y xDef ∈ Γ)
    (hPref : bfvRunGoodPref spec W_walk W_dfs (bfvTwoA spec) ∈ Γ)
    (hmPos : .lt .zero (.var m0) ∈ Γ) (hmLt : .lt (.var m0) spec.aTerm ∈ Γ)
    (hjLt : .lt (.var j0) spec.wTerm ∈ Γ)
    (k : ∀ (mjr effMr Tr rmr : Nat),
      bound < mjr → mjr < effMr → effMr < Tr → Tr < rmr →
      V0ExtProof (.lt (.var mjr) (walkM spec) ::
        bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst r.val) (.var mjr) ::
        .le (.add (.var m0) (.var m0)) (.var effMr) ::
        dfsRunGoodForm spec W_walk W_dfs (.var mjr) (.var effMr) (.var Tr) (.var rmr) ::
        .iff (.eq (.var rmr) (numConst 2)) (bfvTapMJ spec Y m0 j0 r) :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  have hbp := bfvBMax_props spec
  have hwF := spec.wTerm_fresh
  have hd'le := bfvDTap_le_bMax spec r
  let mj0 := bfvCellIdx spec m0 j0
  let B0 := max bound (max (bfvBMax spec) (max m0 (max j0 xDef))) + 1
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) hmLt (by v0m)) ?_
  refine v0Cut1 (.lt .zero spec.wTerm)
    (v0Arith1 (.lt (.var j0) spec.wTerm) (.lt .zero spec.wTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (.tail _ hjLt) (by v0m)) ?_
  refine v0Cut1 (.lt (.var m0) (bfvTwoA spec))
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt (.var m0) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (.tail _ (.tail _ hmLt)) (by v0m)) ?_
  refine v0CutW (.lt mj0 (walkM spec)) (v0_pair_lt (.var m0) (.var j0) (bfvTwoA spec) spec.wTerm)
    (v0MemCons (.head _) (v0MemCons (.tail _ (.tail _ (.tail _ hjLt))) v0MemNil)) ?_
  refine v0LetTerm mj0 B0 fun mjV hmjV => ?_
  refine v0Cut1 (.lt (.var mjV) spec.lenTerm)
    (v0Arith2 (.eq (.var mjV) mj0) (.lt mj0 (walkM spec)) (.lt (.var mjV) spec.lenTerm) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, walkM] at h1 h2 ⊢; omega)
      (.head _) (.tail _ (.head _)) (by v0m)) ?_
  refine v0CutW _ (v0_bfvTapDest_tot spec mjV (numConst r.val) (by omega))
    (v0MemCons (.head _) v0MemNil) ?_
  let mj'V := max (max (bfvBMax spec) mjV) (numConst r.val).maxVar + 1
  refine v0BExElimBnd mj'V spec.lenTerm _ mjV
    (fun mjr => bfvTapDestForm spec (.var mjV) (numConst r.val) (.var mjr))
    (fun mjr _ => sameArithShapeEnv_bfvTapDest spec
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp [mj'V]; omega)])
      (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by dsimp [mj'V]; omega)]; rfl)
      (fun _ L _ => (evalLen_numConst r.val _ L).trans (evalLen_numConst r.val _ L).symm)
      (fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
    fun mjr hmjr => ?_
  let Aeq : List SigmaB0Form := [.eq (.var mjV) mj0]
  have hAeq : ∀ γ ∈ Aeq, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl; rfl
  refine v0CutW (bfvTapDestForm spec mj0 (numConst r.val) (.var mjr))
    (v0ShapeEqCond Aeq hAeq _ _
      (sameArithShapeEnv_bfvTapDest spec (fun _ _ _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _)))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
    (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
      (v0MemCons (.tail _ (.head _)) v0MemNil)) ?_
  have lift9 : ∀ {x a0 a1 a2 a3 a4 a5 a6 a7 a8 : SigmaB0Form} {l : List SigmaB0Form},
      x ∈ l → x ∈ a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: l :=
    fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))))
  refine v0CutW (bfvTapInnerMJ spec r m0 j0 (.var mjr))
    (v0_bfvTapDest_internal_cases spec r m0 j0 mjr hm0 hj0 (by omega))
    (v0MemCons (lift9 hmPos) (v0MemCons (lift9 hmLt)
      (v0MemCons (lift9 hjLt) (v0MemCons (.head _) v0MemNil)))) ?_
  let A1 := bfvSubMJ spec m0 j0 (spec.sel r)
  let B1Body := SigmaB0Form.neg
    (bfvSubMJ spec m0 j0 ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))))
  let B1At (dv : NumTerm) : SigmaB0Form := SigmaB0Form.bAll (bfvDTap spec r) dv B1Body
  let cIdxD (dv : NumTerm) := NumTerm.add (.mul (.add (.var m0) (.var m0)) spec.wTerm) dv
  have hB1Shape : ∀ d : Nat,
      SameArithShapeEnv [] (updateEnv NumTerm.var spec.dVar (.var d)) NumTerm.var
        (B1At (.var spec.dVar)) (B1At (.var d)) := fun d => by
    refine ⟨fun _ _ _ => by dsimp [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl, fun t => ?_⟩
    dsimp only [B1Body, bfvSubMJ, SameArithShapeEnv]
    let eL := updateEnv (updateEnv NumTerm.var spec.dVar (.var d)) (bfvDTap spec r) t
    let eR := updateEnv NumTerm.var (bfvDTap spec r) t
    have hL1 := sameArithShapeEnv_substNum_var spec.jVar j0
      (((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))).substNum spec.mVar (.var m0)) eL
    have hL2 := sameArithShapeEnv_substNum_var spec.mVar m0
      ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))) (updateEnv eL spec.jVar (eL j0))
    have hL3 := sameArithShapeEnv_substNum_var spec.dVar (bfvDTap spec r) (spec.sel r)
      (updateEnv (updateEnv eL spec.jVar (eL j0)) spec.mVar ((updateEnv eL spec.jVar (eL j0)) m0))
    have hR1 := sameArithShapeEnv_substNum_var spec.jVar j0
      (((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))).substNum spec.mVar (.var m0)) eR
    have hR2 := sameArithShapeEnv_substNum_var spec.mVar m0
      ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))) (updateEnv eR spec.jVar (eR j0))
    have hR3 := sameArithShapeEnv_substNum_var spec.dVar (bfvDTap spec r) (spec.sel r)
      (updateEnv (updateEnv eR spec.jVar (eR j0)) spec.mVar ((updateEnv eR spec.jVar (eR j0)) m0))
    have hEq : SameArithShapeEnv []
        (updateEnv (updateEnv (updateEnv eL spec.jVar (eL j0)) spec.mVar
          ((updateEnv eL spec.jVar (eL j0)) m0)) spec.dVar
          ((updateEnv (updateEnv eL spec.jVar (eL j0)) spec.mVar
            ((updateEnv eL spec.jVar (eL j0)) m0)) (bfvDTap spec r)))
        (updateEnv (updateEnv (updateEnv eR spec.jVar (eR j0)) spec.mVar
          ((updateEnv eR spec.jVar (eR j0)) m0)) spec.dVar
          ((updateEnv (updateEnv eR spec.jVar (eR j0)) spec.mVar
            ((updateEnv eR spec.jVar (eR j0)) m0)) (bfvDTap spec r)))
        (spec.sel r) (spec.sel r) :=
      sameArithShapeEnv_self [] (spec.sel r) _ _ fun y hy _ _ _ => by
        have htap_gt : spec.mVar < bfvDTap spec r ∧ spec.jVar < bfvDTap spec r ∧
            (spec.sel r).maxVar < bfvDTap spec r := by dsimp [bfvDTap]; omega
        by_cases hyd : y = spec.dVar
        · subst hyd
          have h1 : bfvDTap spec r ≠ spec.mVar := by omega
          have h2 : bfvDTap spec r ≠ spec.jVar := by omega
          dsimp only [eL, eR, updateEnv]; simp only [h1, h2, ↓reduceIte]
        · by_cases hym : y = spec.mVar
          · subst hym
            have h1 : m0 ≠ spec.jVar := by omega
            have h2 : m0 ≠ bfvDTap spec r := by omega
            have h3 : m0 ≠ spec.dVar := by omega
            dsimp only [eL, eR, updateEnv]; simp only [hyd, h1, h2, h3, ↓reduceIte]
          · by_cases hyj : y = spec.jVar
            · subst hyj
              have h1 : j0 ≠ bfvDTap spec r := by omega
              have h2 : j0 ≠ spec.dVar := by omega
              dsimp only [eL, eR, updateEnv]; simp only [hyd, hym, h1, h2, ↓reduceIte]
            · have hy_ne : y ≠ bfvDTap spec r := by omega
              dsimp only [eL, eR, updateEnv]; simp only [hyd, hym, hyj, hy_ne, ↓reduceIte]
    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _
        (sameArithShapeEnv_trans hL3 (sameArithShapeEnv_trans hL2 hL1)))
      (sameArithShapeEnv_trans hEq (sameArithShapeEnv_trans hR3 (sameArithShapeEnv_trans hR2 hR1)))
  have hshTap : ∀ d : Nat,
      SameArithShapeEnv [] (updateEnv NumTerm.var spec.dVar (.var d)) NumTerm.var
        (.and A1 (.and (B1At (.var spec.dVar)) (.mem (cIdxD (.var spec.dVar)) Y)))
        (.and (A1.substNum spec.dVar (.var d))
          (.and (B1At (.var d)) (.mem (cIdxD (.var d)) Y))) := fun d =>
    ⟨sameArithShapeEnv_to_substNum spec.dVar (.var d) A1,
      ⟨hB1Shape d,
       ⟨rfl, fun ρ L _ => by
         have hw := evalSub_upd_fresh spec.dVar (t := spec.wTerm) (by omega) (.var d) ρ L
         dsimp only [cIdxD, evalSub, NumTerm.evalLen] at hw ⊢
         rw [hw, updateEnv_ne _ _ (by omega : m0 ≠ spec.dVar), updateEnv_same]; rfl⟩⟩⟩
  dsimp only [bfvTapInnerMJ]
  refine .orL _ _ (v0AndL _ _ ?_) ?_
  · -- Branch 1: `∀ d < 2 * W, ¬ sel_r(d)` and `mjr = 0` -> dummy run `(2 * a, 1, 1)` + `¬ bfvTapMJ`!
    refine v0LetTerm (bfvTwoA spec) mjr fun effMr heff => ?_
    refine v0LetTerm .one effMr fun Tr hTr => ?_
    refine v0LetTerm .one Tr fun rmr hrmr => ?_
    have hDum : V0ExtProof [bfvBothRuns spec W_walk W_dfs, .lt .zero spec.aTerm, .lt .zero spec.wTerm]
        [dfsRunGoodForm spec W_walk W_dfs .zero (bfvTwoA spec) .one .one] :=
      v0AndL _ _ (v0_dfsRunGood_dummy spec W_walk W_dfs)
    refine v0CutW (dfsRunGoodForm spec W_walk W_dfs .zero (bfvTwoA spec) .one .one) hDum
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hRuns))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.head _))))))))))))) v0MemNil))) ?_
    let Ad : List SigmaB0Form := [.eq (.var mjr) .zero, .eq (.var effMr) (bfvTwoA spec),
      .eq (.var Tr) .one, .eq (.var rmr) .one]
    have hAd : ∀ γ ∈ Ad, γ.isArithAtom = true := fun γ hγ => by
      simp only [Ad, List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl | rfl | rfl <;> rfl
    refine v0CutW (dfsRunGoodForm spec W_walk W_dfs (.var mjr) (.var effMr) (.var Tr) (.var rmr))
      (v0ShapeEqCond Ad hAd _ _
        (sameArithShapeEnv_dfsRunGood spec W_walk W_dfs (fun _ _ _ _ _ => rfl)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.head _))))).symm)
          (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.tail _ (.tail _ (.head _)))))).symm))).1
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
          (v0MemCons (.tail _ (.tail _ (.head _)))
            (v0MemCons (.tail _ (.head _)) (v0MemCons (.head _) v0MemNil))))) ?_
    refine v0Cut1 (.le (.add (.var m0) (.var m0)) (.var effMr))
      (v0Arith2 (.lt (.var m0) spec.aTerm) (.eq (.var effMr) (bfvTwoA spec))
        (.le (.add (.var m0) (.var m0)) (.var effMr)) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hmLt))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by v0m)) ?_
    have hNoTap : V0ExtProof [.bAll spec.dVar (bfvTwoW spec) (.neg A1), .eq (.var rmr) .one]
        [.iff (.eq (.var rmr) (numConst 2)) (bfvTapMJ spec Y m0 j0 r)] := by
      refine v0IffR _ _
        (v0ArithBot2 (.eq (.var rmr) .one) (.eq (.var rmr) (numConst 2)) rfl rfl
          (fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2
            simp only [evalLen_numConst] at h2; omega)
          (by v0m) (by v0m)) ?_
      dsimp only [bfvTapMJ]
      refine v0BExElimBnd spec.dVar (bfvTwoW spec) _ rmr
        (fun d => .and (A1.substNum spec.dVar (.var d))
          (.and (B1At (.var d)) (.mem (cIdxD (.var d)) Y)))
        (fun d _ => hshTap d) fun d _ => ?_
      refine v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0WL (Γ := [.bAll spec.dVar (bfvTwoW spec) (.neg A1),
          .lt (.var d) (bfvTwoW spec), A1.substNum spec.dVar (.var d)]) ?_ (by v0m)
      exact v0BAllUse spec.dVar (bfvTwoW spec) (.var d) (.neg A1)
        (.neg (A1.substNum spec.dVar (.var d)))
        (sameArithShapeEnv_to_substNum spec.dVar (.var d) A1)
        (v0W (.ax (.lt (.var d) (bfvTwoW spec))) (by v0m) (by v0m))
        (.negL _ (v0W (.ax (A1.substNum spec.dVar (.var d))) (by v0m) (by v0m)))
    refine v0CutW (.iff (.eq (.var rmr) (numConst 2)) (bfvTapMJ spec Y m0 j0 r)) hNoTap
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil)) ?_
    exact v0WL (k mjr effMr Tr rmr (by omega) heff hTr hrmr)
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
          (v0MemCons (.tail _ (.head _))
            (v0MemCons (.tail _ (.tail _ (.head _)))
              (v0MemCons (.head _)
                fun _ hx => .tail _ (.tail _ (.tail _ (.tail _
                  (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 hx))))))))))))))
  · -- Branch 2: `∃ d < 2 * W`, least match `d` with `mjr = 2 * m0 * W + d`!
    refine v0BExElimBnd spec.dVar (bfvTwoW spec) _ mjr
      (fun d => .and (.and (A1.substNum spec.dVar (.var d)) (B1At (.var d)))
        (.eq (.var mjr) (cIdxD (.var d))))
      (fun d _ => ⟨⟨sameArithShapeEnv_to_substNum spec.dVar (.var d) A1, hB1Shape d⟩,
        fun ρ L _ => by
          have hw := evalSub_upd_fresh spec.dVar (t := spec.wTerm) (by omega) (.var d) ρ L
          show (updateEnv NumTerm.var spec.dVar (.var d) mjr).evalLen ρ L =
              ((updateEnv NumTerm.var spec.dVar (.var d) m0).evalLen ρ L +
               (updateEnv NumTerm.var spec.dVar (.var d) m0).evalLen ρ L) *
              evalSub (updateEnv NumTerm.var spec.dVar (.var d)) ρ L spec.wTerm +
              (updateEnv NumTerm.var spec.dVar (.var d) spec.dVar).evalLen ρ L ↔ _
          rw [hw, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩)
      fun d hd => ?_
    refine v0SwapL _ _ (v0AndL _ _ (v0AndL _ _ ?_))
    -- Context: `[A1(d), B1At(d), mjr = cIdxD(d), d < 2*W, tapDest, mjr < lenTerm, ...]`
    -- First prove `Y[mjr] ↔ bfvTapMJ spec Y m0 j0 r` from `A1(d), B1At(d), mjr = cIdxD(d), d < 2*W`!
    have hTapEqY : V0ExtProof [A1.substNum spec.dVar (.var d), B1At (.var d),
        .eq (.var mjr) (cIdxD (.var d)), .lt (.var d) (bfvTwoW spec)]
        [.iff (.mem (.var mjr) Y) (bfvTapMJ spec Y m0 j0 r)] := by
      have hSubB1 : ∀ (d₁ : Nat),
          SameArithShapeEnv [] (updateEnv NumTerm.var (bfvDTap spec r) (.var d₁)) NumTerm.var
            B1Body (.neg (A1.substNum spec.dVar (.var d₁))) := fun d₁ => by
        dsimp only [B1Body, A1, bfvSubMJ, SameArithShapeEnv]
        let eL := updateEnv NumTerm.var (bfvDTap spec r) (.var d₁)
        have hL1 := sameArithShapeEnv_substNum_var spec.jVar j0
          (((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))).substNum spec.mVar (.var m0)) eL
        have hL2 := sameArithShapeEnv_substNum_var spec.mVar m0
          ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))) (updateEnv eL spec.jVar (eL j0))
        have hL3 := sameArithShapeEnv_substNum_var spec.dVar (bfvDTap spec r) (spec.sel r)
          (updateEnv (updateEnv eL spec.jVar (eL j0)) spec.mVar ((updateEnv eL spec.jVar (eL j0)) m0))
        have hR1 := sameArithShapeEnv_substNum_var spec.dVar d₁
          (((spec.sel r).substNum spec.mVar (.var m0)).substNum spec.jVar (.var j0)) NumTerm.var
        have hR2 := sameArithShapeEnv_substNum_var spec.jVar j0
          ((spec.sel r).substNum spec.mVar (.var m0)) (updateEnv NumTerm.var spec.dVar (.var d₁))
        have hR3 := sameArithShapeEnv_substNum_var spec.mVar m0 (spec.sel r)
          (updateEnv (updateEnv NumTerm.var spec.dVar (.var d₁)) spec.jVar
            ((updateEnv NumTerm.var spec.dVar (.var d₁)) j0))
        have hEq : SameArithShapeEnv []
            (updateEnv (updateEnv (updateEnv eL spec.jVar (eL j0)) spec.mVar
              ((updateEnv eL spec.jVar (eL j0)) m0)) spec.dVar
              ((updateEnv (updateEnv eL spec.jVar (eL j0)) spec.mVar
                ((updateEnv eL spec.jVar (eL j0)) m0)) (bfvDTap spec r)))
            (updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar (.var d₁)) spec.jVar
              ((updateEnv NumTerm.var spec.dVar (.var d₁)) j0)) spec.mVar
              ((updateEnv (updateEnv NumTerm.var spec.dVar (.var d₁)) spec.jVar
                ((updateEnv NumTerm.var spec.dVar (.var d₁)) j0)) m0))
            (spec.sel r) (spec.sel r) :=
          sameArithShapeEnv_self [] (spec.sel r) _ _ fun y hy _ _ _ => by
            have htap_gt : spec.mVar < bfvDTap spec r ∧ spec.jVar < bfvDTap spec r ∧
                (spec.sel r).maxVar < bfvDTap spec r := by dsimp [bfvDTap]; omega
            by_cases hyd : y = spec.dVar
            · subst hyd
              have h1 : bfvDTap spec r ≠ spec.mVar := by omega
              have h2 : bfvDTap spec r ≠ spec.jVar := by omega
              have h3 : spec.dVar ≠ spec.mVar := spec.vars_distinct.2.1.symm
              have h4 : spec.dVar ≠ spec.jVar := spec.vars_distinct.2.2.symm
              dsimp only [eL, updateEnv]; simp only [h1, h2, h3, h4, ↓reduceIte]
            · by_cases hym : y = spec.mVar
              · subst hym
                have h1 : m0 ≠ spec.jVar := by omega
                have h2 : m0 ≠ bfvDTap spec r := by omega
                have h3 : m0 ≠ spec.dVar := by omega
                dsimp only [eL, updateEnv]; simp only [hyd, h1, h2, h3, ↓reduceIte]
              · by_cases hyj : y = spec.jVar
                · subst hyj
                  have h1 : j0 ≠ bfvDTap spec r := by omega
                  have h2 : j0 ≠ spec.dVar := by omega
                  dsimp only [eL, updateEnv]; simp only [hyd, hym, h1, h2, ↓reduceIte]
                · have hy_ne : y ≠ bfvDTap spec r := by omega
                  dsimp only [eL, updateEnv]; simp only [hyd, hym, hyj, hy_ne, ↓reduceIte]
        exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _
            (sameArithShapeEnv_trans hL3 (sameArithShapeEnv_trans hL2 hL1)))
          (sameArithShapeEnv_trans hEq (sameArithShapeEnv_trans hR3 (sameArithShapeEnv_trans hR2 hR1)))
      refine v0IffR (.mem (.var mjr) Y) (bfvTapMJ spec Y m0 j0 r) ?_ ?_
      · -- Forward: `Y[mjr] → bfvTapMJ` using witness `d`!
        dsimp only [bfvTapMJ]
        let Aeq2 : List SigmaB0Form := [.eq (.var mjr) (cIdxD (.var d))]
        have hAeq2 : ∀ γ ∈ Aeq2, γ.isArithAtom = true := fun γ hγ => by
          rcases List.mem_singleton.mp hγ with rfl; rfl
        refine v0CutW (.mem (cIdxD (.var d)) Y)
          (v0ShapeEqCond Aeq2 hAeq2 (.mem (.var mjr) Y) (.mem (cIdxD (.var d)) Y)
            ⟨rfl, fun _ _ hsat => of_decide_eq_true (hsat _ (.head _))⟩).1 (by v0m) ?_
        exact v0BExWit spec.dVar (bfvTwoW spec) (.var d) _ _ (hshTap d)
          (v0W (.ax (.lt (.var d) (bfvTwoW spec))) (by v0m) (by v0m))
          (.andR _ _ (v0W (.ax (A1.substNum spec.dVar (.var d))) (by v0m) (by v0m))
            (.andR _ _ (v0W (.ax (B1At (.var d))) (by v0m) (by v0m))
              (v0W (.ax (.mem (cIdxD (.var d)) Y)) (by v0m) (by v0m))))
      · -- Backward: `bfvTapMJ → Y[mjr]` via uniqueness of least match `d₁ = d`!
        dsimp only [bfvTapMJ]
        refine v0BExElimBnd spec.dVar (bfvTwoW spec) _ d
          (fun d₁ => .and (A1.substNum spec.dVar (.var d₁))
            (.and (B1At (.var d₁)) (.mem (cIdxD (.var d₁)) Y)))
          (fun d₁ _ => hshTap d₁) fun d₁ _ => ?_
        refine v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
        refine v0ArithOr (.lt (.var d₁) (.var d)) (.le (.var d) (.var d₁)) rfl rfl
          (fun ρ _ => by
            simp only [satArithAtom, NumTerm.evalLen]
            exact (Nat.lt_or_ge (ρ d₁) (ρ d)).imp decide_eq_true decide_eq_true) ?_ ?_
        · -- `d₁ < d`: contradicts `B1At(d)` and `A1(d₁)`
          refine v0WL (Γ := [B1At (.var d), .lt (.var d₁) (.var d),
              A1.substNum spec.dVar (.var d₁)]) ?_ (by v0m)
          exact v0BAllUse (bfvDTap spec r) (.var d) (.var d₁) _ _ (hSubB1 d₁)
            (v0W (.ax (.lt (.var d₁) (.var d))) (by v0m) (by v0m))
            (.negL _ (v0W (.ax (A1.substNum spec.dVar (.var d₁))) (by v0m) (by v0m)))
        · refine v0ArithOr (.lt (.var d) (.var d₁)) (.le (.var d₁) (.var d)) rfl rfl
            (fun ρ _ => by
              simp only [satArithAtom, NumTerm.evalLen]
              exact (Nat.lt_or_ge (ρ d) (ρ d₁)).imp decide_eq_true decide_eq_true) ?_ ?_
          · -- `d < d₁`: contradicts `B1At(d₁)` and `A1(d)`
            refine v0WL (Γ := [B1At (.var d₁), .lt (.var d) (.var d₁),
                A1.substNum spec.dVar (.var d)]) ?_ (by v0m)
            exact v0BAllUse (bfvDTap spec r) (.var d₁) (.var d) _ _ (hSubB1 d)
              (v0W (.ax (.lt (.var d) (.var d₁))) (by v0m) (by v0m))
              (.negL _ (v0W (.ax (A1.substNum spec.dVar (.var d))) (by v0m) (by v0m)))
          · -- `d ≤ d₁ ∧ d₁ ≤ d` -> `d₁ = d`, and `mjr = cIdxD(d)` -> `Y[cIdxD(d₁)] → Y[mjr]`!
            refine v0Cut1 (.eq (.var d₁) (.var d))
              (v0Arith2 (.le (.var d) (.var d₁)) (.le (.var d₁) (.var d))
                (.eq (.var d₁) (.var d)) rfl rfl rfl
                (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                (by v0m) (by v0m) (by v0m)) ?_
            let Aeq3 : List SigmaB0Form := [.eq (.var d₁) (.var d), .eq (.var mjr) (cIdxD (.var d))]
            have hAeq3 : ∀ γ ∈ Aeq3, γ.isArithAtom = true := fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | h'
              · rfl
              · rcases List.mem_singleton.mp h' with rfl; rfl
            exact v0WL (v0ShapeEqCond Aeq3 hAeq3 (.mem (cIdxD (.var d₁)) Y) (.mem (.var mjr) Y)
              ⟨rfl, fun ρ L hsat => by
                have h1 : ρ d₁ = ρ d := of_decide_eq_true (hsat _ (.head _))
                have h2 : ρ mjr = (cIdxD (.var d)).evalLen ρ L :=
                  of_decide_eq_true (hsat _ (.tail _ (.head _)))
                dsimp only [cIdxD, evalSub, NumTerm.evalLen] at h2 ⊢
                rw [h1, ← h2]⟩).1 (by v0m)
    refine v0CutW (.iff (.mem (.var mjr) Y) (bfvTapMJ spec Y m0 j0 r)) hTapEqY
      (v0MemCons (.head _) (v0MemCons (.tail _ (.head _))
        (v0MemCons (.tail _ (.tail _ (.head _)))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil)))) ?_
    -- Now extract child run from `bfvRunGoodPref ... (bfvTwoA spec)` + chain `iff`!
    have useChildY : ∀ (mC jC : NumTerm) (ΓC : List SigmaB0Form),
        (.lt .zero mC ∈ ΓC) → (.lt mC (bfvTwoA spec) ∈ ΓC) →
        (.lt jC spec.wTerm ∈ ΓC) → (.le (bfvTwoA spec) (.add mC (bfvTwoA spec)) ∈ ΓC) →
        (.le (.add (.var m0) (.var m0)) mC ∈ ΓC) →
        (.eq (.var mjr) (.add (.mul mC spec.wTerm) jC) ∈ ΓC) →
        (bfvBothRuns spec W_walk W_dfs ∈ ΓC) →
        (bfvDefY spec W_walk W_dfs Y xDef ∈ ΓC) →
        (bfvRunGoodPref spec W_walk W_dfs (bfvTwoA spec) ∈ ΓC) →
        (.lt .zero spec.aTerm ∈ ΓC) →
        (.lt (.var mjr) (walkM spec) ∈ ΓC) →
        (bfvTapDestForm spec mj0 (numConst r.val) (.var mjr) ∈ ΓC) →
        (.iff (.mem (.var mjr) Y) (bfvTapMJ spec Y m0 j0 r) ∈ ΓC) →
        (∀ {φ}, φ ∈ Γ → φ ∈ ΓC) →
        V0ExtProof ΓC Δ := fun mC jC ΓC h1 h2 h3 h4 h5 h6 hR hD hPr hA hMj hTap hTY hG => by
      refine v0LetTerm mC (max mjr d) fun effMr heff => ?_
      refine v0CutW (bfvRunGoodAt spec W_walk W_dfs mC jC)
        (v0_bfvRunGoodPref_use spec W_walk W_dfs (bfvTwoA spec) mC jC)
        (v0MemCons (.tail _ hPr) (v0MemCons (.tail _ h1) (v0MemCons (.tail _ h2)
          (v0MemCons (.tail _ h3) (v0MemCons (.tail _ h4) v0MemNil))))) ?_
      refine v0_bfvRunGoodAt_elim spec W_walk W_dfs mC jC effMr fun Tr rmr _ hTr hTrm => ?_
      let Ac : List SigmaB0Form := [.eq (.var mjr) (.add (.mul mC spec.wTerm) jC), .eq (.var effMr) mC]
      have hAc : ∀ γ ∈ Ac, γ.isArithAtom = true := fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h'
        · rfl
        · rcases List.mem_singleton.mp h' with rfl; rfl
      refine v0CutW (dfsRunGoodForm spec W_walk W_dfs (.var mjr) (.var effMr) (.var Tr) (.var rmr))
        (v0ShapeEqCond Ac hAc _ _
          (sameArithShapeEnv_dfsRunGood spec W_walk W_dfs (fun _ _ _ _ _ => rfl)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.head _))).symm)
            (fun _ _ hsat => (of_decide_eq_true (hsat _ (.tail _ (.head _)))).symm)
            (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ h6))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
            (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil))) ?_
      refine v0Cut1 (.le (.add (.var m0) (.var m0)) (.var effMr))
        (v0Arith2 (.eq (.var effMr) mC) (.le (.add (.var m0) (.var m0)) mC)
          (.le (.add (.var m0) (.var m0)) (.var effMr)) rfl rfl rfl
          (fun _ _ ha hb => by dsimp only [satArithAtomP, NumTerm.evalLen] at ha hb ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h5))))) (by v0m)) ?_
      refine v0CutW (.iff (.eq (.var rmr) (numConst 2)) (dfsOutBit spec W_walk W_dfs (.var mjr)))
        (v0_dfsOutBit_iff_rm2 spec W_walk W_dfs (.var mjr) (.var effMr) (.var Tr) (.var rmr))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hR))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hA))))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hMj))))))
              (v0MemCons (.tail _ (.tail _ (.head _)))
                (v0MemCons (.tail _ (.head _)) v0MemNil))))) ?_
      refine v0CutW (.iff (.mem (.var mjr) Y) (dfsOutBit spec W_walk W_dfs (.var mjr)))
        (v0_bfvDefY_at spec W_walk W_dfs Y xDef hxDef (.var mjr))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hD)))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hMj)))))))
            v0MemNil)) ?_
      refine v0Cut1 (.iff (.eq (.var rmr) (numConst 2)) (bfvTapMJ spec Y m0 j0 r))
        (v0W (buildV0ExtTT
          (v0EnvOf [.eq (.var rmr) (numConst 2), dfsOutBit spec W_walk W_dfs (.var mjr),
            .mem (.var mjr) Y, bfvTapMJ spec Y m0 j0 r]) 4
          [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 1), .iff (.atom 2) (.atom 3)]
          [.iff (.atom 0) (.atom 3)] rfl)
          (v0MemCons (.tail _ (.head _)) (v0MemCons (.head _)
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ hTY)))))))) v0MemNil)))
          (v0MemCons (.head _) v0MemNil)) ?_
      have l9 : ∀ {x a0 a1 a2 a3 a4 a5 a6 a7 a8 : SigmaB0Form} {l : List SigmaB0Form},
          x ∈ l → x ∈ a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: l :=
        fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))))
      exact v0WL (k mjr effMr Tr rmr (by omega) (by omega) hTr hTrm)
        (v0MemCons (l9 hMj) (v0MemCons (l9 hTap)
          (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
              (v0MemCons (.head _) fun _ hx => l9 (hG hx))))))
    have lift15 : ∀ {x a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 : SigmaB0Form}
        {l : List SigmaB0Form}, x ∈ l →
        x ∈ a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 ::
            b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: l :=
      fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift9 h))))))
    refine v0ArithOr (.lt (.var d) spec.wTerm) (.le spec.wTerm (.var d)) rfl rfl
      (fun ρ L => by
        simp only [satArithAtom]
        exact (Nat.lt_or_ge (ρ d) (spec.wTerm.evalLen ρ L)).imp decide_eq_true decide_eq_true) ?_ ?_
    · -- Subcase `d < W`: child `(2 * m0, d)`
      let mC := NumTerm.add (.var m0) (.var m0)
      refine v0Cut1 (.lt .zero mC)
        (v0Arith1 (.lt .zero (.var m0)) (.lt .zero mC) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, mC, NumTerm.evalLen] at h1 ⊢; omega)
          (lift15 hmPos) (by v0m)) ?_
      refine v0Cut1 (.lt mC (bfvTwoA spec))
        (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt mC (bfvTwoA spec)) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, mC, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
          (.tail _ (lift15 hmLt)) (by v0m)) ?_
      refine v0Cut1 (.le (bfvTwoA spec) (.add mC (bfvTwoA spec)))
        (v0WL (v0ArithTrue (.le (bfvTwoA spec) (.add mC (bfvTwoA spec))) rfl fun _ _ => by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)) v0MemNil) ?_
      refine v0Cut1 (.le mC mC)
        (v0WL (v0ArithTrue (.le mC mC) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      exact useChildY mC (.var d) _
        (.tail _ (.tail _ (.tail _ (.head _))))
        (.tail _ (.tail _ (.head _)))
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (.tail _ (.head _)) (.head _)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (lift15 hRuns)))))
        (.tail _ (.tail _ (.tail _ (.tail _ (lift15 hDef)))))
        (.tail _ (.tail _ (.tail _ (.tail _ (lift15 hPref)))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.head _)))))))))))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.head _))))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.head _)))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        fun hx => .tail _ (.tail _ (.tail _ (.tail _ (lift15 hx))))
    · -- Subcase `W ≤ d`: `d = W + j2`, child `(2 * m0 + 1, j2)`
      refine v0_sub_exists spec.wTerm (.var d) (max mjr d) (.head _) fun j2 _ => ?_
      let mC := NumTerm.add (.add (.var m0) (.var m0)) .one
      refine v0Cut1 (.lt .zero mC)
        (v0WL (v0ArithTrue (.lt .zero mC) rfl fun _ _ => by
          dsimp only [satArithAtom, mC, NumTerm.evalLen]; exact decide_eq_true (by omega)) v0MemNil) ?_
      refine v0Cut1 (.lt mC (bfvTwoA spec))
        (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt mC (bfvTwoA spec)) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, mC, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
          (.tail _ (.tail _ (.tail _ (lift15 hmLt)))) (by v0m)) ?_
      refine v0Cut1 (.lt (.var j2) spec.wTerm)
        (v0Arith2 (.lt (.var d) (bfvTwoW spec)) (.eq (.var d) (.add spec.wTerm (.var j2)))
          (.lt (.var j2) spec.wTerm) rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, bfvTwoW, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
          (.tail _ (.tail _ (.tail _ (.head _)))) (by v0m)) ?_
      refine v0Cut1 (.le (bfvTwoA spec) (.add mC (bfvTwoA spec)))
        (v0WL (v0ArithTrue (.le (bfvTwoA spec) (.add mC (bfvTwoA spec))) rfl fun _ _ => by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)) v0MemNil) ?_
      refine v0Cut1 (.le (.add (.var m0) (.var m0)) mC)
        (v0WL (v0ArithTrue (.le (.add (.var m0) (.var m0)) mC) rfl fun _ _ => by
          dsimp only [satArithAtom, mC, NumTerm.evalLen]; exact decide_eq_true (by omega)) v0MemNil) ?_
      refine v0Cut1 (.eq (.var mjr) (.add (.mul mC spec.wTerm) (.var j2)))
        (v0Arith2 (.eq (.var mjr) (cIdxD (.var d)))
          (.eq (.var d) (.add spec.wTerm (.var j2)))
          (.eq (.var mjr) (.add (.mul mC spec.wTerm) (.var j2))) rfl rfl rfl
          (fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, cIdxD, mC, NumTerm.evalLen] at h1 h2 ⊢
            rw [h1, h2]; simp only [Nat.add_mul, Nat.one_mul]; omega)
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.head _))))))))))))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by v0m)) ?_
      exact useChildY mC (.var j2) _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (.tail _ (.tail _ (.tail _ (.head _))))
        (.tail _ (.tail _ (.head _)))
        (.tail _ (.head _)) (.head _)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift15 hRuns)))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift15 hDef)))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift15 hPref)))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        fun hx => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift15 hx))))))))

private theorem bfvNodeMJ_shape' (spec : BFVSpec) (U m j : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j))
      NumTerm.var (bfvNodeForm spec U) (bfvNodeMJ spec U m j) := by
  have hbp := bfvBMax_props spec
  have hmj := spec.vars_distinct.1; have hmd := spec.vars_distinct.2.1; have hjd := spec.vars_distinct.2.2
  have hwF := spec.wTerm_fresh
  have hm_ne_jVar : m ≠ spec.jVar := by omega
  have hm_ne_dVar : m ≠ spec.dVar := by omega
  have hj_ne_dVar : j ≠ spec.dVar := by omega
  let sMJ := updateEnv (updateEnv NumTerm.var spec.mVar (.var m)) spec.jVar (.var j)
  have hw_eq : ∀ ρ L, evalSub sMJ ρ L spec.wTerm = spec.wTerm.evalLen ρ L := fun ρ L =>
    evalSub_congr_maxVar sMJ NumTerm.var ρ L spec.wTerm fun y hy => by
      dsimp only [sMJ]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  have hsMJ_m : sMJ spec.mVar = .var m := by dsimp only [sMJ]; rw [updateEnv_ne _ _ hmj, updateEnv_same]
  have htap : ∀ r : Fin 7, SameArithShapeEnv [] sMJ NumTerm.var
      (bfvTapForm spec U r) (bfvTapMJ spec U m j r) := fun r => by
    have hd'_le := bfvDTap_le_bMax spec r
    have hm_ne_d' : m ≠ bfvDTap spec r := by omega
    have hj_ne_d' : j ≠ bfvDTap spec r := by omega
    refine ⟨fun ρ L _ => by
        have hw := hw_eq ρ L
        dsimp only [bfvTwoW, evalSub, NumTerm.evalLen] at hw ⊢; rw [hw],
      fun sd => ?_⟩
    have hswapD : updateEnv sMJ spec.dVar sd =
        updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar sd) spec.mVar (.var m)) spec.jVar (.var j) := by
      funext y; dsimp only [sMJ]
      by_cases hyd : y = spec.dVar
      · subst hyd; simp [updateEnv, Ne.symm hjd, Ne.symm hmd]
      · by_cases hyj : y = spec.jVar
        · subst hyj; simp [updateEnv, hyd]
        · by_cases hym : y = spec.mVar
          · subst hym; simp [updateEnv, hyd, hyj]
          · simp [updateEnv, hyd, hyj, hym]
    refine ⟨?_, ?_, rfl, fun ρ L _ => ?_⟩
    · rw [hswapD]
      exact sameArithShapeEnv_substNum2_env hmj hm_ne_jVar (spec.sel r)
        (updateEnv NumTerm.var spec.dVar sd)
        (by simp [updateEnv, hm_ne_dVar]) (by simp [updateEnv, hj_ne_dVar])
    · refine ⟨fun _ _ _ => by simp [evalSub, updateEnv], fun sd' => ?_⟩
      have hmv_d' : spec.mVar ≠ bfvDTap spec r := by dsimp only [bfvDTap]; omega
      have hjv_d' : spec.jVar ≠ bfvDTap spec r := by dsimp only [bfvDTap]; omega
      have hswapD' : updateEnv (updateEnv sMJ spec.dVar sd) (bfvDTap spec r) sd' =
          updateEnv (updateEnv (updateEnv (updateEnv NumTerm.var spec.dVar sd) (bfvDTap spec r) sd')
            spec.mVar (.var m)) spec.jVar (.var j) := by
        funext y; dsimp only [sMJ]
        by_cases hyd' : y = bfvDTap spec r
        · subst hyd'; simp [updateEnv, Ne.symm hjv_d', Ne.symm hmv_d']
        · by_cases hyd : y = spec.dVar
          · subst hyd; simp [updateEnv, hyd', Ne.symm hjd, Ne.symm hmd]
          · by_cases hyj : y = spec.jVar
            · subst hyj; simp [updateEnv, hyd', hyd]
            · by_cases hym : y = spec.mVar
              · subst hym; simp [updateEnv, hyd', hyd, hyj]
              · simp [updateEnv, hyd', hyd, hyj, hym]
      change SameArithShapeEnv []
        (updateEnv (updateEnv sMJ spec.dVar sd) (bfvDTap spec r) sd')
        (updateEnv (updateEnv NumTerm.var spec.dVar sd) (bfvDTap spec r) sd')
        ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r)))
        (bfvSubMJ spec m j ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r))))
      rw [hswapD']
      exact sameArithShapeEnv_substNum2_env hmj hm_ne_jVar
        ((spec.sel r).substNum spec.dVar (.var (bfvDTap spec r)))
        (updateEnv (updateEnv NumTerm.var spec.dVar sd) (bfvDTap spec r) sd')
        (by simp [updateEnv, hm_ne_d', hm_ne_dVar])
        (by simp [updateEnv, hj_ne_d', hj_ne_dVar])
    · have hw_d := evalSub_congr_maxVar (updateEnv sMJ spec.dVar sd) NumTerm.var ρ L spec.wTerm fun y hy => by
        dsimp only [sMJ]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      have hw_r := evalSub_upd_fresh spec.dVar (t := spec.wTerm) (by omega) sd ρ L
      have hm_d : updateEnv sMJ spec.dVar sd spec.mVar = .var m := by
        rw [updateEnv_ne _ _ hmd]; exact hsMJ_m
      have hm_r : updateEnv NumTerm.var spec.dVar sd m = .var m := updateEnv_ne _ _ hm_ne_dVar
      dsimp only [evalSub, NumTerm.evalLen] at hw_d hw_r ⊢
      rw [hm_d, hm_r, hw_d, hw_r]; simp [updateEnv]
  dsimp only [bfvNodeForm, bfvNodeMJ, bfvGateForm]
  exact sameArithShapeEnv_propSchema [] sMJ NumTerm.var _ _ (fun k =>
    match k with
    | 0 => sameArithShapeEnv_substNum2_env hmj hm_ne_jVar spec.g0 NumTerm.var rfl rfl
    | 1 => sameArithShapeEnv_substNum2_env hmj hm_ne_jVar spec.g1 NumTerm.var rfl rfl
    | 2 => sameArithShapeEnv_substNum2_env hmj hm_ne_jVar spec.g2 NumTerm.var rfl rfl
    | 3 => htap 0 | 4 => htap 1 | 5 => htap 2 | 6 => htap 3
    | 7 => htap 4 | 8 => htap 5 | 9 => htap 6
    | _ + 10 => by
        dsimp only [v0EnvOf, List.getD, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]
        rfl) bfvGateSchema

/-- Derives `bfvForm spec Y` in `V⁰` from `bfvBothRuns spec W_walk W_dfs` and `bfvDefY`. -/
def v0_bfvForm_of_bothRuns (spec : BFVSpec) (W_walk W_dfs Y xDef : Nat) (hxDef : bfvBMax spec < xDef) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs, bfvDefY spec W_walk W_dfs Y xDef]
      [bfvForm spec Y] := by
  have hbp := bfvBMax_props spec
  have haF := spec.aTerm_fresh; have hwF := spec.wTerm_fresh
  refine v0CutW (bfvRunGoodPref spec W_walk W_dfs (bfvTwoA spec))
    (v0_all_nodes_dfsRunGood spec W_walk W_dfs) (by v0m) ?_
  -- Introduce `∀ m < 2 * a, ∀ j < W, bfvClauseMJ spec Y m j`
  let clause := SigmaB0Form.and
    (.imp (.le spec.aTerm (.var spec.mVar)) (.iff (.mem (bfvCellIdx spec spec.mVar spec.jVar) Y) spec.leaf))
    (.imp (.and (.lt .zero (.var spec.mVar)) (.lt (.var spec.mVar) spec.aTerm))
      (.iff (.mem (bfvCellIdx spec spec.mVar spec.jVar) Y) (bfvNodeForm spec Y)))
  dsimp only [bfvForm]
  refine v0BAllIntroBnd spec.mVar (bfvTwoA spec) _ (max (bfvBMax spec) xDef)
    (fun m0 => .bAll spec.jVar spec.wTerm (clause.substNum spec.mVar (.var m0)))
    (fun m0 _ => ⟨fun ρ L _ => evalSub_upd_fresh spec.mVar (t := spec.wTerm) (by omega) (.var m0) ρ L,
      fun sj => by
        rw [updateEnv_swap_term spec.vars_distinct.1]
        exact sameArithShapeEnv_substNum_env spec.mVar m0 clause (updateEnv NumTerm.var spec.jVar sj)
          (updateEnv_ne _ _ (by omega))⟩)
    fun m0 hm0 => ?_
  refine v0BAllIntroBnd spec.jVar spec.wTerm _ m0
    (fun j0 => bfvClauseMJ spec Y m0 j0)
    (fun j0 hj0 => by
      have hm_ne_jVar : m0 ≠ spec.jVar := by omega
      have h1 : SameArithShapeEnv []
          (updateEnv (updateEnv NumTerm.var spec.jVar (.var j0)) spec.mVar (.var m0))
          (updateEnv NumTerm.var spec.jVar (.var j0))
          clause (clause.substNum spec.mVar (.var m0)) :=
        sameArithShapeEnv_substNum_env spec.mVar m0 clause (updateEnv NumTerm.var spec.jVar (.var j0))
          (by simp [updateEnv, hm_ne_jVar])
      rw [updateEnv_swap_term (Ne.symm spec.vars_distinct.1)] at h1
      let sMJ := updateEnv (updateEnv NumTerm.var spec.mVar (.var m0)) spec.jVar (.var j0)
      have ha_eq : ∀ ρ L, evalSub sMJ ρ L spec.aTerm = spec.aTerm.evalLen ρ L := fun ρ L =>
        evalSub_congr_maxVar sMJ NumTerm.var ρ L spec.aTerm fun y hy => by
          dsimp only [sMJ]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      have hw_eq : ∀ ρ L, evalSub sMJ ρ L spec.wTerm = spec.wTerm.evalLen ρ L := fun ρ L =>
        evalSub_congr_maxVar sMJ NumTerm.var ρ L spec.wTerm fun y hy => by
          dsimp only [sMJ]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      have hsMJ_m : sMJ spec.mVar = .var m0 := by
        dsimp only [sMJ]; rw [updateEnv_ne _ _ spec.vars_distinct.1, updateEnv_same]
      have hsMJ_j : sMJ spec.jVar = .var j0 := updateEnv_same _ _ _
      have hmem : SameArithShapeEnv [] sMJ NumTerm.var
          (.mem (bfvCellIdx spec spec.mVar spec.jVar) Y) (.mem (bfvCellIdx spec m0 j0) Y) :=
        ⟨rfl, fun ρ L _ => by
          have hw := hw_eq ρ L
          dsimp only [bfvCellIdx, evalSub, NumTerm.evalLen] at hw ⊢
          rw [hsMJ_m, hsMJ_j, hw]; rfl⟩
      have hleaf : SameArithShapeEnv [] sMJ NumTerm.var spec.leaf (bfvSubMJ spec m0 j0 spec.leaf) :=
        sameArithShapeEnv_substNum2_env spec.vars_distinct.1 hm_ne_jVar spec.leaf NumTerm.var rfl rfl
      have hnode := bfvNodeMJ_shape' spec Y m0 j0 (by omega) (by omega)
      have h2 : SameArithShapeEnv [] sMJ NumTerm.var clause (bfvClauseMJ spec Y m0 j0) :=
        ⟨⟨fun ρ L _ => by
            have ha := ha_eq ρ L
            dsimp only [evalSub, NumTerm.evalLen] at ha ⊢; rw [hsMJ_m, ha]; rfl,
          ⟨⟨hmem, hleaf⟩, ⟨hleaf, hmem⟩⟩⟩,
         ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [hsMJ_m]; rfl,
           fun ρ L _ => by
             have ha := ha_eq ρ L
             dsimp only [evalSub, NumTerm.evalLen] at ha ⊢; rw [hsMJ_m, ha]; rfl⟩,
          ⟨⟨hmem, hnode⟩, ⟨hnode, hmem⟩⟩⟩⟩
      exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1) h2)
    fun j0 hj0 => ?_
  -- Goal: `bfvClauseMJ spec Y m0 j0` under `[j0 < W, m0 < 2*a, bfvRunGoodPref, bfvBothRuns, bfvDefY]`
  let mj0 := bfvCellIdx spec m0 j0
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt (.var m0) (bfvTwoA spec)) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt mj0 (walkM spec)) (v0_pair_lt (.var m0) (.var j0) (bfvTwoA spec) spec.wTerm)
    (by v0m) ?_
  refine v0CutW (.iff (.mem mj0 Y) (dfsOutBit spec W_walk W_dfs mj0))
    (v0_bfvDefY_at spec W_walk W_dfs Y xDef hxDef mj0) (by v0m) ?_
  refine .andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ (v0AndL _ _ ?_))
  · -- Clause 1: Leaf (`a ≤ m0`) -> `Y[mj0] ↔ bfvSubMJ spec m0 j0 spec.leaf`!
    refine v0Cut1 (.lt .one (.add (dfsS spec) .one))
      (v0Arith1 (.lt .zero spec.aTerm) (.lt .one (.add (dfsS spec) .one)) rfl rfl
        (fun ρ L h1 => by
          dsimp only [satArithAtomP, dfsS, dfsCube, NumTerm.evalLen] at h1 ⊢
          simp only [evalLen_numConst]
          have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
        (by v0m) (by v0m)) ?_
    refine v0LEM (bfvSubMJ spec m0 j0 spec.leaf) ?_ ?_
    · have hLT : V0ExtProof [bfvBothRuns spec W_walk W_dfs, .lt .zero spec.aTerm,
          .le spec.aTerm (.var m0), .lt (.var m0) (bfvTwoA spec), .lt (.var j0) spec.wTerm,
          bfvSubMJ spec m0 j0 spec.leaf]
          [dfsRunGoodForm spec W_walk W_dfs mj0 (.var m0) .one (numConst 2)] :=
        v0AndL _ _ (v0_dfsRunGood_leaf_true spec W_walk W_dfs m0 j0 (by omega) (by omega))
      refine v0CutW _ hLT (by v0m) ?_
      refine v0CutW (.iff (.eq (numConst 2) (numConst 2)) (dfsOutBit spec W_walk W_dfs mj0))
        (v0_dfsOutBit_iff_rm2 spec W_walk W_dfs mj0 (.var m0) .one (numConst 2)) (by v0m) ?_
      refine v0Cut1 (.eq (numConst 2) (numConst 2))
        (v0WL (v0ArithTrue (.eq (numConst 2) (numConst 2)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      exact v0W (buildV0ExtTT
        (v0EnvOf [.mem mj0 Y, dfsOutBit spec W_walk W_dfs mj0,
          .eq (numConst 2) (numConst 2), bfvSubMJ spec m0 j0 spec.leaf]) 4
        [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 1), .atom 2, .atom 3]
        [.iff (.atom 0) (.atom 3)] rfl)
        (by v0m) (by v0m)
    · have hLF : V0ExtProof [bfvBothRuns spec W_walk W_dfs, .lt .zero spec.aTerm,
          .le spec.aTerm (.var m0), .lt (.var m0) (bfvTwoA spec), .lt (.var j0) spec.wTerm,
          .neg (bfvSubMJ spec m0 j0 spec.leaf)]
          [dfsRunGoodForm spec W_walk W_dfs mj0 (.var m0) .one .one] :=
        v0AndL _ _ (v0_dfsRunGood_leaf_false spec W_walk W_dfs m0 j0 (by omega) (by omega))
      refine v0CutW _ hLF (by v0m) ?_
      refine v0CutW (.iff (.eq .one (numConst 2)) (dfsOutBit spec W_walk W_dfs mj0))
        (v0_dfsOutBit_iff_rm2 spec W_walk W_dfs mj0 (.var m0) .one .one) (by v0m) ?_
      refine v0Cut1 (.neg (.eq .one (numConst 2)))
        (.negR _ (v0ArithBot2 (.eq .one (numConst 2)) (.eq .one (numConst 2)) rfl rfl
          (fun _ _ h1 _ => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1
            simp only [evalLen_numConst] at h1; omega)
          (by v0m) (by v0m))) ?_
      exact v0W (buildV0ExtTT
        (v0EnvOf [.mem mj0 Y, dfsOutBit spec W_walk W_dfs mj0,
          .eq .one (numConst 2), bfvSubMJ spec m0 j0 spec.leaf]) 4
        [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 1), .neg (.atom 2), .neg (.atom 3)]
        [.iff (.atom 0) (.atom 3)] rfl)
        (by v0m) (by v0m)
  · -- Clause 2: Internal (`0 < m0 < a`) -> `Y[mj0] ↔ bfvNodeMJ spec Y m0 j0`!
    -- Context: `[0 < m0, m0 < a, Y[mj0]↔outBit, mj0 < walkM, 0 < a, j0 < W, m0 < 2a, pref, bothRuns, defY]`
    have l5 : ∀ {x a1 a2 a3 a4 a5 : SigmaB0Form} {l : List SigmaB0Form},
        x ∈ l → x ∈ a1 :: a2 :: a3 :: a4 :: a5 :: l :=
      fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
    let Γ2 : List SigmaB0Form :=
      [.lt .zero (.var m0), .lt (.var m0) spec.aTerm,
       .iff (.mem mj0 Y) (dfsOutBit spec W_walk W_dfs mj0),
       .lt mj0 (walkM spec), .lt .zero spec.aTerm,
       .lt (.var j0) spec.wTerm, .lt (.var m0) (bfvTwoA spec),
       bfvRunGoodPref spec W_walk W_dfs (bfvTwoA spec),
       bfvBothRuns spec W_walk W_dfs, bfvDefY spec W_walk W_dfs Y xDef]
    have iRuns : bfvBothRuns spec W_walk W_dfs ∈ Γ2 := l5 (.tail _ (.tail _ (.tail _ (.head _))))
    have iDef : bfvDefY spec W_walk W_dfs Y xDef ∈ Γ2 :=
      l5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have iPref : bfvRunGoodPref spec W_walk W_dfs (bfvTwoA spec) ∈ Γ2 :=
      l5 (.tail _ (.tail _ (.head _)))
    have iMPos : .lt .zero (.var m0) ∈ Γ2 := .head _
    have iMLt : .lt (.var m0) spec.aTerm ∈ Γ2 := .tail _ (.head _)
    have iJLt : .lt (.var j0) spec.wTerm ∈ Γ2 := l5 (.head _)
    refine v0_child_with_tapIff spec W_walk W_dfs Y xDef 0 m0 j0 j0 hxDef (by omega) (by omega)
      iRuns iDef iPref iMPos iMLt iJLt fun mj0V eff0 T0 rm0 _ _ _ _ => ?_
    refine v0_child_with_tapIff spec W_walk W_dfs Y xDef 1 m0 j0 rm0 hxDef (by omega) (by omega)
      (l5 iRuns) (l5 iDef) (l5 iPref) (l5 iMPos) (l5 iMLt) (l5 iJLt)
      fun mj1V eff1 T1 rm1 _ _ _ _ => ?_
    refine v0_child_with_tapIff spec W_walk W_dfs Y xDef 2 m0 j0 rm1 hxDef (by omega) (by omega)
      (l5 (l5 iRuns)) (l5 (l5 iDef)) (l5 (l5 iPref)) (l5 (l5 iMPos)) (l5 (l5 iMLt)) (l5 (l5 iJLt))
      fun mj2V eff2 T2 rm2 _ _ _ _ => ?_
    refine v0_child_with_tapIff spec W_walk W_dfs Y xDef 3 m0 j0 rm2 hxDef (by omega) (by omega)
      (l5 (l5 (l5 iRuns))) (l5 (l5 (l5 iDef))) (l5 (l5 (l5 iPref)))
      (l5 (l5 (l5 iMPos))) (l5 (l5 (l5 iMLt))) (l5 (l5 (l5 iJLt)))
      fun mj3V eff3 T3 rm3 _ _ _ _ => ?_
    refine v0_child_with_tapIff spec W_walk W_dfs Y xDef 4 m0 j0 rm3 hxDef (by omega) (by omega)
      (l5 (l5 (l5 (l5 iRuns)))) (l5 (l5 (l5 (l5 iDef)))) (l5 (l5 (l5 (l5 iPref))))
      (l5 (l5 (l5 (l5 iMPos)))) (l5 (l5 (l5 (l5 iMLt)))) (l5 (l5 (l5 (l5 iJLt))))
      fun mj4V eff4 T4 rm4 _ _ _ _ => ?_
    refine v0_child_with_tapIff spec W_walk W_dfs Y xDef 5 m0 j0 rm4 hxDef (by omega) (by omega)
      (l5 (l5 (l5 (l5 (l5 iRuns))))) (l5 (l5 (l5 (l5 (l5 iDef))))) (l5 (l5 (l5 (l5 (l5 iPref)))))
      (l5 (l5 (l5 (l5 (l5 iMPos))))) (l5 (l5 (l5 (l5 (l5 iMLt))))) (l5 (l5 (l5 (l5 (l5 iJLt)))))
      fun mj5V eff5 T5 rm5 _ _ _ _ => ?_
    refine v0_child_with_tapIff spec W_walk W_dfs Y xDef 6 m0 j0 rm5 hxDef (by omega) (by omega)
      (l5 (l5 (l5 (l5 (l5 (l5 iRuns)))))) (l5 (l5 (l5 (l5 (l5 (l5 iDef))))))
      (l5 (l5 (l5 (l5 (l5 (l5 iPref)))))) (l5 (l5 (l5 (l5 (l5 (l5 iMPos))))))
      (l5 (l5 (l5 (l5 (l5 (l5 iMLt)))))) (l5 (l5 (l5 (l5 (l5 (l5 iJLt))))))
      fun mj6V eff6 T6 rm6 _ _ _ _ => ?_
    have mk4 : ∀ {a b c d e : SigmaB0Form} {l : List SigmaB0Form},
        a ∈ a :: b :: c :: d :: e :: l ∧ b ∈ a :: b :: c :: d :: e :: l ∧
        c ∈ a :: b :: c :: d :: e :: l ∧ d ∈ a :: b :: c :: d :: e :: l :=
      ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _)))⟩
    have lift4t : ∀ {a b c d : SigmaB0Form} {l l' : List SigmaB0Form},
        (∀ {x}, x ∈ l → x ∈ l') → (a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ d ∈ l) →
        (a ∈ l' ∧ b ∈ l' ∧ c ∈ l' ∧ d ∈ l') :=
      fun f h => ⟨f h.1, f h.2.1, f h.2.2.1, f h.2.2.2⟩
    refine v0_dfsRunGood_internal spec W_walk W_dfs m0 j0
      (.var mj0V) (.var eff0) (.var T0) (.var rm0)
      (.var mj1V) (.var eff1) (.var T1) (.var rm1)
      (.var mj2V) (.var eff2) (.var T2) (.var rm2)
      (.var mj3V) (.var eff3) (.var T3) (.var rm3)
      (.var mj4V) (.var eff4) (.var T4) (.var rm4)
      (.var mj5V) (.var eff5) (.var T5) (.var rm5)
      (.var mj6V) (.var eff6) (.var T6) (.var rm6) rm6 (by omega) (by omega)
      (l5 (l5 (l5 (l5 (l5 (l5 (l5 iRuns)))))))
      (l5 (l5 (l5 (l5 (l5 (l5 (l5 iMPos)))))))
      (l5 (l5 (l5 (l5 (l5 (l5 (l5 iMLt)))))))
      (l5 (l5 (l5 (l5 (l5 (l5 (l5 iJLt)))))))
      (lift4t (fun h => l5 (l5 (l5 (l5 (l5 (l5 h)))))) mk4)
      (lift4t (fun h => l5 (l5 (l5 (l5 (l5 h))))) mk4)
      (lift4t (fun h => l5 (l5 (l5 (l5 h)))) mk4)
      (lift4t (fun h => l5 (l5 (l5 h))) mk4)
      (lift4t (fun h => l5 (l5 h)) mk4)
      (lift4t (fun h => l5 h) mk4)
      mk4
      fun b0 b1 b2 b3 b4 b5 b6 TOut rmOut _ _ _ _ _ _ _ _ _ => ?_
    -- Convert `rm_r = 2 ↔ tap_r` + `rm_r = 1 + b_r` into `b_r = 1 ↔ tap_r` for `r = 0..6`!
    have hBitTap : ∀ (rmV bV : Nat) (r : Fin 7),
        V0ExtProof [.eq (.var rmV) (.add .one (.var bV)),
          .iff (.eq (.var rmV) (numConst 2)) (bfvTapMJ spec Y m0 j0 r)]
          [.iff (.eq (.var bV) .one) (bfvTapMJ spec Y m0 j0 r)] := fun rmV bV r => by
      refine v0Cut1 (.iff (.eq (.var bV) .one) (.eq (.var rmV) (numConst 2)))
        (v0IffR _ _
          (v0Arith2 (.eq (.var bV) .one) (.eq (.var rmV) (.add .one (.var bV)))
            (.eq (.var rmV) (numConst 2)) rfl rfl rfl
            (fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
              simp only [evalLen_numConst]; omega)
            (by v0m) (by v0m) (by v0m))
          (v0Arith2 (.eq (.var rmV) (numConst 2)) (.eq (.var rmV) (.add .one (.var bV)))
            (.eq (.var bV) .one) rfl rfl rfl
            (fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
              simp only [evalLen_numConst] at h1; omega)
            (by v0m) (by v0m) (by v0m))) ?_
      exact v0W (buildV0ExtTT
        (v0EnvOf [.eq (.var bV) .one, .eq (.var rmV) (numConst 2), bfvTapMJ spec Y m0 j0 r]) 3
        [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)]
        [.iff (.atom 0) (.atom 2)] rfl)
        (v0MemCons (.head _) (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil))
        (v0MemCons (.head _) v0MemNil)
    -- Access the 18 elements from `v0_dfsRunGood_internal` + 7 `tapIff`s via exact lifts!
    have l18 : ∀ {x c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 : SigmaB0Form}
        {l : List SigmaB0Form}, x ∈ l →
        x ∈ c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 ::
            c10 :: c11 :: c12 :: c13 :: c14 :: c15 :: c16 :: c17 :: l :=
      fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))))))))))))
    have tapIffAt : ∀ {a b c d e : SigmaB0Form} {l : List SigmaB0Form},
        e ∈ a :: b :: c :: d :: e :: l := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    refine v0CutW (.iff (.eq (.var b0) .one) (bfvTapMJ spec Y m0 j0 0)) (hBitTap rm0 b0 0)
      (v0MemCons (l5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
        (v0MemCons (l18 (l5 (l5 (l5 (l5 (l5 (l5 tapIffAt))))))) v0MemNil)) ?_
    refine v0CutW (.iff (.eq (.var b1) .one) (bfvTapMJ spec Y m0 j0 1)) (hBitTap rm1 b1 1)
      (v0MemCons (l5 (l5 (.tail _ (.head _))))
        (v0MemCons (.tail _ (l18 (l5 (l5 (l5 (l5 (l5 tapIffAt))))))) v0MemNil)) ?_
    refine v0CutW (.iff (.eq (.var b2) .one) (bfvTapMJ spec Y m0 j0 2)) (hBitTap rm2 b2 2)
      (v0MemCons (l5 (l5 (.tail _ (.tail _ (.tail _ (.head _))))))
        (v0MemCons (.tail _ (.tail _ (l18 (l5 (l5 (l5 (l5 tapIffAt))))))) v0MemNil)) ?_
    refine v0CutW (.iff (.eq (.var b3) .one) (bfvTapMJ spec Y m0 j0 3)) (hBitTap rm3 b3 3)
      (v0MemCons (l5 (l5 (l5 (.head _))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (l18 (l5 (l5 (l5 tapIffAt))))))) v0MemNil)) ?_
    refine v0CutW (.iff (.eq (.var b4) .one) (bfvTapMJ spec Y m0 j0 4)) (hBitTap rm4 b4 4)
      (v0MemCons (l5 (l5 (l5 (.tail _ (.tail _ (.head _))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (l18 (l5 (l5 tapIffAt))))))) v0MemNil)) ?_
    refine v0CutW (.iff (.eq (.var b5) .one) (bfvTapMJ spec Y m0 j0 5)) (hBitTap rm5 b5 5)
      (v0MemCons (l5 (l5 (l5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (l18 (l5 tapIffAt))))))) v0MemNil)) ?_
    refine v0CutW (.iff (.eq (.var b6) .one) (bfvTapMJ spec Y m0 j0 6)) (hBitTap rm6 b6 6)
      (v0MemCons (l5 (l5 (l5 (l5 (.tail _ (.head _))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (l18 tapIffAt))))))) v0MemNil)) ?_
    have l7 : ∀ {x a0 a1 a2 a3 a4 a5 a6 : SigmaB0Form} {l : List SigmaB0Form},
        x ∈ l → x ∈ a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l :=
      fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
    refine v0CutW (.iff (dfsGateForm spec m0 j0 (mask7Expr (.var b0) (.var b1) (.var b2)
        (.var b3) (.var b4) (.var b5) (.var b6))) (bfvNodeMJ spec Y m0 j0))
      (v0_dfsGate_iff_bfvNodeMJ spec Y m0 j0 (.var b0) (.var b1) (.var b2)
        (.var b3) (.var b4) (.var b5) (.var b6) (by omega) (by omega))
      (v0MemCons (l7 (.tail _ (.tail _ (.head _))))
        (v0MemCons (l7 (.tail _ (.tail _ (.tail _ (.head _)))))
          (v0MemCons (l7 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
            (v0MemCons (l7 (l5 (.head _)))
              (v0MemCons (l7 (l5 (.tail _ (.head _))))
                (v0MemCons (l7 (l5 (.tail _ (.tail _ (.head _)))))
                  (v0MemCons (l7 (l5 (.tail _ (.tail _ (.tail _ (.head _))))))
                    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
                      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
                        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
                          (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
                            (v0MemCons (.tail _ (.tail _ (.head _)))
                              (v0MemCons (.tail _ (.head _))
                                (v0MemCons (.head _) v0MemNil)))))))))))))) ?_
    refine v0CutW (.iff (.eq (.var rmOut) (numConst 2)) (dfsOutBit spec W_walk W_dfs mj0))
      (v0_dfsOutBit_iff_rm2 spec W_walk W_dfs mj0 (.var m0) (.var TOut) (.var rmOut))
      (v0MemCons (.tail _ (l7 (l18 (l5 (l5 (l5 (l5 (l5 (l5 (l5 iRuns))))))))))
        (v0MemCons (.tail _ (l7 (l18 (l5 (l5 (l5 (l5 (l5 (l5 (l5
            (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
          (v0MemCons (.tail _ (l7 (l18 (l5 (l5 (l5 (l5 (l5 (l5 (l5 (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
            (v0MemCons (.tail _ (l7 (.head _)))
              (v0MemCons (.tail _ (l7 (l5 (l5 (l5 (.tail _ (.tail _ (.head _)))))))) v0MemNil))))) ?_
    -- Chain the 4 equivalences: `Y[mj0] ↔ outBit`, `rmOut=2 ↔ outBit`, `rmOut=2 ↔ gate`, `gate ↔ node`!
    exact v0W (buildV0ExtTT
      (v0EnvOf [.mem mj0 Y, dfsOutBit spec W_walk W_dfs mj0, .eq (.var rmOut) (numConst 2),
        dfsGateForm spec m0 j0 (mask7Expr (.var b0) (.var b1) (.var b2)
          (.var b3) (.var b4) (.var b5) (.var b6)),
        bfvNodeMJ spec Y m0 j0]) 5
      [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 1),
       .iff (.atom 2) (.atom 3), .iff (.atom 3) (.atom 4)]
      [.iff (.atom 0) (.atom 4)] rfl)
      (v0MemCons (.tail _ (.tail _ (l7 (l18 (l5 (l5 (l5 (l5 (l5 (l5 (l5 (.tail _ (.tail _ (.head _))))))))))))))
        (v0MemCons (.head _)
          (v0MemCons (.tail _ (.tail _ (l7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.head _))))))))))))))))))))
            (v0MemCons (.tail _ (.head _)) v0MemNil))))
      (v0MemCons (.head _) v0MemNil)

/-- **Syntactic Derivation of `BFV` Inside `VL` (`VLProof`):**
evaluates any balanced binary-tree formula `spec : BFVSpec` using two `vl_multi_run` traces
(`walkJobSpec` for deterministic parent/sibling tree navigation and `dfsJobSpec` for the
logspace DFS stack machine) plus one `Σ^B_0`-comprehension extracting `Y`. -/
def vl_derives_bfv (spec : BFVSpec) (Y : Nat) (hY : spec.hasStrVar Y = false) :
    VLProof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)] := by
  let W_walk := max Y spec.maxStrVar + 1
  let W_dfs := W_walk + 1
  let Z := W_dfs + 1
  have hWw_spec : spec.hasStrVar W_walk = false := spec.hasStrVar_of_gt (by dsimp [W_walk]; omega)
  have hWd_spec : spec.hasStrVar W_dfs = false := spec.hasStrVar_of_gt (by dsimp [W_dfs, W_walk]; omega)
  have hZ_spec : spec.hasStrVar Z = false := spec.hasStrVar_of_gt (by dsimp [Z, W_dfs, W_walk]; omega)
  have hLenHas : ∀ U, spec.hasStrVar U = false → spec.lenTerm.hasStrVar U = false := fun U hU => by
    have ⟨ha, hw⟩ := bfvSpec_aW_hasStrVar spec hU
    dsimp only [BFVSpec.lenTerm, NumTerm.hasStrVar]; simp [ha, hw]
  let wJob := walkJobSpec spec
  let dJob := dfsJobSpec spec W_walk
  have hWw_wJob : wJob.hasStrVar W_walk = false := walkJobSpec_hasStrVar spec W_walk hWw_spec
  have hWd_wJob : wJob.hasStrVar W_dfs = false := walkJobSpec_hasStrVar spec W_dfs hWd_spec
  have hZ_wJob : wJob.hasStrVar Z = false := walkJobSpec_hasStrVar spec Z hZ_spec
  have hWd_dJob : dJob.hasStrVar W_dfs = false :=
    dfsJobSpec_hasStrVar spec W_walk W_dfs hWd_spec (by dsimp [W_dfs, W_walk]; omega)
  have hZ_dJob : dJob.hasStrVar Z = false :=
    dfsJobSpec_hasStrVar spec W_walk Z hZ_spec (by dsimp [Z, W_dfs, W_walk]; omega)
  -- Step 1: Materialize `W_walk` via `vl_multi_run` on `walkJobSpec spec`
  refine .cutSigmaB1 W_walk W_walk wJob.lenTerm (multiRunForm wJob W_walk)
    (fun _ h => nomatch h)
    (dfsJobSpec_lenTerm_hasStrVar wJob hWw_wJob)
    (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show Y ≠ W_walk by dsimp [W_walk]; omega, hLenHas W_walk hWw_spec,
        bfvForm_hasStrVar' spec Y W_walk hWw_spec (by dsimp [W_walk]; omega)])
    (Or.inl rfl)
    (vl_multi_run wJob W_walk hWw_wJob
      (v0_walkInit_tot spec) (v0_walkInit_fun spec)
      (v0_walkStep_tot spec) (v0_walkStep_fun spec)
      [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)]) ?_
  rw [sigmaB0RenameStr_self]
  -- Step 2: Materialize `W_dfs` via `vl_multi_run` on `dfsJobSpec spec W_walk`
  refine .cutSigmaB1 W_dfs W_dfs dJob.lenTerm (multiRunForm dJob W_dfs)
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨by dsimp [W_dfs, W_walk]; omega, dfsJobSpec_lenTerm_hasStrVar wJob hWd_wJob⟩)
    (dfsJobSpec_lenTerm_hasStrVar dJob hWd_dJob)
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      exact multiRunForm_hasStrVar wJob W_walk W_dfs (by dsimp [W_dfs, W_walk]; omega) hWd_wJob)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show Y ≠ W_dfs by dsimp [W_dfs, W_walk]; omega, hLenHas W_dfs hWd_spec,
        bfvForm_hasStrVar' spec Y W_dfs hWd_spec (by dsimp [W_dfs, W_walk]; omega)])
    (Or.inl rfl)
    (vl_multi_run dJob W_dfs hWd_dJob
      (v0_dfsInit_tot spec W_walk) (v0_dfsInit_fun spec W_walk)
      (v0_dfsStep_tot spec W_walk) (v0_dfsStep_fun spec W_walk)
      [(W_walk, wJob.lenTerm)] [multiRunForm wJob W_walk]
      [.bExStr Y spec.lenTerm (bfvForm spec Y)]) ?_
  rw [sigmaB0RenameStr_self]
  -- Step 3: Extract `Z` of length `spec.lenTerm` via `cnCompCut`
  let xDef := bfvBMax spec + 1
  have hbp := bfvBMax_props spec
  refine cnCompCut Z spec.lenTerm (dfsOutBit spec W_walk W_dfs (.var xDef)) xDef
    (by dsimp only [BFVSpec.lenTerm, xDef, NumTerm.maxVar]; omega)
    (hLenHas Z hZ_spec)
    (dfsOutBit_hasStrVar spec W_walk W_dfs Z (.var xDef) hZ_spec
      (by dsimp [Z, W_dfs]; omega) rfl)
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨by dsimp [Z, W_dfs]; omega, dfsJobSpec_lenTerm_hasStrVar dJob hZ_dJob⟩
      · rcases List.mem_singleton.mp hp' with rfl
        exact ⟨by dsimp [Z, W_dfs, W_walk]; omega, dfsJobSpec_lenTerm_hasStrVar wJob hZ_wJob⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact multiRunForm_hasStrVar dJob W_dfs Z (by dsimp [Z, W_dfs]; omega) hZ_dJob
      · rcases List.mem_singleton.mp hγ' with rfl
        exact multiRunForm_hasStrVar wJob W_walk Z (by dsimp [Z, W_dfs, W_walk]; omega) hZ_wJob)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      simp [show Y ≠ Z by dsimp [Z, W_dfs, W_walk]; omega, hLenHas Z hZ_spec,
        bfvForm_hasStrVar' spec Y Z hZ_spec (by dsimp [Z, W_dfs, W_walk]; omega)]) ?_
  -- Step 4: Rename `Y := Z` and close by `v0_bfvForm_of_bothRuns`!
  refine .exStrRename Y Z spec.lenTerm (bfvForm spec Y) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_bfvForm' spec Y Z hY]
  exact cnV0ExtSingle (v0Cut1 (bfvBothRuns spec W_walk W_dfs)
    (.andR _ _
      (v0W (.ax (multiRunForm wJob W_walk)) (by v0m) (by v0m))
      (v0W (.ax (multiRunForm dJob W_dfs)) (by v0m) (by v0m)))
    (v0WL (v0_bfvForm_of_bothRuns spec W_walk W_dfs Z xDef (by dsimp [xDef]; omega))
      (v0MemCons (.head _) (v0MemCons (.tail _ (.head _)) v0MemNil))))

/-- **Syntactic Inclusion `VNC¹ ⊆ VL` (`CookNguyenProof`):** translates every
`CookNguyenProof .vnc1` into a `VLProof` by compiling every `bfvAx` instance via
`vl_derives_bfv`. -/
def vnc1_sub_vl_cn {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    CookNguyenProof .vnc1 L Γ Δ → VLProof L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (vnc1_sub_vl_cn π)
  | .weakL φ π => .weakL φ (vnc1_sub_vl_cn π)
  | .weakR δ π => .weakR δ (vnc1_sub_vl_cn π)
  | .contrL φ π => .contrL φ (vnc1_sub_vl_cn π)
  | .contrR δ π => .contrR δ (vnc1_sub_vl_cn π)
  | .exchL φ ψ π => .exchL φ ψ (vnc1_sub_vl_cn π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vnc1_sub_vl_cn π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vnc1_sub_vl_cn π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (vnc1_sub_vl_cn π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vnc1_sub_vl_cn p1) (vnc1_sub_vl_cn p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ (vnc1_sub_vl_cn p1) (vnc1_sub_vl_cn p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx _ spec Y hY => cnLiftSingleton _ _ _ (vl_derives_bfv spec Y hY)
  | .pathAx hT .. => by cases hT
  | .connAx hT .. => by cases hT
  | .matPowAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

/-- **Syntactic Inclusion `VNC¹ ⊆ VL` (`VNC1Proof = SecondOrderProof .vnc1`):**
translates every `VNC1Proof` directly into `VLProof` via `secondOrderProof_to_cookNguyen`
and `vnc1_sub_vl_cn`. -/
def vnc1_sub_vl {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VNC1Proof L Γ Δ) : VLProof L Γ Δ :=
  vnc1_sub_vl_cn (secondOrderProof_to_cookNguyen π)

end PNP.VLVNLSecondOrder
