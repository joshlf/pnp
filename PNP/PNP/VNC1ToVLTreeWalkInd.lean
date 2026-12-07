/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToVLTreeWalkLockstep

/-!
# `VNC¹ ⊆ VL` Phase 2d: Subtree Lockstep Induction & 7-Child Internal Node Chaining

This module completes the `V⁰` subtree-simulation induction and internal-node composition
for `vl_bfv_dfs` atop `PNP.VNC1ToVLTreeWalkLockstep`:

1. **Bundled Execution & Packed-State Uniqueness (`bfvBothRuns`, `v0_dfs_unique_pack`):**
   Bundles `multiRunForm` for `walkJobSpec` and `dfsJobSpec` so `V⁰` context search never
   unfolds `multiRunForm`, and proves componentwise uniqueness of packed `DFS` cells.
2. **Subtree Lockstep Induction (`v0_dfs_lockstep_at`, `v0_dfs_lockstep_end`, `v0_dfs_lockstep_stepGood`):**
   Uses `Σ^B_0`-induction (`v0IndPred`) over `τ ≤ T_in` to prove `dfsLockedAt`, deriving the
   outer endpoint `W_dfs[mj₀, t₀ + T_in, dfsPack 8 r mask retMode]` and outer `dfsStepGoodAt`
   across `[t₀, t₀ + T_in]`.
3. **7-Child Internal Chaining (`v0_dfsRunGood_internal`):**
   Chains root push (`t = 0 → 1`), six generic sibling transitions (`r = 0..5`), and the final
   `r = 6` gate pop into a complete `dfsRunGoodForm` certificate at internal node `(m₀, j₀)`.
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

private def v0Pull2 {a b c : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    (h : V0ExtProof (c :: a :: b :: Γ) Δ) : V0ExtProof (a :: b :: c :: Γ) Δ :=
  v0WL h (v0MemCons (.tail _ (.tail _ (.head _)))
    (v0MemCons (.head _)
      (v0MemCons (.tail _ (.head _)) fun _ hx => .tail _ (.tail _ (.tail _ hx)))))

private def v0LEM {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hPos : V0ExtProof (φ :: Γ) Δ) (hNeg : V0ExtProof (.neg φ :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  .cut (.neg φ) (.negR φ hPos) hNeg

/-! ## Section 1: Bundled `bfvBothRuns` & Packed-State Uniqueness -/

/-- Bundles `multiRunForm (walkJobSpec spec) W_walk` and `multiRunForm (dfsJobSpec spec W_walk) W_dfs`
into a single formula so `V⁰` context lookups never compare distinct `multiRunForm` heads. -/
def bfvBothRuns (spec : BFVSpec) (W_walk W_dfs : Nat) : SigmaB0Form :=
  .and (multiRunForm (walkJobSpec spec) W_walk)
       (multiRunForm (dfsJobSpec spec W_walk) W_dfs)

/-- Extracts `multiRunForm (walkJobSpec spec) W_walk` from `bfvBothRuns`. -/
def v0_bothRuns_walk (spec : BFVSpec) (W_walk W_dfs : Nat) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs] [multiRunForm (walkJobSpec spec) W_walk] :=
  v0AndL _ _ (v0W (.ax (multiRunForm (walkJobSpec spec) W_walk))
    (v0MemCons (.head _) v0MemNil) (v0MemCons (.head _) v0MemNil))

/-- Extracts `multiRunForm (dfsJobSpec spec W_walk) W_dfs` from `bfvBothRuns`. -/
def v0_bothRuns_dfs (spec : BFVSpec) (W_walk W_dfs : Nat) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs] [multiRunForm (dfsJobSpec spec W_walk) W_dfs] :=
  v0AndL _ _ (v0W (.ax (multiRunForm (dfsJobSpec spec W_walk) W_dfs))
    (v0MemCons (.tail _ (.head _)) v0MemNil) (v0MemCons (.head _) v0MemNil))

/-- Rewrites cell indices in `W_dfs` under arithmetic equalities. -/
def v0_dfsCell_congrEq (spec : BFVSpec) (W_walk W_dfs : Nat)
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

/-- Componentwise uniqueness of packed `DFS` cells at `(kT, tT)` (`kT < walkM`, `tT ≤ dfsS`). -/
def v0_dfs_unique_pack (spec : BFVSpec) (W_walk W_dfs : Nat)
    (kT tT s₁ p₁ vs₁ md₁ s₂ p₂ vs₂ md₂ : NumTerm) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt kT (walkM spec), .le tT (dfsS spec),
      .lt s₁ (walkQ spec), .lt p₁ (walkQ spec), .lt vs₁ (dfsQ3 spec), .lt md₁ (numConst 3),
      .lt s₂ (walkQ spec), .lt p₂ (walkQ spec), .lt vs₂ (dfsQ3 spec), .lt md₂ (numConst 3),
      .mem ((dfsJobSpec spec W_walk).cellIdx kT tT (dfsPack spec s₁ p₁ vs₁ md₁)) W_dfs,
      .mem ((dfsJobSpec spec W_walk).cellIdx kT tT (dfsPack spec s₂ p₂ vs₂ md₂)) W_dfs]
      [.and (.eq s₁ s₂) (.and (.eq p₁ p₂) (.and (.eq vs₁ vs₂) (.eq md₁ md₂)))] := by
  let job := dfsJobSpec spec W_walk
  let u₁ := dfsPack spec s₁ p₁ vs₁ md₁
  let u₂ := dfsPack spec s₂ p₂ vs₂ md₂
  refine v0CutW (.lt u₁ (dfsV spec)) (v0_dfsPack_lt spec s₁ p₁ vs₁ md₁) (by v0m) ?_
  refine v0CutW (.lt u₂ (dfsV spec)) (v0_dfsPack_lt spec s₂ p₂ vs₂ md₂) (by v0m) ?_
  refine v0LetTerm kT (job.maxNumVar + 2) fun k hk => ?_
  refine v0Cut1 (.eq kT (.var k))
    (v0Arith1 (.eq (.var k) kT) (.eq kT (.var k)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; omega) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq tT tT)
    (v0WL (v0ArithTrue (.eq tT tT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq u₁ u₁)
    (v0WL (v0ArithTrue (.eq u₁ u₁) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq u₂ u₂)
    (v0WL (v0ArithTrue (.eq u₂ u₂) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) tT u₁) W_dfs)
    (v0_dfsCell_congrEq spec W_walk W_dfs kT tT u₁ (.var k) tT u₁) (by v0m) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) tT u₂) W_dfs)
    (v0_dfsCell_congrEq spec W_walk W_dfs kT tT u₂ (.var k) tT u₂) (by v0m) ?_
  refine v0Cut1 (.lt (.var k) job.kTerm)
    (v0Arith2 (.eq (.var k) kT) (.lt kT (walkM spec)) (.lt (.var k) job.kTerm)
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP, job, dfsJobSpec] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (multiRunForm job W_dfs) (v0_bothRuns_dfs spec W_walk W_dfs) (by v0m) ?_
  refine v0CutW (.eq u₁ u₂)
    (v0_multiRun_unique job W_dfs k
      (v0_dfsInit_fun spec W_walk) (v0_dfsStep_fun spec W_walk) (by omega)
      tT u₁ u₂) (by v0m) ?_
  exact v0WL (v0_dfsPack_inj spec s₁ p₁ vs₁ md₁ s₂ p₂ vs₂ md₂) (by v0m)

/-! ## Section 2: `Σ^B_0`-Induction for Subtree Lockstep (`v0_dfs_lockstep_end`, `v0_dfs_lockstep_stepGood`) -/

private theorem dfsCellIdx_maxVar (spec : BFVSpec) (W_walk : Nat) (kT tT uT : NumTerm) :
    ((dfsJobSpec spec W_walk).cellIdx kT tT uT).maxVar =
      max (max (max (max kT.maxVar (max (dfsS spec).maxVar 0)) tT.maxVar)
          (dfsV spec).maxVar) uT.maxVar := rfl

private theorem dfsBEx2_maxVar_le {base K M : Nat} {b₁ b₂ : NumTerm}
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

private theorem dfsCell_maxVar_le (spec : BFVSpec) (W_walk W_dfs : Nat) {M : Nat} {kT tT uT : NumTerm}
    (hB : bfvBMax spec ≤ M) (hk : kT.maxVar ≤ M) (ht : tT.maxVar ≤ M) (hu : uT.maxVar ≤ M) :
    (SigmaB0Form.mem ((dfsJobSpec spec W_walk).cellIdx kT tT uT) W_dfs).maxVar ≤ M := by
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [SigmaB0Form.maxVar]
  rw [dfsCellIdx_maxVar]
  omega

private theorem dfsPack_maxVar_le (spec : BFVSpec) {M : Nat} {s p vs md : NumTerm}
    (hB : bfvBMax spec ≤ M) (hs : s.maxVar ≤ M) (hp : p.maxVar ≤ M)
    (hvs : vs.maxVar ≤ M) (hmd : md.maxVar ≤ M) :
    (dfsPack spec s p vs md).maxVar ≤ M := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  dsimp only [dfsPack, NumTerm.maxVar]
  simp only [maxVar_numConst]
  omega

private theorem dfsShiftPack_maxVar_le (spec : BFVSpec) {M : Nat} {rT maskT s p vs md : NumTerm}
    (hB : bfvBMax spec ≤ M) (hr : rT.maxVar ≤ M) (hmk : maskT.maxVar ≤ M)
    (hs : s.maxVar ≤ M) (hp : p.maxVar ≤ M) (hvs : vs.maxVar ≤ M) (hmd : md.maxVar ≤ M) :
    (dfsShiftPack spec rT maskT s p vs md).maxVar ≤ M := by
  dsimp only [dfsShiftPack]
  refine dfsPack_maxVar_le spec hB ?_ ?_ ?_ hmd
  · dsimp only [dfsShiftS, NumTerm.maxVar]; simp only [maxVar_numConst]; omega
  · dsimp only [dfsShiftP, NumTerm.maxVar]; simp only [maxVar_numConst]; omega
  · dsimp only [dfsShiftVS, NumTerm.maxVar]; simp only [maxVar_numConst]; omega

private theorem dfsLockedAt_maxVar_le (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjrT mj0T rT maskT t0T z : NumTerm) {K : Nat}
    (hPre : dfsLockedPreBase spec mjrT mj0T rT maskT t0T ≤ K) (hz : z.maxVar ≤ K) :
    (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T z).maxVar ≤ K + 4 := by
  have hT := walkTerms_maxVar_le spec
  have hDT := dfsTerms_maxVar_le spec
  have hb0 : bfvBMax spec ≤ K ∧ mjrT.maxVar ≤ K ∧ mj0T.maxVar ≤ K ∧
      rT.maxVar ≤ K ∧ maskT.maxVar ≤ K ∧ t0T.maxVar ≤ K := by
    dsimp only [dfsLockedPreBase] at hPre
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  dsimp only [dfsLockedAt]
  refine dfsBEx2_maxVar_le (K := K) (M := K + 4)
    (by change max (dfsLockedPreBase spec mjrT mj0T rT maskT t0T) z.maxVar ≤ K; omega)
    (by omega) (by omega) (by omega) fun s p hs hp => ?_
  refine dfsBEx2_maxVar_le (K := K + 2) (M := K + 4)
    (by
      change max (max (dfsLockedPreBase spec mjrT mj0T rT maskT t0T) z.maxVar)
        (max s p) ≤ K + 2
      omega)
    (by omega) (by rw [maxVar_numConst]; omega) (by omega) fun vs md hvs hmd => ?_
  have hc1 := dfsCell_maxVar_le spec W_walk W_dfs (M := K + 4) (kT := mjrT) (tT := z)
    (uT := dfsPack spec (.var s) (.var p) (.var vs) (.var md))
    (by omega) (by omega) (by omega)
    (dfsPack_maxVar_le spec (by omega)
      (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)
      (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega))
  have hc2 := dfsCell_maxVar_le spec W_walk W_dfs (M := K + 4) (kT := mj0T) (tT := .add t0T z)
    (uT := dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md))
    (by omega) (by omega) (by dsimp only [NumTerm.maxVar]; omega)
    (dfsShiftPack_maxVar_le spec (by omega) (by omega) (by omega)
      (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega)
      (by dsimp [NumTerm.maxVar]; omega) (by dsimp [NumTerm.maxVar]; omega))
  dsimp only [SigmaB0Form.maxVar] at hc1 hc2 ⊢
  omega

private def dfsLockIndPred (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mjrT mj0T rT maskT t0T TInT : NumTerm) : TermPredForm :=
  let B := max (dfsLockedPreBase spec mjrT mj0T rT maskT t0T) TInT.maxVar
  { boundVar := B + 6
    pred := fun z =>
      .imp (.le z TInT) (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T z)
    pred_maxVar := fun z => by
      have hPre : dfsLockedPreBase spec mjrT mj0T rT maskT t0T ≤ B + z.maxVar :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)
      have hTIn : TInT.maxVar ≤ B := Nat.le_max_right _ _
      have hLock := dfsLockedAt_maxVar_le spec W_walk W_dfs mjrT mj0T rT maskT t0T z
        hPre (Nat.le_add_left _ _)
      dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar]
      omega
    pred_shape := fun C s₁ s₂ z₁ z₂ hf hz => by
      have hTIn : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L TInT = evalSub s₂ ρ L TInT :=
        fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L TInT fun y hy =>
          hf y (by dsimp only [B]; omega) ρ L hC
      refine ⟨fun ρ L hC => by
          show evalSub s₁ ρ L z₁ ≤ evalSub s₁ ρ L TInT ↔ evalSub s₂ ρ L z₂ ≤ evalSub s₂ ρ L TInT
          rw [hz ρ L hC, hTIn ρ L hC],
        sameArithShapeEnv_dfsLockedAt spec W_walk W_dfs
          (fun y hy => hf y (by dsimp only [B]; omega)) hz⟩ }

/-- `Σ^B_0`-induction establishing `dfsLockedAt` at any inner step `τT ≤ TInT`. -/
def v0_dfs_lockstep_at (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mj0T m0T rT mjrT effMrT maskT t0T TInT retModeT τT : NumTerm) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT,
      .lt maskT (numConst 512),
      dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT retModeT,
      .le (.add t0T TInT) (dfsS spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T t0T
        (dfsPack spec (numConst 8) rT maskT .zero)) W_dfs,
      .le τT TInT]
      [dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T τT] := by
  let Pr := dfsLockIndPred spec W_walk W_dfs mjrT mj0T rT maskT t0T TInT
  let Γ0 : List SigmaB0Form := [bfvBothRuns spec W_walk W_dfs,
    .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
    .lt rT (numConst 8), .lt mjrT (walkM spec),
    bfvTapDestForm spec mj0T rT mjrT,
    .le (.add m0T m0T) effMrT,
    .lt maskT (numConst 512),
    dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT retModeT,
    .le (.add t0T TInT) (dfsS spec),
    .mem ((dfsJobSpec spec W_walk).cellIdx mj0T t0T
      (dfsPack spec (numConst 8) rT maskT .zero)) W_dfs]
  have hInd : V0ExtProof Γ0 [Pr.pred τT] := by
    refine v0IndPred Pr Γ0 [] τT ?_ fun z _ => ?_
    · -- Base case `z = 0`
      dsimp only [Pr, dfsLockIndPred]
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt .zero spec.aTerm)
        (v0Arith1 (.lt m0T spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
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
      refine v0Cut1 (.lt .zero (numConst 3))
        (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by simp [satArithAtom])
          v0MemNil) ?_
      -- Inner init `W_dfs[mjrT, 0, dfsPack 1 0 0 0]`
      have hIn0 : V0ExtProof [bfvBothRuns spec W_walk W_dfs,
          .lt mjrT (walkM spec), .lt .zero spec.aTerm]
          [.mem ((dfsJobSpec spec W_walk).cellIdx mjrT .zero
            (dfsPack spec .one .zero .zero .zero)) W_dfs] := by
        refine v0CutW (multiRunForm (dfsJobSpec spec W_walk) W_dfs)
          (v0_bothRuns_dfs spec W_walk W_dfs) (by v0m) ?_
        exact v0WL (v0_dfs_init_mem spec W_walk W_dfs mjrT) (by v0m)
      refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT .zero
          (dfsPack spec .one .zero .zero .zero)) W_dfs) hIn0 (by v0m) ?_
      -- Outer init `W_dfs[mj0T, t0T + 0, dfsShiftPack rT maskT 1 0 0 0]`
      refine v0Cut1 (.eq mj0T mj0T)
        (v0WL (v0ArithTrue (.eq mj0T mj0T) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      refine v0Cut1 (.eq t0T (.add t0T .zero))
        (v0WL (v0ArithTrue (.eq t0T (.add t0T .zero)) rfl
          fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) v0MemNil) ?_
      refine v0Cut1 (.eq (dfsPack spec (numConst 8) rT maskT .zero)
          (dfsShiftPack spec rT maskT .one .zero .zero .zero))
        (v0WL (v0ArithTrue (.eq (dfsPack spec (numConst 8) rT maskT .zero)
            (dfsShiftPack spec rT maskT .one .zero .zero .zero)) rfl
          fun _ _ => by
            dsimp only [satArithAtom, dfsShiftPack, dfsPack, dfsShiftS, dfsShiftP, dfsShiftVS,
              NumTerm.evalLen]
            simp) v0MemNil) ?_
      refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T .zero)
            (dfsShiftPack spec rT maskT .one .zero .zero .zero)) W_dfs)
        (v0_dfsCell_congrEq spec W_walk W_dfs
          mj0T t0T (dfsPack spec (numConst 8) rT maskT .zero)
          mj0T (.add t0T .zero) (dfsShiftPack spec rT maskT .one .zero .zero .zero))
        (by v0m) ?_
      exact v0WL (v0_dfsLockedAt_intro spec W_walk W_dfs mjrT mj0T rT maskT t0T .zero
        .one .zero .zero .zero) (by v0m)
    · -- Inductive step `z -> z + 1`
      dsimp only [Pr, dfsLockIndPred]
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.lt (.var z) TInT)
        (v0Arith1 (.le (.add (.var z) .one) TInT) (.lt (.var z) TInT) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
      refine v0Cut1 (.le (.var z) TInT)
        (v0Arith1 (.lt (.var z) TInT) (.le (.var z) TInT) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt (.var z) (dfsS spec))
        (v0Arith2 (.lt (.var z) TInT) (.le (.add t0T TInT) (dfsS spec))
          (.lt (.var z) (dfsS spec)) rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (by v0m) (by v0m) (by v0m)) ?_
      refine v0Cut1 (.le (.var z) (dfsS spec))
        (v0Arith1 (.lt (.var z) (dfsS spec)) (.le (.var z) (dfsS spec)) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
      refine v0Cut1 (.lt (.add t0T (.var z)) (dfsS spec))
        (v0Arith2 (.lt (.var z) TInT) (.le (.add t0T TInT) (dfsS spec))
          (.lt (.add t0T (.var z)) (dfsS spec)) rfl rfl rfl
          (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (by v0m) (by v0m) (by v0m)) ?_
      -- Extract `dfsLockedAt ... z` from IH
      refine v0CutW (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var z))
        (v0ImpL (Γ := [.le (.var z) TInT]) (.le (.var z) TInT)
          (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var z))
          (v0W (.ax (.le (.var z) TInT)) (by v0m) (by v0m))
          (v0W (.ax (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var z)))
            (by v0m) (by v0m)))
        (by v0m) ?_
      -- Extract `dfsStepGoodAt ... z` and `dfsStepGoodAt ... (z + 1)`
      refine v0CutW (dfsStepGoodAt spec W_walk W_dfs mjrT effMrT TInT (.var z))
        (v0_dfsRunGood_useStep spec W_walk W_dfs mjrT effMrT TInT retModeT (.var z))
        (by v0m) ?_
      refine v0CutW (dfsStepGoodAt spec W_walk W_dfs mjrT effMrT TInT (.add (.var z) .one))
        (v0_dfsRunGood_useStep spec W_walk W_dfs mjrT effMrT TInT retModeT (.add (.var z) .one))
        (by v0m) ?_
      -- Eliminate `dfsStepGoodAt ... (z + 1)`, `dfsStepGoodAt ... z`, and `dfsLockedAt ... z`
      refine v0_dfsStepGoodAt_elim spec W_walk W_dfs mjrT effMrT TInT (.add (.var z) .one) z
        fun s' p' vs' md' d' mc' _ _ _ _ _ _ _ => ?_
      refine v0WL (Γ := dfsStepGoodAt spec W_walk W_dfs mjrT effMrT TInT (.var z) ::
          dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var z) ::
          .lt (.var s') (walkQ spec) :: .lt (.var p') (walkQ spec) ::
          .lt (.var vs') (dfsQ3 spec) :: .lt (.var md') (numConst 3) ::
          .lt (.var d') (walkS spec) :: .lt (.var mc') (walkM spec) ::
          dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.add (.var z) .one)
            (.var s') (.var p') (.var vs') (.var md') (.var d') (.var mc') :: _) ?_
        (by
          refine v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.head _)))))))) ?_
          refine v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.head _))))))))) ?_
          v0lhs6
          all_goals (try intro _ _)
          v0step6; v0step6)
      refine v0_dfsStepGoodAt_elim spec W_walk W_dfs mjrT effMrT TInT (.var z) mc'
        fun s p vs md d mc _ _ _ _ _ _ _ => ?_
      refine v0WL (Γ := dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var z) ::
          .lt (.var s) (walkQ spec) :: .lt (.var p) (walkQ spec) ::
          .lt (.var vs) (dfsQ3 spec) :: .lt (.var md) (numConst 3) ::
          .lt (.var d) (walkS spec) :: .lt (.var mc) (walkM spec) ::
          dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.var z)
            (.var s) (.var p) (.var vs) (.var md) (.var d) (.var mc) :: _) ?_
        (by
          refine v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.head _)))))))) ?_
          v0lhs6
          all_goals (try intro _ _)
          v0step6; v0step6)
      refine v0_dfsLockedAt_elim spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var z) mc
        fun sL pL vsL mdL _ _ _ _ _ => ?_
      -- Extract `W_dfs[mjrT, z, dfsPack s p vs md]` from `dfsStepGoodCore` at `z`
      have hMemZ : V0ExtProof
          [dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.var z)
            (.var s) (.var p) (.var vs) (.var md) (.var d) (.var mc)]
          [.mem ((dfsJobSpec spec W_walk).cellIdx mjrT (.var z)
            (dfsPack spec (.var s) (.var p) (.var vs) (.var md))) W_dfs] := by
        dsimp only [dfsStepGoodCore]
        exact v0AndL _ _ (v0W (.ax _) (v0MemCons (.head _) v0MemNil) (by v0m))
      refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT (.var z)
          (dfsPack spec (.var s) (.var p) (.var vs) (.var md))) W_dfs) hMemZ (by v0m) ?_
      -- Extract `W_dfs[mjrT, z + 1, dfsPack s' p' vs' md']` from `dfsStepGoodCore` at `z + 1`
      have hMemZ1 : V0ExtProof
          [dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.add (.var z) .one)
            (.var s') (.var p') (.var vs') (.var md') (.var d') (.var mc')]
          [.mem ((dfsJobSpec spec W_walk).cellIdx mjrT (.add (.var z) .one)
            (dfsPack spec (.var s') (.var p') (.var vs') (.var md'))) W_dfs] := by
        dsimp only [dfsStepGoodCore]
        exact v0AndL _ _ (v0W (.ax _) (v0MemCons (.head _) v0MemNil) (by v0m))
      refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT (.add (.var z) .one)
          (dfsPack spec (.var s') (.var p') (.var vs') (.var md'))) W_dfs)
        hMemZ1 (by v0m) ?_
      -- Uniqueness at `(mjrT, z)`: `(sL, pL, vsL, mdL) = (s, p, vs, md)`
      refine v0CutW (.and (.eq (.var sL) (.var s)) (.and (.eq (.var pL) (.var p))
          (.and (.eq (.var vsL) (.var vs)) (.eq (.var mdL) (.var md)))))
        (v0_dfs_unique_pack spec W_walk W_dfs mjrT (.var z)
          (.var sL) (.var pL) (.var vsL) (.var mdL)
          (.var s) (.var p) (.var vs) (.var md))
        (by v0m) ?_
      refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
      -- Rewrite outer cell at `t0T + z` to `(s, p, vs, md)`
      refine v0Cut1 (.eq mj0T mj0T)
        (v0WL (v0ArithTrue (.eq mj0T mj0T) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      refine v0Cut1 (.eq (.add t0T (.var z)) (.add t0T (.var z)))
        (v0WL (v0ArithTrue (.eq (.add t0T (.var z)) (.add t0T (.var z))) rfl
          fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      refine v0Cut1 (.eq (dfsShiftPack spec rT maskT (.var sL) (.var pL) (.var vsL) (.var mdL))
          (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md)))
        (v0Arith4 (.eq (.var sL) (.var s)) (.eq (.var pL) (.var p))
          (.eq (.var vsL) (.var vs)) (.eq (.var mdL) (.var md))
          (.eq (dfsShiftPack spec rT maskT (.var sL) (.var pL) (.var vsL) (.var mdL))
               (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md)))
          rfl rfl rfl rfl rfl
          (fun _ _ h1 h2 h3 h4 => by
            dsimp only [satArithAtomP, dfsShiftPack, dfsPack,
              dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
            rw [h1, h2, h3, h4])
          (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
      refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T (.var z))
            (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md))) W_dfs)
        (v0_dfsCell_congrEq spec W_walk W_dfs
          mj0T (.add t0T (.var z))
            (dfsShiftPack spec rT maskT (.var sL) (.var pL) (.var vsL) (.var mdL))
          mj0T (.add t0T (.var z))
            (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md)))
        (by v0m) ?_
      -- Invoke `v0_dfs_lockstep_step` via a wrapper unpacking `bfvBothRuns`!
      have hStepW : V0ExtProof
          [bfvBothRuns spec W_walk W_dfs,
           .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
           .lt rT (numConst 8), .lt mjrT (walkM spec),
           bfvTapDestForm spec mj0T rT mjrT,
           .le (.add m0T m0T) effMrT, .lt maskT (numConst 512),
           .lt (.var z) TInT, .lt (.var z) (dfsS spec), .lt (.add t0T (.var z)) (dfsS spec),
           .lt (.var s) (walkQ spec), .lt (.var p) (walkQ spec),
           .lt (.var vs) (dfsQ3 spec), .lt (.var md) (numConst 3),
           .lt (.var d) (walkS spec), .lt (.var mc) (walkM spec),
           .lt (.var s') (walkQ spec), .lt (.var p') (walkQ spec),
           .lt (.var vs') (dfsQ3 spec), .lt (.var md') (numConst 3),
           .lt (.var d') (walkS spec), .lt (.var mc') (walkM spec),
           dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.var z)
             (.var s) (.var p) (.var vs) (.var md) (.var d) (.var mc),
           dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.add (.var z) .one)
             (.var s') (.var p') (.var vs') (.var md') (.var d') (.var mc'),
           .mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T (.var z))
             (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md))) W_dfs]
          [.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add (.add t0T (.var z)) .one)
             (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md'))) W_dfs] :=
        v0AndL _ _ (v0_dfs_lockstep_step spec W_walk W_dfs mj0T m0T rT mjrT effMrT maskT
          TInT (.var z) (.add t0T (.var z))
          (.var s) (.var p) (.var vs) (.var md) (.var d) (.var mc)
          (.var s') (.var p') (.var vs') (.var md') (.var d') (.var mc'))
      refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add (.add t0T (.var z)) .one)
          (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md'))) W_dfs)
        hStepW (by v0lhs6; v0m) ?_
      -- Rewrite `(t0T + z) + 1 = t0T + (z + 1)` and introduce `dfsLockedAt ... (z + 1)`!
      refine v0Cut1 (.eq (.add (.add t0T (.var z)) .one) (.add t0T (.add (.var z) .one)))
        (v0WL (v0ArithTrue (.eq (.add (.add t0T (.var z)) .one) (.add t0T (.add (.var z) .one))) rfl
          fun _ _ => by dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
          v0MemNil) ?_
      refine v0Cut1 (.eq (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md'))
          (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md')))
        (v0WL (v0ArithTrue
          (.eq (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md'))
               (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md'))) rfl
          fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
      refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T (.add (.var z) .one))
            (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md'))) W_dfs)
        (v0_dfsCell_congrEq spec W_walk W_dfs
          mj0T (.add (.add t0T (.var z)) .one)
            (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md'))
          mj0T (.add t0T (.add (.var z) .one))
            (dfsShiftPack spec rT maskT (.var s') (.var p') (.var vs') (.var md')))
        (by v0m) ?_
      exact v0WL (v0_dfsLockedAt_intro spec W_walk W_dfs mjrT mj0T rT maskT t0T
        (.add (.var z) .one) (.var s') (.var p') (.var vs') (.var md')) (by v0m)
  refine v0CutW (Pr.pred τT) hInd (by dsimp only [Γ0]; v0m) ?_
  dsimp only [Pr, dfsLockIndPred]
  exact v0ImpL _ _ (v0W (.ax (.le τT TInT)) (by v0m) (by v0m))
    (v0W (.ax (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T τT)) (by v0m) (by v0m))

/-- Endpoint transfer: if outer `DFS(mj0T)` enters child slot `rT` at `t0T` with `maskT` and inner
`DFS(mjrT)` halts at `TInT` in `retModeT`, then outer `DFS(mj0T)` reaches `(8, rT, maskT, retModeT)`
at `t0T + TInT`. -/
def v0_dfs_lockstep_end (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mj0T m0T rT mjrT effMrT maskT t0T TInT retModeT : NumTerm) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT,
      .lt maskT (numConst 512),
      dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT retModeT,
      .le (.add t0T TInT) (dfsS spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T t0T
        (dfsPack spec (numConst 8) rT maskT .zero)) W_dfs]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add t0T TInT)
        (dfsPack spec (numConst 8) rT maskT retModeT)) W_dfs] := by
  refine v0Cut1 (.le TInT TInT)
    (v0WL (v0ArithTrue (.le TInT TInT) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0CutW (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T TInT)
    (v0_dfs_lockstep_at spec W_walk W_dfs mj0T m0T rT mjrT effMrT maskT t0T TInT retModeT TInT)
    (by v0m) ?_
  -- Extract inner endpoint `W_dfs[mjrT, TInT, dfsPack 1 0 0 retModeT]` and `retModeT < 3`
  have hEndIn : V0ExtProof [dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT retModeT]
      [.and (.lt retModeT (numConst 3))
            (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT TInT
              (dfsPack spec .one .zero .zero retModeT)) W_dfs)] := by
    dsimp only [dfsRunGoodForm]
    refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
      (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))))
    exact v0Pull2 (v0AndL _ _ (.andR _ _
      (v0W (.ax (.lt retModeT (numConst 3))) (by v0m) (by v0m))
      (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT TInT
        (dfsPack spec .one .zero .zero retModeT)) W_dfs)) (by v0m) (by v0m))))
  refine v0CutW (.and (.lt retModeT (numConst 3))
      (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT TInT
        (dfsPack spec .one .zero .zero retModeT)) W_dfs)) hEndIn (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0Cut1 (.le TInT (dfsS spec))
    (v0Arith1 (.le (.add t0T TInT) (dfsS spec)) (.le TInT (dfsS spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0Arith1 (.lt m0T spec.aTerm) (.lt .one (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have ha : 1 ≤ spec.aTerm.evalLen ρ L := by omega
        have := Nat.mul_le_mul ha (Nat.mul_le_mul ha ha); omega)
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
  -- Eliminate `dfsLockedAt` at `TInT`
  refine v0WL (Γ := dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T TInT :: _) ?_
    (v0MemCons (by v0m) fun _ hx => hx)
  refine v0_dfsLockedAt_elim spec W_walk W_dfs mjrT mj0T rT maskT t0T TInT 0
    fun s p vs md _ _ _ _ _ => ?_
  refine v0CutW (.and (.eq (.var s) .one) (.and (.eq (.var p) .zero)
      (.and (.eq (.var vs) .zero) (.eq (.var md) retModeT))))
    (v0_dfs_unique_pack spec W_walk W_dfs mjrT TInT
      (.var s) (.var p) (.var vs) (.var md) .one .zero .zero retModeT)
    (by v0m) ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
  refine v0Cut1 (.eq mj0T mj0T)
    (v0WL (v0ArithTrue (.eq mj0T mj0T) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq (.add t0T TInT) (.add t0T TInT))
    (v0WL (v0ArithTrue (.eq (.add t0T TInT) (.add t0T TInT)) rfl
      fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md))
      (dfsPack spec (numConst 8) rT maskT retModeT))
    (v0Arith4 (.eq (.var s) .one) (.eq (.var p) .zero)
      (.eq (.var vs) .zero) (.eq (.var md) retModeT)
      (.eq (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md))
           (dfsPack spec (numConst 8) rT maskT retModeT))
      rfl rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 h4 => by
        dsimp only [satArithAtomP, dfsShiftPack, dfsPack,
          dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
        simp only [evalLen_numConst]
        rw [h1, h2, h3, h4]; simp)
      (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  exact v0WL (v0_dfsCell_congrEq spec W_walk W_dfs
    mj0T (.add t0T TInT) (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md))
    mj0T (.add t0T TInT) (dfsPack spec (numConst 8) rT maskT retModeT)) (by v0m)

/-- Per-step invariant transfer across `[t0T, t0T + TInT]`: for any `tOutT` with `t0T ≤ tOutT` and
`tOutT ≤ t0T + TInT`, proves `dfsStepGoodAt spec W_walk W_dfs mj0T m0T TOutT tOutT`. -/
def v0_dfs_lockstep_stepGood (spec : BFVSpec) (W_walk W_dfs : Nat)
    (mj0T m0T rT mjrT effMrT maskT t0T TInT retModeT TOutT tOutT : NumTerm) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero m0T, .lt m0T spec.aTerm, .lt mj0T (walkM spec),
      .lt rT (numConst 8), .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T rT mjrT,
      .le (.add m0T m0T) effMrT,
      .lt maskT (numConst 512),
      dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT retModeT,
      .le (.add t0T TInT) (dfsS spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T t0T
        (dfsPack spec (numConst 8) rT maskT .zero)) W_dfs,
      .le t0T tOutT, .le tOutT (.add t0T TInT)]
      [dfsStepGoodAt spec W_walk W_dfs mj0T m0T TOutT tOutT] := by
  let bnd := max (bfvBMax spec)
    (max mj0T.maxVar (max m0T.maxVar (max rT.maxVar (max mjrT.maxVar
      (max effMrT.maxVar (max maskT.maxVar (max t0T.maxVar
        (max TInT.maxVar (max retModeT.maxVar (max TOutT.maxVar tOutT.maxVar)))))))))) + 1
  refine v0_sub_exists t0T tOutT bnd (by v0m) fun τ _ => ?_
  refine v0Cut1 (.le (.var τ) TInT)
    (v0Arith2 (.eq tOutT (.add t0T (.var τ))) (.le tOutT (.add t0T TInT))
      (.le (.var τ) TInT) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (.var τ) (dfsS spec))
    (v0Arith2 (.le (.var τ) TInT) (.le (.add t0T TInT) (dfsS spec))
      (.le (.var τ) (dfsS spec)) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var τ))
    (v0_dfs_lockstep_at spec W_walk W_dfs mj0T m0T rT mjrT effMrT maskT t0T TInT retModeT (.var τ))
    (by v0m) ?_
  refine v0CutW (dfsStepGoodAt spec W_walk W_dfs mjrT effMrT TInT (.var τ))
    (v0_dfsRunGood_useStep spec W_walk W_dfs mjrT effMrT TInT retModeT (.var τ))
    (by v0m) ?_
  refine v0_dfsStepGoodAt_elim spec W_walk W_dfs mjrT effMrT TInT (.var τ) τ
    fun s p vs md d mc _ _ _ _ _ _ _ => ?_
  refine v0WL (Γ := dfsLockedAt spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var τ) :: _) ?_
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      fun _ hx => hx)
  refine v0_dfsLockedAt_elim spec W_walk W_dfs mjrT mj0T rT maskT t0T (.var τ) mc
    fun sL pL vsL mdL _ _ _ _ _ => ?_
  have hMemτ : V0ExtProof
      [dfsStepGoodCore spec W_walk W_dfs mjrT effMrT TInT (.var τ)
        (.var s) (.var p) (.var vs) (.var md) (.var d) (.var mc)]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mjrT (.var τ)
        (dfsPack spec (.var s) (.var p) (.var vs) (.var md))) W_dfs] := by
    dsimp only [dfsStepGoodCore]
    exact v0AndL _ _ (v0W (.ax _) (v0MemCons (.head _) v0MemNil) (by v0m))
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mjrT (.var τ)
      (dfsPack spec (.var s) (.var p) (.var vs) (.var md))) W_dfs) hMemτ (by v0m) ?_
  refine v0CutW (.and (.eq (.var sL) (.var s)) (.and (.eq (.var pL) (.var p))
      (.and (.eq (.var vsL) (.var vs)) (.eq (.var mdL) (.var md)))))
    (v0_dfs_unique_pack spec W_walk W_dfs mjrT (.var τ)
      (.var sL) (.var pL) (.var vsL) (.var mdL)
      (.var s) (.var p) (.var vs) (.var md))
    (by v0m) ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))))
  refine v0Cut1 (.eq mj0T mj0T)
    (v0WL (v0ArithTrue (.eq mj0T mj0T) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq (.add t0T (.var τ)) tOutT)
    (v0Arith1 (.eq tOutT (.add t0T (.var τ))) (.eq (.add t0T (.var τ)) tOutT) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; exact h1.symm)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.eq (dfsShiftPack spec rT maskT (.var sL) (.var pL) (.var vsL) (.var mdL))
      (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md)))
    (v0Arith4 (.eq (.var sL) (.var s)) (.eq (.var pL) (.var p))
      (.eq (.var vsL) (.var vs)) (.eq (.var mdL) (.var md))
      (.eq (dfsShiftPack spec rT maskT (.var sL) (.var pL) (.var vsL) (.var mdL))
           (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md)))
      rfl rfl rfl rfl rfl
      (fun _ _ h1 h2 h3 h4 => by
        dsimp only [satArithAtomP, dfsShiftPack, dfsPack,
          dfsShiftS, dfsShiftP, dfsShiftVS, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4])
      (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T tOutT
        (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md))) W_dfs)
    (v0_dfsCell_congrEq spec W_walk W_dfs
      mj0T (.add t0T (.var τ))
        (dfsShiftPack spec rT maskT (.var sL) (.var pL) (.var vsL) (.var mdL))
      mj0T tOutT
        (dfsShiftPack spec rT maskT (.var s) (.var p) (.var vs) (.var md)))
    (by v0m) ?_
  refine v0CutW (multiRunForm (walkJobSpec spec) W_walk)
    (v0_bothRuns_walk spec W_walk W_dfs) (by v0m) ?_
  exact v0WL (v0_dfsStepGood_shift spec W_walk W_dfs mj0T m0T rT mjrT effMrT maskT
    TInT (.var τ) TOutT tOutT (.var s) (.var p) (.var vs) (.var md) (.var d) (.var mc))
    (by v0m)

/-! ## Section 3: Root Push, 6 Sibling Advances, Final Gate Pop, & `v0_dfsRunGood_internal` -/

/-- Root walk-halts and `(m0, j0)` lookup at `q = 1 + 0` for `mj0 = bfvCellIdx spec m0 j0`. -/
def v0_dfsLookupMJ_rootCell (spec : BFVSpec) (W_walk W_dfs m0 j0 : Nat) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero spec.aTerm, .lt (.var m0) (bfvTwoA spec), .lt (.var j0) spec.wTerm]
      [.and (walkHaltsForm spec W_walk (bfvCellIdx spec m0 j0) (.add .one .zero) .zero
              (bfvCellIdx spec m0 j0))
            (dfsLookupMJ spec W_walk (bfvCellIdx spec m0 j0) (.add .one .zero) (.var m0) (.var j0))] := by
  let mj0 := bfvCellIdx spec m0 j0
  refine v0CutW (.lt mj0 (walkM spec)) (v0_pair_lt (.var m0) (.var j0) (bfvTwoA spec) spec.wTerm)
    (by v0m) ?_
  refine v0Cut1 (.lt (.add .one .zero) (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt (.add .one .zero) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (multiRunForm (walkJobSpec spec) W_walk)
    (v0_bothRuns_walk spec W_walk W_dfs) (by v0m) ?_
  refine v0LetTerm mj0 (max (bfvBMax spec) mj0.maxVar + 1) fun mjV _ => ?_
  refine v0Cut1 (.lt (.var mjV) (walkM spec))
    (v0Arith2 (.eq (.var mjV) mj0) (.lt mj0 (walkM spec)) (.lt (.var mjV) (walkM spec))
      rfl rfl rfl (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (walkHaltsForm spec W_walk (.var mjV) .one .zero (.var mjV))
    (v0_walkHalts_root spec W_walk mjV) (by v0m) ?_
  let A0 : List SigmaB0Form := [.eq (.var mjV) mj0]
  have hA0 : ∀ γ ∈ A0, γ.isArithAtom = true := fun γ hγ => by
    rcases List.mem_singleton.mp hγ with rfl; rfl
  have hWH : V0ExtProof (A0 ++ [walkHaltsForm spec W_walk (.var mjV) .one .zero (.var mjV)])
      [walkHaltsForm spec W_walk mj0 (.add .one .zero) .zero mj0] :=
    (v0ShapeEqCond A0 hA0
      (walkHaltsForm spec W_walk (.var mjV) .one .zero (.var mjV))
      (walkHaltsForm spec W_walk mj0 (.add .one .zero) .zero mj0)
      (sameArithShapeEnv_walkHalts spec W_walk
        (fun _ _ _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _)))
        (fun _ _ _ => rfl)
        (fun _ _ _ => rfl)
        (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _))))).1
  refine v0CutW (walkHaltsForm spec W_walk mj0 (.add .one .zero) .zero mj0) hWH (by v0m) ?_
  refine v0Cut1 (.le .zero (walkS spec))
    (v0WL (v0ArithTrue (.le .zero (walkS spec)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0CutW (posMJForm spec W_walk mj0 (.add .one .zero) mj0)
    (v0_walkHalts_to_posMJ spec W_walk mj0 (.add .one .zero) .zero mj0) (by v0m) ?_
  refine v0Cut1 (.eq mj0 (.add (.mul (.var m0) spec.wTerm) (.var j0)))
    (v0WL (v0ArithTrue (.eq mj0 (.add (.mul (.var m0) spec.wTerm) (.var j0))) rfl
      fun _ _ => by simp [satArithAtom, mj0, bfvCellIdx]) v0MemNil) ?_
  refine v0CutW (dfsLookupMJ spec W_walk mj0 (.add .one .zero) (.var m0) (.var j0))
    (v0_dfsLookupMJ_intro spec W_walk mj0 (.add .one .zero) (.var m0) (.var j0) mj0) (by v0m) ?_
  exact .andR _ _
    (v0W (.ax (walkHaltsForm spec W_walk mj0 (.add .one .zero) .zero mj0)) (by v0m) (by v0m))
    (v0W (.ax (dfsLookupMJ spec W_walk mj0 (.add .one .zero) (.var m0) (.var j0))) (by v0m) (by v0m))

/-- Root-endpoint `dfsStepGoodAt` helper at `(1, 0, 0, modeT)` (covers both `τ = 0` and `τ = TOutT`). -/
def v0_dfsStepGoodAt_rootEndpoint (spec : BFVSpec) (W_walk W_dfs m0 j0 : Nat)
    (TOutT τT modeT : NumTerm) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero (.var m0), .lt (.var m0) spec.aTerm, .lt (.var j0) spec.wTerm,
      .lt modeT (numConst 3),
      .imp (.lt τT TOutT) (.eq modeT .zero),
      .mem ((dfsJobSpec spec W_walk).cellIdx (bfvCellIdx spec m0 j0) τT
        (dfsPack spec .one .zero .zero modeT)) W_dfs]
      [dfsStepGoodAt spec W_walk W_dfs (bfvCellIdx spec m0 j0) (.var m0) TOutT τT] := by
  let mj0 := bfvCellIdx spec m0 j0
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var m0) (bfvTwoA spec))
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt (.var m0) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt mj0 (walkM spec)) (v0_pair_lt (.var m0) (.var j0) (bfvTwoA spec) spec.wTerm)
    (by v0m) ?_
  refine v0CutW (.and (walkHaltsForm spec W_walk mj0 (.add .one .zero) .zero mj0)
      (dfsLookupMJ spec W_walk mj0 (.add .one .zero) (.var m0) (.var j0)))
    (v0_dfsLookupMJ_rootCell spec W_walk W_dfs m0 j0) (by v0m) ?_
  refine v0AndL _ _ ?_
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
  refine v0Cut1 (.lt .zero (walkS spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt .zero (walkS spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, walkS, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (dfsStepGoodCore spec W_walk W_dfs mj0 (.var m0) TOutT τT
      .one .zero .zero modeT .zero mj0)
    (.andR _ _
      (v0W (.ax _) (by v0m) (by v0m))
      (.andR _ _
        (.andR _ _
          (v0WL (v0ArithTrue (.le .one .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
          (.andR _ _
            (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
            (v0WL (v0ArithTrue (.lt .zero (dfsCube .one)) rfl
              fun _ _ => by simp [satArithAtom, dfsCube]) v0MemNil)))
        (.andR _ _
          (.orR₁ _ _ (v0WL (v0ArithTrue (.eq .one .one) rfl fun _ _ => by simp [satArithAtom])
            v0MemNil))
          (.andR _ _
            (v0Arith1 (.lt (.var m0) spec.aTerm)
              (.le (.mul .one (dfsCube (.var m0))) (.mul (numConst 8) (dfsCube spec.aTerm)))
              rfl rfl
              (fun ρ L h1 => by
                dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 ⊢
                simp only [evalLen_numConst]
                have hm : ρ m0 ≤ spec.aTerm.evalLen ρ L := by omega
                have hc := Nat.mul_le_mul hm (Nat.mul_le_mul hm hm)
                omega)
              (by v0m) (by v0m))
            (.andR _ _
              (v0ImpR _ _ (.orR₁ _ _
                (v0WL (Γ := [.imp (.lt τT TOutT) (.eq modeT .zero), .lt τT TOutT])
                  (v0ImpL _ _ (v0W (.ax (.lt τT TOutT)) (by v0m) (by v0m))
                    (v0W (.ax (.eq modeT .zero)) (by v0m) (by v0m)))
                  (by v0m))))
              (.andR _ _
                (v0Arith1 (.lt (.var m0) spec.aTerm)
                  (.le (.add .zero (.var m0)) (bfvTwoA spec)) rfl rfl
                  (fun _ _ h1 => by
                    dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
                  (by v0m) (by v0m))
                (v0W (.ax (walkHaltsForm spec W_walk mj0 (.add .one .zero) .zero mj0))
                  (by v0m) (by v0m)))))))) ?_
  exact v0WL (v0_dfsStepGoodAt_intro spec W_walk W_dfs mj0 (.var m0) TOutT τT
    .one .zero .zero modeT .zero mj0) (by v0m)

/-- Initial downward push (`t = 0 -> t = 1`) at internal node `(m0, j0)` (`0 < m0 < a`). -/
def v0_dfs_internal_push (spec : BFVSpec) (W_walk W_dfs m0 j0 : Nat) (TOutT : NumTerm)
    (hm0 : bfvBMax spec < m0) (hj0 : m0 < j0) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero (.var m0), .lt (.var m0) spec.aTerm, .lt (.var j0) spec.wTerm]
      [.and (.mem ((dfsJobSpec spec W_walk).cellIdx (bfvCellIdx spec m0 j0) .one
              (dfsPack spec (numConst 8) .zero .zero .zero)) W_dfs)
            (dfsStepGoodAt spec W_walk W_dfs (bfvCellIdx spec m0 j0) (.var m0) TOutT .zero)] := by
  have hj0B : bfvBMax spec < j0 := by omega
  let mj0 := bfvCellIdx spec m0 j0
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var m0) (bfvTwoA spec))
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt (.var m0) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt mj0 (walkM spec)) (v0_pair_lt (.var m0) (.var j0) (bfvTwoA spec) spec.wTerm)
    (by v0m) ?_
  have hIn0 : V0ExtProof [bfvBothRuns spec W_walk W_dfs, .lt mj0 (walkM spec), .lt .zero spec.aTerm]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mj0 .zero (dfsPack spec .one .zero .zero .zero)) W_dfs] := by
    refine v0CutW (multiRunForm (dfsJobSpec spec W_walk) W_dfs)
      (v0_bothRuns_dfs spec W_walk W_dfs) (by v0m) ?_
    exact v0WL (v0_dfs_init_mem spec W_walk W_dfs mj0) (by v0m)
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 .zero
      (dfsPack spec .one .zero .zero .zero)) W_dfs) hIn0 (by v0m) ?_
  refine v0Cut1 (.lt .zero (numConst 3))
    (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine .andR _ _ ?_ (by
    refine v0Cut1 (.imp (.lt .zero TOutT) (.eq .zero .zero))
      (v0ImpR _ _ (v0WL (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)) ?_
    exact v0WL (v0_dfsStepGoodAt_rootEndpoint spec W_walk W_dfs m0 j0 TOutT .zero .zero) (by v0m))
  refine v0CutW (.and (walkHaltsForm spec W_walk mj0 (.add .one .zero) .zero mj0)
      (dfsLookupMJ spec W_walk mj0 (.add .one .zero) (.var m0) (.var j0)))
    (v0_dfsLookupMJ_rootCell spec W_walk W_dfs m0 j0) (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0Cut1 (.lt (.mul (numConst 8) .one) (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt (.mul (numConst 8) .one) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.add .one .zero) (walkQ spec))
    (v0Arith1 (.lt (.mul (numConst 8) .one) (walkQ spec)) (.lt (.add .one .zero) (walkQ spec))
      rfl rfl (fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0Arith1 (.lt (.add .one .zero) (walkQ spec)) (.lt .one (walkQ spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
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
  let u0 := dfsPack spec .one .zero .zero .zero
  let v1 := dfsPack spec (numConst 8) .zero .zero .zero
  refine v0Cut1 (dfsDownMJBody spec W_walk mj0 u0 v1 .one .zero .zero m0 j0)
    (.andR _ _
      (v0W (.ax (dfsLookupMJ spec W_walk mj0 (.add .one .zero) (.var m0) (.var j0))) (by v0m) (by v0m))
      (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
        (.andR _ _
          (v0W (.ax (.lt .zero (.var m0))) (by v0m) (by v0m))
          (v0W (.ax (.lt (.var m0) spec.aTerm)) (by v0m) (by v0m)))
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (.lt (.mul (numConst 8) .one) (walkQ spec))) (by v0m) (by v0m))
          (v0WL (v0ArithTrue (.eq v1 (dfsPack spec (.mul (numConst 8) .one) .zero .zero .zero)) rfl
            fun _ _ => by
              dsimp only [satArithAtom, v1, dfsPack, NumTerm.evalLen]
              simp only [evalLen_numConst]; decide +revert) v0MemNil))))))) ?_
  refine v0CutW (dfsDownAt spec W_walk mj0 u0 v1 .one .zero .zero)
    (v0_dfsDownAt_intro_active spec W_walk mj0 u0 v1 .one .zero .zero m0 j0 hm0 hj0B) (by v0m) ?_
  refine v0Cut1 (dfsStepInnerCase spec W_walk mj0 u0 v1 .one .zero .zero .zero)
    (.andR _ _
      (v0WL (v0ArithTrue (.eq u0 u0) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
      (.orR₁ _ _ (.andR _ _
        (v0WL (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
        (v0W (.ax (dfsDownAt spec W_walk mj0 u0 v1 .one .zero .zero)) (by v0m) (by v0m))))) ?_
  refine v0CutW (dfsStepActive spec W_walk mj0 u0 v1)
    (v0_dfsStepActive_intro spec W_walk mj0 u0 v1 .one .zero .zero .zero) (by v0m) ?_
  refine v0Cut1 (.lt (numConst 8) (walkQ spec))
    (v0Arith1 (.lt (.mul (numConst 8) .one) (walkQ spec)) (.lt (numConst 8) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt u0 (dfsV spec)) (v0_dfsPack_lt spec .one .zero .zero .zero) (by v0m) ?_
  refine v0CutW (.lt v1 (dfsV spec)) (v0_dfsPack_lt spec (numConst 8) .zero .zero .zero) (by v0m) ?_
  refine v0Cut1 (.lt .zero (dfsS spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt .zero (dfsS spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsS, dfsCube, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  have hStep0 : V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt mj0 (walkM spec), .lt .zero (dfsS spec), .lt u0 (dfsV spec), .lt v1 (dfsV spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0 .zero u0) W_dfs,
      dfsStepActive spec W_walk mj0 u0 v1]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mj0 (.add .zero .one) v1) W_dfs] :=
    v0AndL _ _ (v0_dfs_step_fwd spec W_walk W_dfs mj0 .zero u0 v1)
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 (.add .zero .one) v1) W_dfs)
    hStep0 (by v0m) ?_
  refine v0Cut1 (.eq mj0 mj0)
    (v0WL (v0ArithTrue (.eq mj0 mj0) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq (.add .zero .one) .one)
    (v0WL (v0ArithTrue (.eq (.add .zero .one) .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq v1 v1)
    (v0WL (v0ArithTrue (.eq v1 v1) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 .one v1) W_dfs)
    (v0_dfsCell_congrEq spec W_walk W_dfs mj0 (.add .zero .one) v1 mj0 .one v1) (by v0m) ?_
  exact v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 .one v1) W_dfs))
    (v0MemCons (.head _) v0MemNil) (by v0m)

/-- Proves `maskAddModeForm` for `rmT = 1 + bT` (`bT < 2`) at bit position `r : Fin 7`. -/
def v0_maskAddMode_bit (r : Fin 7) (rmT maskT bT : NumTerm) :
    V0ExtProof [.lt bT (numConst 2), .eq rmT (.add .one bT)]
      [maskAddModeForm rmT (numConst r.val) maskT
        (.add maskT (.mul (numConst (2 ^ r.val)) bT))] := by
  let nextM := NumTerm.add maskT (.mul (numConst (2 ^ r.val)) bT)
  refine v0ArithOr (.eq bT .zero) (.le .one bT) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      by_cases h : bT.evalLen ρ L = 0
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true (by omega))) ?_ ?_
  · exact .orR₁ _ _ (.andR _ _
      (v0Arith2 (.eq bT .zero) (.eq rmT (.add .one bT)) (.eq rmT .one) rfl rfl rfl
        (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m))
      (v0Arith1 (.eq bT .zero) (.eq nextM maskT) rfl rfl
        (fun _ _ h1 => by dsimp only [satArithAtomP, nextM, NumTerm.evalLen] at h1 ⊢; rw [h1]; simp)
        (by v0m) (by v0m)))
  · exact .orR₂ _ _ (.andR _ _
      (v0Arith3 (.le .one bT) (.lt bT (numConst 2)) (.eq rmT (.add .one bT))
        (.eq rmT (numConst 2)) rfl rfl rfl rfl
        (fun ρ L h1 h2 h3 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
          simp only [evalLen_numConst] at h2 ⊢; omega)
        (by v0m) (by v0m) (by v0m) (by v0m))
      (.orR₂ _ _ (v0_tapOr7_intro
        (fun r' => .and (.eq (numConst r.val) (numConst r'.val))
                        (.eq nextM (.add maskT (numConst (2 ^ r'.val))))) r
        (.andR _ _
          (v0WL (v0ArithTrue (.eq (numConst r.val) (numConst r.val)) rfl
            fun _ _ => by simp [satArithAtom]) v0MemNil)
          (v0Arith2 (.le .one bT) (.lt bT (numConst 2))
            (.eq nextM (.add maskT (numConst (2 ^ r.val)))) rfl rfl rfl
            (fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, nextM, NumTerm.evalLen] at h1 h2 ⊢
              simp only [evalLen_numConst] at h2 ⊢
              have hb : bT.evalLen ρ L = 1 := by omega
              rw [hb]; omega)
            (by v0m) (by v0m) (by v0m))))))

/-- Generic sibling advance (`r < 6`): transfers outer `(8, r, maskT, 0)` at `t0T` plus child `r`'s
`dfsRunGoodForm` (`rmT = 1 + bT`) to outer `(8, r + 1, maskT + 2^r * bT, 0)` at `(t0T + TInT) + 1`. -/
def v0_dfs_sibling_end (spec : BFVSpec) (W_walk W_dfs m0 : Nat) (r : Fin 7) (hr6 : r.val < 6)
    (mj0T mjrT effMrT maskT t0T TInT rmT bT : NumTerm) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero (.var m0), .lt (.var m0) spec.aTerm, .lt mj0T (walkM spec),
      .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T (numConst r.val) mjrT,
      .le (.add (.var m0) (.var m0)) effMrT,
      .lt maskT (numConst (2 ^ r.val)),
      .lt bT (numConst 2), .eq rmT (.add .one bT),
      dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT rmT,
      .lt (.add t0T TInT) (dfsS spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T t0T
        (dfsPack spec (numConst 8) (numConst r.val) maskT .zero)) W_dfs]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add (.add t0T TInT) .one)
        (dfsPack spec (numConst 8) (numConst (r.val + 1))
          (.add maskT (.mul (numConst (2 ^ r.val)) bT)) .zero)) W_dfs] := by
  let nextM := NumTerm.add maskT (.mul (numConst (2 ^ r.val)) bT)
  let tEnd := NumTerm.add t0T TInT
  let uEnd := dfsPack spec (numConst 8) (numConst r.val) maskT rmT
  let vNext := dfsPack spec (numConst 8) (numConst (r.val + 1)) nextM .zero
  have hrPow : 2 ^ r.val ≤ 32 := by
    match r, hr6 with
    | ⟨0, _⟩, _ | ⟨1, _⟩, _ | ⟨2, _⟩, _ | ⟨3, _⟩, _ | ⟨4, _⟩, _ | ⟨5, _⟩, _ => simp
  refine v0Cut1 (.lt (numConst r.val) (numConst 8))
    (v0WL (v0ArithTrue (.lt (numConst r.val) (numConst 8)) rfl fun _ _ => by
      simp only [satArithAtom, evalLen_numConst]; exact decide_eq_true (by omega)) v0MemNil) ?_
  refine v0Cut1 (.lt maskT (numConst 512))
    (v0Arith1 (.lt maskT (numConst (2 ^ r.val))) (.lt maskT (numConst 512)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt nextM (numConst (2 ^ (r.val + 1))))
    (v0Arith2 (.lt maskT (numConst (2 ^ r.val))) (.lt bT (numConst 2))
      (.lt nextM (numConst (2 ^ (r.val + 1)))) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, nextM, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 h2 ⊢
        have hb1 : bT.evalLen ρ L ≤ 1 := by omega
        have hmul := Nat.mul_le_mul_left (2 ^ r.val) hb1
        have hp2 : 2 ^ (r.val + 1) = 2 ^ r.val + 2 ^ r.val := by rw [Nat.pow_succ]; omega
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt nextM (numConst 512))
    (v0Arith1 (.lt nextM (numConst (2 ^ (r.val + 1)))) (.lt nextM (numConst 512)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢
        have hp64 : 2 ^ (r.val + 1) ≤ 64 := by rw [Nat.pow_succ]; omega
        omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt nextM (numConst 1024))
    (v0Arith1 (.lt nextM (numConst (2 ^ (r.val + 1)))) (.lt nextM (numConst 1024)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢
        have hp64 : 2 ^ (r.val + 1) ≤ 64 := by rw [Nat.pow_succ]; omega
        omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le tEnd (dfsS spec))
    (v0Arith1 (.lt tEnd (dfsS spec)) (.le tEnd (dfsS spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  -- Outer reaches `uEnd` at `tEnd` via `v0_dfs_lockstep_end`
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0T tEnd uEnd) W_dfs)
    (v0_dfs_lockstep_end spec W_walk W_dfs mj0T (.var m0) (numConst r.val) mjrT effMrT
      maskT t0T TInT rmT) (by v0m) ?_
  -- Bounds for `v0_dfsUpDecomp_intro`, `v0_dfsUpAt_intro_active`, `v0_dfsStepActive_intro`
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (numConst 8) (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt (numConst 8) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0Arith1 (.lt (numConst 8) (walkQ spec)) (.lt .one (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (walkQ spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (walkQ spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (numConst r.val) (walkQ spec))
    (v0Arith2 (.lt (numConst r.val) (numConst 8)) (.lt (numConst 8) (walkQ spec))
      (.lt (numConst r.val) (walkQ spec)) rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (numConst (r.val + 1)) (walkQ spec))
    (v0Arith1 (.lt (numConst 8) (walkQ spec)) (.lt (numConst (r.val + 1)) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt maskT (dfsCube (numConst 8)))
    (v0Arith1 (.lt maskT (numConst (2 ^ r.val))) (.lt maskT (dfsCube (numConst 8))) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt maskT (dfsQ3 spec))
    (v0Arith2 (.lt maskT (dfsCube (numConst 8))) (.lt (numConst 8) (walkQ spec))
      (.lt maskT (dfsQ3 spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
        have := Nat.mul_le_mul (Nat.le_of_lt h2)
          (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt nextM (dfsQ3 spec))
    (v0Arith2 (.lt nextM (numConst (2 ^ (r.val + 1)))) (.lt (numConst 8) (walkQ spec))
      (.lt nextM (dfsQ3 spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 h2
        have hp64 : 2 ^ (r.val + 1) ≤ 64 := by rw [Nat.pow_succ]; omega
        have := Nat.mul_le_mul (Nat.le_of_lt h2)
          (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (dfsQ3 spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (dfsQ3 spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsQ3, NumTerm.evalLen] at h1 ⊢
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero rmT)
    (v0Arith1 (.eq rmT (.add .one bT)) (.lt .zero rmT) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt rmT (numConst 3))
    (v0Arith2 (.lt bT (numConst 2)) (.eq rmT (.add .one bT)) (.lt rmT (numConst 3)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (numConst 3))
    (v0WL (v0ArithTrue (.lt .zero (numConst 3)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0CutW (maskAddModeForm rmT (numConst r.val) maskT nextM)
    (v0_maskAddMode_bit r rmT maskT bT) (by v0m) ?_
  -- `dfsUpDecompForm` at `(8, r, maskT, rmT, 1, r, 0, nextM, 0)` with `om = maskT`
  refine v0Cut1 (.eq (numConst 8) (.mul .one (numConst 8)))
    (v0WL (v0ArithTrue (.eq (numConst 8) (.mul .one (numConst 8))) rfl
      fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) v0MemNil) ?_
  refine v0Cut1 (.lt .zero .one)
    (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq (numConst r.val) (.add (.mul (numConst r.val) .one) .zero))
    (v0WL (v0ArithTrue (.eq (numConst r.val) (.add (.mul (numConst r.val) .one) .zero)) rfl
      fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) v0MemNil) ?_
  refine v0Cut1 (.lt .zero (dfsCube .one))
    (v0WL (v0ArithTrue (.lt .zero (dfsCube .one)) rfl
      fun _ _ => by simp [satArithAtom, dfsCube]) v0MemNil) ?_
  refine v0Cut1 (.eq maskT (.add (.mul maskT (dfsCube .one)) .zero))
    (v0WL (v0ArithTrue (.eq maskT (.add (.mul maskT (dfsCube .one)) .zero)) rfl
      fun _ _ => by simp [satArithAtom, dfsCube, NumTerm.evalLen]) v0MemNil) ?_
  refine v0CutW (dfsUpDecompForm (numConst 8) (numConst r.val) maskT rmT
        .one (numConst r.val) .zero nextM .zero)
    (v0_dfsUpDecomp_intro (numConst 8) (numConst r.val) maskT rmT
      .one (numConst r.val) .zero nextM .zero maskT) (by v0m) ?_
  refine v0Cut1 (.lt .one (numConst 8))
    (v0WL (v0ArithTrue (.lt .one (numConst 8)) rfl
      fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (dfsUpInnerBody spec W_walk mj0T uEnd vNext
      (numConst 8) (numConst r.val) maskT rmT .one (numConst r.val) .zero nextM .zero)
    (.andR _ _
      (v0W (.ax (dfsUpDecompForm (numConst 8) (numConst r.val) maskT rmT
        .one (numConst r.val) .zero nextM .zero))
        (v0MemCons (.tail _ (.head _)) v0MemNil) (by v0m))
      (.orR₁ _ _ (.andR _ _
        (v0WL (v0ArithTrue (.lt (numConst r.val) (numConst 6)) rfl fun _ _ => by
          simp only [satArithAtom, evalLen_numConst]; exact decide_eq_true hr6) v0MemNil)
        (.orR₁ _ _ (.andR _ _
          (v0W (.ax (.lt nextM (numConst 512)))
            (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (.tail _ (.head _))))))))))))))))))))))))) v0MemNil)
            (by v0m))
          (v0WL (v0ArithTrue (.eq vNext (dfsPack spec (numConst 8) (.add (numConst r.val) .one)
              (.add (.mul nextM (dfsCube .one)) .zero) .zero)) rfl
            fun _ _ => by
              dsimp only [satArithAtom, vNext, dfsPack, dfsCube, NumTerm.evalLen]
              simp only [evalLen_numConst]; exact decide_eq_true (by simp)) v0MemNil)))))) ?_
  -- Put `.lt nextM (numConst 1024)` right at head before `v0_dfsUpAt_intro_active`!
  refine v0Cut1 (.lt nextM (numConst 1024))
    (v0Arith1 (.lt nextM (numConst (2 ^ (r.val + 1)))) (.lt nextM (numConst 1024)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢
        have hp64 : 2 ^ (r.val + 1) ≤ 64 := by rw [Nat.pow_succ]; omega
        omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (dfsUpAt spec W_walk mj0T uEnd vNext (numConst 8) (numConst r.val) maskT rmT)
    (v0_dfsUpAt_intro_active spec W_walk mj0T uEnd vNext
      (numConst 8) (numConst r.val) maskT rmT .one (numConst r.val) .zero nextM .zero)
    (by v0m) ?_
  refine v0Cut1 (dfsStepInnerCase spec W_walk mj0T uEnd vNext
      (numConst 8) (numConst r.val) maskT rmT)
    (.andR _ _
      (v0WL (v0ArithTrue (.eq uEnd uEnd) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
      (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.lt .zero rmT)) (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax (.lt .one (numConst 8))) (by v0m) (by v0m))
          (v0W (.ax (dfsUpAt spec W_walk mj0T uEnd vNext (numConst 8) (numConst r.val) maskT rmT))
            (by v0m) (by v0m))))))) ?_
  refine v0CutW (dfsStepActive spec W_walk mj0T uEnd vNext)
    (v0_dfsStepActive_intro spec W_walk mj0T uEnd vNext
      (numConst 8) (numConst r.val) maskT rmT) (by v0m) ?_
  refine v0CutW (.lt uEnd (dfsV spec))
    (v0_dfsPack_lt spec (numConst 8) (numConst r.val) maskT rmT) (by v0m) ?_
  refine v0CutW (.lt vNext (dfsV spec))
    (v0_dfsPack_lt spec (numConst 8) (numConst (r.val + 1)) nextM .zero) (by v0m) ?_
  have hStepR : V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt mj0T (walkM spec), .lt tEnd (dfsS spec), .lt uEnd (dfsV spec), .lt vNext (dfsV spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T tEnd uEnd) W_dfs,
      dfsStepActive spec W_walk mj0T uEnd vNext]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mj0T (.add tEnd .one) vNext) W_dfs] :=
    v0AndL _ _ (v0_dfs_step_fwd spec W_walk W_dfs mj0T tEnd uEnd vNext)
  exact v0WL hStepR (by v0m)

/-- Extends `∀ τ < t0T, dfsStepGoodAt` to `∀ τ < (t0T + TInT) + 1, dfsStepGoodAt` across child `r`. -/
def v0_dfs_sibling_stepGood (spec : BFVSpec) (W_walk W_dfs m0 : Nat) (r : Fin 7)
    (mj0T mjrT effMrT maskT t0T TInT rmT TOutT τT : NumTerm) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero (.var m0), .lt (.var m0) spec.aTerm, .lt mj0T (walkM spec),
      .lt mjrT (walkM spec),
      bfvTapDestForm spec mj0T (numConst r.val) mjrT,
      .le (.add (.var m0) (.var m0)) effMrT,
      .lt maskT (numConst (2 ^ r.val)),
      dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT rmT,
      .le (.add t0T TInT) (dfsS spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0T t0T
        (dfsPack spec (numConst 8) (numConst r.val) maskT .zero)) W_dfs,
      .imp (.lt τT t0T) (dfsStepGoodAt spec W_walk W_dfs mj0T (.var m0) TOutT τT),
      .lt τT (.add (.add t0T TInT) .one)]
      [dfsStepGoodAt spec W_walk W_dfs mj0T (.var m0) TOutT τT] := by
  have hrPow : 2 ^ r.val ≤ 64 := by
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => simp
  refine v0ArithOr (.lt τT t0T) (.le t0T τT) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom]
      exact (Nat.lt_or_ge (τT.evalLen ρ L) (t0T.evalLen ρ L)).imp decide_eq_true decide_eq_true) ?_ ?_
  · exact v0WL (v0ImpL (Γ := [.lt τT t0T]) (.lt τT t0T)
      (dfsStepGoodAt spec W_walk W_dfs mj0T (.var m0) TOutT τT)
      (v0W (.ax (.lt τT t0T)) (by v0m) (by v0m))
      (v0W (.ax (dfsStepGoodAt spec W_walk W_dfs mj0T (.var m0) TOutT τT)) (by v0m) (by v0m))) (by v0m)
  · refine v0Cut1 (.lt (numConst r.val) (numConst 8))
      (v0WL (v0ArithTrue (.lt (numConst r.val) (numConst 8)) rfl fun _ _ => by
        simp only [satArithAtom, evalLen_numConst]; exact decide_eq_true (by omega)) v0MemNil) ?_
    refine v0Cut1 (.lt maskT (numConst 512))
      (v0Arith1 (.lt maskT (numConst (2 ^ r.val))) (.lt maskT (numConst 512)) rfl rfl
        (fun ρ L h1 => by
          dsimp only [satArithAtomP] at h1 ⊢
          simp only [evalLen_numConst] at h1 ⊢; omega)
        (by v0m) (by v0m)) ?_
    refine v0Cut1 (.le τT (.add t0T TInT))
      (v0Arith1 (.lt τT (.add (.add t0T TInT) .one)) (.le τT (.add t0T TInT)) rfl rfl
        (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (by v0m) (by v0m)) ?_
    exact v0WL (v0_dfs_lockstep_stepGood spec W_walk W_dfs mj0T (.var m0) (numConst r.val)
      mjrT effMrT maskT t0T TInT rmT TOutT τT) (by v0m)

/-- Final `r = 6` pop step (`t6 + T6 -> (t6 + T6) + 1`): evaluates `dfsGateForm spec m0 j0 mask7`
and steps outer `DFS(mj0)` to `(1, 0, 0, rmOut)` where `rmOut = 2` iff `dfsGateForm` holds. -/
def v0_dfs_final_pop_end (spec : BFVSpec) (W_walk W_dfs m0 j0 : Nat)
    (mj6T effM6T mask6T t6T T6T rm6T b6T rmOutT : NumTerm)
    (hm0 : bfvBMax spec < m0) (hj0 : m0 < j0) :
    V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt .zero (.var m0), .lt (.var m0) spec.aTerm, .lt (.var j0) spec.wTerm,
      .lt mj6T (walkM spec),
      bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst 6) mj6T,
      .le (.add (.var m0) (.var m0)) effM6T,
      .lt mask6T (numConst 64),
      .lt b6T (numConst 2), .eq rm6T (.add .one b6T),
      dfsRunGoodForm spec W_walk W_dfs mj6T effM6T T6T rm6T,
      .lt (.add t6T T6T) (dfsS spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx (bfvCellIdx spec m0 j0) t6T
        (dfsPack spec (numConst 8) (numConst 6) mask6T .zero)) W_dfs,
      .or (.and (dfsGateForm spec m0 j0 (.add mask6T (.mul (numConst 64) b6T)))
                (.eq rmOutT (numConst 2)))
          (.and (.neg (dfsGateForm spec m0 j0 (.add mask6T (.mul (numConst 64) b6T))))
                (.eq rmOutT .one))]
      [.mem ((dfsJobSpec spec W_walk).cellIdx (bfvCellIdx spec m0 j0) (.add (.add t6T T6T) .one)
        (dfsPack spec .one .zero .zero rmOutT)) W_dfs] := by
  have hj0B : bfvBMax spec < j0 := by omega
  let mj0 := bfvCellIdx spec m0 j0
  let mask7 := NumTerm.add mask6T (.mul (numConst 64) b6T)
  let tEnd := NumTerm.add t6T T6T
  let uEnd := dfsPack spec (numConst 8) (numConst 6) mask6T rm6T
  let vOut := dfsPack spec .one .zero .zero rmOutT
  refine v0Cut1 (.lt .zero spec.aTerm)
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt .zero spec.aTerm) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var m0) (bfvTwoA spec))
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt (.var m0) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt mj0 (walkM spec)) (v0_pair_lt (.var m0) (.var j0) (bfvTwoA spec) spec.wTerm)
    (by v0m) ?_
  refine v0Cut1 (.lt (numConst 6) (numConst 8))
    (v0WL (v0ArithTrue (.lt (numConst 6) (numConst 8)) rfl
      fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.lt mask6T (numConst 512))
    (v0Arith1 (.lt mask6T (numConst 64)) (.lt mask6T (numConst 512)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le tEnd (dfsS spec))
    (v0Arith1 (.lt tEnd (dfsS spec)) (.le tEnd (dfsS spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 tEnd uEnd) W_dfs)
    (v0_dfs_lockstep_end spec W_walk W_dfs mj0 (.var m0) (numConst 6) mj6T effM6T
      mask6T t6T T6T rm6T) (by v0m) ?_
  refine v0CutW (.and (walkHaltsForm spec W_walk mj0 (.add .one .zero) .zero mj0)
      (dfsLookupMJ spec W_walk mj0 (.add .one .zero) (.var m0) (.var j0)))
    (v0_dfsLookupMJ_rootCell spec W_walk W_dfs m0 j0) (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0Cut1 (.lt (numConst 8) (walkQ spec))
    (v0Arith1 (.lt .zero spec.aTerm) (.lt (numConst 8) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, walkQ, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst]
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .one (walkQ spec))
    (v0Arith1 (.lt (numConst 8) (walkQ spec)) (.lt .one (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (walkQ spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (walkQ spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (numConst 6) (walkQ spec))
    (v0Arith1 (.lt (numConst 8) (walkQ spec)) (.lt (numConst 6) (walkQ spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt mask6T (dfsCube (numConst 8)))
    (v0Arith1 (.lt mask6T (numConst 64)) (.lt mask6T (dfsCube (numConst 8))) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt mask6T (dfsQ3 spec))
    (v0Arith2 (.lt mask6T (dfsCube (numConst 8))) (.lt (numConst 8) (walkQ spec))
      (.lt mask6T (dfsQ3 spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, dfsQ3, NumTerm.evalLen] at h1 h2 ⊢
        have := Nat.mul_le_mul (Nat.le_of_lt h2)
          (Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h2))
        omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (dfsQ3 spec))
    (v0Arith1 (.lt .one (walkQ spec)) (.lt .zero (dfsQ3 spec)) rfl rfl
      (fun ρ L h1 => by
        dsimp only [satArithAtomP, dfsQ3, NumTerm.evalLen] at h1 ⊢
        have := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1); omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt .zero rm6T)
    (v0Arith1 (.eq rm6T (.add .one b6T)) (.lt .zero rm6T) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt rm6T (numConst 3))
    (v0Arith2 (.lt b6T (numConst 2)) (.eq rm6T (.add .one b6T)) (.lt rm6T (numConst 3)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0CutW (maskAddModeForm rm6T (numConst 6) mask6T mask7)
    (v0_maskAddMode_bit ⟨6, by omega⟩ rm6T mask6T b6T) (by v0m) ?_
  refine v0Cut1 (.eq (numConst 8) (.mul .one (numConst 8)))
    (v0WL (v0ArithTrue (.eq (numConst 8) (.mul .one (numConst 8))) rfl
      fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) v0MemNil) ?_
  refine v0Cut1 (.lt .zero .one)
    (v0WL (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.eq (numConst 6) (.add (.mul (numConst 6) .one) .zero))
    (v0WL (v0ArithTrue (.eq (numConst 6) (.add (.mul (numConst 6) .one) .zero)) rfl
      fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) v0MemNil) ?_
  refine v0Cut1 (.lt .zero (dfsCube .one))
    (v0WL (v0ArithTrue (.lt .zero (dfsCube .one)) rfl
      fun _ _ => by simp [satArithAtom, dfsCube]) v0MemNil) ?_
  refine v0Cut1 (.eq mask6T (.add (.mul mask6T (dfsCube .one)) .zero))
    (v0WL (v0ArithTrue (.eq mask6T (.add (.mul mask6T (dfsCube .one)) .zero)) rfl
      fun _ _ => by simp [satArithAtom, dfsCube, NumTerm.evalLen]) v0MemNil) ?_
  refine v0CutW (dfsUpDecompForm (numConst 8) (numConst 6) mask6T rm6T
        .one (numConst 6) .zero mask7 .zero)
    (v0_dfsUpDecomp_intro (numConst 8) (numConst 6) mask6T rm6T
      .one (numConst 6) .zero mask7 .zero mask6T) (by v0m) ?_
  -- Build `dfsPopGateMJBody` from the `.or` hypothesis on `(dfsGateForm, rmOutT)`!
  have hPopBody : V0ExtProof
      [.or (.and (dfsGateForm spec m0 j0 mask7) (.eq rmOutT (numConst 2)))
           (.and (.neg (dfsGateForm spec m0 j0 mask7)) (.eq rmOutT .one)),
       dfsLookupMJ spec W_walk mj0 (.add .one .zero) (.var m0) (.var j0)]
      [.and (.lt rmOutT (numConst 3))
            (dfsPopGateMJBody spec W_walk mj0 vOut .one .zero .zero mask7 m0 j0)] := by
    refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
    · exact .andR _ _
        (v0Arith1 (.eq rmOutT (numConst 2)) (.lt rmOutT (numConst 3)) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP] at h1 ⊢
            simp only [evalLen_numConst] at h1 ⊢; omega)
          (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax _) (by v0m) (by v0m))
          (.orR₁ _ _ (.andR _ _
            (v0W (.ax (dfsGateForm spec m0 j0 mask7)) (by v0m) (by v0m))
            (v0Arith1 (.eq rmOutT (numConst 2))
              (.eq vOut (dfsPack spec .one .zero .zero (numConst 2))) rfl rfl
              (fun _ _ h1 => by dsimp only [satArithAtomP, vOut, dfsPack, NumTerm.evalLen] at h1 ⊢; rw [h1])
              (by v0m) (by v0m)))))
    · exact .andR _ _
        (v0Arith1 (.eq rmOutT .one) (.lt rmOutT (numConst 3)) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
            simp only [evalLen_numConst]; omega)
          (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax _) (by v0m) (by v0m))
          (.orR₂ _ _ (.andR _ _
            (v0W (.ax (.neg (dfsGateForm spec m0 j0 mask7))) (by v0m) (by v0m))
            (v0Arith1 (.eq rmOutT .one)
              (.eq vOut (dfsPack spec .one .zero .zero .one)) rfl rfl
              (fun _ _ h1 => by dsimp only [satArithAtomP, vOut, dfsPack, NumTerm.evalLen] at h1 ⊢; rw [h1])
              (by v0m) (by v0m)))))
  refine v0CutW (.and (.lt rmOutT (numConst 3))
      (dfsPopGateMJBody spec W_walk mj0 vOut .one .zero .zero mask7 m0 j0))
    hPopBody (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0CutW (dfsPopGateAt spec W_walk mj0 vOut .one .zero .zero mask7)
    (v0_dfsPopGateAt_intro spec W_walk mj0 vOut .one .zero .zero mask7 m0 j0 hm0 hj0B)
    (by v0m) ?_
  refine v0Cut1 (.lt .one (numConst 8))
    (v0WL (v0ArithTrue (.lt .one (numConst 8)) rfl
      fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  refine v0Cut1 (.lt mask7 (numConst 1024))
    (v0Arith2 (.lt mask6T (numConst 64)) (.lt b6T (numConst 2))
      (.lt mask7 (numConst 1024)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, mask7, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 h2 ⊢; omega)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (dfsUpInnerBody spec W_walk mj0 uEnd vOut
      (numConst 8) (numConst 6) mask6T rm6T .one (numConst 6) .zero mask7 .zero)
    (.andR _ _
      (v0W (.ax (dfsUpDecompForm (numConst 8) (numConst 6) mask6T rm6T
        .one (numConst 6) .zero mask7 .zero)) (by v0m) (by v0m))
      (.orR₂ _ _ (.andR _ _
        (v0WL (v0ArithTrue (.le (numConst 6) (numConst 6)) rfl
          fun _ _ => by simp [satArithAtom]) v0MemNil)
        (v0W (.ax (dfsPopGateAt spec W_walk mj0 vOut .one .zero .zero mask7)) (by v0m) (by v0m))))) ?_
  refine v0CutW (dfsUpAt spec W_walk mj0 uEnd vOut (numConst 8) (numConst 6) mask6T rm6T)
    (v0_dfsUpAt_intro_active spec W_walk mj0 uEnd vOut
      (numConst 8) (numConst 6) mask6T rm6T .one (numConst 6) .zero mask7 .zero)
    (by v0m) ?_
  refine v0Cut1 (dfsStepInnerCase spec W_walk mj0 uEnd vOut
      (numConst 8) (numConst 6) mask6T rm6T)
    (.andR _ _
      (v0WL (v0ArithTrue (.eq uEnd uEnd) rfl fun _ _ => by simp [satArithAtom]) v0MemNil)
      (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
        (v0W (.ax (.lt .zero rm6T)) (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax (.lt .one (numConst 8))) (by v0m) (by v0m))
          (v0W (.ax (dfsUpAt spec W_walk mj0 uEnd vOut (numConst 8) (numConst 6) mask6T rm6T))
            (by v0m) (by v0m))))))) ?_
  refine v0CutW (dfsStepActive spec W_walk mj0 uEnd vOut)
    (v0_dfsStepActive_intro spec W_walk mj0 uEnd vOut
      (numConst 8) (numConst 6) mask6T rm6T) (by v0m) ?_
  refine v0CutW (.lt uEnd (dfsV spec))
    (v0_dfsPack_lt spec (numConst 8) (numConst 6) mask6T rm6T) (by v0m) ?_
  refine v0CutW (.lt vOut (dfsV spec))
    (v0_dfsPack_lt spec .one .zero .zero rmOutT) (by v0m) ?_
  have hStep6 : V0ExtProof [bfvBothRuns spec W_walk W_dfs,
      .lt mj0 (walkM spec), .lt tEnd (dfsS spec), .lt uEnd (dfsV spec), .lt vOut (dfsV spec),
      .mem ((dfsJobSpec spec W_walk).cellIdx mj0 tEnd uEnd) W_dfs,
      dfsStepActive spec W_walk mj0 uEnd vOut]
      [.mem ((dfsJobSpec spec W_walk).cellIdx mj0 (.add tEnd .one) vOut) W_dfs] :=
    v0AndL _ _ (v0_dfs_step_fwd spec W_walk W_dfs mj0 tEnd uEnd vOut)
  exact v0WL hStep6 (by v0m)

/-- Extracts `(1 ≤ T ∧ (T + 8) * (8 * m0^3) ≤ dfsS ∧ 1 ≤ rm ∧ rm < 3)` from child `dfsRunGoodForm`
when `2 * m0 ≤ effM`. -/
private def v0_child_time_bound (spec : BFVSpec) (W_walk W_dfs m0 : Nat)
    (mjrT effMrT TrT rmrT : NumTerm) :
    V0ExtProof [.le (.add (.var m0) (.var m0)) effMrT,
      dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TrT rmrT]
      [.and (.le (.mul (.add TrT (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0))))
              (dfsS spec))
            (.and (.le .one rmrT) (.lt rmrT (numConst 3)))] := by
  dsimp only [dfsRunGoodForm]
  refine v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))))
  refine v0AndL _ _ ?_
  exact .andR _ _
    (v0Arith2 (.le (.add (.var m0) (.var m0)) effMrT)
      (.le (.mul (.add TrT (numConst 8)) (dfsCube effMrT)) (dfsS spec))
      (.le (.mul (.add TrT (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h2 ⊢
        have hc : (ρ m0 + ρ m0) * ((ρ m0 + ρ m0) * (ρ m0 + ρ m0)) ≤
            effMrT.evalLen ρ L * (effMrT.evalLen ρ L * effMrT.evalLen ρ L) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
        have heq : 8 * (ρ m0 * (ρ m0 * ρ m0)) =
            (ρ m0 + ρ m0) * ((ρ m0 + ρ m0) * (ρ m0 + ρ m0)) := by ring_nf
        rw [← heq] at hc
        have hmul := Nat.mul_le_mul_left (TrT.evalLen ρ L + 8) hc
        omega)
      (by v0m) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.le .one rmrT)) (by v0m) (by v0m))
      (v0W (.ax (.lt rmrT (numConst 3))) (by v0m) (by v0m)))

/-- Complete 7-child internal-node `DFS` composition (`0 < m0 < a`, `j0 < W`):
given `dfsRunGoodForm` for all 7 child destinations `mj_0..mj_6` with `2 * m0 ≤ effM_r`,
introduces fresh `TOut` (`TOut < S_dfs + 1`), `rmOut` (`rmOut < 3`), and bit witnesses `b_0..b_6 < 2`
(`b_r = 1 ↔ rm_r = 2`) satisfying `dfsRunGoodForm` at `(m0 * W + j0, m0, TOut, rmOut)` and
`rmOut = 2 ↔ dfsGateForm spec m0 j0 (mask7Expr b_0 .. b_6)`. -/
def v0_dfsRunGood_internal {Γ Δ : List SigmaB0Form} (spec : BFVSpec) (W_walk W_dfs m0 j0 : Nat)
    (mj0T effM0T T0T rm0T mj1T effM1T T1T rm1T mj2T effM2T T2T rm2T
     mj3T effM3T T3T rm3T mj4T effM4T T4T rm4T mj5T effM5T T5T rm5T
     mj6T effM6T T6T rm6T : NumTerm) (bound : Nat)
    (hm0 : bfvBMax spec < m0) (hj0 : m0 < j0)
    (hRuns : bfvBothRuns spec W_walk W_dfs ∈ Γ)
    (hmPos : .lt .zero (.var m0) ∈ Γ)
    (hmLt : .lt (.var m0) spec.aTerm ∈ Γ)
    (hjLt : .lt (.var j0) spec.wTerm ∈ Γ)
    (hc0 : .lt mj0T (walkM spec) ∈ Γ ∧
           bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst 0) mj0T ∈ Γ ∧
           .le (.add (.var m0) (.var m0)) effM0T ∈ Γ ∧
           dfsRunGoodForm spec W_walk W_dfs mj0T effM0T T0T rm0T ∈ Γ)
    (hc1 : .lt mj1T (walkM spec) ∈ Γ ∧
           bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst 1) mj1T ∈ Γ ∧
           .le (.add (.var m0) (.var m0)) effM1T ∈ Γ ∧
           dfsRunGoodForm spec W_walk W_dfs mj1T effM1T T1T rm1T ∈ Γ)
    (hc2 : .lt mj2T (walkM spec) ∈ Γ ∧
           bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst 2) mj2T ∈ Γ ∧
           .le (.add (.var m0) (.var m0)) effM2T ∈ Γ ∧
           dfsRunGoodForm spec W_walk W_dfs mj2T effM2T T2T rm2T ∈ Γ)
    (hc3 : .lt mj3T (walkM spec) ∈ Γ ∧
           bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst 3) mj3T ∈ Γ ∧
           .le (.add (.var m0) (.var m0)) effM3T ∈ Γ ∧
           dfsRunGoodForm spec W_walk W_dfs mj3T effM3T T3T rm3T ∈ Γ)
    (hc4 : .lt mj4T (walkM spec) ∈ Γ ∧
           bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst 4) mj4T ∈ Γ ∧
           .le (.add (.var m0) (.var m0)) effM4T ∈ Γ ∧
           dfsRunGoodForm spec W_walk W_dfs mj4T effM4T T4T rm4T ∈ Γ)
    (hc5 : .lt mj5T (walkM spec) ∈ Γ ∧
           bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst 5) mj5T ∈ Γ ∧
           .le (.add (.var m0) (.var m0)) effM5T ∈ Γ ∧
           dfsRunGoodForm spec W_walk W_dfs mj5T effM5T T5T rm5T ∈ Γ)
    (hc6 : .lt mj6T (walkM spec) ∈ Γ ∧
           bfvTapDestForm spec (bfvCellIdx spec m0 j0) (numConst 6) mj6T ∈ Γ ∧
           .le (.add (.var m0) (.var m0)) effM6T ∈ Γ ∧
           dfsRunGoodForm spec W_walk W_dfs mj6T effM6T T6T rm6T ∈ Γ)
    (k : ∀ (b0 b1 b2 b3 b4 b5 b6 TOut rmOut : Nat),
      bound < b0 → b0 < b1 → b1 < b2 → b2 < b3 → b3 < b4 →
      b4 < b5 → b5 < b6 → b6 < TOut → TOut < rmOut →
      V0ExtProof (.lt (.var TOut) (.add (dfsS spec) .one) ::
        .lt (.var rmOut) (numConst 3) ::
        .lt (.var b0) (numConst 2) :: .lt (.var b1) (numConst 2) ::
        .lt (.var b2) (numConst 2) :: .lt (.var b3) (numConst 2) ::
        .lt (.var b4) (numConst 2) :: .lt (.var b5) (numConst 2) ::
        .lt (.var b6) (numConst 2) ::
        .eq rm0T (.add .one (.var b0)) :: .eq rm1T (.add .one (.var b1)) ::
        .eq rm2T (.add .one (.var b2)) :: .eq rm3T (.add .one (.var b3)) ::
        .eq rm4T (.add .one (.var b4)) :: .eq rm5T (.add .one (.var b5)) ::
        .eq rm6T (.add .one (.var b6)) ::
        .iff (.eq (.var rmOut) (numConst 2))
             (dfsGateForm spec m0 j0
               (mask7Expr (.var b0) (.var b1) (.var b2) (.var b3) (.var b4) (.var b5) (.var b6))) ::
        dfsRunGoodForm spec W_walk W_dfs (bfvCellIdx spec m0 j0) (.var m0) (.var TOut) (.var rmOut) ::
        Γ) Δ) :
    V0ExtProof Γ Δ := by
  -- Work inside the compact 32-element local context `ΓL` first, then weaken to `Γ` via `k`!
  let mj0 := bfvCellIdx spec m0 j0
  let t0 := NumTerm.one
  let t1 := NumTerm.add (.add t0 T0T) .one
  let t2 := NumTerm.add (.add t1 T1T) .one
  let t3 := NumTerm.add (.add t2 T2T) .one
  let t4 := NumTerm.add (.add t3 T3T) .one
  let t5 := NumTerm.add (.add t4 T4T) .one
  let t6 := NumTerm.add (.add t5 T5T) .one
  let TOutExpr := NumTerm.add (.add t6 T6T) .one
  -- Extract the 7 child time/mode bounds
  refine v0CutW _ (v0_child_time_bound spec W_walk W_dfs m0 mj0T effM0T T0T rm0T)
    (v0MemCons hc0.2.2.1 (v0MemCons hc0.2.2.2 v0MemNil)) (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  refine v0CutW _ (v0_child_time_bound spec W_walk W_dfs m0 mj1T effM1T T1T rm1T)
    (v0MemCons (.tail _ (.tail _ (.tail _ hc1.2.2.1)))
      (v0MemCons (.tail _ (.tail _ (.tail _ hc1.2.2.2))) v0MemNil))
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  refine v0CutW _ (v0_child_time_bound spec W_walk W_dfs m0 mj2T effM2T T2T rm2T)
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hc2.2.2.1))))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hc2.2.2.2)))))) v0MemNil))
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  refine v0CutW _ (v0_child_time_bound spec W_walk W_dfs m0 mj3T effM3T T3T rm3T)
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hc3.2.2.1)))))))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hc3.2.2.2)))))))))
        v0MemNil))
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  refine v0CutW _ (v0_child_time_bound spec W_walk W_dfs m0 mj4T effM4T T4T rm4T)
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ hc4.2.2.1))))))))))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ hc4.2.2.2)))))))))))) v0MemNil))
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  refine v0CutW _ (v0_child_time_bound spec W_walk W_dfs m0 mj5T effM5T T5T rm5T)
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hc5.2.2.1)))))))))))))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hc5.2.2.2))))))))))))))) v0MemNil))
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  refine v0CutW _ (v0_child_time_bound spec W_walk W_dfs m0 mj6T effM6T T6T rm6T)
    (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ hc6.2.2.1))))))))))))))))))
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ hc6.2.2.2)))))))))))))))))) v0MemNil))
    (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
  -- Prove `(TOutExpr + 8) * m0^3 ≤ dfsS spec` from the 7 child inequalities!
  have hSumTime : V0ExtProof
      [.le (.mul (.add T0T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
       .le (.mul (.add T1T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
       .le (.mul (.add T2T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
       .le (.mul (.add T3T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
       .le (.mul (.add T4T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
       .le (.mul (.add T5T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
       .le (.mul (.add T6T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec)]
      [.le (.mul (.add TOutExpr (numConst 8)) (dfsCube (.var m0))) (dfsS spec)] :=
    v0WR (V0ExtProof.basicArith
      (Γ := [.le (.mul (.add T0T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
             .le (.mul (.add T1T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
             .le (.mul (.add T2T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
             .le (.mul (.add T3T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
             .le (.mul (.add T4T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
             .le (.mul (.add T5T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec),
             .le (.mul (.add T6T (numConst 8)) (.mul (numConst 8) (dfsCube (.var m0)))) (dfsS spec)])
      (Δ := [.le (.mul (.add TOutExpr (numConst 8)) (dfsCube (.var m0))) (dfsS spec)])
      (fun φ hφ => by
        rcases List.mem_append.mp hφ with hL | hR
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · rcases List.mem_singleton.mp hR with rfl; rfl)
      fun ρ L hall => by
        have evalAdd : ∀ a b : NumTerm, (NumTerm.add a b).evalLen ρ L = a.evalLen ρ L + b.evalLen ρ L :=
          fun _ _ => rfl
        have evalMul : ∀ a b : NumTerm, (NumTerm.mul a b).evalLen ρ L = a.evalLen ρ L * b.evalLen ρ L :=
          fun _ _ => rfl
        let C := (dfsCube (.var m0)).evalLen ρ L
        let S := (dfsS spec).evalLen ρ L
        have h0 : (T0T.evalLen ρ L + 8) * (8 * C) ≤ S := by
          have h := of_decide_eq_true (hall _ (.head _))
          rw [evalMul, evalAdd, evalMul, evalLen_numConst] at h; exact h
        have h1 : (T1T.evalLen ρ L + 8) * (8 * C) ≤ S := by
          have h := of_decide_eq_true (hall _ (.tail _ (.head _)))
          rw [evalMul, evalAdd, evalMul, evalLen_numConst] at h; exact h
        have h2 : (T2T.evalLen ρ L + 8) * (8 * C) ≤ S := by
          have h := of_decide_eq_true (hall _ (.tail _ (.tail _ (.head _))))
          rw [evalMul, evalAdd, evalMul, evalLen_numConst] at h; exact h
        have h3 : (T3T.evalLen ρ L + 8) * (8 * C) ≤ S := by
          have h := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.head _)))))
          rw [evalMul, evalAdd, evalMul, evalLen_numConst] at h; exact h
        have h4 : (T4T.evalLen ρ L + 8) * (8 * C) ≤ S := by
          have h := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          rw [evalMul, evalAdd, evalMul, evalLen_numConst] at h; exact h
        have h5 : (T5T.evalLen ρ L + 8) * (8 * C) ≤ S := by
          have h := of_decide_eq_true (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
          rw [evalMul, evalAdd, evalMul, evalLen_numConst] at h; exact h
        have h6 : (T6T.evalLen ρ L + 8) * (8 * C) ≤ S := by
          have h := of_decide_eq_true
            (hall _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          rw [evalMul, evalAdd, evalMul, evalLen_numConst] at h; exact h
        have hStepT : TOutExpr.evalLen ρ L + 8 ≤
            (T0T.evalLen ρ L + 8) + (T1T.evalLen ρ L + 8) + (T2T.evalLen ρ L + 8) +
            (T3T.evalLen ρ L + 8) + (T4T.evalLen ρ L + 8) + (T5T.evalLen ρ L + 8) +
            (T6T.evalLen ρ L + 8) := by
          simp only [TOutExpr, t6, t5, t4, t3, t2, t1, t0, evalAdd]; dsimp only [NumTerm.evalLen]; omega
        have aux : ∀ {a0 a1 a2 a3 a4 a5 a6 out c s : Nat},
            a0 * (8 * c) ≤ s → a1 * (8 * c) ≤ s → a2 * (8 * c) ≤ s →
            a3 * (8 * c) ≤ s → a4 * (8 * c) ≤ s → a5 * (8 * c) ≤ s → a6 * (8 * c) ≤ s →
            out ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6 → out * c ≤ s := by
          intro a0 a1 a2 a3 a4 a5 a6 out c s p0 p1 p2 p3 p4 p5 p6 pout
          have hsum : (a0 + a1 + a2 + a3 + a4 + a5 + a6) * (8 * c) ≤ 7 * s := by
            simp only [Nat.add_mul]; omega
          have hm : 8 * (out * c) ≤ 7 * s := by
            have hle := Nat.mul_le_mul_right (8 * c) pout
            have heq : out * (8 * c) = 8 * (out * c) := by
              rw [← Nat.mul_assoc, Nat.mul_comm out 8, Nat.mul_assoc]
            omega
          have hprod : 8 * (out * c) ≤ 7 * s := hm
          generalize out * c = P at hprod ⊢
          omega
        have hGoal : ((TOutExpr.add (numConst 8)).mul (dfsCube (.var m0))).evalLen ρ L ≤
            (dfsS spec).evalLen ρ L := by
          rw [evalMul, evalAdd, evalLen_numConst]
          exact aux h0 h1 h2 h3 h4 h5 h6 hStepT
        exact ⟨_, .head _, decide_eq_true hGoal⟩)
      (by v0m)
  refine v0CutW (.le (.mul (.add TOutExpr (numConst 8)) (dfsCube (.var m0))) (dfsS spec))
    hSumTime (by v0m) ?_
  -- Introduce `b0 < b1 < b2 < b3 < b4 < b5 < b6`, then `TOut`, then `rmOut`!
  let bMax0 := max bound (max (bfvBMax spec)
    (max j0 (max TOutExpr.maxVar (max rm0T.maxVar (max rm1T.maxVar
      (max rm2T.maxVar (max rm3T.maxVar (max rm4T.maxVar (max rm5T.maxVar rm6T.maxVar))))))))) + 1
  refine v0_sub_exists .one rm0T bMax0 (by v0m) fun b0 hb0B => ?_
  refine v0_sub_exists .one rm1T b0 (by v0m) fun b1 hb1 => ?_
  refine v0_sub_exists .one rm2T b1 (by v0m) fun b2 hb2 => ?_
  refine v0_sub_exists .one rm3T b2 (by v0m) fun b3 hb3 => ?_
  refine v0_sub_exists .one rm4T b3 (by v0m) fun b4 hb4 => ?_
  refine v0_sub_exists .one rm5T b4 (by v0m) fun b5 hb5 => ?_
  refine v0_sub_exists .one rm6T b5 (by v0m) fun b6 hb6 => ?_
  refine v0LetTerm TOutExpr b6 fun TOut hTOut => ?_
  -- Note: 22 + 14 + 1 = 37 formulas prepended above `Γ`! Lift membership in `Γ` via `lift37`:
  have lift37 : ∀ {x : SigmaB0Form}
      {a01 a02 a03 a04 a05 a06 a07 a08 a09 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
       a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 : SigmaB0Form}
      {l : List SigmaB0Form},
      x ∈ l →
      x ∈ a01 :: a02 :: a03 :: a04 :: a05 :: a06 :: a07 :: a08 :: a09 :: a10 ::
          a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: a20 ::
          a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 :: a28 :: a29 :: a30 ::
          a31 :: a32 :: a33 :: a34 :: a35 :: a36 :: a37 :: l :=
    fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))))))))))))))))))))))))))))))))
  -- Bring the 34 needed hypotheses from `Γ` and cuts into a clean local lemma, independent of `Γ`!
  let m1T := NumTerm.add .zero (.mul (numConst 1) (.var b0))
  let m2T := NumTerm.add m1T (.mul (numConst 2) (.var b1))
  let m3T := NumTerm.add m2T (.mul (numConst 4) (.var b2))
  let m4T := NumTerm.add m3T (.mul (numConst 8) (.var b3))
  let m5T := NumTerm.add m4T (.mul (numConst 16) (.var b4))
  let m6T := NumTerm.add m5T (.mul (numConst 32) (.var b5))
  let m7T := NumTerm.add m6T (.mul (numConst 64) (.var b6))
  let m7Canon := mask7Expr (.var b0) (.var b1) (.var b2) (.var b3) (.var b4) (.var b5) (.var b6)
  -- Deduce `b0..b6 < 2` and `TOut ≤ S_dfs`, `t0+T0 < S_dfs`, ..., `t6+T6 < S_dfs`
  have hBitLt : ∀ (rmT : NumTerm) (b : Nat),
      V0ExtProof [.lt rmT (numConst 3), .eq rmT (.add .one (.var b))] [.lt (.var b) (numConst 2)] :=
    fun rmT b => v0Arith2 (.lt rmT (numConst 3)) (.eq rmT (.add .one (.var b)))
      (.lt (.var b) (numConst 2)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 ⊢; omega)
      (by v0m) (by v0m) (by v0m)
  refine v0CutW (.lt (.var b0) (numConst 2)) (hBitLt rm0T b0) (by v0m) ?_
  refine v0CutW (.lt (.var b1) (numConst 2)) (hBitLt rm1T b1) (by v0m) ?_
  refine v0CutW (.lt (.var b2) (numConst 2)) (hBitLt rm2T b2) (by v0m) ?_
  refine v0CutW (.lt (.var b3) (numConst 2)) (hBitLt rm3T b3) (by v0m) ?_
  refine v0CutW (.lt (.var b4) (numConst 2)) (hBitLt rm4T b4) (by v0m) ?_
  refine v0CutW (.lt (.var b5) (numConst 2)) (hBitLt rm5T b5) (by v0m) ?_
  refine v0CutW (.lt (.var b6) (numConst 2)) (hBitLt rm6T b6) (by v0m) ?_
  have lift7 : ∀ {x : SigmaB0Form} {c1 c2 c3 c4 c5 c6 c7 : SigmaB0Form} {l : List SigmaB0Form},
      x ∈ l → x ∈ c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: l :=
    fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
  -- Time bounds: `1 ≤ TOut`, `(TOut + 8) * m0^3 ≤ S_dfs`, `TOut ≤ S_dfs`, `TOut < S_dfs + 1`, `t_r + T_r < S_dfs`
  refine v0Cut1 (.le (.mul (.add (.var TOut) (numConst 8)) (dfsCube (.var m0))) (dfsS spec))
    (v0Arith2 (.eq (.var TOut) TOutExpr)
      (.le (.mul (.add TOutExpr (numConst 8)) (dfsCube (.var m0))) (dfsS spec))
      (.le (.mul (.add (.var TOut) (numConst 8)) (dfsCube (.var m0))) (dfsS spec))
      rfl rfl rfl
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1]; exact h2)
      (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.le (.var TOut) (dfsS spec))
    (v0Arith2 (.lt .zero (.var m0))
      (.le (.mul (.add (.var TOut) (numConst 8)) (dfsCube (.var m0))) (dfsS spec))
      (.le (.var TOut) (dfsS spec)) rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, dfsCube, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h2
        have hc : 1 ≤ ρ m0 * (ρ m0 * ρ m0) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
        have hm := Nat.mul_le_mul_left (ρ TOut + 8) hc
        omega)
      (.tail _ (lift7 (lift37 hmPos))) (.head _) (by v0m)) ?_
  refine v0Cut1 (.lt (.var TOut) (.add (dfsS spec) .one))
    (v0Arith1 (.le (.var TOut) (dfsS spec)) (.lt (.var TOut) (.add (dfsS spec) .one)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (.head _) (by v0m)) ?_
  refine v0Cut1 (.le .one (.var TOut))
    (v0Arith1 (.eq (.var TOut) TOutExpr) (.le .one (.var TOut)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, TOutExpr, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  have hSubLt (subT : NumTerm)
      (hle : ∀ ρ L, subT.evalLen ρ L < TOutExpr.evalLen ρ L) :
      V0ExtProof [.eq (.var TOut) TOutExpr, .le (.var TOut) (dfsS spec)]
        [.lt subT (dfsS spec)] :=
    v0Arith2 (.eq (.var TOut) TOutExpr) (.le (.var TOut) (dfsS spec)) (.lt subT (dfsS spec))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢
        have := hle ρ L; omega)
      (by v0m) (by v0m) (by v0m)
  refine v0CutW (.lt (.add t0 T0T) (dfsS spec))
    (hSubLt (.add t0 T0T) fun _ _ => by
      dsimp only [TOutExpr, t6, t5, t4, t3, t2, t1, t0, NumTerm.evalLen]; omega) (by v0m) ?_
  refine v0CutW (.lt (.add t1 T1T) (dfsS spec))
    (hSubLt (.add t1 T1T) fun _ _ => by
      dsimp only [TOutExpr, t6, t5, t4, t3, t2, t1, NumTerm.evalLen]; omega) (by v0m) ?_
  refine v0CutW (.lt (.add t2 T2T) (dfsS spec))
    (hSubLt (.add t2 T2T) fun _ _ => by
      dsimp only [TOutExpr, t6, t5, t4, t3, t2, NumTerm.evalLen]; omega) (by v0m) ?_
  refine v0CutW (.lt (.add t3 T3T) (dfsS spec))
    (hSubLt (.add t3 T3T) fun _ _ => by
      dsimp only [TOutExpr, t6, t5, t4, t3, NumTerm.evalLen]; omega) (by v0m) ?_
  refine v0CutW (.lt (.add t4 T4T) (dfsS spec))
    (hSubLt (.add t4 T4T) fun _ _ => by
      dsimp only [TOutExpr, t6, t5, t4, NumTerm.evalLen]; omega) (by v0m) ?_
  refine v0CutW (.lt (.add t5 T5T) (dfsS spec))
    (hSubLt (.add t5 T5T) fun _ _ => by
      dsimp only [TOutExpr, t6, t5, NumTerm.evalLen]; omega) (by v0m) ?_
  refine v0CutW (.lt (.add t6 T6T) (dfsS spec))
    (hSubLt (.add t6 T6T) fun _ _ => by
      dsimp only [TOutExpr, t6, NumTerm.evalLen]; omega) (by v0m) ?_
  -- Mask bounds `< 1, < 2, < 4, < 8, < 16, < 32, < 64`
  refine v0Cut1 (.lt .zero (numConst 1))
    (v0WL (v0ArithTrue (.lt .zero (numConst 1)) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
  have hMaskStep (p : Nat) (mPrev : NumTerm) (b : Nat) :
      V0ExtProof [.lt mPrev (numConst p), .lt (.var b) (numConst 2)]
        [.lt (.add mPrev (.mul (numConst p) (.var b))) (numConst (2 * p))] :=
    v0Arith2 (.lt mPrev (numConst p)) (.lt (.var b) (numConst 2))
      (.lt (.add mPrev (.mul (numConst p) (.var b))) (numConst (2 * p)))
      rfl rfl rfl
      (fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
        simp only [evalLen_numConst] at h1 h2 ⊢
        have hb1 : ρ b ≤ 1 := by omega
        have hm := Nat.mul_le_mul_left p hb1
        omega)
      (by v0m) (by v0m) (by v0m)
  refine v0CutW (.lt m1T (numConst 2)) (hMaskStep 1 .zero b0) (by v0m) ?_
  refine v0CutW (.lt m2T (numConst 4)) (hMaskStep 2 m1T b1) (by v0m) ?_
  refine v0CutW (.lt m3T (numConst 8)) (hMaskStep 4 m2T b2) (by v0m) ?_
  refine v0CutW (.lt m4T (numConst 16)) (hMaskStep 8 m3T b3) (by v0m) ?_
  refine v0CutW (.lt m5T (numConst 32)) (hMaskStep 16 m4T b4) (by v0m) ?_
  refine v0CutW (.lt m6T (numConst 64)) (hMaskStep 32 m5T b5) (by v0m) ?_
  -- Lift `Γ` membership across the 7 + 11 + 7 = 25 new cuts (`lift25 ∘ lift37`)
  have lift25 : ∀ {x : SigmaB0Form}
      {d01 d02 d03 d04 d05 d06 d07 d08 d09 d10 d11 d12 d13
       d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 : SigmaB0Form}
      {l : List SigmaB0Form},
      x ∈ l →
      x ∈ d01 :: d02 :: d03 :: d04 :: d05 :: d06 :: d07 :: d08 :: d09 :: d10 ::
          d11 :: d12 :: d13 :: d14 :: d15 :: d16 :: d17 :: d18 :: d19 :: d20 ::
          d21 :: d22 :: d23 :: d24 :: d25 :: l :=
    fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ h))))))))))))))))))))))))
  -- Bring `bfvBothRuns`, `0 < m0`, `m0 < a`, `j0 < W`, `mj0 < walkM` to head!
  refine v0Cut1 (bfvBothRuns spec W_walk W_dfs)
    (v0W (.ax _) (v0MemCons (lift25 (lift37 hRuns)) v0MemNil) (by v0m)) ?_
  refine v0Cut1 (.lt .zero (.var m0))
    (v0W (.ax _) (v0MemCons (.tail _ (lift25 (lift37 hmPos))) v0MemNil) (by v0m)) ?_
  refine v0Cut1 (.lt (.var m0) spec.aTerm)
    (v0W (.ax _) (v0MemCons (.tail _ (.tail _ (lift25 (lift37 hmLt)))) v0MemNil) (by v0m)) ?_
  refine v0Cut1 (.lt (.var j0) spec.wTerm)
    (v0W (.ax _) (v0MemCons (.tail _ (.tail _ (.tail _ (lift25 (lift37 hjLt))))) v0MemNil) (by v0m)) ?_
  refine v0Cut1 (.lt (.var m0) (bfvTwoA spec))
    (v0Arith1 (.lt (.var m0) spec.aTerm) (.lt (.var m0) (bfvTwoA spec)) rfl rfl
      (fun _ _ h1 => by dsimp only [satArithAtomP, bfvTwoA, NumTerm.evalLen] at h1 ⊢; omega)
      (by v0m) (by v0m)) ?_
  refine v0CutW (.lt mj0 (walkM spec)) (v0_pair_lt (.var m0) (.var j0) (bfvTwoA spec) spec.wTerm)
    (by v0m) ?_
  have lift6 : ∀ {x c1 c2 c3 c4 c5 c6 : SigmaB0Form} {l : List SigmaB0Form},
      x ∈ l → x ∈ c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: l :=
    fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))
  -- Root push (`t = 0 -> t = 1`)
  refine v0CutW (.and (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 t0
          (dfsPack spec (numConst 8) .zero .zero .zero)) W_dfs)
        (dfsStepGoodAt spec W_walk W_dfs mj0 (.var m0) (.var TOut) .zero))
    (v0_dfs_internal_push spec W_walk W_dfs m0 j0 (.var TOut) hm0 hj0) (by v0m) ?_
  refine v0AndL _ _ ?_
  -- Chain `v0_dfs_sibling_end` across `r = 0, 1, 2, 3, 4, 5`!
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 t1
        (dfsPack spec (numConst 8) (numConst 1) m1T .zero)) W_dfs)
    (v0_dfs_sibling_end spec W_walk W_dfs m0 ⟨0, by decide⟩ (by decide)
      mj0 mj0T effM0T .zero t0 T0T rm0T (.var b0))
    (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (.tail _ (.tail _ (lift6 (lift25 (lift37 hc0.1)))))
        (v0MemCons (.tail _ (.tail _ (lift6 (lift25 (lift37 hc0.2.1)))))
          (v0MemCons (.tail _ (.tail _ (lift6 (lift25 (lift37 hc0.2.2.1)))))
            (v0MemCons (by v0m)
              (v0MemCons (by v0m)
                (v0MemCons (by v0m)
                  (v0MemCons (.tail _ (.tail _ (lift6 (lift25 (lift37 hc0.2.2.2)))))
                    (v0MemCons (by v0m)
                      (v0MemCons (.head _) v0MemNil))))))))))))) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 t2
        (dfsPack spec (numConst 8) (numConst 2) m2T .zero)) W_dfs)
    (v0_dfs_sibling_end spec W_walk W_dfs m0 ⟨1, by decide⟩ (by decide)
      mj0 mj1T effM1T m1T t1 T1T rm1T (.var b1))
    (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc1.1))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc1.2.1))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc1.2.2.1))))))
            (v0MemCons (by v0m)
              (v0MemCons (by v0m)
                (v0MemCons (by v0m)
                  (v0MemCons (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc1.2.2.2))))))
                    (v0MemCons (by v0m)
                      (v0MemCons (.head _) v0MemNil))))))))))))) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 t3
        (dfsPack spec (numConst 8) (numConst 3) m3T .zero)) W_dfs)
    (v0_dfs_sibling_end spec W_walk W_dfs m0 ⟨2, by decide⟩ (by decide)
      mj0 mj2T effM2T m2T t2 T2T rm2T (.var b2))
    (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc2.1)))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc2.2.1)))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc2.2.2.1)))))))
            (v0MemCons (by v0m)
              (v0MemCons (by v0m)
                (v0MemCons (by v0m)
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc2.2.2.2)))))))
                    (v0MemCons (by v0m)
                      (v0MemCons (.head _) v0MemNil))))))))))))) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 t4
        (dfsPack spec (numConst 8) (numConst 4) m4T .zero)) W_dfs)
    (v0_dfs_sibling_end spec W_walk W_dfs m0 ⟨3, by decide⟩ (by decide)
      mj0 mj3T effM3T m3T t3 T3T rm3T (.var b3))
    (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc3.1))))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc3.2.1))))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc3.2.2.1))))))))
            (v0MemCons (by v0m)
              (v0MemCons (by v0m)
                (v0MemCons (by v0m)
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc3.2.2.2))))))))
                    (v0MemCons (by v0m)
                      (v0MemCons (.head _) v0MemNil))))))))))))) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 t5
        (dfsPack spec (numConst 8) (numConst 5) m5T .zero)) W_dfs)
    (v0_dfs_sibling_end spec W_walk W_dfs m0 ⟨4, by decide⟩ (by decide)
      mj0 mj4T effM4T m4T t4 T4T rm4T (.var b4))
    (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc4.1)))))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc4.2.1)))))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (lift6 (lift25 (lift37 hc4.2.2.1)))))))))
            (v0MemCons (by v0m)
              (v0MemCons (by v0m)
                (v0MemCons (by v0m)
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                      (lift6 (lift25 (lift37 hc4.2.2.2)))))))))
                    (v0MemCons (by v0m)
                      (v0MemCons (.head _) v0MemNil))))))))))))) ?_
  refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 t6
        (dfsPack spec (numConst 8) (numConst 6) m6T .zero)) W_dfs)
    (v0_dfs_sibling_end spec W_walk W_dfs m0 ⟨5, by decide⟩ (by decide)
      mj0 mj5T effM5T m5T t5 T5T rm5T (.var b5))
    (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m) (v0MemCons (by v0m)
      (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (lift6 (lift25 (lift37 hc5.1))))))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (lift6 (lift25 (lift37 hc5.2.1))))))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
              (lift6 (lift25 (lift37 hc5.2.2.1))))))))))
            (v0MemCons (by v0m)
              (v0MemCons (by v0m)
                (v0MemCons (by v0m)
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                      (lift6 (lift25 (lift37 hc5.2.2.2))))))))))
                    (v0MemCons (by v0m)
                      (v0MemCons (.head _) v0MemNil))))))))))))) ?_
  -- Prefix `dfsStepGoodAt` for any `τT < TOutExpr` (`= t6 + T6 + 1`), proved once cleanly!
  have hPrefixGood : ∀ (τ : Nat),
      V0ExtProof [.lt (.var τ) TOutExpr,
        bfvBothRuns spec W_walk W_dfs,
        .lt .zero (.var m0), .lt (.var m0) spec.aTerm, .lt mj0 (walkM spec),
        dfsStepGoodAt spec W_walk W_dfs mj0 (.var m0) (.var TOut) .zero,
        .lt .zero (numConst 1), .lt m1T (numConst 2), .lt m2T (numConst 4),
        .lt m3T (numConst 8), .lt m4T (numConst 16), .lt m5T (numConst 32), .lt m6T (numConst 64),
        .lt (.add t0 T0T) (dfsS spec), .lt (.add t1 T1T) (dfsS spec),
        .lt (.add t2 T2T) (dfsS spec), .lt (.add t3 T3T) (dfsS spec),
        .lt (.add t4 T4T) (dfsS spec), .lt (.add t5 T5T) (dfsS spec),
        .lt (.add t6 T6T) (dfsS spec),
        .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t0 (dfsPack spec (numConst 8) .zero .zero .zero)) W_dfs,
        .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t1 (dfsPack spec (numConst 8) (numConst 1) m1T .zero)) W_dfs,
        .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t2 (dfsPack spec (numConst 8) (numConst 2) m2T .zero)) W_dfs,
        .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t3 (dfsPack spec (numConst 8) (numConst 3) m3T .zero)) W_dfs,
        .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t4 (dfsPack spec (numConst 8) (numConst 4) m4T .zero)) W_dfs,
        .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t5 (dfsPack spec (numConst 8) (numConst 5) m5T .zero)) W_dfs,
        .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t6 (dfsPack spec (numConst 8) (numConst 6) m6T .zero)) W_dfs,
        .lt mj0T (walkM spec), bfvTapDestForm spec mj0 (numConst 0) mj0T,
        .le (.add (.var m0) (.var m0)) effM0T, dfsRunGoodForm spec W_walk W_dfs mj0T effM0T T0T rm0T,
        .lt mj1T (walkM spec), bfvTapDestForm spec mj0 (numConst 1) mj1T,
        .le (.add (.var m0) (.var m0)) effM1T, dfsRunGoodForm spec W_walk W_dfs mj1T effM1T T1T rm1T,
        .lt mj2T (walkM spec), bfvTapDestForm spec mj0 (numConst 2) mj2T,
        .le (.add (.var m0) (.var m0)) effM2T, dfsRunGoodForm spec W_walk W_dfs mj2T effM2T T2T rm2T,
        .lt mj3T (walkM spec), bfvTapDestForm spec mj0 (numConst 3) mj3T,
        .le (.add (.var m0) (.var m0)) effM3T, dfsRunGoodForm spec W_walk W_dfs mj3T effM3T T3T rm3T,
        .lt mj4T (walkM spec), bfvTapDestForm spec mj0 (numConst 4) mj4T,
        .le (.add (.var m0) (.var m0)) effM4T, dfsRunGoodForm spec W_walk W_dfs mj4T effM4T T4T rm4T,
        .lt mj5T (walkM spec), bfvTapDestForm spec mj0 (numConst 5) mj5T,
        .le (.add (.var m0) (.var m0)) effM5T, dfsRunGoodForm spec W_walk W_dfs mj5T effM5T T5T rm5T,
        .lt mj6T (walkM spec), bfvTapDestForm spec mj0 (numConst 6) mj6T,
        .le (.add (.var m0) (.var m0)) effM6T, dfsRunGoodForm spec W_walk W_dfs mj6T effM6T T6T rm6T]
        [dfsStepGoodAt spec W_walk W_dfs mj0 (.var m0) (.var TOut) (.var τ)] := by
    intro τ
    let SG := dfsStepGoodAt spec W_walk W_dfs mj0 (.var m0) (.var TOut) (.var τ)
    let ΓP : List SigmaB0Form :=
      [.lt (.var τ) TOutExpr,
       bfvBothRuns spec W_walk W_dfs,
       .lt .zero (.var m0), .lt (.var m0) spec.aTerm, .lt mj0 (walkM spec),
       dfsStepGoodAt spec W_walk W_dfs mj0 (.var m0) (.var TOut) .zero,
       .lt .zero (numConst 1), .lt m1T (numConst 2), .lt m2T (numConst 4),
       .lt m3T (numConst 8), .lt m4T (numConst 16), .lt m5T (numConst 32), .lt m6T (numConst 64),
       .lt (.add t0 T0T) (dfsS spec), .lt (.add t1 T1T) (dfsS spec),
       .lt (.add t2 T2T) (dfsS spec), .lt (.add t3 T3T) (dfsS spec),
       .lt (.add t4 T4T) (dfsS spec), .lt (.add t5 T5T) (dfsS spec),
       .lt (.add t6 T6T) (dfsS spec),
       .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t0 (dfsPack spec (numConst 8) .zero .zero .zero)) W_dfs,
       .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t1 (dfsPack spec (numConst 8) (numConst 1) m1T .zero)) W_dfs,
       .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t2 (dfsPack spec (numConst 8) (numConst 2) m2T .zero)) W_dfs,
       .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t3 (dfsPack spec (numConst 8) (numConst 3) m3T .zero)) W_dfs,
       .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t4 (dfsPack spec (numConst 8) (numConst 4) m4T .zero)) W_dfs,
       .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t5 (dfsPack spec (numConst 8) (numConst 5) m5T .zero)) W_dfs,
       .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t6 (dfsPack spec (numConst 8) (numConst 6) m6T .zero)) W_dfs,
       .lt mj0T (walkM spec), bfvTapDestForm spec mj0 (numConst 0) mj0T,
       .le (.add (.var m0) (.var m0)) effM0T, dfsRunGoodForm spec W_walk W_dfs mj0T effM0T T0T rm0T,
       .lt mj1T (walkM spec), bfvTapDestForm spec mj0 (numConst 1) mj1T,
       .le (.add (.var m0) (.var m0)) effM1T, dfsRunGoodForm spec W_walk W_dfs mj1T effM1T T1T rm1T,
       .lt mj2T (walkM spec), bfvTapDestForm spec mj0 (numConst 2) mj2T,
       .le (.add (.var m0) (.var m0)) effM2T, dfsRunGoodForm spec W_walk W_dfs mj2T effM2T T2T rm2T,
       .lt mj3T (walkM spec), bfvTapDestForm spec mj0 (numConst 3) mj3T,
       .le (.add (.var m0) (.var m0)) effM3T, dfsRunGoodForm spec W_walk W_dfs mj3T effM3T T3T rm3T,
       .lt mj4T (walkM spec), bfvTapDestForm spec mj0 (numConst 4) mj4T,
       .le (.add (.var m0) (.var m0)) effM4T, dfsRunGoodForm spec W_walk W_dfs mj4T effM4T T4T rm4T,
       .lt mj5T (walkM spec), bfvTapDestForm spec mj0 (numConst 5) mj5T,
       .le (.add (.var m0) (.var m0)) effM5T, dfsRunGoodForm spec W_walk W_dfs mj5T effM5T T5T rm5T,
       .lt mj6T (walkM spec), bfvTapDestForm spec mj0 (numConst 6) mj6T,
       .le (.add (.var m0) (.var m0)) effM6T, dfsRunGoodForm spec W_walk W_dfs mj6T effM6T T6T rm6T]
    have hΓPLen : ΓP.length = 55 := rfl
    have atP : ∀ (k : Nat) (hk : k < 55), ΓP[k]'(by rw [hΓPLen]; exact hk) ∈ ΓP :=
      fun k hk => List.getElem_mem (by rw [hΓPLen]; exact hk)
    -- Stage 0 (`τ < t0 = 1`): `τ = 0`, rewrite `dfsStepGoodAt ... 0` to `dfsStepGoodAt ... τ`!
    have hImp0 : V0ExtProof
        [dfsStepGoodAt spec W_walk W_dfs mj0 (.var m0) (.var TOut) .zero]
        [.imp (.lt (.var τ) t0) SG] := by
      refine v0ImpR _ _ ?_
      refine v0Cut1 (.eq .zero (.var τ))
        (v0Arith1 (.lt (.var τ) t0) (.eq .zero (.var τ)) rfl rfl
          (fun _ _ h1 => by dsimp only [satArithAtomP, t0, NumTerm.evalLen] at h1 ⊢; omega)
          (by v0m) (by v0m)) ?_
      let A0 : List SigmaB0Form := [.eq .zero (.var τ)]
      have hA0 : ∀ γ ∈ A0, γ.isArithAtom = true := fun γ hγ => by
        rcases List.mem_singleton.mp hγ with rfl; rfl
      exact v0WL (v0ShapeEqCond A0 hA0 _ _
        (sameArithShapeEnv_dfsStepGoodAt spec W_walk W_dfs
          (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _))))).1 (by v0m)
    have chainStage (r : Fin 7) (mjrT effMrT maskT tPrev TInT rmrT : NumTerm)
        (hMj : .lt mjrT (walkM spec) ∈ ΓP)
        (hTap : bfvTapDestForm spec mj0 (numConst r.val) mjrT ∈ ΓP)
        (hEff : .le (.add (.var m0) (.var m0)) effMrT ∈ ΓP)
        (hMask : .lt maskT (numConst (2 ^ r.val)) ∈ ΓP)
        (hGood : dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT rmrT ∈ ΓP)
        (hTime : .lt (.add tPrev TInT) (dfsS spec) ∈ ΓP)
        (hMem : .mem ((dfsJobSpec spec W_walk).cellIdx mj0 tPrev
            (dfsPack spec (numConst 8) (numConst r.val) maskT .zero)) W_dfs ∈ ΓP)
        (hPrev : V0ExtProof ΓP [.imp (.lt (.var τ) tPrev) SG]) :
        V0ExtProof ΓP [.imp (.lt (.var τ) (.add (.add tPrev TInT) .one)) SG] := by
      have mkS : V0ExtProof [bfvBothRuns spec W_walk W_dfs,
          .lt .zero (.var m0), .lt (.var m0) spec.aTerm, .lt mj0 (walkM spec),
          .lt mjrT (walkM spec), bfvTapDestForm spec mj0 (numConst r.val) mjrT,
          .le (.add (.var m0) (.var m0)) effMrT,
          .lt maskT (numConst (2 ^ r.val)),
          dfsRunGoodForm spec W_walk W_dfs mjrT effMrT TInT rmrT,
          .lt (.add tPrev TInT) (dfsS spec),
          .mem ((dfsJobSpec spec W_walk).cellIdx mj0 tPrev
            (dfsPack spec (numConst 8) (numConst r.val) maskT .zero)) W_dfs,
          .imp (.lt (.var τ) tPrev) SG]
          [.imp (.lt (.var τ) (.add (.add tPrev TInT) .one)) SG] := by
        refine v0ImpR _ _ ?_
        refine v0Cut1 (.le (.add tPrev TInT) (dfsS spec))
          (v0Arith1 (.lt (.add tPrev TInT) (dfsS spec)) (.le (.add tPrev TInT) (dfsS spec)) rfl rfl
            (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (by v0m) (by v0m)) ?_
        exact v0WL (v0_dfs_sibling_stepGood spec W_walk W_dfs m0 r mj0 mjrT effMrT maskT
          tPrev TInT rmrT (.var TOut) (.var τ)) (by v0m)
      refine v0Cut1 (.imp (.lt (.var τ) tPrev) SG) hPrev ?_
      exact v0WL mkS
        (v0MemCons (.tail _ (atP 1 (by decide)))
          (v0MemCons (.tail _ (atP 2 (by decide)))
            (v0MemCons (.tail _ (atP 3 (by decide)))
              (v0MemCons (.tail _ (atP 4 (by decide)))
                (v0MemCons (.tail _ hMj)
                  (v0MemCons (.tail _ hTap)
                    (v0MemCons (.tail _ hEff)
                      (v0MemCons (.tail _ hMask)
                        (v0MemCons (.tail _ hGood)
                          (v0MemCons (.tail _ hTime)
                            (v0MemCons (.tail _ hMem)
                              (v0MemCons (.head _) v0MemNil))))))))))))
    have hS0 : V0ExtProof ΓP [.imp (.lt (.var τ) t0) SG] :=
      v0WL hImp0 (v0MemCons (atP 5 (by decide)) v0MemNil)
    have hS1 := chainStage ⟨0, by decide⟩ mj0T effM0T .zero t0 T0T rm0T
      (atP 27 (by decide)) (atP 28 (by decide)) (atP 29 (by decide))
      (atP 6 (by decide)) (atP 30 (by decide)) (atP 13 (by decide)) (atP 20 (by decide)) hS0
    have hS2 := chainStage ⟨1, by decide⟩ mj1T effM1T m1T t1 T1T rm1T
      (atP 31 (by decide)) (atP 32 (by decide)) (atP 33 (by decide))
      (atP 7 (by decide)) (atP 34 (by decide)) (atP 14 (by decide)) (atP 21 (by decide)) hS1
    have hS3 := chainStage ⟨2, by decide⟩ mj2T effM2T m2T t2 T2T rm2T
      (atP 35 (by decide)) (atP 36 (by decide)) (atP 37 (by decide))
      (atP 8 (by decide)) (atP 38 (by decide)) (atP 15 (by decide)) (atP 22 (by decide)) hS2
    have hS4 := chainStage ⟨3, by decide⟩ mj3T effM3T m3T t3 T3T rm3T
      (atP 39 (by decide)) (atP 40 (by decide)) (atP 41 (by decide))
      (atP 9 (by decide)) (atP 42 (by decide)) (atP 16 (by decide)) (atP 23 (by decide)) hS3
    have hS5 := chainStage ⟨4, by decide⟩ mj4T effM4T m4T t4 T4T rm4T
      (atP 43 (by decide)) (atP 44 (by decide)) (atP 45 (by decide))
      (atP 10 (by decide)) (atP 46 (by decide)) (atP 17 (by decide)) (atP 24 (by decide)) hS4
    have hS6 := chainStage ⟨5, by decide⟩ mj5T effM5T m5T t5 T5T rm5T
      (atP 47 (by decide)) (atP 48 (by decide)) (atP 49 (by decide))
      (atP 11 (by decide)) (atP 50 (by decide)) (atP 18 (by decide)) (atP 25 (by decide)) hS5
    have hS7 := chainStage ⟨6, by decide⟩ mj6T effM6T m6T t6 T6T rm6T
      (atP 51 (by decide)) (atP 52 (by decide)) (atP 53 (by decide))
      (atP 12 (by decide)) (atP 54 (by decide)) (atP 19 (by decide)) (atP 26 (by decide)) hS6
    exact v0Cut1 (.imp (.lt (.var τ) TOutExpr) SG) hS7
      (v0WL (v0ImpL (Γ := [.lt (.var τ) TOutExpr]) (.lt (.var τ) TOutExpr) SG
        (v0W (.ax (.lt (.var τ) TOutExpr)) (v0MemCons (.head _) v0MemNil) (v0MemCons (.head _) v0MemNil))
        (v0W (.ax SG) (v0MemCons (.head _) v0MemNil) (v0MemCons (.head _) v0MemNil)))
        (v0MemCons (.head _) (v0MemCons (.tail _ (atP 0 (by decide))) v0MemNil)))
  -- Rewrite `dfsGateForm spec m0 j0 m7T ↔ dfsGateForm spec m0 j0 m7Canon`
  have hGateEq : V0ExtProof [] [.iff (dfsGateForm spec m0 j0 m7T) (dfsGateForm spec m0 j0 m7Canon)] := by
    have hSh : SameArithShapeEnv [] NumTerm.var NumTerm.var
        (dfsGateForm spec m0 j0 m7T) (dfsGateForm spec m0 j0 m7Canon) :=
      sameArithShapeEnv_dfsGate spec hm0 (by omega) hm0 (by omega)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ρ L _ => by
          dsimp only [m7T, m6T, m5T, m4T, m3T, m2T, m1T, m7Canon, mask7Expr, evalSub, NumTerm.evalLen]
          simp only [evalLen_numConst]; omega)
    exact v0IffR _ _ (v0ShapeEq _ _ hSh).1 (v0ShapeEq _ _ hSh).2
  refine v0CutW (.iff (dfsGateForm spec m0 j0 m7T) (dfsGateForm spec m0 j0 m7Canon)) hGateEq v0MemNil ?_
  -- Define the 55-element shared prefix `LBase` once so `runFinish` accesses it in O(1)!
  let LBase : List SigmaB0Form :=
    [.iff (dfsGateForm spec m0 j0 m7T) (dfsGateForm spec m0 j0 m7Canon),
     .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t6 (dfsPack spec (numConst 8) (numConst 6) m6T .zero)) W_dfs,
     .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t5 (dfsPack spec (numConst 8) (numConst 5) m5T .zero)) W_dfs,
     .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t4 (dfsPack spec (numConst 8) (numConst 4) m4T .zero)) W_dfs,
     .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t3 (dfsPack spec (numConst 8) (numConst 3) m3T .zero)) W_dfs,
     .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t2 (dfsPack spec (numConst 8) (numConst 2) m2T .zero)) W_dfs,
     .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t1 (dfsPack spec (numConst 8) (numConst 1) m1T .zero)) W_dfs,
     .mem ((dfsJobSpec spec W_walk).cellIdx mj0 t0 (dfsPack spec (numConst 8) .zero .zero .zero)) W_dfs,
     dfsStepGoodAt spec W_walk W_dfs mj0 (.var m0) (.var TOut) .zero,
     .lt mj0 (walkM spec), .lt (.var m0) (bfvTwoA spec), .lt (.var j0) spec.wTerm,
     .lt (.var m0) spec.aTerm, .lt .zero (.var m0), bfvBothRuns spec W_walk W_dfs,
     .lt m6T (numConst 64), .lt m5T (numConst 32), .lt m4T (numConst 16),
     .lt m3T (numConst 8), .lt m2T (numConst 4), .lt m1T (numConst 2), .lt .zero (numConst 1),
     .lt (.add t6 T6T) (dfsS spec), .lt (.add t5 T5T) (dfsS spec),
     .lt (.add t4 T4T) (dfsS spec), .lt (.add t3 T3T) (dfsS spec),
     .lt (.add t2 T2T) (dfsS spec), .lt (.add t1 T1T) (dfsS spec),
     .lt (.add t0 T0T) (dfsS spec),
     .le .one (.var TOut), .lt (.var TOut) (.add (dfsS spec) .one),
     .le (.var TOut) (dfsS spec),
     .le (.mul (.add (.var TOut) (numConst 8)) (dfsCube (.var m0))) (dfsS spec),
     .lt (.var b6) (numConst 2), .lt (.var b5) (numConst 2), .lt (.var b4) (numConst 2),
     .lt (.var b3) (numConst 2), .lt (.var b2) (numConst 2), .lt (.var b1) (numConst 2),
     .lt (.var b0) (numConst 2),
     .eq (.var TOut) TOutExpr,
     .lt (.var b6) (.add rm6T .one), .eq rm6T (.add .one (.var b6)),
     .lt (.var b5) (.add rm5T .one), .eq rm5T (.add .one (.var b5)),
     .lt (.var b4) (.add rm4T .one), .eq rm4T (.add .one (.var b4)),
     .lt (.var b3) (.add rm3T .one), .eq rm3T (.add .one (.var b3)),
     .lt (.var b2) (.add rm2T .one), .eq rm2T (.add .one (.var b2)),
     .lt (.var b1) (.add rm1T .one), .eq rm1T (.add .one (.var b1)),
     .lt (.var b0) (.add rm0T .one), .eq rm0T (.add .one (.var b0))]
  have hLBaseLen : LBase.length = 55 := rfl
  have atB : ∀ (k : Nat) (hk : k < 55), LBase[k]'(by rw [hLBaseLen]; exact hk) ∈ LBase :=
    fun k hk => List.getElem_mem (by rw [hLBaseLen]; exact hk)
  -- Define unified continuation given `rmOut > TOut` + `.or (gate ∧ rmOut=2) (¬gate ∧ rmOut=1)`!
  have runFinish : ∀ (rmOut : Nat) (hrmOut : TOut < rmOut) {ΓR : List SigmaB0Form},
      (.or (.and (dfsGateForm spec m0 j0 m7T) (.eq (.var rmOut) (numConst 2)))
           (.and (.neg (dfsGateForm spec m0 j0 m7T)) (.eq (.var rmOut) .one)) ∈ ΓR) →
      (.iff (dfsGateForm spec m0 j0 m7T) (dfsGateForm spec m0 j0 m7Canon) ∈ ΓR) →
      (∀ {φ : SigmaB0Form}, φ ∈ LBase → φ ∈ ΓR) →
      (∀ {φ : SigmaB0Form}, φ ∈ Γ → φ ∈ ΓR) →
      V0ExtProof ΓR Δ := by
    intro rmOut hrmOut ΓR hOrR hIffR hSub hG
    have hRmProps : V0ExtProof
        [.or (.and (dfsGateForm spec m0 j0 m7T) (.eq (.var rmOut) (numConst 2)))
             (.and (.neg (dfsGateForm spec m0 j0 m7T)) (.eq (.var rmOut) .one)),
         .iff (dfsGateForm spec m0 j0 m7T) (dfsGateForm spec m0 j0 m7Canon)]
        [.and (.le .one (.var rmOut))
          (.and (.lt (.var rmOut) (numConst 3))
            (.iff (.eq (.var rmOut) (numConst 2)) (dfsGateForm spec m0 j0 m7Canon)))] := by
      refine .orL _ _ (v0AndL _ _ ?_) (v0AndL _ _ ?_)
      · refine .andR _ _
          (v0Arith1 (.eq (.var rmOut) (numConst 2)) (.le .one (.var rmOut)) rfl rfl
            (fun ρ L h1 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
              simp only [evalLen_numConst] at h1; omega)
            (by v0m) (by v0m))
          (.andR _ _
            (v0Arith1 (.eq (.var rmOut) (numConst 2)) (.lt (.var rmOut) (numConst 3)) rfl rfl
              (fun ρ L h1 => by
                dsimp only [satArithAtomP] at h1 ⊢
                simp only [evalLen_numConst] at h1 ⊢; omega)
              (by v0m) (by v0m))
            (v0W (buildV0ExtTT
              (v0EnvOf [dfsGateForm spec m0 j0 m7T, dfsGateForm spec m0 j0 m7Canon,
                .eq (.var rmOut) (numConst 2)]) 3
              [.atom 0, .atom 2, .iff (.atom 0) (.atom 1)]
              [.iff (.atom 2) (.atom 1)] rfl)
              (v0MemCons (.head _) (v0MemCons (.tail _ (.head _))
                (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil)))
              (v0MemCons (.head _) v0MemNil)))
      · refine .andR _ _
          (v0Arith1 (.eq (.var rmOut) .one) (.le .one (.var rmOut)) rfl rfl
            (fun _ _ h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (by v0m) (by v0m))
          (.andR _ _
            (v0Arith1 (.eq (.var rmOut) .one) (.lt (.var rmOut) (numConst 3)) rfl rfl
              (fun ρ L h1 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
                simp only [evalLen_numConst]; omega)
              (by v0m) (by v0m))
            (v0Cut1 (.neg (.eq (.var rmOut) (numConst 2)))
              (.negR _ (v0ArithBot2 (.eq (.var rmOut) .one) (.eq (.var rmOut) (numConst 2)) rfl rfl
                (fun ρ L h1 h2 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2
                  simp only [evalLen_numConst] at h2; omega)
                (by v0m) (by v0m)))
              (v0W (buildV0ExtTT
                (v0EnvOf [dfsGateForm spec m0 j0 m7T, dfsGateForm spec m0 j0 m7Canon,
                  .eq (.var rmOut) (numConst 2)]) 3
                [.neg (.atom 2), .neg (.atom 0), .iff (.atom 0) (.atom 1)]
                [.iff (.atom 2) (.atom 1)] rfl)
                (v0MemCons (.head _) (v0MemCons (.tail _ (.head _))
                  (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil)))
                (v0MemCons (.head _) v0MemNil))))
    refine v0CutW _ hRmProps (v0MemCons hOrR (v0MemCons hIffR v0MemNil))
      (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_)))
    refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 TOutExpr
          (dfsPack spec .one .zero .zero (.var rmOut))) W_dfs)
      (v0_dfs_final_pop_end spec W_walk W_dfs m0 j0 mj6T effM6T m6T t6 T6T rm6T (.var b6)
        (.var rmOut) hm0 hj0)
      (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 14 (by decide))))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 13 (by decide))))))
          (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 12 (by decide))))))
            (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 11 (by decide))))))
              (v0MemCons (.tail _ (.tail _ (.tail _ (hG hc6.1))))
                (v0MemCons (.tail _ (.tail _ (.tail _ (hG hc6.2.1))))
                  (v0MemCons (.tail _ (.tail _ (.tail _ (hG hc6.2.2.1))))
                    (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 15 (by decide))))))
                      (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 33 (by decide))))))
                        (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 42 (by decide))))))
                          (v0MemCons (.tail _ (.tail _ (.tail _ (hG hc6.2.2.2))))
                            (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 22 (by decide))))))
                              (v0MemCons (.tail _ (.tail _ (.tail _ (hSub (atB 1 (by decide))))))
                                (v0MemCons (.tail _ (.tail _ (.tail _ hOrR))) v0MemNil)))))))))))))) ?_
    refine v0Cut1 (.eq mj0 mj0)
      (v0WL (v0ArithTrue (.eq mj0 mj0) rfl fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
    refine v0Cut1 (.eq TOutExpr (.var TOut))
      (v0Arith1 (.eq (.var TOut) TOutExpr) (.eq TOutExpr (.var TOut)) rfl rfl
        (fun _ _ h1 => by dsimp only [satArithAtomP] at h1 ⊢; exact h1.symm)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hSub (atB 40 (by decide))))))))
        (by v0m)) ?_
    refine v0Cut1 (.eq (dfsPack spec .one .zero .zero (.var rmOut))
        (dfsPack spec .one .zero .zero (.var rmOut)))
      (v0WL (v0ArithTrue (.eq (dfsPack spec .one .zero .zero (.var rmOut))
          (dfsPack spec .one .zero .zero (.var rmOut))) rfl
        fun _ _ => by simp [satArithAtom]) v0MemNil) ?_
    refine v0CutW (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 (.var TOut)
          (dfsPack spec .one .zero .zero (.var rmOut))) W_dfs)
      (v0_dfsCell_congrEq spec W_walk W_dfs mj0 TOutExpr
        (dfsPack spec .one .zero .zero (.var rmOut))
        mj0 (.var TOut) (dfsPack spec .one .zero .zero (.var rmOut)))
      (v0MemCons (.tail _ (.tail _ (.head _)))
        (v0MemCons (.tail _ (.head _))
          (v0MemCons (.head _)
            (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil)))) ?_
    refine v0Cut1 (.imp (.lt (.var TOut) (.var TOut)) (.eq (.var rmOut) .zero))
      (v0ImpR _ _ (v0ArithBot2 (.lt (.var TOut) (.var TOut)) (.lt (.var TOut) (.var TOut)) rfl rfl
        (fun _ _ h1 _ => by dsimp only [satArithAtomP] at h1; omega)
        (.head _) (.head _))) ?_
    have s8 : ∀ {φ a0 a1 a2 a3 a4 a5 a6 a7 a8 : SigmaB0Form} {l : List SigmaB0Form},
        φ ∈ l → φ ∈ a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: l :=
      fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))))
    refine v0CutW (dfsStepGoodAt spec W_walk W_dfs mj0 (.var m0) (.var TOut) (.var TOut))
      (v0_dfsStepGoodAt_rootEndpoint spec W_walk W_dfs m0 j0 (.var TOut) (.var TOut) (.var rmOut))
      (v0MemCons (s8 (hSub (atB 14 (by decide))))
        (v0MemCons (s8 (hSub (atB 13 (by decide))))
          (v0MemCons (s8 (hSub (atB 12 (by decide))))
            (v0MemCons (s8 (hSub (atB 11 (by decide))))
              (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
                (v0MemCons (.head _)
                  (v0MemCons (.tail _ (.head _)) v0MemNil))))))) ?_
    have s9 : ∀ {φ z0 a0 a1 a2 a3 a4 a5 a6 a7 a8 : SigmaB0Form} {l : List SigmaB0Form},
        φ ∈ l → φ ∈ z0 :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: l :=
      fun h => .tail _ (s8 h)
    refine v0Cut1 (dfsRunGoodForm spec W_walk W_dfs mj0 (.var m0) (.var TOut) (.var rmOut))
      (v0_dfsRunGood_intro spec W_walk W_dfs mj0 (.var m0) (.var TOut) (.var rmOut) rmOut
        (v0W (.ax (.le .one (.var TOut)))
          (v0MemCons (s9 (hSub (atB 29 (by decide)))) v0MemNil) (by v0m))
        (v0W (.ax (.le (.mul (.add (.var TOut) (numConst 8)) (dfsCube (.var m0))) (dfsS spec)))
          (v0MemCons (s9 (hSub (atB 32 (by decide)))) v0MemNil) (by v0m))
        (v0W (.ax (.le .one (.var rmOut)))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.tail _ (.tail _ (.head _)))))))))) v0MemNil) (by v0m))
        (v0W (.ax (.lt (.var rmOut) (numConst 3)))
          (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
            (.head _)))))))) v0MemNil) (by v0m))
        (v0W (.ax (.mem ((dfsJobSpec spec W_walk).cellIdx mj0 (.var TOut)
            (dfsPack spec .one .zero .zero (.var rmOut))) W_dfs))
          (v0MemCons (.tail _ (.tail _ (.head _))) v0MemNil) (by v0m))
        fun τ _ => by
          refine v0ArithOr (.lt (.var τ) (.var TOut)) (.le (.var TOut) (.var τ)) rfl rfl
            (fun ρ L => by
              simp only [satArithAtom, NumTerm.evalLen]
              exact (Nat.lt_or_ge (ρ τ) (ρ TOut)).imp decide_eq_true decide_eq_true) ?_ ?_
          · -- `τ < TOut` -> `τ < TOutExpr` -> `hPrefixGood τ`!
            refine v0Cut1 (.lt (.var τ) TOutExpr)
              (v0Arith2 (.lt (.var τ) (.var TOut)) (.eq (.var TOut) TOutExpr)
                (.lt (.var τ) TOutExpr) rfl rfl rfl
                (fun _ _ h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
                (.head _) (.tail _ (.tail _ (s9 (hSub (atB 40 (by decide)))))) (by v0m)) ?_
            have sP : ∀ {φ b1 b2 b3 z0 a0 a1 a2 a3 a4 a5 a6 a7 a8 : SigmaB0Form}
                {l : List SigmaB0Form},
                φ ∈ l →
                φ ∈ b1 :: b2 :: b3 :: z0 :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: l :=
              fun h => .tail _ (.tail _ (.tail _ (s9 h)))
            exact v0WL (hPrefixGood τ)
              (v0MemCons (.head _)
                (v0MemCons (sP (hSub (atB 14 (by decide))))
                (v0MemCons (sP (hSub (atB 13 (by decide))))
                (v0MemCons (sP (hSub (atB 12 (by decide))))
                (v0MemCons (sP (hSub (atB 9 (by decide))))
                (v0MemCons (sP (hSub (atB 8 (by decide))))
                (v0MemCons (sP (hSub (atB 21 (by decide))))
                (v0MemCons (sP (hSub (atB 20 (by decide))))
                (v0MemCons (sP (hSub (atB 19 (by decide))))
                (v0MemCons (sP (hSub (atB 18 (by decide))))
                (v0MemCons (sP (hSub (atB 17 (by decide))))
                (v0MemCons (sP (hSub (atB 16 (by decide))))
                (v0MemCons (sP (hSub (atB 15 (by decide))))
                (v0MemCons (sP (hSub (atB 28 (by decide))))
                (v0MemCons (sP (hSub (atB 27 (by decide))))
                (v0MemCons (sP (hSub (atB 26 (by decide))))
                (v0MemCons (sP (hSub (atB 25 (by decide))))
                (v0MemCons (sP (hSub (atB 24 (by decide))))
                (v0MemCons (sP (hSub (atB 23 (by decide))))
                (v0MemCons (sP (hSub (atB 22 (by decide))))
                (v0MemCons (sP (hSub (atB 7 (by decide))))
                (v0MemCons (sP (hSub (atB 6 (by decide))))
                (v0MemCons (sP (hSub (atB 5 (by decide))))
                (v0MemCons (sP (hSub (atB 4 (by decide))))
                (v0MemCons (sP (hSub (atB 3 (by decide))))
                (v0MemCons (sP (hSub (atB 2 (by decide))))
                (v0MemCons (sP (hSub (atB 1 (by decide))))
                (v0MemCons (sP (hG hc0.1)) (v0MemCons (sP (hG hc0.2.1))
                (v0MemCons (sP (hG hc0.2.2.1)) (v0MemCons (sP (hG hc0.2.2.2))
                (v0MemCons (sP (hG hc1.1)) (v0MemCons (sP (hG hc1.2.1))
                (v0MemCons (sP (hG hc1.2.2.1)) (v0MemCons (sP (hG hc1.2.2.2))
                (v0MemCons (sP (hG hc2.1)) (v0MemCons (sP (hG hc2.2.1))
                (v0MemCons (sP (hG hc2.2.2.1)) (v0MemCons (sP (hG hc2.2.2.2))
                (v0MemCons (sP (hG hc3.1)) (v0MemCons (sP (hG hc3.2.1))
                (v0MemCons (sP (hG hc3.2.2.1)) (v0MemCons (sP (hG hc3.2.2.2))
                (v0MemCons (sP (hG hc4.1)) (v0MemCons (sP (hG hc4.2.1))
                (v0MemCons (sP (hG hc4.2.2.1)) (v0MemCons (sP (hG hc4.2.2.2))
                (v0MemCons (sP (hG hc5.1)) (v0MemCons (sP (hG hc5.2.1))
                (v0MemCons (sP (hG hc5.2.2.1)) (v0MemCons (sP (hG hc5.2.2.2))
                (v0MemCons (sP (hG hc6.1)) (v0MemCons (sP (hG hc6.2.1))
                (v0MemCons (sP (hG hc6.2.2.1)) (v0MemCons (sP (hG hc6.2.2.2))
                  v0MemNil)))))))))))))))))))))))))))))))))))))))))))))))))))))))
          · -- `TOut ≤ τ` ∧ `τ < TOut + 1` -> `TOut = τ`!
            refine v0Cut1 (.eq (.var TOut) (.var τ))
              (v0Arith2 (.le (.var TOut) (.var τ)) (.lt (.var τ) (.add (.var TOut) .one))
                (.eq (.var TOut) (.var τ)) rfl rfl rfl
                (fun _ _ h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                (.head _) (.tail _ (.head _)) (by v0m)) ?_
            let Aτ : List SigmaB0Form := [.eq (.var TOut) (.var τ)]
            have hAτ : ∀ γ ∈ Aτ, γ.isArithAtom = true := fun γ hγ => by
              rcases List.mem_singleton.mp hγ with rfl; rfl
            exact v0WL (v0ShapeEqCond Aτ hAτ _ _
              (sameArithShapeEnv_dfsStepGoodAt spec W_walk W_dfs
                (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                (fun _ _ hsat => of_decide_eq_true (hsat _ (.head _))))).1
              (v0MemCons (.head _) (v0MemCons (.tail _ (.tail _ (.tail _ (.head _)))) v0MemNil))) ?_
    have s10 : ∀ {φ c0 z0 a0 a1 a2 a3 a4 a5 a6 a7 a8 : SigmaB0Form} {l : List SigmaB0Form},
        φ ∈ l → φ ∈ c0 :: z0 :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: l :=
      fun h => .tail _ (s9 h)
    exact v0WL (k b0 b1 b2 b3 b4 b5 b6 TOut rmOut (by omega) hb1 hb2 hb3 hb4 hb5 hb6 hTOut hrmOut)
      (v0MemCons (s10 (hSub (atB 30 (by decide))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        (v0MemCons (s10 (hSub (atB 39 (by decide))))
        (v0MemCons (s10 (hSub (atB 38 (by decide))))
        (v0MemCons (s10 (hSub (atB 37 (by decide))))
        (v0MemCons (s10 (hSub (atB 36 (by decide))))
        (v0MemCons (s10 (hSub (atB 35 (by decide))))
        (v0MemCons (s10 (hSub (atB 34 (by decide))))
        (v0MemCons (s10 (hSub (atB 33 (by decide))))
        (v0MemCons (s10 (hSub (atB 54 (by decide))))
        (v0MemCons (s10 (hSub (atB 52 (by decide))))
        (v0MemCons (s10 (hSub (atB 50 (by decide))))
        (v0MemCons (s10 (hSub (atB 48 (by decide))))
        (v0MemCons (s10 (hSub (atB 46 (by decide))))
        (v0MemCons (s10 (hSub (atB 44 (by decide))))
        (v0MemCons (s10 (hSub (atB 42 (by decide))))
        (v0MemCons (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
        (v0MemCons (.head _)
          fun _ hx => s10 (hG hx)))))))))))))))))))
  -- Finally, split `v0LEM (dfsGateForm spec m0 j0 m7T)` and bind `rmOut` via `v0LetTerm`!
  have lift9 : ∀ {x e1 e2 e3 e4 e5 e6 e7 e8 e9 : SigmaB0Form} {l : List SigmaB0Form},
      x ∈ l → x ∈ e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: e8 :: e9 :: l :=
    fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))))
  refine v0LEM (dfsGateForm spec m0 j0 m7T) ?_ ?_
  · refine v0LetTerm (numConst 2) TOut fun rmOut hrmOut => ?_
    refine v0Cut1 (.or (.and (dfsGateForm spec m0 j0 m7T) (.eq (.var rmOut) (numConst 2)))
        (.and (.neg (dfsGateForm spec m0 j0 m7T)) (.eq (.var rmOut) .one)))
      (.orR₁ _ _ (.andR _ _
        (v0W (.ax (dfsGateForm spec m0 j0 m7T)) (v0MemCons (.tail _ (.head _)) v0MemNil) (by v0m))
        (v0W (.ax (.eq (.var rmOut) (numConst 2))) (v0MemCons (.head _) v0MemNil) (by v0m)))) ?_
    exact runFinish rmOut hrmOut (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
      (fun h => .tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))
      (fun h => .tail _ (.tail _ (.tail _ (lift9 (lift6 (lift25 (lift37 h)))))))
  · refine v0LetTerm .one TOut fun rmOut hrmOut => ?_
    refine v0Cut1 (.or (.and (dfsGateForm spec m0 j0 m7T) (.eq (.var rmOut) (numConst 2)))
        (.and (.neg (dfsGateForm spec m0 j0 m7T)) (.eq (.var rmOut) .one)))
      (.orR₂ _ _ (.andR _ _
        (v0W (.ax (.neg (dfsGateForm spec m0 j0 m7T))) (v0MemCons (.tail _ (.head _)) v0MemNil) (by v0m))
        (v0W (.ax (.eq (.var rmOut) .one)) (v0MemCons (.head _) v0MemNil) (by v0m)))) ?_
    exact runFinish rmOut hrmOut (.head _) (.tail _ (.tail _ (.tail _ (.head _))))
      (fun h => .tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))
      (fun h => .tail _ (.tail _ (.tail _ (lift9 (lift6 (lift25 (lift37 h)))))))

end PNP.VLVNLSecondOrder
