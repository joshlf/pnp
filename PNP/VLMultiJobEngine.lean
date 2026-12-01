/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLMultiRunCore

/-!
# `VL` Multi-Job Deterministic Execution Engine

This module builds the concatenated multi-job `PATH` execution engine inside Cook–Nguyen's `VL`
(`VLProof = CookNguyenProof .vl`) atop `vl_det_func_path` (`PNP.VLMultiRunCore`):

1. **Multi-Job Specification (`VLJobSpec`, `multiRunForm`):**
   Specifies `K` independent deterministic `Σ^B_0`-defined state machines (`0 ≤ k < K`, state
   space `[0, V)`, step horizon `S`), each with a total functional initial-state predicate
   `init(k, u)` and total functional transition `step(k, u, v)`.
2. **Single-`PATH` Multi-Job Executor (`vl_multi_run`):**
   Packs all `K` jobs sequentially onto the state space `(k, r, u) ∈ K × (S + 2) × V` with
   reset frames `r = 0`, execution steps `1 ≤ r ≤ S`, and job-handoff frames `r = S + 1`,
   running a single `vl_det_func_path` call and extracting `Y[k, t, x] ↔ P(k * (S + 2) + t + 1,
   (k, t + 1, x))` via `Σ^B_0`-comprehension.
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
  v0step6; v0step6; v0step6; v0step6))

/-! ## Section 1: Multi-Job Specification `VLJobSpec` & `multiRunForm` -/

/-- Specification of `K` independent deterministic `Σ^B_0`-defined state machines on `[0, V)`
running for `S` steps each. -/
structure VLJobSpec where
  -- Number of jobs `K` (`0 ≤ k < K`).
  kTerm : NumTerm
  -- Number of states `V` per job (`0 ≤ u < V`).
  vTerm : NumTerm
  -- Step horizon `S` per job (`0 ≤ t ≤ S`).
  sTerm : NumTerm
  -- Numeric variable indexing the job `k < K`.
  kVar : Nat
  -- Numeric variable indexing the initial / current state `u < V`.
  uVar : Nat
  -- Numeric variable indexing the next state `v < V`.
  vVar : Nat
  -- Initial-state relation `init(k, u)` for job `k` and state `u`.
  init : SigmaB0Form
  -- Transition relation `step(k, u, v)` from state `u` to state `v` in job `k`.
  step : SigmaB0Form
  -- The three bound variables `kVar`, `uVar`, `vVar` are pairwise distinct.
  vars_distinct : kVar ≠ uVar ∧ kVar ≠ vVar ∧ uVar ≠ vVar
  -- `kTerm` does not mention `kVar`, `uVar`, or `vVar`.
  kTerm_fresh : kTerm.maxVar < min kVar (min uVar vVar)
  -- `vTerm` does not mention `kVar`, `uVar`, or `vVar`.
  vTerm_fresh : vTerm.maxVar < min kVar (min uVar vVar)
  -- `sTerm` does not mention `kVar`, `uVar`, or `vVar`.
  sTerm_fresh : sTerm.maxVar < min kVar (min uVar vVar)

/-- Upper bound on all numeric variables appearing in a `VLJobSpec`. -/
def VLJobSpec.maxNumVar (job : VLJobSpec) : Nat :=
  max (max job.kTerm.maxVar (max job.vTerm.maxVar job.sTerm.maxVar))
    (max (max job.kVar (max job.uVar job.vVar)) (max job.init.maxVar job.step.maxVar))

/-- Whether string variable `Z` occurs in a `VLJobSpec`. -/
def VLJobSpec.hasStrVar (job : VLJobSpec) (Z : Nat) : Bool :=
  job.kTerm.hasStrVar Z || job.vTerm.hasStrVar Z || job.sTerm.hasStrVar Z ||
    job.init.hasStrVar Z || job.step.hasStrVar Z

/-- Output-length term `K * (S + 1) * V` for `multiRunForm job Y`. -/
def VLJobSpec.lenTerm (job : VLJobSpec) : NumTerm :=
  .mul (.mul job.kTerm (.add job.sTerm .one)) job.vTerm

/-- Flat bit index `(k * (S + 1) + t) * V + x` for job `k`, step `t`, state `x`. -/
def VLJobSpec.cellIdx (job : VLJobSpec) (k t x : NumTerm) : NumTerm :=
  .add (.mul (.add (.mul k (.add job.sTerm .one)) t) job.vTerm) x

/-- Substituted initial-state formula `init(k, u)` at fresh numeric variables `k, u`. -/
def VLJobSpec.initAt (job : VLJobSpec) (k u : Nat) : SigmaB0Form :=
  (job.init.substNum job.kVar (.var k)).substNum job.uVar (.var u)

/-- Substituted transition formula `step(k, u, v)` at fresh numeric variables `k, u, v`. -/
def VLJobSpec.stepAt (job : VLJobSpec) (k u v : Nat) : SigmaB0Form :=
  ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u)).substNum job.vVar (.var v)

/-- `SameArithShapeEnv` linking `job.init` under `kVar ↦ k, uVar ↦ u` to `job.initAt k u`. -/
theorem VLJobSpec.initAt_shape (job : VLJobSpec) {A : List SigmaB0Form} (k u : Nat)
    (hk : job.maxNumVar < k) :
    SameArithShapeEnv A
      (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar (.var u))
      NumTerm.var job.init (job.initAt k u) := by
  have hk_ne_u : k ≠ job.uVar := by dsimp only [VLJobSpec.maxNumVar] at hk; omega
  have h1 := sameArithShapeEnv_substVar (A := A) job.kVar k job.init
    (updateEnv NumTerm.var job.uVar (.var u))
  rw [updateEnv_ne _ _ hk_ne_u, updateEnv_swap_term (Ne.symm job.vars_distinct.1)] at h1
  have h2 := sameArithShapeEnv_substVar (A := A) job.uVar u
    (job.init.substNum job.kVar (.var k)) NumTerm.var
  exact sameArithShapeEnv_trans h1 h2

/-- `SameArithShapeEnv` linking `job.step` under `(kVar, uVar, vVar) ↦ (k, u, v)` to
`job.stepAt k u v`. -/
theorem VLJobSpec.stepAt_shape (job : VLJobSpec) {A : List SigmaB0Form} (k u v : Nat)
    (hk : job.maxNumVar < k) (hu : job.maxNumVar < u) :
    SameArithShapeEnv A
      (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k))
        job.uVar (.var u)) job.vVar (.var v))
      NumTerm.var job.step (job.stepAt k u v) := by
  have hk_ne_u : k ≠ job.uVar := by dsimp only [VLJobSpec.maxNumVar] at hk; omega
  have hk_ne_v : k ≠ job.vVar := by dsimp only [VLJobSpec.maxNumVar] at hk; omega
  have hu_ne_v : u ≠ job.vVar := by dsimp only [VLJobSpec.maxNumVar] at hu; omega
  let eUV := updateEnv (updateEnv NumTerm.var job.uVar (.var u)) job.vVar (.var v)
  have h1 := sameArithShapeEnv_substVar (A := A) job.kVar k job.step eUV
  have h1k : eUV k = .var k := by
    dsimp only [eUV]; rw [updateEnv_ne _ _ hk_ne_v, updateEnv_ne _ _ hk_ne_u]
  have hsw : updateEnv eUV job.kVar (.var k) =
      updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k))
        job.uVar (.var u)) job.vVar (.var v) := by
    dsimp only [eUV]
    rw [updateEnv_swap_term (Ne.symm job.vars_distinct.2.1),
        updateEnv_swap_term (Ne.symm job.vars_distinct.1)]
  rw [h1k, hsw] at h1
  have h2 := sameArithShapeEnv_substVar (A := A) job.uVar u
    (job.step.substNum job.kVar (.var k)) (updateEnv NumTerm.var job.vVar (.var v))
  rw [updateEnv_ne _ _ hu_ne_v, updateEnv_swap_term (Ne.symm job.vars_distinct.2.2)] at h2
  have h3 := sameArithShapeEnv_substVar (A := A) job.vVar v
    ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u)) NumTerm.var
  exact sameArithShapeEnv_trans h1 (sameArithShapeEnv_trans h2 h3)

/-- Pure `Σ^B_0` specification `multiRunForm job Y` stating that string `Y` stores the exact
step-by-step trajectory of every job `k < K` for `0 ≤ t ≤ S`. -/
def multiRunForm (job : VLJobSpec) (Y : Nat) : SigmaB0Form :=
  let t1 := job.maxNumVar + 1
  .bAll job.kVar job.kTerm
    (.and
      (.bAll job.uVar job.vTerm
        (.iff (.mem (job.cellIdx (.var job.kVar) .zero (.var job.uVar)) Y) job.init))
      (.bAll t1 job.sTerm
        (.bAll job.vVar job.vTerm
          (.iff (.mem (job.cellIdx (.var job.kVar) (.add (.var t1) .one) (.var job.vVar)) Y)
            (.bEx job.uVar job.vTerm
              (.and (.mem (job.cellIdx (.var job.kVar) (.var t1) (.var job.uVar)) Y)
                job.step))))))

/-- `multiRunForm job Y` does not reference any string variable `Z ≠ Y` absent from `job`. -/
theorem multiRunForm_hasStrVar (job : VLJobSpec) (Y Z : Nat)
    (hZY : Z ≠ Y) (hZ : job.hasStrVar Z = false) :
    (multiRunForm job Y).hasStrVar Z = false := by
  dsimp only [VLJobSpec.hasStrVar] at hZ
  simp only [Bool.or_eq_false_iff] at hZ
  dsimp only [multiRunForm, VLJobSpec.cellIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZ.1.1.1.1, hZ.1.1.1.2, hZ.1.1.2, hZ.1.2, hZ.2, Ne.symm hZY]

/-- Renaming `Y` to `Z` in `multiRunForm job Y` yields `multiRunForm job Z` whenever `Y` is fresh
for `job`. -/
theorem sigmaB0RenameStr_multiRunForm (job : VLJobSpec) (Y Z : Nat)
    (hY : job.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (multiRunForm job Y) = multiRunForm job Z := by
  dsimp only [VLJobSpec.hasStrVar] at hY
  simp only [Bool.or_eq_false_iff] at hY
  have hk := numTermRenameStr_unused Y Z job.kTerm hY.1.1.1.1
  have hv := numTermRenameStr_unused Y Z job.vTerm hY.1.1.1.2
  have hs := numTermRenameStr_unused Y Z job.sTerm hY.1.1.2
  have hi := sigmaB0RenameStr_unused Y Z job.init hY.1.2
  have hst := sigmaB0RenameStr_unused Y Z job.step hY.2
  dsimp only [multiRunForm, VLJobSpec.cellIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [hk, hv, hs, hi, hst]

/-! ## Section 2: Packed Sequential Execution Graph & `vl_multi_run` -/

private def jobRVar (job : VLJobSpec) : Nat := job.maxNumVar + 1
private def jobW1Var (job : VLJobSpec) : Nat := job.maxNumVar + 2
private def jobW2Var (job : VLJobSpec) : Nat := job.maxNumVar + 3

/-- Per-job frame count `S + 2` (reset `r = 0`, steps `1 ≤ r ≤ S`, handoff `r = S + 1`). -/
def packedR (job : VLJobSpec) : NumTerm := .add (.add job.sTerm .one) .one
/-- Total packed step horizon `K * (S + 2)`. -/
def packedT (job : VLJobSpec) : NumTerm := .mul job.kTerm (packedR job)
/-- Total packed vertex count `K * (S + 2) * V`. -/
def packedA (job : VLJobSpec) : NumTerm := .mul (packedT job) job.vTerm
private def packedQ (job : VLJobSpec) (k r : NumTerm) : NumTerm := .add (.mul k (packedR job)) r
private def packedIdx (job : VLJobSpec) (k r x : NumTerm) : NumTerm :=
  .add (.mul (packedQ job k r) job.vTerm) x

private def packedBranches (job : VLJobSpec) (k r w2 : NumTerm) : SigmaB0Form :=
  .or
    (.and (.eq r .zero)
      (.bEx job.uVar job.vTerm
        (.and job.init (.eq w2 (packedIdx job k .one (.var job.uVar))))))
    (.or
      (.and (.and (.lt .zero r) (.lt r (.add job.sTerm .one)))
        (.bEx job.vVar job.vTerm
          (.and job.step (.eq w2 (packedIdx job k (.add r .one) (.var job.vVar))))))
      (.or
        (.and (.and (.eq r (.add job.sTerm .one)) (.lt (.add k .one) job.kTerm))
          (.eq w2 (packedIdx job (.add k .one) .zero .zero)))
        (.and (.and (.eq r (.add job.sTerm .one)) (.eq (.add k .one) job.kTerm))
          (.eq w2 .zero))))

private def packedBranchesAt (job : VLJobSpec) (k r u : Nat) (w2 : NumTerm) : SigmaB0Form :=
  .or
    (.and (.eq (.var r) .zero)
      (.bEx job.uVar job.vTerm
        (.and (job.init.substNum job.kVar (.var k))
          (.eq w2 (packedIdx job (.var k) .one (.var job.uVar))))))
    (.or
      (.and (.and (.lt .zero (.var r)) (.lt (.var r) (.add job.sTerm .one)))
        (.bEx job.vVar job.vTerm
          (.and ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
            (.eq w2 (packedIdx job (.var k) (.add (.var r) .one) (.var job.vVar))))))
      (.or
        (.and (.and (.eq (.var r) (.add job.sTerm .one)) (.lt (.add (.var k) .one) job.kTerm))
          (.eq w2 (packedIdx job (.add (.var k) .one) .zero .zero)))
        (.and (.and (.eq (.var r) (.add job.sTerm .one)) (.eq (.add (.var k) .one) job.kTerm))
          (.eq w2 .zero))))

private def packedStepAt (job : VLJobSpec) (w1 w2 : NumTerm) : SigmaB0Form :=
  let rVar := jobRVar job
  .bEx job.kVar job.kTerm
    (.bEx rVar (packedR job)
      (.bEx job.uVar job.vTerm
        (.and (.eq w1 (packedIdx job (.var job.kVar) (.var rVar) (.var job.uVar)))
          (packedBranches job (.var job.kVar) (.var rVar) w2))))

/-- Packed single-graph `VLFuncGraphSpec` concatenating all `K` jobs of `job`. -/
def packedSpec (job : VLJobSpec) : VLFuncGraphSpec where
  aTerm := packedA job
  sTerm := packedT job
  uVar := jobW1Var job
  vVar := jobW2Var job
  step := packedStepAt job (.var (jobW1Var job)) (.var (jobW2Var job))
  vars_distinct := by dsimp only [jobW1Var, jobW2Var]; omega
  aTerm_fresh := by
    have hk : job.kTerm.maxVar ≤ job.maxNumVar :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hs : job.sTerm.maxVar ≤ job.maxNumVar :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hv : job.vTerm.maxVar ≤ job.maxNumVar :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    dsimp only [packedA, packedT, packedR, NumTerm.maxVar, jobW1Var, jobW2Var]
    repeat first | apply Nat.lt_min.mpr; constructor | apply Nat.max_lt.mpr; constructor | omega
  sTerm_fresh := by
    have hk : job.kTerm.maxVar ≤ job.maxNumVar :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hs : job.sTerm.maxVar ≤ job.maxNumVar :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    dsimp only [packedT, packedR, NumTerm.maxVar, jobW1Var, jobW2Var]
    repeat first | apply Nat.lt_min.mpr; constructor | apply Nat.max_lt.mpr; constructor | omega

/-- `packedSpec job` does not reference any string variable absent from `job`. -/
theorem packedSpec_hasStrVar (job : VLJobSpec) (Z : Nat) (hZ : job.hasStrVar Z = false) :
    (packedSpec job).hasStrVar Z = false := by
  dsimp only [VLJobSpec.hasStrVar] at hZ
  simp only [Bool.or_eq_false_iff] at hZ
  dsimp only [VLFuncGraphSpec.hasStrVar, packedSpec, packedA, packedT, packedR,
    packedStepAt, packedBranches, packedIdx, packedQ, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZ.1.1.1.1, hZ.1.1.1.2, hZ.1.1.2, hZ.1.2, hZ.2]

private theorem job_props (job : VLJobSpec) :
    job.kTerm.maxVar ≤ job.maxNumVar ∧ job.vTerm.maxVar ≤ job.maxNumVar ∧
    job.sTerm.maxVar ≤ job.maxNumVar ∧ job.kVar ≤ job.maxNumVar ∧
    job.uVar ≤ job.maxNumVar ∧ job.vVar ≤ job.maxNumVar ∧
    job.init.maxVar ≤ job.maxNumVar ∧ job.step.maxVar ≤ job.maxNumVar := by
  have h1 : max job.kTerm.maxVar (max job.vTerm.maxVar job.sTerm.maxVar) ≤ job.maxNumVar :=
    Nat.le_max_left _ _
  have h2 : max (max job.kVar (max job.uVar job.vVar)) (max job.init.maxVar job.step.maxVar) ≤
      job.maxNumVar := Nat.le_max_right _ _
  have h1b := Nat.le_trans (Nat.le_max_right _ _) h1
  have h2a := Nat.le_trans (Nat.le_max_left _ _) h2
  have h2b := Nat.le_trans (Nat.le_max_right _ _) h2
  have h2au := Nat.le_trans (Nat.le_max_right _ _) h2a
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) h1, Nat.le_trans (Nat.le_max_left _ _) h1b,
    Nat.le_trans (Nat.le_max_right _ _) h1b, Nat.le_trans (Nat.le_max_left _ _) h2a,
    Nat.le_trans (Nat.le_max_left _ _) h2au, Nat.le_trans (Nat.le_max_right _ _) h2au,
    Nat.le_trans (Nat.le_max_left _ _) h2b, Nat.le_trans (Nat.le_max_right _ _) h2b⟩

private theorem packedBranchesAt_shape (job : VLJobSpec) {A : List SigmaB0Form}
    (k r u w2 : Nat) (s1 : NumTerm)
    (hk : job.maxNumVar + 3 < k) (hr : job.maxNumVar + 3 < r)
    (hu : job.maxNumVar + 3 < u) (hw2 : job.maxNumVar + 3 < w2) :
    SameArithShapeEnv A
      (updateEnv (updateEnv (updateEnv
        (updateEnv (updateEnv NumTerm.var (jobW1Var job) s1) (jobW2Var job) (.var w2))
        job.kVar (.var k)) (jobRVar job) (.var r)) job.uVar (.var u))
      NumTerm.var
      (packedBranches job (.var job.kVar) (.var (jobRVar job)) (.var (jobW2Var job)))
      (packedBranchesAt job k r u (.var w2)) := by
  have hp := job_props job
  let e0 := updateEnv (updateEnv NumTerm.var (jobW1Var job) s1) (jobW2Var job) (.var w2)
  let eK := updateEnv e0 job.kVar (.var k)
  let eKR := updateEnv eK (jobRVar job) (.var r)
  let eKRU := updateEnv eKR job.uVar (.var u)
  have heKRU_k : eKRU job.kVar = .var k := by
    dsimp only [eKRU, eKR, eK]
    rw [updateEnv_ne _ _ job.vars_distinct.1,
        updateEnv_ne _ _ (by dsimp only [jobRVar]; omega), updateEnv_same]
  have heKRU_r : eKRU (jobRVar job) = .var r := by
    dsimp only [eKRU, eKR]
    rw [updateEnv_ne _ _ (by dsimp only [jobRVar]; omega), updateEnv_same]
  have heKRU_w2 : eKRU (jobW2Var job) = .var w2 := by
    dsimp only [eKRU, eKR, eK, e0]
    rw [updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
        updateEnv_ne _ _ (by dsimp only [jobW2Var, jobRVar]; omega),
        updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega), updateEnv_same]
  have hV_eKRU : ∀ ρ L, evalSub eKRU ρ L job.vTerm = job.vTerm.evalLen ρ L := fun ρ L =>
    evalSub_congr_maxVar eKRU NumTerm.var ρ L job.vTerm fun y hy => by
      have := job.vTerm_fresh
      dsimp only [eKRU, eKR, eK, e0]
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
          updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega)]
  have hS_eKRU : ∀ ρ L, evalSub eKRU ρ L job.sTerm = job.sTerm.evalLen ρ L := fun ρ L =>
    evalSub_congr_maxVar eKRU NumTerm.var ρ L job.sTerm fun y hy => by
      have := job.sTerm_fresh
      dsimp only [eKRU, eKR, eK, e0]
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
          updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega)]
  have hK_eKRU : ∀ ρ L, evalSub eKRU ρ L job.kTerm = job.kTerm.evalLen ρ L := fun ρ L =>
    evalSub_congr_maxVar eKRU NumTerm.var ρ L job.kTerm fun y hy => by
      have := job.kTerm_fresh
      dsimp only [eKRU, eKR, eK, e0]
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
          updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
          updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega)]
  have hR_eKRU : ∀ ρ L, evalSub eKRU ρ L (packedR job) = (packedR job).evalLen ρ L := fun ρ L => by
    show evalSub eKRU ρ L job.sTerm + 1 + 1 = job.sTerm.evalLen ρ L + 1 + 1
    rw [hS_eKRU ρ L]
  dsimp only [packedBranches, packedBranchesAt]
  refine ⟨⟨fun ρ L _ => by
      show (eKRU (jobRVar job)).evalLen ρ L = 0 ↔ ρ r = 0
      rw [heKRU_r]; rfl,
    ⟨fun ρ L _ => hV_eKRU ρ L, fun su => ⟨by
      have hsub := sameArithShapeEnv_substVar (A := A) job.kVar k job.init
        (updateEnv NumTerm.var job.uVar su)
      rw [updateEnv_ne _ _ (by omega)] at hsub
      have hself : SameArithShapeEnv A (updateEnv eKRU job.uVar su)
          (updateEnv (updateEnv NumTerm.var job.uVar su) job.kVar (.var k))
          job.init job.init :=
        sameArithShapeEnv_self A job.init _ _ fun y hy ρ L _ => by
          rcases Decidable.em (y = job.uVar) with rfl | hyu
          · simp [updateEnv, Ne.symm job.vars_distinct.1]
          · rcases Decidable.em (y = job.kVar) with rfl | hyk
            · rw [updateEnv_ne _ _ hyu, updateEnv_same, heKRU_k]
            · dsimp only [eKRU, eKR, eK, e0]
              rw [updateEnv_ne _ _ hyu, updateEnv_ne _ _ hyu,
                  updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
                  updateEnv_ne _ _ hyk,
                  updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
                  updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
                  updateEnv_ne _ _ hyk, updateEnv_ne _ _ hyu]
      exact sameArithShapeEnv_trans hself hsub,
     fun ρ L _ => by
      have hS1 : evalSub (updateEnv eKRU job.uVar su) ρ L job.sTerm = job.sTerm.evalLen ρ L :=
        evalSub_congr_maxVar _ NumTerm.var ρ L job.sTerm fun y hy => by
          have := job.sTerm_fresh
          dsimp only [eKRU, eKR, eK, e0]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
              updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega)]
      have hV1 : evalSub (updateEnv eKRU job.uVar su) ρ L job.vTerm = job.vTerm.evalLen ρ L :=
        evalSub_congr_maxVar _ NumTerm.var ρ L job.vTerm fun y hy => by
          have := job.vTerm_fresh
          dsimp only [eKRU, eKR, eK, e0]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
              updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega)]
      have hS2 := evalSub_upd_fresh job.uVar (t := job.sTerm)
        (by have := job.sTerm_fresh; omega) su ρ L
      have hV2 := evalSub_upd_fresh job.uVar (t := job.vTerm)
        (by have := job.vTerm_fresh; omega) su ρ L
      have hk1 : updateEnv eKRU job.uVar su job.kVar = .var k := by
        rw [updateEnv_ne _ _ job.vars_distinct.1]; exact heKRU_k
      have hk2 : updateEnv NumTerm.var job.uVar su k = .var k := updateEnv_ne _ _ (by omega)
      have hw1 : updateEnv eKRU job.uVar su (jobW2Var job) = .var w2 := by
        rw [updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega)]; exact heKRU_w2
      have hw2_ne : updateEnv NumTerm.var job.uVar su w2 = .var w2 := updateEnv_ne _ _ (by omega)
      show (updateEnv eKRU job.uVar su (jobW2Var job)).evalLen ρ L =
          ((updateEnv eKRU job.uVar su job.kVar).evalLen ρ L *
              (evalSub (updateEnv eKRU job.uVar su) ρ L job.sTerm + 1 + 1) + 1) *
            evalSub (updateEnv eKRU job.uVar su) ρ L job.vTerm +
            (updateEnv eKRU job.uVar su job.uVar).evalLen ρ L ↔
        (updateEnv NumTerm.var job.uVar su w2).evalLen ρ L =
          ((updateEnv NumTerm.var job.uVar su k).evalLen ρ L *
              (evalSub (updateEnv NumTerm.var job.uVar su) ρ L job.sTerm + 1 + 1) + 1) *
            evalSub (updateEnv NumTerm.var job.uVar su) ρ L job.vTerm +
            (updateEnv NumTerm.var job.uVar su job.uVar).evalLen ρ L
      rw [hw1, hw2_ne, hk1, hk2, hS1, hS2, hV1, hV2, updateEnv_same, updateEnv_same]⟩⟩⟩,
   ⟨⟨⟨fun ρ L _ => by
       show 0 < (eKRU (jobRVar job)).evalLen ρ L ↔ 0 < ρ r
       rw [heKRU_r]; rfl,
      fun ρ L _ => by
       show (eKRU (jobRVar job)).evalLen ρ L < evalSub eKRU ρ L job.sTerm + 1 ↔
         ρ r < job.sTerm.evalLen ρ L + 1
       rw [heKRU_r, hS_eKRU ρ L]; rfl⟩,
     ⟨fun ρ L _ => hV_eKRU ρ L, fun sv => ⟨by
       have h1 := sameArithShapeEnv_substVar (A := A) job.kVar k job.step
         (updateEnv (updateEnv NumTerm.var job.uVar (.var u)) job.vVar sv)
       rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)] at h1
       have h2 := sameArithShapeEnv_substVar (A := A) job.uVar u
         (job.step.substNum job.kVar (.var k)) (updateEnv NumTerm.var job.vVar sv)
       rw [updateEnv_ne _ _ (by omega),
           updateEnv_swap_term (Ne.symm job.vars_distinct.2.2) sv (.var u)] at h2
       have hself : SameArithShapeEnv A (updateEnv eKRU job.vVar sv)
           (updateEnv (updateEnv (updateEnv NumTerm.var job.uVar (.var u)) job.vVar sv)
             job.kVar (.var k)) job.step job.step :=
         sameArithShapeEnv_self A job.step _ _ fun y hy ρ L _ => by
           rcases Decidable.em (y = job.vVar) with rfl | hyv
           · simp [updateEnv, Ne.symm job.vars_distinct.2.1]
           · rcases Decidable.em (y = job.kVar) with rfl | hyk
             · rw [updateEnv_ne _ _ hyv, heKRU_k, updateEnv_same]
             · rcases Decidable.em (y = job.uVar) with rfl | hyu
               · dsimp only [eKRU]
                 rw [updateEnv_ne _ _ hyv, updateEnv_same, updateEnv_ne _ _ hyk,
                     updateEnv_ne _ _ hyv, updateEnv_same]
               · dsimp only [eKRU, eKR, eK, e0]
                 rw [updateEnv_ne _ _ hyv, updateEnv_ne _ _ hyu,
                     updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
                     updateEnv_ne _ _ hyk,
                     updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
                     updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
                     updateEnv_ne _ _ hyk, updateEnv_ne _ _ hyv, updateEnv_ne _ _ hyu]
       exact sameArithShapeEnv_trans hself (sameArithShapeEnv_trans h1 h2),
      fun ρ L _ => by
       have hS1 : evalSub (updateEnv eKRU job.vVar sv) ρ L job.sTerm = job.sTerm.evalLen ρ L :=
         evalSub_congr_maxVar _ NumTerm.var ρ L job.sTerm fun y hy => by
           have := job.sTerm_fresh
           dsimp only [eKRU, eKR, eK, e0]
           rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
               updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
               updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
               updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega)]
       have hV1 : evalSub (updateEnv eKRU job.vVar sv) ρ L job.vTerm = job.vTerm.evalLen ρ L :=
         evalSub_congr_maxVar _ NumTerm.var ρ L job.vTerm fun y hy => by
           have := job.vTerm_fresh
           dsimp only [eKRU, eKR, eK, e0]
           rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
               updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
               updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
               updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega)]
       have hS2 := evalSub_upd_fresh job.vVar (t := job.sTerm)
         (by have := job.sTerm_fresh; omega) sv ρ L
       have hV2 := evalSub_upd_fresh job.vVar (t := job.vTerm)
         (by have := job.vTerm_fresh; omega) sv ρ L
       have hk1 : updateEnv eKRU job.vVar sv job.kVar = .var k := by
         rw [updateEnv_ne _ _ job.vars_distinct.2.1]; exact heKRU_k
       have hk2 : updateEnv NumTerm.var job.vVar sv k = .var k := updateEnv_ne _ _ (by omega)
       have hr1 : updateEnv eKRU job.vVar sv (jobRVar job) = .var r := by
         rw [updateEnv_ne _ _ (by dsimp only [jobRVar]; omega)]; exact heKRU_r
       have hr2 : updateEnv NumTerm.var job.vVar sv r = .var r := updateEnv_ne _ _ (by omega)
       have hw1 : updateEnv eKRU job.vVar sv (jobW2Var job) = .var w2 := by
         rw [updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega)]; exact heKRU_w2
       have hw2_ne : updateEnv NumTerm.var job.vVar sv w2 = .var w2 := updateEnv_ne _ _ (by omega)
       show (updateEnv eKRU job.vVar sv (jobW2Var job)).evalLen ρ L =
           ((updateEnv eKRU job.vVar sv job.kVar).evalLen ρ L *
               (evalSub (updateEnv eKRU job.vVar sv) ρ L job.sTerm + 1 + 1) +
               ((updateEnv eKRU job.vVar sv (jobRVar job)).evalLen ρ L + 1)) *
             evalSub (updateEnv eKRU job.vVar sv) ρ L job.vTerm +
             (updateEnv eKRU job.vVar sv job.vVar).evalLen ρ L ↔
         (updateEnv NumTerm.var job.vVar sv w2).evalLen ρ L =
           ((updateEnv NumTerm.var job.vVar sv k).evalLen ρ L *
               (evalSub (updateEnv NumTerm.var job.vVar sv) ρ L job.sTerm + 1 + 1) +
               ((updateEnv NumTerm.var job.vVar sv r).evalLen ρ L + 1)) *
             evalSub (updateEnv NumTerm.var job.vVar sv) ρ L job.vTerm +
             (updateEnv NumTerm.var job.vVar sv job.vVar).evalLen ρ L
       rw [hw1, hw2_ne, hk1, hk2, hr1, hr2, hS1, hS2, hV1, hV2, updateEnv_same, updateEnv_same]⟩⟩⟩,
    ⟨⟨⟨fun ρ L _ => by
        show (eKRU (jobRVar job)).evalLen ρ L = evalSub eKRU ρ L job.sTerm + 1 ↔
          ρ r = job.sTerm.evalLen ρ L + 1
        rw [heKRU_r, hS_eKRU ρ L]; rfl,
       fun ρ L _ => by
        show (eKRU job.kVar).evalLen ρ L + 1 < evalSub eKRU ρ L job.kTerm ↔
          ρ k + 1 < job.kTerm.evalLen ρ L
        rw [heKRU_k, hK_eKRU ρ L]; rfl⟩,
      fun ρ L _ => by
        show (eKRU (jobW2Var job)).evalLen ρ L =
            (((eKRU job.kVar).evalLen ρ L + 1) * evalSub eKRU ρ L (packedR job) + 0) *
              evalSub eKRU ρ L job.vTerm + 0 ↔
          ρ w2 = ((ρ k + 1) * (packedR job).evalLen ρ L + 0) * job.vTerm.evalLen ρ L + 0
        rw [heKRU_w2, heKRU_k, hR_eKRU ρ L, hV_eKRU ρ L]; rfl⟩,
     ⟨⟨fun ρ L _ => by
        show (eKRU (jobRVar job)).evalLen ρ L = evalSub eKRU ρ L job.sTerm + 1 ↔
          ρ r = job.sTerm.evalLen ρ L + 1
        rw [heKRU_r, hS_eKRU ρ L]; rfl,
       fun ρ L _ => by
        show (eKRU job.kVar).evalLen ρ L + 1 = evalSub eKRU ρ L job.kTerm ↔
          ρ k + 1 = job.kTerm.evalLen ρ L
        rw [heKRU_k, hK_eKRU ρ L]; rfl⟩,
      fun ρ L _ => by
        show (eKRU (jobW2Var job)).evalLen ρ L = 0 ↔ ρ w2 = 0
        rw [heKRU_w2]; rfl⟩⟩⟩⟩

private theorem packedStepAt_shape (job : VLJobSpec) {A : List SigmaB0Form}
    (w1 w2 : Nat) (hw1 : job.maxNumVar + 3 < w1) (hw2 : job.maxNumVar + 3 < w2) :
    SameArithShapeEnv A
      (updateEnv (updateEnv NumTerm.var (jobW1Var job) (.var w1)) (jobW2Var job) (.var w2))
      NumTerm.var
      (packedStepAt job (.var (jobW1Var job)) (.var (jobW2Var job)))
      (packedStepAt job (.var w1) (.var w2)) := by
  have hp := job_props job
  let e0 := updateEnv (updateEnv NumTerm.var (jobW1Var job) (.var w1)) (jobW2Var job) (.var w2)
  refine ⟨fun ρ L _ => evalSub_congr_maxVar e0 NumTerm.var ρ L job.kTerm fun y hy => by
      dsimp only [e0]
      rw [updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
          updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega)],
    fun sk => ⟨fun ρ L _ => evalSub_congr_maxVar (updateEnv e0 job.kVar sk)
        (updateEnv NumTerm.var job.kVar sk) ρ L (packedR job) fun y hy => by
      have hs := job.sTerm_fresh
      have hyM : y ≤ job.sTerm.maxVar := by
        dsimp only [packedR, NumTerm.maxVar] at hy
        exact Nat.le_trans hy (Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩)
          (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩))
      dsimp only [e0]
      rw [updateEnv_ne _ _ (by omega),
          updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
          updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
          updateEnv_ne _ _ (by omega)],
     fun sr => ⟨fun ρ L _ => evalSub_congr_maxVar
         (updateEnv (updateEnv e0 job.kVar sk) (jobRVar job) sr)
         (updateEnv (updateEnv NumTerm.var job.kVar sk) (jobRVar job) sr) ρ L job.vTerm fun y hy => by
       have := job.vTerm_fresh
       dsimp only [e0]
       rw [updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
           updateEnv_ne _ _ (by omega),
           updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
           updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
           updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
           updateEnv_ne _ _ (by omega)],
      fun su => ⟨fun ρ L _ => by
        let envL := updateEnv (updateEnv (updateEnv e0 job.kVar sk) (jobRVar job) sr) job.uVar su
        let envR := updateEnv (updateEnv (updateEnv NumTerm.var job.kVar sk) (jobRVar job) sr) job.uVar su
        have hV : evalSub envL ρ L job.vTerm = evalSub envR ρ L job.vTerm :=
          evalSub_congr_maxVar envL envR ρ L job.vTerm fun y hy => by
            have := job.vTerm_fresh
            dsimp only [envL, envR, e0]
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
                updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
                updateEnv_ne _ _ (by omega)]
        have hR : evalSub envL ρ L (packedR job) = evalSub envR ρ L (packedR job) :=
          evalSub_congr_maxVar envL envR ρ L (packedR job) fun y hy => by
            have := job.sTerm_fresh
            have hyM : y ≤ job.sTerm.maxVar := by
              dsimp only [packedR, NumTerm.maxVar] at hy
              exact Nat.le_trans hy (Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩)
                (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩))
            dsimp only [envL, envR, e0]
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
                updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
                updateEnv_ne _ _ (by omega)]
        have hw1L : envL (jobW1Var job) = .var w1 := by
          dsimp only [envL, e0]
          rw [updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
              updateEnv_ne _ _ (by dsimp only [jobW1Var, jobRVar]; omega),
              updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
              updateEnv_ne _ _ (by dsimp only [jobW1Var, jobW2Var]; omega),
              updateEnv_same]
        have hw1R : envR w1 = .var w1 := by
          dsimp only [envR]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
              updateEnv_ne _ _ (by omega)]
        have hkE : envL job.kVar = envR job.kVar := by
          dsimp only [envL, envR]
          rw [updateEnv_ne _ _ job.vars_distinct.1,
              updateEnv_ne _ _ (by dsimp only [jobRVar]; omega), updateEnv_same,
              updateEnv_ne _ _ job.vars_distinct.1,
              updateEnv_ne _ _ (by dsimp only [jobRVar]; omega), updateEnv_same]
        have hrE : envL (jobRVar job) = envR (jobRVar job) := by
          dsimp only [envL, envR]
          rw [updateEnv_ne _ _ (by dsimp only [jobRVar]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [jobRVar]; omega), updateEnv_same]
        have huE : envL job.uVar = envR job.uVar := by dsimp only [envL, envR]; simp [updateEnv]
        show (envL (jobW1Var job)).evalLen ρ L =
            ((envL job.kVar).evalLen ρ L * evalSub envL ρ L (packedR job) +
              (envL (jobRVar job)).evalLen ρ L) * evalSub envL ρ L job.vTerm +
              (envL job.uVar).evalLen ρ L ↔
          (envR w1).evalLen ρ L =
            ((envR job.kVar).evalLen ρ L * evalSub envR ρ L (packedR job) +
              (envR (jobRVar job)).evalLen ρ L) * evalSub envR ρ L job.vTerm +
              (envR job.uVar).evalLen ρ L
        rw [hw1L, hw1R, hkE, hrE, huE, hR, hV],
       by
         let envL := updateEnv (updateEnv (updateEnv e0 job.kVar sk) (jobRVar job) sr) job.uVar su
         let envR := updateEnv (updateEnv (updateEnv NumTerm.var job.kVar sk) (jobRVar job) sr) job.uVar su
         have hAg : ∀ y ≤ job.maxNumVar + 1, envL y = envR y := fun y hy => by
           rcases Decidable.em (y = job.uVar) with rfl | hyu
           · simp [envL, envR]
           · rcases Decidable.em (y = jobRVar job) with rfl | hyr
             · simp [envL, envR, updateEnv, hyu]
             · rcases Decidable.em (y = job.kVar) with rfl | hyk
               · simp [envL, envR, updateEnv, hyu, hyr]
               · dsimp only [envL, envR, e0]
                 rw [updateEnv_ne _ _ hyu, updateEnv_ne _ _ hyr, updateEnv_ne _ _ hyk,
                     updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
                     updateEnv_ne _ _ (by dsimp only [jobW1Var]; omega),
                     updateEnv_ne _ _ hyu, updateEnv_ne _ _ hyr, updateEnv_ne _ _ hyk]
         have hw2L : envL (jobW2Var job) = .var w2 := by
           dsimp only [envL, e0]
           rw [updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega),
               updateEnv_ne _ _ (by dsimp only [jobW2Var, jobRVar]; omega),
               updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega), updateEnv_same]
         have hw2R : envR w2 = .var w2 := by
           dsimp only [envR]
           rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
               updateEnv_ne _ _ (by omega)]
         have hT_eq : ∀ (t : NumTerm) (ht : t.maxVar ≤ job.maxNumVar + 1) (ρ L : Nat → Nat),
             evalSub envL ρ L t = evalSub envR ρ L t := fun t ht ρ L =>
           evalSub_congr_maxVar envL envR ρ L t fun y hy => by rw [hAg y (Nat.le_trans hy ht)]
         have hV_m : job.vTerm.maxVar ≤ job.maxNumVar + 1 := by omega
         have hS_m : job.sTerm.maxVar ≤ job.maxNumVar + 1 := by omega
         have hK_m : job.kTerm.maxVar ≤ job.maxNumVar + 1 := by omega
         dsimp only [packedBranches]
         refine ⟨⟨fun ρ L _ => by
             show (envL (jobRVar job)).evalLen ρ L = 0 ↔ (envR (jobRVar job)).evalLen ρ L = 0
             rw [hAg (jobRVar job) (by dsimp only [jobRVar]; omega)],
           ⟨fun ρ L _ => hT_eq job.vTerm hV_m ρ L, fun sx => ⟨
             sameArithShapeEnv_self A job.init (updateEnv envL job.uVar sx)
               (updateEnv envR job.uVar sx) fun y hy ρ L _ => by
               rcases Decidable.em (y = job.uVar) with rfl | hyu
               · simp [updateEnv]
               · rw [updateEnv_ne _ _ hyu, updateEnv_ne _ _ hyu, hAg y (by omega)],
             fun ρ L _ => by
               have hAgX : ∀ y ≤ job.maxNumVar + 1,
                   updateEnv envL job.uVar sx y = updateEnv envR job.uVar sx y := fun y hy => by
                 rcases Decidable.em (y = job.uVar) with rfl | hyu
                 · simp [updateEnv]
                 · rw [updateEnv_ne _ _ hyu, updateEnv_ne _ _ hyu, hAg y hy]
               have hIdx : evalSub (updateEnv envL job.uVar sx) ρ L
                   (packedIdx job (.var job.kVar) .one (.var job.uVar)) =
                   evalSub (updateEnv envR job.uVar sx) ρ L
                   (packedIdx job (.var job.kVar) .one (.var job.uVar)) :=
                 evalSub_congr_maxVar _ _ ρ L _ fun y hy => by
                   have hyM : y ≤ job.maxNumVar + 1 := by
                     dsimp only [packedIdx, packedQ, packedR, NumTerm.maxVar] at hy
                     exact Nat.le_trans hy (by
                       repeat first | apply Nat.max_le.mpr; constructor | omega)
                   rw [hAgX y hyM]
               have hwL : updateEnv envL job.uVar sx (jobW2Var job) = .var w2 := by
                 rw [updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega)]; exact hw2L
               have hwR : updateEnv envR job.uVar sx w2 = .var w2 := by
                 rw [updateEnv_ne _ _ (by omega)]; exact hw2R
               show (updateEnv envL job.uVar sx (jobW2Var job)).evalLen ρ L =
                   evalSub (updateEnv envL job.uVar sx) ρ L
                     (packedIdx job (.var job.kVar) .one (.var job.uVar)) ↔
                 (updateEnv envR job.uVar sx w2).evalLen ρ L =
                   evalSub (updateEnv envR job.uVar sx) ρ L
                     (packedIdx job (.var job.kVar) .one (.var job.uVar))
               rw [hwL, hwR, hIdx]⟩⟩⟩,
          ⟨⟨⟨fun ρ L _ => by
               show 0 < (envL (jobRVar job)).evalLen ρ L ↔ 0 < (envR (jobRVar job)).evalLen ρ L
               rw [hAg (jobRVar job) (by dsimp only [jobRVar]; omega)],
             fun ρ L _ => by
               show (envL (jobRVar job)).evalLen ρ L < evalSub envL ρ L job.sTerm + 1 ↔
                 (envR (jobRVar job)).evalLen ρ L < evalSub envR ρ L job.sTerm + 1
               rw [hAg (jobRVar job) (by dsimp only [jobRVar]; omega), hT_eq job.sTerm hS_m ρ L]⟩,
            ⟨fun ρ L _ => hT_eq job.vTerm hV_m ρ L, fun sv => ⟨
              sameArithShapeEnv_self A job.step (updateEnv envL job.vVar sv)
                (updateEnv envR job.vVar sv) fun y hy ρ L _ => by
                rcases Decidable.em (y = job.vVar) with rfl | hyv
                · simp [updateEnv]
                · rw [updateEnv_ne _ _ hyv, updateEnv_ne _ _ hyv, hAg y (by omega)],
              fun ρ L _ => by
                have hAgV : ∀ y ≤ job.maxNumVar + 1,
                    updateEnv envL job.vVar sv y = updateEnv envR job.vVar sv y := fun y hy => by
                  rcases Decidable.em (y = job.vVar) with rfl | hyv
                  · simp [updateEnv]
                  · rw [updateEnv_ne _ _ hyv, updateEnv_ne _ _ hyv, hAg y hy]
                have hIdx : evalSub (updateEnv envL job.vVar sv) ρ L
                    (packedIdx job (.var job.kVar) (.add (.var (jobRVar job)) .one) (.var job.vVar)) =
                    evalSub (updateEnv envR job.vVar sv) ρ L
                    (packedIdx job (.var job.kVar) (.add (.var (jobRVar job)) .one) (.var job.vVar)) :=
                  evalSub_congr_maxVar _ _ ρ L _ fun y hy => by
                    have hyM : y ≤ job.maxNumVar + 1 := by
                      dsimp only [packedIdx, packedQ, packedR, jobRVar, NumTerm.maxVar] at hy
                      exact Nat.le_trans hy (by
                        repeat first | apply Nat.max_le.mpr; constructor | omega)
                    rw [hAgV y hyM]
                have hwL : updateEnv envL job.vVar sv (jobW2Var job) = .var w2 := by
                  rw [updateEnv_ne _ _ (by dsimp only [jobW2Var]; omega)]; exact hw2L
                have hwR : updateEnv envR job.vVar sv w2 = .var w2 := by
                  rw [updateEnv_ne _ _ (by omega)]; exact hw2R
                show (updateEnv envL job.vVar sv (jobW2Var job)).evalLen ρ L =
                    evalSub (updateEnv envL job.vVar sv) ρ L
                      (packedIdx job (.var job.kVar) (.add (.var (jobRVar job)) .one) (.var job.vVar)) ↔
                  (updateEnv envR job.vVar sv w2).evalLen ρ L =
                    evalSub (updateEnv envR job.vVar sv) ρ L
                      (packedIdx job (.var job.kVar) (.add (.var (jobRVar job)) .one) (.var job.vVar))
                rw [hwL, hwR, hIdx]⟩⟩⟩,
           ⟨⟨⟨fun ρ L _ => by
               show (envL (jobRVar job)).evalLen ρ L = evalSub envL ρ L job.sTerm + 1 ↔
                 (envR (jobRVar job)).evalLen ρ L = evalSub envR ρ L job.sTerm + 1
               rw [hAg (jobRVar job) (by dsimp only [jobRVar]; omega), hT_eq job.sTerm hS_m ρ L],
              fun ρ L _ => by
               show (envL job.kVar).evalLen ρ L + 1 < evalSub envL ρ L job.kTerm ↔
                 (envR job.kVar).evalLen ρ L + 1 < evalSub envR ρ L job.kTerm
               rw [hAg job.kVar (by omega), hT_eq job.kTerm hK_m ρ L]⟩,
             fun ρ L _ => by
               show (envL (jobW2Var job)).evalLen ρ L =
                   evalSub envL ρ L (packedIdx job (.add (.var job.kVar) .one) .zero .zero) ↔
                 (envR w2).evalLen ρ L =
                   evalSub envR ρ L (packedIdx job (.add (.var job.kVar) .one) .zero .zero)
               have hIdx3 := hT_eq (packedIdx job (.add (.var job.kVar) .one) .zero .zero) (by
                 dsimp only [packedIdx, packedQ, packedR, NumTerm.maxVar]
                 repeat first | apply Nat.max_le.mpr; constructor | omega) ρ L
               rw [hw2L, hw2R, hIdx3]⟩,
            ⟨⟨fun ρ L _ => by
               show (envL (jobRVar job)).evalLen ρ L = evalSub envL ρ L job.sTerm + 1 ↔
                 (envR (jobRVar job)).evalLen ρ L = evalSub envR ρ L job.sTerm + 1
               rw [hAg (jobRVar job) (by dsimp only [jobRVar]; omega), hT_eq job.sTerm hS_m ρ L],
              fun ρ L _ => by
               show (envL job.kVar).evalLen ρ L + 1 = evalSub envL ρ L job.kTerm ↔
                 (envR job.kVar).evalLen ρ L + 1 = evalSub envR ρ L job.kTerm
               rw [hAg job.kVar (by omega), hT_eq job.kTerm hK_m ρ L]⟩,
             fun ρ L _ => by
               show (envL (jobW2Var job)).evalLen ρ L = 0 ↔ (envR w2).evalLen ρ L = 0
               rw [hw2L, hw2R]⟩⟩⟩⟩⟩⟩⟩⟩

/-- `(packedSpec job).maxNumVar` bounds `job.maxNumVar + 3`. -/
theorem packedSpec_maxNumVar_ge (job : VLJobSpec) :
    job.maxNumVar + 3 ≤ (packedSpec job).maxNumVar := by
  have hv : (packedSpec job).vVar ≤ (packedSpec job).maxNumVar :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  exact hv

private def v0_packedIdx_lt (job : VLJobSpec) (k r x : NumTerm) :
    V0ExtProof [.lt k job.kTerm, .lt r (packedR job), .lt x job.vTerm]
      [.lt (packedIdx job k r x) (packedA job)] := by
  refine v0CutW (.lt (packedQ job k r) (packedT job))
    (v0_pair_lt k r job.kTerm (packedR job)) (by v0m) ?_
  exact v0WL (v0_pair_lt (packedQ job k r) x (packedT job) job.vTerm) (by v0m)

private def v0_packedIdx_inj (job : VLJobSpec) (k₁ r₁ u₁ k₂ r₂ u₂ : NumTerm) :
    V0ExtProof [.lt r₁ (packedR job), .lt u₁ job.vTerm, .lt r₂ (packedR job), .lt u₂ job.vTerm,
      .eq (packedIdx job k₁ r₁ u₁) (packedIdx job k₂ r₂ u₂)]
      [.and (.eq k₁ k₂) (.and (.eq r₁ r₂) (.eq u₁ u₂))] := by
  refine v0CutW (.and (.eq (packedQ job k₁ r₁) (packedQ job k₂ r₂)) (.eq u₁ u₂))
    (v0_pair_inj (packedQ job k₁ r₁) u₁ (packedQ job k₂ r₂) u₂ job.vTerm) (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0CutW (.and (.eq k₁ k₂) (.eq r₁ r₂))
    (v0_pair_inj k₁ r₁ k₂ r₂ (packedR job)) (by v0m) ?_
  refine v0AndL _ _ ?_
  exact .andR _ _ (v0W (.ax (.eq k₁ k₂)) (by v0m) (by v0m))
    (.andR _ _ (v0W (.ax (.eq r₁ r₂)) (by v0m) (by v0m))
      (v0W (.ax (.eq u₁ u₂)) (by v0m) (by v0m)))

private theorem packedInner_shape (job : VLJobSpec) {A : List SigmaB0Form}
    (w1 w2 k r u : Nat)
    (hw1 : job.maxNumVar + 3 < w1) (hw2 : job.maxNumVar + 3 < w2)
    (hk : job.maxNumVar + 3 < k) (hr : job.maxNumVar + 3 < r) (hu : job.maxNumVar + 3 < u) :
    SameArithShapeEnv A
      (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k))
        (jobRVar job) (.var r)) job.uVar (.var u))
      NumTerm.var
      (.and (.eq (.var w1) (packedIdx job (.var job.kVar) (.var (jobRVar job)) (.var job.uVar)))
        (packedBranches job (.var job.kVar) (.var (jobRVar job)) (.var w2)))
      (.and (.eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)))
        (packedBranchesAt job k r u (.var w2))) := by
  have hp := job_props job
  let envR := updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k))
    (jobRVar job) (.var r)) job.uVar (.var u)
  let e0 := updateEnv (updateEnv NumTerm.var (jobW1Var job) (.var w1)) (jobW2Var job) (.var w2)
  let envL := updateEnv (updateEnv (updateEnv e0 job.kVar (.var k))
    (jobRVar job) (.var r)) job.uVar (.var u)
  refine ⟨fun ρ L _ => by
      have hV : evalSub envR ρ L job.vTerm = job.vTerm.evalLen ρ L :=
        evalSub_congr_maxVar envR NumTerm.var ρ L job.vTerm fun y hy => by
          have := job.vTerm_fresh
          dsimp only [envR]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
              updateEnv_ne _ _ (by omega)]
      have hS : evalSub envR ρ L job.sTerm = job.sTerm.evalLen ρ L :=
        evalSub_congr_maxVar envR NumTerm.var ρ L job.sTerm fun y hy => by
          have := job.sTerm_fresh
          dsimp only [envR]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
              updateEnv_ne _ _ (by omega)]
      have hw1R : envR w1 = .var w1 := by
        dsimp only [envR]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [jobRVar]; omega),
            updateEnv_ne _ _ (by omega)]
      have hkR : envR job.kVar = .var k := by
        dsimp only [envR]
        rw [updateEnv_ne _ _ job.vars_distinct.1,
            updateEnv_ne _ _ (by dsimp only [jobRVar]; omega), updateEnv_same]
      have hrR : envR (jobRVar job) = .var r := by
        dsimp only [envR]
        rw [updateEnv_ne _ _ (by dsimp only [jobRVar]; omega), updateEnv_same]
      have huR : envR job.uVar = .var u := updateEnv_same _ _ _
      show (envR w1).evalLen ρ L =
          ((envR job.kVar).evalLen ρ L * (evalSub envR ρ L job.sTerm + 1 + 1) +
            (envR (jobRVar job)).evalLen ρ L) * evalSub envR ρ L job.vTerm +
            (envR job.uVar).evalLen ρ L ↔
        ρ w1 = (ρ k * (job.sTerm.evalLen ρ L + 1 + 1) + ρ r) * job.vTerm.evalLen ρ L + ρ u
      rw [hw1R, hkR, hrR, huR, hS, hV]; rfl,
    ?_⟩
  -- Compose `packedStepAt_shape`'s branch part (reversed) with `packedBranchesAt_shape`!
  have hbAt := packedBranchesAt_shape (A := A) job k r u w2 (.var w1) hk hr hu hw2
  have hStepSh := packedStepAt_shape (A := A) job w1 w2 hw1 hw2
  exact sameArithShapeEnv_trans
    (sameArithShapeEnv_symm' _ _ _ _ (((hStepSh.2 (.var k)).2 (.var r)).2 (.var u)).2) hbAt

/-- Introduces a 3-nested bounded existential `.bEx x₁ b₁ (.bEx x₂ b₂ (.bEx x₃ b₃ φ))` at fresh
variables `(z₁, z₂, z₃)` via a single `SameArithShapeEnv` obligation. -/
def v0BEx3Wit {Γ Δ : List SigmaB0Form} (x₁ x₂ x₃ : Nat) (b₁ b₂ b₃ : NumTerm)
    (z₁ z₂ z₃ : Nat) (φ ψ : SigmaB0Form)
    (hd : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃)
    (hb2 : b₂.maxVar < min x₁ (min x₂ x₃))
    (hb3 : b₃.maxVar < min x₁ (min x₂ x₃))
    (hz1 : max x₁ (max x₂ x₃) < z₁)
    (hz2 : max x₁ (max x₂ x₃) < z₂)
    (_hz3 : max x₁ (max x₂ x₃) < z₃)
    (hsh : SameArithShapeEnv []
      (updateEnv (updateEnv (updateEnv NumTerm.var x₁ (.var z₁)) x₂ (.var z₂)) x₃ (.var z₃))
      NumTerm.var φ ψ)
    (h1 : V0ExtProof Γ (.lt (.var z₁) b₁ :: Δ))
    (h2 : V0ExtProof Γ (.lt (.var z₂) b₂ :: Δ))
    (h3 : V0ExtProof Γ (.lt (.var z₃) b₃ :: Δ))
    (hψ : V0ExtProof Γ (ψ :: Δ)) :
    V0ExtProof Γ (.bEx x₁ b₁ (.bEx x₂ b₂ (.bEx x₃ b₃ φ)) :: Δ) := by
  let φ1 := φ.substNum x₁ (.var z₁)
  let φ12 := φ1.substNum x₂ (.var z₂)
  let φ123 := φ12.substNum x₃ (.var z₃)
  have hz1a := (Nat.max_lt.mp hz1).1
  have hz1bc := Nat.max_lt.mp (Nat.max_lt.mp hz1).2
  have hz2bc := Nat.max_lt.mp (Nat.max_lt.mp hz2).2
  have hsh1 : ∀ s₂ s₃, SameArithShapeEnv []
      (updateEnv (updateEnv (updateEnv NumTerm.var x₁ (.var z₁)) x₂ s₂) x₃ s₃)
      (updateEnv (updateEnv NumTerm.var x₂ s₂) x₃ s₃) φ φ1 := fun s₂ s₃ => by
    have h := sameArithShapeEnv_substVar (A := []) x₁ z₁ φ
      (updateEnv (updateEnv NumTerm.var x₂ s₂) x₃ s₃)
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
        updateEnv_swap_term (Ne.symm hd.2.1) s₃ (.var z₁),
        updateEnv_swap_term (Ne.symm hd.1) s₂ (.var z₁)] at h
    exact h
  have hsh2 : ∀ s₃, SameArithShapeEnv []
      (updateEnv (updateEnv NumTerm.var x₂ (.var z₂)) x₃ s₃)
      (updateEnv NumTerm.var x₃ s₃) φ1 φ12 := fun s₃ => by
    have h := sameArithShapeEnv_substVar (A := []) x₂ z₂ φ1 (updateEnv NumTerm.var x₃ s₃)
    rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term (Ne.symm hd.2.2) s₃ (.var z₂)] at h
    exact h
  have hsh3 : SameArithShapeEnv [] (updateEnv NumTerm.var x₃ (.var z₃)) NumTerm.var φ12 φ123 :=
    sameArithShapeEnv_substVar (A := []) x₃ z₃ φ12 NumTerm.var
  have hEqψ : V0ExtProof [ψ] [φ123] :=
    (v0ShapeEq ψ φ123
      (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsh)
        (sameArithShapeEnv_trans (hsh1 (.var z₂) (.var z₃))
          (sameArithShapeEnv_trans (hsh2 (.var z₃)) hsh3)))).1
  refine v0BExWit x₁ b₁ (.var z₁) (.bEx x₂ b₂ (.bEx x₃ b₃ φ)) (.bEx x₂ b₂ (.bEx x₃ b₃ φ1))
    ⟨fun ρ L _ => evalSub_upd_fresh x₁ (t := b₂) (by
        have := Nat.lt_min.mp hb2; omega) (.var z₁) ρ L,
     fun s₂ => ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L b₃ fun y hy => by
         have h3a := (Nat.lt_min.mp hb3).1
         have h3bc := Nat.lt_min.mp (Nat.lt_min.mp hb3).2
         rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)],
       fun s₃ => hsh1 s₂ s₃⟩⟩
    h1 ?_
  refine v0BExWit x₂ b₂ (.var z₂) (.bEx x₃ b₃ φ1) (.bEx x₃ b₃ φ12)
    ⟨fun ρ L _ => evalSub_upd_fresh x₂ (t := b₃) (by
        have := Nat.lt_min.mp (Nat.lt_min.mp hb3).2; omega) (.var z₂) ρ L,
     fun s₃ => hsh2 s₃⟩
    h2 ?_
  refine v0BExWit x₃ b₃ (.var z₃) φ12 φ123 hsh3 h3 ?_
  exact .cut ψ (v0WR hψ (by v0m)) (v0W hEqψ (by v0m) (by v0m))

/-- Eliminates a 3-nested bounded existential `.bEx x₁ b₁ (.bEx x₂ b₂ (.bEx x₃ b₃ φ))` on the LHS
at fresh eigenvariables `z₁, z₂, z₃ > bound`. -/
def v0BEx3ElimBnd {Γ Δ : List SigmaB0Form} (x₁ x₂ x₃ : Nat) (b₁ b₂ b₃ : NumTerm)
    (φ : SigmaB0Form) (bound : Nat) (mkBody : Nat → Nat → Nat → SigmaB0Form)
    (hd : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃)
    (hb2 : b₂.maxVar < min x₁ (min x₂ x₃))
    (hb3 : b₃.maxVar < min x₁ (min x₂ x₃))
    (hbnd : max x₁ (max x₂ x₃) ≤ bound)
    (hsh : ∀ z₁ z₂ z₃, bound < z₁ → z₁ < z₂ → z₂ < z₃ →
      SameArithShapeEnv []
        (updateEnv (updateEnv (updateEnv NumTerm.var x₁ (.var z₁)) x₂ (.var z₂)) x₃ (.var z₃))
        NumTerm.var φ (mkBody z₁ z₂ z₃))
    (hbody : ∀ z₁ z₂ z₃, bound < z₁ → z₁ < z₂ → z₂ < z₃ →
      V0ExtProof (.lt (.var z₁) b₁ :: .lt (.var z₂) b₂ :: .lt (.var z₃) b₃ ::
        mkBody z₁ z₂ z₃ :: Γ) Δ) :
    V0ExtProof (.bEx x₁ b₁ (.bEx x₂ b₂ (.bEx x₃ b₃ φ)) :: Γ) Δ := by
  have h1le : x₁ ≤ bound := Nat.le_trans (Nat.le_max_left _ _) hbnd
  have h2le : x₂ ≤ bound := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hbnd)
  have h3le : x₃ ≤ bound := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hbnd)
  refine v0BExElimBnd x₁ b₁ _ bound
    (fun z₁ => .bEx x₂ b₂ (.bEx x₃ b₃ (φ.substNum x₁ (.var z₁))))
    (fun z₁ hz₁ => ⟨fun ρ L _ => evalSub_upd_fresh x₁ (t := b₂)
        (Nat.lt_min.mp hb2).1 (.var z₁) ρ L,
      fun s₂ => ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L b₃ fun y hy => by
          have h3a := (Nat.lt_min.mp hb3).1
          have h3bc := Nat.lt_min.mp (Nat.lt_min.mp hb3).2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)],
        fun s₃ => by
          have h := sameArithShapeEnv_substVar (A := []) x₁ z₁ φ
            (updateEnv (updateEnv NumTerm.var x₂ s₂) x₃ s₃)
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_swap_term (Ne.symm hd.2.1), updateEnv_swap_term (Ne.symm hd.1)] at h
          exact h⟩⟩)
    (fun z₁ hz₁ => v0SwapL _ _ ?_)
  refine v0BExElimBnd x₂ b₂ _ z₁
    (fun z₂ => .bEx x₃ b₃ ((φ.substNum x₁ (.var z₁)).substNum x₂ (.var z₂)))
    (fun z₂ hz₂ => ⟨fun ρ L _ => evalSub_upd_fresh x₂ (t := b₃)
        (Nat.lt_min.mp (Nat.lt_min.mp hb3).2).1 (.var z₂) ρ L,
      fun s₃ => by
        have h := sameArithShapeEnv_substVar (A := []) x₂ z₂ (φ.substNum x₁ (.var z₁))
          (updateEnv NumTerm.var x₃ s₃)
        rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term (Ne.symm hd.2.2) s₃ (.var z₂)] at h
        exact h⟩)
    (fun z₂ hz₂ => v0SwapL _ _ ?_)
  refine v0BExElimBnd x₃ b₃ _ z₂ (mkBody z₁ z₂)
    (fun z₃ hz₃ => by
      have h1 := sameArithShapeEnv_substVar (A := []) x₁ z₁ φ
        (updateEnv (updateEnv NumTerm.var x₂ (.var z₂)) x₃ (.var z₃))
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
          updateEnv_swap_term (Ne.symm hd.2.1) (.var z₃) (.var z₁),
          updateEnv_swap_term (Ne.symm hd.1) (.var z₂) (.var z₁)] at h1
      have h2 := sameArithShapeEnv_substVar (A := []) x₂ z₂ (φ.substNum x₁ (.var z₁))
        (updateEnv NumTerm.var x₃ (.var z₃))
      rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term (Ne.symm hd.2.2) (.var z₃) (.var z₂)] at h2
      have hchain := sameArithShapeEnv_trans h1 h2
      exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hchain)
        (hsh z₁ z₂ z₃ hz₁ hz₂ hz₃))
    (fun z₃ hz₃ => v0WL (hbody z₁ z₂ z₃ hz₁ hz₂ hz₃) (by v0m))

private theorem job_triple_bounds (job : VLJobSpec) :
    (job.kVar ≠ jobRVar job ∧ job.kVar ≠ job.uVar ∧ jobRVar job ≠ job.uVar) ∧
    (packedR job).maxVar < min job.kVar (min (jobRVar job) job.uVar) ∧
    job.vTerm.maxVar < min job.kVar (min (jobRVar job) job.uVar) ∧
    max job.kVar (max (jobRVar job) job.uVar) ≤ job.maxNumVar + 3 := by
  have hp := job_props job
  have hs := job.sTerm_fresh
  have hv := job.vTerm_fresh
  have hs1 := (Nat.lt_min.mp hs).1
  have hs2 := (Nat.lt_min.mp (Nat.lt_min.mp hs).2).1
  have hv1 := (Nat.lt_min.mp hv).1
  have hv2 := (Nat.lt_min.mp (Nat.lt_min.mp hv).2).1
  dsimp only [packedR, jobRVar, NumTerm.maxVar]
  refine ⟨⟨by omega, job.vars_distinct.1, by omega⟩, ?_, ?_, ?_⟩
  · repeat first | apply Nat.lt_min.mpr; constructor | apply Nat.max_lt.mpr; constructor | omega
  · repeat first | apply Nat.lt_min.mpr; constructor | omega
  · repeat first | apply Nat.max_le.mpr; constructor | omega

private def v0_packedStep_intro (job : VLJobSpec) (w1 w2 k r u : Nat)
    (hw1 : (packedSpec job).maxNumVar < w1) (hw2 : (packedSpec job).maxNumVar < w2)
    (hk : job.maxNumVar + 3 < k) (hr : job.maxNumVar + 3 < r) (hu : job.maxNumVar + 3 < u) :
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var r) (packedR job), .lt (.var u) job.vTerm,
      .eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)),
      packedBranchesAt job k r u (.var w2)]
      [(packedSpec job).stepAt w1 w2] := by
  have hm := packedSpec_maxNumVar_ge job
  have hw1' : job.maxNumVar + 3 < w1 := Nat.lt_of_le_of_lt hm hw1
  have hw2' : job.maxNumVar + 3 < w2 := Nat.lt_of_le_of_lt hm hw2
  have ⟨hd, hb2, hb3, hbnd⟩ := job_triple_bounds job
  have hConv : V0ExtProof [packedStepAt job (.var w1) (.var w2)] [(packedSpec job).stepAt w1 w2] :=
    (v0ShapeEq (packedStepAt job (.var w1) (.var w2)) ((packedSpec job).stepAt w1 w2)
      (sameArithShapeEnv_trans
        (sameArithShapeEnv_symm' _ _ _ _ (packedStepAt_shape job w1 w2 hw1' hw2'))
        ((packedSpec job).stepAt_shape w1 w2 hw1 hw2))).1
  refine v0Cut1 (packedStepAt job (.var w1) (.var w2)) ?_ (v0WL hConv (by v0m))
  exact v0BEx3Wit job.kVar (jobRVar job) job.uVar job.kTerm (packedR job) job.vTerm
    k r u _ _ hd hb2 hb3 (Nat.lt_of_le_of_lt hbnd hk) (Nat.lt_of_le_of_lt hbnd hr)
    (Nat.lt_of_le_of_lt hbnd hu)
    (packedInner_shape job w1 w2 k r u hw1' hw2' hk hr hu)
    (v0W (.ax (.lt (.var k) job.kTerm)) (by v0m) (by v0m))
    (v0W (.ax (.lt (.var r) (packedR job))) (by v0m) (by v0m))
    (v0W (.ax (.lt (.var u) job.vTerm)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)))) (by v0m) (by v0m))
      (v0W (.ax (packedBranchesAt job k r u (.var w2))) (by v0m) (by v0m)))

private def v0_packedStep_elim {Γ Δ : List SigmaB0Form} (job : VLJobSpec)
    (w1 w2 bound : Nat)
    (hw1 : (packedSpec job).maxNumVar < w1) (hw2 : (packedSpec job).maxNumVar < w2)
    (hb : job.maxNumVar + 3 ≤ bound)
    (hbody : ∀ k r u, bound < k → k < r → r < u →
      V0ExtProof (.lt (.var k) job.kTerm :: .lt (.var r) (packedR job) ::
        .lt (.var u) job.vTerm ::
        .eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)) ::
        packedBranchesAt job k r u (.var w2) :: Γ) Δ) :
    V0ExtProof ((packedSpec job).stepAt w1 w2 :: Γ) Δ := by
  have hm := packedSpec_maxNumVar_ge job
  have hw1' : job.maxNumVar + 3 < w1 := Nat.lt_of_le_of_lt hm hw1
  have hw2' : job.maxNumVar + 3 < w2 := Nat.lt_of_le_of_lt hm hw2
  have ⟨hd, hb2, hb3, hbnd⟩ := job_triple_bounds job
  have hConv : V0ExtProof [(packedSpec job).stepAt w1 w2] [packedStepAt job (.var w1) (.var w2)] :=
    (v0ShapeEq ((packedSpec job).stepAt w1 w2) (packedStepAt job (.var w1) (.var w2))
      (sameArithShapeEnv_trans
        (sameArithShapeEnv_symm' _ _ _ _ ((packedSpec job).stepAt_shape w1 w2 hw1 hw2))
        (packedStepAt_shape job w1 w2 hw1' hw2'))).1
  refine v0Cut1 (packedStepAt job (.var w1) (.var w2)) (v0WL hConv (by v0m)) ?_
  exact v0BEx3ElimBnd job.kVar (jobRVar job) job.uVar job.kTerm (packedR job) job.vTerm
    _ bound (fun k r u => .and (.eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)))
      (packedBranchesAt job k r u (.var w2)))
    hd hb2 hb3 (Nat.le_trans hbnd hb)
    (fun k r u hk hr hu => packedInner_shape job w1 w2 k r u hw1' hw2'
      (by omega) (by omega) (by omega))
    (fun k r u hk hr hu =>
      v0WL (Γ := .and (.eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)))
          (packedBranchesAt job k r u (.var w2)) ::
          .lt (.var k) job.kTerm :: .lt (.var r) (packedR job) :: .lt (.var u) job.vTerm :: Γ)
        (v0AndL (.eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)))
          (packedBranchesAt job k r u (.var w2))
          (v0WL (hbody k r u hk hr hu) (by v0m))) (by v0m))

/-- Binds any numeric term `t` to a fresh variable `z > bound` via `.eq (.var z) t` on the LHS. -/
def v0LetTerm {Γ Δ : List SigmaB0Form} (t : NumTerm) (bound : Nat)
    (hbody : ∀ z, bound < z → V0ExtProof (.eq (.var z) t :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  let x := max bound t.maxVar + 1
  have hEx : V0ExtProof [] [.bEx x (.add t .one) (.eq (.var x) t)] :=
    v0BExWit x (.add t .one) t (.eq (.var x) t) (.eq t t)
      (fun ρ L _ => by
        have ht := evalSub_upd_fresh x (t := t) (by dsimp only [x]; omega) t ρ L
        show (updateEnv NumTerm.var x t x).evalLen ρ L = evalSub (updateEnv NumTerm.var x t) ρ L t ↔
          t.evalLen ρ L = t.evalLen ρ L
        rw [updateEnv_same, ht])
      (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
      (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom])
  refine v0Cut1 (.bEx x (.add t .one) (.eq (.var x) t)) (v0WL hEx (by v0m)) ?_
  exact v0BExElimBnd x (.add t .one) (.eq (.var x) t) (max bound x)
    (fun z => .eq (.var z) t)
    (fun z _ ρ L _ => by
      have ht := evalSub_upd_fresh x (t := t) (by dsimp only [x]; omega) (.var z) ρ L
      show (updateEnv NumTerm.var x (.var z) x).evalLen ρ L =
          evalSub (updateEnv NumTerm.var x (.var z)) ρ L t ↔
        ρ z = t.evalLen ρ L
      rw [updateEnv_same, ht]; rfl)
    (fun z hz => v0WL (hbody z (by omega)) (by v0m))

private def v0_packedStep_ex_from_z (job : VLJobSpec) (w1 z k r u : Nat)
    (hw1 : (packedSpec job).maxNumVar < w1) (hz : (packedSpec job).maxNumVar < z)
    (hk : job.maxNumVar + 3 < k) (hr : job.maxNumVar + 3 < r) (hu : job.maxNumVar + 3 < u) :
    V0ExtProof [.lt (.var z) (packedA job), .lt (.var k) job.kTerm,
      .lt (.var r) (packedR job), .lt (.var u) job.vTerm,
      .eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)),
      packedBranchesAt job k r u (.var z)]
      [.bEx (jobW2Var job) (packedA job) ((packedSpec job).step.substNum (jobW1Var job) (.var w1))] := by
  let spec := packedSpec job
  have h1 : V0ExtProof [.lt (.var k) job.kTerm, .lt (.var r) (packedR job), .lt (.var u) job.vTerm,
      .eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)),
      packedBranchesAt job k r u (.var z)]
      [spec.stepAt w1 z] :=
    v0_packedStep_intro job w1 z k r u hw1 hz hk hr hu
  have hsub := sameArithShapeEnv_substVar (A := []) spec.uVar w1 spec.step
    (updateEnv NumTerm.var spec.vVar (.var z))
  have hw1v : w1 ≠ spec.vVar := by dsimp only [spec, VLFuncGraphSpec.maxNumVar] at hw1 ⊢; omega
  rw [updateEnv_ne _ _ hw1v, updateEnv_swap_term (Ne.symm spec.vars_distinct) (.var z) (.var w1)] at hsub
  exact v0BExWit spec.vVar (packedA job) (.var z)
    (spec.step.substNum spec.uVar (.var w1)) (spec.stepAt w1 z)
    (sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsub)
      (spec.stepAt_shape w1 z hw1 hz))
    (v0W (.ax (.lt (.var z) (packedA job))) (by v0m) (by v0m))
    (v0WL h1 (by v0m))

private def packedStep_tot_from_kru (job : VLJobSpec)
    (hInitTot : ∀ k, job.maxNumVar < k →
      V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
        [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))])
    (hStepTot : ∀ k u, job.maxNumVar < k → job.maxNumVar < u →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
        [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))])
    (w1 k r u : Nat)
    (hw1 : (packedSpec job).maxNumVar < w1)
    (hk : (packedSpec job).maxNumVar < k)
    (hr : (packedSpec job).maxNumVar < r)
    (hu : (packedSpec job).maxNumVar < u) :
    V0ExtProof [.lt (.var k) job.kTerm, .lt (.var r) (packedR job), .lt (.var u) job.vTerm,
      .lt .zero job.vTerm, .eq (.var w1) (packedIdx job (.var k) (.var r) (.var u))]
      [.bEx (jobW2Var job) (packedA job) ((packedSpec job).step.substNum (jobW1Var job) (.var w1))] := by
  have hm := packedSpec_maxNumVar_ge job
  have hk' : job.maxNumVar + 3 < k := Nat.lt_of_le_of_lt hm hk
  have hr' : job.maxNumVar + 3 < r := Nat.lt_of_le_of_lt hm hr
  have hu' : job.maxNumVar + 3 < u := Nat.lt_of_le_of_lt hm hu
  let bnd := max w1 (max k (max r (max u (packedSpec job).maxNumVar)))
  -- Split `r = 0` vs `0 < r`.
  refine v0ArithOr (.eq (.var r) .zero) (.lt .zero (.var r)) rfl rfl
    (fun ρ L => by
      simp only [satArithAtom, NumTerm.evalLen]
      exact (Nat.eq_zero_or_pos (ρ r)).imp decide_eq_true decide_eq_true) ?_ ?_
  · -- Branch 1 (`r = 0`): use `hInitTot k`.
    refine v0CutW (.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k)))
      (hInitTot k (by omega)) (by v0m) ?_
    refine v0BExElimBnd job.uVar job.vTerm _ bnd
      (fun x => job.initAt k x)
      (fun x _ => sameArithShapeEnv_substVar (A := []) job.uVar x
        (job.init.substNum job.kVar (.var k)) NumTerm.var)
      (fun x hx => ?_)
    refine v0LetTerm (packedIdx job (.var k) .one (.var x)) (max x bnd) fun z hz => ?_
    refine v0CutW (.lt .one (packedR job))
      (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, packedR, NumTerm.evalLen])
      (by v0m) ?_
    refine v0CutW (.lt (packedIdx job (.var k) .one (.var x)) (packedA job))
      (v0_packedIdx_lt job (.var k) .one (.var x)) (by v0m) ?_
    refine v0Cut1 (.lt (.var z) (packedA job))
      (v0Arith2 (.eq (.var z) (packedIdx job (.var k) .one (.var x)))
        (.lt (packedIdx job (.var k) .one (.var x)) (packedA job))
        (.lt (.var z) (packedA job)) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
    have hBr : V0ExtProof [.eq (.var r) .zero, .lt (.var x) job.vTerm, job.initAt k x,
        .eq (.var z) (packedIdx job (.var k) .one (.var x))]
        [packedBranchesAt job k r u (.var z)] := by
      dsimp only [packedBranchesAt]
      refine .orR₁ _ _ (.andR _ _ (v0W (.ax (.eq (.var r) .zero)) (by v0m) (by v0m)) ?_)
      exact v0BExWit job.uVar job.vTerm (.var x) _
        (.and (job.initAt k x) (.eq (.var z) (packedIdx job (.var k) .one (.var x))))
        ⟨sameArithShapeEnv_substVar (A := []) job.uVar x
          (job.init.substNum job.kVar (.var k)) NumTerm.var,
         fun ρ L _ => by
           have hp := job_props job
           have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
             (by have := job.sTerm_fresh; omega) (.var x) ρ L
           have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
             (by have := job.vTerm_fresh; omega) (.var x) ρ L
           have hzu : z ≠ job.uVar := by dsimp only [bnd] at hz; omega
           have hku : k ≠ job.uVar := by omega
           show (updateEnv NumTerm.var job.uVar (.var x) z).evalLen ρ L =
               ((updateEnv NumTerm.var job.uVar (.var x) k).evalLen ρ L *
                 (evalSub (updateEnv NumTerm.var job.uVar (.var x)) ρ L job.sTerm + 1 + 1) + 1) *
                 evalSub (updateEnv NumTerm.var job.uVar (.var x)) ρ L job.vTerm +
                 (updateEnv NumTerm.var job.uVar (.var x) job.uVar).evalLen ρ L ↔
             ρ z = (ρ k * (job.sTerm.evalLen ρ L + 1 + 1) + 1) * job.vTerm.evalLen ρ L + ρ x
           rw [hS, hV, updateEnv_ne _ _ hzu, updateEnv_ne _ _ hku, updateEnv_same]; rfl⟩
        (v0W (.ax (.lt (.var x) job.vTerm)) (by v0m) (by v0m))
        (.andR _ _ (v0W (.ax (job.initAt k x)) (by v0m) (by v0m))
          (v0W (.ax (.eq (.var z) (packedIdx job (.var k) .one (.var x)))) (by v0m) (by v0m)))
    refine v0CutW (packedBranchesAt job k r u (.var z)) hBr (by v0m) ?_
    exact v0WL (v0_packedStep_ex_from_z job w1 z k r u hw1 (by dsimp only [bnd] at hz; omega)
      hk' hr' hu') (by v0m)
  · -- Split `r < S + 1` vs `S + 1 ≤ r`.
    refine v0ArithOr (.lt (.var r) (.add job.sTerm .one)) (.le (.add job.sTerm .one) (.var r))
      rfl rfl (fun ρ L => by
        simp only [satArithAtom, NumTerm.evalLen]
        exact (Nat.lt_or_ge (ρ r) (job.sTerm.evalLen ρ L + 1)).imp decide_eq_true decide_eq_true) ?_ ?_
    · -- Branch 2 (`0 < r ∧ r < S + 1`): use `hStepTot k u`.
      refine v0CutW (.bEx job.vVar job.vTerm
          ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u)))
        (hStepTot k u (by omega) (by omega)) (by v0m) ?_
      refine v0BExElimBnd job.vVar job.vTerm _ bnd
        (fun v => job.stepAt k u v)
        (fun v _ => sameArithShapeEnv_substVar (A := []) job.vVar v
          ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u)) NumTerm.var)
        (fun v hv => ?_)
      refine v0LetTerm (packedIdx job (.var k) (.add (.var r) .one) (.var v)) (max v bnd) fun z hz => ?_
      refine v0Cut1 (.lt (.add (.var r) .one) (packedR job))
        (v0Arith1 (.lt (.var r) (.add job.sTerm .one)) (.lt (.add (.var r) .one) (packedR job))
          rfl rfl fun ρ L h1 => by
            dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 ⊢; omega) ?_
      refine v0CutW (.lt (packedIdx job (.var k) (.add (.var r) .one) (.var v)) (packedA job))
        (v0_packedIdx_lt job (.var k) (.add (.var r) .one) (.var v)) (by v0m) ?_
      refine v0Cut1 (.lt (.var z) (packedA job))
        (v0Arith2 (.eq (.var z) (packedIdx job (.var k) (.add (.var r) .one) (.var v)))
          (.lt (packedIdx job (.var k) (.add (.var r) .one) (.var v)) (packedA job))
          (.lt (.var z) (packedA job)) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
      have hBr : V0ExtProof [.lt .zero (.var r), .lt (.var r) (.add job.sTerm .one),
          .lt (.var v) job.vTerm, job.stepAt k u v,
          .eq (.var z) (packedIdx job (.var k) (.add (.var r) .one) (.var v))]
          [packedBranchesAt job k r u (.var z)] := by
        dsimp only [packedBranchesAt]
        refine .orR₂ _ _ (.orR₁ _ _ (.andR _ _
          (.andR _ _ (v0W (.ax (.lt .zero (.var r))) (by v0m) (by v0m))
            (v0W (.ax (.lt (.var r) (.add job.sTerm .one))) (by v0m) (by v0m))) ?_))
        exact v0BExWit job.vVar job.vTerm (.var v) _
          (.and (job.stepAt k u v)
            (.eq (.var z) (packedIdx job (.var k) (.add (.var r) .one) (.var v))))
          ⟨sameArithShapeEnv_substVar (A := []) job.vVar v
            ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u)) NumTerm.var,
           fun ρ L _ => by
             have hp := job_props job
             have hS := evalSub_upd_fresh job.vVar (t := job.sTerm)
               (by have := job.sTerm_fresh; omega) (.var v) ρ L
             have hV := evalSub_upd_fresh job.vVar (t := job.vTerm)
               (by have := job.vTerm_fresh; omega) (.var v) ρ L
             have hzv : z ≠ job.vVar := by dsimp only [bnd] at hz; omega
             have hkv : k ≠ job.vVar := by omega
             have hrv : r ≠ job.vVar := by omega
             show (updateEnv NumTerm.var job.vVar (.var v) z).evalLen ρ L =
                 ((updateEnv NumTerm.var job.vVar (.var v) k).evalLen ρ L *
                   (evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.sTerm + 1 + 1) +
                   ((updateEnv NumTerm.var job.vVar (.var v) r).evalLen ρ L + 1)) *
                   evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.vTerm +
                   (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen ρ L ↔
               ρ z = (ρ k * (job.sTerm.evalLen ρ L + 1 + 1) + (ρ r + 1)) *
                 job.vTerm.evalLen ρ L + ρ v
             rw [hS, hV, updateEnv_ne _ _ hzv, updateEnv_ne _ _ hkv, updateEnv_ne _ _ hrv,
                 updateEnv_same]; rfl⟩
          (v0W (.ax (.lt (.var v) job.vTerm)) (by v0m) (by v0m))
          (.andR _ _ (v0W (.ax (job.stepAt k u v)) (by v0m) (by v0m))
            (v0W (.ax (.eq (.var z) (packedIdx job (.var k) (.add (.var r) .one) (.var v))))
              (by v0m) (by v0m)))
      refine v0CutW (packedBranchesAt job k r u (.var z)) hBr (by v0m) ?_
      exact v0WL (v0_packedStep_ex_from_z job w1 z k r u hw1 (by dsimp only [bnd] at hz; omega)
        hk' hr' hu') (by v0m)
    · -- Now `S + 1 ≤ r` and `r < S + 2`, so `r = S + 1`.
      refine v0Cut1 (.eq (.var r) (.add job.sTerm .one))
        (v0Arith2 (.le (.add job.sTerm .one) (.var r)) (.lt (.var r) (packedR job))
          (.eq (.var r) (.add job.sTerm .one)) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      -- Split `k + 1 < K` vs `K ≤ k + 1`.
      refine v0ArithOr (.lt (.add (.var k) .one) job.kTerm) (.le job.kTerm (.add (.var k) .one))
        rfl rfl (fun ρ L => by
          simp only [satArithAtom, NumTerm.evalLen]
          exact (Nat.lt_or_ge (ρ k + 1) (job.kTerm.evalLen ρ L)).imp decide_eq_true decide_eq_true) ?_ ?_
      · -- Branch 3 (`r = S + 1 ∧ k + 1 < K`): transition to `(k + 1, 0, 0)`.
        refine v0LetTerm (packedIdx job (.add (.var k) .one) .zero .zero) bnd fun z hz => ?_
        refine v0CutW (.lt .zero (packedR job))
          (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, packedR, NumTerm.evalLen])
          (by v0m) ?_
        refine v0CutW (.lt (packedIdx job (.add (.var k) .one) .zero .zero) (packedA job))
          (v0_packedIdx_lt job (.add (.var k) .one) .zero .zero) (by v0m) ?_
        refine v0Cut1 (.lt (.var z) (packedA job))
          (v0Arith2 (.eq (.var z) (packedIdx job (.add (.var k) .one) .zero .zero))
            (.lt (packedIdx job (.add (.var k) .one) .zero .zero) (packedA job))
            (.lt (.var z) (packedA job)) rfl rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
        have hBr : V0ExtProof [.eq (.var r) (.add job.sTerm .one),
            .lt (.add (.var k) .one) job.kTerm,
            .eq (.var z) (packedIdx job (.add (.var k) .one) .zero .zero)]
            [packedBranchesAt job k r u (.var z)] :=
          .orR₂ _ _ (.orR₂ _ _ (.orR₁ _ _ (.andR _ _
            (.andR _ _ (v0W (.ax (.eq (.var r) (.add job.sTerm .one))) (by v0m) (by v0m))
              (v0W (.ax (.lt (.add (.var k) .one) job.kTerm)) (by v0m) (by v0m)))
            (v0W (.ax (.eq (.var z) (packedIdx job (.add (.var k) .one) .zero .zero)))
              (by v0m) (by v0m)))))
        refine v0CutW (packedBranchesAt job k r u (.var z)) hBr (by v0m) ?_
        exact v0WL (v0_packedStep_ex_from_z job w1 z k r u hw1 (by dsimp only [bnd] at hz; omega)
          hk' hr' hu') (by v0m)
      · -- Branch 4 (`r = S + 1 ∧ k + 1 = K`): transition to `0`.
        refine v0Cut1 (.eq (.add (.var k) .one) job.kTerm)
          (v0Arith2 (.le job.kTerm (.add (.var k) .one)) (.lt (.var k) job.kTerm)
            (.eq (.add (.var k) .one) job.kTerm) rfl rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
        refine v0LetTerm .zero bnd fun z hz => ?_
        refine v0CutW (.lt .zero (packedR job))
          (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, packedR, NumTerm.evalLen])
          (by v0m) ?_
        refine v0CutW (.lt (packedIdx job (.var k) .zero .zero) (packedA job))
          (v0_packedIdx_lt job (.var k) .zero .zero) (by v0m) ?_
        refine v0Cut1 (.lt (.var z) (packedA job))
          (v0Arith2 (.eq (.var z) .zero)
            (.lt (packedIdx job (.var k) .zero .zero) (packedA job))
            (.lt (.var z) (packedA job)) rfl rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
        have hBr : V0ExtProof [.eq (.var r) (.add job.sTerm .one),
            .eq (.add (.var k) .one) job.kTerm, .eq (.var z) .zero]
            [packedBranchesAt job k r u (.var z)] :=
          .orR₂ _ _ (.orR₂ _ _ (.orR₂ _ _ (.andR _ _
            (.andR _ _ (v0W (.ax (.eq (.var r) (.add job.sTerm .one))) (by v0m) (by v0m))
              (v0W (.ax (.eq (.add (.var k) .one) job.kTerm)) (by v0m) (by v0m)))
            (v0W (.ax (.eq (.var z) .zero)) (by v0m) (by v0m)))))
        refine v0CutW (packedBranchesAt job k r u (.var z)) hBr (by v0m) ?_
        exact v0WL (v0_packedStep_ex_from_z job w1 z k r u hw1 (by dsimp only [bnd] at hz; omega)
          hk' hr' hu') (by v0m)

/-- Totality of `(packedSpec job).step` in `V⁰` from per-job `init` and `step` totality. -/
def packedStep_tot (job : VLJobSpec)
    (hInitTot : ∀ k, job.maxNumVar < k →
      V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
        [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))])
    (hStepTot : ∀ k u, job.maxNumVar < k → job.maxNumVar < u →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
        [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))])
    (w1 : Nat) (hw1 : (packedSpec job).maxNumVar < w1) :
    V0ExtProof [.lt (.var w1) (packedSpec job).aTerm]
      [.bEx (packedSpec job).vVar (packedSpec job).aTerm
        ((packedSpec job).step.substNum (packedSpec job).uVar (.var w1))] := by
  have hm := packedSpec_maxNumVar_ge job
  let d1 := v0_pair_decode (.var w1) (packedT job) job.vTerm
  let q0 := max (NumTerm.var w1).maxVar (max (packedT job).maxVar job.vTerm.maxVar) + 1
  let u0 := q0 + 1
  refine v0Cut1 (.bEx q0 (packedT job) (.bEx u0 job.vTerm
      (.eq (.var w1) (.add (.mul (.var q0) job.vTerm) (.var u0)))))
    d1 ?_
  refine v0BExElimBnd q0 (packedT job) _ (max w1 (max (packedSpec job).maxNumVar u0))
    (fun q => .bEx u0 job.vTerm (.eq (.var w1) (.add (.mul (.var q) job.vTerm) (.var u0))))
    (fun q hq => ⟨fun ρ L _ => evalSub_upd_fresh q0 (t := job.vTerm)
        (by dsimp only [q0]; omega) (.var q) ρ L,
      fun su ρ L _ => by
        have hV := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var q0 (.var q)) u0 su)
          (updateEnv NumTerm.var u0 su) ρ L job.vTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [u0, q0]; omega),
                updateEnv_ne _ _ (by dsimp only [q0]; omega),
                updateEnv_ne _ _ (by dsimp only [u0, q0]; omega)]
        have hw1q0 : w1 ≠ q0 := by dsimp only [q0, NumTerm.maxVar]; omega
        have hw1u0 : w1 ≠ u0 := by dsimp only [u0, q0, NumTerm.maxVar]; omega
        have hqu0 : q ≠ u0 := by omega
        show (updateEnv (updateEnv NumTerm.var q0 (.var q)) u0 su w1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var q0 (.var q)) u0 su q0).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var q0 (.var q)) u0 su) ρ L job.vTerm +
              (updateEnv (updateEnv NumTerm.var q0 (.var q)) u0 su u0).evalLen ρ L ↔
          (updateEnv NumTerm.var u0 su w1).evalLen ρ L =
            (updateEnv NumTerm.var u0 su q).evalLen ρ L *
              evalSub (updateEnv NumTerm.var u0 su) ρ L job.vTerm +
              (updateEnv NumTerm.var u0 su u0).evalLen ρ L
        rw [hV, updateEnv_ne _ _ hw1u0, updateEnv_ne _ _ hw1q0,
            updateEnv_ne _ _ (by dsimp only [u0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ hw1u0, updateEnv_ne _ _ hqu0, updateEnv_same]⟩)
    (fun q hq => v0SwapL _ _ ?_)
  refine v0BExElimBnd u0 job.vTerm _ (max q (max w1 (max (packedSpec job).maxNumVar u0)))
    (fun u => .eq (.var w1) (.add (.mul (.var q) job.vTerm) (.var u)))
    (fun u hu ρ L _ => by
      have hV := evalSub_upd_fresh u0 (t := job.vTerm) (by dsimp only [u0, q0]; omega) (.var u) ρ L
      have hw1u0 : w1 ≠ u0 := by dsimp only [u0, q0, NumTerm.maxVar]; omega
      have hqu0 : q ≠ u0 := by omega
      show (updateEnv NumTerm.var u0 (.var u) w1).evalLen ρ L =
          (updateEnv NumTerm.var u0 (.var u) q).evalLen ρ L *
            evalSub (updateEnv NumTerm.var u0 (.var u)) ρ L job.vTerm +
            (updateEnv NumTerm.var u0 (.var u) u0).evalLen ρ L ↔
        ρ w1 = ρ q * job.vTerm.evalLen ρ L + ρ u
      rw [hV, updateEnv_ne _ _ hw1u0, updateEnv_ne _ _ hqu0, updateEnv_same]; rfl)
    (fun u hu => ?_)
  let d2 := v0_pair_decode (.var q) job.kTerm (packedR job)
  let k0 := max (NumTerm.var q).maxVar (max job.kTerm.maxVar (packedR job).maxVar) + 1
  let r0 := k0 + 1
  refine v0CutW (.bEx k0 job.kTerm (.bEx r0 (packedR job)
      (.eq (.var q) (.add (.mul (.var k0) (packedR job)) (.var r0)))))
    d2 (by v0m) ?_
  refine v0BExElimBnd k0 job.kTerm _ (max u (max q (max w1 (max (packedSpec job).maxNumVar r0))))
    (fun k => .bEx r0 (packedR job) (.eq (.var q) (.add (.mul (.var k) (packedR job)) (.var r0))))
    (fun k hk => ⟨fun ρ L _ => evalSub_upd_fresh k0 (t := packedR job)
        (by dsimp only [k0]; omega) (.var k) ρ L,
      fun sr ρ L _ => by
        have hR := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var k0 (.var k)) r0 sr)
          (updateEnv NumTerm.var r0 sr) ρ L (packedR job) fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [r0, k0]; omega),
                updateEnv_ne _ _ (by dsimp only [k0]; omega),
                updateEnv_ne _ _ (by dsimp only [r0, k0]; omega)]
        have hqk0 : q ≠ k0 := by dsimp only [k0, NumTerm.maxVar]; omega
        have hqr0 : q ≠ r0 := by dsimp only [r0, k0, NumTerm.maxVar]; omega
        have hkr0 : k ≠ r0 := by omega
        show (updateEnv (updateEnv NumTerm.var k0 (.var k)) r0 sr q).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var k0 (.var k)) r0 sr k0).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var k0 (.var k)) r0 sr) ρ L (packedR job) +
              (updateEnv (updateEnv NumTerm.var k0 (.var k)) r0 sr r0).evalLen ρ L ↔
          (updateEnv NumTerm.var r0 sr q).evalLen ρ L =
            (updateEnv NumTerm.var r0 sr k).evalLen ρ L *
              evalSub (updateEnv NumTerm.var r0 sr) ρ L (packedR job) +
              (updateEnv NumTerm.var r0 sr r0).evalLen ρ L
        rw [hR, updateEnv_ne _ _ hqr0, updateEnv_ne _ _ hqk0,
            updateEnv_ne _ _ (by dsimp only [r0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ hqr0, updateEnv_ne _ _ hkr0, updateEnv_same]⟩)
    (fun k hk => v0SwapL _ _ ?_)
  refine v0BExElimBnd r0 (packedR job) _ (max k (max u (max q (max w1 (max (packedSpec job).maxNumVar r0)))))
    (fun r => .eq (.var q) (.add (.mul (.var k) (packedR job)) (.var r)))
    (fun r hr ρ L _ => by
      have hR := evalSub_upd_fresh r0 (t := packedR job) (by dsimp only [r0, k0]; omega) (.var r) ρ L
      have hqr0 : q ≠ r0 := by dsimp only [r0, k0, NumTerm.maxVar]; omega
      have hkr0 : k ≠ r0 := by omega
      show (updateEnv NumTerm.var r0 (.var r) q).evalLen ρ L =
          (updateEnv NumTerm.var r0 (.var r) k).evalLen ρ L *
            evalSub (updateEnv NumTerm.var r0 (.var r)) ρ L (packedR job) +
            (updateEnv NumTerm.var r0 (.var r) r0).evalLen ρ L ↔
        ρ q = ρ k * (packedR job).evalLen ρ L + ρ r
      rw [hR, updateEnv_ne _ _ hqr0, updateEnv_ne _ _ hkr0, updateEnv_same]; rfl)
    (fun r hr => ?_)
  refine v0Cut1 (.eq (.var w1) (packedIdx job (.var k) (.var r) (.var u)))
    (v0Arith2 (.eq (.var w1) (.add (.mul (.var q) job.vTerm) (.var u)))
      (.eq (.var q) (.add (.mul (.var k) (packedR job)) (.var r)))
      (.eq (.var w1) (packedIdx job (.var k) (.var r) (.var u))) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, packedIdx, packedQ, NumTerm.evalLen] at h1 h2 ⊢
        rw [h1, h2]) ?_
  refine v0Cut1 (.lt .zero job.vTerm)
    (v0Arith1 (.lt (.var u) job.vTerm) (.lt .zero job.vTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  exact v0WL (packedStep_tot_from_kru job hInitTot hStepTot w1 k r u hw1
    (by omega) (by omega) (by omega)) (by v0m)

private def v0_packedBranches_elim {Γ Δ : List SigmaB0Form} (job : VLJobSpec)
    (k r u w bnd : Nat)
    (hk : job.maxNumVar + 3 < k) (hr : job.maxNumVar + 3 < r) (hw : job.maxNumVar + 3 < w)
    (_hb : job.maxNumVar + 3 ≤ bnd)
    (h1 : ∀ x, bnd < x → V0ExtProof (.eq (.var r) .zero :: .lt (.var x) job.vTerm ::
      job.initAt k x :: .eq (.var w) (packedIdx job (.var k) .one (.var x)) :: Γ) Δ)
    (h2 : ∀ v, bnd < v → V0ExtProof (.lt .zero (.var r) :: .lt (.var r) (.add job.sTerm .one) ::
      .lt (.var v) job.vTerm :: job.stepAt k u v ::
      .eq (.var w) (packedIdx job (.var k) (.add (.var r) .one) (.var v)) :: Γ) Δ)
    (h3 : V0ExtProof (.eq (.var r) (.add job.sTerm .one) :: .lt (.add (.var k) .one) job.kTerm ::
      .eq (.var w) (packedIdx job (.add (.var k) .one) .zero .zero) :: Γ) Δ)
    (h4 : V0ExtProof (.eq (.var r) (.add job.sTerm .one) :: .eq (.add (.var k) .one) job.kTerm ::
      .eq (.var w) .zero :: Γ) Δ) :
    V0ExtProof (packedBranchesAt job k r u (.var w) :: Γ) Δ := by
  have hp := job_props job
  dsimp only [packedBranchesAt]
  refine .orL _ _ ?_ (.orL _ _ ?_ (.orL _ _ ?_ ?_))
  · refine v0AndL _ _ (v0SwapL _ _ ?_)
    exact v0BExElimBnd job.uVar job.vTerm _ bnd
      (fun x => .and (job.initAt k x) (.eq (.var w) (packedIdx job (.var k) .one (.var x))))
      (fun x _ => ⟨sameArithShapeEnv_substVar (A := []) job.uVar x
          (job.init.substNum job.kVar (.var k)) NumTerm.var,
        fun ρ L _ => by
          have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
            (by have := job.sTerm_fresh; omega) (.var x) ρ L
          have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
            (by have := job.vTerm_fresh; omega) (.var x) ρ L
          have hwu : w ≠ job.uVar := by omega
          have hku : k ≠ job.uVar := by omega
          show (updateEnv NumTerm.var job.uVar (.var x) w).evalLen ρ L =
              ((updateEnv NumTerm.var job.uVar (.var x) k).evalLen ρ L *
                (evalSub (updateEnv NumTerm.var job.uVar (.var x)) ρ L job.sTerm + 1 + 1) + 1) *
                evalSub (updateEnv NumTerm.var job.uVar (.var x)) ρ L job.vTerm +
                (updateEnv NumTerm.var job.uVar (.var x) job.uVar).evalLen ρ L ↔
            ρ w = (ρ k * (job.sTerm.evalLen ρ L + 1 + 1) + 1) * job.vTerm.evalLen ρ L + ρ x
          rw [hS, hV, updateEnv_ne _ _ hwu, updateEnv_ne _ _ hku, updateEnv_same]; rfl⟩)
      (fun x hx => v0SwapL _ _ (v0AndL _ _ (v0WL (h1 x hx) (by v0m))))
  · refine v0AndL _ _ (v0AndL _ _ (v0SwapL _ _ (v0WL (Γ :=
        .bEx job.vVar job.vTerm
          (.and ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))
            (.eq (.var w) (packedIdx job (.var k) (.add (.var r) .one) (.var job.vVar)))) ::
          .lt .zero (.var r) :: .lt (.var r) (.add job.sTerm .one) :: Γ) ?_ (by v0m))))
    exact v0BExElimBnd job.vVar job.vTerm _ bnd
      (fun v => .and (job.stepAt k u v)
        (.eq (.var w) (packedIdx job (.var k) (.add (.var r) .one) (.var v))))
      (fun v _ => ⟨sameArithShapeEnv_substVar (A := []) job.vVar v
          ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u)) NumTerm.var,
        fun ρ L _ => by
          have hS := evalSub_upd_fresh job.vVar (t := job.sTerm)
            (by have := job.sTerm_fresh; omega) (.var v) ρ L
          have hV := evalSub_upd_fresh job.vVar (t := job.vTerm)
            (by have := job.vTerm_fresh; omega) (.var v) ρ L
          have hwv : w ≠ job.vVar := by omega
          have hkv : k ≠ job.vVar := by omega
          have hrv : r ≠ job.vVar := by omega
          show (updateEnv NumTerm.var job.vVar (.var v) w).evalLen ρ L =
              ((updateEnv NumTerm.var job.vVar (.var v) k).evalLen ρ L *
                (evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.sTerm + 1 + 1) +
                ((updateEnv NumTerm.var job.vVar (.var v) r).evalLen ρ L + 1)) *
                evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.vTerm +
                (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen ρ L ↔
            ρ w = (ρ k * (job.sTerm.evalLen ρ L + 1 + 1) + (ρ r + 1)) *
              job.vTerm.evalLen ρ L + ρ v
          rw [hS, hV, updateEnv_ne _ _ hwv, updateEnv_ne _ _ hkv, updateEnv_ne _ _ hrv,
              updateEnv_same]; rfl⟩)
      (fun v hv => v0SwapL _ _ (v0AndL _ _ (v0WL (h2 v hv) (by v0m))))
  · exact v0AndL _ _ (v0AndL _ _ (v0WL h3 (by v0m)))
  · exact v0AndL _ _ (v0AndL _ _ (v0WL h4 (by v0m)))

private def v0_packedBranches_fun (job : VLJobSpec)
    (hInitFun : ∀ k u₁ u₂, job.maxNumVar < k → job.maxNumVar < u₁ → job.maxNumVar < u₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u₁) job.vTerm, .lt (.var u₂) job.vTerm,
        job.initAt k u₁, job.initAt k u₂] [.eq (.var u₁) (.var u₂)])
    (hStepFun : ∀ k u v₁ v₂, job.maxNumVar < k → job.maxNumVar < u →
        job.maxNumVar < v₁ → job.maxNumVar < v₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
        .lt (.var v₁) job.vTerm, .lt (.var v₂) job.vTerm,
        job.stepAt k u v₁, job.stepAt k u v₂] [.eq (.var v₁) (.var v₂)])
    (k r u w2 w3 : Nat)
    (hk : job.maxNumVar + 3 < k) (hr : job.maxNumVar + 3 < r) (hu : job.maxNumVar + 3 < u)
    (hw2 : job.maxNumVar + 3 < w2) (hw3 : job.maxNumVar + 3 < w3) :
    V0ExtProof [packedBranchesAt job k r u (.var w2), packedBranchesAt job k r u (.var w3),
      .lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
      [.eq (.var w2) (.var w3)] := by
  let bnd := max k (max r (max u (max w2 (max w3 (job.maxNumVar + 3)))))
  have hb : job.maxNumVar + 3 ≤ bnd := by dsimp only [bnd]; omega
  refine v0_packedBranches_elim job k r u w2 bnd hk hr hw2 hb
    (fun x1 hx1 => ?_) (fun v1 hv1 => ?_) ?_ ?_
  · -- w2 in Branch 1 (`r = 0`)
    refine v0WL (Γ := packedBranchesAt job k r u (.var w3) :: [.eq (.var r) .zero,
      .lt (.var x1) job.vTerm, job.initAt k x1,
      .eq (.var w2) (packedIdx job (.var k) .one (.var x1)),
      .lt (.var k) job.kTerm]) ?_ (by v0m)
    exact v0_packedBranches_elim job k r u w3 (max x1 bnd) hk hr hw3 (by omega)
      (fun x2 hx2 => v0CutW (.eq (.var x1) (.var x2))
        (hInitFun k x1 x2 (by omega) (by dsimp only [bnd] at hx1; omega)
          (by dsimp only [bnd] at hx2; omega)) (by v0m)
        (v0Arith3 (.eq (.var x1) (.var x2))
          (.eq (.var w2) (packedIdx job (.var k) .one (.var x1)))
          (.eq (.var w3) (packedIdx job (.var k) .one (.var x2)))
          (.eq (.var w2) (.var w3)) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedIdx, packedQ, NumTerm.evalLen] at h1 h2 h3 ⊢
            rw [h2, h3, h1]))
      (fun _ _ => v0ArithBot2 (.eq (.var r) .zero) (.lt .zero (.var r)) rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (v0ArithBot2 (.eq (.var r) .zero) (.eq (.var r) (.add job.sTerm .one)) rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (v0ArithBot2 (.eq (.var r) .zero) (.eq (.var r) (.add job.sTerm .one)) rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
  · -- w2 in Branch 2 (`0 < r < S + 1`)
    refine v0WL (Γ := packedBranchesAt job k r u (.var w3) :: [.lt .zero (.var r),
      .lt (.var r) (.add job.sTerm .one), .lt (.var v1) job.vTerm, job.stepAt k u v1,
      .eq (.var w2) (packedIdx job (.var k) (.add (.var r) .one) (.var v1)),
      .lt (.var k) job.kTerm, .lt (.var u) job.vTerm]) ?_ (by v0m)
    exact v0_packedBranches_elim job k r u w3 (max v1 bnd) hk hr hw3 (by omega)
      (fun _ _ => v0ArithBot2 (.lt .zero (.var r)) (.eq (.var r) .zero) rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (fun v2 hv2 => v0CutW (.eq (.var v1) (.var v2))
        (hStepFun k u v1 v2 (by omega) (by omega) (by dsimp only [bnd] at hv1; omega)
          (by dsimp only [bnd] at hv2; omega)) (by v0m)
        (v0Arith3 (.eq (.var v1) (.var v2))
          (.eq (.var w2) (packedIdx job (.var k) (.add (.var r) .one) (.var v1)))
          (.eq (.var w3) (packedIdx job (.var k) (.add (.var r) .one) (.var v2)))
          (.eq (.var w2) (.var w3)) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedIdx, packedQ, NumTerm.evalLen] at h1 h2 h3 ⊢
            rw [h2, h3, h1]))
      (v0ArithBot2 (.lt (.var r) (.add job.sTerm .one)) (.eq (.var r) (.add job.sTerm .one))
        rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (v0ArithBot2 (.lt (.var r) (.add job.sTerm .one)) (.eq (.var r) (.add job.sTerm .one))
        rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
  · -- w2 in Branch 3 (`r = S + 1 ∧ k + 1 < K`)
    refine v0WL (Γ := packedBranchesAt job k r u (.var w3) :: [
      .eq (.var r) (.add job.sTerm .one), .lt (.add (.var k) .one) job.kTerm,
      .eq (.var w2) (packedIdx job (.add (.var k) .one) .zero .zero)]) ?_ (by v0m)
    exact v0_packedBranches_elim job k r u w3 bnd hk hr hw3 hb
      (fun _ _ => v0ArithBot2 (.eq (.var r) .zero) (.eq (.var r) (.add job.sTerm .one))
        rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (fun _ _ => v0ArithBot2 (.lt (.var r) (.add job.sTerm .one)) (.eq (.var r) (.add job.sTerm .one))
        rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (v0Arith2 (.eq (.var w2) (packedIdx job (.add (.var k) .one) .zero .zero))
        (.eq (.var w3) (packedIdx job (.add (.var k) .one) .zero .zero))
        (.eq (.var w2) (.var w3)) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP] at h1 h2 ⊢; omega)
      (v0ArithBot2 (.lt (.add (.var k) .one) job.kTerm) (.eq (.add (.var k) .one) job.kTerm)
        rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
  · -- w2 in Branch 4 (`r = S + 1 ∧ k + 1 = K`)
    refine v0WL (Γ := packedBranchesAt job k r u (.var w3) :: [
      .eq (.var r) (.add job.sTerm .one), .eq (.add (.var k) .one) job.kTerm,
      .eq (.var w2) .zero]) ?_ (by v0m)
    exact v0_packedBranches_elim job k r u w3 bnd hk hr hw3 hb
      (fun _ _ => v0ArithBot2 (.eq (.var r) .zero) (.eq (.var r) (.add job.sTerm .one))
        rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (fun _ _ => v0ArithBot2 (.lt (.var r) (.add job.sTerm .one)) (.eq (.var r) (.add job.sTerm .one))
        rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (v0ArithBot2 (.lt (.add (.var k) .one) job.kTerm) (.eq (.add (.var k) .one) job.kTerm)
        rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      (v0Arith2 (.eq (.var w2) .zero) (.eq (.var w3) .zero) (.eq (.var w2) (.var w3))
        rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega)

/-- Functionality of `(packedSpec job).step` in `V⁰` from per-job `init` and `step` functionality. -/
def packedStep_fun (job : VLJobSpec)
    (hInitFun : ∀ k u₁ u₂, job.maxNumVar < k → job.maxNumVar < u₁ → job.maxNumVar < u₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u₁) job.vTerm, .lt (.var u₂) job.vTerm,
        job.initAt k u₁, job.initAt k u₂] [.eq (.var u₁) (.var u₂)])
    (hStepFun : ∀ k u v₁ v₂, job.maxNumVar < k → job.maxNumVar < u →
        job.maxNumVar < v₁ → job.maxNumVar < v₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
        .lt (.var v₁) job.vTerm, .lt (.var v₂) job.vTerm,
        job.stepAt k u v₁, job.stepAt k u v₂] [.eq (.var v₁) (.var v₂)])
    (w1 w2 w3 : Nat)
    (hw1 : (packedSpec job).maxNumVar < w1)
    (hw2 : (packedSpec job).maxNumVar < w2)
    (hw3 : (packedSpec job).maxNumVar < w3) :
    V0ExtProof [.lt (.var w1) (packedA job), .lt (.var w2) (packedA job), .lt (.var w3) (packedA job),
      (packedSpec job).stepAt w1 w2, (packedSpec job).stepAt w1 w3]
      [.eq (.var w2) (.var w3)] := by
  have hm := packedSpec_maxNumVar_ge job
  let bnd := max w1 (max w2 (max w3 (packedSpec job).maxNumVar))
  refine v0WL (Γ := (packedSpec job).stepAt w1 w2 :: [(packedSpec job).stepAt w1 w3]) ?_ (by v0m)
  refine v0_packedStep_elim job w1 w2 bnd hw1 hw2 (by dsimp only [bnd]; omega)
    fun k1 r1 u1 hk1 hr1 hu1 => ?_
  refine v0WL (Γ := (packedSpec job).stepAt w1 w3 :: [.lt (.var k1) job.kTerm,
    .lt (.var r1) (packedR job), .lt (.var u1) job.vTerm,
    .eq (.var w1) (packedIdx job (.var k1) (.var r1) (.var u1)),
    packedBranchesAt job k1 r1 u1 (.var w2)]) ?_ (by v0m)
  refine v0_packedStep_elim job w1 w3 u1 hw1 hw3 (by dsimp only [bnd] at hk1; omega)
    fun k2 r2 u2 hk2 hr2 hu2 => ?_
  have hk1' : job.maxNumVar + 3 < k1 := by dsimp only [bnd] at hk1; omega
  have hr1' : job.maxNumVar + 3 < r1 := by omega
  have hu1' : job.maxNumVar + 3 < u1 := by omega
  have hk2' : job.maxNumVar + 3 < k2 := by omega
  have hr2' : job.maxNumVar + 3 < r2 := by omega
  have hu2' : job.maxNumVar + 3 < u2 := by omega
  have hw2' : job.maxNumVar + 3 < w2 := Nat.lt_of_le_of_lt hm hw2
  have hw3' : job.maxNumVar + 3 < w3 := Nat.lt_of_le_of_lt hm hw3
  refine v0Cut1 (.eq (packedIdx job (.var k1) (.var r1) (.var u1))
      (packedIdx job (.var k2) (.var r2) (.var u2)))
    (v0Arith2 (.eq (.var w1) (packedIdx job (.var k1) (.var r1) (.var u1)))
      (.eq (.var w1) (packedIdx job (.var k2) (.var r2) (.var u2)))
      (.eq (packedIdx job (.var k1) (.var r1) (.var u1))
        (packedIdx job (.var k2) (.var r2) (.var u2))) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  refine v0CutW (.and (.eq (.var k1) (.var k2))
      (.and (.eq (.var r1) (.var r2)) (.eq (.var u1) (.var u2))))
    (v0_packedIdx_inj job (.var k1) (.var r1) (.var u1) (.var k2) (.var r2) (.var u2))
    (by v0m) ?_
  refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
  -- Transport `packedBranchesAt job k2 r2 u2 (.var w3)` to `(k1, r1, u1)` via `v0ShapeEqCond`.
  let eqC : List SigmaB0Form :=
    [.eq (.var k1) (.var k2), .eq (.var r1) (.var r2), .eq (.var u1) (.var u2)]
  have hshEq : SameArithShapeEnv eqC NumTerm.var NumTerm.var
      (packedBranchesAt job k2 r2 u2 (.var w3))
      (packedBranchesAt job k1 r1 u1 (.var w3)) := by
    have hA1 := packedBranchesAt_shape (A := eqC) job k1 r1 u1 w3 .zero hk1' hr1' hu1' hw3'
    have hA2 := packedBranchesAt_shape (A := eqC) job k2 r2 u2 w3 .zero hk2' hr2' hu2' hw3'
    have hp := job_props job
    have hmid : SameArithShapeEnv eqC
        (updateEnv (updateEnv (updateEnv
          (updateEnv (updateEnv NumTerm.var (jobW1Var job) .zero) (jobW2Var job) (.var w3))
          job.kVar (.var k2)) (jobRVar job) (.var r2)) job.uVar (.var u2))
        (updateEnv (updateEnv (updateEnv
          (updateEnv (updateEnv NumTerm.var (jobW1Var job) .zero) (jobW2Var job) (.var w3))
          job.kVar (.var k1)) (jobRVar job) (.var r1)) job.uVar (.var u1))
        (packedBranches job (.var job.kVar) (.var (jobRVar job)) (.var (jobW2Var job)))
        (packedBranches job (.var job.kVar) (.var (jobRVar job)) (.var (jobW2Var job))) :=
      sameArithShapeEnv_self eqC _ _ _ fun y _ ρ L hC => by
        have hek := of_decide_eq_true (hC _ List.mem_cons_self)
        have her := of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have heu := of_decide_eq_true
          (hC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        dsimp only [satArithAtom, NumTerm.evalLen] at hek her heu
        rcases Decidable.em (y = job.uVar) with rfl | hyu
        · simp [updateEnv]; exact heu.symm
        · rcases Decidable.em (y = jobRVar job) with rfl | hyr
          · simp [updateEnv, hyu]; exact her.symm
          · rcases Decidable.em (y = job.kVar) with rfl | hyk
            · simp [updateEnv, hyu, hyr]; exact hek.symm
            · simp [updateEnv, hyu, hyr, hyk]
    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hA2)
      (sameArithShapeEnv_trans hmid hA1)
  refine v0CutW (packedBranchesAt job k1 r1 u1 (.var w3))
    (v0ShapeEqCond eqC
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1
        · rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · rfl
          · rcases List.mem_singleton.mp h2 with rfl; rfl)
      (packedBranchesAt job k2 r2 u2 (.var w3))
      (packedBranchesAt job k1 r1 u1 (.var w3)) hshEq).1 (by v0m) ?_
  exact v0WL (v0_packedBranches_fun job hInitFun hStepFun k1 r1 u1 w2 w3
    hk1' hr1' hu1' hw2' hw3') (by v0m)

private def packedClockForm (job : VLJobSpec) (P B : Nat) (τ : NumTerm) : SigmaB0Form :=
  let q1 := max B τ.maxVar + 1
  let u1 := q1 + 1
  .imp (.lt τ (packedT job))
    (.bAll q1 (packedT job)
      (.bAll u1 job.vTerm
        (.imp (.mem (.add (.mul τ (packedA job)) (.add (.mul (.var q1) job.vTerm) (.var u1))) P)
          (.eq (.var q1) τ))))

private def packedClockPred (job : VLJobSpec) (P B : Nat)
    (hB : (packedSpec job).maxNumVar + 1 ≤ B) : TermPredForm :=
  { boundVar := B + 4
    pred := packedClockForm job P B
    pred_maxVar := fun τ => by
      have hm := packedSpec_maxNumVar_ge job
      have hp := job_props job
      dsimp only [packedClockForm, packedA, packedT, packedR,
        SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      repeat first | apply Nat.max_le.mpr; constructor | omega
    pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
      have hm := packedSpec_maxNumVar_ge job
      have hp := job_props job
      let q1 := max B τ₁.maxVar + 1; let u1 := q1 + 1
      let q2 := max B τ₂.maxVar + 1; let u2 := q2 + 1
      have hT : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L (packedT job) = evalSub s₂ ρ L (packedT job) := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L (packedT job) fun y hy => by
          have hyM : y ≤ B + 4 := by
            dsimp only [packedT, packedR, NumTerm.maxVar] at hy
            exact Nat.le_trans hy (by repeat first | apply Nat.max_le.mpr; constructor | omega)
          exact hf y hyM ρ L hC
      have hV : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L job.vTerm = evalSub s₂ ρ L job.vTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L job.vTerm fun y hy => hf y (by omega) ρ L hC
      have hA : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L (packedA job) = evalSub s₂ ρ L (packedA job) := fun ρ L hC => by
        show evalSub s₁ ρ L (packedT job) * evalSub s₁ ρ L job.vTerm =
          evalSub s₂ ρ L (packedT job) * evalSub s₂ ρ L job.vTerm
        rw [hT ρ L hC, hV ρ L hC]
      refine ⟨fun ρ L hC => by
          show evalSub s₁ ρ L τ₁ < evalSub s₁ ρ L (packedT job) ↔
            evalSub s₂ ρ L τ₂ < evalSub s₂ ρ L (packedT job)
          rw [hτ ρ L hC, hT ρ L hC],
        ⟨hT, fun sq => ⟨fun ρ L hC => by
          have hV1 := evalSub_congr_maxVar (updateEnv s₁ q1 sq) s₁ ρ L job.vTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [q1]; omega)]
          have hV2 := evalSub_congr_maxVar (updateEnv s₂ q2 sq) s₂ ρ L job.vTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [q2]; omega)]
          rw [hV1, hV2, hV ρ L hC],
         fun su => ⟨⟨rfl, fun ρ L hC => by
          let e1 := updateEnv (updateEnv s₁ q1 sq) u1 su
          let e2 := updateEnv (updateEnv s₂ q2 sq) u2 su
          have hτ1 := evalSub_congr_maxVar e1 s₁ ρ L τ₁ fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
              updateEnv_ne _ _ (by dsimp only [q1]; omega)]
          have hτ2 := evalSub_congr_maxVar e2 s₂ ρ L τ₂ fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [u2, q2]; omega),
              updateEnv_ne _ _ (by dsimp only [q2]; omega)]
          have hA1 := evalSub_congr_maxVar e1 s₁ ρ L (packedA job) fun y hy => by
            have hyB : y ≤ B := by
              dsimp only [packedA, packedT, packedR, NumTerm.maxVar] at hy
              exact Nat.le_trans hy (by repeat first | apply Nat.max_le.mpr; constructor | omega)
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
              updateEnv_ne _ _ (by dsimp only [q1]; omega)]
          have hA2 := evalSub_congr_maxVar e2 s₂ ρ L (packedA job) fun y hy => by
            have hyB : y ≤ B := by
              dsimp only [packedA, packedT, packedR, NumTerm.maxVar] at hy
              exact Nat.le_trans hy (by repeat first | apply Nat.max_le.mpr; constructor | omega)
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [u2, q2]; omega),
              updateEnv_ne _ _ (by dsimp only [q2]; omega)]
          have hV1 := evalSub_congr_maxVar e1 s₁ ρ L job.vTerm fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
              updateEnv_ne _ _ (by dsimp only [q1]; omega)]
          have hV2 := evalSub_congr_maxVar e2 s₂ ρ L job.vTerm fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [u2, q2]; omega),
              updateEnv_ne _ _ (by dsimp only [q2]; omega)]
          show evalSub e1 ρ L τ₁ * evalSub e1 ρ L (packedA job) +
              ((e1 q1).evalLen ρ L * evalSub e1 ρ L job.vTerm + (e1 u1).evalLen ρ L) =
            evalSub e2 ρ L τ₂ * evalSub e2 ρ L (packedA job) +
              ((e2 q2).evalLen ρ L * evalSub e2 ρ L job.vTerm + (e2 u2).evalLen ρ L)
          dsimp only [e1, e2] at hτ1 hτ2 hA1 hA2 hV1 hV2 ⊢
          rw [hτ1, hτ2, hA1, hA2, hV1, hV2, hτ ρ L hC, hA ρ L hC, hV ρ L hC,
              updateEnv_ne _ _ (by dsimp only [u1]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [u2]; omega), updateEnv_same, updateEnv_same]⟩,
          fun ρ L hC => by
            have hτ1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ q1 sq) u1 su) s₁ ρ L τ₁
              fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
                    updateEnv_ne _ _ (by dsimp only [q1]; omega)]
            have hτ2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ q2 sq) u2 su) s₂ ρ L τ₂
              fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp only [u2, q2]; omega),
                    updateEnv_ne _ _ (by dsimp only [q2]; omega)]
            show (updateEnv (updateEnv s₁ q1 sq) u1 su q1).evalLen ρ L =
                evalSub (updateEnv (updateEnv s₁ q1 sq) u1 su) ρ L τ₁ ↔
              (updateEnv (updateEnv s₂ q2 sq) u2 su q2).evalLen ρ L =
                evalSub (updateEnv (updateEnv s₂ q2 sq) u2 su) ρ L τ₂
            rw [hτ1, hτ2, hτ ρ L hC,
                updateEnv_ne _ _ (by dsimp only [u1]; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp only [u2]; omega), updateEnv_same]⟩⟩⟩⟩ }

private def v0_packedClock_base (job : VLJobSpec) (P B : Nat)
    (hB : (packedSpec job).maxNumVar + 1 ≤ B) :
    V0ExtProof [funcPathForm (packedSpec job) P] [packedClockForm job P B .zero] := by
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_props job
  dsimp only [packedClockForm]
  let q1 := max B NumTerm.zero.maxVar + 1; let u1 := q1 + 1
  have hT_m : (packedT job).maxVar ≤ B := by
    dsimp only [packedT, packedR, NumTerm.maxVar]
    repeat first | apply Nat.max_le.mpr; constructor | omega
  have hA_m : (packedA job).maxVar ≤ B := by
    dsimp only [packedA, NumTerm.maxVar]; exact Nat.max_le.mpr ⟨hT_m, by omega⟩
  refine v0ImpR _ _ ?_
  refine v0BAllIntroBnd q1 (packedT job) _ (u1 + 1)
    (fun q => .bAll u1 job.vTerm
      (.imp (.mem (.add (.mul .zero (packedA job)) (.add (.mul (.var q) job.vTerm) (.var u1))) P)
        (.eq (.var q) .zero)))
    (fun q hq => ⟨fun ρ L _ => evalSub_upd_fresh q1 (t := job.vTerm)
        (by dsimp only [q1]; omega) (.var q) ρ L,
      fun su => ⟨⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var q1 (.var q)) u1 su
        let eR := updateEnv NumTerm.var u1 su
        have hA1 := evalSub_congr_maxVar eL eR ρ L (packedA job) fun y hy => by
          dsimp only [eL, eR]
          rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
              updateEnv_ne _ _ (by dsimp only [q1]; omega),
              updateEnv_ne _ _ (by dsimp only [u1, q1]; omega)]
        have hV1 := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]
          rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
              updateEnv_ne _ _ (by dsimp only [q1]; omega),
              updateEnv_ne _ _ (by dsimp only [u1, q1]; omega)]
        show 0 * evalSub eL ρ L (packedA job) +
            ((eL q1).evalLen ρ L * evalSub eL ρ L job.vTerm + (eL u1).evalLen ρ L) =
          0 * evalSub eR ρ L (packedA job) +
            ((eR q).evalLen ρ L * evalSub eR ρ L job.vTerm + (eR u1).evalLen ρ L)
        dsimp only [eL, eR] at hA1 hV1 ⊢
        rw [hA1, hV1, updateEnv_ne _ _ (by dsimp only [u1]; omega), updateEnv_same,
            updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same]⟩,
       fun ρ L _ => by
        show (updateEnv (updateEnv NumTerm.var q1 (.var q)) u1 su q1).evalLen ρ L = 0 ↔
          (updateEnv NumTerm.var u1 su q).evalLen ρ L = 0
        rw [updateEnv_ne _ _ (by dsimp only [u1]; omega), updateEnv_same,
            updateEnv_ne _ _ (by omega)]⟩⟩)
    (fun q hq => v0BAllIntroBnd u1 job.vTerm _ (max q (u1 + 1))
      (fun u => .imp (.mem (.add (.mul .zero (packedA job))
            (.add (.mul (.var q) job.vTerm) (.var u))) P)
          (.eq (.var q) .zero))
      (fun u hu => ⟨⟨rfl, fun ρ L _ => by
        have hA1 := evalSub_upd_fresh u1 (t := packedA job) (by dsimp only [u1, q1]; omega) (.var u) ρ L
        have hV1 := evalSub_upd_fresh u1 (t := job.vTerm) (by dsimp only [u1, q1]; omega) (.var u) ρ L
        show 0 * evalSub (updateEnv NumTerm.var u1 (.var u)) ρ L (packedA job) +
            ((updateEnv NumTerm.var u1 (.var u) q).evalLen ρ L *
              evalSub (updateEnv NumTerm.var u1 (.var u)) ρ L job.vTerm +
              (updateEnv NumTerm.var u1 (.var u) u1).evalLen ρ L) =
          0 * (packedA job).evalLen ρ L + (ρ q * job.vTerm.evalLen ρ L + ρ u)
        rw [hA1, hV1, updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
       fun ρ L _ => by
        show (updateEnv NumTerm.var u1 (.var u) q).evalLen ρ L = 0 ↔ ρ q = 0
        rw [updateEnv_ne _ _ (by omega)]; rfl⟩)
      (fun u _ => v0ImpR _ _ (by
        let qu := NumTerm.add (.mul (.var q) job.vTerm) (.var u)
        refine v0CutW (.eq (.add (.mul .zero (packedA job)) qu) qu)
          (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m) ?_
        refine v0CutW (.mem qu P)
          (v0MemEq (.add (.mul .zero (packedA job)) qu) qu P) (by v0m) ?_
        refine v0CutW (.lt qu (packedA job))
          (v0_pair_lt (.var q) (.var u) (packedT job) job.vTerm) (by v0m) ?_
        refine v0Cut1 (.eq qu .zero)
          (v0IffMP (.mem qu P) (.eq qu .zero)
            (v0WL (v0_funcPath_base (packedSpec job) P qu) (by v0m))
            (v0W (.ax (.mem qu P)) (by v0m) (by v0m))) ?_
        exact v0Arith2 (.eq qu .zero) (.lt (.var u) job.vTerm) (.eq (.var q) .zero)
          rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, qu, NumTerm.evalLen] at h1 h2 ⊢
            rcases Nat.eq_zero_or_pos (ρ q) with hq0 | hqp
            · exact hq0
            · have : 1 * job.vTerm.evalLen ρ L ≤ ρ q * job.vTerm.evalLen ρ L :=
                Nat.mul_le_mul_right _ hqp
              omega)))

private def v0_packedClock_pair_step (job : VLJobSpec) (P B z q u : Nat)
    (hB : (packedSpec job).maxNumVar + 1 ≤ B) (hzB : B + 4 < z)
    (hq : max z (max (max B (NumTerm.var z).maxVar + 2)
      (max B (NumTerm.add (.var z) .one).maxVar + 2)) + 1 < q)
    (hu : max q (max z (max (max B (NumTerm.var z).maxVar + 2)
      (max B (NumTerm.add (.var z) .one).maxVar + 2))) + 1 < u) :
    let q0 := max B (NumTerm.var z).maxVar + 1
    let u0 := q0 + 1
    V0ExtProof [funcPathForm (packedSpec job) P,
      .lt (.add (.var z) .one) (packedT job),
      .lt (.var q) (packedT job), .lt (.var u) job.vTerm,
      .mem (.add (.mul (.add (.var z) .one) (packedA job))
        (.add (.mul (.var q) job.vTerm) (.var u))) P,
      .bAll q0 (packedT job) (.bAll u0 job.vTerm
        (.imp (.mem (.add (.mul (.var z) (packedA job))
            (.add (.mul (.var q0) job.vTerm) (.var u0))) P)
          (.eq (.var q0) (.var z))))]
      [.eq (.var q) (.add (.var z) .one)] := by
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_props job
  let spec := packedSpec job
  let q0 := max B (NumTerm.var z).maxVar + 1; let u0 := q0 + 1
  have hT_m : (packedT job).maxVar ≤ B := by
    dsimp only [packedT, packedR, NumTerm.maxVar]
    repeat first | apply Nat.max_le.mpr; constructor | omega
  have hA_m : (packedA job).maxVar ≤ B := by
    dsimp only [packedA, NumTerm.maxVar]; exact Nat.max_le.mpr ⟨hT_m, by omega⟩
  let qu := NumTerm.add (.mul (.var q) job.vTerm) (.var u)
  refine v0LetTerm qu (max u (max q (max z u0))) fun w2 hw2 => ?_
  have hzB' : (packedSpec job).maxNumVar + 5 < z := by omega
  have hqZ : z < q := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) hq
  have huQ : q < u := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) hu
  have hw2U : u < w2 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hw2
  have hw2M : spec.maxNumVar + 1 < w2 := by dsimp only [spec]; omega
  have hzM : spec.maxNumVar + 1 < z := by dsimp only [spec]; omega
  refine v0Cut1 (.lt (.var z) (packedT job))
    (v0Arith1 (.lt (.add (.var z) .one) (packedT job)) (.lt (.var z) (packedT job))
      rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0CutW (.lt qu (packedA job))
    (v0_pair_lt (.var q) (.var u) (packedT job) job.vTerm) (by v0m) ?_
  refine v0Cut1 (.lt (.var w2) (packedA job))
    (v0Arith2 (.eq (.var w2) qu) (.lt qu (packedA job)) (.lt (.var w2) (packedA job))
      rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.eq (.add (.mul (.add (.var z) .one) (packedA job)) qu)
      (.add (.mul (.add (.var z) .one) (packedA job)) (.var w2)))
    (v0Arith1 (.eq (.var w2) qu)
      (.eq (.add (.mul (.add (.var z) .one) (packedA job)) qu)
        (.add (.mul (.add (.var z) .one) (packedA job)) (.var w2)))
      rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1]) ?_
  refine v0CutW (.mem (.add (.mul (.add (.var z) .one) (packedA job)) (.var w2)) P)
    (v0MemEq (.add (.mul (.add (.var z) .one) (packedA job)) qu)
      (.add (.mul (.add (.var z) .one) (packedA job)) (.var w2)) P) (by v0m) ?_
  let rhsStep := SigmaB0Form.bEx spec.uVar spec.aTerm
    (.and (.mem (.add (.mul (.var z) spec.aTerm) (.var spec.uVar)) P)
      (spec.step.substNum spec.vVar (.var w2)))
  refine v0Cut1 rhsStep
    (v0IffMP (.mem (.add (.mul (.add (.var z) .one) (packedA job)) (.var w2)) P) rhsStep
      (v0WL (v0_funcPath_step spec P z w2 hzM hw2M) (by v0m))
      (v0W (.ax (.mem (.add (.mul (.add (.var z) .one) (packedA job)) (.var w2)) P))
        (by v0m) (by v0m))) ?_
  refine v0BExElimBnd spec.uVar spec.aTerm _ (max w2 (max u (max q (max z u0))) + 1)
    (fun w1 => .and (.mem (.add (.mul (.var z) spec.aTerm) (.var w1)) P) (spec.stepAt w1 w2))
    (fun w1 hw1 => ⟨⟨rfl, fun ρ L _ => by
      have hA := evalSub_upd_fresh spec.uVar (t := spec.aTerm)
        (by have := spec.aTerm_fresh; omega) (.var w1) ρ L
      have hzu : z ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hzM; omega
      show (updateEnv NumTerm.var spec.uVar (.var w1) z).evalLen ρ L *
          evalSub (updateEnv NumTerm.var spec.uVar (.var w1)) ρ L spec.aTerm +
          (updateEnv NumTerm.var spec.uVar (.var w1) spec.uVar).evalLen ρ L =
        ρ z * spec.aTerm.evalLen ρ L + ρ w1
      rw [hA, updateEnv_ne _ _ hzu, updateEnv_same]; rfl⟩,
     by
       have h2 := sameArithShapeEnv_substVar (A := []) spec.vVar w2 spec.step
         (updateEnv NumTerm.var spec.uVar (.var w1))
       have hw2u : w2 ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hw2M; omega
       rw [updateEnv_ne _ _ hw2u] at h2
       exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2)
         (spec.stepAt_shape w1 w2 (by omega) (by omega))⟩)
    (fun w1 hw1 => ?_)
  refine v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
  refine v0_packedStep_elim job w1 w2 w1 (by omega) (by omega) (by omega)
    fun k1 r1 u1 hk1 hr1 hu1 => ?_
  -- Instantiate IH at `qv = packedQ job (.var k1) (.var r1)` and `(.var u1)`.
  let qp := packedQ job (.var k1) (.var r1)
  refine v0LetTerm qp u1 fun qv hqv => ?_
  refine v0CutW (.lt qp (packedT job))
    (v0_pair_lt (.var k1) (.var r1) job.kTerm (packedR job)) (by v0m) ?_
  refine v0Cut1 (.lt (.var qv) (packedT job))
    (v0Arith2 (.eq (.var qv) qp) (.lt qp (packedT job)) (.lt (.var qv) (packedT job))
      rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.eq (.add (.mul (.var z) (packedA job)) (.var w1))
      (.add (.mul (.var z) (packedA job)) (.add (.mul (.var qv) job.vTerm) (.var u1))))
    (v0Arith2 (.eq (.var w1) (packedIdx job (.var k1) (.var r1) (.var u1))) (.eq (.var qv) qp)
      (.eq (.add (.mul (.var z) (packedA job)) (.var w1))
        (.add (.mul (.var z) (packedA job)) (.add (.mul (.var qv) job.vTerm) (.var u1))))
      rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, packedIdx, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2]) ?_
  refine v0CutW (.mem (.add (.mul (.var z) (packedA job))
      (.add (.mul (.var qv) job.vTerm) (.var u1))) P)
    (v0MemEq (.add (.mul (.var z) (packedA job)) (.var w1))
      (.add (.mul (.var z) (packedA job)) (.add (.mul (.var qv) job.vTerm) (.var u1))) P)
    (by v0m) ?_
  have hIH : V0ExtProof
      [.bAll q0 (packedT job) (.bAll u0 job.vTerm
          (.imp (.mem (.add (.mul (.var z) (packedA job))
              (.add (.mul (.var q0) job.vTerm) (.var u0))) P)
            (.eq (.var q0) (.var z)))),
       .lt (.var qv) (packedT job), .lt (.var u1) job.vTerm,
       .mem (.add (.mul (.var z) (packedA job)) (.add (.mul (.var qv) job.vTerm) (.var u1))) P]
      [.eq (.var qv) (.var z)] := by
    let midU := SigmaB0Form.bAll u0 job.vTerm
      (.imp (.mem (.add (.mul (.var z) (packedA job))
          (.add (.mul (.var qv) job.vTerm) (.var u0))) P)
        (.eq (.var qv) (.var z)))
    refine v0BAllUse q0 (packedT job) (.var qv) _ midU
      ⟨fun ρ L _ => evalSub_upd_fresh q0 (t := job.vTerm) (by dsimp only [q0]; omega) (.var qv) ρ L,
       fun su => ⟨⟨rfl, fun ρ L _ => by
         let eL := updateEnv (updateEnv NumTerm.var q0 (.var qv)) u0 su
         let eR := updateEnv NumTerm.var u0 su
         have hA1 := evalSub_congr_maxVar eL eR ρ L (packedA job) fun y hy => by
           dsimp only [eL, eR]
           rw [updateEnv_ne _ _ (by dsimp only [u0, q0]; omega),
               updateEnv_ne _ _ (by dsimp only [q0]; omega),
               updateEnv_ne _ _ (by dsimp only [u0, q0]; omega)]
         have hV1 := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
           dsimp only [eL, eR]
           rw [updateEnv_ne _ _ (by dsimp only [u0, q0]; omega),
               updateEnv_ne _ _ (by dsimp only [q0]; omega),
               updateEnv_ne _ _ (by dsimp only [u0, q0]; omega)]
         show (eL z).evalLen ρ L * evalSub eL ρ L (packedA job) +
             ((eL q0).evalLen ρ L * evalSub eL ρ L job.vTerm + (eL u0).evalLen ρ L) =
           (eR z).evalLen ρ L * evalSub eR ρ L (packedA job) +
             ((eR qv).evalLen ρ L * evalSub eR ρ L job.vTerm + (eR u0).evalLen ρ L)
         dsimp only [eL, eR] at hA1 hV1 ⊢
         rw [hA1, hV1, updateEnv_ne _ _ (by dsimp only [u0, q0, NumTerm.maxVar]; omega),
             updateEnv_ne _ _ (by dsimp only [q0, NumTerm.maxVar]; omega),
             updateEnv_ne _ _ (by dsimp only [u0]; omega), updateEnv_same, updateEnv_same,
             updateEnv_ne _ _ (by dsimp only [u0, q0, NumTerm.maxVar]; omega),
             updateEnv_ne _ _ (by omega), updateEnv_same]⟩,
        fun ρ L _ => by
          show (updateEnv (updateEnv NumTerm.var q0 (.var qv)) u0 su q0).evalLen ρ L =
              (updateEnv (updateEnv NumTerm.var q0 (.var qv)) u0 su z).evalLen ρ L ↔
            (updateEnv NumTerm.var u0 su qv).evalLen ρ L =
              (updateEnv NumTerm.var u0 su z).evalLen ρ L
          rw [updateEnv_ne _ _ (by dsimp only [u0]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [u0, q0, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [q0, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [u0, q0, NumTerm.maxVar]; omega)]⟩⟩
      (v0W (.ax (.lt (.var qv) (packedT job))) (by v0m) (by v0m)) ?_
    exact v0BAllUse u0 job.vTerm (.var u1) _
      (.imp (.mem (.add (.mul (.var z) (packedA job))
          (.add (.mul (.var qv) job.vTerm) (.var u1))) P)
        (.eq (.var qv) (.var z)))
      ⟨⟨rfl, fun ρ L _ => by
        have hA1 := evalSub_upd_fresh u0 (t := packedA job) (by dsimp only [u0, q0]; omega) (.var u1) ρ L
        have hV1 := evalSub_upd_fresh u0 (t := job.vTerm) (by dsimp only [u0, q0]; omega) (.var u1) ρ L
        show (updateEnv NumTerm.var u0 (.var u1) z).evalLen ρ L *
            evalSub (updateEnv NumTerm.var u0 (.var u1)) ρ L (packedA job) +
            ((updateEnv NumTerm.var u0 (.var u1) qv).evalLen ρ L *
              evalSub (updateEnv NumTerm.var u0 (.var u1)) ρ L job.vTerm +
              (updateEnv NumTerm.var u0 (.var u1) u0).evalLen ρ L) =
          ρ z * (packedA job).evalLen ρ L + (ρ qv * job.vTerm.evalLen ρ L + ρ u1)
        rw [hA1, hV1, updateEnv_ne _ _ (by dsimp only [u0, q0, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
       fun ρ L _ => by
        show (updateEnv NumTerm.var u0 (.var u1) qv).evalLen ρ L =
            (updateEnv NumTerm.var u0 (.var u1) z).evalLen ρ L ↔ ρ qv = ρ z
        rw [updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by dsimp only [u0, q0, NumTerm.maxVar]; omega)]; rfl⟩
      (v0W (.ax (.lt (.var u1) job.vTerm)) (by v0m) (by v0m))
      (v0ImpL _ _
        (v0W (.ax (.mem (.add (.mul (.var z) (packedA job))
          (.add (.mul (.var qv) job.vTerm) (.var u1))) P)) (by v0m) (by v0m))
        (v0W (.ax (.eq (.var qv) (.var z))) (by v0m) (by v0m)))
  refine v0CutW (.eq (.var qv) (.var z)) hIH (by v0m) ?_
  refine v0Cut1 (.eq qp (.var z))
    (v0Arith2 (.eq (.var qv) qp) (.eq (.var qv) (.var z)) (.eq qp (.var z))
      rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  -- Now eliminate `packedBranchesAt job k1 r1 u1 (.var w2)` into the 4 branches!
  refine v0WL (Γ := packedBranchesAt job k1 r1 u1 (.var w2) :: [
      .eq qp (.var z), .eq (.var w2) qu, .lt (.var u) job.vTerm,
      .lt (.add (.var z) .one) (packedT job)]) ?_ (by v0m)
  exact v0_packedBranches_elim job k1 r1 u1 w2 qv (by omega) (by omega) (by omega) (by omega)
    (fun x _ => by
      refine v0Cut1 (.eq qu (.add (.mul (.add (.var z) .one) job.vTerm) (.var x)))
        (v0Arith4 (.eq (.var r1) .zero) (.eq (.var w2) qu)
          (.eq (.var w2) (packedIdx job (.var k1) .one (.var x))) (.eq qp (.var z))
          (.eq qu (.add (.mul (.add (.var z) .one) job.vTerm) (.var x)))
          rfl rfl rfl rfl rfl (fun ρ L h1 h2 h3 h4 => by
            dsimp only [satArithAtomP, packedIdx, qp, packedQ, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
            have hkR : ρ k1 * (packedR job).evalLen ρ L + 1 = ρ z + 1 := by omega
            rw [← h2, h3, hkR])
          (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
      refine v0CutW (.and (.eq (.var q) (.add (.var z) .one)) (.eq (.var u) (.var x)))
        (v0_pair_inj (.var q) (.var u) (.add (.var z) .one) (.var x) job.vTerm) (by v0m) ?_
      exact v0AndL _ _ (v0W (.ax (.eq (.var q) (.add (.var z) .one))) (by v0m) (by v0m)))
    (fun v _ => by
      refine v0Cut1 (.eq qu (.add (.mul (.add (.var z) .one) job.vTerm) (.var v)))
        (v0Arith3 (.eq (.var w2) qu)
          (.eq (.var w2) (packedIdx job (.var k1) (.add (.var r1) .one) (.var v))) (.eq qp (.var z))
          (.eq qu (.add (.mul (.add (.var z) .one) job.vTerm) (.var v)))
          rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedIdx, qp, packedQ, NumTerm.evalLen] at h1 h2 h3 ⊢
            have hkR : ρ k1 * (packedR job).evalLen ρ L + (ρ r1 + 1) = ρ z + 1 := by omega
            rw [← h1, h2, hkR]) ?_
      refine v0CutW (.and (.eq (.var q) (.add (.var z) .one)) (.eq (.var u) (.var v)))
        (v0_pair_inj (.var q) (.var u) (.add (.var z) .one) (.var v) job.vTerm) (by v0m) ?_
      exact v0AndL _ _ (v0W (.ax (.eq (.var q) (.add (.var z) .one))) (by v0m) (by v0m)))
    (by
      refine v0Cut1 (.lt .zero job.vTerm)
        (v0Arith1 (.lt (.var u) job.vTerm) (.lt .zero job.vTerm) rfl rfl fun ρ L h1 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
      refine v0Cut1 (.eq qu (.add (.mul (.add (.var z) .one) job.vTerm) .zero))
        (v0Arith4 (.eq (.var r1) (.add job.sTerm .one)) (.eq (.var w2) qu)
          (.eq (.var w2) (packedIdx job (.add (.var k1) .one) .zero .zero)) (.eq qp (.var z))
          (.eq qu (.add (.mul (.add (.var z) .one) job.vTerm) .zero))
          rfl rfl rfl rfl rfl (fun ρ L h1 h2 h3 h4 => by
            dsimp only [satArithAtomP, packedIdx, qp, packedQ, packedR, NumTerm.evalLen]
              at h1 h2 h3 h4 ⊢
            have hkR : (ρ k1 + 1) * (job.sTerm.evalLen ρ L + 1 + 1) + 0 = ρ z + 1 := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [← h2, h3, hkR])
          (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
      refine v0CutW (.and (.eq (.var q) (.add (.var z) .one)) (.eq (.var u) .zero))
        (v0_pair_inj (.var q) (.var u) (.add (.var z) .one) .zero job.vTerm) (by v0m) ?_
      exact v0AndL _ _ (v0W (.ax (.eq (.var q) (.add (.var z) .one))) (by v0m) (by v0m)))
    (by
      refine v0Cut1 (.eq (.add (.var z) .one) (packedT job))
        (v0Arith3 (.eq (.var r1) (.add job.sTerm .one))
          (.eq (.add (.var k1) .one) job.kTerm) (.eq qp (.var z))
          (.eq (.add (.var z) .one) (packedT job)) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedT, qp, packedQ, packedR, NumTerm.evalLen]
              at h1 h2 h3 ⊢
            rw [← h2, Nat.add_mul, Nat.one_mul]; omega) ?_
      exact v0ArithBot2 (.eq (.add (.var z) .one) (packedT job))
        (.lt (.add (.var z) .one) (packedT job)) rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP] at h1 h2; omega)

private def v0_packedClock_step (job : VLJobSpec) (P B z : Nat)
    (hB : (packedSpec job).maxNumVar + 1 ≤ B) (hzB : B + 4 < z) :
    V0ExtProof (packedClockForm job P B (.var z) :: [funcPathForm (packedSpec job) P])
      [packedClockForm job P B (.add (.var z) .one)] := by
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_props job
  dsimp only [packedClockForm]
  let q0 := max B (NumTerm.var z).maxVar + 1; let u0 := q0 + 1
  let q1 := max B (NumTerm.add (.var z) .one).maxVar + 1; let u1 := q1 + 1
  have hT_m : (packedT job).maxVar ≤ B := by
    dsimp only [packedT, packedR, NumTerm.maxVar]
    repeat first | apply Nat.max_le.mpr; constructor | omega
  have hA_m : (packedA job).maxVar ≤ B := by
    dsimp only [packedA, NumTerm.maxVar]; exact Nat.max_le.mpr ⟨hT_m, by omega⟩
  refine v0ImpR _ _ (v0SwapL _ _ (v0ImpL _ _
    (v0Arith1 (.lt (.add (.var z) .one) (packedT job)) (.lt (.var z) (packedT job))
      rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_))
  refine v0BAllIntroBnd q1 (packedT job) _ (max z (max u0 u1) + 1)
    (fun q => .bAll u1 job.vTerm
      (.imp (.mem (.add (.mul (.add (.var z) .one) (packedA job))
          (.add (.mul (.var q) job.vTerm) (.var u1))) P)
        (.eq (.var q) (.add (.var z) .one))))
    (fun q hq => ⟨fun ρ L _ => evalSub_upd_fresh q1 (t := job.vTerm)
        (by dsimp only [q1]; omega) (.var q) ρ L,
      fun su => ⟨⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var q1 (.var q)) u1 su
        let eR := updateEnv NumTerm.var u1 su
        have hA1 := evalSub_congr_maxVar eL eR ρ L (packedA job) fun y hy => by
          dsimp only [eL, eR]
          rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
              updateEnv_ne _ _ (by dsimp only [q1]; omega),
              updateEnv_ne _ _ (by dsimp only [u1, q1]; omega)]
        have hV1 := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]
          rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
              updateEnv_ne _ _ (by dsimp only [q1]; omega),
              updateEnv_ne _ _ (by dsimp only [u1, q1]; omega)]
        show ((eL z).evalLen ρ L + 1) * evalSub eL ρ L (packedA job) +
            ((eL q1).evalLen ρ L * evalSub eL ρ L job.vTerm + (eL u1).evalLen ρ L) =
          ((eR z).evalLen ρ L + 1) * evalSub eR ρ L (packedA job) +
            ((eR q).evalLen ρ L * evalSub eR ρ L job.vTerm + (eR u1).evalLen ρ L)
        dsimp only [eL, eR] at hA1 hV1 ⊢
        rw [hA1, hV1, updateEnv_ne _ _ (by dsimp only [u1, q1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [q1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [u1]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [u1, q1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩,
       fun ρ L _ => by
        show (updateEnv (updateEnv NumTerm.var q1 (.var q)) u1 su q1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var q1 (.var q)) u1 su z).evalLen ρ L + 1 ↔
          (updateEnv NumTerm.var u1 su q).evalLen ρ L =
            (updateEnv NumTerm.var u1 su z).evalLen ρ L + 1
        rw [updateEnv_ne _ _ (by dsimp only [u1]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [u1, q1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [q1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by dsimp only [u1, q1, NumTerm.maxVar]; omega)]⟩⟩)
    (fun q hq => v0BAllIntroBnd u1 job.vTerm _ (max q (max z (max u0 u1)) + 1)
      (fun u => .imp (.mem (.add (.mul (.add (.var z) .one) (packedA job))
          (.add (.mul (.var q) job.vTerm) (.var u))) P)
        (.eq (.var q) (.add (.var z) .one)))
      (fun u hu => ⟨⟨rfl, fun ρ L _ => by
        have hA1 := evalSub_upd_fresh u1 (t := packedA job) (by dsimp only [u1, q1]; omega) (.var u) ρ L
        have hV1 := evalSub_upd_fresh u1 (t := job.vTerm) (by dsimp only [u1, q1]; omega) (.var u) ρ L
        show ((updateEnv NumTerm.var u1 (.var u) z).evalLen ρ L + 1) *
            evalSub (updateEnv NumTerm.var u1 (.var u)) ρ L (packedA job) +
            ((updateEnv NumTerm.var u1 (.var u) q).evalLen ρ L *
              evalSub (updateEnv NumTerm.var u1 (.var u)) ρ L job.vTerm +
              (updateEnv NumTerm.var u1 (.var u) u1).evalLen ρ L) =
          (ρ z + 1) * (packedA job).evalLen ρ L + (ρ q * job.vTerm.evalLen ρ L + ρ u)
        rw [hA1, hV1, updateEnv_ne _ _ (by dsimp only [u1, q1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
       fun ρ L _ => by
        show (updateEnv NumTerm.var u1 (.var u) q).evalLen ρ L =
            (updateEnv NumTerm.var u1 (.var u) z).evalLen ρ L + 1 ↔ ρ q = ρ z + 1
        rw [updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by dsimp only [u1, q1, NumTerm.maxVar]; omega)]; rfl⟩)
      (fun u hu => v0ImpR _ _
        (v0WL (v0_packedClock_pair_step job P B z q u hB hzB hq hu) (by v0m))))

private def v0_packedClock_inv (job : VLJobSpec) (P : Nat)
    (τTerm qTerm uTerm : NumTerm) :
    V0ExtProof [funcPathForm (packedSpec job) P,
      .lt τTerm (packedT job), .lt qTerm (packedT job), .lt uTerm job.vTerm,
      .mem (.add (.mul τTerm (packedA job)) (.add (.mul qTerm job.vTerm) uTerm)) P]
      [.eq qTerm τTerm] := by
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_props job
  let B := max ((packedSpec job).maxNumVar + 1)
    (max τTerm.maxVar (max qTerm.maxVar uTerm.maxVar))
  have hB : (packedSpec job).maxNumVar + 1 ≤ B := Nat.le_max_left _ _
  have hT_m : (packedT job).maxVar ≤ B := by
    dsimp only [packedT, packedR, NumTerm.maxVar]
    repeat first | apply Nat.max_le.mpr; constructor | omega
  have hA_m : (packedA job).maxVar ≤ B := by
    dsimp only [packedA, NumTerm.maxVar]; exact Nat.max_le.mpr ⟨hT_m, by omega⟩
  let Pr := packedClockPred job P B hB
  have hind := v0IndPred Pr [funcPathForm (packedSpec job) P] [] τTerm
    (v0_packedClock_base job P B hB)
    (fun z hz => v0_packedClock_step job P B z hB (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz))
  dsimp only [Pr, packedClockPred] at hind
  let q1 := max B τTerm.maxVar + 1; let u1 := q1 + 1
  refine v0CutW (packedClockForm job P B τTerm) hind (by v0m) ?_
  dsimp only [packedClockForm]
  refine v0ImpL _ _ (v0W (.ax (.lt τTerm (packedT job))) (by v0m) (by v0m)) ?_
  let midU := SigmaB0Form.bAll u1 job.vTerm
    (.imp (.mem (.add (.mul τTerm (packedA job)) (.add (.mul qTerm job.vTerm) (.var u1))) P)
      (.eq qTerm τTerm))
  refine v0BAllUse q1 (packedT job) qTerm _ midU
    ⟨fun ρ L _ => evalSub_upd_fresh q1 (t := job.vTerm) (by dsimp only [q1, B]; omega) qTerm ρ L,
     fun su => ⟨⟨rfl, fun ρ L _ => by
       let eL := updateEnv (updateEnv NumTerm.var q1 qTerm) u1 su
       let eR := updateEnv NumTerm.var u1 su
       have hτ1 := evalSub_congr_maxVar eL eR ρ L τTerm fun y hy => by
         dsimp only [eL, eR]
         rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
             updateEnv_ne _ _ (by dsimp only [q1]; omega),
             updateEnv_ne _ _ (by dsimp only [u1, q1]; omega)]
       have hA1 := evalSub_congr_maxVar eL eR ρ L (packedA job) fun y hy => by
         dsimp only [eL, eR]
         rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
             updateEnv_ne _ _ (by dsimp only [q1]; omega),
             updateEnv_ne _ _ (by dsimp only [u1, q1]; omega)]
       have hV1 := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
         dsimp only [eL, eR]
         rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
             updateEnv_ne _ _ (by dsimp only [q1]; omega),
             updateEnv_ne _ _ (by dsimp only [u1, q1]; omega)]
       have hQ1 := evalSub_upd_fresh u1 (t := qTerm) (by dsimp only [u1, q1, B]; omega) su ρ L
       show evalSub eL ρ L τTerm * evalSub eL ρ L (packedA job) +
           ((eL q1).evalLen ρ L * evalSub eL ρ L job.vTerm + (eL u1).evalLen ρ L) =
         evalSub eR ρ L τTerm * evalSub eR ρ L (packedA job) +
           (evalSub eR ρ L qTerm * evalSub eR ρ L job.vTerm + (eR u1).evalLen ρ L)
       dsimp only [eL, eR] at hτ1 hA1 hV1 hQ1 ⊢
       rw [hτ1, hA1, hV1, hQ1, updateEnv_ne _ _ (by dsimp only [u1]; omega),
           updateEnv_same, updateEnv_same, updateEnv_same]⟩,
      fun ρ L _ => by
       have hτ1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var q1 qTerm) u1 su)
         (updateEnv NumTerm.var u1 su) ρ L τTerm fun y hy => by
           rw [updateEnv_ne _ _ (by dsimp only [u1, q1]; omega),
               updateEnv_ne _ _ (by dsimp only [q1]; omega),
               updateEnv_ne _ _ (by dsimp only [u1, q1]; omega)]
       have hQ1 := evalSub_upd_fresh u1 (t := qTerm) (by dsimp only [u1, q1, B]; omega) su ρ L
       show (updateEnv (updateEnv NumTerm.var q1 qTerm) u1 su q1).evalLen ρ L =
           evalSub (updateEnv (updateEnv NumTerm.var q1 qTerm) u1 su) ρ L τTerm ↔
         evalSub (updateEnv NumTerm.var u1 su) ρ L qTerm =
           evalSub (updateEnv NumTerm.var u1 su) ρ L τTerm
       rw [hτ1, hQ1, updateEnv_ne _ _ (by dsimp only [u1]; omega), updateEnv_same]⟩⟩
    (v0W (.ax (.lt qTerm (packedT job))) (by v0m) (by v0m)) ?_
  exact v0BAllUse u1 job.vTerm uTerm _
    (.imp (.mem (.add (.mul τTerm (packedA job)) (.add (.mul qTerm job.vTerm) uTerm)) P)
      (.eq qTerm τTerm))
    ⟨⟨rfl, fun ρ L _ => by
      have hτ1 := evalSub_upd_fresh u1 (t := τTerm) (by dsimp only [u1, q1]; omega) uTerm ρ L
      have hA1 := evalSub_upd_fresh u1 (t := packedA job) (by dsimp only [u1, q1]; omega) uTerm ρ L
      have hQ1 := evalSub_upd_fresh u1 (t := qTerm) (by dsimp only [u1, q1, B]; omega) uTerm ρ L
      have hV1 := evalSub_upd_fresh u1 (t := job.vTerm) (by dsimp only [u1, q1, B]; omega) uTerm ρ L
      show evalSub (updateEnv NumTerm.var u1 uTerm) ρ L τTerm *
          evalSub (updateEnv NumTerm.var u1 uTerm) ρ L (packedA job) +
          (evalSub (updateEnv NumTerm.var u1 uTerm) ρ L qTerm *
            evalSub (updateEnv NumTerm.var u1 uTerm) ρ L job.vTerm +
            (updateEnv NumTerm.var u1 uTerm u1).evalLen ρ L) =
        τTerm.evalLen ρ L * (packedA job).evalLen ρ L +
          (qTerm.evalLen ρ L * job.vTerm.evalLen ρ L + uTerm.evalLen ρ L)
      rw [hτ1, hA1, hQ1, hV1, updateEnv_same]⟩,
     fun ρ L _ => by
      have hτ1 := evalSub_upd_fresh u1 (t := τTerm) (by dsimp only [u1, q1]; omega) uTerm ρ L
      have hQ1 := evalSub_upd_fresh u1 (t := qTerm) (by dsimp only [u1, q1, B]; omega) uTerm ρ L
      show evalSub (updateEnv NumTerm.var u1 uTerm) ρ L qTerm =
          evalSub (updateEnv NumTerm.var u1 uTerm) ρ L τTerm ↔
        qTerm.evalLen ρ L = τTerm.evalLen ρ L
      rw [hQ1, hτ1]⟩
    (v0W (.ax (.lt uTerm job.vTerm)) (by v0m) (by v0m))
    (v0ImpL _ _
      (v0W (.ax (.mem (.add (.mul τTerm (packedA job))
        (.add (.mul qTerm job.vTerm) uTerm)) P)) (by v0m) (by v0m))
      (v0W (.ax (.eq qTerm τTerm)) (by v0m) (by v0m)))

/-- Upper bound on all string variables appearing in a `VLJobSpec`. -/
def VLJobSpec.maxStrVar (job : VLJobSpec) : Nat :=
  max (max (numTermMaxStrVar job.kTerm) (max (numTermMaxStrVar job.vTerm) (numTermMaxStrVar job.sTerm)))
    (max (sigmaB0MaxStrVar job.init) (sigmaB0MaxStrVar job.step))

/-- Any string variable strictly above `job.maxStrVar` does not occur in `job`. -/
theorem VLJobSpec.hasStrVar_of_gt (job : VLJobSpec) {Z : Nat} (hZ : job.maxStrVar < Z) :
    job.hasStrVar Z = false := by
  have h1 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hZ
  have h2 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hZ
  have h1b := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h1
  dsimp only [VLJobSpec.hasStrVar]
  rw [numTerm_hasStrVar_of_gt job.kTerm (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h1),
      numTerm_hasStrVar_of_gt job.vTerm (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h1b),
      numTerm_hasStrVar_of_gt job.sTerm (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h1b),
      sigmaB0_hasStrVar_of_gt job.init (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h2),
      sigmaB0_hasStrVar_of_gt job.step (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h2)]
  rfl

private def packedTraceIdx (job : VLJobSpec) (k t x : NumTerm) : NumTerm :=
  let q := packedQ job k (.add t .one)
  .add (.mul q (packedA job)) (.add (.mul q job.vTerm) x)

private def packedTraceEntry (job : VLJobSpec) (P : Nat) (k t x : NumTerm) : SigmaB0Form :=
  .mem (packedTraceIdx job k t x) P

private def yCompKC (job : VLJobSpec) : Nat := (packedSpec job).maxNumVar + 2
private def yCompTC (job : VLJobSpec) : Nat := (packedSpec job).maxNumVar + 3
private def yCompXC (job : VLJobSpec) : Nat := (packedSpec job).maxNumVar + 4
/-- Fresh comprehension index variable for extracting `Y` from the packed trace `P`. -/
def yCompIdx (job : VLJobSpec) : Nat := (packedSpec job).maxNumVar + 5

/-- Comprehension bit-predicate extracting `Y[k, t, x]` from the packed trace `P`. -/
def yCompBody (job : VLJobSpec) (P : Nat) (idxTerm : NumTerm) : SigmaB0Form :=
  .bEx (yCompKC job) job.kTerm
    (.bEx (yCompTC job) (.add job.sTerm .one)
      (.bEx (yCompXC job) job.vTerm
        (.and (.eq idxTerm (job.cellIdx (.var (yCompKC job)) (.var (yCompTC job)) (.var (yCompXC job))))
          (packedTraceEntry job P (.var (yCompKC job)) (.var (yCompTC job)) (.var (yCompXC job))))))

/-- `yCompBody job P idxTerm` does not mention `Z` when `Z ≠ P`, `job`, and `idxTerm` omit `Z`. -/
theorem yCompBody_hasStrVar (job : VLJobSpec) (P Z : Nat) (idxTerm : NumTerm)
    (hZP : Z ≠ P) (hJob : job.hasStrVar Z = false) (hIdx : idxTerm.hasStrVar Z = false) :
    (yCompBody job P idxTerm).hasStrVar Z = false := by
  dsimp only [VLJobSpec.hasStrVar] at hJob
  simp only [Bool.or_eq_false_iff] at hJob
  dsimp only [yCompBody, packedTraceEntry, packedTraceIdx, packedQ, packedA, packedT, packedR,
    VLJobSpec.cellIdx, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hJob.1.1.1.1, hJob.1.1.1.2, hJob.1.1.2, hIdx, Ne.symm hZP]

/-- Comprehension axiom instance defining `Y` of length `job.lenTerm` from `P`. -/
def yDefForm (job : VLJobSpec) (P Y : Nat) : SigmaB0Form :=
  .bAll (yCompIdx job) job.lenTerm (.iff (.mem (.var (yCompIdx job)) Y) (yCompBody job P (.var (yCompIdx job))))

private def v0_yDef_iff (job : VLJobSpec) (P Y k t x : Nat)
    (hk : (packedSpec job).maxNumVar + 6 < k)
    (ht : (packedSpec job).maxNumVar + 6 < t)
    (hx : (packedSpec job).maxNumVar + 6 < x) :
    V0ExtProof [yDefForm job P Y,
      .lt (.var k) job.kTerm, .lt (.var t) (.add job.sTerm .one), .lt (.var x) job.vTerm]
      [SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.var t) (.var x)) Y)
        (packedTraceEntry job P (.var k) (.var t) (.var x))] := by
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_props job
  let b0 := (packedSpec job).maxNumVar + 1
  let kC := yCompKC job; let tC := yCompTC job; let xC := yCompXC job
  let idxVar := yCompIdx job
  let cTerm := job.cellIdx (.var k) (.var t) (.var x)
  have hS1_m : (NumTerm.add job.sTerm .one).maxVar < min kC (min tC xC) := by
    dsimp only [kC, tC, xC, yCompKC, yCompTC, yCompXC, NumTerm.maxVar]
    repeat first | apply Nat.lt_min.mpr; constructor | apply Nat.max_lt.mpr; constructor | omega
  have hV_m : job.vTerm.maxVar < min kC (min tC xC) := by
    dsimp only [kC, tC, xC, yCompKC, yCompTC, yCompXC]
    repeat first | apply Nat.lt_min.mpr; constructor | omega
  have hK_m : job.kTerm.maxVar ≤ b0 := by dsimp only [b0]; omega
  have hA_m : (packedA job).maxVar ≤ b0 := by
    dsimp only [packedA, packedT, packedR, b0, NumTerm.maxVar]
    repeat first | apply Nat.max_le.mpr; constructor | omega
  have hCellC_m : (job.cellIdx (.var kC) (.var tC) (.var xC)).maxVar ≤ xC := by
    dsimp only [VLJobSpec.cellIdx, kC, tC, xC, yCompKC, yCompTC, yCompXC, NumTerm.maxVar]
    repeat first | apply Nat.max_le.mpr; constructor | omega
  have hTraceC_m : (packedTraceIdx job (.var kC) (.var tC) (.var xC)).maxVar ≤ xC := by
    dsimp only [packedTraceIdx, packedQ, packedR, packedA, packedT, kC, tC, xC,
      yCompKC, yCompTC, yCompXC, NumTerm.maxVar]
    repeat first | apply Nat.max_le.mpr; constructor | omega
  refine v0CutW (.lt (.add (.mul (.var k) (.add job.sTerm .one)) (.var t))
      (.mul job.kTerm (.add job.sTerm .one)))
    (v0_pair_lt (.var k) (.var t) job.kTerm (.add job.sTerm .one)) (by v0m) ?_
  refine v0CutW (.lt cTerm job.lenTerm)
    (v0_pair_lt (.add (.mul (.var k) (.add job.sTerm .one)) (.var t)) (.var x)
      (.mul job.kTerm (.add job.sTerm .one)) job.vTerm) (by v0m) ?_
  have hInst : V0ExtProof [yDefForm job P Y, .lt cTerm job.lenTerm]
      [SigmaB0Form.iff (.mem cTerm Y) (yCompBody job P cTerm)] := by
    dsimp only [yDefForm]
    refine v0BAllUse idxVar job.lenTerm cTerm _
      (SigmaB0Form.iff (.mem cTerm Y) (yCompBody job P cTerm))
      (sameArithShapeEnv_iff ⟨rfl, fun _ _ _ => by simp [idxVar, evalSub, updateEnv]⟩ ?_)
      (v0W (.ax (.lt cTerm job.lenTerm)) (by v0m) (by v0m))
      (v0W (.ax (SigmaB0Form.iff (.mem cTerm Y) (yCompBody job P cTerm))) (by v0m) (by v0m))
    · dsimp only [yCompBody]
      refine ⟨fun ρ L _ => evalSub_upd_fresh idxVar (t := job.kTerm)
          (by dsimp only [idxVar, yCompIdx]; omega) cTerm ρ L,
        fun sk => ⟨fun ρ L _ => evalSub_congr_maxVar
            (updateEnv (updateEnv NumTerm.var idxVar cTerm) kC sk)
            (updateEnv NumTerm.var kC sk) ρ L (.add job.sTerm .one) fun y hy => by
            have hyS : y ≤ job.sTerm.maxVar := by
              dsimp only [NumTerm.maxVar] at hy; omega
            rw [updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega),
                updateEnv_ne _ _ (by dsimp only [idxVar, yCompIdx]; omega),
                updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega)],
         fun st => ⟨fun ρ L _ => evalSub_congr_maxVar
            (updateEnv (updateEnv (updateEnv NumTerm.var idxVar cTerm) kC sk) tC st)
            (updateEnv (updateEnv NumTerm.var kC sk) tC st) ρ L job.vTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [tC, yCompTC]; omega),
                updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega),
                updateEnv_ne _ _ (by dsimp only [idxVar, yCompIdx]; omega),
                updateEnv_ne _ _ (by dsimp only [tC, yCompTC]; omega),
                updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega)],
          fun sx => by
            let eL := updateEnv (updateEnv (updateEnv (updateEnv NumTerm.var idxVar cTerm)
              kC sk) tC st) xC sx
            let eR := updateEnv (updateEnv (updateEnv NumTerm.var kC sk) tC st) xC sx
            have heLR : ∀ y, y ≠ idxVar → eL y = eR y := fun y hyI => by
              dsimp only [eL, eR]
              rcases Decidable.em (y = xC) with rfl | hyx
              · simp [updateEnv]
              · rcases Decidable.em (y = tC) with rfl | hyt
                · simp [updateEnv, hyx]
                · rcases Decidable.em (y = kC) with rfl | hyk
                  · simp [updateEnv, hyx, hyt]
                  · simp [updateEnv, hyx, hyt, hyk, hyI]
            refine ⟨fun ρ L _ => ?_, ⟨rfl, fun ρ L _ => ?_⟩⟩
            · have hcell : evalSub eL ρ L (job.cellIdx (.var kC) (.var tC) (.var xC)) =
                  evalSub eR ρ L (job.cellIdx (.var kC) (.var tC) (.var xC)) :=
                evalSub_congr_maxVar eL eR ρ L (job.cellIdx (.var kC) (.var tC) (.var xC))
                  fun y hy => by
                    have hyX : y ≤ xC := Nat.le_trans hy hCellC_m
                    rw [heLR y (by dsimp only [xC, idxVar, yCompXC, yCompIdx] at hyX ⊢; omega)]
              have hcR : evalSub eR ρ L cTerm = cTerm.evalLen ρ L := by
                have hR_b0 : ∀ y, y ≤ b0 → eR y = .var y := fun y hy => by
                  dsimp only [eR]
                  rw [updateEnv_ne _ _ (by dsimp only [xC, yCompXC, b0] at hy ⊢; omega),
                      updateEnv_ne _ _ (by dsimp only [tC, yCompTC, b0] at hy ⊢; omega),
                      updateEnv_ne _ _ (by dsimp only [kC, yCompKC, b0] at hy ⊢; omega)]
                have hS := evalSub_congr_maxVar eR NumTerm.var ρ L job.sTerm fun y hy => by
                  rw [hR_b0 y (by dsimp only [b0]; omega)]
                have hV := evalSub_congr_maxVar eR NumTerm.var ρ L job.vTerm fun y hy => by
                  rw [hR_b0 y (by dsimp only [b0]; omega)]
                have hkR : eR k = .var k := by
                  dsimp only [eR]
                  rw [updateEnv_ne _ _ (by dsimp only [xC, yCompXC]; omega),
                      updateEnv_ne _ _ (by dsimp only [tC, yCompTC]; omega),
                      updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega)]
                have htR : eR t = .var t := by
                  dsimp only [eR]
                  rw [updateEnv_ne _ _ (by dsimp only [xC, yCompXC]; omega),
                      updateEnv_ne _ _ (by dsimp only [tC, yCompTC]; omega),
                      updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega)]
                have hxR : eR x = .var x := by
                  dsimp only [eR]
                  rw [updateEnv_ne _ _ (by dsimp only [xC, yCompXC]; omega),
                      updateEnv_ne _ _ (by dsimp only [tC, yCompTC]; omega),
                      updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega)]
                show ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + (eR t).evalLen ρ L) *
                    evalSub eR ρ L job.vTerm + (eR x).evalLen ρ L =
                  (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ t) * job.vTerm.evalLen ρ L + ρ x
                rw [hkR, htR, hxR, hS, hV]; rfl
              have hiL : eL idxVar = cTerm := by
                dsimp only [eL]
                rw [updateEnv_ne _ _ (by dsimp only [idxVar, xC, yCompIdx, yCompXC]; omega),
                    updateEnv_ne _ _ (by dsimp only [idxVar, tC, yCompIdx, yCompTC]; omega),
                    updateEnv_ne _ _ (by dsimp only [idxVar, kC, yCompIdx, yCompKC]; omega),
                    updateEnv_same]
              show (eL idxVar).evalLen ρ L =
                  evalSub eL ρ L (job.cellIdx (.var kC) (.var tC) (.var xC)) ↔
                evalSub eR ρ L cTerm =
                  evalSub eR ρ L (job.cellIdx (.var kC) (.var tC) (.var xC))
              rw [hiL, hcR, hcell]
            · exact evalSub_congr_maxVar eL eR ρ L (packedTraceIdx job (.var kC) (.var tC) (.var xC))
                fun y hy => by
                  have hyX : y ≤ xC := Nat.le_trans hy hTraceC_m
                  rw [heLR y (by dsimp only [xC, idxVar, yCompXC, yCompIdx] at hyX ⊢; omega)]⟩⟩⟩
  have hInnerSh : ∀ k' t' x', xC < k' → xC < t' → xC < x' →
      SameArithShapeEnv []
        (updateEnv (updateEnv (updateEnv NumTerm.var kC (.var k')) tC (.var t')) xC (.var x'))
        NumTerm.var
        (.and (.eq cTerm (job.cellIdx (.var kC) (.var tC) (.var xC)))
          (packedTraceEntry job P (.var kC) (.var tC) (.var xC)))
        (.and (.eq cTerm (job.cellIdx (.var k') (.var t') (.var x')))
          (packedTraceEntry job P (.var k') (.var t') (.var x'))) := by
    intro k' t' x' hk' ht' hx'
    let env := updateEnv (updateEnv (updateEnv NumTerm.var kC (.var k')) tC (.var t')) xC (.var x')
    have hFresh : ∀ y, y ≤ b0 → env y = .var y := fun y hy => by
      dsimp only [env]
      rw [updateEnv_ne _ _ (by dsimp only [xC, yCompXC, b0] at hy ⊢; omega),
          updateEnv_ne _ _ (by dsimp only [tC, yCompTC, b0] at hy ⊢; omega),
          updateEnv_ne _ _ (by dsimp only [kC, yCompKC, b0] at hy ⊢; omega)]
    have hkE : env kC = .var k' := by
      dsimp only [env]
      rw [updateEnv_ne _ _ (by dsimp only [kC, xC, yCompKC, yCompXC]; omega),
          updateEnv_ne _ _ (by dsimp only [kC, tC, yCompKC, yCompTC]; omega), updateEnv_same]
    have htE : env tC = .var t' := by
      dsimp only [env]
      rw [updateEnv_ne _ _ (by dsimp only [tC, xC, yCompTC, yCompXC]; omega), updateEnv_same]
    have hxE : env xC = .var x' := updateEnv_same _ _ _
    have hk0 : env k = .var k := by
      dsimp only [env]
      rw [updateEnv_ne _ _ (by dsimp only [xC, yCompXC]; omega),
          updateEnv_ne _ _ (by dsimp only [tC, yCompTC]; omega),
          updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega)]
    have ht0 : env t = .var t := by
      dsimp only [env]
      rw [updateEnv_ne _ _ (by dsimp only [xC, yCompXC]; omega),
          updateEnv_ne _ _ (by dsimp only [tC, yCompTC]; omega),
          updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega)]
    have hx0 : env x = .var x := by
      dsimp only [env]
      rw [updateEnv_ne _ _ (by dsimp only [xC, yCompXC]; omega),
          updateEnv_ne _ _ (by dsimp only [tC, yCompTC]; omega),
          updateEnv_ne _ _ (by dsimp only [kC, yCompKC]; omega)]
    refine ⟨fun ρ L _ => ?_, ⟨rfl, fun ρ L _ => ?_⟩⟩
    · have hS := evalSub_congr_maxVar env NumTerm.var ρ L job.sTerm fun y hy => by
        rw [hFresh y (by dsimp only [b0]; omega)]
      have hV := evalSub_congr_maxVar env NumTerm.var ρ L job.vTerm fun y hy => by
        rw [hFresh y (by dsimp only [b0]; omega)]
      show ((env k).evalLen ρ L * (evalSub env ρ L job.sTerm + 1) + (env t).evalLen ρ L) *
          evalSub env ρ L job.vTerm + (env x).evalLen ρ L =
          ((env kC).evalLen ρ L * (evalSub env ρ L job.sTerm + 1) + (env tC).evalLen ρ L) *
          evalSub env ρ L job.vTerm + (env xC).evalLen ρ L ↔
        (ρ k * (evalSub NumTerm.var ρ L job.sTerm + 1) + ρ t) *
          evalSub NumTerm.var ρ L job.vTerm + ρ x =
          (ρ k' * (evalSub NumTerm.var ρ L job.sTerm + 1) + ρ t') *
          evalSub NumTerm.var ρ L job.vTerm + ρ x'
      rw [hk0, ht0, hx0, hkE, htE, hxE, hS, hV]; rfl
    · have hS := evalSub_congr_maxVar env NumTerm.var ρ L job.sTerm fun y hy => by
        rw [hFresh y (by dsimp only [b0]; omega)]
      have hV := evalSub_congr_maxVar env NumTerm.var ρ L job.vTerm fun y hy => by
        rw [hFresh y (by dsimp only [b0]; omega)]
      have hA := evalSub_congr_maxVar env NumTerm.var ρ L (packedA job) fun y hy => by
        rw [hFresh y (by omega)]
      show ((env kC).evalLen ρ L * (evalSub env ρ L job.sTerm + 1 + 1) +
            ((env tC).evalLen ρ L + 1)) * evalSub env ρ L (packedA job) +
          (((env kC).evalLen ρ L * (evalSub env ρ L job.sTerm + 1 + 1) +
            ((env tC).evalLen ρ L + 1)) * evalSub env ρ L job.vTerm + (env xC).evalLen ρ L) =
        (ρ k' * (evalSub NumTerm.var ρ L job.sTerm + 1 + 1) + (ρ t' + 1)) *
          evalSub NumTerm.var ρ L (packedA job) +
          ((ρ k' * (evalSub NumTerm.var ρ L job.sTerm + 1 + 1) + (ρ t' + 1)) *
            evalSub NumTerm.var ρ L job.vTerm + ρ x')
      rw [hkE, htE, hxE, hS, hV, hA]; rfl
  have hBodyIff : V0ExtProof
      [.lt (.var k) job.kTerm, .lt (.var t) (.add job.sTerm .one), .lt (.var x) job.vTerm]
      [SigmaB0Form.iff (yCompBody job P cTerm)
        (packedTraceEntry job P (.var k) (.var t) (.var x))] := by
    refine v0IffR _ _ ?_ ?_
    · dsimp only [yCompBody]
      refine v0BEx3ElimBnd kC tC xC job.kTerm (.add job.sTerm .one) job.vTerm _
        (max k (max t (max x xC)))
        (fun k' t' x' => .and (.eq cTerm (job.cellIdx (.var k') (.var t') (.var x')))
          (packedTraceEntry job P (.var k') (.var t') (.var x')))
        (by dsimp only [kC, tC, xC, yCompKC, yCompTC, yCompXC]; omega) hS1_m hV_m
        (by dsimp only [kC, tC, xC, yCompKC, yCompTC, yCompXC]
            repeat first | apply Nat.max_le.mpr; constructor | omega)
        (fun k' t' x' hk' ht' hx' => hInnerSh k' t' x'
          (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hk')
          (by omega) (by omega))
        fun k' t' x' hk' ht' hx' => ?_
      refine v0WL (Γ := .and (.eq cTerm (job.cellIdx (.var k') (.var t') (.var x')))
          (packedTraceEntry job P (.var k') (.var t') (.var x')) :: [
          .lt (.var k') job.kTerm, .lt (.var t') (.add job.sTerm .one), .lt (.var x') job.vTerm,
          .lt (.var k) job.kTerm, .lt (.var t) (.add job.sTerm .one), .lt (.var x) job.vTerm])
        ?_ (by v0m)
      refine v0AndL _ _ ?_
      let pL := NumTerm.add (.mul (.var k) (.add job.sTerm .one)) (.var t)
      let pR := NumTerm.add (.mul (.var k') (.add job.sTerm .one)) (.var t')
      refine v0CutW (.and (.eq pL pR) (.eq (.var x) (.var x')))
        (v0_pair_inj pL (.var x) pR (.var x') job.vTerm) (by v0m) ?_
      refine v0AndL _ _ ?_
      refine v0CutW (.and (.eq (.var k) (.var k')) (.eq (.var t) (.var t')))
        (v0_pair_inj (.var k) (.var t) (.var k') (.var t') (.add job.sTerm .one)) (by v0m) ?_
      refine v0AndL _ _ ?_
      refine v0Cut1 (.eq (packedTraceIdx job (.var k') (.var t') (.var x'))
          (packedTraceIdx job (.var k) (.var t) (.var x)))
        (v0Arith3 (.eq (.var k) (.var k')) (.eq (.var t) (.var t')) (.eq (.var x) (.var x'))
          (.eq (packedTraceIdx job (.var k') (.var t') (.var x'))
            (packedTraceIdx job (.var k) (.var t) (.var x)))
          rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedTraceIdx, packedQ, NumTerm.evalLen] at h1 h2 h3 ⊢
            rw [h1, h2, h3]) ?_
      exact v0WL (v0MemEq (packedTraceIdx job (.var k') (.var t') (.var x'))
        (packedTraceIdx job (.var k) (.var t) (.var x)) P) (by v0m)
    · dsimp only [yCompBody]
      have hkX : max kC (max tC xC) < k := by
        dsimp only [kC, tC, xC, yCompKC, yCompTC, yCompXC]
        repeat first | apply Nat.max_lt.mpr; constructor | omega
      have htX : max kC (max tC xC) < t := by
        dsimp only [kC, tC, xC, yCompKC, yCompTC, yCompXC]
        repeat first | apply Nat.max_lt.mpr; constructor | omega
      have hxX : max kC (max tC xC) < x := by
        dsimp only [kC, tC, xC, yCompKC, yCompTC, yCompXC]
        repeat first | apply Nat.max_lt.mpr; constructor | omega
      exact v0BEx3Wit kC tC xC job.kTerm (.add job.sTerm .one) job.vTerm k t x _ _
        (by dsimp only [kC, tC, xC, yCompKC, yCompTC, yCompXC]; omega) hS1_m hV_m hkX htX hxX
        (hInnerSh k t x (by dsimp only [xC, yCompXC]; omega)
          (by dsimp only [xC, yCompXC]; omega) (by dsimp only [xC, yCompXC]; omega))
        (v0W (.ax (.lt (.var k) job.kTerm)) (by v0m) (by v0m))
        (v0W (.ax (.lt (.var t) (.add job.sTerm .one))) (by v0m) (by v0m))
        (v0W (.ax (.lt (.var x) job.vTerm)) (by v0m) (by v0m))
        (.andR _ _
          (v0WL (v0ArithTrue (.eq cTerm cTerm) rfl fun _ _ => by simp [satArithAtom]) (by v0m))
          (v0W (.ax (packedTraceEntry job P (.var k) (.var t) (.var x))) (by v0m) (by v0m)))
  refine v0CutW (SigmaB0Form.iff (.mem cTerm Y) (yCompBody job P cTerm)) hInst (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (yCompBody job P cTerm)
      (packedTraceEntry job P (.var k) (.var t) (.var x))) hBodyIff (by v0m) ?_
  exact v0WL (v0IffTrans (.mem cTerm Y) (yCompBody job P cTerm)
    (packedTraceEntry job P (.var k) (.var t) (.var x))) (by v0m)

/-- Equality congruence for `VLJobSpec.initAt` in `V⁰`. -/
def VLJobSpec.initAt_eq (job : VLJobSpec) (k₁ u₁ k₂ u₂ : Nat)
    (hk₁ : job.maxNumVar < k₁) (hk₂ : job.maxNumVar < k₂) :
    V0ExtProof [.eq (.var k₁) (.var k₂), .eq (.var u₁) (.var u₂), job.initAt k₁ u₁]
      [job.initAt k₂ u₂] := by
  let eqC : List SigmaB0Form := [.eq (.var k₁) (.var k₂), .eq (.var u₁) (.var u₂)]
  have hsh : SameArithShapeEnv eqC NumTerm.var NumTerm.var
      (job.initAt k₁ u₁) (job.initAt k₂ u₂) := by
    have h1 := job.initAt_shape (A := eqC) k₁ u₁ hk₁
    have h2 := job.initAt_shape (A := eqC) k₂ u₂ hk₂
    have hmid : SameArithShapeEnv eqC
        (updateEnv (updateEnv NumTerm.var job.kVar (.var k₁)) job.uVar (.var u₁))
        (updateEnv (updateEnv NumTerm.var job.kVar (.var k₂)) job.uVar (.var u₂))
        job.init job.init :=
      sameArithShapeEnv_self eqC job.init _ _ fun y _ ρ L hC => by
        have hek := of_decide_eq_true (hC _ List.mem_cons_self)
        have heu := of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self))
        dsimp only [satArithAtom, NumTerm.evalLen] at hek heu
        rcases Decidable.em (y = job.uVar) with rfl | hyu
        · simp [updateEnv]; exact heu
        · rcases Decidable.em (y = job.kVar) with rfl | hyk
          · simp [updateEnv, hyu]; exact hek
          · simp [updateEnv, hyu, hyk]
    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
      (sameArithShapeEnv_trans hmid h2)
  exact v0WL (v0ShapeEqCond eqC
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1
      · rfl
      · rcases List.mem_singleton.mp h1 with rfl; rfl)
    (job.initAt k₁ u₁) (job.initAt k₂ u₂) hsh).1 (by v0m)

/-- Equality congruence for `VLJobSpec.stepAt` in `V⁰`. -/
def VLJobSpec.stepAt_eq (job : VLJobSpec) (k₁ u₁ v₁ k₂ u₂ v₂ : Nat)
    (hk₁ : job.maxNumVar < k₁) (hu₁ : job.maxNumVar < u₁)
    (hk₂ : job.maxNumVar < k₂) (hu₂ : job.maxNumVar < u₂) :
    V0ExtProof [.eq (.var k₁) (.var k₂), .eq (.var u₁) (.var u₂), .eq (.var v₁) (.var v₂),
      job.stepAt k₁ u₁ v₁] [job.stepAt k₂ u₂ v₂] := by
  let eqC : List SigmaB0Form :=
    [.eq (.var k₁) (.var k₂), .eq (.var u₁) (.var u₂), .eq (.var v₁) (.var v₂)]
  have hsh : SameArithShapeEnv eqC NumTerm.var NumTerm.var
      (job.stepAt k₁ u₁ v₁) (job.stepAt k₂ u₂ v₂) := by
    have h1 := job.stepAt_shape (A := eqC) k₁ u₁ v₁ hk₁ hu₁
    have h2 := job.stepAt_shape (A := eqC) k₂ u₂ v₂ hk₂ hu₂
    have hmid : SameArithShapeEnv eqC
        (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k₁))
          job.uVar (.var u₁)) job.vVar (.var v₁))
        (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k₂))
          job.uVar (.var u₂)) job.vVar (.var v₂))
        job.step job.step :=
      sameArithShapeEnv_self eqC job.step _ _ fun y _ ρ L hC => by
        have hek := of_decide_eq_true (hC _ List.mem_cons_self)
        have heu := of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hev := of_decide_eq_true
          (hC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        dsimp only [satArithAtom, NumTerm.evalLen] at hek heu hev
        rcases Decidable.em (y = job.vVar) with rfl | hyv
        · simp [updateEnv]; exact hev
        · rcases Decidable.em (y = job.uVar) with rfl | hyu
          · simp [updateEnv, hyv]; exact heu
          · rcases Decidable.em (y = job.kVar) with rfl | hyk
            · simp [updateEnv, hyv, hyu]; exact hek
            · simp [updateEnv, hyv, hyu, hyk]
    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
      (sameArithShapeEnv_trans hmid h2)
  exact v0WL (v0ShapeEqCond eqC
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1
      · rfl
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rfl
        · rcases List.mem_singleton.mp h2 with rfl; rfl)
    (job.stepAt k₁ u₁ v₁) (job.stepAt k₂ u₂ v₂) hsh).1 (by v0m)

private def v0_multiRun_base_fwd (job : VLJobSpec) (P k u τ v2 : Nat)
    (hk : (packedSpec job).maxNumVar + 6 < k)
    (hu : (packedSpec job).maxNumVar + 6 < u)
    (hτ : max k u < τ) (hv2 : τ < v2) :
    V0ExtProof [funcPathForm (packedSpec job) P,
      .lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
      .lt (.var τ) (packedT job), .lt (.var v2) (packedA job),
      .eq (.var τ) (.mul (.var k) (packedR job)),
      .eq (.var v2) (packedIdx job (.var k) .one (.var u)),
      .mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P]
      [job.initAt k u] := by
  have hm := packedSpec_maxNumVar_ge job
  let spec := packedSpec job
  have hτM : spec.maxNumVar + 1 < τ := by dsimp only [spec]; omega
  have hv2M : spec.maxNumVar + 1 < v2 := by dsimp only [spec]; omega
  let rhsStep := SigmaB0Form.bEx spec.uVar spec.aTerm
    (.and (.mem (.add (.mul (.var τ) spec.aTerm) (.var spec.uVar)) P)
      (spec.step.substNum spec.vVar (.var v2)))
  refine v0Cut1 rhsStep
    (v0IffMP (.mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P) rhsStep
      (v0WL (v0_funcPath_step spec P τ v2 hτM hv2M) (by v0m))
      (v0W (.ax (.mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P))
        (by v0m) (by v0m))) ?_
  refine v0BExElimBnd spec.uVar spec.aTerm _ (v2 + 1)
    (fun w1 => .and (.mem (.add (.mul (.var τ) spec.aTerm) (.var w1)) P) (spec.stepAt w1 v2))
    (fun w1 hw1 => ⟨⟨rfl, fun ρ L _ => by
      have hA := evalSub_upd_fresh spec.uVar (t := spec.aTerm)
        (by have := spec.aTerm_fresh; omega) (.var w1) ρ L
      have hτu : τ ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hτM; omega
      show (updateEnv NumTerm.var spec.uVar (.var w1) τ).evalLen ρ L *
          evalSub (updateEnv NumTerm.var spec.uVar (.var w1)) ρ L spec.aTerm +
          (updateEnv NumTerm.var spec.uVar (.var w1) spec.uVar).evalLen ρ L =
        ρ τ * spec.aTerm.evalLen ρ L + ρ w1
      rw [hA, updateEnv_ne _ _ hτu, updateEnv_same]; rfl⟩,
     by
       have h2 := sameArithShapeEnv_substVar (A := []) spec.vVar v2 spec.step
         (updateEnv NumTerm.var spec.uVar (.var w1))
       have hv2u : v2 ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hv2M; omega
       rw [updateEnv_ne _ _ hv2u] at h2
       exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2)
         (spec.stepAt_shape w1 v2 (by dsimp only [spec]; omega) (by dsimp only [spec]; omega))⟩)
    fun w1 hw1 => ?_
  refine v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
  refine v0_packedStep_elim job w1 v2 w1 (by omega) (by omega) (by omega)
    fun k1 r1 u1 hk1 hr1 hu1 => ?_
  let q1 := packedQ job (.var k1) (.var r1)
  refine v0CutW (.lt q1 (packedT job))
    (v0_pair_lt (.var k1) (.var r1) job.kTerm (packedR job)) (by v0m) ?_
  refine v0Cut1 (.eq (.add (.mul (.var τ) (packedA job)) (.var w1))
      (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1))))
    (v0Arith1 (.eq (.var w1) (packedIdx job (.var k1) (.var r1) (.var u1)))
      (.eq (.add (.mul (.var τ) (packedA job)) (.var w1))
        (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1))))
      rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, packedIdx, q1, NumTerm.evalLen] at h1 ⊢; rw [h1]) ?_
  refine v0CutW (.mem (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1))) P)
    (v0MemEq (.add (.mul (.var τ) (packedA job)) (.var w1))
      (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1))) P) (by v0m) ?_
  refine v0CutW (.eq q1 (.var τ))
    (v0_packedClock_inv job P (.var τ) q1 (.var u1)) (by v0m) ?_
  refine v0Cut1 (.eq q1 (.add (.mul (.var k) (packedR job)) .zero))
    (v0Arith2 (.eq q1 (.var τ)) (.eq (.var τ) (.mul (.var k) (packedR job)))
      (.eq q1 (.add (.mul (.var k) (packedR job)) .zero))
      rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  refine v0CutW (.lt .zero (packedR job))
    (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, packedR, NumTerm.evalLen]) (by v0m) ?_
  refine v0CutW (.and (.eq (.var k1) (.var k)) (.eq (.var r1) .zero))
    (v0_pair_inj (.var k1) (.var r1) (.var k) .zero (packedR job)) (by v0m) ?_
  refine v0AndL _ _ ?_
  refine v0WL (Γ := packedBranchesAt job k1 r1 u1 (.var v2) :: [
      .eq (.var k1) (.var k), .eq (.var r1) .zero,
      .eq (.var v2) (packedIdx job (.var k) .one (.var u)), .lt (.var u) job.vTerm]) ?_ (by v0m)
  exact v0_packedBranches_elim job k1 r1 u1 v2 u1 (by omega) (by omega) (by omega) (by omega)
    (fun x hx => by
      refine v0CutW (.lt .one (packedR job))
        (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, packedR, NumTerm.evalLen]) (by v0m) ?_
      refine v0Cut1 (.eq (packedIdx job (.var k1) .one (.var x))
          (packedIdx job (.var k) .one (.var u)))
        (v0Arith2 (.eq (.var v2) (packedIdx job (.var k1) .one (.var x)))
          (.eq (.var v2) (packedIdx job (.var k) .one (.var u)))
          (.eq (packedIdx job (.var k1) .one (.var x)) (packedIdx job (.var k) .one (.var u)))
          rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
      refine v0CutW (.and (.eq (.var k1) (.var k)) (.and (.eq .one .one) (.eq (.var x) (.var u))))
        (v0_packedIdx_inj job (.var k1) .one (.var x) (.var k) .one (.var u)) (by v0m) ?_
      refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
      exact v0WL (job.initAt_eq k1 x k u (by omega) (by omega)) (by v0m))
    (fun _ _ => v0ArithBot2 (.lt .zero (.var r1)) (.eq (.var r1) .zero) rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
    (v0ArithBot2 (.eq (.var r1) (.add job.sTerm .one)) (.eq (.var r1) .zero) rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
    (v0ArithBot2 (.eq (.var r1) (.add job.sTerm .one)) (.eq (.var r1) .zero) rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)

private def v0_multiRun_base_bwd (job : VLJobSpec) (P k u τ v2 z0 : Nat)
    (hInitTot : ∀ k, job.maxNumVar < k →
      V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
        [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))])
    (hStepTot : ∀ k u, job.maxNumVar < k → job.maxNumVar < u →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
        [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))])
    (hk : (packedSpec job).maxNumVar + 6 < k)
    (hu : (packedSpec job).maxNumVar + 6 < u)
    (hz0 : max k u < z0) (hτ : z0 < τ) (hv2 : τ < v2) :
    V0ExtProof [funcPathForm (packedSpec job) P,
      .lt (.var k) job.kTerm, .lt (.var u) job.vTerm, .eq (.var z0) .zero,
      .lt (.var τ) (packedT job), .lt (.var v2) (packedA job),
      .eq (.var τ) (.mul (.var k) (packedR job)),
      .eq (.var v2) (packedIdx job (.var k) .one (.var u)),
      job.initAt k u]
      [.mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P] := by
  have hm := packedSpec_maxNumVar_ge job
  let spec := packedSpec job
  refine v0Cut1 (.lt .zero (packedA job))
    (v0Arith1 (.lt (.var v2) (packedA job)) (.lt .zero (packedA job)) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0Cut1 (.le (.var τ) (packedT job))
    (v0Arith1 (.lt (.var τ) (packedT job)) (.le (.var τ) (packedT job)) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  let w0 := max (spec.maxNumVar + 1) (NumTerm.var τ).maxVar + 1
  have hAm : (packedA job).maxVar ≤ spec.maxNumVar := by
    dsimp only [spec, VLFuncGraphSpec.maxNumVar]
    exact Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  refine v0CutW (.bEx w0 (packedA job) (.mem (.add (.mul (.var τ) (packedA job)) (.var w0)) P))
    (v0_detPath_exists spec P (packedStep_tot job hInitTot hStepTot) (.var τ)) (by v0m) ?_
  refine v0BExElimBnd w0 (packedA job) _ (max v2 w0 + 1)
    (fun w1 => .mem (.add (.mul (.var τ) (packedA job)) (.var w1)) P)
    (fun w1 _ => ⟨rfl, fun ρ L _ => by
      have hA := evalSub_upd_fresh w0 (t := packedA job)
        (by dsimp only [w0]; omega) (.var w1) ρ L
      have hτw0 : τ ≠ w0 := by dsimp only [w0, NumTerm.maxVar]; omega
      show (updateEnv NumTerm.var w0 (.var w1) τ).evalLen ρ L *
          evalSub (updateEnv NumTerm.var w0 (.var w1)) ρ L (packedA job) +
          (updateEnv NumTerm.var w0 (.var w1) w0).evalLen ρ L =
        ρ τ * (packedA job).evalLen ρ L + ρ w1
      rw [hA, updateEnv_ne _ _ hτw0, updateEnv_same]; rfl⟩)
    fun w1 hw1 => ?_
  let q0 := max (NumTerm.var w1).maxVar (max (packedT job).maxVar job.vTerm.maxVar) + 1
  let u0 := q0 + 1
  refine v0CutW (.bEx q0 (packedT job) (.bEx u0 job.vTerm
      (.eq (.var w1) (.add (.mul (.var q0) job.vTerm) (.var u0)))))
    (v0_pair_decode (.var w1) (packedT job) job.vTerm) (by v0m) ?_
  refine v0BExElimBnd q0 (packedT job) _ (max w1 u0 + 1)
    (fun q1 => .bEx u0 job.vTerm (.eq (.var w1) (.add (.mul (.var q1) job.vTerm) (.var u0))))
    (fun q1 _ => ⟨fun ρ L _ => evalSub_upd_fresh q0 (t := job.vTerm)
        (by dsimp only [q0]; omega) (.var q1) ρ L,
      fun su ρ L _ => by
        have hV := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var q0 (.var q1)) u0 su)
          (updateEnv NumTerm.var u0 su) ρ L job.vTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [u0, q0]; omega),
                updateEnv_ne _ _ (by dsimp only [q0]; omega),
                updateEnv_ne _ _ (by dsimp only [u0, q0]; omega)]
        have hw1q0 : w1 ≠ q0 := by dsimp only [q0, NumTerm.maxVar]; omega
        have hw1u0 : w1 ≠ u0 := by dsimp only [u0, q0, NumTerm.maxVar]; omega
        have hq1u0 : q1 ≠ u0 := by omega
        show (updateEnv (updateEnv NumTerm.var q0 (.var q1)) u0 su w1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var q0 (.var q1)) u0 su q0).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var q0 (.var q1)) u0 su) ρ L job.vTerm +
              (updateEnv (updateEnv NumTerm.var q0 (.var q1)) u0 su u0).evalLen ρ L ↔
          (updateEnv NumTerm.var u0 su w1).evalLen ρ L =
            (updateEnv NumTerm.var u0 su q1).evalLen ρ L *
              evalSub (updateEnv NumTerm.var u0 su) ρ L job.vTerm +
              (updateEnv NumTerm.var u0 su u0).evalLen ρ L
        rw [hV, updateEnv_ne _ _ hw1u0, updateEnv_ne _ _ hw1q0,
            updateEnv_ne _ _ (by dsimp only [u0]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ hw1u0, updateEnv_ne _ _ hq1u0, updateEnv_same]⟩)
    (fun q1 hq1 => v0SwapL _ _ ?_)
  refine v0BExElimBnd u0 job.vTerm _ (max q1 (max w1 u0) + 1)
    (fun u1 => .eq (.var w1) (.add (.mul (.var q1) job.vTerm) (.var u1)))
    (fun u1 _ ρ L _ => by
      have hV := evalSub_upd_fresh u0 (t := job.vTerm) (by dsimp only [u0, q0]; omega) (.var u1) ρ L
      have hw1u0 : w1 ≠ u0 := by dsimp only [u0, q0, NumTerm.maxVar]; omega
      have hq1u0 : q1 ≠ u0 := by omega
      show (updateEnv NumTerm.var u0 (.var u1) w1).evalLen ρ L =
          (updateEnv NumTerm.var u0 (.var u1) q1).evalLen ρ L *
            evalSub (updateEnv NumTerm.var u0 (.var u1)) ρ L job.vTerm +
            (updateEnv NumTerm.var u0 (.var u1) u0).evalLen ρ L ↔
        ρ w1 = ρ q1 * job.vTerm.evalLen ρ L + ρ u1
      rw [hV, updateEnv_ne _ _ hw1u0, updateEnv_ne _ _ hq1u0, updateEnv_same]; rfl)
    fun u1 hu1 => ?_
  refine v0Cut1 (.eq (.add (.mul (.var τ) (packedA job)) (.var w1))
      (.add (.mul (.var τ) (packedA job)) (.add (.mul (.var q1) job.vTerm) (.var u1))))
    (v0Arith1 (.eq (.var w1) (.add (.mul (.var q1) job.vTerm) (.var u1)))
      (.eq (.add (.mul (.var τ) (packedA job)) (.var w1))
        (.add (.mul (.var τ) (packedA job)) (.add (.mul (.var q1) job.vTerm) (.var u1))))
      rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1]) ?_
  refine v0CutW (.mem (.add (.mul (.var τ) (packedA job))
      (.add (.mul (.var q1) job.vTerm) (.var u1))) P)
    (v0MemEq (.add (.mul (.var τ) (packedA job)) (.var w1))
      (.add (.mul (.var τ) (packedA job)) (.add (.mul (.var q1) job.vTerm) (.var u1))) P)
    (by v0m) ?_
  refine v0CutW (.eq (.var q1) (.var τ))
    (v0_packedClock_inv job P (.var τ) (.var q1) (.var u1)) (by v0m) ?_
  refine v0Cut1 (.eq (.var w1) (packedIdx job (.var k) (.var z0) (.var u1)))
    (v0Arith4 (.eq (.var w1) (.add (.mul (.var q1) job.vTerm) (.var u1)))
      (.eq (.var q1) (.var τ)) (.eq (.var τ) (.mul (.var k) (packedR job)))
      (.eq (.var z0) .zero) (.eq (.var w1) (packedIdx job (.var k) (.var z0) (.var u1)))
      rfl rfl rfl rfl rfl (fun ρ L h1 h2 h3 h4 => by
        dsimp only [satArithAtomP, packedIdx, packedQ, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4, Nat.add_zero])
      (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.lt (.var z0) (packedR job))
    (v0Arith1 (.eq (.var z0) .zero) (.lt (.var z0) (packedR job)) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 ⊢; omega) ?_
  have hBr : V0ExtProof [.eq (.var z0) .zero, .lt (.var u) job.vTerm, job.initAt k u,
      .eq (.var v2) (packedIdx job (.var k) .one (.var u))]
      [packedBranchesAt job k z0 u1 (.var v2)] := by
    dsimp only [packedBranchesAt]
    refine .orR₁ _ _ (.andR _ _ (v0W (.ax (.eq (.var z0) .zero)) (by v0m) (by v0m)) ?_)
    exact v0BExWit job.uVar job.vTerm (.var u) _
      (.and (job.initAt k u) (.eq (.var v2) (packedIdx job (.var k) .one (.var u))))
      ⟨sameArithShapeEnv_substVar (A := []) job.uVar u
          (job.init.substNum job.kVar (.var k)) NumTerm.var,
       fun ρ L _ => by
         have hp := job_props job
         have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
           (by have := job.sTerm_fresh; omega) (.var u) ρ L
         have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
           (by have := job.vTerm_fresh; omega) (.var u) ρ L
         have hv2u : v2 ≠ job.uVar := by omega
         have hku : k ≠ job.uVar := by omega
         show (updateEnv NumTerm.var job.uVar (.var u) v2).evalLen ρ L =
             ((updateEnv NumTerm.var job.uVar (.var u) k).evalLen ρ L *
               (evalSub (updateEnv NumTerm.var job.uVar (.var u)) ρ L job.sTerm + 1 + 1) + 1) *
               evalSub (updateEnv NumTerm.var job.uVar (.var u)) ρ L job.vTerm +
               (updateEnv NumTerm.var job.uVar (.var u) job.uVar).evalLen ρ L ↔
           ρ v2 = (ρ k * (job.sTerm.evalLen ρ L + 1 + 1) + 1) * job.vTerm.evalLen ρ L + ρ u
         rw [hS, hV, updateEnv_ne _ _ hv2u, updateEnv_ne _ _ hku, updateEnv_same]; rfl⟩
      (v0W (.ax (.lt (.var u) job.vTerm)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (job.initAt k u)) (by v0m) (by v0m))
        (v0W (.ax (.eq (.var v2) (packedIdx job (.var k) .one (.var u)))) (by v0m) (by v0m)))
  refine v0CutW (packedBranchesAt job k z0 u1 (.var v2)) hBr (by v0m) ?_
  refine v0CutW (spec.stepAt w1 v2)
    (v0_packedStep_intro job w1 v2 k z0 u1
      (by dsimp only [spec, w0] at hw1 ⊢; omega) (by omega)
      (by omega) (by omega) (by dsimp only [w0] at hw1; omega)) (by v0m) ?_
  exact v0WL (v0_funcPath_step_bwd spec P τ w1 v2
    (by dsimp only [spec]; omega)
    (by dsimp only [spec, w0] at hw1 ⊢; omega)
    (by dsimp only [spec]; omega)) (by v0m)

/-- Base-case equivalence `Y[k, 0, u] ↔ job.initAt k u` derived from `funcPathForm` and `yDefForm`. -/
def v0_multiRun_base_from_packed (job : VLJobSpec) (P Y k u : Nat)
    (hInitTot : ∀ k, job.maxNumVar < k →
      V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
        [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))])
    (hStepTot : ∀ k u, job.maxNumVar < k → job.maxNumVar < u →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
        [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))])
    (hk : (packedSpec job).maxNumVar + 6 < k)
    (hu : (packedSpec job).maxNumVar + 6 < u) :
    V0ExtProof [funcPathForm (packedSpec job) P, yDefForm job P Y,
      .lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
      [SigmaB0Form.iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y) (job.initAt k u)] := by
  refine v0LetTerm .zero (max k u) fun z0 hz0 => ?_
  refine v0LetTerm (.mul (.var k) (packedR job)) z0 fun τ hτ => ?_
  refine v0LetTerm (packedIdx job (.var k) .one (.var u)) τ fun v2 hv2 => ?_
  refine v0Cut1 (.lt (.var z0) (.add job.sTerm .one))
    (v0Arith1 (.eq (.var z0) .zero) (.lt (.var z0) (.add job.sTerm .one)) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0CutW (.lt .zero (packedR job))
    (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, packedR, NumTerm.evalLen]) (by v0m) ?_
  refine v0CutW (.lt (.add (.mul (.var k) (packedR job)) .zero) (packedT job))
    (v0_pair_lt (.var k) .zero job.kTerm (packedR job)) (by v0m) ?_
  refine v0Cut1 (.lt (.var τ) (packedT job))
    (v0Arith2 (.eq (.var τ) (.mul (.var k) (packedR job)))
      (.lt (.add (.mul (.var k) (packedR job)) .zero) (packedT job))
      (.lt (.var τ) (packedT job)) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  refine v0CutW (.lt .one (packedR job))
    (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, packedR, NumTerm.evalLen]) (by v0m) ?_
  refine v0CutW (.lt (packedIdx job (.var k) .one (.var u)) (packedA job))
    (v0_packedIdx_lt job (.var k) .one (.var u)) (by v0m) ?_
  refine v0Cut1 (.lt (.var v2) (packedA job))
    (v0Arith2 (.eq (.var v2) (packedIdx job (.var k) .one (.var u)))
      (.lt (packedIdx job (.var k) .one (.var u)) (packedA job))
      (.lt (.var v2) (packedA job)) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  have hY0 : V0ExtProof [.eq (.var z0) .zero]
      [SigmaB0Form.iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y)
        (.mem (job.cellIdx (.var k) (.var z0) (.var u)) Y)] :=
    v0IffR _ _
      (v0Cut1 (.eq (job.cellIdx (.var k) .zero (.var u)) (job.cellIdx (.var k) (.var z0) (.var u)))
        (v0Arith1 (.eq (.var z0) .zero)
          (.eq (job.cellIdx (.var k) .zero (.var u)) (job.cellIdx (.var k) (.var z0) (.var u)))
          rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0WL (v0MemEq (job.cellIdx (.var k) .zero (.var u))
          (job.cellIdx (.var k) (.var z0) (.var u)) Y) (by v0m)))
      (v0Cut1 (.eq (job.cellIdx (.var k) (.var z0) (.var u)) (job.cellIdx (.var k) .zero (.var u)))
        (v0Arith1 (.eq (.var z0) .zero)
          (.eq (job.cellIdx (.var k) (.var z0) (.var u)) (job.cellIdx (.var k) .zero (.var u)))
          rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0WL (v0MemEq (job.cellIdx (.var k) (.var z0) (.var u))
          (job.cellIdx (.var k) .zero (.var u)) Y) (by v0m)))
  let pStep : SigmaB0Form := .mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P
  have hTrEq : V0ExtProof [.eq (.var z0) .zero, .eq (.var τ) (.mul (.var k) (packedR job)),
      .eq (.var v2) (packedIdx job (.var k) .one (.var u))]
      [SigmaB0Form.iff (packedTraceEntry job P (.var k) (.var z0) (.var u)) pStep] :=
    v0IffR _ _
      (v0Cut1 (.eq (packedTraceIdx job (.var k) (.var z0) (.var u))
          (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)))
        (v0Arith3 (.eq (.var z0) .zero) (.eq (.var τ) (.mul (.var k) (packedR job)))
          (.eq (.var v2) (packedIdx job (.var k) .one (.var u)))
          (.eq (packedTraceIdx job (.var k) (.var z0) (.var u))
            (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)))
          rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedTraceIdx, packedIdx, packedQ, NumTerm.evalLen]
              at h1 h2 h3 ⊢
            rw [h1, h2, h3, Nat.zero_add])
        (v0WL (v0MemEq (packedTraceIdx job (.var k) (.var z0) (.var u))
          (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P) (by v0m)))
      (v0Cut1 (.eq (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2))
          (packedTraceIdx job (.var k) (.var z0) (.var u)))
        (v0Arith3 (.eq (.var z0) .zero) (.eq (.var τ) (.mul (.var k) (packedR job)))
          (.eq (.var v2) (packedIdx job (.var k) .one (.var u)))
          (.eq (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2))
            (packedTraceIdx job (.var k) (.var z0) (.var u)))
          rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedTraceIdx, packedIdx, packedQ, NumTerm.evalLen]
              at h1 h2 h3 ⊢
            rw [h1, h2, h3, Nat.zero_add])
        (v0WL (v0MemEq (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2))
          (packedTraceIdx job (.var k) (.var z0) (.var u)) P) (by v0m)))
  have hMain : V0ExtProof [funcPathForm (packedSpec job) P,
      .lt (.var k) job.kTerm, .lt (.var u) job.vTerm, .eq (.var z0) .zero,
      .lt (.var τ) (packedT job), .lt (.var v2) (packedA job),
      .eq (.var τ) (.mul (.var k) (packedR job)),
      .eq (.var v2) (packedIdx job (.var k) .one (.var u))]
      [SigmaB0Form.iff pStep (job.initAt k u)] :=
    v0IffR _ _
      (v0WL (v0_multiRun_base_fwd job P k u τ v2 hk hu (by omega) hv2) (by v0m))
      (v0WL (v0_multiRun_base_bwd job P k u τ v2 z0 hInitTot hStepTot hk hu hz0 hτ hv2) (by v0m))
  refine v0CutW (SigmaB0Form.iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y)
      (.mem (job.cellIdx (.var k) (.var z0) (.var u)) Y)) hY0 (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.var z0) (.var u)) Y)
      (packedTraceEntry job P (.var k) (.var z0) (.var u)))
    (v0_yDef_iff job P Y k z0 u hk (by omega) hu) (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (packedTraceEntry job P (.var k) (.var z0) (.var u)) pStep)
    hTrEq (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff pStep (job.initAt k u)) hMain (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y)
      (packedTraceEntry job P (.var k) (.var z0) (.var u)))
    (v0IffTrans (.mem (job.cellIdx (.var k) .zero (.var u)) Y)
      (.mem (job.cellIdx (.var k) (.var z0) (.var u)) Y)
      (packedTraceEntry job P (.var k) (.var z0) (.var u))) (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y) pStep)
    (v0IffTrans (.mem (job.cellIdx (.var k) .zero (.var u)) Y)
      (packedTraceEntry job P (.var k) (.var z0) (.var u)) pStep) (by v0m) ?_
  exact v0WL (v0IffTrans (.mem (job.cellIdx (.var k) .zero (.var u)) Y) pStep (job.initAt k u))
    (by v0m)

private theorem stepSubstKV_shape (job : VLJobSpec) (k u v : Nat)
    (_hk : job.maxNumVar < k) (hu : job.maxNumVar < u) (hv : job.maxNumVar < v) :
    SameArithShapeEnv [] (updateEnv NumTerm.var job.uVar (.var u)) NumTerm.var
      ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v))
      (job.stepAt k u v) := by
  have hp := job_props job
  let sK := job.step.substNum job.kVar (.var k)
  have hsubV := sameArithShapeEnv_substVar (A := []) job.vVar v sK
    (updateEnv NumTerm.var job.uVar (.var u))
  rw [updateEnv_ne _ _ (by omega)] at hsubV
  have hsubU := sameArithShapeEnv_substVar (A := []) job.uVar u sK
    (updateEnv NumTerm.var job.vVar (.var v))
  rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term (Ne.symm job.vars_distinct.2.2)] at hsubU
  have h3 := sameArithShapeEnv_substVar (A := []) job.vVar v (sK.substNum job.uVar (.var u))
    NumTerm.var
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsubV)
    (sameArithShapeEnv_trans hsubU h3)

private def v0_multiRun_step_fwd (job : VLJobSpec) (P Y k t v t1 τ v2 : Nat)
    (hk : (packedSpec job).maxNumVar + 6 < k)
    (ht : (packedSpec job).maxNumVar + 6 < t)
    (hv : (packedSpec job).maxNumVar + 6 < v)
    (ht1 : max k (max t v) < t1) (hτ : t1 < τ) (hv2 : τ < v2) :
    V0ExtProof [funcPathForm (packedSpec job) P, yDefForm job P Y,
      .lt (.var k) job.kTerm, .lt (.var t) job.sTerm, .lt (.var v) job.vTerm,
      .eq (.var t1) (.add (.var t) .one),
      .lt (.var τ) (packedT job), .lt (.var v2) (packedA job),
      .eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)),
      .eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v)),
      .mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P]
      [.bEx job.uVar job.vTerm
        (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
          ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v)))] := by
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_props job
  let spec := packedSpec job
  have hτM : spec.maxNumVar + 1 < τ := by dsimp only [spec]; omega
  have hv2M : spec.maxNumVar + 1 < v2 := by dsimp only [spec]; omega
  let rhsStep := SigmaB0Form.bEx spec.uVar spec.aTerm
    (.and (.mem (.add (.mul (.var τ) spec.aTerm) (.var spec.uVar)) P)
      (spec.step.substNum spec.vVar (.var v2)))
  refine v0Cut1 rhsStep
    (v0IffMP (.mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P) rhsStep
      (v0WL (v0_funcPath_step spec P τ v2 hτM hv2M) (by v0m))
      (v0W (.ax (.mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P))
        (by v0m) (by v0m))) ?_
  refine v0BExElimBnd spec.uVar spec.aTerm _ (v2 + 1)
    (fun w1 => .and (.mem (.add (.mul (.var τ) spec.aTerm) (.var w1)) P) (spec.stepAt w1 v2))
    (fun w1 hw1 => ⟨⟨rfl, fun ρ L _ => by
      have hA := evalSub_upd_fresh spec.uVar (t := spec.aTerm)
        (by have := spec.aTerm_fresh; omega) (.var w1) ρ L
      have hτu : τ ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hτM; omega
      show (updateEnv NumTerm.var spec.uVar (.var w1) τ).evalLen ρ L *
          evalSub (updateEnv NumTerm.var spec.uVar (.var w1)) ρ L spec.aTerm +
          (updateEnv NumTerm.var spec.uVar (.var w1) spec.uVar).evalLen ρ L =
        ρ τ * spec.aTerm.evalLen ρ L + ρ w1
      rw [hA, updateEnv_ne _ _ hτu, updateEnv_same]; rfl⟩,
     by
       have h2 := sameArithShapeEnv_substVar (A := []) spec.vVar v2 spec.step
         (updateEnv NumTerm.var spec.uVar (.var w1))
       have hv2u : v2 ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hv2M; omega
       rw [updateEnv_ne _ _ hv2u] at h2
       exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2)
         (spec.stepAt_shape w1 v2 (by dsimp only [spec]; omega) (by dsimp only [spec]; omega))⟩)
    fun w1 hw1 => ?_
  refine v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ ?_))
  refine v0_packedStep_elim job w1 v2 w1 (by omega) (by omega) (by omega)
    fun k1 r1 u1 hk1 hr1 hu1 => ?_
  let q1 := packedQ job (.var k1) (.var r1)
  refine v0CutW (.lt q1 (packedT job))
    (v0_pair_lt (.var k1) (.var r1) job.kTerm (packedR job)) (by v0m) ?_
  refine v0Cut1 (.eq (.add (.mul (.var τ) (packedA job)) (.var w1))
      (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1))))
    (v0Arith1 (.eq (.var w1) (packedIdx job (.var k1) (.var r1) (.var u1)))
      (.eq (.add (.mul (.var τ) (packedA job)) (.var w1))
        (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1))))
      rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, packedIdx, q1, NumTerm.evalLen] at h1 ⊢; rw [h1]) ?_
  refine v0CutW (.mem (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1))) P)
    (v0MemEq (.add (.mul (.var τ) (packedA job)) (.var w1))
      (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1))) P) (by v0m) ?_
  refine v0CutW (.eq q1 (.var τ))
    (v0_packedClock_inv job P (.var τ) q1 (.var u1)) (by v0m) ?_
  refine v0Cut1 (.eq q1 (packedQ job (.var k) (.add (.var t) .one)))
    (v0Arith2 (.eq q1 (.var τ)) (.eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)))
      (.eq q1 (packedQ job (.var k) (.add (.var t) .one)))
      rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.lt (.add (.var t) .one) (packedR job))
    (v0Arith1 (.lt (.var t) job.sTerm) (.lt (.add (.var t) .one) (packedR job))
      rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0CutW (.and (.eq (.var k1) (.var k)) (.eq (.var r1) (.add (.var t) .one)))
    (v0_pair_inj (.var k1) (.var r1) (.var k) (.add (.var t) .one) (packedR job)) (by v0m) ?_
  refine v0AndL _ _ ?_
  -- Derive `Y[k, t, u1]` from `P(τ, w1)` and `v0_yDef_iff`.
  refine v0Cut1 (.eq (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1)))
      (packedTraceIdx job (.var k) (.var t) (.var u1)))
    (v0Arith2 (.eq q1 (packedQ job (.var k) (.add (.var t) .one)))
      (.eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)))
      (.eq (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1)))
        (packedTraceIdx job (.var k) (.var t) (.var u1)))
      rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, packedTraceIdx, q1, NumTerm.evalLen] at h1 h2 ⊢
        rw [h1, h2]) ?_
  refine v0CutW (packedTraceEntry job P (.var k) (.var t) (.var u1))
    (v0MemEq (.add (.mul (.var τ) (packedA job)) (.add (.mul q1 job.vTerm) (.var u1)))
      (packedTraceIdx job (.var k) (.var t) (.var u1)) P) (by v0m) ?_
  refine v0Cut1 (.lt (.var t) (.add job.sTerm .one))
    (v0Arith1 (.lt (.var t) job.sTerm) (.lt (.var t) (.add job.sTerm .one)) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0Cut1 (.mem (job.cellIdx (.var k) (.var t) (.var u1)) Y)
    (v0IffMPR (.mem (job.cellIdx (.var k) (.var t) (.var u1)) Y)
      (packedTraceEntry job P (.var k) (.var t) (.var u1))
      (v0WL (v0_yDef_iff job P Y k t u1 hk ht (by omega)) (by v0m))
      (v0W (.ax (packedTraceEntry job P (.var k) (.var t) (.var u1))) (by v0m) (by v0m))) ?_
  -- Eliminate `packedBranchesAt job k1 r1 u1 (.var v2)`.
  refine v0WL (Γ := packedBranchesAt job k1 r1 u1 (.var v2) :: [
      .eq (.var k1) (.var k), .eq (.var r1) (.add (.var t) .one),
      .eq (.var t1) (.add (.var t) .one), .lt (.var t) job.sTerm,
      .lt (.var u1) job.vTerm, .lt (.var v) job.vTerm,
      .mem (job.cellIdx (.var k) (.var t) (.var u1)) Y,
      .eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v))]) ?_ (by v0m; v0step6)
  exact v0_packedBranches_elim job k1 r1 u1 v2 u1 (by omega) (by omega) (by omega) (by omega)
    (fun _ _ => v0ArithBot2 (.eq (.var r1) .zero) (.eq (.var r1) (.add (.var t) .one))
      rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
    (fun v' hv' => by
      refine v0Cut1 (.lt (.add (.var r1) .one) (packedR job))
        (v0Arith1 (.lt (.var r1) (.add job.sTerm .one)) (.lt (.add (.var r1) .one) (packedR job))
          rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 ⊢; omega) ?_
      refine v0Cut1 (.lt (.add (.var t1) .one) (packedR job))
        (v0Arith2 (.eq (.var t1) (.add (.var t) .one)) (.lt (.var t) job.sTerm)
          (.lt (.add (.var t1) .one) (packedR job)) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      refine v0Cut1 (.eq (packedIdx job (.var k1) (.add (.var r1) .one) (.var v'))
          (packedIdx job (.var k) (.add (.var t1) .one) (.var v)))
        (v0Arith2 (.eq (.var v2) (packedIdx job (.var k1) (.add (.var r1) .one) (.var v')))
          (.eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v)))
          (.eq (packedIdx job (.var k1) (.add (.var r1) .one) (.var v'))
            (packedIdx job (.var k) (.add (.var t1) .one) (.var v)))
          rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
      refine v0CutW (.and (.eq (.var k1) (.var k))
          (.and (.eq (.add (.var r1) .one) (.add (.var t1) .one)) (.eq (.var v') (.var v))))
        (v0_packedIdx_inj job (.var k1) (.add (.var r1) .one) (.var v')
          (.var k) (.add (.var t1) .one) (.var v)) (by v0m) ?_
      refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
      refine v0CutW (.eq (.var u1) (.var u1))
        (v0ArithTrue (.eq (.var u1) (.var u1)) rfl fun _ _ => by simp [satArithAtom]) (by v0m) ?_
      refine v0CutW (job.stepAt k u1 v)
        (job.stepAt_eq k1 u1 v' k u1 v (by omega) (by omega) (by omega) (by omega)) (by v0m) ?_
      exact v0BExWit job.uVar job.vTerm (.var u1)
        (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
          ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v)))
        (.and (.mem (job.cellIdx (.var k) (.var t) (.var u1)) Y) (job.stepAt k u1 v))
        ⟨⟨rfl, fun ρ L _ => by
          have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
            (by have := job.sTerm_fresh; omega) (.var u1) ρ L
          have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
            (by have := job.vTerm_fresh; omega) (.var u1) ρ L
          show ((updateEnv NumTerm.var job.uVar (.var u1) k).evalLen ρ L *
                (evalSub (updateEnv NumTerm.var job.uVar (.var u1)) ρ L job.sTerm + 1) +
                (updateEnv NumTerm.var job.uVar (.var u1) t).evalLen ρ L) *
              evalSub (updateEnv NumTerm.var job.uVar (.var u1)) ρ L job.vTerm +
              (updateEnv NumTerm.var job.uVar (.var u1) job.uVar).evalLen ρ L =
            (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ t) * job.vTerm.evalLen ρ L + ρ u1
          rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_same]; rfl⟩,
         stepSubstKV_shape job k u1 v (by omega) (by omega) (by omega)⟩
        (v0W (.ax (.lt (.var u1) job.vTerm)) (by v0m) (by v0m))
        (.andR _ _
          (v0W (.ax (.mem (job.cellIdx (.var k) (.var t) (.var u1)) Y)) (by v0m) (by v0m))
          (v0W (.ax (job.stepAt k u1 v)) (by v0m) (by v0m))))
    (v0ArithBot3 (.eq (.var r1) (.add job.sTerm .one))
      (.eq (.var r1) (.add (.var t) .one)) (.lt (.var t) job.sTerm) rfl rfl rfl
      fun ρ L h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)
    (v0ArithBot3 (.eq (.var r1) (.add job.sTerm .one))
      (.eq (.var r1) (.add (.var t) .one)) (.lt (.var t) job.sTerm) rfl rfl rfl
      fun ρ L h1 h2 h3 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3; omega)

private def v0_multiRun_step_bwd (job : VLJobSpec) (P Y k t v t1 τ v2 : Nat)
    (hk : (packedSpec job).maxNumVar + 6 < k)
    (ht : (packedSpec job).maxNumVar + 6 < t)
    (hv : (packedSpec job).maxNumVar + 6 < v)
    (ht1 : max k (max t v) < t1) (hτ : t1 < τ) (hv2 : τ < v2) :
    V0ExtProof [.bEx job.uVar job.vTerm
        (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
          ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v))),
      funcPathForm (packedSpec job) P, yDefForm job P Y,
      .lt (.var k) job.kTerm, .lt (.var t) job.sTerm, .lt (.var v) job.vTerm,
      .eq (.var t1) (.add (.var t) .one),
      .lt (.var τ) (packedT job), .lt (.var v2) (packedA job),
      .eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)),
      .eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v))]
      [.mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P] := by
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_props job
  let spec := packedSpec job
  refine v0BExElimBnd job.uVar job.vTerm _ (v2 + 1)
    (fun u1 => .and (.mem (job.cellIdx (.var k) (.var t) (.var u1)) Y) (job.stepAt k u1 v))
    (fun u1 hu1 => ⟨⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
        (by have := job.sTerm_fresh; omega) (.var u1) ρ L
      have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
        (by have := job.vTerm_fresh; omega) (.var u1) ρ L
      show ((updateEnv NumTerm.var job.uVar (.var u1) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var job.uVar (.var u1)) ρ L job.sTerm + 1) +
            (updateEnv NumTerm.var job.uVar (.var u1) t).evalLen ρ L) *
          evalSub (updateEnv NumTerm.var job.uVar (.var u1)) ρ L job.vTerm +
          (updateEnv NumTerm.var job.uVar (.var u1) job.uVar).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ t) * job.vTerm.evalLen ρ L + ρ u1
      rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
          updateEnv_same]; rfl⟩,
     stepSubstKV_shape job k u1 v (by omega) (by omega) (by omega)⟩)
    fun u1 hu1 => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0LetTerm (packedIdx job (.var k) (.var t1) (.var u1)) u1 fun w1 hw1 => ?_
  refine v0Cut1 (.lt (.var t) (.add job.sTerm .one))
    (v0Arith1 (.lt (.var t) job.sTerm) (.lt (.var t) (.add job.sTerm .one)) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0Cut1 (packedTraceEntry job P (.var k) (.var t) (.var u1))
    (v0IffMP (.mem (job.cellIdx (.var k) (.var t) (.var u1)) Y)
      (packedTraceEntry job P (.var k) (.var t) (.var u1))
      (v0WL (v0_yDef_iff job P Y k t u1 hk ht (by omega)) (by v0m))
      (v0W (.ax (.mem (job.cellIdx (.var k) (.var t) (.var u1)) Y)) (by v0m) (by v0m))) ?_
  refine v0Cut1 (.eq (packedTraceIdx job (.var k) (.var t) (.var u1))
      (.add (.mul (.var τ) (packedA job)) (.var w1)))
    (v0Arith3 (.eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)))
      (.eq (.var t1) (.add (.var t) .one))
      (.eq (.var w1) (packedIdx job (.var k) (.var t1) (.var u1)))
      (.eq (packedTraceIdx job (.var k) (.var t) (.var u1))
        (.add (.mul (.var τ) (packedA job)) (.var w1)))
      rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, packedTraceIdx, packedIdx, packedQ, NumTerm.evalLen]
          at h1 h2 h3 ⊢
        rw [h1, h3, h2]) ?_
  refine v0CutW (.mem (.add (.mul (.var τ) (packedA job)) (.var w1)) P)
    (v0MemEq (packedTraceIdx job (.var k) (.var t) (.var u1))
      (.add (.mul (.var τ) (packedA job)) (.var w1)) P) (by v0m) ?_
  refine v0Cut1 (.lt .zero (.var t1))
    (v0Arith1 (.eq (.var t1) (.add (.var t) .one)) (.lt .zero (.var t1)) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0Cut1 (.lt (.var t1) (.add job.sTerm .one))
    (v0Arith2 (.eq (.var t1) (.add (.var t) .one)) (.lt (.var t) job.sTerm)
      (.lt (.var t1) (.add job.sTerm .one)) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.lt (.var t1) (packedR job))
    (v0Arith1 (.lt (.var t1) (.add job.sTerm .one)) (.lt (.var t1) (packedR job))
      rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0CutW (.lt (packedIdx job (.var k) (.var t1) (.var u1)) (packedA job))
    (v0_packedIdx_lt job (.var k) (.var t1) (.var u1)) (by v0m) ?_
  refine v0Cut1 (.lt (.var w1) (packedA job))
    (v0Arith2 (.eq (.var w1) (packedIdx job (.var k) (.var t1) (.var u1)))
      (.lt (packedIdx job (.var k) (.var t1) (.var u1)) (packedA job))
      (.lt (.var w1) (packedA job)) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  have hBr : V0ExtProof [.lt .zero (.var t1), .lt (.var t1) (.add job.sTerm .one),
      .lt (.var v) job.vTerm, job.stepAt k u1 v,
      .eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v))]
      [packedBranchesAt job k t1 u1 (.var v2)] := by
    dsimp only [packedBranchesAt]
    refine .orR₂ _ _ (.orR₁ _ _ (.andR _ _
      (.andR _ _ (v0W (.ax (.lt .zero (.var t1))) (by v0m) (by v0m))
        (v0W (.ax (.lt (.var t1) (.add job.sTerm .one))) (by v0m) (by v0m))) ?_))
    exact v0BExWit job.vVar job.vTerm (.var v) _
      (.and (job.stepAt k u1 v)
        (.eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v))))
      ⟨sameArithShapeEnv_substVar (A := []) job.vVar v
          ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u1)) NumTerm.var,
       fun ρ L _ => by
         have hS := evalSub_upd_fresh job.vVar (t := job.sTerm)
           (by have := job.sTerm_fresh; omega) (.var v) ρ L
         have hV := evalSub_upd_fresh job.vVar (t := job.vTerm)
           (by have := job.vTerm_fresh; omega) (.var v) ρ L
         show (updateEnv NumTerm.var job.vVar (.var v) v2).evalLen ρ L =
             ((updateEnv NumTerm.var job.vVar (.var v) k).evalLen ρ L *
               (evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.sTerm + 1 + 1) +
               ((updateEnv NumTerm.var job.vVar (.var v) t1).evalLen ρ L + 1)) *
               evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.vTerm +
               (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen ρ L ↔
           ρ v2 = (ρ k * (job.sTerm.evalLen ρ L + 1 + 1) + (ρ t1 + 1)) *
             job.vTerm.evalLen ρ L + ρ v
         rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
             updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩
      (v0W (.ax (.lt (.var v) job.vTerm)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (job.stepAt k u1 v)) (by v0m) (by v0m))
        (v0W (.ax (.eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v))))
          (by v0m) (by v0m)))
  refine v0CutW (packedBranchesAt job k t1 u1 (.var v2)) hBr (by v0m) ?_
  refine v0CutW (spec.stepAt w1 v2)
    (v0_packedStep_intro job w1 v2 k t1 u1
      (by omega) (by omega) (by omega) (by omega) (by omega)) (by v0m) ?_
  exact v0WL (v0_funcPath_step_bwd spec P τ w1 v2
    (by dsimp only [spec]; omega) (by dsimp only [spec]; omega) (by dsimp only [spec]; omega))
    (by v0m)

/-- Step-case equivalence `Y[k, t + 1, v] ↔ ∃ u < V, Y[k, t, u] ∧ step(k, u, v)` derived from
`funcPathForm` and `yDefForm`. -/
def v0_multiRun_step_from_packed (job : VLJobSpec) (P Y k t v : Nat)
    (hk : (packedSpec job).maxNumVar + 6 < k)
    (ht : (packedSpec job).maxNumVar + 6 < t)
    (hv : (packedSpec job).maxNumVar + 6 < v) :
    V0ExtProof [funcPathForm (packedSpec job) P, yDefForm job P Y,
      .lt (.var k) job.kTerm, .lt (.var t) job.sTerm, .lt (.var v) job.vTerm]
      [SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y)
        (.bEx job.uVar job.vTerm
          (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
            ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v))))] := by
  refine v0LetTerm (.add (.var t) .one) (max k (max t v)) fun t1 ht1 => ?_
  refine v0LetTerm (packedQ job (.var k) (.add (.var t) .one)) t1 fun τ hτ => ?_
  refine v0LetTerm (packedIdx job (.var k) (.add (.var t1) .one) (.var v)) τ fun v2 hv2 => ?_
  refine v0Cut1 (.lt (.var t1) (.add job.sTerm .one))
    (v0Arith2 (.eq (.var t1) (.add (.var t) .one)) (.lt (.var t) job.sTerm)
      (.lt (.var t1) (.add job.sTerm .one)) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.lt (.add (.var t) .one) (packedR job))
    (v0Arith1 (.lt (.var t) job.sTerm) (.lt (.add (.var t) .one) (packedR job))
      rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0CutW (.lt (packedQ job (.var k) (.add (.var t) .one)) (packedT job))
    (v0_pair_lt (.var k) (.add (.var t) .one) job.kTerm (packedR job)) (by v0m) ?_
  refine v0Cut1 (.lt (.var τ) (packedT job))
    (v0Arith2 (.eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)))
      (.lt (packedQ job (.var k) (.add (.var t) .one)) (packedT job))
      (.lt (.var τ) (packedT job)) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  refine v0Cut1 (.lt (.add (.var t1) .one) (packedR job))
    (v0Arith1 (.lt (.var t1) (.add job.sTerm .one)) (.lt (.add (.var t1) .one) (packedR job))
      rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, packedR, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0CutW (.lt (packedIdx job (.var k) (.add (.var t1) .one) (.var v)) (packedA job))
    (v0_packedIdx_lt job (.var k) (.add (.var t1) .one) (.var v)) (by v0m) ?_
  refine v0Cut1 (.lt (.var v2) (packedA job))
    (v0Arith2 (.eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v)))
      (.lt (packedIdx job (.var k) (.add (.var t1) .one) (.var v)) (packedA job))
      (.lt (.var v2) (packedA job)) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP] at h1 h2 ⊢; omega) ?_
  have hYt1 : V0ExtProof [.eq (.var t1) (.add (.var t) .one)]
      [SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y)
        (.mem (job.cellIdx (.var k) (.var t1) (.var v)) Y)] :=
    v0IffR _ _
      (v0Cut1 (.eq (job.cellIdx (.var k) (.add (.var t) .one) (.var v))
          (job.cellIdx (.var k) (.var t1) (.var v)))
        (v0Arith1 (.eq (.var t1) (.add (.var t) .one))
          (.eq (job.cellIdx (.var k) (.add (.var t) .one) (.var v))
            (job.cellIdx (.var k) (.var t1) (.var v)))
          rfl rfl fun ρ L h1 => by
            dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0WL (v0MemEq (job.cellIdx (.var k) (.add (.var t) .one) (.var v))
          (job.cellIdx (.var k) (.var t1) (.var v)) Y) (by v0m)))
      (v0Cut1 (.eq (job.cellIdx (.var k) (.var t1) (.var v))
          (job.cellIdx (.var k) (.add (.var t) .one) (.var v)))
        (v0Arith1 (.eq (.var t1) (.add (.var t) .one))
          (.eq (job.cellIdx (.var k) (.var t1) (.var v))
            (job.cellIdx (.var k) (.add (.var t) .one) (.var v)))
          rfl rfl fun ρ L h1 => by
            dsimp only [satArithAtomP, VLJobSpec.cellIdx, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0WL (v0MemEq (job.cellIdx (.var k) (.var t1) (.var v))
          (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y) (by v0m)))
  let pStep : SigmaB0Form := .mem (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P
  have hTrEq : V0ExtProof [.eq (.var t1) (.add (.var t) .one),
      .eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)),
      .eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v))]
      [SigmaB0Form.iff (packedTraceEntry job P (.var k) (.var t1) (.var v)) pStep] :=
    v0IffR _ _
      (v0Cut1 (.eq (packedTraceIdx job (.var k) (.var t1) (.var v))
          (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)))
        (v0Arith3 (.eq (.var t1) (.add (.var t) .one))
          (.eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)))
          (.eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v)))
          (.eq (packedTraceIdx job (.var k) (.var t1) (.var v))
            (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)))
          rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedTraceIdx, packedIdx, packedQ, NumTerm.evalLen]
              at h1 h2 h3 ⊢
            have hqeq : ρ k * (packedR job).evalLen ρ L + (ρ t1 + 1) = ρ τ + 1 := by omega
            rw [h3, hqeq])
        (v0WL (v0MemEq (packedTraceIdx job (.var k) (.var t1) (.var v))
          (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2)) P) (by v0m)))
      (v0Cut1 (.eq (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2))
          (packedTraceIdx job (.var k) (.var t1) (.var v)))
        (v0Arith3 (.eq (.var t1) (.add (.var t) .one))
          (.eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)))
          (.eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v)))
          (.eq (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2))
            (packedTraceIdx job (.var k) (.var t1) (.var v)))
          rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
            dsimp only [satArithAtomP, packedTraceIdx, packedIdx, packedQ, NumTerm.evalLen]
              at h1 h2 h3 ⊢
            have hqeq : ρ k * (packedR job).evalLen ρ L + (ρ t1 + 1) = ρ τ + 1 := by omega
            rw [h3, hqeq])
        (v0WL (v0MemEq (.add (.mul (.add (.var τ) .one) (packedA job)) (.var v2))
          (packedTraceIdx job (.var k) (.var t1) (.var v)) P) (by v0m)))
  let rhsEx : SigmaB0Form := .bEx job.uVar job.vTerm
    (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
      ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v)))
  have hMain : V0ExtProof [funcPathForm (packedSpec job) P, yDefForm job P Y,
      .lt (.var k) job.kTerm, .lt (.var t) job.sTerm, .lt (.var v) job.vTerm,
      .eq (.var t1) (.add (.var t) .one),
      .lt (.var τ) (packedT job), .lt (.var v2) (packedA job),
      .eq (.var τ) (packedQ job (.var k) (.add (.var t) .one)),
      .eq (.var v2) (packedIdx job (.var k) (.add (.var t1) .one) (.var v))]
      [SigmaB0Form.iff pStep rhsEx] :=
    v0IffR _ _
      (v0WL (v0_multiRun_step_fwd job P Y k t v t1 τ v2 hk ht hv ht1 hτ hv2) (by v0m))
      (v0WL (v0_multiRun_step_bwd job P Y k t v t1 τ v2 hk ht hv ht1 hτ hv2) (by v0m))
  refine v0CutW (SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y)
      (.mem (job.cellIdx (.var k) (.var t1) (.var v)) Y)) hYt1 (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.var t1) (.var v)) Y)
      (packedTraceEntry job P (.var k) (.var t1) (.var v)))
    (v0_yDef_iff job P Y k t1 v hk (by omega) hv) (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (packedTraceEntry job P (.var k) (.var t1) (.var v)) pStep)
    hTrEq (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff pStep rhsEx) hMain (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y)
      (packedTraceEntry job P (.var k) (.var t1) (.var v)))
    (v0IffTrans (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y)
      (.mem (job.cellIdx (.var k) (.var t1) (.var v)) Y)
      (packedTraceEntry job P (.var k) (.var t1) (.var v))) (by v0m) ?_
  refine v0CutW (SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y) pStep)
    (v0IffTrans (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y)
      (packedTraceEntry job P (.var k) (.var t1) (.var v)) pStep) (by v0m) ?_
  exact v0WL (v0IffTrans (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y) pStep rhsEx)
    (by v0m)

end PNP.VLVNLSecondOrder
