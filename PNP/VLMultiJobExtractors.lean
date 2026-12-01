/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLMultiJobEngine

/-!
# `VL` Multi-Job Executor `vl_multi_run` & `V⁰` Trace Extractors

This module completes the multi-job deterministic execution interface inside Cook–Nguyen's `VL`
(`VLProof = CookNguyenProof .vl`) atop `PNP.VLMultiJobEngine`:

1. **Multi-Job `PATH` Executor (`vl_multi_run`):**
   Assembles `v0_multiRun_base_from_packed` and `v0_multiRun_step_from_packed` into
   `multiRunForm job Y` via `vl_det_func_path` and `Σ^B_0`-comprehension.
2. **Per-Job Trace Extractors (`v0_multiRun_base`, `v0_multiRun_step`, `v0_multiRun_step_bwd`):**
   `V⁰` sequent combinators instantiating `multiRunForm job Y` at fresh job/time/state variables.
3. **Existence & Uniqueness (`v0_multiRun_exists`, `v0_multiRun_unique`):**
   `Σ^B_0`-induction combinators proving that every job `k < K` visits a unique state `u < V` at
   every step `t ≤ S`.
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

/-! ## Section 1: `v0_multiRun_from_packed` & `vl_multi_run` -/

private theorem job_max_bounds (job : VLJobSpec) :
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

private theorem stepSubstK_t1_shape (job : VLJobSpec) (k t : Nat) (sv su : NumTerm)
    (hk : job.maxNumVar + 1 < k) :
    let t1 := job.maxNumVar + 1
    SameArithShapeEnv []
      (updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) job.vVar sv) job.uVar su)
      (updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar su)
      (job.step.substNum job.kVar (.var k))
      (job.step.substNum job.kVar (.var k)) := by
  have hp := job_max_bounds job
  let t1 := job.maxNumVar + 1
  let eL := updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) job.vVar sv) job.uVar su
  let eR := updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar su
  have hsubL := sameArithShapeEnv_substVar (A := []) job.kVar k job.step eL
  have hkL : eL k = .var k := by
    dsimp only [eL]
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
        updateEnv_ne _ _ (by dsimp only [t1]; omega)]
  rw [hkL] at hsubL
  have hsubR := sameArithShapeEnv_substVar (A := []) job.kVar k job.step eR
  have hkR : eR k = .var k := by
    dsimp only [eR]
    rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
  rw [hkR] at hsubR
  have hmid : SameArithShapeEnv [] (updateEnv eL job.kVar (.var k)) (updateEnv eR job.kVar (.var k))
      job.step job.step :=
    sameArithShapeEnv_self [] job.step _ _ fun y hy ρ L _ => by
      dsimp only [eL, eR]
      rcases Decidable.em (y = job.kVar) with rfl | hyk
      · simp [updateEnv]
      · rcases Decidable.em (y = job.uVar) with rfl | hyu
        · simp [updateEnv, hyk]
        · rcases Decidable.em (y = job.vVar) with rfl | hyv
          · simp [updateEnv, hyk, hyu]
          · have hyt1 : y ≠ t1 := by dsimp only [t1]; omega
            simp [updateEnv, hyk, hyu, hyv, hyt1]
  exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsubL)
    (sameArithShapeEnv_trans hmid hsubR)

private def multiRunAtK (job : VLJobSpec) (Y k : Nat) : SigmaB0Form :=
  let t1 := job.maxNumVar + 1
  .and
    (.bAll job.uVar job.vTerm
      (.iff (.mem (job.cellIdx (.var k) .zero (.var job.uVar)) Y)
        (job.init.substNum job.kVar (.var k))))
    (.bAll t1 job.sTerm
      (.bAll job.vVar job.vTerm
        (.iff (.mem (job.cellIdx (.var k) (.add (.var t1) .one) (.var job.vVar)) Y)
          (.bEx job.uVar job.vTerm
            (.and (.mem (job.cellIdx (.var k) (.var t1) (.var job.uVar)) Y)
              (job.step.substNum job.kVar (.var k)))))))

private theorem multiRunAtK_shape (job : VLJobSpec) (Y k : Nat)
    (hk : job.maxNumVar + 1 < k) :
    let t1 := job.maxNumVar + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var job.kVar (.var k)) NumTerm.var
      (.and
        (.bAll job.uVar job.vTerm
          (.iff (.mem (job.cellIdx (.var job.kVar) .zero (.var job.uVar)) Y) job.init))
        (.bAll t1 job.sTerm
          (.bAll job.vVar job.vTerm
            (.iff (.mem (job.cellIdx (.var job.kVar) (.add (.var t1) .one) (.var job.vVar)) Y)
              (.bEx job.uVar job.vTerm
                (.and (.mem (job.cellIdx (.var job.kVar) (.var t1) (.var job.uVar)) Y)
                  job.step))))))
      (multiRunAtK job Y k) := by
  have hp := job_max_bounds job
  have hvF := job.vTerm_fresh; have hsF := job.sTerm_fresh
  let t1 := job.maxNumVar + 1
  refine ⟨?_, ?_⟩
  · refine ⟨fun ρ L _ => evalSub_upd_fresh job.kVar (t := job.vTerm)
        (Nat.lt_min.mp hvF).1 (.var k) ρ L, fun su => ?_⟩
    refine sameArithShapeEnv_iff ⟨rfl, fun ρ L _ => ?_⟩ ?_
    · let eL := updateEnv (updateEnv NumTerm.var job.kVar (.var k)) job.uVar su
      let eR := updateEnv NumTerm.var job.uVar su
      have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
        dsimp only [eL, eR]
        have := Nat.lt_min.mp hsF; have := Nat.lt_min.mp this.2
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
        dsimp only [eL, eR]
        have := Nat.lt_min.mp hvF; have := Nat.lt_min.mp this.2
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      show ((eL job.kVar).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + 0) *
          evalSub eL ρ L job.vTerm + (eL job.uVar).evalLen ρ L =
        ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + 0) *
          evalSub eR ρ L job.vTerm + (eR job.uVar).evalLen ρ L
      dsimp only [eL, eR] at hS hV ⊢
      rw [hS, hV, updateEnv_ne _ _ job.vars_distinct.1, updateEnv_same, updateEnv_same,
          updateEnv_ne _ _ (by omega), updateEnv_same]
    · have hsub := sameArithShapeEnv_substVar (A := []) job.kVar k job.init
        (updateEnv NumTerm.var job.uVar su)
      rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term (Ne.symm job.vars_distinct.1)] at hsub
      exact hsub
  · refine ⟨fun ρ L _ => evalSub_upd_fresh job.kVar (t := job.sTerm)
        (Nat.lt_min.mp hsF).1 (.var k) ρ L, fun st => ⟨fun ρ L _ => ?_, fun sv => ?_⟩⟩
    · exact evalSub_congr_maxVar
        (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) t1 st)
        (updateEnv NumTerm.var t1 st) ρ L job.vTerm fun y hy => by
        have := Nat.lt_min.mp hvF
        rw [updateEnv_ne _ _ (by dsimp only [t1]; omega),
            updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by dsimp only [t1]; omega)]
    · refine sameArithShapeEnv_iff ⟨rfl, fun ρ L _ => ?_⟩ ⟨fun ρ L _ => ?_, fun su => ⟨⟨rfl, fun ρ L _ => ?_⟩, ?_⟩⟩
      · let eL := updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) t1 st) job.vVar sv
        let eR := updateEnv (updateEnv NumTerm.var t1 st) job.vVar sv
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]
          have := Nat.lt_min.mp hsF; have := Nat.lt_min.mp this.2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]
          have := Nat.lt_min.mp hvF; have := Nat.lt_min.mp this.2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega)]
        show ((eL job.kVar).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) +
              ((eL t1).evalLen ρ L + 1)) * evalSub eL ρ L job.vTerm + (eL job.vVar).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) +
              ((eR t1).evalLen ρ L + 1)) * evalSub eR ρ L job.vTerm + (eR job.vVar).evalLen ρ L
        dsimp only [eL, eR] at hS hV ⊢
        rw [hS, hV, updateEnv_ne _ _ job.vars_distinct.2.1,
            updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
            updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same, updateEnv_same]
      · exact evalSub_congr_maxVar
          (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k)) t1 st) job.vVar sv)
          (updateEnv (updateEnv NumTerm.var t1 st) job.vVar sv) ρ L job.vTerm fun y hy => by
          have := Nat.lt_min.mp hvF; have := Nat.lt_min.mp this.2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega)]
      · let eL := updateEnv (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k))
          t1 st) job.vVar sv) job.uVar su
        let eR := updateEnv (updateEnv (updateEnv NumTerm.var t1 st) job.vVar sv) job.uVar su
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]
          have := Nat.lt_min.mp hsF; have := Nat.lt_min.mp this.2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]
          have := Nat.lt_min.mp hvF; have := Nat.lt_min.mp this.2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega)]
        show ((eL job.kVar).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) +
              (eL t1).evalLen ρ L) * evalSub eL ρ L job.vTerm + (eL job.uVar).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) +
              (eR t1).evalLen ρ L) * evalSub eR ρ L job.vTerm + (eR job.uVar).evalLen ρ L
        dsimp only [eL, eR] at hS hV ⊢
        rw [hS, hV, updateEnv_ne _ _ job.vars_distinct.1,
            updateEnv_ne _ _ job.vars_distinct.2.1,
            updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [t1]; omega),
            updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by dsimp only [t1]; omega),
            updateEnv_ne _ _ (by dsimp only [t1]; omega),
            updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same, updateEnv_same]
      · let eR := updateEnv (updateEnv (updateEnv NumTerm.var t1 st) job.vVar sv) job.uVar su
        have hsub := sameArithShapeEnv_substVar (A := []) job.kVar k job.step eR
        have hkR : eR k = .var k := by
          dsimp only [eR]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega)]
        have hsw : updateEnv eR job.kVar (.var k) =
            updateEnv (updateEnv (updateEnv (updateEnv NumTerm.var job.kVar (.var k))
              t1 st) job.vVar sv) job.uVar su := by
          funext y
          dsimp only [eR]
          rcases Decidable.em (y = job.uVar) with rfl | hyu
          · simp [updateEnv, Ne.symm job.vars_distinct.1]
          · rcases Decidable.em (y = job.vVar) with rfl | hyv
            · simp [updateEnv, hyu, Ne.symm job.vars_distinct.2.1]
            · rcases Decidable.em (y = t1) with rfl | hyt
              · have htk : t1 ≠ job.kVar := by dsimp only [t1]; omega
                simp [updateEnv, hyu, hyv, htk]
              · simp [updateEnv, hyu, hyv, hyt]
        rw [hkR, hsw] at hsub
        exact hsub

private def v0_multiRun_from_packed (job : VLJobSpec) (P Y : Nat)
    (hInitTot : ∀ k, job.maxNumVar < k →
      V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
        [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))])
    (hStepTot : ∀ k u, job.maxNumVar < k → job.maxNumVar < u →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
        [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))]) :
    V0ExtProof [funcPathForm (packedSpec job) P, yDefForm job P Y] [multiRunForm job Y] := by
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_max_bounds job
  have hvF := job.vTerm_fresh; have hsF := job.sTerm_fresh
  let t1 := job.maxNumVar + 1
  let bnd := (packedSpec job).maxNumVar + 7
  dsimp only [multiRunForm]
  refine v0BAllIntroBnd job.kVar job.kTerm _ bnd (multiRunAtK job Y)
    (fun k hk => multiRunAtK_shape job Y k (by dsimp only [bnd] at hk; omega))
    fun k hk => ?_
  dsimp only [multiRunAtK]
  refine .andR _ _ ?_ ?_
  · exact v0BAllIntroBnd job.uVar job.vTerm _ (k + 1)
      (fun u => .iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y) (job.initAt k u))
      (fun u hu => sameArithShapeEnv_iff
        ⟨rfl, fun ρ L _ => by
          have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
            (Nat.lt_min.mp (Nat.lt_min.mp hsF).2).1 (.var u) ρ L
          have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
            (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).1 (.var u) ρ L
          show ((updateEnv NumTerm.var job.uVar (.var u) k).evalLen ρ L *
                (evalSub (updateEnv NumTerm.var job.uVar (.var u)) ρ L job.sTerm + 1) + 0) *
              evalSub (updateEnv NumTerm.var job.uVar (.var u)) ρ L job.vTerm +
              (updateEnv NumTerm.var job.uVar (.var u) job.uVar).evalLen ρ L =
            (ρ k * (job.sTerm.evalLen ρ L + 1) + 0) * job.vTerm.evalLen ρ L + ρ u
          rw [hS, hV, updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega), updateEnv_same]; rfl⟩
        (sameArithShapeEnv_substVar (A := []) job.uVar u
          (job.init.substNum job.kVar (.var k)) NumTerm.var))
      fun u _hu => v0WL (v0_multiRun_base_from_packed job P Y k u hInitTot hStepTot
        (by dsimp only [bnd] at hk; omega) (by dsimp only [bnd] at hk; omega)) (by v0m)
  · refine v0BAllIntroBnd t1 job.sTerm _ (k + 1)
      (fun t => .bAll job.vVar job.vTerm
        (.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var job.vVar)) Y)
          (.bEx job.uVar job.vTerm
            (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
              (job.step.substNum job.kVar (.var k))))))
      (fun t ht => ⟨fun ρ L _ => evalSub_upd_fresh t1 (t := job.vTerm)
          (by dsimp only [t1]; omega) (.var t) ρ L, fun sv =>
        sameArithShapeEnv_iff
          ⟨rfl, fun ρ L _ => by
            let eL := updateEnv (updateEnv NumTerm.var t1 (.var t)) job.vVar sv
            let eR := updateEnv NumTerm.var job.vVar sv
            have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
              dsimp only [eL, eR]
              have := Nat.lt_min.mp (Nat.lt_min.mp hsF).2
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
                  updateEnv_ne _ _ (by omega)]
            have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
              dsimp only [eL, eR]
              have := Nat.lt_min.mp (Nat.lt_min.mp hvF).2
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
                  updateEnv_ne _ _ (by omega)]
            show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + ((eL t1).evalLen ρ L + 1)) *
                evalSub eL ρ L job.vTerm + (eL job.vVar).evalLen ρ L =
              ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + ((eR t).evalLen ρ L + 1)) *
                evalSub eR ρ L job.vTerm + (eR job.vVar).evalLen ρ L
            dsimp only [eL, eR] at hS hV ⊢
            rw [hS, hV, updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                updateEnv_ne _ _ (by dsimp only [t1, bnd] at hk; omega),
                updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same, updateEnv_same,
                updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega), updateEnv_same]⟩
          ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L job.vTerm fun y hy => by
              have := Nat.lt_min.mp (Nat.lt_min.mp hvF).2
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
                  updateEnv_ne _ _ (by omega)],
           fun su => ⟨⟨rfl, fun ρ L _ => by
              let eL := updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) job.vVar sv)
                job.uVar su
              let eR := updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar su
              have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
                dsimp only [eL, eR]
                have := Nat.lt_min.mp (Nat.lt_min.mp hsF).2
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                    updateEnv_ne _ _ (by dsimp only [t1]; omega),
                    updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
              have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
                dsimp only [eL, eR]
                have := Nat.lt_min.mp (Nat.lt_min.mp hvF).2
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                    updateEnv_ne _ _ (by dsimp only [t1]; omega),
                    updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
              show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + (eL t1).evalLen ρ L) *
                  evalSub eL ρ L job.vTerm + (eL job.uVar).evalLen ρ L =
                ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + (eR t).evalLen ρ L) *
                  evalSub eR ρ L job.vTerm + (eR job.uVar).evalLen ρ L
              dsimp only [eL, eR] at hS hV ⊢
              rw [hS, hV, updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                  updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                  updateEnv_ne _ _ (by dsimp only [t1, bnd] at hk; omega),
                  updateEnv_ne _ _ (by dsimp only [t1]; omega),
                  updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same, updateEnv_same,
                  updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                  updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                  updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                  updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega), updateEnv_same]⟩,
            stepSubstK_t1_shape job k t sv su (by dsimp only [bnd] at hk; omega)⟩⟩⟩)
      fun t _ht => ?_
    exact v0BAllIntroBnd job.vVar job.vTerm _ (t + 1)
      (fun v => .iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y)
        (.bEx job.uVar job.vTerm
          (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
            ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v)))))
      (fun v hv => sameArithShapeEnv_iff
        ⟨rfl, fun ρ L _ => by
          have hS := evalSub_upd_fresh job.vVar (t := job.sTerm)
            (Nat.lt_min.mp (Nat.lt_min.mp hsF).2).2 (.var v) ρ L
          have hV := evalSub_upd_fresh job.vVar (t := job.vTerm)
            (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).2 (.var v) ρ L
          show ((updateEnv NumTerm.var job.vVar (.var v) k).evalLen ρ L *
                (evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.sTerm + 1) +
                ((updateEnv NumTerm.var job.vVar (.var v) t).evalLen ρ L + 1)) *
              evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.vTerm +
              (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen ρ L =
            (ρ k * (job.sTerm.evalLen ρ L + 1) + (ρ t + 1)) * job.vTerm.evalLen ρ L + ρ v
          rw [hS, hV, updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
              updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega), updateEnv_same]; rfl⟩
        ⟨fun ρ L _ => evalSub_upd_fresh job.vVar (t := job.vTerm)
            (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).2 (.var v) ρ L,
         fun su => ⟨⟨rfl, fun ρ L _ => by
            let eL := updateEnv (updateEnv NumTerm.var job.vVar (.var v)) job.uVar su
            let eR := updateEnv NumTerm.var job.uVar su
            have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
              dsimp only [eL, eR]
              have := Nat.lt_min.mp (Nat.lt_min.mp hsF).2
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
            have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
              dsimp only [eL, eR]
              have := Nat.lt_min.mp (Nat.lt_min.mp hvF).2
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
            show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + (eL t).evalLen ρ L) *
                evalSub eL ρ L job.vTerm + (eL job.uVar).evalLen ρ L =
              ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + (eR t).evalLen ρ L) *
                evalSub eR ρ L job.vTerm + (eR job.uVar).evalLen ρ L
            dsimp only [eL, eR] at hS hV ⊢
            rw [hS, hV, updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega), updateEnv_same,
                updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega), updateEnv_same]⟩,
          by
            have hsub := sameArithShapeEnv_substVar (A := []) job.vVar v
              (job.step.substNum job.kVar (.var k)) (updateEnv NumTerm.var job.uVar su)
            rw [updateEnv_ne _ _ (by dsimp only [bnd] at hk; omega),
                updateEnv_swap_term job.vars_distinct.2.2] at hsub
            exact hsub⟩⟩)
      fun v _hv => v0WL (v0_multiRun_step_from_packed job P Y k t v
        (by dsimp only [bnd] at hk; omega)
        (by dsimp only [bnd] at hk; omega)
        (by dsimp only [bnd] at hk; omega)) (by v0m)

/-- **Multi-Job `PATH` Execution Engine inside `VL` (`vl_multi_run`):**
Given `K` independent deterministic `Σ^B_0` state machines on `[0, V)` with step horizon `S` whose
initial state `job.init` and transition `job.step` are proved total and functional in `V⁰`, `VL`
proves the existence of the combined trajectory bitstring `Y` of length `K * (S + 1) * V`
satisfying `multiRunForm job Y`. -/
def vl_multi_run (job : VLJobSpec) (Y : Nat) (hY : job.hasStrVar Y = false)
    (hInitTot : ∀ k, job.maxNumVar < k →
      V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
        [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))])
    (hInitFun : ∀ k u₁ u₂, job.maxNumVar < k → job.maxNumVar < u₁ → job.maxNumVar < u₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u₁) job.vTerm, .lt (.var u₂) job.vTerm,
        job.initAt k u₁, job.initAt k u₂] [.eq (.var u₁) (.var u₂)])
    (hStepTot : ∀ k u, job.maxNumVar < k → job.maxNumVar < u →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
        [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))])
    (hStepFun : ∀ k u v₁ v₂, job.maxNumVar < k → job.maxNumVar < u →
        job.maxNumVar < v₁ → job.maxNumVar < v₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
        .lt (.var v₁) job.vTerm, .lt (.var v₂) job.vTerm,
        job.stepAt k u v₁, job.stepAt k u v₂] [.eq (.var v₁) (.var v₂)])
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form) :
    VLProof L Γ (.bExStr Y job.lenTerm (multiRunForm job Y) :: Δ) := by
  suffices h0 : VLProof [] [] [.bExStr Y job.lenTerm (multiRunForm job Y)] from
    cnLiftSingleton L Γ Δ h0
  have hm := packedSpec_maxNumVar_ge job
  have hp := job_max_bounds job
  let spec := packedSpec job
  let P := max (max job.maxStrVar spec.maxStrVar) Y + 1
  let Z := P + 1
  have hP_job : job.hasStrVar P = false := job.hasStrVar_of_gt (by dsimp only [P]; omega)
  have hZ_job : job.hasStrVar Z = false := job.hasStrVar_of_gt (by dsimp only [Z, P]; omega)
  have hP_spec : spec.hasStrVar P = false := packedSpec_hasStrVar job P hP_job
  have hZ_spec : spec.hasStrVar Z = false := packedSpec_hasStrVar job Z hZ_job
  have hPY : P ≠ Y := by dsimp only [P]; omega
  have hZP : Z ≠ P := by dsimp only [Z]; omega
  have hZY : Z ≠ Y := by dsimp only [Z, P]; omega
  dsimp only [VLJobSpec.hasStrVar] at hP_job hZ_job
  simp only [Bool.or_eq_false_iff] at hP_job hZ_job
  have hP_spec_s : spec.hasStrVar P = false := hP_spec
  dsimp only [VLFuncGraphSpec.hasStrVar] at hP_spec_s
  simp only [Bool.or_eq_false_iff] at hP_spec_s
  have hZ_spec_s : spec.hasStrVar Z = false := hZ_spec
  dsimp only [VLFuncGraphSpec.hasStrVar] at hZ_spec_s
  simp only [Bool.or_eq_false_iff] at hZ_spec_s
  have hLen_Z : job.lenTerm.hasStrVar Z = false := by
    dsimp only [VLJobSpec.lenTerm, NumTerm.hasStrVar]
    simp [hZ_job.1.1.1.1, hZ_job.1.1.1.2, hZ_job.1.1.2]
  have hLen_P : job.lenTerm.hasStrVar P = false := by
    dsimp only [VLJobSpec.lenTerm, NumTerm.hasStrVar]
    simp [hP_job.1.1.1.1, hP_job.1.1.1.2, hP_job.1.1.2]
  have hLen_max : job.lenTerm.maxVar < yCompIdx job := by
    dsimp only [VLJobSpec.lenTerm, yCompIdx, NumTerm.maxVar]
    repeat first | apply Nat.max_lt.mpr; constructor | omega
  -- Step 1: Run `vl_det_func_path` on `packedSpec job` to obtain `P`.
  refine .cutSigmaB1 P P (pathLenTerm spec.aTerm spec.sTerm) (funcPathForm spec P)
    (fun _ h => nomatch h)
    (by simp [pathLenTerm, NumTerm.hasStrVar, hP_spec_s.1.1, hP_spec_s.1.2])
    (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨Ne.symm hPY, hLen_P⟩,
        multiRunForm_hasStrVar job Y P hPY (job.hasStrVar_of_gt (by dsimp only [P]; omega))⟩)
    (Or.inl rfl)
    (vl_det_func_path spec P hP_spec
      (packedStep_tot job hInitTot hStepTot) (packedStep_fun job hInitFun hStepFun)
      [] [] [.bExStr Y job.lenTerm (multiRunForm job Y)]) ?_
  rw [sigmaB0RenameStr_self]
  -- Step 2: Materialize `Z` of length `job.lenTerm` via `cnCompCut`.
  refine cnCompCut Z job.lenTerm (yCompBody job P (.var (yCompIdx job))) (yCompIdx job)
    hLen_max hLen_Z
    (yCompBody_hasStrVar job P Z (.var (yCompIdx job)) hZP
      (job.hasStrVar_of_gt (by dsimp only [Z, P]; omega)) rfl)
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨Ne.symm hZP, by simp [pathLenTerm, NumTerm.hasStrVar, hZ_spec_s.1.1, hZ_spec_s.1.2]⟩)
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      exact funcPathForm_hasStrVar spec P Z hZ_spec hZP)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨Ne.symm hZY, hLen_Z⟩,
        multiRunForm_hasStrVar job Y Z hZY (job.hasStrVar_of_gt (by dsimp only [Z, P]; omega))⟩) ?_
  -- Step 3: Witness `Y := Z` and conclude via `v0_multiRun_from_packed`.
  refine .exStrRename Y Z job.lenTerm (multiRunForm job Y) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_multiRunForm job Y Z hY]
  exact cnV0ExtSingle (v0WL (v0_multiRun_from_packed job P Z hInitTot hStepTot) (by v0m))

/-! ## Section 2: `V⁰` Per-Job Trace Extractors (`v0_multiRun_base`, `v0_multiRun_step`) -/

/-- Instantiates `multiRunForm job Y` at fresh job `k` and state `u`, yielding
`Y[k, 0, u] ↔ job.initAt k u`. -/
def v0_multiRun_base (job : VLJobSpec) (Y k u : Nat)
    (hk : job.maxNumVar + 1 < k) (_hu : job.maxNumVar + 1 < u) :
    V0ExtProof [multiRunForm job Y, .lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
      [SigmaB0Form.iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y) (job.initAt k u)] := by
  have hsF := job.sTerm_fresh; have hvF := job.vTerm_fresh
  dsimp only [multiRunForm]
  refine v0BAllUse job.kVar job.kTerm (.var k) _ (multiRunAtK job Y k)
    (multiRunAtK_shape job Y k hk)
    (v0W (.ax (.lt (.var k) job.kTerm)) (by v0m) (by v0m)) ?_
  dsimp only [multiRunAtK]
  refine v0AndL _ _ ?_
  exact v0BAllUse job.uVar job.vTerm (.var u) _
    (SigmaB0Form.iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y) (job.initAt k u))
    (sameArithShapeEnv_iff
      ⟨rfl, fun ρ L _ => by
        have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
          (Nat.lt_min.mp (Nat.lt_min.mp hsF).2).1 (.var u) ρ L
        have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
          (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).1 (.var u) ρ L
        show ((updateEnv NumTerm.var job.uVar (.var u) k).evalLen ρ L *
              (evalSub (updateEnv NumTerm.var job.uVar (.var u)) ρ L job.sTerm + 1) + 0) *
            evalSub (updateEnv NumTerm.var job.uVar (.var u)) ρ L job.vTerm +
            (updateEnv NumTerm.var job.uVar (.var u) job.uVar).evalLen ρ L =
          (ρ k * (job.sTerm.evalLen ρ L + 1) + 0) * job.vTerm.evalLen ρ L + ρ u
        rw [hS, hV, updateEnv_ne _ _ (by have := job_max_bounds job; omega), updateEnv_same]; rfl⟩
      (sameArithShapeEnv_substVar (A := []) job.uVar u
        (job.init.substNum job.kVar (.var k)) NumTerm.var))
    (v0W (.ax (.lt (.var u) job.vTerm)) (by v0m) (by v0m))
    (v0W (.ax (SigmaB0Form.iff (.mem (job.cellIdx (.var k) .zero (.var u)) Y) (job.initAt k u)))
      (by v0m) (by v0m))

/-- Instantiates `multiRunForm job Y` at fresh job `k`, step `t`, and state `v`, yielding
`Y[k, t + 1, v] ↔ ∃ u < V, Y[k, t, u] ∧ step(k, u, v)`. -/
def v0_multiRun_step (job : VLJobSpec) (Y k t v : Nat)
    (hk : job.maxNumVar + 1 < k) (ht : job.maxNumVar + 1 < t) (hv : job.maxNumVar + 1 < v) :
    V0ExtProof [multiRunForm job Y,
      .lt (.var k) job.kTerm, .lt (.var t) job.sTerm, .lt (.var v) job.vTerm]
      [SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y)
        (.bEx job.uVar job.vTerm
          (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
            ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v))))] := by
  have hp := job_max_bounds job
  have hsF := job.sTerm_fresh; have hvF := job.vTerm_fresh
  let t1 := job.maxNumVar + 1
  dsimp only [multiRunForm]
  refine v0BAllUse job.kVar job.kTerm (.var k) _ (multiRunAtK job Y k)
    (multiRunAtK_shape job Y k hk)
    (v0W (.ax (.lt (.var k) job.kTerm)) (by v0m) (by v0m)) ?_
  dsimp only [multiRunAtK]
  refine v0AndL _ _ (v0SwapL _ _ ?_)
  let midV := SigmaB0Form.bAll job.vVar job.vTerm
    (.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var job.vVar)) Y)
      (.bEx job.uVar job.vTerm
        (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
          (job.step.substNum job.kVar (.var k)))))
  refine v0BAllUse t1 job.sTerm (.var t) _ midV
    ⟨fun ρ L _ => evalSub_upd_fresh t1 (t := job.vTerm) (by dsimp only [t1]; omega) (.var t) ρ L,
     fun sv => sameArithShapeEnv_iff
      ⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var t1 (.var t)) job.vVar sv
        let eR := updateEnv NumTerm.var job.vVar sv
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]
          have := Nat.lt_min.mp (Nat.lt_min.mp hsF).2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
              updateEnv_ne _ _ (by omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]
          have := Nat.lt_min.mp (Nat.lt_min.mp hvF).2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
              updateEnv_ne _ _ (by omega)]
        show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + ((eL t1).evalLen ρ L + 1)) *
            evalSub eL ρ L job.vTerm + (eL job.vVar).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + ((eR t).evalLen ρ L + 1)) *
            evalSub eR ρ L job.vTerm + (eR job.vVar).evalLen ρ L
        dsimp only [eL, eR] at hS hV ⊢
        rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
            updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]⟩
      ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L job.vTerm fun y hy => by
          have := Nat.lt_min.mp (Nat.lt_min.mp hvF).2
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1]; omega),
              updateEnv_ne _ _ (by omega)],
       fun su => ⟨⟨rfl, fun ρ L _ => by
          let eL := updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) job.vVar sv)
            job.uVar su
          let eR := updateEnv (updateEnv NumTerm.var job.vVar sv) job.uVar su
          have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
            dsimp only [eL, eR]
            have := Nat.lt_min.mp (Nat.lt_min.mp hsF).2
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by dsimp only [t1]; omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
            dsimp only [eL, eR]
            have := Nat.lt_min.mp (Nat.lt_min.mp hvF).2
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by dsimp only [t1]; omega),
                updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + (eL t1).evalLen ρ L) *
              evalSub eL ρ L job.vTerm + (eL job.uVar).evalLen ρ L =
            ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + (eR t).evalLen ρ L) *
              evalSub eR ρ L job.vTerm + (eR job.uVar).evalLen ρ L
          dsimp only [eL, eR] at hS hV ⊢
          rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega),
              updateEnv_ne _ _ (by dsimp only [t1]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]⟩,
        stepSubstK_t1_shape job k t sv su hk⟩⟩⟩
    (v0W (.ax (.lt (.var t) job.sTerm)) (by v0m) (by v0m)) ?_
  let rhs := SigmaB0Form.bEx job.uVar job.vTerm
    (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
      ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v)))
  exact v0BAllUse job.vVar job.vTerm (.var v) _
    (SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y) rhs)
    (sameArithShapeEnv_iff
      ⟨rfl, fun ρ L _ => by
        have hS := evalSub_upd_fresh job.vVar (t := job.sTerm)
          (Nat.lt_min.mp (Nat.lt_min.mp hsF).2).2 (.var v) ρ L
        have hV := evalSub_upd_fresh job.vVar (t := job.vTerm)
          (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).2 (.var v) ρ L
        show ((updateEnv NumTerm.var job.vVar (.var v) k).evalLen ρ L *
              (evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.sTerm + 1) +
              ((updateEnv NumTerm.var job.vVar (.var v) t).evalLen ρ L + 1)) *
            evalSub (updateEnv NumTerm.var job.vVar (.var v)) ρ L job.vTerm +
            (updateEnv NumTerm.var job.vVar (.var v) job.vVar).evalLen ρ L =
          (ρ k * (job.sTerm.evalLen ρ L + 1) + (ρ t + 1)) * job.vTerm.evalLen ρ L + ρ v
        rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩
      ⟨fun ρ L _ => evalSub_upd_fresh job.vVar (t := job.vTerm)
          (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).2 (.var v) ρ L,
       fun su => ⟨⟨rfl, fun ρ L _ => by
          let eL := updateEnv (updateEnv NumTerm.var job.vVar (.var v)) job.uVar su
          let eR := updateEnv NumTerm.var job.uVar su
          have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
            dsimp only [eL, eR]
            have := Nat.lt_min.mp (Nat.lt_min.mp hsF).2
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
            dsimp only [eL, eR]
            have := Nat.lt_min.mp (Nat.lt_min.mp hvF).2
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + (eL t).evalLen ρ L) *
              evalSub eL ρ L job.vTerm + (eL job.uVar).evalLen ρ L =
            ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + (eR t).evalLen ρ L) *
              evalSub eR ρ L job.vTerm + (eR job.uVar).evalLen ρ L
          dsimp only [eL, eR] at hS hV ⊢
          rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same,
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]⟩,
        by
          have hsub := sameArithShapeEnv_substVar (A := []) job.vVar v
            (job.step.substNum job.kVar (.var k)) (updateEnv NumTerm.var job.uVar su)
          rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term job.vars_distinct.2.2] at hsub
          exact hsub⟩⟩)
    (v0W (.ax (.lt (.var v) job.vTerm)) (by v0m) (by v0m))
    (v0W (.ax (SigmaB0Form.iff (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y) rhs))
      (by v0m) (by v0m))

/-- Backward step introduction on `multiRunForm job Y`: `Y[k, t, u]` and `job.stepAt k u v` yield
`Y[k, t + 1, v]`. -/
def v0_multiRun_step_bwd_y (job : VLJobSpec) (Y k t u v : Nat)
    (hk : job.maxNumVar + 1 < k) (ht : job.maxNumVar + 1 < t)
    (hu : job.maxNumVar + 1 < u) (hv : job.maxNumVar + 1 < v) :
    V0ExtProof [multiRunForm job Y,
      .lt (.var k) job.kTerm, .lt (.var t) job.sTerm,
      .lt (.var u) job.vTerm, .lt (.var v) job.vTerm,
      .mem (job.cellIdx (.var k) (.var t) (.var u)) Y, job.stepAt k u v]
      [.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y] := by
  have hp := job_max_bounds job
  have hsF := job.sTerm_fresh; have hvF := job.vTerm_fresh
  let rhs := SigmaB0Form.bEx job.uVar job.vTerm
    (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
      ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v)))
  refine v0IffMPR (.mem (job.cellIdx (.var k) (.add (.var t) .one) (.var v)) Y) rhs
    (v0WL (v0_multiRun_step job Y k t v hk ht hv) (by v0m)) ?_
  let sK := job.step.substNum job.kVar (.var k)
  have hsubV := sameArithShapeEnv_substVar (A := []) job.vVar v sK
    (updateEnv NumTerm.var job.uVar (.var u))
  rw [updateEnv_ne _ _ (by omega)] at hsubV
  have hsubU := sameArithShapeEnv_substVar (A := []) job.uVar u sK
    (updateEnv NumTerm.var job.vVar (.var v))
  rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term (Ne.symm job.vars_distinct.2.2)] at hsubU
  have h3 := sameArithShapeEnv_substVar (A := []) job.vVar v (sK.substNum job.uVar (.var u))
    NumTerm.var
  exact v0BExWit job.uVar job.vTerm (.var u)
    (.and (.mem (job.cellIdx (.var k) (.var t) (.var job.uVar)) Y)
      ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var v)))
    (.and (.mem (job.cellIdx (.var k) (.var t) (.var u)) Y) (job.stepAt k u v))
    ⟨⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
        (Nat.lt_min.mp (Nat.lt_min.mp hsF).2).1 (.var u) ρ L
      have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
        (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).1 (.var u) ρ L
      show ((updateEnv NumTerm.var job.uVar (.var u) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var job.uVar (.var u)) ρ L job.sTerm + 1) +
            (updateEnv NumTerm.var job.uVar (.var u) t).evalLen ρ L) *
          evalSub (updateEnv NumTerm.var job.uVar (.var u)) ρ L job.vTerm +
          (updateEnv NumTerm.var job.uVar (.var u) job.uVar).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ t) * job.vTerm.evalLen ρ L + ρ u
      rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
     sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsubV)
       (sameArithShapeEnv_trans hsubU h3)⟩
    (v0W (.ax (.lt (.var u) job.vTerm)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.mem (job.cellIdx (.var k) (.var t) (.var u)) Y)) (by v0m) (by v0m))
      (v0W (.ax (job.stepAt k u v)) (by v0m) (by v0m)))

/-! ## Section 3: Existence & Uniqueness (`v0_multiRun_exists`, `v0_multiRun_unique`) -/

private def multiRunExForm (job : VLJobSpec) (Y k B : Nat) (τ : NumTerm) : SigmaB0Form :=
  let v := max B τ.maxVar + 1
  .imp (.le τ job.sTerm) (.bEx v job.vTerm (.mem (job.cellIdx (.var k) τ (.var v)) Y))

private def multiRunExPred (job : VLJobSpec) (Y k B : Nat)
    (hB : max (job.maxNumVar + 2) k ≤ B) : TermPredForm :=
  { boundVar := B + 2
    pred := multiRunExForm job Y k B
    pred_maxVar := fun τ => by
      have hp := job_max_bounds job
      have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
      dsimp only [multiRunExForm, VLJobSpec.cellIdx, SigmaB0Form.imp, SigmaB0Form.maxVar,
        NumTerm.maxVar]
      repeat first | apply Nat.max_le.mpr; constructor | omega
    pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
      have hp := job_max_bounds job
      have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
      let v1 := max B τ₁.maxVar + 1
      let v2 := max B τ₂.maxVar + 1
      have hS : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L job.sTerm = evalSub s₂ ρ L job.sTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L job.sTerm fun y hy => hf y (by omega) ρ L hC
      have hV : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L job.vTerm = evalSub s₂ ρ L job.vTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L job.vTerm fun y hy => hf y (by omega) ρ L hC
      refine ⟨fun ρ L hC => by
          show evalSub s₁ ρ L τ₁ ≤ evalSub s₁ ρ L job.sTerm ↔
            evalSub s₂ ρ L τ₂ ≤ evalSub s₂ ρ L job.sTerm
          rw [hτ ρ L hC, hS ρ L hC],
        ⟨hV, fun sv => ⟨rfl, fun ρ L hC => by
          let e1 := updateEnv s₁ v1 sv
          let e2 := updateEnv s₂ v2 sv
          have hτ1 := evalSub_congr_maxVar e1 s₁ ρ L τ₁ fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [v1]; omega)]
          have hτ2 := evalSub_congr_maxVar e2 s₂ ρ L τ₂ fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [v2]; omega)]
          have hS1 := evalSub_congr_maxVar e1 s₁ ρ L job.sTerm fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [v1]; omega)]
          have hS2 := evalSub_congr_maxVar e2 s₂ ρ L job.sTerm fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [v2]; omega)]
          have hV1 := evalSub_congr_maxVar e1 s₁ ρ L job.vTerm fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [v1]; omega)]
          have hV2 := evalSub_congr_maxVar e2 s₂ ρ L job.vTerm fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [v2]; omega)]
          have he1k : e1 k = s₁ k := by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [v1]; omega)]
          have he2k : e2 k = s₂ k := by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [v2]; omega)]
          have he1v : e1 v1 = sv := updateEnv_same _ _ _
          have he2v : e2 v2 = sv := updateEnv_same _ _ _
          show ((e1 k).evalLen ρ L * (evalSub e1 ρ L job.sTerm + 1) + evalSub e1 ρ L τ₁) *
              evalSub e1 ρ L job.vTerm + (e1 v1).evalLen ρ L =
            ((e2 k).evalLen ρ L * (evalSub e2 ρ L job.sTerm + 1) + evalSub e2 ρ L τ₂) *
              evalSub e2 ρ L job.vTerm + (e2 v2).evalLen ρ L
          rw [he1k, he2k, he1v, he2v, hτ1, hτ2, hS1, hS2, hV1, hV2,
              hτ ρ L hC, hS ρ L hC, hV ρ L hC, hf k (by omega) ρ L hC]⟩⟩⟩ }

private def v0_multiRun_exists_base (job : VLJobSpec) (Y k B : Nat)
    (hInitTot : ∀ k, job.maxNumVar < k →
      V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
        [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))])
    (hk : job.maxNumVar + 1 < k) (hB : max (job.maxNumVar + 2) k ≤ B) :
    V0ExtProof [multiRunForm job Y, .lt (.var k) job.kTerm, .lt .zero job.vTerm]
      [multiRunExForm job Y k B .zero] := by
  have hp := job_max_bounds job
  have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
  dsimp only [multiRunExForm]
  let v0 := max B NumTerm.zero.maxVar + 1
  refine v0ImpR _ _ ?_
  refine v0CutW (.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k)))
    (hInitTot k (by omega)) (by v0m) ?_
  refine v0BExElimBnd job.uVar job.vTerm _ (v0 + 1)
    (fun u => job.initAt k u)
    (fun u _ => sameArithShapeEnv_substVar (A := []) job.uVar u
      (job.init.substNum job.kVar (.var k)) NumTerm.var)
    fun u hu => ?_
  refine v0Cut1 (.mem (job.cellIdx (.var k) .zero (.var u)) Y)
    (v0IffMPR (.mem (job.cellIdx (.var k) .zero (.var u)) Y) (job.initAt k u)
      (v0WL (v0_multiRun_base job Y k u hk (by dsimp only [v0] at hu; omega)) (by v0m))
      (v0W (.ax (job.initAt k u)) (by v0m) (by v0m))) ?_
  exact v0BExWit v0 job.vTerm (.var u)
    (.mem (job.cellIdx (.var k) .zero (.var v0)) Y)
    (.mem (job.cellIdx (.var k) .zero (.var u)) Y)
    ⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh v0 (t := job.sTerm) (by dsimp only [v0]; omega) (.var u) ρ L
      have hV := evalSub_upd_fresh v0 (t := job.vTerm) (by dsimp only [v0]; omega) (.var u) ρ L
      show ((updateEnv NumTerm.var v0 (.var u) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var v0 (.var u)) ρ L job.sTerm + 1) + 0) *
          evalSub (updateEnv NumTerm.var v0 (.var u)) ρ L job.vTerm +
          (updateEnv NumTerm.var v0 (.var u) v0).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + 0) * job.vTerm.evalLen ρ L + ρ u
      rw [hS, hV, updateEnv_ne _ _ (by dsimp only [v0]; omega), updateEnv_same]; rfl⟩
    (v0W (.ax (.lt (.var u) job.vTerm)) (by v0m) (by v0m))
    (v0W (.ax (.mem (job.cellIdx (.var k) .zero (.var u)) Y)) (by v0m) (by v0m))

private def v0_multiRun_exists_step (job : VLJobSpec) (Y k B z : Nat)
    (hStepTot : ∀ k u, job.maxNumVar < k → job.maxNumVar < u →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
        [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))])
    (hk : job.maxNumVar + 1 < k) (hB : max (job.maxNumVar + 2) k ≤ B) (hzB : B + 2 < z) :
    V0ExtProof (multiRunExForm job Y k B (.var z) ::
      [multiRunForm job Y, .lt (.var k) job.kTerm, .lt .zero job.vTerm])
      [multiRunExForm job Y k B (.add (.var z) .one)] := by
  have hp := job_max_bounds job
  have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
  dsimp only [multiRunExForm]
  let vz := max B (NumTerm.var z).maxVar + 1
  let vz1 := max B (NumTerm.add (.var z) .one).maxVar + 1
  refine v0ImpR _ _ (v0SwapL _ _ (v0ImpL _ _
    (v0Arith1 (.le (.add (.var z) .one) job.sTerm) (.le (.var z) job.sTerm) rfl rfl fun ρ L ha => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at ha ⊢; omega) ?_))
  refine v0BExElimBnd vz job.vTerm _ (max z (max vz vz1) + 1)
    (fun u => .mem (job.cellIdx (.var k) (.var z) (.var u)) Y)
    (fun u _ => ⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh vz (t := job.sTerm) (by dsimp only [vz]; omega) (.var u) ρ L
      have hV := evalSub_upd_fresh vz (t := job.vTerm) (by dsimp only [vz]; omega) (.var u) ρ L
      show ((updateEnv NumTerm.var vz (.var u) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var vz (.var u)) ρ L job.sTerm + 1) +
            (updateEnv NumTerm.var vz (.var u) z).evalLen ρ L) *
          evalSub (updateEnv NumTerm.var vz (.var u)) ρ L job.vTerm +
          (updateEnv NumTerm.var vz (.var u) vz).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ z) * job.vTerm.evalLen ρ L + ρ u
      rw [hS, hV, updateEnv_ne _ _ (by dsimp only [vz]; omega),
          updateEnv_ne _ _ (by dsimp only [vz, NumTerm.maxVar]; omega), updateEnv_same]; rfl⟩)
    fun u hu => ?_
  refine v0CutW (.bEx job.vVar job.vTerm
      ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u)))
    (hStepTot k u (by omega) (by omega)) (by v0m) ?_
  refine v0BExElimBnd job.vVar job.vTerm _ (u + 1)
    (fun v => job.stepAt k u v)
    (fun v _ => sameArithShapeEnv_substVar (A := []) job.vVar v
      ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u)) NumTerm.var)
    fun v hv => ?_
  refine v0Cut1 (.lt (.var z) job.sTerm)
    (v0Arith1 (.le (.add (.var z) .one) job.sTerm) (.lt (.var z) job.sTerm) rfl rfl fun ρ L ha => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at ha ⊢; omega) ?_
  refine v0CutW (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var v)) Y)
    (v0_multiRun_step_bwd_y job Y k z u v hk (by omega) (by omega) (by omega)) (by v0m) ?_
  exact v0BExWit vz1 job.vTerm (.var v)
    (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var vz1)) Y)
    (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var v)) Y)
    ⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh vz1 (t := job.sTerm) (by dsimp only [vz1]; omega) (.var v) ρ L
      have hV := evalSub_upd_fresh vz1 (t := job.vTerm) (by dsimp only [vz1]; omega) (.var v) ρ L
      show ((updateEnv NumTerm.var vz1 (.var v) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var vz1 (.var v)) ρ L job.sTerm + 1) +
            ((updateEnv NumTerm.var vz1 (.var v) z).evalLen ρ L + 1)) *
          evalSub (updateEnv NumTerm.var vz1 (.var v)) ρ L job.vTerm +
          (updateEnv NumTerm.var vz1 (.var v) vz1).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + (ρ z + 1)) * job.vTerm.evalLen ρ L + ρ v
      rw [hS, hV, updateEnv_ne _ _ (by dsimp only [vz1]; omega),
          updateEnv_ne _ _ (by dsimp only [vz1, NumTerm.maxVar]; omega), updateEnv_same]; rfl⟩
    (v0W (.ax (.lt (.var v) job.vTerm)) (by v0m) (by v0m))
    (v0W (.ax (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var v)) Y)) (by v0m) (by v0m))

/-- Existence of a state `u < V` at every step `tTerm ≤ S` for job `k < K` in `multiRunForm`. -/
def v0_multiRun_exists (job : VLJobSpec) (Y k : Nat)
    (hInitTot : ∀ k, job.maxNumVar < k →
      V0ExtProof [.lt (.var k) job.kTerm, .lt .zero job.vTerm]
        [.bEx job.uVar job.vTerm (job.init.substNum job.kVar (.var k))])
    (hStepTot : ∀ k u, job.maxNumVar < k → job.maxNumVar < u →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm]
        [.bEx job.vVar job.vTerm ((job.step.substNum job.kVar (.var k)).substNum job.uVar (.var u))])
    (hk : job.maxNumVar + 1 < k) (tTerm : NumTerm) :
    let v0 := max (max (job.maxNumVar + 2) k) tTerm.maxVar + 1
    V0ExtProof [multiRunForm job Y, .lt (.var k) job.kTerm, .lt .zero job.vTerm, .le tTerm job.sTerm]
      [.bEx v0 job.vTerm (.mem (job.cellIdx (.var k) tTerm (.var v0)) Y)] := by
  let B := max (max (job.maxNumVar + 2) k) tTerm.maxVar
  have hB : max (job.maxNumVar + 2) k ≤ B := Nat.le_max_left _ _
  let Pr := multiRunExPred job Y k B hB
  have hind := v0IndPred Pr [multiRunForm job Y, .lt (.var k) job.kTerm, .lt .zero job.vTerm] [] tTerm
    (v0_multiRun_exists_base job Y k B hInitTot hk hB)
    (fun z hz => v0_multiRun_exists_step job Y k B z hStepTot hk hB
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz))
  dsimp only [Pr, multiRunExPred, multiRunExForm] at hind
  have hEq : max B tTerm.maxVar + 1 = max (max (job.maxNumVar + 2) k) tTerm.maxVar + 1 := by
    dsimp only [B]; omega
  refine v0Cut1 (.imp (.le tTerm job.sTerm)
      (.bEx (max B tTerm.maxVar + 1) job.vTerm
        (.mem (job.cellIdx (.var k) tTerm (.var (max B tTerm.maxVar + 1))) Y)))
    (v0WL hind (by v0m))
    (v0ImpL _ _ (v0W (.ax (.le tTerm job.sTerm)) (by v0m) (by v0m)) ?_)
  rw [hEq]
  exact v0W (.ax (.bEx (max (max (job.maxNumVar + 2) k) tTerm.maxVar + 1) job.vTerm
    (.mem (job.cellIdx (.var k) tTerm
      (.var (max (max (job.maxNumVar + 2) k) tTerm.maxVar + 1))) Y)))
    (by v0m) (by v0m)

private def multiRunUniqForm (job : VLJobSpec) (Y k B : Nat) (τ : NumTerm) : SigmaB0Form :=
  let x1 := max B τ.maxVar + 1
  let x2 := x1 + 1
  .imp (.le τ job.sTerm)
    (.bAll x1 job.vTerm (.bAll x2 job.vTerm
      (.imp (.and (.mem (job.cellIdx (.var k) τ (.var x1)) Y)
                  (.mem (job.cellIdx (.var k) τ (.var x2)) Y))
        (.eq (.var x1) (.var x2)))))

private def multiRunUniqPred (job : VLJobSpec) (Y k B : Nat)
    (hB : max (job.maxNumVar + 2) k ≤ B) : TermPredForm :=
  { boundVar := B + 4
    pred := multiRunUniqForm job Y k B
    pred_maxVar := fun τ => by
      have hp := job_max_bounds job
      have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
      dsimp only [multiRunUniqForm, VLJobSpec.cellIdx, SigmaB0Form.imp, SigmaB0Form.maxVar,
        NumTerm.maxVar]
      repeat first | apply Nat.max_le.mpr; constructor | omega
    pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
      have hp := job_max_bounds job
      have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
      let x1 := max B τ₁.maxVar + 1; let x2 := x1 + 1
      let y1 := max B τ₂.maxVar + 1; let y2 := y1 + 1
      have hS : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L job.sTerm = evalSub s₂ ρ L job.sTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L job.sTerm fun y hy => hf y (by omega) ρ L hC
      have hV : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L job.vTerm = evalSub s₂ ρ L job.vTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L job.vTerm fun y hy => hf y (by omega) ρ L hC
      refine ⟨fun ρ L hC => by
          show evalSub s₁ ρ L τ₁ ≤ evalSub s₁ ρ L job.sTerm ↔
            evalSub s₂ ρ L τ₂ ≤ evalSub s₂ ρ L job.sTerm
          rw [hτ ρ L hC, hS ρ L hC],
        ⟨hV, fun sa => ⟨fun ρ L hC => by
          have hV1 := evalSub_congr_maxVar (updateEnv s₁ x1 sa) s₁ ρ L job.vTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hV2 := evalSub_congr_maxVar (updateEnv s₂ y1 sa) s₂ ρ L job.vTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          rw [hV1, hV2, hV ρ L hC],
        fun sb => ⟨⟨⟨rfl, fun ρ L hC => by
          let e1 := updateEnv (updateEnv s₁ x1 sa) x2 sb
          let e2 := updateEnv (updateEnv s₂ y1 sa) y2 sb
          have hτ1 := evalSub_congr_maxVar e1 s₁ ρ L τ₁ fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hτ2 := evalSub_congr_maxVar e2 s₂ ρ L τ₂ fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
              updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have hS1 := evalSub_congr_maxVar e1 s₁ ρ L job.sTerm fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hS2 := evalSub_congr_maxVar e2 s₂ ρ L job.sTerm fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
              updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have hV1 := evalSub_congr_maxVar e1 s₁ ρ L job.vTerm fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hV2 := evalSub_congr_maxVar e2 s₂ ρ L job.vTerm fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
              updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have he1k : e1 k = s₁ k := by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have he2k : e2 k = s₂ k := by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
              updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have he1x : e1 x1 = sa := by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same]
          have he2y : e2 y1 = sa := by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2]; omega), updateEnv_same]
          show ((e1 k).evalLen ρ L * (evalSub e1 ρ L job.sTerm + 1) + evalSub e1 ρ L τ₁) *
              evalSub e1 ρ L job.vTerm + (e1 x1).evalLen ρ L =
            ((e2 k).evalLen ρ L * (evalSub e2 ρ L job.sTerm + 1) + evalSub e2 ρ L τ₂) *
              evalSub e2 ρ L job.vTerm + (e2 y1).evalLen ρ L
          rw [he1k, he2k, he1x, he2y, hτ1, hτ2, hS1, hS2, hV1, hV2,
              hτ ρ L hC, hS ρ L hC, hV ρ L hC, hf k (by omega) ρ L hC]⟩,
         ⟨rfl, fun ρ L hC => by
          let e1 := updateEnv (updateEnv s₁ x1 sa) x2 sb
          let e2 := updateEnv (updateEnv s₂ y1 sa) y2 sb
          have hτ1 := evalSub_congr_maxVar e1 s₁ ρ L τ₁ fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hτ2 := evalSub_congr_maxVar e2 s₂ ρ L τ₂ fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
              updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have hS1 := evalSub_congr_maxVar e1 s₁ ρ L job.sTerm fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hS2 := evalSub_congr_maxVar e2 s₂ ρ L job.sTerm fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
              updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have hV1 := evalSub_congr_maxVar e1 s₁ ρ L job.vTerm fun y hy => by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hV2 := evalSub_congr_maxVar e2 s₂ ρ L job.vTerm fun y hy => by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
              updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have he1k : e1 k = s₁ k := by
            dsimp only [e1]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have he2k : e2 k = s₂ k := by
            dsimp only [e2]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
              updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have he1x : e1 x2 = sb := updateEnv_same _ _ _
          have he2y : e2 y2 = sb := updateEnv_same _ _ _
          show ((e1 k).evalLen ρ L * (evalSub e1 ρ L job.sTerm + 1) + evalSub e1 ρ L τ₁) *
              evalSub e1 ρ L job.vTerm + (e1 x2).evalLen ρ L =
            ((e2 k).evalLen ρ L * (evalSub e2 ρ L job.sTerm + 1) + evalSub e2 ρ L τ₂) *
              evalSub e2 ρ L job.vTerm + (e2 y2).evalLen ρ L
          rw [he1k, he2k, he1x, he2y, hτ1, hτ2, hS1, hS2, hV1, hV2,
              hτ ρ L hC, hS ρ L hC, hV ρ L hC, hf k (by omega) ρ L hC]⟩⟩,
         fun ρ L _ => by
          show (updateEnv (updateEnv s₁ x1 sa) x2 sb x1).evalLen ρ L =
              (updateEnv (updateEnv s₁ x1 sa) x2 sb x2).evalLen ρ L ↔
            (updateEnv (updateEnv s₂ y1 sa) y2 sb y1).evalLen ρ L =
              (updateEnv (updateEnv s₂ y1 sa) y2 sb y2).evalLen ρ L
          rw [updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [y2]; omega), updateEnv_same, updateEnv_same]⟩⟩⟩⟩ }

private def v0_multiRun_unique_base (job : VLJobSpec) (Y k B : Nat)
    (hInitFun : ∀ k u₁ u₂, job.maxNumVar < k → job.maxNumVar < u₁ → job.maxNumVar < u₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u₁) job.vTerm, .lt (.var u₂) job.vTerm,
        job.initAt k u₁, job.initAt k u₂] [.eq (.var u₁) (.var u₂)])
    (hk : job.maxNumVar + 1 < k) (hB : max (job.maxNumVar + 2) k ≤ B) :
    V0ExtProof [multiRunForm job Y, .lt (.var k) job.kTerm]
      [multiRunUniqForm job Y k B .zero] := by
  have hp := job_max_bounds job
  have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
  dsimp only [multiRunUniqForm]
  let x1 := max B NumTerm.zero.maxVar + 1; let x2 := x1 + 1
  refine v0ImpR _ _ ?_
  refine v0BAllIntroBnd x1 job.vTerm _ (x2 + 1)
    (fun a => .bAll x2 job.vTerm
      (.imp (.and (.mem (job.cellIdx (.var k) .zero (.var a)) Y)
                  (.mem (job.cellIdx (.var k) .zero (.var x2)) Y))
        (.eq (.var a) (.var x2))))
    (fun a ha => ⟨fun ρ L _ => evalSub_upd_fresh x1 (t := job.vTerm)
        (by dsimp only [x1]; omega) (.var a) ρ L,
      fun sb => ⟨⟨⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb
        let eR := updateEnv NumTerm.var x2 sb
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + 0) *
            evalSub eL ρ L job.vTerm + (eL x1).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + 0) *
            evalSub eR ρ L job.vTerm + (eR a).evalLen ρ L
        dsimp only [eL, eR] at hS hV ⊢
        rw [hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by omega)]⟩,
       ⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb
        let eR := updateEnv NumTerm.var x2 sb
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + 0) *
            evalSub eL ρ L job.vTerm + (eL x2).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + 0) *
            evalSub eR ρ L job.vTerm + (eR x2).evalLen ρ L
        dsimp only [eL, eR] at hS hV ⊢
        rw [hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega), updateEnv_same]⟩⟩,
       fun ρ L _ => by
        show (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb x1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb x2).evalLen ρ L ↔
          (updateEnv NumTerm.var x2 sb a).evalLen ρ L =
            (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
        rw [updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩⟩)
    fun a ha => ?_
  refine v0BAllIntroBnd x2 job.vTerm _ (a + 1)
    (fun b => .imp (.and (.mem (job.cellIdx (.var k) .zero (.var a)) Y)
                         (.mem (job.cellIdx (.var k) .zero (.var b)) Y))
      (.eq (.var a) (.var b)))
    (fun b hb => ⟨⟨⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh x2 (t := job.sTerm) (by dsimp only [x2, x1]; omega) (.var b) ρ L
      have hV := evalSub_upd_fresh x2 (t := job.vTerm) (by dsimp only [x2, x1]; omega) (.var b) ρ L
      show ((updateEnv NumTerm.var x2 (.var b) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var x2 (.var b)) ρ L job.sTerm + 1) + 0) *
          evalSub (updateEnv NumTerm.var x2 (.var b)) ρ L job.vTerm +
          (updateEnv NumTerm.var x2 (.var b) a).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + 0) * job.vTerm.evalLen ρ L + ρ a
      rw [hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
          updateEnv_ne _ _ (by dsimp only [x2, x1] at ha; omega)]; rfl⟩,
     ⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh x2 (t := job.sTerm) (by dsimp only [x2, x1]; omega) (.var b) ρ L
      have hV := evalSub_upd_fresh x2 (t := job.vTerm) (by dsimp only [x2, x1]; omega) (.var b) ρ L
      show ((updateEnv NumTerm.var x2 (.var b) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var x2 (.var b)) ρ L job.sTerm + 1) + 0) *
          evalSub (updateEnv NumTerm.var x2 (.var b)) ρ L job.vTerm +
          (updateEnv NumTerm.var x2 (.var b) x2).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + 0) * job.vTerm.evalLen ρ L + ρ b
      rw [hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega), updateEnv_same]; rfl⟩⟩,
     fun ρ L _ => by
      show (updateEnv NumTerm.var x2 (.var b) a).evalLen ρ L =
          (updateEnv NumTerm.var x2 (.var b) x2).evalLen ρ L ↔ ρ a = ρ b
      rw [updateEnv_ne _ _ (by dsimp only [x2, x1] at ha; omega), updateEnv_same]; rfl⟩)
    fun b hb => v0ImpR _ _ (v0AndL _ _ ?_)
  have haM : job.maxNumVar + 1 < a := by dsimp only [x2, x1] at ha; omega
  have hbM : job.maxNumVar + 1 < b := by omega
  refine v0Cut1 (job.initAt k a)
    (v0IffMP (.mem (job.cellIdx (.var k) .zero (.var a)) Y) (job.initAt k a)
      (v0WL (v0_multiRun_base job Y k a hk haM) (by v0m))
      (v0W (.ax (.mem (job.cellIdx (.var k) .zero (.var a)) Y)) (by v0m) (by v0m))) ?_
  refine v0Cut1 (job.initAt k b)
    (v0IffMP (.mem (job.cellIdx (.var k) .zero (.var b)) Y) (job.initAt k b)
      (v0WL (v0_multiRun_base job Y k b hk hbM) (by v0m))
      (v0W (.ax (.mem (job.cellIdx (.var k) .zero (.var b)) Y)) (by v0m) (by v0m))) ?_
  exact v0WL (hInitFun k a b (by omega) (by omega) (by omega)) (by v0m)

private def v0_multiRun_unique_pair_step (job : VLJobSpec) (Y k B z a b : Nat)
    (hStepFun : ∀ k u v₁ v₂, job.maxNumVar < k → job.maxNumVar < u →
        job.maxNumVar < v₁ → job.maxNumVar < v₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
        .lt (.var v₁) job.vTerm, .lt (.var v₂) job.vTerm,
        job.stepAt k u v₁, job.stepAt k u v₂] [.eq (.var v₁) (.var v₂)])
    (hk : job.maxNumVar + 1 < k) (hB : max (job.maxNumVar + 2) k ≤ B)
    (hzB : B + 4 < z)
    (ha : max z (max (max B (NumTerm.var z).maxVar + 2)
      (max B (NumTerm.add (.var z) .one).maxVar + 2)) + 1 < a)
    (hb : a < b) :
    let x1 := max B (NumTerm.var z).maxVar + 1
    let x2 := x1 + 1
    V0ExtProof [multiRunForm job Y, .lt (.var k) job.kTerm, .lt (.var z) job.sTerm,
      .lt (.var a) job.vTerm, .lt (.var b) job.vTerm,
      .mem (job.cellIdx (.var k) (.add (.var z) .one) (.var a)) Y,
      .mem (job.cellIdx (.var k) (.add (.var z) .one) (.var b)) Y,
      .bAll x1 job.vTerm (.bAll x2 job.vTerm
        (.imp (.and (.mem (job.cellIdx (.var k) (.var z) (.var x1)) Y)
                    (.mem (job.cellIdx (.var k) (.var z) (.var x2)) Y))
          (.eq (.var x1) (.var x2))))]
      [.eq (.var a) (.var b)] := by
  have hp := job_max_bounds job
  have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
  have hsF := job.sTerm_fresh; have hvF := job.vTerm_fresh
  let x1 := max B (NumTerm.var z).maxVar + 1; let x2 := x1 + 1
  have hzM : job.maxNumVar + 1 < z := by omega
  have haZ : z < a := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) ha
  have haX2 : x2 < a := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_succ _)) ha
  have haM : job.maxNumVar + 1 < a := by omega
  have hbM : job.maxNumVar + 1 < b := by omega
  let rhsA := SigmaB0Form.bEx job.uVar job.vTerm
    (.and (.mem (job.cellIdx (.var k) (.var z) (.var job.uVar)) Y)
      ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var a)))
  let rhsB := SigmaB0Form.bEx job.uVar job.vTerm
    (.and (.mem (job.cellIdx (.var k) (.var z) (.var job.uVar)) Y)
      ((job.step.substNum job.kVar (.var k)).substNum job.vVar (.var b)))
  refine v0Cut1 rhsA
    (v0IffMP (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var a)) Y) rhsA
      (v0WL (v0_multiRun_step job Y k z a hk hzM haM) (by v0m))
      (v0W (.ax (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var a)) Y)) (by v0m) (by v0m))) ?_
  refine v0Cut1 rhsB
    (v0IffMP (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var b)) Y) rhsB
      (v0WL (v0_multiRun_step job Y k z b hk hzM hbM) (by v0m))
      (v0W (.ax (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var b)) Y)) (by v0m) (by v0m))) ?_
  let sK := job.step.substNum job.kVar (.var k)
  refine v0BExElimBnd job.uVar job.vTerm _ (b + 1)
    (fun u2 => .and (.mem (job.cellIdx (.var k) (.var z) (.var u2)) Y) (job.stepAt k u2 b))
    (fun u2 hu2 => ⟨⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
        (Nat.lt_min.mp (Nat.lt_min.mp hsF).2).1 (.var u2) ρ L
      have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
        (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).1 (.var u2) ρ L
      show ((updateEnv NumTerm.var job.uVar (.var u2) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var job.uVar (.var u2)) ρ L job.sTerm + 1) +
            (updateEnv NumTerm.var job.uVar (.var u2) z).evalLen ρ L) *
          evalSub (updateEnv NumTerm.var job.uVar (.var u2)) ρ L job.vTerm +
          (updateEnv NumTerm.var job.uVar (.var u2) job.uVar).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ z) * job.vTerm.evalLen ρ L + ρ u2
      rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
     by
       have hsubV := sameArithShapeEnv_substVar (A := []) job.vVar b sK
         (updateEnv NumTerm.var job.uVar (.var u2))
       rw [updateEnv_ne _ _ (by omega)] at hsubV
       have hsubU := sameArithShapeEnv_substVar (A := []) job.uVar u2 sK
         (updateEnv NumTerm.var job.vVar (.var b))
       rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term (Ne.symm job.vars_distinct.2.2)] at hsubU
       have h3 := sameArithShapeEnv_substVar (A := []) job.vVar b (sK.substNum job.uVar (.var u2))
         NumTerm.var
       exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsubV)
         (sameArithShapeEnv_trans hsubU h3)⟩)
    fun u2 hu2 => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0WL (Γ := rhsA :: [.lt (.var u2) job.vTerm,
      .mem (job.cellIdx (.var k) (.var z) (.var u2)) Y, job.stepAt k u2 b,
      .lt (.var k) job.kTerm, .lt (.var a) job.vTerm, .lt (.var b) job.vTerm,
      .bAll x1 job.vTerm (.bAll x2 job.vTerm
        (.imp (.and (.mem (job.cellIdx (.var k) (.var z) (.var x1)) Y)
                    (.mem (job.cellIdx (.var k) (.var z) (.var x2)) Y))
          (.eq (.var x1) (.var x2))))]) ?_ (by v0m)
  refine v0BExElimBnd job.uVar job.vTerm _ (u2 + 1)
    (fun u1 => .and (.mem (job.cellIdx (.var k) (.var z) (.var u1)) Y) (job.stepAt k u1 a))
    (fun u1 hu1 => ⟨⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh job.uVar (t := job.sTerm)
        (Nat.lt_min.mp (Nat.lt_min.mp hsF).2).1 (.var u1) ρ L
      have hV := evalSub_upd_fresh job.uVar (t := job.vTerm)
        (Nat.lt_min.mp (Nat.lt_min.mp hvF).2).1 (.var u1) ρ L
      show ((updateEnv NumTerm.var job.uVar (.var u1) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var job.uVar (.var u1)) ρ L job.sTerm + 1) +
            (updateEnv NumTerm.var job.uVar (.var u1) z).evalLen ρ L) *
          evalSub (updateEnv NumTerm.var job.uVar (.var u1)) ρ L job.vTerm +
          (updateEnv NumTerm.var job.uVar (.var u1) job.uVar).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ z) * job.vTerm.evalLen ρ L + ρ u1
      rw [hS, hV, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩,
     by
       have hsubV := sameArithShapeEnv_substVar (A := []) job.vVar a sK
         (updateEnv NumTerm.var job.uVar (.var u1))
       rw [updateEnv_ne _ _ (by omega)] at hsubV
       have hsubU := sameArithShapeEnv_substVar (A := []) job.uVar u1 sK
         (updateEnv NumTerm.var job.vVar (.var a))
       rw [updateEnv_ne _ _ (by omega), updateEnv_swap_term (Ne.symm job.vars_distinct.2.2)] at hsubU
       have h3 := sameArithShapeEnv_substVar (A := []) job.vVar a (sK.substNum job.uVar (.var u1))
         NumTerm.var
       exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ hsubV)
         (sameArithShapeEnv_trans hsubU h3)⟩)
    fun u1 hu1 => ?_
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  let mid2 := SigmaB0Form.bAll x2 job.vTerm
    (.imp (.and (.mem (job.cellIdx (.var k) (.var z) (.var u1)) Y)
                (.mem (job.cellIdx (.var k) (.var z) (.var x2)) Y))
      (.eq (.var u1) (.var x2)))
  have hu1u2 : V0ExtProof
      [.bAll x1 job.vTerm (.bAll x2 job.vTerm
          (.imp (.and (.mem (job.cellIdx (.var k) (.var z) (.var x1)) Y)
                      (.mem (job.cellIdx (.var k) (.var z) (.var x2)) Y))
            (.eq (.var x1) (.var x2)))),
       .lt (.var u1) job.vTerm, .lt (.var u2) job.vTerm,
       .mem (job.cellIdx (.var k) (.var z) (.var u1)) Y,
       .mem (job.cellIdx (.var k) (.var z) (.var u2)) Y]
      [.eq (.var u1) (.var u2)] := by
    refine v0BAllUse x1 job.vTerm (.var u1) _ mid2
      ⟨fun ρ L _ => evalSub_upd_fresh x1 (t := job.vTerm) (by dsimp only [x1]; omega) (.var u1) ρ L,
       fun sb => ⟨⟨⟨rfl, fun ρ L _ => by
          let eL := updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb
          let eR := updateEnv NumTerm.var x2 sb
          have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
            dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
          have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
            dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
          show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + (eL z).evalLen ρ L) *
              evalSub eL ρ L job.vTerm + (eL x1).evalLen ρ L =
            ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + (eR z).evalLen ρ L) *
              evalSub eR ρ L job.vTerm + (eR u1).evalLen ρ L
          dsimp only [eL, eR] at hS hV ⊢
          rw [hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [x1, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by omega)]⟩,
        ⟨rfl, fun ρ L _ => by
          let eL := updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb
          let eR := updateEnv NumTerm.var x2 sb
          have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
            dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
          have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
            dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
          show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + (eL z).evalLen ρ L) *
              evalSub eL ρ L job.vTerm + (eL x2).evalLen ρ L =
            ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + (eR z).evalLen ρ L) *
              evalSub eR ρ L job.vTerm + (eR x2).evalLen ρ L
          dsimp only [eL, eR] at hS hV ⊢
          rw [hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [x1, NumTerm.maxVar]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
              updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega), updateEnv_same]⟩⟩,
        fun ρ L _ => by
          show (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb x1).evalLen ρ L =
              (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb x2).evalLen ρ L ↔
            (updateEnv NumTerm.var x2 sb u1).evalLen ρ L =
              (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
          rw [updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by omega), updateEnv_same]⟩⟩
      (v0W (.ax (.lt (.var u1) job.vTerm)) (by v0m) (by v0m)) ?_
    exact v0BAllUse x2 job.vTerm (.var u2) _
      (.imp (.and (.mem (job.cellIdx (.var k) (.var z) (.var u1)) Y)
                  (.mem (job.cellIdx (.var k) (.var z) (.var u2)) Y))
        (.eq (.var u1) (.var u2)))
      ⟨⟨⟨rfl, fun ρ L _ => by
        have hS := evalSub_upd_fresh x2 (t := job.sTerm) (by dsimp only [x2, x1]; omega) (.var u2) ρ L
        have hV := evalSub_upd_fresh x2 (t := job.vTerm) (by dsimp only [x2, x1]; omega) (.var u2) ρ L
        show ((updateEnv NumTerm.var x2 (.var u2) k).evalLen ρ L *
              (evalSub (updateEnv NumTerm.var x2 (.var u2)) ρ L job.sTerm + 1) +
              (updateEnv NumTerm.var x2 (.var u2) z).evalLen ρ L) *
            evalSub (updateEnv NumTerm.var x2 (.var u2)) ρ L job.vTerm +
            (updateEnv NumTerm.var x2 (.var u2) u1).evalLen ρ L =
          (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ z) * job.vTerm.evalLen ρ L + ρ u1
        rw [hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega)]; rfl⟩,
       ⟨rfl, fun ρ L _ => by
        have hS := evalSub_upd_fresh x2 (t := job.sTerm) (by dsimp only [x2, x1]; omega) (.var u2) ρ L
        have hV := evalSub_upd_fresh x2 (t := job.vTerm) (by dsimp only [x2, x1]; omega) (.var u2) ρ L
        show ((updateEnv NumTerm.var x2 (.var u2) k).evalLen ρ L *
              (evalSub (updateEnv NumTerm.var x2 (.var u2)) ρ L job.sTerm + 1) +
              (updateEnv NumTerm.var x2 (.var u2) z).evalLen ρ L) *
            evalSub (updateEnv NumTerm.var x2 (.var u2)) ρ L job.vTerm +
            (updateEnv NumTerm.var x2 (.var u2) x2).evalLen ρ L =
          (ρ k * (job.sTerm.evalLen ρ L + 1) + ρ z) * job.vTerm.evalLen ρ L + ρ u2
        rw [hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega), updateEnv_same]; rfl⟩⟩,
       fun ρ L _ => by
        show (updateEnv NumTerm.var x2 (.var u2) u1).evalLen ρ L =
            (updateEnv NumTerm.var x2 (.var u2) x2).evalLen ρ L ↔ ρ u1 = ρ u2
        rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩
      (v0W (.ax (.lt (.var u2) job.vTerm)) (by v0m) (by v0m))
      (v0ImpL _ _
        (.andR _ _
          (v0W (.ax (.mem (job.cellIdx (.var k) (.var z) (.var u1)) Y)) (by v0m) (by v0m))
          (v0W (.ax (.mem (job.cellIdx (.var k) (.var z) (.var u2)) Y)) (by v0m) (by v0m)))
        (v0W (.ax (.eq (.var u1) (.var u2))) (by v0m) (by v0m)))
  refine v0CutW (.eq (.var u1) (.var u2)) hu1u2 (by v0m) ?_
  refine v0Cut1 (.eq (.var u2) (.var u1))
    (v0Arith1 (.eq (.var u1) (.var u2)) (.eq (.var u2) (.var u1)) rfl rfl fun _ _ h => h.symm) ?_
  refine v0CutW (.eq (.var k) (.var k))
    (v0ArithTrue (.eq (.var k) (.var k)) rfl fun _ _ => by simp [satArithAtom]) (by v0m) ?_
  refine v0CutW (.eq (.var b) (.var b))
    (v0ArithTrue (.eq (.var b) (.var b)) rfl fun _ _ => by simp [satArithAtom]) (by v0m) ?_
  refine v0CutW (job.stepAt k u1 b)
    (job.stepAt_eq k u2 b k u1 b (by omega) (by omega) (by omega) (by omega)) (by v0m) ?_
  exact v0WL (hStepFun k u1 a b (by omega) (by omega) (by omega) (by omega)) (by v0m)

private def v0_multiRun_unique_step (job : VLJobSpec) (Y k B z : Nat)
    (hStepFun : ∀ k u v₁ v₂, job.maxNumVar < k → job.maxNumVar < u →
        job.maxNumVar < v₁ → job.maxNumVar < v₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
        .lt (.var v₁) job.vTerm, .lt (.var v₂) job.vTerm,
        job.stepAt k u v₁, job.stepAt k u v₂] [.eq (.var v₁) (.var v₂)])
    (hk : job.maxNumVar + 1 < k) (hB : max (job.maxNumVar + 2) k ≤ B) (hzB : B + 4 < z) :
    V0ExtProof (multiRunUniqForm job Y k B (.var z) :: [multiRunForm job Y, .lt (.var k) job.kTerm])
      [multiRunUniqForm job Y k B (.add (.var z) .one)] := by
  have hp := job_max_bounds job
  have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
  dsimp only [multiRunUniqForm]
  let x1 := max B (NumTerm.var z).maxVar + 1; let x2 := x1 + 1
  let y1 := max B (NumTerm.add (.var z) .one).maxVar + 1; let y2 := y1 + 1
  refine v0ImpR _ _ (v0SwapL _ _ (v0ImpL _ _
    (v0Arith1 (.le (.add (.var z) .one) job.sTerm) (.le (.var z) job.sTerm) rfl rfl fun ρ L ha => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at ha ⊢; omega) ?_))
  refine v0Cut1 (.lt (.var z) job.sTerm)
    (v0Arith1 (.le (.add (.var z) .one) job.sTerm) (.lt (.var z) job.sTerm) rfl rfl fun ρ L ha => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at ha ⊢; omega) ?_
  refine v0BAllIntroBnd y1 job.vTerm _ (max z (max x2 y2) + 1)
    (fun a => .bAll y2 job.vTerm
      (.imp (.and (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var a)) Y)
                  (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var y2)) Y))
        (.eq (.var a) (.var y2))))
    (fun a ha => ⟨fun ρ L _ => evalSub_upd_fresh y1 (t := job.vTerm)
        (by dsimp only [y1]; omega) (.var a) ρ L,
      fun sb => ⟨⟨⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb
        let eR := updateEnv NumTerm.var y2 sb
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y2, y1]; omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y2, y1]; omega)]
        show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + ((eL z).evalLen ρ L + 1)) *
            evalSub eL ρ L job.vTerm + (eL y1).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + ((eR z).evalLen ρ L + 1)) *
            evalSub eR ρ L job.vTerm + (eR a).evalLen ρ L
        dsimp only [eL, eR] at hS hV ⊢
        rw [hS, hV, updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [y2]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega)]⟩,
       ⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb
        let eR := updateEnv NumTerm.var y2 sb
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y2, y1]; omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y2, y1]; omega)]
        show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + ((eL z).evalLen ρ L + 1)) *
            evalSub eL ρ L job.vTerm + (eL y2).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + ((eR z).evalLen ρ L + 1)) *
            evalSub eR ρ L job.vTerm + (eR y2).evalLen ρ L
        dsimp only [eL, eR] at hS hV ⊢
        rw [hS, hV, updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [y1, NumTerm.maxVar]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
            updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega), updateEnv_same]⟩⟩,
       fun ρ L _ => by
        show (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb y1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb y2).evalLen ρ L ↔
          (updateEnv NumTerm.var y2 sb a).evalLen ρ L =
            (updateEnv NumTerm.var y2 sb y2).evalLen ρ L
        rw [updateEnv_ne _ _ (by dsimp only [y2]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩⟩)
    fun a ha => ?_
  refine v0BAllIntroBnd y2 job.vTerm _ a
    (fun b => .imp (.and (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var a)) Y)
                         (.mem (job.cellIdx (.var k) (.add (.var z) .one) (.var b)) Y))
      (.eq (.var a) (.var b)))
    (fun b hb => ⟨⟨⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh y2 (t := job.sTerm) (by dsimp only [y2, y1]; omega) (.var b) ρ L
      have hV := evalSub_upd_fresh y2 (t := job.vTerm) (by dsimp only [y2, y1]; omega) (.var b) ρ L
      show ((updateEnv NumTerm.var y2 (.var b) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var y2 (.var b)) ρ L job.sTerm + 1) +
            ((updateEnv NumTerm.var y2 (.var b) z).evalLen ρ L + 1)) *
          evalSub (updateEnv NumTerm.var y2 (.var b)) ρ L job.vTerm +
          (updateEnv NumTerm.var y2 (.var b) a).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + (ρ z + 1)) * job.vTerm.evalLen ρ L + ρ a
      rw [hS, hV, updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
          updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
          updateEnv_ne _ _ (by omega)]; rfl⟩,
     ⟨rfl, fun ρ L _ => by
      have hS := evalSub_upd_fresh y2 (t := job.sTerm) (by dsimp only [y2, y1]; omega) (.var b) ρ L
      have hV := evalSub_upd_fresh y2 (t := job.vTerm) (by dsimp only [y2, y1]; omega) (.var b) ρ L
      show ((updateEnv NumTerm.var y2 (.var b) k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var y2 (.var b)) ρ L job.sTerm + 1) +
            ((updateEnv NumTerm.var y2 (.var b) z).evalLen ρ L + 1)) *
          evalSub (updateEnv NumTerm.var y2 (.var b)) ρ L job.vTerm +
          (updateEnv NumTerm.var y2 (.var b) y2).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + (ρ z + 1)) * job.vTerm.evalLen ρ L + ρ b
      rw [hS, hV, updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
          updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega), updateEnv_same]; rfl⟩⟩,
     fun ρ L _ => by
      show (updateEnv NumTerm.var y2 (.var b) a).evalLen ρ L =
          (updateEnv NumTerm.var y2 (.var b) y2).evalLen ρ L ↔ ρ a = ρ b
      rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩)
    (fun b hb => v0ImpR _ _ (v0AndL _ _
      (v0WL (v0_multiRun_unique_pair_step job Y k B z a b hStepFun hk hB hzB ha hb) (by v0m))))

/-- Uniqueness of the state at every step `tTerm ≤ S` for job `k < K` in `multiRunForm`. -/
def v0_multiRun_unique (job : VLJobSpec) (Y k : Nat)
    (hInitFun : ∀ k u₁ u₂, job.maxNumVar < k → job.maxNumVar < u₁ → job.maxNumVar < u₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u₁) job.vTerm, .lt (.var u₂) job.vTerm,
        job.initAt k u₁, job.initAt k u₂] [.eq (.var u₁) (.var u₂)])
    (hStepFun : ∀ k u v₁ v₂, job.maxNumVar < k → job.maxNumVar < u →
        job.maxNumVar < v₁ → job.maxNumVar < v₂ →
      V0ExtProof [.lt (.var k) job.kTerm, .lt (.var u) job.vTerm,
        .lt (.var v₁) job.vTerm, .lt (.var v₂) job.vTerm,
        job.stepAt k u v₁, job.stepAt k u v₂] [.eq (.var v₁) (.var v₂)])
    (hk : job.maxNumVar + 1 < k) (tTerm v₁ v₂ : NumTerm) :
    V0ExtProof [multiRunForm job Y, .lt (.var k) job.kTerm, .le tTerm job.sTerm,
      .lt v₁ job.vTerm, .lt v₂ job.vTerm,
      .mem (job.cellIdx (.var k) tTerm v₁) Y, .mem (job.cellIdx (.var k) tTerm v₂) Y]
      [.eq v₁ v₂] := by
  have hp := job_max_bounds job
  let B := max (max (job.maxNumVar + 2) k) (max tTerm.maxVar (max v₁.maxVar v₂.maxVar))
  have hB : max (job.maxNumVar + 2) k ≤ B := Nat.le_max_left _ _
  have h1 := (Nat.max_le.mp hB).1; have h2 := (Nat.max_le.mp hB).2
  have hBR := Nat.le_max_right (max (job.maxNumVar + 2) k)
    (max tTerm.maxVar (max v₁.maxVar v₂.maxVar))
  have hT_B : tTerm.maxVar ≤ B := Nat.le_trans (Nat.le_max_left _ _) hBR
  have hV1_B : v₁.maxVar ≤ B := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hBR)
  have hV2_B : v₂.maxVar ≤ B := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hBR)
  let Pr := multiRunUniqPred job Y k B hB
  have hind := v0IndPred Pr [multiRunForm job Y, .lt (.var k) job.kTerm] [] tTerm
    (v0_multiRun_unique_base job Y k B hInitFun hk hB)
    (fun z hz => v0_multiRun_unique_step job Y k B z hStepFun hk hB
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz))
  dsimp only [Pr, multiRunUniqPred] at hind
  let x1 := max B tTerm.maxVar + 1; let x2 := x1 + 1
  refine v0CutW (multiRunUniqForm job Y k B tTerm) hind (by v0m) ?_
  dsimp only [multiRunUniqForm]
  refine v0ImpL _ _ (v0W (.ax (.le tTerm job.sTerm)) (by v0m) (by v0m)) ?_
  let mid2 := SigmaB0Form.bAll x2 job.vTerm
    (.imp (.and (.mem (job.cellIdx (.var k) tTerm v₁) Y)
                (.mem (job.cellIdx (.var k) tTerm (.var x2)) Y))
      (.eq v₁ (.var x2)))
  refine v0BAllUse x1 job.vTerm v₁ _ mid2
    ⟨fun ρ L _ => evalSub_upd_fresh x1 (t := job.vTerm) (by dsimp only [x1]; omega) v₁ ρ L,
     fun sb => ⟨⟨⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb
        let eR := updateEnv NumTerm.var x2 sb
        have hT := evalSub_congr_maxVar eL eR ρ L tTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        have hV1 := evalSub_upd_fresh x2 (t := v₁) (by dsimp only [x2, x1]; omega) sb ρ L
        show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + evalSub eL ρ L tTerm) *
            evalSub eL ρ L job.vTerm + (eL x1).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + evalSub eR ρ L tTerm) *
            evalSub eR ρ L job.vTerm + evalSub eR ρ L v₁
        dsimp only [eL, eR] at hT hS hV ⊢
        rw [hT, hS, hV, hV1, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]⟩,
      ⟨rfl, fun ρ L _ => by
        let eL := updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb
        let eR := updateEnv NumTerm.var x2 sb
        have hT := evalSub_congr_maxVar eL eR ρ L tTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        have hS := evalSub_congr_maxVar eL eR ρ L job.sTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        have hV := evalSub_congr_maxVar eL eR ρ L job.vTerm fun y hy => by
          dsimp only [eL, eR]; rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        show ((eL k).evalLen ρ L * (evalSub eL ρ L job.sTerm + 1) + evalSub eL ρ L tTerm) *
            evalSub eL ρ L job.vTerm + (eL x2).evalLen ρ L =
          ((eR k).evalLen ρ L * (evalSub eR ρ L job.sTerm + 1) + evalSub eR ρ L tTerm) *
            evalSub eR ρ L job.vTerm + (eR x2).evalLen ρ L
        dsimp only [eL, eR] at hT hS hV ⊢
        rw [hT, hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
            updateEnv_ne _ _ (by dsimp only [x1]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [x2, x1]; omega), updateEnv_same]⟩⟩,
      fun ρ L _ => by
        have hV1 := evalSub_upd_fresh x2 (t := v₁) (by dsimp only [x2, x1]; omega) sb ρ L
        show (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb x1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb x2).evalLen ρ L ↔
          evalSub (updateEnv NumTerm.var x2 sb) ρ L v₁ = (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
        rw [hV1, updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same,
            updateEnv_same, updateEnv_same]⟩⟩
    (v0W (.ax (.lt v₁ job.vTerm)) (by v0m) (by v0m)) ?_
  exact v0BAllUse x2 job.vTerm v₂ _
    (.imp (.and (.mem (job.cellIdx (.var k) tTerm v₁) Y)
                (.mem (job.cellIdx (.var k) tTerm v₂) Y))
      (.eq v₁ v₂))
    ⟨⟨⟨rfl, fun ρ L _ => by
      have hT := evalSub_upd_fresh x2 (t := tTerm) (by dsimp only [x2, x1]; omega) v₂ ρ L
      have hS := evalSub_upd_fresh x2 (t := job.sTerm) (by dsimp only [x2, x1]; omega) v₂ ρ L
      have hV := evalSub_upd_fresh x2 (t := job.vTerm) (by dsimp only [x2, x1]; omega) v₂ ρ L
      have hV1 := evalSub_upd_fresh x2 (t := v₁) (by dsimp only [x2, x1]; omega) v₂ ρ L
      show ((updateEnv NumTerm.var x2 v₂ k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var x2 v₂) ρ L job.sTerm + 1) +
            evalSub (updateEnv NumTerm.var x2 v₂) ρ L tTerm) *
          evalSub (updateEnv NumTerm.var x2 v₂) ρ L job.vTerm +
          evalSub (updateEnv NumTerm.var x2 v₂) ρ L v₁ =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + tTerm.evalLen ρ L) *
          job.vTerm.evalLen ρ L + v₁.evalLen ρ L
      rw [hT, hS, hV, hV1, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]; rfl⟩,
     ⟨rfl, fun ρ L _ => by
      have hT := evalSub_upd_fresh x2 (t := tTerm) (by dsimp only [x2, x1]; omega) v₂ ρ L
      have hS := evalSub_upd_fresh x2 (t := job.sTerm) (by dsimp only [x2, x1]; omega) v₂ ρ L
      have hV := evalSub_upd_fresh x2 (t := job.vTerm) (by dsimp only [x2, x1]; omega) v₂ ρ L
      show ((updateEnv NumTerm.var x2 v₂ k).evalLen ρ L *
            (evalSub (updateEnv NumTerm.var x2 v₂) ρ L job.sTerm + 1) +
            evalSub (updateEnv NumTerm.var x2 v₂) ρ L tTerm) *
          evalSub (updateEnv NumTerm.var x2 v₂) ρ L job.vTerm +
          (updateEnv NumTerm.var x2 v₂ x2).evalLen ρ L =
        (ρ k * (job.sTerm.evalLen ρ L + 1) + tTerm.evalLen ρ L) *
          job.vTerm.evalLen ρ L + v₂.evalLen ρ L
      rw [hT, hS, hV, updateEnv_ne _ _ (by dsimp only [x2, x1]; omega), updateEnv_same]; rfl⟩⟩,
     fun ρ L _ => by
      have hV1 := evalSub_upd_fresh x2 (t := v₁) (by dsimp only [x2, x1]; omega) v₂ ρ L
      show evalSub (updateEnv NumTerm.var x2 v₂) ρ L v₁ =
          (updateEnv NumTerm.var x2 v₂ x2).evalLen ρ L ↔ v₁.evalLen ρ L = v₂.evalLen ρ L
      rw [hV1, updateEnv_same]⟩
    (v0W (.ax (.lt v₂ job.vTerm)) (by v0m) (by v0m))
    (v0ImpL _ _
      (.andR _ _
        (v0W (.ax (.mem (job.cellIdx (.var k) tTerm v₁) Y)) (by v0m) (by v0m))
        (v0W (.ax (.mem (job.cellIdx (.var k) tTerm v₂) Y)) (by v0m) (by v0m)))
      (v0W (.ax (.eq v₁ v₂)) (by v0m) (by v0m)))

end PNP.VLVNLSecondOrder
