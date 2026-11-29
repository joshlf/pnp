/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 / MIT license as described in the file LICENSE.
-/
import PNP.SecondOrderBoundedArithInclusions

/-!
# Cook–Nguyen Balanced Carry-Save Tree Addition & Syntactic Inclusion `VTC⁰ ⊆ VNC¹`

This module formalizes the carry-save balanced-formula simulation from Cook and Nguyen's *Logical
Foundations of Proof Complexity* (2010, Chapter IX) atop `PNP.SecondOrderBoundedArithCore`,
`PNP.SecondOrderBoundedArithCalculi`, and `PNP.SecondOrderBoundedArithInclusions`:

1. **4-to-2 Carry-Save Adder Verification in `V⁰`:**
   Proves leaf and internal-node invariants across the balanced binary heap evaluated by
   `csaBFVSpec`, showing that each internal heap node `m` compresses the sum + carry pairs of its
   left and right children `2 * m` and `2 * m + 1` in `O(1)` formula depth without ripple carries.
2. **Downward Heap Induction & Root Extraction (`vnc1_derives_numOnes`):**
   Proves by downward `Σ^B_0`-induction over the heap levels that root `m = 1` satisfies
   `A_{1, p} + B_{1, p} = countOnesPrefix X p` for every prefix `0 ≤ p ≤ n`, and extracts the full
   `NUMONES` prefix-sum table via `Σ^B_0`-comprehension inside `VNC¹`.
3. **Syntactic Theory Inclusion `VTC⁰ ⊆ VNC¹` (`vtc0_to_vnc1`):**
   Translates every `VTC0Proof` syntactically into a `VNC1Proof` of the identical sequent.
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence

private theorem v0MemNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h

private theorem v0MemCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'

private theorem v0InHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem v0InTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l := .tail b h

local macro "v0step" : tactic => `(tactic| (first
  | with_reducible rfl
  | with_reducible_and_instances exact v0InHead
  | assumption
  | refine v0InTail ?_))

private def csaNodeInvStepBody (Z X : Nat) (nTerm wTerm mTerm pTerm : NumTerm) : SigmaB0Form :=
  let aTerm := csaATerm nTerm
  let Smp := csaSumBV Z aTerm wTerm mTerm pTerm
  let Smp1 := csaSumBV Z aTerm wTerm mTerm (.add pTerm .one)
  let inHp := inHeapForm aTerm mTerm (.add aTerm pTerm)
  .and (.imp (.neg (.mem pTerm X)) (binEqForm Smp1 Smp wTerm))
    (.and (.imp (.and (.mem pTerm X) (.neg inHp)) (binEqForm Smp1 Smp wTerm))
          (.imp (.and (.mem pTerm X) inHp) (binEqForm Smp1 (binSumBV Smp oneBV) wTerm)))

private def csaNodeInvForm (Z X : Nat) (nTerm wTerm mTerm : NumTerm) : SigmaB0Form :=
  let aTerm := csaATerm nTerm
  let pv := max (csaBase nTerm wTerm) mTerm.maxVar + 1
  .and (binEqForm (csaSumBV Z aTerm wTerm mTerm .zero) zeroBV wTerm)
       (.bAll pv nTerm (csaNodeInvStepBody Z X nTerm wTerm mTerm (.var pv)))

local macro "v0lhs1" : tactic => `(tactic| first | exact v0MemNil | refine v0MemCons ?_ ?_)

local macro "v0m" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm,
    csaABV, csaBBV, csaSumBV, csaChildBV, csaNodeInvForm, csaNodeInvStepBody,
    BitVecForm.bitAt, rowBV, zeroBV, oneBV, xorBV, majBV]
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals (try intro _ _)
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step))

private def v0IffFalseRefl (Γ : List SigmaB0Form) :
    V0ExtProof Γ [SigmaB0Form.iff (.const false) (.const false)] :=
  v0IffR (.const false) (.const false)
    (v0W (.ofV0 .constFalseL) (fun _ h => match h with | .head _ => .head _) (fun _ h => nomatch h))
    (v0W (.ofV0 .constFalseL) (fun _ h => match h with | .head _ => .head _) (fun _ h => nomatch h))

private def v0_bfvUseExpanded (spec : BFVSpec) (Z m j : Nat)
    (hm : bfvBMax spec < m) (hj : bfvBMax spec < j) :
    V0ExtProof [bfvForm spec Z, .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm]
      [.and (.or (.neg (.le spec.aTerm (.var m)))
          (.and (.or (.neg (.mem (bfvCellIdx spec m j) Z)) (bfvSubMJ spec m j spec.leaf))
                (.or (.neg (bfvSubMJ spec m j spec.leaf)) (.mem (bfvCellIdx spec m j) Z))))
        (.or (.neg (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm)))
          (.and (.or (.neg (.mem (bfvCellIdx spec m j) Z)) (bfvNodeMJ spec Z m j))
                (.or (.neg (bfvNodeMJ spec Z m j)) (.mem (bfvCellIdx spec m j) Z))))] :=
  bfvUseForm spec Z m j hm hj

private def v0A1 {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b)
    (hma : a ∈ Γ := by v0m) (hmb : b ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0Arith1 a b ha hb h hma hmb

private def v0A2 {Γ Δ : List SigmaB0Form} (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c)
    (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m) (hmc : c ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0Arith2 a b c ha hb hc h hma hmb hmc

private def v0A3 {Γ Δ : List SigmaB0Form} (a b c d : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hc : c.isArithAtom = true) (hd : d.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c → satArithAtomP ρ L d)
    (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m)
    (hmc : c ∈ Γ := by v0m) (hmd : d ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0Arith3 a b c d ha hb hc hd h hma hmb hmc hmd

private def v0ABot2 {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → False)
    (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0ArithBot2 a b ha hb h hma hmb

private def v0ABot3 {Γ Δ : List SigmaB0Form} (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c → False)
    (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m) (hmc : c ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0ArithBot3 a b c ha hb hc h hma hmb hmc

private theorem sameBVEnv_zeroBV {C : List SigmaB0Form} (s₁ s₂ : Nat → NumTerm) :
    SameBVEnv C s₁ s₂ zeroBV zeroBV :=
  fun _ _ _ _ _ _ _ => rfl

private theorem sameBVEnv_oneBV {C : List SigmaB0Form} (s₁ s₂ : Nat → NumTerm) :
    SameBVEnv C s₁ s₂ oneBV oneBV :=
  fun _ _ _ _ _ _ hk => fun ρ L hC => by
    have hk' := hk ρ L hC
    dsimp only [oneBV, evalSub, NumTerm.evalLen] at hk' ⊢
    rw [hk']

/-! ## Section 1: Syntactic Inclusion `VTC⁰ ⊆ VNC¹` (`NUMONES` from `BFV`) -/

private theorem evalSub_congr (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ (t : NumTerm), (∀ y ≤ t.maxVar, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
      evalSub s₁ ρ L t = evalSub s₂ ρ L t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var x, h => h x (Nat.le_refl x)
  | .add a b, h => congrArg₂ (· + ·)
      (evalSub_congr s₁ s₂ ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_congr s₁ s₂ ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .mul a b, h => congrArg₂ (· * ·)
      (evalSub_congr s₁ s₂ ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_congr s₁ s₂ ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

private theorem sameArithShapeEnv_inHeap (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ m₁ m₂ v₁ v₂ : NumTerm)
    (ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂ (inHeapForm a₁ m₁ v₁) (inHeapForm a₂ m₂ v₂) := by
  let d1 := max a₁.maxVar (max m₁.maxVar v₁.maxVar) + 1
  let d2 := max a₂.maxVar (max m₂.maxVar v₂.maxVar) + 1
  refine ⟨fun ρ L hC => by
      have h := ha ρ L hC; dsimp only [evalSub, NumTerm.evalLen] at h ⊢; rw [h],
    fun sd => ?_⟩
  have hm_d : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ d1 sd) ρ L m₁ = evalSub (updateEnv s₂ d2 sd) ρ L m₂ := fun ρ L hC => by
    rw [evalSub_congr _ s₁ ρ L m₁ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)]),
        evalSub_congr _ s₂ ρ L m₂ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d2]; omega)])]
    exact hm ρ L hC
  have hv_d : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ d1 sd) ρ L v₁ = evalSub (updateEnv s₂ d2 sd) ρ L v₂ := fun ρ L hC => by
    rw [evalSub_congr _ s₁ ρ L v₁ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d1]; omega)]),
        evalSub_congr _ s₂ ρ L v₂ (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [d2]; omega)])]
    exact hv ρ L hC
  exact ⟨sameArithShapeEnv_pow2 C _ _ (.var d1) (.var d2)
      (fun _ _ _ => by dsimp only [d1, d2]; simp [evalSub, updateEnv]),
    ⟨fun ρ L hC => by
       have hm' := hm_d ρ L hC; have hv' := hv_d ρ L hC
       dsimp only [d1, d2, evalSub, NumTerm.evalLen] at hm' hv' ⊢
       rw [hm', hv', updateEnv_same, updateEnv_same],
     fun ρ L hC => by
       have hm' := hm_d ρ L hC; have hv' := hv_d ρ L hC
       dsimp only [d1, d2, evalSub, NumTerm.evalLen] at hm' hv' ⊢
       rw [hm', hv', updateEnv_same, updateEnv_same]⟩⟩

private def schemaSubst3 (b0 b1 b2 : Bool) : PropSchema → PropSchema
  | .const b => .const b
  | .atom 0 => .const b0 | .atom 1 => .const b1 | .atom 2 => .const b2
  | .atom (k + 3) => .atom k
  | .neg a => .neg (schemaSubst3 b0 b1 b2 a)
  | .and a b => .and (schemaSubst3 b0 b1 b2 a) (schemaSubst3 b0 b1 b2 b)
  | .or a b => .or (schemaSubst3 b0 b1 b2 a) (schemaSubst3 b0 b1 b2 b)
  | .imp a b => .imp (schemaSubst3 b0 b1 b2 a) (schemaSubst3 b0 b1 b2 b)
  | .iff a b => .iff (schemaSubst3 b0 b1 b2 a) (schemaSubst3 b0 b1 b2 b)
  | .xorS a b => .xorS (schemaSubst3 b0 b1 b2 a) (schemaSubst3 b0 b1 b2 b)
  | .majS a b c =>
      .majS (schemaSubst3 b0 b1 b2 a) (schemaSubst3 b0 b1 b2 b) (schemaSubst3 b0 b1 b2 c)

private theorem schemaSubst3_toSigmaB0 (b0 b1 b2 : Bool)
    (T0 T1 T2 T3 T4 T5 T6 : SigmaB0Form) :
    ∀ p : PropSchema,
      (schemaSubst3 b0 b1 b2 p).toSigmaB0 (v0EnvOf [T0, T1, T2, T3, T4, T5, T6]) =
        p.toSigmaB0 (v0EnvOf [.const b0, .const b1, .const b2, T0, T1, T2, T3, T4, T5, T6])
  | .const _ | .atom 0 | .atom 1 | .atom 2 => rfl
  | .atom (k + 3) => by rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> rfl
  | .neg a => congrArg SigmaB0Form.neg (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 a)
  | .and a b => congrArg₂ SigmaB0Form.and
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 a)
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 b)
  | .or a b => congrArg₂ SigmaB0Form.or
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 a)
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 b)
  | .imp a b => congrArg₂ SigmaB0Form.imp
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 a)
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 b)
  | .iff a b => congrArg₂ SigmaB0Form.iff
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 a)
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 b)
  | .xorS a b => congrArg₂ SigmaB0Form.xorForm
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 a)
      (schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 b)
  | .majS a b c => by
      dsimp only [schemaSubst3, PropSchema.toSigmaB0]
      rw [schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 a,
          schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 b,
          schemaSubst3_toSigmaB0 b0 b1 b2 T0 T1 T2 T3 T4 T5 T6 c]

private def v0_bfvNodeMJ_eval (spec : BFVSpec) (Z m j : Nat) (Γ : List SigmaB0Form)
    (b0 b1 b2 : Bool) (T0 T1 T2 T3 T4 T5 T6 : SigmaB0Form) (outS : PropSchema)
    (htt : ttValid 7 [] [.iff (schemaSubst3 b0 b1 b2 bfvGateSchema) outS] = true)
    (hg0 : V0ExtProof Γ [(bfvSubMJ spec m j spec.g0).iff (.const b0)])
    (hg1 : V0ExtProof Γ [(bfvSubMJ spec m j spec.g1).iff (.const b1)])
    (hg2 : V0ExtProof Γ [(bfvSubMJ spec m j spec.g2).iff (.const b2)])
    (ht0 : V0ExtProof Γ [(bfvTapMJ spec Z m j 0).iff T0])
    (ht1 : V0ExtProof Γ [(bfvTapMJ spec Z m j 1).iff T1])
    (ht2 : V0ExtProof Γ [(bfvTapMJ spec Z m j 2).iff T2])
    (ht3 : V0ExtProof Γ [(bfvTapMJ spec Z m j 3).iff T3])
    (ht4 : V0ExtProof Γ [(bfvTapMJ spec Z m j 4).iff T4])
    (ht5 : V0ExtProof Γ [(bfvTapMJ spec Z m j 5).iff T5])
    (ht6 : V0ExtProof Γ [(bfvTapMJ spec Z m j 6).iff T6]) :
    V0ExtProof Γ
      [(bfvNodeMJ spec Z m j).iff (outS.toSigmaB0 (v0EnvOf [T0, T1, T2, T3, T4, T5, T6]))] := by
  let envL := v0EnvOf [bfvSubMJ spec m j spec.g0, bfvSubMJ spec m j spec.g1,
    bfvSubMJ spec m j spec.g2, bfvTapMJ spec Z m j 0, bfvTapMJ spec Z m j 1,
    bfvTapMJ spec Z m j 2, bfvTapMJ spec Z m j 3, bfvTapMJ spec Z m j 4,
    bfvTapMJ spec Z m j 5, bfvTapMJ spec Z m j 6]
  let envM := v0EnvOf [.const b0, .const b1, .const b2, T0, T1, T2, T3, T4, T5, T6]
  have hcong : V0ExtProof Γ [(bfvNodeMJ spec Z m j).iff (bfvGateSchema.toSigmaB0 envM)] :=
    v0PropIffCong envL envM Γ (fun k =>
      match k with
      | 0 => hg0 | 1 => hg1 | 2 => hg2
      | 3 => ht0 | 4 => ht1 | 5 => ht2 | 6 => ht3
      | 7 => ht4 | 8 => ht5 | 9 => ht6
      | _ + 10 => v0IffFalseRefl Γ) bfvGateSchema
  have heval : V0ExtProof []
      [((schemaSubst3 b0 b1 b2 bfvGateSchema).toSigmaB0
          (v0EnvOf [T0, T1, T2, T3, T4, T5, T6])).iff
        (outS.toSigmaB0 (v0EnvOf [T0, T1, T2, T3, T4, T5, T6]))] :=
    buildV0ExtTT (v0EnvOf [T0, T1, T2, T3, T4, T5, T6]) 7 []
      [.iff (schemaSubst3 b0 b1 b2 bfvGateSchema) outS] htt
  rw [schemaSubst3_toSigmaB0] at heval
  exact v0Cut1 ((bfvNodeMJ spec Z m j).iff (bfvGateSchema.toSigmaB0 envM)) hcong
    (v0Cut1 ((bfvGateSchema.toSigmaB0 envM).iff
        (outS.toSigmaB0 (v0EnvOf [T0, T1, T2, T3, T4, T5, T6])))
      (v0W heval (by v0m) (by v0m))
      (v0W (v0IffTrans (bfvNodeMJ spec Z m j) (bfvGateSchema.toSigmaB0 envM)
        (outS.toSigmaB0 (v0EnvOf [T0, T1, T2, T3, T4, T5, T6]))) (by v0m) (by v0m)))

private def v0_csa_leaf_B (X Z : Nat) (nTerm wTerm lTerm pTerm : NumTerm) :
    let spec := csaBFVSpec X nTerm wTerm
    let aTerm := csaATerm nTerm
    let mTerm := NumTerm.add aTerm lTerm
    let B := csaBBV Z aTerm wTerm mTerm pTerm
    V0ExtProof [bfvForm spec Z, .lt lTerm aTerm, .lt pTerm aTerm]
      [binEqForm B zeroBV wTerm] := by
  dsimp (config := { failIfUnchanged := false }) only
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  let mTerm := NumTerm.add aTerm lTerm
  let B := csaBBV Z aTerm wTerm mTerm pTerm
  let sv := csaSVar nTerm wTerm; let lv := csaLVar nTerm wTerm
  exact
    v0_binEq_intro B zeroBV wTerm _ [] fun k _ =>
      v0LetVar mTerm (bfvBMax spec) fun m hm =>
        v0LetVar (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var k)) (bfvBMax spec) fun j hj => by
          have hm_b : bfvBMax (csaBFVSpec X nTerm wTerm) < m := by dsimp only [spec] at hm; omega
          have hj_b : bfvBMax (csaBFVSpec X nTerm wTerm) < j := by dsimp only [spec] at hj; omega
          have hm_c := csaBase_lt_of_bfvBMax hm_b
          have hj_c := csaBase_lt_of_bfvBMax hj_b
          let jVal := NumTerm.add (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var k)
          have hm_lt : V0ExtProof [.eq (.var m) mTerm, .lt lTerm aTerm] [.lt (.var m) (bfvTwoA spec)] :=
            v0A2 (.eq (.var m) mTerm) (.lt lTerm aTerm) (.lt (.var m) (bfvTwoA spec)) rfl rfl rfl
              fun ρ L h1 h2 => by
                dsimp only [mTerm, aTerm, bfvTwoA, spec, csaBFVSpec, csaATerm, satArithAtomP,
                  NumTerm.evalLen] at h1 h2 ⊢; omega
          have hm_ge : V0ExtProof [.eq (.var m) mTerm] [.le spec.aTerm (.var m)] :=
            v0A1 (.eq (.var m) mTerm) (.le spec.aTerm (.var m)) rfl rfl fun ρ L h1 => by
              dsimp only [mTerm, aTerm, spec, csaBFVSpec, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hj_lt : V0ExtProof [.eq (.var j) jVal, .lt pTerm aTerm, .lt (.var k) wTerm]
              [.lt (.var j) spec.wTerm] :=
            v0A3 (.eq (.var j) jVal) (.lt pTerm aTerm) (.lt (.var k) wTerm) (.lt (.var j) spec.wTerm)
              rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [jVal, aTerm, spec, csaBFVSpec, csaWBfv, csaTwoA, csaATerm, satArithAtomP,
                  NumTerm.evalLen] at h1 h2 h3 ⊢
                have hm0 := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
                  (show (pTerm.evalLen ρ L + pTerm.evalLen ρ L + 1) + 1 ≤
                    (nTerm.evalLen ρ L + 1) + (nTerm.evalLen ρ L + 1) by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm0; omega
          have hmemB : V0ExtProof [.eq (.var m) mTerm, .eq (.var j) jVal]
              [(SigmaB0Form.mem (bfvCellIdx spec m j) Z).iff (B.bitAt (.var k))] :=
            v0Cut1 (.eq (bfvCellIdx spec m j)
                (.add (.mul (.add (.mul mTerm (.add aTerm aTerm)) (.add (.add pTerm pTerm) .one)) wTerm) (.var k)))
              (v0A2 (.eq (.var m) mTerm) (.eq (.var j) jVal)
                (.eq (bfvCellIdx spec m j)
                  (.add (.mul (.add (.mul mTerm (.add aTerm aTerm)) (.add (.add pTerm pTerm) .one)) wTerm) (.var k)))
                rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [jVal, aTerm, bfvCellIdx, spec, csaBFVSpec, csaWBfv, csaTwoA, csaATerm,
                    satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                  rw [h1, h2]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])
              (v0W (v0_memCong_iff _ _ Z) (by v0m) (by v0m))
          have hleafF : V0ExtProof [.eq (.var j) jVal, .lt (.var k) wTerm]
              [.neg (csaLeafAt X nTerm wTerm (.var m) (.var j))] :=
            .negR _ (v0BExElim sv aTerm _
              (fun s => .bEx lv aTerm (.and (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
                (.and (.eq (.var m) (.add aTerm (.var lv))) (.and (.lt (.var lv) (.var s)) (.mem (.var lv) X)))))
              (fun s hs => by
                have hgj := lt_of_bQuant_fresh hs
                exact csaLeafS_shape X nTerm wTerm m j s hm_c hj_c
                  (by dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega))
              (fun s hs => by
                have hgj := lt_of_bQuant_fresh hs
                have hs_c : csaBase nTerm wTerm + 5 < s := by
                  dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega
                exact v0SwapL _ _ (v0BExElim lv aTerm _
                  (fun l => .and (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
                    (.and (.eq (.var m) (.add aTerm (.var l))) (.and (.lt (.var l) (.var s)) (.mem (.var l) X))))
                  (fun l _ => csaLeafL_shape X nTerm wTerm m j s l hm_c hj_c hs_c)
                  (fun l _ => v0SwapL _ _ (v0AndL _ _
                    (v0ABot3 (.eq (.var j) jVal)
                      (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
                      (.lt (.var k) wTerm) rfl rfl rfl fun ρ L h1 h2 h3 => by
                        dsimp only [jVal, satArithAtomP, NumTerm.evalLen] at h1 h2 h3
                        by_cases hsp : ρ s ≤ pTerm.evalLen ρ L
                        · have hm0 := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
                            (show (ρ s + ρ s) + 1 ≤ pTerm.evalLen ρ L + pTerm.evalLen ρ L + 1 by omega)
                          rw [Nat.add_mul, Nat.one_mul] at hm0; omega
                        · have hm0 := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
                            (show (pTerm.evalLen ρ L + pTerm.evalLen ρ L + 1) + 1 ≤ ρ s + ρ s by omega)
                          rw [Nat.add_mul, Nat.one_mul] at hm0; omega))))))
          exact v0Cut1 (.lt (.var m) (bfvTwoA spec)) (v0W hm_lt (by v0m) (by v0m))
            (v0Cut1 (.le spec.aTerm (.var m)) (v0W hm_ge (by v0m) (by v0m))
              (v0Cut1 (.lt (.var j) spec.wTerm) (v0W hj_lt (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_bfvUseExpanded spec Z m j hm_b hj_b) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_csaLeafMJ X nTerm wTerm m j hm_b hj_b) (by v0m) (by v0m))
                    (v0Cut1 _ (v0W hmemB (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hleafF (by v0m) (by v0m))
                        (v0W (buildV0ExtTT (v0EnvOf [.le spec.aTerm (.var m), .mem (bfvCellIdx spec m j) Z,
                            bfvSubMJ spec m j spec.leaf, .and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm),
                            bfvNodeMJ spec Z m j, csaLeafAt X nTerm wTerm (.var m) (.var j),
                            B.bitAt (.var k)]) 7
                          [.atom 0, .and (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
                            (.imp (.atom 3) (.iff (.atom 1) (.atom 4))),
                           .iff (.atom 2) (.atom 5), .iff (.atom 1) (.atom 6), .neg (.atom 5)]
                          [.iff (.atom 6) (.const false)] rfl) (by v0m) (by v0m))))))))
private def v0_csa_leaf_Abit (X Z : Nat) (nTerm wTerm lTerm pTerm : NumTerm) (k : Nat) :
    let spec := csaBFVSpec X nTerm wTerm
    let aTerm := csaATerm nTerm
    let mTerm := NumTerm.add aTerm lTerm
    let A := csaABV Z aTerm wTerm mTerm pTerm
    V0ExtProof [.lt (.var k) wTerm, bfvForm spec Z, .lt lTerm aTerm, .lt pTerm aTerm]
      [(A.bitAt (.var k)).iff
        (.and (.eq (.var k) .zero) (.and (.lt lTerm pTerm) (.mem lTerm X)))] := by
  dsimp (config := { failIfUnchanged := false }) only
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  let mTerm := NumTerm.add aTerm lTerm
  let A := csaABV Z aTerm wTerm mTerm pTerm
  let sv := csaSVar nTerm wTerm; let lv := csaLVar nTerm wTerm
  exact
    v0LetVar mTerm (bfvBMax spec) fun m hm =>
      v0LetVar (.add (.mul (.add pTerm pTerm) wTerm) (.var k)) (bfvBMax spec) fun j hj => by
        have hm_b : bfvBMax (csaBFVSpec X nTerm wTerm) < m := by dsimp only [spec] at hm; omega
        have hj_b : bfvBMax (csaBFVSpec X nTerm wTerm) < j := by dsimp only [spec] at hj; omega
        have hm_c := csaBase_lt_of_bfvBMax hm_b
        have hj_c := csaBase_lt_of_bfvBMax hj_b
        let jVal := NumTerm.add (.mul (.add pTerm pTerm) wTerm) (.var k)
        have hm_lt : V0ExtProof [.eq (.var m) mTerm, .lt lTerm aTerm] [.lt (.var m) (bfvTwoA spec)] :=
          v0A2 (.eq (.var m) mTerm) (.lt lTerm aTerm) (.lt (.var m) (bfvTwoA spec)) rfl rfl rfl
            fun ρ L h1 h2 => by
              dsimp only [mTerm, aTerm, bfvTwoA, spec, csaBFVSpec, csaATerm, satArithAtomP,
                NumTerm.evalLen] at h1 h2 ⊢; omega
        have hm_ge : V0ExtProof [.eq (.var m) mTerm] [.le spec.aTerm (.var m)] :=
          v0A1 (.eq (.var m) mTerm) (.le spec.aTerm (.var m)) rfl rfl fun ρ L h1 => by
            dsimp only [mTerm, aTerm, spec, csaBFVSpec, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hj_lt : V0ExtProof [.eq (.var j) jVal, .lt pTerm aTerm, .lt (.var k) wTerm]
            [.lt (.var j) spec.wTerm] :=
          v0A3 (.eq (.var j) jVal) (.lt pTerm aTerm) (.lt (.var k) wTerm) (.lt (.var j) spec.wTerm)
            rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
              dsimp only [jVal, aTerm, spec, csaBFVSpec, csaWBfv, csaTwoA, csaATerm, satArithAtomP,
                NumTerm.evalLen] at h1 h2 h3 ⊢
              have hm0 := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
                (show (pTerm.evalLen ρ L + pTerm.evalLen ρ L) + 1 ≤
                  (nTerm.evalLen ρ L + 1) + (nTerm.evalLen ρ L + 1) by omega)
              rw [Nat.add_mul, Nat.one_mul] at hm0; omega
        have hmemA : V0ExtProof [.eq (.var m) mTerm, .eq (.var j) jVal]
            [(SigmaB0Form.mem (bfvCellIdx spec m j) Z).iff (A.bitAt (.var k))] :=
          v0Cut1 (.eq (bfvCellIdx spec m j)
              (.add (.mul (.add (.mul mTerm (.add aTerm aTerm)) (.add pTerm pTerm)) wTerm) (.var k)))
            (v0A2 (.eq (.var m) mTerm) (.eq (.var j) jVal)
              (.eq (bfvCellIdx spec m j)
                (.add (.mul (.add (.mul mTerm (.add aTerm aTerm)) (.add pTerm pTerm)) wTerm) (.var k)))
              rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [jVal, aTerm, bfvCellIdx, spec, csaBFVSpec, csaWBfv, csaTwoA, csaATerm,
                  satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                rw [h1, h2]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])
            (v0W (v0_memCong_iff _ _ Z) (by v0m) (by v0m))
        have hleafIff : V0ExtProof [.eq (.var m) mTerm, .eq (.var j) jVal,
            .lt lTerm aTerm, .lt pTerm aTerm, .lt (.var k) wTerm]
            [(csaLeafAt X nTerm wTerm (.var m) (.var j)).iff
              (.and (.eq (.var k) .zero) (.and (.lt lTerm pTerm) (.mem lTerm X)))] := by
          refine v0IffR _ _ ?_ ?_
          · exact v0BExElim sv aTerm _
              (fun s => .bEx lv aTerm (.and (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
                (.and (.eq (.var m) (.add aTerm (.var lv))) (.and (.lt (.var lv) (.var s)) (.mem (.var lv) X)))))
              (fun s hs => by
                have hgj := lt_of_bQuant_fresh hs
                exact csaLeafS_shape X nTerm wTerm m j s hm_c hj_c
                  (by dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega))
              (fun s hs => by
                have hgj := lt_of_bQuant_fresh hs
                have hs_c : csaBase nTerm wTerm + 5 < s := by
                  dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega
                exact v0SwapL _ _ (v0BExElim lv aTerm _
                  (fun l => .and (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
                    (.and (.eq (.var m) (.add aTerm (.var l))) (.and (.lt (.var l) (.var s)) (.mem (.var l) X))))
                  (fun l _ => csaLeafL_shape X nTerm wTerm m j s l hm_c hj_c hs_c)
                  (fun l _ => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
                    (v0Cut1 (.and (.eq (.var s) pTerm) (.eq (.var k) .zero))
                      (v0Cut1 (.eq (.add (.mul (.add (.var s) (.var s)) wTerm) .zero)
                          (.add (.mul (.add pTerm pTerm) wTerm) (.var k)))
                        (v0A2 (.eq (.var j) (.mul (.add (.var s) (.var s)) wTerm))
                          (.eq (.var j) jVal)
                          (.eq (.add (.mul (.add (.var s) (.var s)) wTerm) .zero)
                            (.add (.mul (.add pTerm pTerm) wTerm) (.var k)))
                          rfl rfl rfl fun ρ L h1 h2 => by
                            dsimp only [jVal, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                        (v0Cut1 (.lt .zero wTerm)
                          (v0A1 (.lt (.var k) wTerm) (.lt .zero wTerm) rfl rfl fun ρ L h1 => by
                            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                          (v0Cut1 (.and (.eq (.add (.var s) (.var s)) (.add pTerm pTerm)) (.eq .zero (.var k)))
                            (v0W (v0_divMod_unique (.add (.var s) (.var s)) .zero (.add pTerm pTerm) (.var k) wTerm)
                              (by v0m) (by v0m))
                            (v0AndL _ _ (.andR _ _
                              (v0A1 (.eq (.add (.var s) (.var s)) (.add pTerm pTerm)) (.eq (.var s) pTerm)
                                rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                              (v0A1 (.eq .zero (.var k)) (.eq (.var k) .zero) rfl rfl fun _ _ h1 => h1.symm))))))
                      (v0AndL _ _
                        (v0Cut1 (.eq (.var l) lTerm)
                          (v0A2 (.eq (.var m) mTerm) (.eq (.var m) (.add aTerm (.var l)))
                            (.eq (.var l) lTerm) rfl rfl rfl fun ρ L h1 h2 => by
                              dsimp only [mTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                          (.andR _ _ (v0W (.ax (.eq (.var k) .zero)) (by v0m) (by v0m))
                            (.andR _ _
                              (v0A3 (.eq (.var l) lTerm) (.eq (.var s) pTerm) (.lt (.var l) (.var s))
                                (.lt lTerm pTerm) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
                              (v0W (.basicMemCong (.var l) lTerm X) (by v0m) (by v0m)))))))))))))))
          · refine v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ ?_))
            exact v0LetVar pTerm (csaBase nTerm wTerm + 5) fun pv hpv =>
              v0LetVar lTerm (csaBase nTerm wTerm + 5) fun qv hqv =>
                v0BExWit sv aTerm (.var pv) _
                  (.bEx lv aTerm (.and (.eq (.var j) (.mul (.add (.var pv) (.var pv)) wTerm))
                    (.and (.eq (.var m) (.add aTerm (.var lv))) (.and (.lt (.var lv) (.var pv)) (.mem (.var lv) X)))))
                  (csaLeafS_shape X nTerm wTerm m j pv hm_c hj_c (by omega))
                  (v0A2 (.eq (.var pv) pTerm) (.lt pTerm aTerm) (.lt (.var pv) aTerm)
                    rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                  (v0BExWit lv aTerm (.var qv) _
                    (.and (.eq (.var j) (.mul (.add (.var pv) (.var pv)) wTerm))
                      (.and (.eq (.var m) (.add aTerm (.var qv)))
                        (.and (.lt (.var qv) (.var pv)) (.mem (.var qv) X))))
                    (csaLeafL_shape X nTerm wTerm m j pv qv hm_c hj_c (by omega))
                    (v0A2 (.eq (.var qv) lTerm) (.lt lTerm aTerm) (.lt (.var qv) aTerm)
                      rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                    (.andR _ _
                      (v0A3 (.eq (.var pv) pTerm) (.eq (.var k) .zero) (.eq (.var j) jVal)
                        (.eq (.var j) (.mul (.add (.var pv) (.var pv)) wTerm)) rfl rfl rfl rfl
                        fun ρ L h1 h2 h3 => by
                          dsimp only [jVal, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h3, h2, ← h1]; omega)
                      (.andR _ _
                        (v0A2 (.eq (.var qv) lTerm) (.eq (.var m) mTerm)
                          (.eq (.var m) (.add aTerm (.var qv))) rfl rfl rfl fun ρ L h1 h2 => by
                            dsimp only [mTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])
                        (.andR _ _
                          (v0A3 (.eq (.var qv) lTerm) (.eq (.var pv) pTerm) (.lt lTerm pTerm)
                            (.lt (.var qv) (.var pv)) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
                          (v0Cut1 (.eq lTerm (.var qv))
                            (v0A1 (.eq (.var qv) lTerm) (.eq lTerm (.var qv)) rfl rfl fun _ _ h => h.symm)
                            (v0W (.basicMemCong lTerm (.var qv) X) (by v0m) (by v0m)))))))
        exact v0Cut1 (.lt (.var m) (bfvTwoA spec)) (v0W hm_lt (by v0m) (by v0m))
          (v0Cut1 (.le spec.aTerm (.var m)) (v0W hm_ge (by v0m) (by v0m))
            (v0Cut1 (.lt (.var j) spec.wTerm) (v0W hj_lt (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_bfvUseExpanded spec Z m j hm_b hj_b) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_csaLeafMJ X nTerm wTerm m j hm_b hj_b) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hmemA (by v0m) (by v0m))
                    (v0Cut1 _ (v0W hleafIff (by v0m) (by v0m))
                      (v0W (buildV0ExtTT (v0EnvOf [.le spec.aTerm (.var m), .mem (bfvCellIdx spec m j) Z,
                          bfvSubMJ spec m j spec.leaf, .and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm),
                          bfvNodeMJ spec Z m j, csaLeafAt X nTerm wTerm (.var m) (.var j),
                          A.bitAt (.var k), .and (.eq (.var k) .zero) (.and (.lt lTerm pTerm) (.mem lTerm X))]) 8
                        [.atom 0, .and (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
                          (.imp (.atom 3) (.iff (.atom 1) (.atom 4))),
                         .iff (.atom 2) (.atom 5), .iff (.atom 1) (.atom 6), .iff (.atom 5) (.atom 7)]
                        [.iff (.atom 6) (.atom 7)] rfl) (by v0m) (by v0m))))))))
private def v0_csa_leaf_sum (X Z : Nat) (nTerm wTerm lTerm pTerm : NumTerm) :
    let spec := csaBFVSpec X nTerm wTerm
    let aTerm := csaATerm nTerm
    let mTerm := NumTerm.add aTerm lTerm
    let S := csaSumBV Z aTerm wTerm mTerm pTerm
    V0ExtProof [bfvForm spec Z, .lt lTerm aTerm, .lt pTerm aTerm]
      [.and (.imp (.neg (.and (.lt lTerm pTerm) (.mem lTerm X))) (binEqForm S zeroBV wTerm))
            (.imp (.and (.lt lTerm pTerm) (.mem lTerm X)) (binEqForm S oneBV wTerm))] := by
  dsimp (config := { failIfUnchanged := false }) only
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  let mTerm := NumTerm.add aTerm lTerm
  let A := csaABV Z aTerm wTerm mTerm pTerm
  let B := csaBBV Z aTerm wTerm mTerm pTerm
  refine v0Cut1 (binEqForm B zeroBV wTerm) (v0_csa_leaf_B X Z nTerm wTerm lTerm pTerm)
    (.andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ ?_))
  · have hA0 : V0ExtProof [.neg (.and (.lt lTerm pTerm) (.mem lTerm X)),
        binEqForm B zeroBV wTerm, bfvForm spec Z, .lt lTerm aTerm, .lt pTerm aTerm]
        [binEqForm A zeroBV wTerm] :=
      v0_binEq_intro A zeroBV wTerm _ [] fun k _ =>
        v0Cut1 _ (v0W (v0_csa_leaf_Abit X Z nTerm wTerm lTerm pTerm k) (by v0m) (by v0m))
          (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var k), .eq (.var k) .zero,
              .and (.lt lTerm pTerm) (.mem lTerm X)]) 3
            [.neg (.atom 2), .iff (.atom 0) (.and (.atom 1) (.atom 2))]
            [.iff (.atom 0) (.const false)] rfl) (by v0m) (by v0m))
    exact v0Cut1 (binEqForm A zeroBV wTerm) hA0
      (v0Cut1 (binEqForm (binSumBV A B) (binSumBV zeroBV zeroBV) wTerm)
        (v0W (v0_binEq_binSum_congr A zeroBV B zeroBV wTerm) (by v0m) (by v0m))
        (v0Cut1 (binEqForm (binSumBV zeroBV zeroBV) zeroBV wTerm)
          (v0W (v0_binSum_zero zeroBV wTerm) (by v0m) (by v0m))
          (v0W (v0_binEq_trans (binSumBV A B) (binSumBV zeroBV zeroBV) zeroBV wTerm)
            (by v0m) (by v0m))))
  · have hA1 : V0ExtProof [.and (.lt lTerm pTerm) (.mem lTerm X),
        binEqForm B zeroBV wTerm, bfvForm spec Z, .lt lTerm aTerm, .lt pTerm aTerm]
        [binEqForm A oneBV wTerm] :=
      v0_binEq_intro A oneBV wTerm _ [] fun k _ =>
        v0Cut1 _ (v0W (v0_csa_leaf_Abit X Z nTerm wTerm lTerm pTerm k) (by v0m) (by v0m))
          (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var k), .eq (.var k) .zero,
              .and (.lt lTerm pTerm) (.mem lTerm X)]) 3
            [.atom 2, .iff (.atom 0) (.and (.atom 1) (.atom 2))]
            [.iff (.atom 0) (.atom 1)] rfl) (by v0m) (by v0m))
    exact v0Cut1 (binEqForm A oneBV wTerm) hA1
      (v0Cut1 (binEqForm (binSumBV A B) (binSumBV oneBV zeroBV) wTerm)
        (v0W (v0_binEq_binSum_congr A oneBV B zeroBV wTerm) (by v0m) (by v0m))
        (v0Cut1 (binEqForm (binSumBV oneBV zeroBV) oneBV wTerm)
          (v0W (v0_binSum_zero oneBV wTerm) (by v0m) (by v0m))
          (v0W (v0_binEq_trans (binSumBV A B) (binSumBV oneBV zeroBV) oneBV wTerm)
            (by v0m) (by v0m))))

private def v0_shift1_at_one_add (M : BitVecForm) (k u : Nat) :
    V0ExtProof [.eq (.var k) (.add .one (.var u))]
      [((shift1BV M).bitAt (.var k)).iff (M.bitAt (.var u))] :=
  v0Cut1 (.eq (.var k) (.add (.var u) .one))
    (v0A1 (.eq (.var k) (.add .one (.var u))) (.eq (.var k) (.add (.var u) .one)) rfl rfl
      fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
    (v0Cut1 (((shift1BV M).bitAt (.var k)).iff ((shift1BV M).bitAt (.add (.var u) .one)))
      (v0IffR _ _
        (v0W (v0BitAtEq (shift1BV M) (.var k) (.add (.var u) .one)) (by v0m) (by v0m))
        (v0Cut1 (.eq (.add (.var u) .one) (.var k))
          (v0A1 (.eq (.var k) (.add (.var u) .one)) (.eq (.add (.var u) .one) (.var k))
            rfl rfl fun _ _ h => h.symm)
          (v0W (v0BitAtEq (shift1BV M) (.add (.var u) .one) (.var k)) (by v0m) (by v0m))))
      (v0Cut1 _ (v0W (v0_shift1_succ M (.var u)) (by v0m) (by v0m))
        (v0W (v0IffTrans ((shift1BV M).bitAt (.var k))
          ((shift1BV M).bitAt (.add (.var u) .one)) (M.bitAt (.var u))) (by v0m) (by v0m))))

private def v0_csa_internal_A (X Z : Nat) (nTerm wTerm mTerm pTerm : NumTerm) :
    let spec := csaBFVSpec X nTerm wTerm
    let aTerm := csaATerm nTerm
    let X0 := csaChildBV Z aTerm wTerm mTerm pTerm 0
    let X1 := csaChildBV Z aTerm wTerm mTerm pTerm 1
    let X2 := csaChildBV Z aTerm wTerm mTerm pTerm 2
    let X3 := csaChildBV Z aTerm wTerm mTerm pTerm 3
    let S1 := xorBV (xorBV X0 X1) X2
    let M1 := shift1BV (majBV X0 X1 X2)
    let A := csaABV Z aTerm wTerm mTerm pTerm
    V0ExtProof [bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm, .lt pTerm aTerm]
      [binEqForm A (xorBV (xorBV S1 M1) X3) wTerm] := by
  dsimp (config := { failIfUnchanged := false }) only
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  let X0 := csaChildBV Z aTerm wTerm mTerm pTerm 0
  let X1 := csaChildBV Z aTerm wTerm mTerm pTerm 1
  let X2 := csaChildBV Z aTerm wTerm mTerm pTerm 2
  let X3 := csaChildBV Z aTerm wTerm mTerm pTerm 3
  let S1 := xorBV (xorBV X0 X1) X2
  let M0 := majBV X0 X1 X2
  let M1 := shift1BV M0
  let A := csaABV Z aTerm wTerm mTerm pTerm
  exact
    v0_binEq_intro A (xorBV (xorBV S1 M1) X3) wTerm _ [] fun k _ =>
      v0LetVar mTerm (bfvBMax spec) fun m hm =>
        v0LetVar (.add (.mul (.add pTerm pTerm) wTerm) (.var k)) (bfvBMax spec) fun j hj => by
          have hm_b : bfvBMax (csaBFVSpec X nTerm wTerm) < m := by dsimp only [spec] at hm; omega
          have hj_b : bfvBMax (csaBFVSpec X nTerm wTerm) < j := by dsimp only [spec] at hj; omega
          have hj_c := csaBase_lt_of_bfvBMax hj_b
          let jVal := NumTerm.add (.mul (.add pTerm pTerm) wTerm) (.var k)
          have hm_lt2 : V0ExtProof [.eq (.var m) mTerm, .lt mTerm aTerm] [.lt (.var m) (bfvTwoA spec)] :=
            v0A2 (.eq (.var m) mTerm) (.lt mTerm aTerm) (.lt (.var m) (bfvTwoA spec)) rfl rfl rfl
              fun ρ L h1 h2 => by
                dsimp only [aTerm, bfvTwoA, spec, csaBFVSpec, csaATerm, satArithAtomP, NumTerm.evalLen]
                  at h1 h2 ⊢; omega
          have hm_int : V0ExtProof [.eq (.var m) mTerm, .lt .zero mTerm, .lt mTerm aTerm]
              [.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm)] :=
            .andR _ _
              (v0A2 (.eq (.var m) mTerm) (.lt .zero mTerm) (.lt .zero (.var m)) rfl rfl rfl
                fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (v0A2 (.eq (.var m) mTerm) (.lt mTerm aTerm) (.lt (.var m) spec.aTerm) rfl rfl rfl
                fun ρ L h1 h2 => by
                  dsimp only [aTerm, spec, csaBFVSpec, csaATerm, satArithAtomP, NumTerm.evalLen]
                    at h1 h2 ⊢; omega)
          have hj_lt : V0ExtProof [.eq (.var j) jVal, .lt pTerm aTerm, .lt (.var k) wTerm]
              [.lt (.var j) spec.wTerm] :=
            v0A3 (.eq (.var j) jVal) (.lt pTerm aTerm) (.lt (.var k) wTerm) (.lt (.var j) spec.wTerm)
              rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [jVal, aTerm, spec, csaBFVSpec, csaWBfv, csaTwoA, csaATerm, satArithAtomP,
                  NumTerm.evalLen] at h1 h2 h3 ⊢
                have hm0 := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
                  (show (pTerm.evalLen ρ L + pTerm.evalLen ρ L) + 1 ≤
                    (nTerm.evalLen ρ L + 1) + (nTerm.evalLen ρ L + 1) by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm0; omega
          have hmemA : V0ExtProof [.eq (.var m) mTerm, .eq (.var j) jVal]
              [(SigmaB0Form.mem (bfvCellIdx spec m j) Z).iff (A.bitAt (.var k))] :=
            v0Cut1 (.eq (bfvCellIdx spec m j)
                (.add (.mul (.add (.mul mTerm (.add aTerm aTerm)) (.add pTerm pTerm)) wTerm) (.var k)))
              (v0A2 (.eq (.var m) mTerm) (.eq (.var j) jVal)
                (.eq (bfvCellIdx spec m j)
                  (.add (.mul (.add (.mul mTerm (.add aTerm aTerm)) (.add pTerm pTerm)) wTerm) (.var k)))
                rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [jVal, aTerm, bfvCellIdx, spec, csaBFVSpec, csaWBfv, csaTwoA, csaATerm,
                    satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                  rw [h1, h2]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])
              (v0W (v0_memCong_iff _ _ Z) (by v0m) (by v0m))
          let Γe : List SigmaB0Form :=
            [.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm),
             .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm,
             .neg (csaOddAt nTerm wTerm (.var j)),
             .eq (.var j) jVal, .eq (.var m) mTerm,
             .lt (.var k) wTerm, bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm, .lt pTerm aTerm]
          have hgMJ := v0_csaGateMJ X nTerm wTerm m j hm_b hj_b
          have hg0F : V0ExtProof Γe [(bfvSubMJ spec m j spec.g0).iff (.const false)] :=
            v0Cut1 _ (v0W hgMJ.1 (by v0m) (by v0m))
              (v0W (buildV0ExtTT (v0EnvOf [bfvSubMJ spec m j spec.g0, csaOddAt nTerm wTerm (.var j)]) 2
                [.neg (.atom 1), .iff (.atom 0) (.atom 1)] [.iff (.atom 0) (.const false)] rfl)
                (by v0m) (by v0m))
          have hg1F : V0ExtProof Γe [(bfvSubMJ spec m j spec.g1).iff (.const false)] :=
            v0Cut1 _ (v0W hgMJ.2.1 (by v0m) (by v0m))
              (v0W (buildV0ExtTT (v0EnvOf [bfvSubMJ spec m j spec.g1, csaOddAt nTerm wTerm (.var j),
                  csaRemGe1At nTerm wTerm (.var j)]) 3
                [.neg (.atom 1), .iff (.atom 0) (.and (.atom 1) (.neg (.atom 2)))]
                [.iff (.atom 0) (.const false)] rfl) (by v0m) (by v0m))
          have hg2T : V0ExtProof Γe [(bfvSubMJ spec m j spec.g2).iff (.const true)] :=
            v0W hgMJ.2.2 (by v0m) (by v0m)
          have htapLo : ∀ (r : Fin 7) (q : Fin 4), r.1 = q.1 →
              V0ExtProof Γe [(bfvTapMJ spec Z m j r).iff ((csaChildBV Z aTerm wTerm mTerm pTerm q).bitAt (.var k))] :=
            fun r q hrq => by
              have hr4 : r.1 < 4 := by omega
              let dT := csaChildTarget nTerm wTerm pTerm (.var k) q
              have hch := v0_csa_child_mem_iff X Z nTerm wTerm mTerm pTerm (.var k) m q
              have hc0 : V0ExtProof Γe [csaC0At nTerm wTerm (.var j) r] := by
                dsimp only [csaC0At]; simp only [hr4, ↓reduceIte]
                exact v0W (.ax (.neg (csaOddAt nTerm wTerm (.var j)))) (by v0m) (by v0m)
              have hnc1 : V0ExtProof Γe [.neg (csaC1At nTerm wTerm (.var j) r)] := by
                dsimp only [csaC1At]; simp only [hr4, ↓reduceIte]
                exact v0W (buildV0ExtTT (v0EnvOf [csaOddAt nTerm wTerm (.var j)]) 1
                  [.neg (.atom 0)] [.neg (.atom 0)] rfl) (by v0m) (by v0m)
              have heqR : V0ExtProof Γe [.eq (.add dT (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r)] :=
                v0A1 (.eq (.var j) jVal)
                  (.eq (.add dT (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r)) rfl rfl
                  (fun ρ L h1 => by
                    rcases r with ⟨rv, hrv⟩; rcases q with ⟨qv, hqv⟩; dsimp only at hrq; subst hrq
                    dsimp only [satArithAtomP, NumTerm.evalLen] at h1
                    have hq4 : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 := by omega
                    rcases hq4 with rfl | rfl | rfl | rfl <;>
                      (simp [dT, jVal, csaChildTarget, csaOff0, csaRhsAt, satArithAtomP, NumTerm.evalLen,
                        h1, Nat.add_mul]; try omega))
                  (by v0m)
              exact v0Cut1 _ (v0W hch (by v0m) (by v0m))
                (v0AndL _ _
                  (v0Cut1 _ (v0_csaTap_match0 X Z nTerm wTerm m j r dT _ hm_b hj_b
                      (v0W hc0 (by v0m) (by v0m)) (v0W hnc1 (by v0m) (by v0m))
                      (v0W (.ax (.lt dT (bfvTwoW spec))) (by v0m) (by v0m))
                      (v0W heqR (by v0m) (by v0m)))
                    (v0W (v0IffTrans (bfvTapMJ spec Z m j r)
                      (.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT) Z)
                      ((csaChildBV Z aTerm wTerm mTerm pTerm q).bitAt (.var k)))
                      (by v0m) (by v0m))))
          have hNodeIff : V0ExtProof Γe
              [(bfvNodeMJ spec Z m j).iff ((xorBV (xorBV S1 M1) X3).bitAt (.var k))] :=
            v0ArithOr (.eq (.var k) .zero) (.lt .zero (.var k)) rfl rfl
              (fun ρ _ => by
                dsimp only [satArithAtom, NumTerm.evalLen]
                by_cases h0 : ρ k = 0; left; exact decide_eq_true h0; right; exact decide_eq_true (by omega))
              (by
                have hnrem1 : V0ExtProof (.eq (.var k) .zero :: Γe) [.neg (csaRemGe1At nTerm wTerm (.var j))] :=
                  v0Cut1 (.eq (.var j) (.add (.mul (.add pTerm pTerm) wTerm) .zero))
                    (v0A2 (.eq (.var k) .zero) (.eq (.var j) jVal)
                      (.eq (.var j) (.add (.mul (.add pTerm pTerm) wTerm) .zero)) rfl rfl rfl
                      (fun ρ L h1 h2 => by dsimp only [jVal, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                      (by v0m) (by v0m))
                    (v0Cut1 (.lt (.add pTerm pTerm) (csaTwoA nTerm))
                      (v0A1 (.lt pTerm aTerm) (.lt (.add pTerm pTerm) (csaTwoA nTerm)) rfl rfl
                        (fun ρ L h1 => by
                          dsimp only [csaTwoA, aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                        (by v0m))
                      (v0W (v0_csaRemGe1_zero nTerm wTerm (.add pTerm pTerm) j hj_c) (by v0m) (by v0m)))
                have htapHi0 : ∀ r : Fin 7, ¬(r.1 < 4) →
                    V0ExtProof (.neg (csaRemGe1At nTerm wTerm (.var j)) :: .eq (.var k) .zero :: Γe)
                      [(bfvTapMJ spec Z m j r).iff (.const false)] := fun r hr => by
                  refine v0_csaTap_none X Z nTerm wTerm m j r _ hm_b hj_b ?_ ?_
                  · dsimp only [csaC0At]; simp only [hr, ↓reduceIte]
                    exact v0W (buildV0ExtTT (v0EnvOf [csaOddAt nTerm wTerm (.var j),
                        csaRemGe1At nTerm wTerm (.var j)]) 2
                      [.neg (.atom 1)] [.neg (.and (.neg (.atom 0)) (.atom 1))] rfl)
                      (by v0m) (by v0m)
                  · dsimp only [csaC1At]; simp only [hr, ↓reduceIte]
                    exact v0W (buildV0ExtTT (v0EnvOf [csaOddAt nTerm wTerm (.var j),
                        csaRemGe2At nTerm wTerm (.var j)]) 2
                      [.neg (.atom 0)] [.neg (.and (.atom 0) (.atom 1))] rfl)
                      (by v0m) (by v0m)
                have hM1z : V0ExtProof (.eq (.var k) .zero :: Γe) [.neg (M1.bitAt (.var k))] :=
                  .negR _ (v0Cut1 (M1.bitAt .zero)
                    (v0W (v0BitAtEq M1 (.var k) .zero) (by v0m) (by v0m))
                    (v0W (v0_shift1_zero M0) (by v0m) (by v0m)))
                exact v0Cut1 _ hnrem1
                  (v0Cut1 _ (v0_bfvNodeMJ_eval spec Z m j _ false false true
                      (X0.bitAt (.var k)) (X1.bitAt (.var k)) (X2.bitAt (.var k)) (X3.bitAt (.var k))
                      (.const false) (.const false) (.const false)
                      (.xorS (.xorS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))
                        (.majS (.atom 4) (.atom 5) (.atom 6))) (.atom 3)) rfl
                      (v0W hg0F (by v0m) (by v0m)) (v0W hg1F (by v0m) (by v0m))
                      (v0W hg2T (by v0m) (by v0m))
                      (v0W (htapLo 0 0 rfl) (by v0m) (by v0m))
                      (v0W (htapLo 1 1 rfl) (by v0m) (by v0m))
                      (v0W (htapLo 2 2 rfl) (by v0m) (by v0m))
                      (v0W (htapLo 3 3 rfl) (by v0m) (by v0m))
                      (htapHi0 4 (by decide)) (htapHi0 5 (by decide)) (htapHi0 6 (by decide)))
                    (v0Cut1 _ (v0W hM1z (by v0m) (by v0m))
                      (v0W (buildV0ExtTT (v0EnvOf [bfvNodeMJ spec Z m j, X0.bitAt (.var k),
                          X1.bitAt (.var k), X2.bitAt (.var k), X3.bitAt (.var k), M1.bitAt (.var k)]) 6
                        [.iff (.atom 0) (.xorS (.xorS (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 3))
                          (.majS (.const false) (.const false) (.const false))) (.atom 4)),
                         .neg (.atom 5)]
                        [.iff (.atom 0) (.xorS (.xorS (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 3)) (.atom 5))
                          (.atom 4))] rfl) (by v0m) (by v0m)))))
              (v0SubElim .one (.var k) (bfvBMax spec)
                (v0A1 (.lt .zero (.var k)) (.le .one (.var k)) rfl rfl fun _ _ h1 => h1)
                fun u _ => by
                  have hu_lt : V0ExtProof [.eq (.var k) (.add .one (.var u)), .lt (.var k) wTerm]
                      [.lt (.var u) wTerm] :=
                    v0A2 (.eq (.var k) (.add .one (.var u))) (.lt (.var k) wTerm) (.lt (.var u) wTerm)
                      rfl rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
                  have hrem1 : V0ExtProof [.eq (.var j) jVal, .lt .zero (.var k), .lt (.var k) wTerm]
                      [csaRemGe1At nTerm wTerm (.var j)] :=
                    v0_csaRemGe1_pos nTerm wTerm (.add pTerm pTerm) (.var k) j hj_c
                  let Γu := csaRemGe1At nTerm wTerm (.var j) :: .lt (.var u) wTerm ::
                    .lt (.var u) (.add (.var k) .one) :: .eq (.var k) (.add .one (.var u)) ::
                    .lt .zero (.var k) :: Γe
                  have htapHi1 : ∀ (r : Fin 7) (q : Fin 4), ¬(r.1 < 4) → r.1 = q.1 + 4 →
                      V0ExtProof Γu [(bfvTapMJ spec Z m j r).iff
                        ((csaChildBV Z aTerm wTerm mTerm pTerm q).bitAt (.var u))] := fun r q hr hrq => by
                    let dT := csaChildTarget nTerm wTerm pTerm (.var u) q
                    have hch := v0_csa_child_mem_iff X Z nTerm wTerm mTerm pTerm (.var u) m q
                    have hc0 : V0ExtProof Γu [csaC0At nTerm wTerm (.var j) r] := by
                      dsimp only [csaC0At]; simp only [hr, ↓reduceIte]
                      exact .andR _ _
                        (v0W (.ax (.neg (csaOddAt nTerm wTerm (.var j))))
                          (by v0m) (by v0m))
                        (v0W (.ax (csaRemGe1At nTerm wTerm (.var j)))
                          (by v0m) (by v0m))
                    have hnc1 : V0ExtProof Γu [.neg (csaC1At nTerm wTerm (.var j) r)] := by
                      dsimp only [csaC1At]; simp only [hr, ↓reduceIte]
                      exact v0W (buildV0ExtTT (v0EnvOf [csaOddAt nTerm wTerm (.var j),
                          csaRemGe2At nTerm wTerm (.var j)]) 2
                        [.neg (.atom 0)] [.neg (.and (.atom 0) (.atom 1))] rfl)
                        (by v0m) (by v0m)
                    have heqR : V0ExtProof Γu [.eq (.add dT (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r)] :=
                      v0A2 (.eq (.var k) (.add .one (.var u))) (.eq (.var j) jVal)
                        (.eq (.add dT (csaOff0 r)) (csaRhsAt nTerm wTerm (.var j) r)) rfl rfl rfl
                        (fun ρ L h1 h2 => by
                          rcases r with ⟨rv, hrv⟩; rcases q with ⟨qv, hqv⟩; dsimp only at hr hrq
                          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2
                          have hq3 : (rv = 4 ∧ qv = 0) ∨ (rv = 5 ∧ qv = 1) ∨ (rv = 6 ∧ qv = 2) := by omega
                          rcases hq3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                            (simp [dT, jVal, csaChildTarget, csaOff0, csaRhsAt, satArithAtomP,
                              NumTerm.evalLen, h2, h1, Nat.add_mul]; omega))
                        (by v0m) (by v0m)
                    exact v0Cut1 _ (v0W hch (by v0m) (by v0m))
                      (v0AndL _ _
                        (v0Cut1 _ (v0_csaTap_match0 X Z nTerm wTerm m j r dT _ hm_b hj_b
                            (v0W hc0 (by v0m) (by v0m)) (v0W hnc1 (by v0m) (by v0m))
                            (v0W (.ax (.lt dT (bfvTwoW spec))) (by v0m) (by v0m))
                            (v0W heqR (by v0m) (by v0m)))
                          (v0W (v0IffTrans (bfvTapMJ spec Z m j r)
                            (.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT) Z)
                            ((csaChildBV Z aTerm wTerm mTerm pTerm q).bitAt (.var u)))
                            (by v0m) (by v0m))))
                  have hM1s : V0ExtProof Γu [(M1.bitAt (.var k)).iff (M0.bitAt (.var u))] :=
                    v0W (v0_shift1_at_one_add M0 k u) (by v0m) (by v0m)
                  exact v0Cut1 (.lt (.var u) wTerm) (v0W hu_lt (by v0m) (by v0m))
                    (v0Cut1 (csaRemGe1At nTerm wTerm (.var j)) (v0W hrem1 (by v0m) (by v0m))
                      (v0Cut1 _ (v0_bfvNodeMJ_eval spec Z m j Γu false false true
                          (X0.bitAt (.var k)) (X1.bitAt (.var k)) (X2.bitAt (.var k)) (X3.bitAt (.var k))
                          (X0.bitAt (.var u)) (X1.bitAt (.var u)) (X2.bitAt (.var u))
                          (.xorS (.xorS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))
                            (.majS (.atom 4) (.atom 5) (.atom 6))) (.atom 3)) rfl
                          (v0W hg0F (by v0m) (by v0m))
                          (v0W hg1F (by v0m) (by v0m))
                          (v0W hg2T (by v0m) (by v0m))
                          (v0W (htapLo 0 0 rfl) (by v0m) (by v0m))
                          (v0W (htapLo 1 1 rfl) (by v0m) (by v0m))
                          (v0W (htapLo 2 2 rfl) (by v0m) (by v0m))
                          (v0W (htapLo 3 3 rfl) (by v0m) (by v0m))
                          (htapHi1 4 0 (by decide) rfl) (htapHi1 5 1 (by decide) rfl)
                          (htapHi1 6 2 (by decide) rfl))
                        (v0Cut1 _ (v0W hM1s (by v0m) (by v0m))
                          (v0W (buildV0ExtTT (v0EnvOf [bfvNodeMJ spec Z m j, X0.bitAt (.var k),
                              X1.bitAt (.var k), X2.bitAt (.var k), X3.bitAt (.var k),
                              M0.bitAt (.var u), M1.bitAt (.var k)]) 7
                            [.iff (.atom 0) (.xorS (.xorS (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 3))
                              (.atom 5)) (.atom 4)),
                             .iff (.atom 6) (.atom 5)]
                            [.iff (.atom 0) (.xorS (.xorS (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 3))
                              (.atom 6)) (.atom 4))] rfl) (by v0m) (by v0m))))))
          exact v0Cut1 (.neg (csaOddAt nTerm wTerm (.var j)))
            (v0W (v0_csaOdd_even nTerm wTerm pTerm (.var k) j hj_c) (by v0m) (by v0m))
            (v0Cut1 (.lt (.var j) spec.wTerm) (v0W hj_lt (by v0m) (by v0m))
              (v0Cut1 (.lt (.var m) (bfvTwoA spec)) (v0W hm_lt2 (by v0m) (by v0m))
                (v0Cut1 (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm))
                  (v0W hm_int (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hNodeIff (by v0m) (by v0m))
                    (v0Cut1 _
                      (v0W (v0_bfvUseExpanded spec Z m j hm_b hj_b) (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hmemA (by v0m) (by v0m))
                        (v0W (buildV0ExtTT (v0EnvOf [.le spec.aTerm (.var m), .mem (bfvCellIdx spec m j) Z,
                            bfvSubMJ spec m j spec.leaf, .and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm),
                            bfvNodeMJ spec Z m j, A.bitAt (.var k),
                            (xorBV (xorBV S1 M1) X3).bitAt (.var k)]) 7
                          [.atom 3, .and (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
                            (.imp (.atom 3) (.iff (.atom 1) (.atom 4))),
                           .iff (.atom 1) (.atom 5), .iff (.atom 4) (.atom 6)]
                          [.iff (.atom 5) (.atom 6)] rfl) (by v0m) (by v0m))))))))
private def v0_csa_internal_B_ge2 (X Z : Nat) (nTerm wTerm mTerm pTerm : NumTerm)
    (k m j u v : Nat)
    (hm_b : bfvBMax (csaBFVSpec X nTerm wTerm) < m)
    (hj_b : bfvBMax (csaBFVSpec X nTerm wTerm) < j)
    (hj_c : csaBase nTerm wTerm + 5 < j)
    (Γo : List SigmaB0Form)
    (h_m_eq : SigmaB0Form.eq (.var m) mTerm ∈ Γo)
    (h_p_lt : SigmaB0Form.lt pTerm (csaATerm nTerm) ∈ Γo)
    (h_j_eq : SigmaB0Form.eq (.var j)
      (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var k)) ∈ Γo)
    (h_k_lt : SigmaB0Form.lt (.var k) wTerm ∈ Γo)
    (h_odd : csaOddAt nTerm wTerm (.var j) ∈ Γo)
    (hg0T : V0ExtProof Γo
      [(bfvSubMJ (csaBFVSpec X nTerm wTerm) m j (csaBFVSpec X nTerm wTerm).g0).iff (.const true)])
    (hg2T : V0ExtProof Γo
      [(bfvSubMJ (csaBFVSpec X nTerm wTerm) m j (csaBFVSpec X nTerm wTerm).g2).iff (.const true)])
    (hg1F : V0ExtProof (csaRemGe1At nTerm wTerm (.var j) :: .lt (.var u) wTerm ::
        .lt (.var u) (.add (.var k) .one) :: .eq (.var k) (.add .one (.var u)) ::
        .lt .zero (.var k) :: Γo)
      [(bfvSubMJ (csaBFVSpec X nTerm wTerm) m j (csaBFVSpec X nTerm wTerm).g1).iff (.const false)])
    (htapLo1 : ∀ (r : Fin 7) (q : Fin 4), r.1 = q.1 →
      V0ExtProof (csaRemGe1At nTerm wTerm (.var j) :: .lt (.var u) wTerm ::
          .lt (.var u) (.add (.var k) .one) :: .eq (.var k) (.add .one (.var u)) ::
          .lt .zero (.var k) :: Γo)
        [(bfvTapMJ (csaBFVSpec X nTerm wTerm) Z m j r).iff
          ((csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm q).bitAt (.var u))])
    (hShB : V0ExtProof (csaRemGe1At nTerm wTerm (.var j) :: .lt (.var u) wTerm ::
        .lt (.var u) (.add (.var k) .one) :: .eq (.var k) (.add .one (.var u)) ::
        .lt .zero (.var k) :: Γo)
      [((shift1BV (majBV
          (xorBV (xorBV (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 0)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 1))
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 2))
          (shift1BV (majBV (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 0)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 1)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 2)))
          (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 3))).bitAt (.var k)).iff
        ((majBV
          (xorBV (xorBV (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 0)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 1))
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 2))
          (shift1BV (majBV (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 0)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 1)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 2)))
          (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 3)).bitAt (.var u))]) :
    V0ExtProof (.lt (.var v) (.add (.var u) .one) :: .eq (.var u) (.add .one (.var v)) ::
        .lt .zero (.var u) :: csaRemGe1At nTerm wTerm (.var j) :: .lt (.var u) wTerm ::
        .lt (.var u) (.add (.var k) .one) :: .eq (.var k) (.add .one (.var u)) ::
        .lt .zero (.var k) :: Γo)
      [(bfvNodeMJ (csaBFVSpec X nTerm wTerm) Z m j).iff
        ((shift1BV (majBV
          (xorBV (xorBV (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 0)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 1))
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 2))
          (shift1BV (majBV (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 0)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 1)
            (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 2)))
          (csaChildBV Z (csaATerm nTerm) wTerm mTerm pTerm 3))).bitAt (.var k))] := by
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  let X0 := csaChildBV Z aTerm wTerm mTerm pTerm 0
  let X1 := csaChildBV Z aTerm wTerm mTerm pTerm 1
  let X2 := csaChildBV Z aTerm wTerm mTerm pTerm 2
  let X3 := csaChildBV Z aTerm wTerm mTerm pTerm 3
  let S1 := xorBV (xorBV X0 X1) X2
  let M0 := majBV X0 X1 X2
  let M1 := shift1BV M0
  let jVal := NumTerm.add (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var k)
  let Γu := csaRemGe1At nTerm wTerm (.var j) :: .lt (.var u) wTerm ::
    .lt (.var u) (.add (.var k) .one) :: .eq (.var k) (.add .one (.var u)) ::
    .lt .zero (.var k) :: Γo
  have hv_lt : V0ExtProof [.eq (.var u) (.add .one (.var v)), .lt (.var u) wTerm]
      [.lt (.var v) wTerm] :=
    v0A2 (.eq (.var u) (.add .one (.var v))) (.lt (.var u) wTerm)
      (.lt (.var v) wTerm) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
  have hrem2 : V0ExtProof [.eq (.var u) (.add .one (.var v)),
      .eq (.var k) (.add .one (.var u)), .eq (.var j) jVal, .lt (.var k) wTerm]
      [csaRemGe2At nTerm wTerm (.var j)] :=
    v0Cut1 (.lt .one (.var k))
      (v0A2 (.eq (.var u) (.add .one (.var v)))
        (.eq (.var k) (.add .one (.var u))) (.lt .one (.var k)) rfl rfl rfl
        fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
      (v0W (v0_csaRemGe2_ge2 nTerm wTerm (.add (.add pTerm pTerm) .one) (.var k) j hj_c)
        (by v0m) (by v0m))
  let Γv := csaRemGe2At nTerm wTerm (.var j) :: .lt (.var v) wTerm ::
    .lt (.var v) (.add (.var u) .one) :: .eq (.var u) (.add .one (.var v)) ::
    .lt .zero (.var u) :: Γu
  have lift8 : ∀ {x : SigmaB0Form}, x ∈ Γo → x ∈
      (.lt (.var v) (.add (.var u) .one) :: .eq (.var u) (.add .one (.var v)) ::
        .lt .zero (.var u) :: Γu) :=
    fun h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
  have lift10 : ∀ {x : SigmaB0Form}, x ∈ Γo → x ∈ Γv :=
    fun h => .tail _ (.tail _ (lift8 h))
  have htapHi2 : ∀ (r : Fin 7) (q : Fin 4), ¬(r.1 < 4) → r.1 = q.1 + 4 →
      V0ExtProof Γv [(bfvTapMJ spec Z m j r).iff
        ((csaChildBV Z aTerm wTerm mTerm pTerm q).bitAt (.var v))] :=
    fun r q hr hrq => by
      let dT := csaChildTarget nTerm wTerm pTerm (.var v) q
      have hch := v0_csa_child_mem_iff X Z nTerm wTerm mTerm pTerm (.var v) m q
      have hnc0 : V0ExtProof Γv [.neg (csaC0At nTerm wTerm (.var j) r)] := by
        dsimp only [csaC0At]; simp only [hr, ↓reduceIte]
        exact v0W (buildV0ExtTT (v0EnvOf [csaOddAt nTerm wTerm (.var j),
            csaRemGe1At nTerm wTerm (.var j)]) 2
          [.atom 0] [.neg (.and (.neg (.atom 0)) (.atom 1))] rfl)
          (by dsimp only [List.map, PropSchema.toSigmaB0]; exact v0MemCons (lift10 h_odd) v0MemNil)
          (by v0m)
      have hc1 : V0ExtProof Γv [csaC1At nTerm wTerm (.var j) r] := by
        dsimp only [csaC1At]; simp only [hr, ↓reduceIte]
        exact .andR _ _
          (v0W (.ax (csaOddAt nTerm wTerm (.var j)))
            (v0MemCons (lift10 h_odd) v0MemNil)
            (by v0m))
          (v0W (.ax (csaRemGe2At nTerm wTerm (.var j))) (by v0m) (by v0m))
      have heqR : V0ExtProof Γv
          [.eq (.add dT (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r)] :=
        v0Arith3 (.eq (.var u) (.add .one (.var v)))
          (.eq (.var k) (.add .one (.var u))) (.eq (.var j) jVal)
          (.eq (.add dT (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r))
          rfl rfl rfl rfl
          (fun ρ L h1 h2 h3 => by
            rcases r with ⟨rv, hrv⟩; rcases q with ⟨qv, hqv⟩; dsimp only at hr hrq
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3
            have hq3 : (rv = 4 ∧ qv = 0) ∨ (rv = 5 ∧ qv = 1) ∨ (rv = 6 ∧ qv = 2) := by omega
            rcases hq3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp [dT, jVal, csaChildTarget, csaOff1, csaRhsAt,
                satArithAtomP, NumTerm.evalLen, h3, h2, h1, Nat.add_mul]; omega))
          (by v0m) (by v0m) (lift10 h_j_eq) (by v0m)
      exact v0Cut1 _ (v0W hch
          (v0MemCons (lift10 h_m_eq)
            (v0MemCons (lift10 h_p_lt) (v0MemCons (.tail _ (.head _)) v0MemNil)))
          (by v0m))
        (v0AndL _ _
          (v0Cut1 _ (v0_csaTap_match1 X Z nTerm wTerm m j r dT _ hm_b hj_b
              (v0W hnc0 (by v0m) (by v0m)) (v0W hc1 (by v0m) (by v0m))
              (v0W (.ax (.lt dT (bfvTwoW spec))) (by v0m) (by v0m))
              (v0W heqR (by v0m) (by v0m)))
            (v0W (v0IffTrans (bfvTapMJ spec Z m j r)
              (.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT) Z)
              ((csaChildBV Z aTerm wTerm mTerm pTerm q).bitAt (.var v)))
              (by v0m) (by v0m))))
  have hM1uv : V0ExtProof Γv [(M1.bitAt (.var u)).iff (M0.bitAt (.var v))] :=
    v0W (v0_shift1_at_one_add M0 u v) (by v0m) (by v0m)
  exact v0Cut1 (.lt (.var v) wTerm) (v0W hv_lt (by v0m) (by v0m))
    (v0Cut1 (csaRemGe2At nTerm wTerm (.var j))
      (v0W hrem2
        (v0MemCons (by v0m) (v0MemCons (by v0m)
          (v0MemCons (.tail _ (lift8 h_j_eq))
            (v0MemCons (.tail _ (lift8 h_k_lt)) v0MemNil))))
        (by v0m))
      (v0Cut1 _ (v0_bfvNodeMJ_eval spec Z m j Γv true false true
          (X0.bitAt (.var u)) (X1.bitAt (.var u)) (X2.bitAt (.var u)) (X3.bitAt (.var u))
          (X0.bitAt (.var v)) (X1.bitAt (.var v)) (X2.bitAt (.var v))
          (.majS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))
            (.majS (.atom 4) (.atom 5) (.atom 6)) (.atom 3)) rfl
          (v0W hg0T (fun _ h => lift10 h) (by v0m))
          (v0W hg1F (by v0m) (by v0m))
          (v0W hg2T (fun _ h => lift10 h) (by v0m))
          (v0W (htapLo1 0 0 rfl) (by v0m) (by v0m))
          (v0W (htapLo1 1 1 rfl) (by v0m) (by v0m))
          (v0W (htapLo1 2 2 rfl) (by v0m) (by v0m))
          (v0W (htapLo1 3 3 rfl) (by v0m) (by v0m))
          (htapHi2 4 0 (by decide) rfl) (htapHi2 5 1 (by decide) rfl)
          (htapHi2 6 2 (by decide) rfl))
        (v0Cut1 _ (v0W hM1uv (by v0m) (by v0m))
          (v0Cut1 _ (v0W hShB (by v0m) (by v0m))
            (v0W (buildV0ExtTT (v0EnvOf [bfvNodeMJ spec Z m j,
                S1.bitAt (.var u), X3.bitAt (.var u), M0.bitAt (.var v),
                M1.bitAt (.var u), (shift1BV (majBV S1 M1 X3)).bitAt (.var k)]) 6
              [.iff (.atom 0) (.majS (.atom 1) (.atom 3) (.atom 2)),
               .iff (.atom 4) (.atom 3),
               .iff (.atom 5) (.majS (.atom 1) (.atom 4) (.atom 2))]
              [.iff (.atom 0) (.atom 5)] rfl) (by v0m) (by v0m))))))

private def v0_csa_internal_B (X Z : Nat) (nTerm wTerm mTerm pTerm : NumTerm) :
    let spec := csaBFVSpec X nTerm wTerm
    let aTerm := csaATerm nTerm
    let X0 := csaChildBV Z aTerm wTerm mTerm pTerm 0
    let X1 := csaChildBV Z aTerm wTerm mTerm pTerm 1
    let X2 := csaChildBV Z aTerm wTerm mTerm pTerm 2
    let X3 := csaChildBV Z aTerm wTerm mTerm pTerm 3
    let S1 := xorBV (xorBV X0 X1) X2
    let M1 := shift1BV (majBV X0 X1 X2)
    let B := csaBBV Z aTerm wTerm mTerm pTerm
    V0ExtProof [bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm, .lt pTerm aTerm]
      [binEqForm B (shift1BV (majBV S1 M1 X3)) wTerm] := by
  dsimp (config := { failIfUnchanged := false }) only
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  let X0 := csaChildBV Z aTerm wTerm mTerm pTerm 0
  let X1 := csaChildBV Z aTerm wTerm mTerm pTerm 1
  let X2 := csaChildBV Z aTerm wTerm mTerm pTerm 2
  let X3 := csaChildBV Z aTerm wTerm mTerm pTerm 3
  let S1 := xorBV (xorBV X0 X1) X2
  let M0 := majBV X0 X1 X2
  let M1 := shift1BV M0
  let B := csaBBV Z aTerm wTerm mTerm pTerm
  exact
    v0_binEq_intro B (shift1BV (majBV S1 M1 X3)) wTerm _ [] fun k _ =>
      v0LetVar mTerm (bfvBMax spec) fun m hm =>
        v0LetVar (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var k)) (bfvBMax spec) fun j hj => by
          have hm_b : bfvBMax (csaBFVSpec X nTerm wTerm) < m := by dsimp only [spec] at hm; omega
          have hj_b : bfvBMax (csaBFVSpec X nTerm wTerm) < j := by dsimp only [spec] at hj; omega
          have hj_c := csaBase_lt_of_bfvBMax hj_b
          let jVal := NumTerm.add (.mul (.add (.add pTerm pTerm) .one) wTerm) (.var k)
          have hm_lt2 : V0ExtProof [.eq (.var m) mTerm, .lt mTerm aTerm] [.lt (.var m) (bfvTwoA spec)] :=
            v0A2 (.eq (.var m) mTerm) (.lt mTerm aTerm) (.lt (.var m) (bfvTwoA spec)) rfl rfl rfl
              fun ρ L h1 h2 => by
                dsimp only [aTerm, bfvTwoA, spec, csaBFVSpec, csaATerm, satArithAtomP, NumTerm.evalLen]
                  at h1 h2 ⊢; omega
          have hm_int : V0ExtProof [.eq (.var m) mTerm, .lt .zero mTerm, .lt mTerm aTerm]
              [.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm)] :=
            .andR _ _
              (v0A2 (.eq (.var m) mTerm) (.lt .zero mTerm) (.lt .zero (.var m)) rfl rfl rfl
                fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (v0A2 (.eq (.var m) mTerm) (.lt mTerm aTerm) (.lt (.var m) spec.aTerm) rfl rfl rfl
                fun ρ L h1 h2 => by
                  dsimp only [aTerm, spec, csaBFVSpec, csaATerm, satArithAtomP, NumTerm.evalLen]
                    at h1 h2 ⊢; omega)
          have hj_lt : V0ExtProof [.eq (.var j) jVal, .lt pTerm aTerm, .lt (.var k) wTerm]
              [.lt (.var j) spec.wTerm] :=
            v0A3 (.eq (.var j) jVal) (.lt pTerm aTerm) (.lt (.var k) wTerm) (.lt (.var j) spec.wTerm)
              rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [jVal, aTerm, spec, csaBFVSpec, csaWBfv, csaTwoA, csaATerm, satArithAtomP,
                  NumTerm.evalLen] at h1 h2 h3 ⊢
                have hm0 := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
                  (show (pTerm.evalLen ρ L + pTerm.evalLen ρ L + 1) + 1 ≤
                    (nTerm.evalLen ρ L + 1) + (nTerm.evalLen ρ L + 1) by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm0; omega
          have hmemB : V0ExtProof [.eq (.var m) mTerm, .eq (.var j) jVal]
              [(SigmaB0Form.mem (bfvCellIdx spec m j) Z).iff (B.bitAt (.var k))] :=
            v0Cut1 (.eq (bfvCellIdx spec m j)
                (.add (.mul (.add (.mul mTerm (.add aTerm aTerm)) (.add (.add pTerm pTerm) .one)) wTerm) (.var k)))
              (v0A2 (.eq (.var m) mTerm) (.eq (.var j) jVal)
                (.eq (bfvCellIdx spec m j)
                  (.add (.mul (.add (.mul mTerm (.add aTerm aTerm)) (.add (.add pTerm pTerm) .one)) wTerm) (.var k)))
                rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [jVal, aTerm, bfvCellIdx, spec, csaBFVSpec, csaWBfv, csaTwoA, csaATerm,
                    satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                  rw [h1, h2]; simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])
              (v0W (v0_memCong_iff _ _ Z) (by v0m) (by v0m))
          let Γo : List SigmaB0Form :=
            [.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm),
             .lt (.var m) (bfvTwoA spec), .lt (.var j) spec.wTerm,
             csaOddAt nTerm wTerm (.var j),
             .eq (.var j) jVal, .eq (.var m) mTerm,
             .lt (.var k) wTerm, bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm, .lt pTerm aTerm]
          have hgMJ := v0_csaGateMJ X nTerm wTerm m j hm_b hj_b
          have hg0T : V0ExtProof Γo [(bfvSubMJ spec m j spec.g0).iff (.const true)] :=
            v0Cut1 _ (v0W hgMJ.1 (by v0m) (by v0m))
              (v0W (buildV0ExtTT (v0EnvOf [bfvSubMJ spec m j spec.g0, csaOddAt nTerm wTerm (.var j)]) 2
                [.atom 1, .iff (.atom 0) (.atom 1)] [.iff (.atom 0) (.const true)] rfl)
                (by v0m) (by v0m))
          have hg2T : V0ExtProof Γo [(bfvSubMJ spec m j spec.g2).iff (.const true)] :=
            v0W hgMJ.2.2 (by v0m) (by v0m)
          have hNodeIff : V0ExtProof Γo
              [(bfvNodeMJ spec Z m j).iff ((shift1BV (majBV S1 M1 X3)).bitAt (.var k))] :=
            v0ArithOr (.eq (.var k) .zero) (.lt .zero (.var k)) rfl rfl
              (fun ρ _ => by
                dsimp only [satArithAtom, NumTerm.evalLen]
                by_cases h0 : ρ k = 0; left; exact decide_eq_true h0; right; exact decide_eq_true (by omega))
              (by
                have hnrem1 : V0ExtProof (.eq (.var k) .zero :: Γo) [.neg (csaRemGe1At nTerm wTerm (.var j))] :=
                  v0Cut1 (.eq (.var j) (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) .zero))
                    (v0A2 (.eq (.var k) .zero) (.eq (.var j) jVal)
                      (.eq (.var j) (.add (.mul (.add (.add pTerm pTerm) .one) wTerm) .zero)) rfl rfl rfl
                      (fun ρ L h1 h2 => by dsimp only [jVal, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                      (by v0m) (by v0m))
                    (v0Cut1 (.lt (.add (.add pTerm pTerm) .one) (csaTwoA nTerm))
                      (v0A1 (.lt pTerm aTerm) (.lt (.add (.add pTerm pTerm) .one) (csaTwoA nTerm)) rfl rfl
                        (fun ρ L h1 => by
                          dsimp only [csaTwoA, aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                        (by v0m))
                      (v0W (v0_csaRemGe1_zero nTerm wTerm (.add (.add pTerm pTerm) .one) j hj_c)
                        (by v0m) (by v0m)))
                have hg1T : V0ExtProof (.neg (csaRemGe1At nTerm wTerm (.var j)) :: .eq (.var k) .zero :: Γo)
                    [(bfvSubMJ spec m j spec.g1).iff (.const true)] :=
                  v0Cut1 _ (v0W hgMJ.2.1 (by v0m) (by v0m))
                    (v0W (buildV0ExtTT (v0EnvOf [bfvSubMJ spec m j spec.g1, csaOddAt nTerm wTerm (.var j),
                        csaRemGe1At nTerm wTerm (.var j)]) 3
                      [.atom 1, .neg (.atom 2), .iff (.atom 0) (.and (.atom 1) (.neg (.atom 2)))]
                      [.iff (.atom 0) (.const true)] rfl) (by v0m) (by v0m))
                have hreflTap : ∀ r : Fin 7,
                    V0ExtProof (.neg (csaRemGe1At nTerm wTerm (.var j)) :: .eq (.var k) .zero :: Γo)
                      [(bfvTapMJ spec Z m j r).iff (bfvTapMJ spec Z m j r)] := fun r =>
                  v0W (buildV0ExtTT (v0EnvOf [bfvTapMJ spec Z m j r]) 1 [] [.iff (.atom 0) (.atom 0)] rfl)
                    (by v0m) (by v0m)
                have hSh0 : V0ExtProof (.eq (.var k) .zero :: Γo)
                    [.neg ((shift1BV (majBV S1 M1 X3)).bitAt (.var k))] :=
                  .negR _ (v0Cut1 ((shift1BV (majBV S1 M1 X3)).bitAt .zero)
                    (v0W (v0BitAtEq (shift1BV (majBV S1 M1 X3)) (.var k) .zero) (by v0m) (by v0m))
                    (v0W (v0_shift1_zero (majBV S1 M1 X3)) (by v0m) (by v0m)))
                exact v0Cut1 _ hnrem1
                  (v0Cut1 _ (v0_bfvNodeMJ_eval spec Z m j _ true true true
                      (bfvTapMJ spec Z m j 0) (bfvTapMJ spec Z m j 1) (bfvTapMJ spec Z m j 2)
                      (bfvTapMJ spec Z m j 3) (bfvTapMJ spec Z m j 4) (bfvTapMJ spec Z m j 5)
                      (bfvTapMJ spec Z m j 6) (.const false) rfl
                      (v0W hg0T (by v0m) (by v0m)) hg1T (v0W hg2T (by v0m) (by v0m))
                      (hreflTap 0) (hreflTap 1) (hreflTap 2) (hreflTap 3)
                      (hreflTap 4) (hreflTap 5) (hreflTap 6))
                    (v0Cut1 _ (v0W hSh0 (by v0m) (by v0m))
                      (v0W (buildV0ExtTT (v0EnvOf [bfvNodeMJ spec Z m j,
                          (shift1BV (majBV S1 M1 X3)).bitAt (.var k)]) 2
                        [.iff (.atom 0) (.const false), .neg (.atom 1)] [.iff (.atom 0) (.atom 1)] rfl)
                        (by v0m) (by v0m)))))
              (v0SubElim .one (.var k) (bfvBMax spec)
                (v0A1 (.lt .zero (.var k)) (.le .one (.var k)) rfl rfl fun _ _ h1 => h1)
                fun u _ => by
                  have hu_lt : V0ExtProof [.eq (.var k) (.add .one (.var u)), .lt (.var k) wTerm]
                      [.lt (.var u) wTerm] :=
                    v0A2 (.eq (.var k) (.add .one (.var u))) (.lt (.var k) wTerm) (.lt (.var u) wTerm)
                      rfl rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
                  have hrem1 : V0ExtProof [.eq (.var j) jVal, .lt .zero (.var k), .lt (.var k) wTerm]
                      [csaRemGe1At nTerm wTerm (.var j)] :=
                    v0_csaRemGe1_pos nTerm wTerm (.add (.add pTerm pTerm) .one) (.var k) j hj_c
                  let Γu := csaRemGe1At nTerm wTerm (.var j) :: .lt (.var u) wTerm ::
                    .lt (.var u) (.add (.var k) .one) :: .eq (.var k) (.add .one (.var u)) ::
                    .lt .zero (.var k) :: Γo
                  have hg1F : V0ExtProof Γu [(bfvSubMJ spec m j spec.g1).iff (.const false)] :=
                    v0Cut1 _ (v0W hgMJ.2.1 (by v0m) (by v0m))
                      (v0W (buildV0ExtTT (v0EnvOf [bfvSubMJ spec m j spec.g1, csaOddAt nTerm wTerm (.var j),
                          csaRemGe1At nTerm wTerm (.var j)]) 3
                        [.atom 2, .iff (.atom 0) (.and (.atom 1) (.neg (.atom 2)))]
                        [.iff (.atom 0) (.const false)] rfl) (by v0m) (by v0m))
                  have htapLo1 : ∀ (r : Fin 7) (q : Fin 4), r.1 = q.1 →
                      V0ExtProof Γu [(bfvTapMJ spec Z m j r).iff
                        ((csaChildBV Z aTerm wTerm mTerm pTerm q).bitAt (.var u))] := fun r q hrq => by
                    have hr4 : r.1 < 4 := by omega
                    let dT := csaChildTarget nTerm wTerm pTerm (.var u) q
                    have hch := v0_csa_child_mem_iff X Z nTerm wTerm mTerm pTerm (.var u) m q
                    have hnc0 : V0ExtProof Γu [.neg (csaC0At nTerm wTerm (.var j) r)] := by
                      dsimp only [csaC0At]; simp only [hr4, ↓reduceIte]
                      exact v0W (buildV0ExtTT (v0EnvOf [csaOddAt nTerm wTerm (.var j)]) 1
                        [.atom 0] [.neg (.neg (.atom 0))] rfl) (by v0m) (by v0m)
                    have hc1 : V0ExtProof Γu [csaC1At nTerm wTerm (.var j) r] := by
                      dsimp only [csaC1At]; simp only [hr4, ↓reduceIte]
                      exact v0W (.ax (csaOddAt nTerm wTerm (.var j))) (by v0m) (by v0m)
                    have heqR : V0ExtProof Γu [.eq (.add dT (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r)] :=
                      v0A2 (.eq (.var k) (.add .one (.var u))) (.eq (.var j) jVal)
                        (.eq (.add dT (csaOff1 wTerm r)) (csaRhsAt nTerm wTerm (.var j) r)) rfl rfl rfl
                        (fun ρ L h1 h2 => by
                          rcases r with ⟨rv, hrv⟩; rcases q with ⟨qv, hqv⟩; dsimp only at hrq; subst hrq
                          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2
                          have hq4 : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 := by omega
                          rcases hq4 with rfl | rfl | rfl | rfl <;>
                            (simp [dT, jVal, csaChildTarget, csaOff1, csaRhsAt, satArithAtomP,
                              NumTerm.evalLen, h2, h1, Nat.add_mul]; omega))
                        (by v0m) (by v0m)
                    exact v0Cut1 _ (v0W hch (by v0m) (by v0m))
                      (v0AndL _ _
                        (v0Cut1 _ (v0_csaTap_match1 X Z nTerm wTerm m j r dT _ hm_b hj_b
                            (v0W hnc0 (by v0m) (by v0m)) (v0W hc1 (by v0m) (by v0m))
                            (v0W (.ax (.lt dT (bfvTwoW spec))) (by v0m) (by v0m))
                            (v0W heqR (by v0m) (by v0m)))
                          (v0W (v0IffTrans (bfvTapMJ spec Z m j r)
                            (.mem (.add (.mul (.add (.var m) (.var m)) (csaWBfv nTerm wTerm)) dT) Z)
                            ((csaChildBV Z aTerm wTerm mTerm pTerm q).bitAt (.var u)))
                            (by v0m) (by v0m))))
                  have hShB : V0ExtProof Γu
                      [((shift1BV (majBV S1 M1 X3)).bitAt (.var k)).iff
                        ((majBV S1 M1 X3).bitAt (.var u))] :=
                    v0W (v0_shift1_at_one_add (majBV S1 M1 X3) k u) (by v0m) (by v0m)
                  exact v0Cut1 (.lt (.var u) wTerm) (v0W hu_lt (by v0m) (by v0m))
                    (v0Cut1 (csaRemGe1At nTerm wTerm (.var j)) (v0W hrem1 (by v0m) (by v0m))
                      (v0ArithOr (.eq (.var u) .zero) (.lt .zero (.var u)) rfl rfl
                        (fun ρ _ => by
                          dsimp only [satArithAtom, NumTerm.evalLen]
                          by_cases h0 : ρ u = 0; left; exact decide_eq_true h0; right; exact decide_eq_true (by omega))
                        (by
                          have hnrem2 : V0ExtProof (.eq (.var u) .zero :: Γu)
                              [.neg (csaRemGe2At nTerm wTerm (.var j))] :=
                            v0Cut1 (.le (.var k) .one)
                              (v0A2 (.eq (.var u) .zero) (.eq (.var k) (.add .one (.var u)))
                                (.le (.var k) .one) rfl rfl rfl
                                (fun ρ L h1 h2 => by
                                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                                (by v0m) (by v0m))
                              (v0Cut1 (.lt (.add (.add pTerm pTerm) .one) (csaTwoA nTerm))
                                (v0A1 (.lt pTerm aTerm)
                                  (.lt (.add (.add pTerm pTerm) .one) (csaTwoA nTerm)) rfl rfl
                                  (fun ρ L h1 => by
                                    dsimp only [csaTwoA, aTerm, csaATerm, satArithAtomP, NumTerm.evalLen]
                                      at h1 ⊢; omega)
                                  (by v0m))
                                (v0W (v0_csaRemGe2_le1 nTerm wTerm (.add (.add pTerm pTerm) .one) (.var k) j hj_c)
                                  (by v0m) (by v0m)))
                          have htapHiF : ∀ r : Fin 7, ¬(r.1 < 4) →
                              V0ExtProof (.neg (csaRemGe2At nTerm wTerm (.var j)) :: .eq (.var u) .zero :: Γu)
                                [(bfvTapMJ spec Z m j r).iff (.const false)] := fun r hr => by
                            refine v0_csaTap_none X Z nTerm wTerm m j r _ hm_b hj_b ?_ ?_
                            · dsimp only [csaC0At]; simp only [hr, ↓reduceIte]
                              exact v0W (buildV0ExtTT (v0EnvOf [csaOddAt nTerm wTerm (.var j),
                                  csaRemGe1At nTerm wTerm (.var j)]) 2
                                [.atom 0] [.neg (.and (.neg (.atom 0)) (.atom 1))] rfl)
                                (by v0m) (by v0m)
                            · dsimp only [csaC1At]; simp only [hr, ↓reduceIte]
                              exact v0W (buildV0ExtTT (v0EnvOf [csaOddAt nTerm wTerm (.var j),
                                  csaRemGe2At nTerm wTerm (.var j)]) 2
                                [.neg (.atom 1)] [.neg (.and (.atom 0) (.atom 1))] rfl)
                                (by v0m) (by v0m)
                          have hM1u0 : V0ExtProof (.eq (.var u) .zero :: Γu) [.neg (M1.bitAt (.var u))] :=
                            .negR _ (v0Cut1 (M1.bitAt .zero)
                              (v0W (v0BitAtEq M1 (.var u) .zero) (by v0m) (by v0m))
                              (v0W (v0_shift1_zero M0) (by v0m) (by v0m)))
                          exact v0Cut1 _ hnrem2
                            (v0Cut1 _ (v0_bfvNodeMJ_eval spec Z m j _ true false true
                                (X0.bitAt (.var u)) (X1.bitAt (.var u)) (X2.bitAt (.var u)) (X3.bitAt (.var u))
                                (.const false) (.const false) (.const false)
                                (.majS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))
                                  (.majS (.atom 4) (.atom 5) (.atom 6)) (.atom 3)) rfl
                                (v0W hg0T (by v0m) (by v0m))
                                (v0W hg1F (by v0m) (by v0m))
                                (v0W hg2T (by v0m) (by v0m))
                                (v0W (htapLo1 0 0 rfl) (by v0m) (by v0m))
                                (v0W (htapLo1 1 1 rfl) (by v0m) (by v0m))
                                (v0W (htapLo1 2 2 rfl) (by v0m) (by v0m))
                                (v0W (htapLo1 3 3 rfl) (by v0m) (by v0m))
                                (htapHiF 4 (by decide)) (htapHiF 5 (by decide)) (htapHiF 6 (by decide)))
                              (v0Cut1 _ (v0W hM1u0 (by v0m) (by v0m))
                                (v0Cut1 _ (v0W hShB (by v0m) (by v0m))
                                  (v0W (buildV0ExtTT (v0EnvOf [bfvNodeMJ spec Z m j, X0.bitAt (.var u),
                                      X1.bitAt (.var u), X2.bitAt (.var u), X3.bitAt (.var u),
                                      M1.bitAt (.var u), (shift1BV (majBV S1 M1 X3)).bitAt (.var k)]) 7
                                    [.iff (.atom 0) (.majS (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 3))
                                      (.majS (.const false) (.const false) (.const false)) (.atom 4)),
                                     .neg (.atom 5),
                                     .iff (.atom 6) (.majS (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 3))
                                      (.atom 5) (.atom 4))]
                                    [.iff (.atom 0) (.atom 6)] rfl) (by v0m) (by v0m))))))
                        (v0SubElim .one (.var u) (bfvBMax spec)
                          (v0A1 (.lt .zero (.var u)) (.le .one (.var u)) rfl rfl fun _ _ h1 => h1)
                          fun v _ =>
                            v0_csa_internal_B_ge2 X Z nTerm wTerm mTerm pTerm k m j u v
                              hm_b hj_b hj_c Γo (by v0m) (by v0m) (by v0m) (by v0m) (by v0m)
                              hg0T hg2T hg1F htapLo1 hShB))))
          exact v0Cut1 (csaOddAt nTerm wTerm (.var j))
            (v0W (v0_csaOdd_odd nTerm wTerm pTerm (.var k) j hj_c) (by v0m) (by v0m))
            (v0Cut1 (.lt (.var j) spec.wTerm) (v0W hj_lt (by v0m) (by v0m))
              (v0Cut1 (.lt (.var m) (bfvTwoA spec)) (v0W hm_lt2 (by v0m) (by v0m))
                (v0Cut1 (.and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm))
                  (v0W hm_int (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hNodeIff (by v0m) (by v0m))
                    (v0Cut1 _
                      (v0W (v0_bfvUseExpanded spec Z m j hm_b hj_b) (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hmemB (by v0m) (by v0m))
                        (v0W (buildV0ExtTT (v0EnvOf [.le spec.aTerm (.var m), .mem (bfvCellIdx spec m j) Z,
                            bfvSubMJ spec m j spec.leaf, .and (.lt .zero (.var m)) (.lt (.var m) spec.aTerm),
                            bfvNodeMJ spec Z m j, B.bitAt (.var k),
                            (shift1BV (majBV S1 M1 X3)).bitAt (.var k)]) 7
                          [.atom 3, .and (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
                            (.imp (.atom 3) (.iff (.atom 1) (.atom 4))),
                           .iff (.atom 1) (.atom 5), .iff (.atom 4) (.atom 6)]
                          [.iff (.atom 5) (.atom 6)] rfl) (by v0m) (by v0m))))))))
private def v0_csa_internal_sum (X Z : Nat) (nTerm wTerm mTerm pTerm : NumTerm) :
    let spec := csaBFVSpec X nTerm wTerm
    let aTerm := csaATerm nTerm
    let mL := NumTerm.add mTerm mTerm; let mR := NumTerm.add mL .one
    V0ExtProof [bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm, .lt pTerm aTerm]
      [binEqForm (csaSumBV Z aTerm wTerm mTerm pTerm)
        (binSumBV (csaSumBV Z aTerm wTerm mL pTerm) (csaSumBV Z aTerm wTerm mR pTerm)) wTerm] := by
  dsimp (config := { failIfUnchanged := false }) only
  let aTerm := csaATerm nTerm
  let X0 := csaChildBV Z aTerm wTerm mTerm pTerm 0
  let X1 := csaChildBV Z aTerm wTerm mTerm pTerm 1
  let X2 := csaChildBV Z aTerm wTerm mTerm pTerm 2
  let X3 := csaChildBV Z aTerm wTerm mTerm pTerm 3
  let S1 := xorBV (xorBV X0 X1) X2
  let M1 := shift1BV (majBV X0 X1 X2)
  let A := csaABV Z aTerm wTerm mTerm pTerm
  let B := csaBBV Z aTerm wTerm mTerm pTerm
  let R1 := binSumBV (xorBV (xorBV S1 M1) X3) (shift1BV (majBV S1 M1 X3))
  let R2 := binSumBV (binSumBV S1 M1) X3
  let R3 := binSumBV (binSumBV (binSumBV X0 X1) X2) X3
  let R4 := binSumBV (binSumBV X0 X1) (binSumBV X2 X3)
  change V0ExtProof [bfvForm (csaBFVSpec X nTerm wTerm) Z, .lt .zero mTerm, .lt mTerm aTerm, .lt pTerm aTerm]
    [binEqForm (binSumBV A B) R4 wTerm]
  exact v0Cut1 _ (v0_csa_internal_A X Z nTerm wTerm mTerm pTerm)
    (v0Cut1 _ (v0WeakL _ (v0_csa_internal_B X Z nTerm wTerm mTerm pTerm))
      (v0Cut1 (binEqForm (binSumBV A B) R1 wTerm)
        (v0W (v0_binEq_binSum_congr A _ B _ wTerm) (by v0m) (by v0m))
        (v0Cut1 (binEqForm R1 R2 wTerm) (v0W (v0_binSum_csa3to2 S1 M1 X3 wTerm) (by v0m) (by v0m))
          (v0Cut1 (binEqForm (binSumBV A B) R2 wTerm)
            (v0W (v0_binEq_trans (binSumBV A B) R1 R2 wTerm) (by v0m) (by v0m))
            (v0Cut1 (binEqForm (binSumBV S1 M1) (binSumBV (binSumBV X0 X1) X2) wTerm)
              (v0W (v0_binSum_csa3to2 X0 X1 X2 wTerm) (by v0m) (by v0m))
              (v0Cut1 (binEqForm X3 X3 wTerm) (v0W (v0_binEq_refl X3 wTerm) (by v0m) (by v0m))
                (v0Cut1 (binEqForm R2 R3 wTerm)
                  (v0W (v0_binEq_binSum_congr (binSumBV S1 M1) (binSumBV (binSumBV X0 X1) X2) X3 X3 wTerm)
                    (by v0m) (by v0m))
                  (v0Cut1 (binEqForm (binSumBV A B) R3 wTerm)
                    (v0W (v0_binEq_trans (binSumBV A B) R2 R3 wTerm) (by v0m) (by v0m))
                    (v0Cut1 (binEqForm R3 R4 wTerm)
                      (v0W (v0_binSum_assoc (binSumBV X0 X1) X2 X3 wTerm) (by v0m) (by v0m))
                      (v0W (v0_binEq_trans (binSumBV A B) R3 R4 wTerm) (by v0m) (by v0m)))))))))))

private theorem csaNodeInvStepBody_shape {C : List SigmaB0Form}
    (Z X : Nat) (nTerm wTerm m₁ m₂ p₁ p₂ : NumTerm)
    (s₁ s₂ : Nat → NumTerm)
    (hn : ∀ y ≤ csaBase nTerm wTerm, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂) :
    SameArithShapeEnv C s₁ s₂
      (csaNodeInvStepBody Z X nTerm wTerm m₁ p₁)
      (csaNodeInvStepBody Z X nTerm wTerm m₂ p₂) := by
  let a := csaATerm nTerm
  have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a = evalSub s₂ ρ L a := fun ρ L hC =>
    evalSub_congr s₁ s₂ ρ L a fun y hy =>
      hn y (by dsimp only [a, csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega) ρ L hC
  have hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm := fun ρ L hC =>
    evalSub_congr s₁ s₂ ρ L wTerm fun y hy => hn y (by dsimp only [csaBase]; omega) ρ L hC
  have hSm : ∀ q₁ q₂ : NumTerm, (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂) →
      SameBVEnv C s₁ s₂ (csaSumBV Z a wTerm m₁ q₁) (csaSumBV Z a wTerm m₂ q₂) :=
    fun q₁ q₂ hq => sameBVEnv_binSumBV
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L hC => by
          have ha' := ha ρ L hC; have hm' := hm ρ L hC; have hq' := hq ρ L hC
          dsimp only [evalSub, NumTerm.evalLen] at ha' hm' hq' ⊢; rw [hm', ha', hq'])
        hw)
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L hC => by
          have ha' := ha ρ L hC; have hm' := hm ρ L hC; have hq' := hq ρ L hC
          dsimp only [evalSub, NumTerm.evalLen] at ha' hm' hq' ⊢; rw [hm', ha', hq'])
        hw)
  have hSmp := hSm p₁ p₂ hp
  have hSmp1 := hSm (.add p₁ .one) (.add p₂ .one) fun ρ L hC => by
    have hp' := hp ρ L hC; dsimp only [evalSub, NumTerm.evalLen] at hp' ⊢; rw [hp']
  have heq0 := sameArithShapeEnv_binEq2 hSmp1 hSmp hw
  have heq1 := sameArithShapeEnv_binEq2 hSmp1
    (sameBVEnv_binSumBV hSmp (sameBVEnv_oneBV s₁ s₂)) hw
  have hhp := sameArithShapeEnv_inHeap C s₁ s₂ a a m₁ m₂ (.add a p₁) (.add a p₂) ha hm
    (fun ρ L hC => by
      have ha' := ha ρ L hC; have hp' := hp ρ L hC
      dsimp only [evalSub, NumTerm.evalLen] at ha' hp' ⊢; rw [ha', hp'])
  have hmem : SameArithShapeEnv C s₁ s₂ (.mem p₁ X) (.mem p₂ X) := ⟨rfl, hp⟩
  exact ⟨⟨hmem, heq0⟩, ⟨⟨⟨hmem, hhp⟩, heq0⟩, ⟨⟨hmem, hhp⟩, heq1⟩⟩⟩

private theorem csaNodeInvForm_shape {C : List SigmaB0Form}
    (Z X : Nat) (nTerm wTerm m₁ m₂ : NumTerm)
    (s₁ s₂ : Nat → NumTerm)
    (hn : ∀ y ≤ csaBase nTerm wTerm, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂) :
    SameArithShapeEnv C s₁ s₂
      (csaNodeInvForm Z X nTerm wTerm m₁) (csaNodeInvForm Z X nTerm wTerm m₂) := by
  let a := csaATerm nTerm
  let pv1 := max (csaBase nTerm wTerm) m₁.maxVar + 1
  let pv2 := max (csaBase nTerm wTerm) m₂.maxVar + 1
  have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a = evalSub s₂ ρ L a := fun ρ L hC =>
    evalSub_congr s₁ s₂ ρ L a fun y hy =>
      hn y (by dsimp only [a, csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega) ρ L hC
  have hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm := fun ρ L hC =>
    evalSub_congr s₁ s₂ ρ L wTerm fun y hy => hn y (by dsimp only [csaBase]; omega) ρ L hC
  have hSm0 : SameBVEnv C s₁ s₂ (csaSumBV Z a wTerm m₁ .zero) (csaSumBV Z a wTerm m₂ .zero) :=
    sameBVEnv_binSumBV
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L hC => by
          have ha' := ha ρ L hC; have hm' := hm ρ L hC
          dsimp only [evalSub, NumTerm.evalLen] at ha' hm' ⊢; rw [hm', ha'])
        hw)
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L hC => by
          have ha' := ha ρ L hC; have hm' := hm ρ L hC
          dsimp only [evalSub, NumTerm.evalLen] at ha' hm' ⊢; rw [hm', ha'])
        hw)
  have hpv1 : csaBase nTerm wTerm < pv1 ∧ m₁.maxVar < pv1 := by dsimp only [pv1]; omega
  have hpv2 : csaBase nTerm wTerm < pv2 ∧ m₂.maxVar < pv2 := by dsimp only [pv2]; omega
  refine ⟨sameArithShapeEnv_binEq2 hSm0 (sameBVEnv_zeroBV s₁ s₂) hw,
    ⟨fun ρ L hC => evalSub_congr s₁ s₂ ρ L nTerm fun y hy => hn y (by dsimp only [csaBase]; omega) ρ L hC,
     fun sp => csaNodeInvStepBody_shape Z X nTerm wTerm m₁ m₂ (.var pv1) (.var pv2) _ _
       (fun y hy ρ L hC => by
         rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
         exact hn y hy ρ L hC)
       (fun ρ L hC => by
         rw [evalSub_congr _ s₁ ρ L m₁ (fun y hy => by rw [updateEnv_ne _ _ (by omega)]),
             evalSub_congr _ s₂ ρ L m₂ (fun y hy => by rw [updateEnv_ne _ _ (by omega)])]
         exact hm ρ L hC)
       (fun _ _ _ => by dsimp only [pv1, pv2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩

private def v0_binEq_both (S₁ S₂ U : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm S₁ U wTerm, binEqForm S₂ U wTerm] [binEqForm S₁ S₂ wTerm] :=
  v0Cut1 (binEqForm U S₂ wTerm) (v0W (v0_binEq_symm S₂ U wTerm) (by v0m) (by v0m))
    (v0W (v0_binEq_trans S₁ U S₂ wTerm) (by v0m) (by v0m))

private def v0_csa_leaf_inv (X Z : Nat) (nTerm wTerm : NumTerm) (m : Nat) :
    let spec := csaBFVSpec X nTerm wTerm
    let aTerm := csaATerm nTerm
    V0ExtProof [bfvForm spec Z, .le aTerm (.var m), .lt (.var m) (csaTwoA nTerm)]
      [csaNodeInvForm Z X nTerm wTerm (.var m)] := by
  dsimp (config := { failIfUnchanged := false }) only
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  exact v0SubElim aTerm (.var m) (csaBase nTerm wTerm + 5)
    (v0W (.ax (.le aTerm (.var m))) (by v0m) (by v0m))
    fun l _ => by
      let mL := NumTerm.add aTerm (.var l)
      have hl_lt : V0ExtProof [.eq (.var m) mL, .lt (.var m) (csaTwoA nTerm)] [.lt (.var l) aTerm] :=
        v0A2 (.eq (.var m) mL) (.lt (.var m) (csaTwoA nTerm)) (.lt (.var l) aTerm) rfl rfl rfl
          fun ρ L h1 h2 => by
            dsimp only [mL, aTerm, csaTwoA, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      have hInvL : V0ExtProof [bfvForm spec Z, .lt (.var l) aTerm]
          [csaNodeInvForm Z X nTerm wTerm mL] := by
        let pvl := max (csaBase nTerm wTerm) mL.maxVar + 1
        refine .andR _ _ ?_ ?_
        · have h0lt : V0ExtProof [] [.lt .zero aTerm] :=
            v0ArithTrue (.lt .zero aTerm) rfl fun _ _ => by
              simp [aTerm, satArithAtom, NumTerm.evalLen]
          have hnot0 : V0ExtProof [] [.neg (.and (.lt (.var l) .zero) (.mem (.var l) X))] :=
            .negR _ (v0AndL _ _ (v0W (v0ArithFalse (.lt (.var l) .zero) rfl fun _ _ => by
              simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m)))
          exact v0Cut1 (.lt .zero aTerm) (v0W h0lt (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_csa_leaf_sum X Z nTerm wTerm (.var l) .zero) (by v0m) (by v0m))
              (v0AndL _ _ (v0ImpElim _ _
                (v0W (.ax (.imp (.neg (.and (.lt (.var l) .zero) (.mem (.var l) X)))
                  (binEqForm (csaSumBV Z aTerm wTerm mL .zero) zeroBV wTerm))) (by v0m) (by v0m))
                (v0W hnot0 (by v0m) (by v0m)))))
        · exact v0BAllIntro pvl nTerm _
            (fun p => csaNodeInvStepBody Z X nTerm wTerm mL (.var p))
            (fun p _ => csaNodeInvStepBody_shape Z X nTerm wTerm mL mL (.var pvl) (.var p) _ _
              (fun y _ _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [pvl]; omega)])
              (fun ρ L _ => evalSub_upd1_fresh pvl (t := mL) (by dsimp only [pvl]; omega) (.var p) ρ L)
              (fun _ _ _ => by dsimp only [pvl, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
            (fun p _ => by
              let vTerm := NumTerm.add aTerm (.var p)
              let Smp := csaSumBV Z aTerm wTerm mL (.var p)
              let Smp1 := csaSumBV Z aTerm wTerm mL (.add (.var p) .one)
              have hp_a : V0ExtProof [.lt (.var p) nTerm] [.lt (.var p) aTerm] :=
                v0A1 (.lt (.var p) nTerm) (.lt (.var p) aTerm) rfl rfl fun ρ L h1 => by
                  dsimp only [aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
              have hp1_a : V0ExtProof [.lt (.var p) nTerm] [.lt (.add (.var p) .one) aTerm] :=
                v0A1 (.lt (.var p) nTerm) (.lt (.add (.var p) .one) aTerm) rfl rfl fun ρ L h1 => by
                  dsimp only [aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
              have hhp : V0ExtProof [.lt (.var l) aTerm, .lt (.var p) aTerm]
                  [(inHeapForm aTerm mL vTerm).iff (.eq (.var l) (.var p))] :=
                v0Cut1 (.le aTerm mL)
                  (v0W (v0ArithTrue (.le aTerm mL) rfl fun _ _ => by
                    simp [mL, satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
                  (v0Cut1 (.lt mL (.add aTerm aTerm))
                    (v0A1 (.lt (.var l) aTerm) (.lt mL (.add aTerm aTerm)) rfl rfl fun ρ L h1 => by
                      dsimp only [mL, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                    (v0Cut1 (.le aTerm vTerm)
                      (v0W (v0ArithTrue (.le aTerm vTerm) rfl fun _ _ => by
                        simp [vTerm, satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
                      (v0Cut1 (.lt vTerm (.add aTerm aTerm))
                        (v0A1 (.lt (.var p) aTerm) (.lt vTerm (.add aTerm aTerm)) rfl rfl fun ρ L h1 => by
                          dsimp only [vTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                        (v0Cut1 ((inHeapForm aTerm mL vTerm).iff (.eq mL vTerm))
                          (v0W (v0_inHeap_leaf aTerm mL vTerm) (by v0m) (by v0m))
                          (v0Cut1 ((SigmaB0Form.eq mL vTerm).iff (.eq (.var l) (.var p)))
                            (v0IffR _ _
                              (v0A1 (.eq mL vTerm) (.eq (.var l) (.var p)) rfl rfl fun ρ L h1 => by
                                dsimp only [mL, vTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                              (v0A1 (.eq (.var l) (.var p)) (.eq mL vTerm) rfl rfl fun ρ L h1 => by
                                dsimp only [mL, vTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega))
                            (v0W (v0IffTrans (inHeapForm aTerm mL vTerm) (.eq mL vTerm)
                              (.eq (.var l) (.var p))) (by v0m) (by v0m)))))))
              have h01eq : V0ExtProof [] [binEqForm oneBV (binSumBV zeroBV oneBV) wTerm] :=
                v0Cut1 (binEqForm (binSumBV zeroBV oneBV) (binSumBV oneBV zeroBV) wTerm)
                  (v0_binSum_comm zeroBV oneBV wTerm)
                  (v0Cut1 (binEqForm (binSumBV oneBV zeroBV) oneBV wTerm)
                    (v0W (v0_binSum_zero oneBV wTerm) (by v0m) (by v0m))
                    (v0Cut1 (binEqForm (binSumBV zeroBV oneBV) oneBV wTerm)
                      (v0W (v0_binEq_trans (binSumBV zeroBV oneBV) (binSumBV oneBV zeroBV) oneBV wTerm)
                        (by v0m) (by v0m))
                      (v0W (v0_binEq_symm (binSumBV zeroBV oneBV) oneBV wTerm) (by v0m) (by v0m))))
              have hNeqCase : ∀ Γn : List SigmaB0Form,
                  V0ExtProof Γn [.neg (.eq (.var l) (.var p))] →
                  V0ExtProof Γn [((SigmaB0Form.lt (.var l) (.add (.var p) .one)).iff (.lt (.var l) (.var p)))] →
                  V0ExtProof ((inHeapForm aTerm mL vTerm).iff (.eq (.var l) (.var p)) ::
                    (.imp (.neg (.and (.lt (.var l) (.var p)) (.mem (.var l) X))) (binEqForm Smp zeroBV wTerm)) ::
                    (.imp (.and (.lt (.var l) (.var p)) (.mem (.var l) X)) (binEqForm Smp oneBV wTerm)) ::
                    (.imp (.neg (.and (.lt (.var l) (.add (.var p) .one)) (.mem (.var l) X)))
                      (binEqForm Smp1 zeroBV wTerm)) ::
                    (.imp (.and (.lt (.var l) (.add (.var p) .one)) (.mem (.var l) X))
                      (binEqForm Smp1 oneBV wTerm)) :: Γn)
                    [csaNodeInvStepBody Z X nTerm wTerm mL (.var p)] := fun Γn hne hltIff =>
                v0Cut1 _ (v0W hne (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hltIff (by v0m) (by v0m))
                    (v0CaseSplit (.and (.lt (.var l) (.var p)) (.mem (.var l) X))
                      (v0Cut1 (binEqForm Smp oneBV wTerm)
                        (v0W (buildV0ExtTT (v0EnvOf [.and (.lt (.var l) (.var p)) (.mem (.var l) X),
                            binEqForm Smp oneBV wTerm]) 2 [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl)
                          (by v0m) (by v0m))
                        (v0Cut1 (binEqForm Smp1 oneBV wTerm)
                          (v0W (buildV0ExtTT (v0EnvOf [.lt (.var l) (.var p),
                              .lt (.var l) (.add (.var p) .one), .mem (.var l) X, binEqForm Smp1 oneBV wTerm]) 4
                            [.and (.atom 0) (.atom 2), .iff (.atom 1) (.atom 0),
                             .imp (.and (.atom 1) (.atom 2)) (.atom 3)] [.atom 3] rfl) (by v0m) (by v0m))
                          (v0Cut1 (binEqForm Smp1 Smp wTerm)
                            (v0W (v0_binEq_both Smp1 Smp oneBV wTerm) (by v0m) (by v0m))
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, inHeapForm aTerm mL vTerm,
                                .eq (.var l) (.var p), binEqForm Smp1 Smp wTerm,
                                binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 5
                              [.iff (.atom 1) (.atom 2), .neg (.atom 2), .atom 3]
                              [.and (.imp (.neg (.atom 0)) (.atom 3))
                                (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 3))
                                      (.imp (.and (.atom 0) (.atom 1)) (.atom 4)))] rfl) (by v0m) (by v0m)))))
                      (v0Cut1 (binEqForm Smp zeroBV wTerm)
                        (v0W (buildV0ExtTT (v0EnvOf [.and (.lt (.var l) (.var p)) (.mem (.var l) X),
                            binEqForm Smp zeroBV wTerm]) 2 [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)]
                          [.atom 1] rfl) (by v0m) (by v0m))
                        (v0Cut1 (binEqForm Smp1 zeroBV wTerm)
                          (v0W (buildV0ExtTT (v0EnvOf [.lt (.var l) (.var p),
                              .lt (.var l) (.add (.var p) .one), .mem (.var l) X, binEqForm Smp1 zeroBV wTerm]) 4
                            [.neg (.and (.atom 0) (.atom 2)), .iff (.atom 1) (.atom 0),
                             .imp (.neg (.and (.atom 1) (.atom 2))) (.atom 3)] [.atom 3] rfl)
                            (by v0m) (by v0m))
                          (v0Cut1 (binEqForm Smp1 Smp wTerm)
                            (v0W (v0_binEq_both Smp1 Smp zeroBV wTerm) (by v0m) (by v0m))
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, inHeapForm aTerm mL vTerm,
                                .eq (.var l) (.var p), binEqForm Smp1 Smp wTerm,
                                binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 5
                              [.iff (.atom 1) (.atom 2), .neg (.atom 2), .atom 3]
                              [.and (.imp (.neg (.atom 0)) (.atom 3))
                                (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 3))
                                      (.imp (.and (.atom 0) (.atom 1)) (.atom 4)))] rfl) (by v0m) (by v0m)))))))
              refine v0Cut1 (.lt (.var p) aTerm) (v0W hp_a (by v0m) (by v0m))
                (v0Cut1 (.lt (.add (.var p) .one) aTerm) (v0W hp1_a (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hhp (by v0m) (by v0m))
                    (v0Cut1 _ (v0W (v0_csa_leaf_sum X Z nTerm wTerm (.var l) (.var p)) (by v0m) (by v0m))
                      (v0AndL _ _
                        (v0Cut1 _ (v0W (v0_csa_leaf_sum X Z nTerm wTerm (.var l) (.add (.var p) .one))
                            (by v0m) (by v0m))
                          (v0AndL _ _ ?_))))))
              exact v0ArithOr (.le (.var l) (.var p)) (.lt (.var p) (.var l)) rfl rfl
                (fun ρ _ => by
                  dsimp only [satArithAtom, NumTerm.evalLen]
                  by_cases h1 : ρ l ≤ ρ p; left; exact decide_eq_true h1; right; exact decide_eq_true (by omega))
                (v0ArithOr (.le (.var p) (.var l)) (.lt (.var l) (.var p)) rfl rfl
                  (fun ρ _ => by
                    dsimp only [satArithAtom, NumTerm.evalLen]
                    by_cases h1 : ρ p ≤ ρ l; left; exact decide_eq_true h1; right; exact decide_eq_true (by omega))
                  (by
                    have heqlp : V0ExtProof [.le (.var l) (.var p), .le (.var p) (.var l)]
                        [.eq (.var l) (.var p)] :=
                      v0A2 (.le (.var l) (.var p)) (.le (.var p) (.var l)) (.eq (.var l) (.var p)) rfl rfl rfl
                        fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
                    have hnlt : V0ExtProof [.eq (.var l) (.var p)] [.neg (.lt (.var l) (.var p))] :=
                      .negR _ (v0ABot2 (.eq (.var l) (.var p)) (.lt (.var l) (.var p)) rfl rfl
                        fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
                    have hlt1 : V0ExtProof [.eq (.var l) (.var p)] [.lt (.var l) (.add (.var p) .one)] :=
                      v0A1 (.eq (.var l) (.var p)) (.lt (.var l) (.add (.var p) .one)) rfl rfl
                        fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
                    exact v0Cut1 (.eq (.var l) (.var p)) (v0W heqlp (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hnlt (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hlt1 (by v0m) (by v0m))
                        (v0Cut1 ((SigmaB0Form.mem (.var l) X).iff (.mem (.var p) X))
                          (v0W (v0_memCong_iff (.var l) (.var p) X) (by v0m) (by v0m))
                          (v0Cut1 (binEqForm Smp zeroBV wTerm)
                            (v0W (buildV0ExtTT (v0EnvOf [.lt (.var l) (.var p), .mem (.var l) X,
                                binEqForm Smp zeroBV wTerm]) 3
                              [.neg (.atom 0), .imp (.neg (.and (.atom 0) (.atom 1))) (.atom 2)]
                              [.atom 2] rfl) (by v0m) (by v0m))
                            (v0CaseSplit (.mem (.var p) X)
                              (v0Cut1 (binEqForm Smp1 oneBV wTerm)
                                (v0W (buildV0ExtTT (v0EnvOf [.lt (.var l) (.add (.var p) .one),
                                    .mem (.var l) X, .mem (.var p) X, binEqForm Smp1 oneBV wTerm]) 4
                                  [.atom 0, .atom 2, .iff (.atom 1) (.atom 2),
                                   .imp (.and (.atom 0) (.atom 1)) (.atom 3)] [.atom 3] rfl)
                                  (by v0m) (by v0m))
                                (v0Cut1 (binEqForm oneBV oneBV wTerm)
                                  (v0W (v0_binEq_refl oneBV wTerm) (by v0m) (by v0m))
                                  (v0Cut1 (binEqForm (binSumBV zeroBV oneBV) (binSumBV Smp oneBV) wTerm)
                                    (v0Cut1 (binEqForm zeroBV Smp wTerm)
                                      (v0W (v0_binEq_symm Smp zeroBV wTerm) (by v0m) (by v0m))
                                      (v0W (v0_binEq_binSum_congr zeroBV Smp oneBV oneBV wTerm)
                                        (by v0m) (by v0m)))
                                    (v0Cut1 (binEqForm oneBV (binSumBV Smp oneBV) wTerm)
                                      (v0Cut1 _ (v0W h01eq (by v0m) (by v0m))
                                        (v0W (v0_binEq_trans oneBV (binSumBV zeroBV oneBV) (binSumBV Smp oneBV) wTerm)
                                          (by v0m) (by v0m)))
                                      (v0Cut1 (binEqForm Smp1 (binSumBV Smp oneBV) wTerm)
                                        (v0W (v0_binEq_trans Smp1 oneBV (binSumBV Smp oneBV) wTerm)
                                          (by v0m) (by v0m))
                                        (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X,
                                            inHeapForm aTerm mL vTerm, .eq (.var l) (.var p),
                                            binEqForm Smp1 Smp wTerm,
                                            binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 5
                                          [.atom 0, .atom 2, .iff (.atom 1) (.atom 2), .atom 4]
                                          [.and (.imp (.neg (.atom 0)) (.atom 3))
                                            (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 3))
                                                  (.imp (.and (.atom 0) (.atom 1)) (.atom 4)))] rfl)
                                          (by v0m) (by v0m)))))))
                              (v0Cut1 (binEqForm Smp1 zeroBV wTerm)
                                (v0W (buildV0ExtTT (v0EnvOf [.lt (.var l) (.add (.var p) .one),
                                    .mem (.var l) X, .mem (.var p) X, binEqForm Smp1 zeroBV wTerm]) 4
                                  [.neg (.atom 2), .iff (.atom 1) (.atom 2),
                                   .imp (.neg (.and (.atom 0) (.atom 1))) (.atom 3)] [.atom 3] rfl)
                                  (by v0m) (by v0m))
                                (v0Cut1 (binEqForm Smp1 Smp wTerm)
                                  (v0W (v0_binEq_both Smp1 Smp zeroBV wTerm) (by v0m) (by v0m))
                                  (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X,
                                      inHeapForm aTerm mL vTerm, .eq (.var l) (.var p),
                                      binEqForm Smp1 Smp wTerm,
                                      binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 5
                                    [.neg (.atom 0), .atom 3]
                                    [.and (.imp (.neg (.atom 0)) (.atom 3))
                                      (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 3))
                                            (.imp (.and (.atom 0) (.atom 1)) (.atom 4)))] rfl)
                                    (by v0m) (by v0m))))))))))
                  (v0W (hNeqCase [.lt (.var l) (.var p)]
                    (.negR _ (v0ABot2 (.lt (.var l) (.var p)) (.eq (.var l) (.var p)) rfl rfl
                      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
                    (v0IffR _ _
                      (v0A1 (.lt (.var l) (.var p)) (.lt (.var l) (.var p)) rfl rfl
                        (fun _ _ h => h))
                      (v0A1 (.lt (.var l) (.var p)) (.lt (.var l) (.add (.var p) .one)) rfl rfl
                        fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)))
                    (by v0m) (by v0m)))
                (v0W (hNeqCase [.lt (.var p) (.var l)]
                  (.negR _ (v0ABot2 (.lt (.var p) (.var l)) (.eq (.var l) (.var p)) rfl rfl
                    fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
                  (v0IffR _ _
                    (v0A2 (.lt (.var p) (.var l)) (.lt (.var l) (.add (.var p) .one))
                      (.lt (.var l) (.var p)) rfl rfl rfl fun ρ L h1 h2 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                    (v0A1 (.lt (.var l) (.var p)) (.lt (.var l) (.add (.var p) .one)) rfl rfl
                      fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)))
                  (by v0m) (by v0m)))
      have hconv := (v0ShapeEqCond [.eq (.var m) mL] (by v0m)
        (csaNodeInvForm Z X nTerm wTerm mL) (csaNodeInvForm Z X nTerm wTerm (.var m))
        (csaNodeInvForm_shape Z X nTerm wTerm mL (.var m) NumTerm.var NumTerm.var
          (fun _ _ _ _ _ => rfl) fun ρ L hC => by
            have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
            dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; exact h1.symm)).1
      exact v0Cut1 (.lt (.var l) aTerm) (v0W hl_lt (by v0m) (by v0m))
        (v0Cut1 _ (v0W hInvL (by v0m) (by v0m)) (v0W hconv (by v0m) (by v0m)))

private def v0_sum_step_eq (Smp Smp1 Lp Lp1 Rp Rp1 : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm Smp (binSumBV Lp Rp) wTerm, binEqForm Smp1 (binSumBV Lp1 Rp1) wTerm,
      binEqForm Lp1 Lp wTerm, binEqForm Rp1 Rp wTerm] [binEqForm Smp1 Smp wTerm] :=
  v0Cut1 (binEqForm (binSumBV Lp1 Rp1) (binSumBV Lp Rp) wTerm)
    (v0W (v0_binEq_binSum_congr Lp1 Lp Rp1 Rp wTerm) (by v0m) (by v0m))
    (v0Cut1 (binEqForm Smp1 (binSumBV Lp Rp) wTerm)
      (v0W (v0_binEq_trans Smp1 (binSumBV Lp1 Rp1) (binSumBV Lp Rp) wTerm) (by v0m) (by v0m))
      (v0W (v0_binEq_both Smp1 Smp (binSumBV Lp Rp) wTerm) (by v0m) (by v0m)))

private def v0_sum_step_right1 (Smp Smp1 Lp Lp1 Rp Rp1 : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm Smp (binSumBV Lp Rp) wTerm, binEqForm Smp1 (binSumBV Lp1 Rp1) wTerm,
      binEqForm Lp1 Lp wTerm, binEqForm Rp1 (binSumBV Rp oneBV) wTerm]
      [binEqForm Smp1 (binSumBV Smp oneBV) wTerm] :=
  v0Cut1 (binEqForm (binSumBV Lp1 Rp1) (binSumBV Lp (binSumBV Rp oneBV)) wTerm)
    (v0W (v0_binEq_binSum_congr Lp1 Lp Rp1 (binSumBV Rp oneBV) wTerm) (by v0m) (by v0m))
    (v0Cut1 (binEqForm (binSumBV Lp (binSumBV Rp oneBV)) (binSumBV (binSumBV Lp Rp) oneBV) wTerm)
      (v0Cut1 _ (v0W (v0_binSum_assoc Lp Rp oneBV wTerm) (by v0m) (by v0m))
        (v0W (v0_binEq_symm (binSumBV (binSumBV Lp Rp) oneBV) (binSumBV Lp (binSumBV Rp oneBV)) wTerm)
          (by v0m) (by v0m)))
      (v0Cut1 (binEqForm (binSumBV Lp1 Rp1) (binSumBV (binSumBV Lp Rp) oneBV) wTerm)
        (v0W (v0_binEq_trans (binSumBV Lp1 Rp1) (binSumBV Lp (binSumBV Rp oneBV))
          (binSumBV (binSumBV Lp Rp) oneBV) wTerm) (by v0m) (by v0m))
        (v0Cut1 (binEqForm Smp1 (binSumBV (binSumBV Lp Rp) oneBV) wTerm)
          (v0W (v0_binEq_trans Smp1 (binSumBV Lp1 Rp1) (binSumBV (binSumBV Lp Rp) oneBV) wTerm)
            (by v0m) (by v0m))
          (v0Cut1 (binEqForm (binSumBV (binSumBV Lp Rp) oneBV) (binSumBV Smp oneBV) wTerm)
            (v0Cut1 (binEqForm (binSumBV Lp Rp) Smp wTerm)
              (v0W (v0_binEq_symm Smp (binSumBV Lp Rp) wTerm) (by v0m) (by v0m))
              (v0Cut1 (binEqForm oneBV oneBV wTerm) (v0W (v0_binEq_refl oneBV wTerm) (by v0m) (by v0m))
                (v0W (v0_binEq_binSum_congr (binSumBV Lp Rp) Smp oneBV oneBV wTerm) (by v0m) (by v0m))))
            (v0W (v0_binEq_trans Smp1 (binSumBV (binSumBV Lp Rp) oneBV) (binSumBV Smp oneBV) wTerm)
              (by v0m) (by v0m))))))

private def v0_sum_step_left1 (Smp Smp1 Lp Lp1 Rp Rp1 : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm Smp (binSumBV Lp Rp) wTerm, binEqForm Smp1 (binSumBV Lp1 Rp1) wTerm,
      binEqForm Lp1 (binSumBV Lp oneBV) wTerm, binEqForm Rp1 Rp wTerm]
      [binEqForm Smp1 (binSumBV Smp oneBV) wTerm] :=
  v0Cut1 (binEqForm Smp (binSumBV Rp Lp) wTerm)
    (v0Cut1 _ (v0W (v0_binSum_comm Lp Rp wTerm) (by v0m) (by v0m))
      (v0W (v0_binEq_trans Smp (binSumBV Lp Rp) (binSumBV Rp Lp) wTerm) (by v0m) (by v0m)))
    (v0Cut1 (binEqForm Smp1 (binSumBV Rp1 Lp1) wTerm)
      (v0Cut1 _ (v0W (v0_binSum_comm Lp1 Rp1 wTerm) (by v0m) (by v0m))
        (v0W (v0_binEq_trans Smp1 (binSumBV Lp1 Rp1) (binSumBV Rp1 Lp1) wTerm) (by v0m) (by v0m)))
      (v0W (v0_sum_step_right1 Smp Smp1 Rp Rp1 Lp Lp1 wTerm) (by v0m) (by v0m)))

private def v0_csa_internal_inv (X Z : Nat) (nTerm wTerm mTerm : NumTerm) :
    let spec := csaBFVSpec X nTerm wTerm
    let aTerm := csaATerm nTerm
    let mL := NumTerm.add mTerm mTerm; let mR := NumTerm.add mL .one
    V0ExtProof [bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm,
      csaNodeInvForm Z X nTerm wTerm mL, csaNodeInvForm Z X nTerm wTerm mR]
      [csaNodeInvForm Z X nTerm wTerm mTerm] := by
  dsimp (config := { failIfUnchanged := false }) only
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  let mL := NumTerm.add mTerm mTerm; let mR := NumTerm.add mL .one
  let pv := max (csaBase nTerm wTerm) mTerm.maxVar + 1
  let pvL := max (csaBase nTerm wTerm) mL.maxVar + 1
  let pvR := max (csaBase nTerm wTerm) mR.maxVar + 1
  refine v0W (Γ := csaNodeInvForm Z X nTerm wTerm mL :: csaNodeInvForm Z X nTerm wTerm mR ::
      [bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm])
    (Δ := [csaNodeInvForm Z X nTerm wTerm mTerm]) ?_ (by v0m) (by v0m)
  refine v0AndL _ _ (v0SwapL _ _ (v0SwapL (binEqForm (csaSumBV Z aTerm wTerm mL .zero) zeroBV wTerm) _
    (v0W (Γ := csaNodeInvForm Z X nTerm wTerm mR ::
        binEqForm (csaSumBV Z aTerm wTerm mL .zero) zeroBV wTerm ::
        .bAll pvL nTerm (csaNodeInvStepBody Z X nTerm wTerm mL (.var pvL)) ::
        [bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm])
      (Δ := [csaNodeInvForm Z X nTerm wTerm mTerm]) ?_ (by v0m) (by v0m))))
  refine v0AndL _ _ (.andR _ _ ?_ ?_)
  · have h0lt : V0ExtProof [] [.lt .zero aTerm] :=
      v0ArithTrue (.lt .zero aTerm) rfl fun _ _ => by
        simp [aTerm, satArithAtom, NumTerm.evalLen]
    exact v0Cut1 (.lt .zero aTerm) (v0W h0lt (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_csa_internal_sum X Z nTerm wTerm mTerm .zero) (by v0m) (by v0m))
        (v0Cut1 (binEqForm (binSumBV (csaSumBV Z aTerm wTerm mL .zero) (csaSumBV Z aTerm wTerm mR .zero))
            (binSumBV zeroBV zeroBV) wTerm)
          (v0W (v0_binEq_binSum_congr (csaSumBV Z aTerm wTerm mL .zero) zeroBV
            (csaSumBV Z aTerm wTerm mR .zero) zeroBV wTerm) (by v0m) (by v0m))
          (v0Cut1 (binEqForm (binSumBV zeroBV zeroBV) zeroBV wTerm)
            (v0W (v0_binSum_zero zeroBV wTerm) (by v0m) (by v0m))
            (v0Cut1 (binEqForm (binSumBV (csaSumBV Z aTerm wTerm mL .zero) (csaSumBV Z aTerm wTerm mR .zero))
                zeroBV wTerm)
              (v0W (v0_binEq_trans
                (binSumBV (csaSumBV Z aTerm wTerm mL .zero) (csaSumBV Z aTerm wTerm mR .zero))
                (binSumBV zeroBV zeroBV) zeroBV wTerm) (by v0m) (by v0m))
              (v0W (v0_binEq_trans (csaSumBV Z aTerm wTerm mTerm .zero)
                (binSumBV (csaSumBV Z aTerm wTerm mL .zero) (csaSumBV Z aTerm wTerm mR .zero))
                zeroBV wTerm) (by v0m) (by v0m))))))
  · exact v0BAllIntro pv nTerm _
      (fun p => csaNodeInvStepBody Z X nTerm wTerm mTerm (.var p))
      (fun p _ => csaNodeInvStepBody_shape Z X nTerm wTerm mTerm mTerm (.var pv) (.var p) _ _
        (fun y _ _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [pv]; omega)])
        (fun ρ L _ => evalSub_upd1_fresh pv (t := mTerm) (by dsimp only [pv]; omega) (.var p) ρ L)
        (fun _ _ _ => by dsimp only [pv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      (fun p _ => by
        let vTerm := NumTerm.add aTerm (.var p)
        let Smp := csaSumBV Z aTerm wTerm mTerm (.var p)
        let Smp1 := csaSumBV Z aTerm wTerm mTerm (.add (.var p) .one)
        let Lp := csaSumBV Z aTerm wTerm mL (.var p)
        let Lp1 := csaSumBV Z aTerm wTerm mL (.add (.var p) .one)
        let Rp := csaSumBV Z aTerm wTerm mR (.var p)
        let Rp1 := csaSumBV Z aTerm wTerm mR (.add (.var p) .one)
        let hpM := inHeapForm aTerm mTerm vTerm
        let hpL := inHeapForm aTerm mL vTerm
        let hpR := inHeapForm aTerm mR vTerm
        have hp_a : V0ExtProof [.lt (.var p) nTerm] [.lt (.var p) aTerm] :=
          v0A1 (.lt (.var p) nTerm) (.lt (.var p) aTerm) rfl rfl fun ρ L h1 => by
            dsimp only [aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hp1_a : V0ExtProof [.lt (.var p) nTerm] [.lt (.add (.var p) .one) aTerm] :=
          v0A1 (.lt (.var p) nTerm) (.lt (.add (.var p) .one) aTerm) rfl rfl fun ρ L h1 => by
            dsimp only [aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hpart : V0ExtProof [.lt .zero mTerm, .lt mTerm aTerm, .lt (.var p) aTerm]
            [.and (.neg (.and hpL hpR)) (hpM.iff (.or hpL hpR))] :=
          v0Cut1 (.le aTerm vTerm)
            (v0W (v0ArithTrue (.le aTerm vTerm) rfl fun _ _ => by simp [vTerm, satArithAtom, NumTerm.evalLen])
              (by v0m) (by v0m))
            (v0Cut1 (.lt vTerm (.add aTerm aTerm))
              (v0A1 (.lt (.var p) aTerm) (.lt vTerm (.add aTerm aTerm)) rfl rfl fun ρ L h1 => by
                dsimp only [vTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
              (v0W (v0_inHeap_internal aTerm mTerm vTerm) (by v0m) (by v0m)))
        let Γp : List SigmaB0Form := [.lt (.var p) nTerm,
          binEqForm (csaSumBV Z aTerm wTerm mR .zero) zeroBV wTerm,
          .bAll pvR nTerm (csaNodeInvStepBody Z X nTerm wTerm mR (.var pvR)),
          binEqForm (csaSumBV Z aTerm wTerm mL .zero) zeroBV wTerm,
          .bAll pvL nTerm (csaNodeInvStepBody Z X nTerm wTerm mL (.var pvL)),
          bfvForm spec Z, .lt .zero mTerm, .lt mTerm aTerm]
        refine v0W (v0BAllUse pvL nTerm (.var p) (Γ := Γp)
          (Δ := [csaNodeInvStepBody Z X nTerm wTerm mTerm (.var p)])
          (csaNodeInvStepBody Z X nTerm wTerm mL (.var pvL))
          (csaNodeInvStepBody Z X nTerm wTerm mL (.var p))
          (csaNodeInvStepBody_shape Z X nTerm wTerm mL mL (.var pvL) (.var p) _ _
            (fun y _ _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [pvL]; omega)])
            (fun ρ L _ => evalSub_upd1_fresh pvL (t := mL) (by dsimp only [pvL]; omega) (.var p) ρ L)
            (fun _ _ _ => by dsimp only [pvL, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
          (v0W (.ax (.lt (.var p) nTerm)) (by v0m) (by v0m)) ?_) (by v0m) (by v0m)
        refine v0W (v0BAllUse pvR nTerm (.var p) (Γ := csaNodeInvStepBody Z X nTerm wTerm mL (.var p) :: Γp)
          (Δ := [csaNodeInvStepBody Z X nTerm wTerm mTerm (.var p)])
          (csaNodeInvStepBody Z X nTerm wTerm mR (.var pvR))
          (csaNodeInvStepBody Z X nTerm wTerm mR (.var p))
          (csaNodeInvStepBody_shape Z X nTerm wTerm mR mR (.var pvR) (.var p) _ _
            (fun y _ _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [pvR]; omega)])
            (fun ρ L _ => evalSub_upd1_fresh pvR (t := mR) (by dsimp only [pvR]; omega) (.var p) ρ L)
            (fun _ _ _ => by dsimp only [pvR, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
          (v0W (.ax (.lt (.var p) nTerm)) (by v0m) (by v0m)) ?_) (by v0m) (by v0m)
        refine v0Cut1 (.lt (.var p) aTerm) (v0W hp_a (by v0m) (by v0m))
          (v0Cut1 (.lt (.add (.var p) .one) aTerm) (v0W hp1_a (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_csa_internal_sum X Z nTerm wTerm mTerm (.var p)) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_csa_internal_sum X Z nTerm wTerm mTerm (.add (.var p) .one))
                  (by v0m) (by v0m))
                (v0Cut1 _ (v0W hpart (by v0m) (by v0m)) ?_))))
        refine v0CaseSplit (.mem (.var p) X) ?_ ?_
        · refine v0CaseSplit hpL (v0CaseSplit hpR ?_ ?_) (v0CaseSplit hpR ?_ ?_)
          · exact v0W (buildV0ExtTT (v0EnvOf [hpL, hpR, hpM]) 3
              [.atom 0, .atom 1, .and (.neg (.and (.atom 0) (.atom 1)))
                (.iff (.atom 2) (.or (.atom 0) (.atom 1)))] [] rfl) (by v0m) (by v0m)
          · exact v0Cut1 (binEqForm Lp1 (binSumBV Lp oneBV) wTerm)
              (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpL, binEqForm Lp1 Lp wTerm,
                  binEqForm Lp1 (binSumBV Lp oneBV) wTerm]) 4
                [.atom 0, .atom 1,
                 .and (.imp (.neg (.atom 0)) (.atom 2))
                   (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                         (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 3] rfl)
                (by v0m) (by v0m))
              (v0Cut1 (binEqForm Rp1 Rp wTerm)
                (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpR, binEqForm Rp1 Rp wTerm,
                    binEqForm Rp1 (binSumBV Rp oneBV) wTerm]) 4
                  [.atom 0, .neg (.atom 1),
                   .and (.imp (.neg (.atom 0)) (.atom 2))
                     (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                           (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 2] rfl)
                  (by v0m) (by v0m))
                (v0Cut1 (binEqForm Smp1 (binSumBV Smp oneBV) wTerm)
                  (v0W (v0_sum_step_left1 Smp Smp1 Lp Lp1 Rp Rp1 wTerm) (by v0m) (by v0m))
                  (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpL, hpR, hpM,
                      binEqForm Smp1 Smp wTerm, binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 6
                    [.atom 0, .atom 1, .atom 5,
                     .and (.neg (.and (.atom 1) (.atom 2))) (.iff (.atom 3) (.or (.atom 1) (.atom 2)))]
                    [.and (.imp (.neg (.atom 0)) (.atom 4))
                      (.and (.imp (.and (.atom 0) (.neg (.atom 3))) (.atom 4))
                            (.imp (.and (.atom 0) (.atom 3)) (.atom 5)))] rfl) (by v0m) (by v0m))))
          · exact v0Cut1 (binEqForm Lp1 Lp wTerm)
              (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpL, binEqForm Lp1 Lp wTerm,
                  binEqForm Lp1 (binSumBV Lp oneBV) wTerm]) 4
                [.atom 0, .neg (.atom 1),
                 .and (.imp (.neg (.atom 0)) (.atom 2))
                   (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                         (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 2] rfl)
                (by v0m) (by v0m))
              (v0Cut1 (binEqForm Rp1 (binSumBV Rp oneBV) wTerm)
                (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpR, binEqForm Rp1 Rp wTerm,
                    binEqForm Rp1 (binSumBV Rp oneBV) wTerm]) 4
                  [.atom 0, .atom 1,
                   .and (.imp (.neg (.atom 0)) (.atom 2))
                     (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                           (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 3] rfl)
                  (by v0m) (by v0m))
                (v0Cut1 (binEqForm Smp1 (binSumBV Smp oneBV) wTerm)
                  (v0W (v0_sum_step_right1 Smp Smp1 Lp Lp1 Rp Rp1 wTerm) (by v0m) (by v0m))
                  (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpL, hpR, hpM,
                      binEqForm Smp1 Smp wTerm, binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 6
                    [.atom 0, .atom 2, .atom 5,
                     .and (.neg (.and (.atom 1) (.atom 2))) (.iff (.atom 3) (.or (.atom 1) (.atom 2)))]
                    [.and (.imp (.neg (.atom 0)) (.atom 4))
                      (.and (.imp (.and (.atom 0) (.neg (.atom 3))) (.atom 4))
                            (.imp (.and (.atom 0) (.atom 3)) (.atom 5)))] rfl) (by v0m) (by v0m))))
          · exact v0Cut1 (binEqForm Lp1 Lp wTerm)
              (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpL, binEqForm Lp1 Lp wTerm,
                  binEqForm Lp1 (binSumBV Lp oneBV) wTerm]) 4
                [.atom 0, .neg (.atom 1),
                 .and (.imp (.neg (.atom 0)) (.atom 2))
                   (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                         (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 2] rfl)
                (by v0m) (by v0m))
              (v0Cut1 (binEqForm Rp1 Rp wTerm)
                (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpR, binEqForm Rp1 Rp wTerm,
                    binEqForm Rp1 (binSumBV Rp oneBV) wTerm]) 4
                  [.atom 0, .neg (.atom 1),
                   .and (.imp (.neg (.atom 0)) (.atom 2))
                     (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                           (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 2] rfl)
                  (by v0m) (by v0m))
                (v0Cut1 (binEqForm Smp1 Smp wTerm)
                  (v0W (v0_sum_step_eq Smp Smp1 Lp Lp1 Rp Rp1 wTerm) (by v0m) (by v0m))
                  (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpL, hpR, hpM,
                      binEqForm Smp1 Smp wTerm, binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 6
                    [.atom 0, .neg (.atom 1), .neg (.atom 2), .atom 4,
                     .and (.neg (.and (.atom 1) (.atom 2))) (.iff (.atom 3) (.or (.atom 1) (.atom 2)))]
                    [.and (.imp (.neg (.atom 0)) (.atom 4))
                      (.and (.imp (.and (.atom 0) (.neg (.atom 3))) (.atom 4))
                            (.imp (.and (.atom 0) (.atom 3)) (.atom 5)))] rfl) (by v0m) (by v0m))))
        · exact v0Cut1 (binEqForm Lp1 Lp wTerm)
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpL, binEqForm Lp1 Lp wTerm,
                binEqForm Lp1 (binSumBV Lp oneBV) wTerm]) 4
              [.neg (.atom 0),
               .and (.imp (.neg (.atom 0)) (.atom 2))
                 (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                       (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 2] rfl)
              (by v0m) (by v0m))
            (v0Cut1 (binEqForm Rp1 Rp wTerm)
              (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpR, binEqForm Rp1 Rp wTerm,
                  binEqForm Rp1 (binSumBV Rp oneBV) wTerm]) 4
                [.neg (.atom 0),
                 .and (.imp (.neg (.atom 0)) (.atom 2))
                   (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                         (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 2] rfl)
                (by v0m) (by v0m))
              (v0Cut1 (binEqForm Smp1 Smp wTerm)
                (v0W (v0_sum_step_eq Smp Smp1 Lp Lp1 Rp Rp1 wTerm) (by v0m) (by v0m))
                (v0W (buildV0ExtTT (v0EnvOf [.mem (.var p) X, hpM,
                    binEqForm Smp1 Smp wTerm, binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 4
                  [.neg (.atom 0), .atom 2]
                  [.and (.imp (.neg (.atom 0)) (.atom 2))
                    (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                          (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] rfl) (by v0m) (by v0m)))))

private def v0_csa_root_inv (X Z : Nat) (nTerm wTerm : NumTerm) :
    V0ExtProof [bfvForm (csaBFVSpec X nTerm wTerm) Z] [csaNodeInvForm Z X nTerm wTerm .one] := by
  let spec := csaBFVSpec X nTerm wTerm
  let aTerm := csaATerm nTerm
  let twoA := csaTwoA nTerm
  let kx := csaBase nTerm wTerm + 6
  let mkDown (kTerm : NumTerm) : SigmaB0Form :=
    let mv := max (csaBase nTerm wTerm) kTerm.maxVar + 1
    .bAll mv twoA (.imp (.and (.lt .zero (.var mv)) (.le twoA (.add (.var mv) kTerm)))
      (csaNodeInvForm Z X nTerm wTerm (.var mv)))
  have hmk_shape : ∀ s : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var kx s) NumTerm.var (mkDown (.var kx)) (mkDown s) :=
    fun s => by
      let mv1 := max (csaBase nTerm wTerm) (NumTerm.var kx).maxVar + 1
      let mv2 := max (csaBase nTerm wTerm) s.maxVar + 1
      have hmv1_b : csaBase nTerm wTerm < mv1 := by dsimp only [mv1]; omega
      have hmv2_b : csaBase nTerm wTerm < mv2 := by dsimp only [mv2]; omega
      have hkx_b : csaBase nTerm wTerm < kx := by dsimp only [kx]; omega
      refine ⟨fun ρ L _ => evalSub_upd1_fresh kx (t := twoA)
          (by dsimp only [twoA, csaTwoA, csaATerm, kx, csaBase, NumTerm.maxVar]; omega) s ρ L,
        fun sm => ⟨⟨fun _ _ _ => by
            dsimp only [mv1, mv2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same],
          fun ρ L _ => by
            have ht1 := evalSub_congr (updateEnv (updateEnv NumTerm.var kx s) mv1 sm) NumTerm.var ρ L twoA
              fun y hy => by
                rw [updateEnv_ne _ _ (by
                      dsimp only [mv1, twoA, csaTwoA, csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega),
                    updateEnv_ne _ _ (by
                      dsimp only [kx, twoA, csaTwoA, csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega)]
            have ht2 := evalSub_upd1_fresh mv2 (t := twoA)
              (by dsimp only [mv2, twoA, csaTwoA, csaATerm, csaBase, NumTerm.maxVar]; omega) sm ρ L
            have hs2 := evalSub_upd1_fresh mv2 (t := s) (by dsimp only [mv2]; omega) sm ρ L
            have hkx_ne : kx ≠ mv1 := by dsimp only [mv1, kx, NumTerm.maxVar]; omega
            dsimp only [mv1, mv2, evalSub, NumTerm.evalLen] at ht1 ht2 hs2 ⊢
            rw [ht1, ht2, hs2, updateEnv_same, updateEnv_same, updateEnv_ne _ _ hkx_ne, updateEnv_same]⟩,
          csaNodeInvForm_shape Z X nTerm wTerm (.var mv1) (.var mv2) _ _
            (fun y hy _ _ _ => by
              rw [updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by omega)])
            (fun _ _ _ => by dsimp only [mv1, mv2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩
  have hbody_use : ∀ (kTerm mTerm : NumTerm),
      let mv := max (csaBase nTerm wTerm) kTerm.maxVar + 1
      V0ExtProof [mkDown kTerm, .lt mTerm twoA, .lt .zero mTerm, .le twoA (.add mTerm kTerm)]
        [csaNodeInvForm Z X nTerm wTerm mTerm] := fun kTerm mTerm => by
    let mv := max (csaBase nTerm wTerm) kTerm.maxVar + 1
    have hmv_b : csaBase nTerm wTerm < mv := by dsimp only [mv]; omega
    refine v0BAllUse mv twoA mTerm _
      (.imp (.and (.lt .zero mTerm) (.le twoA (.add mTerm kTerm))) (csaNodeInvForm Z X nTerm wTerm mTerm))
      ⟨⟨fun _ _ _ => by dsimp only [mv, evalSub, NumTerm.evalLen]; rw [updateEnv_same],
        fun ρ L _ => by
          have ht := evalSub_upd1_fresh mv (t := twoA)
            (by dsimp only [mv, twoA, csaTwoA, csaATerm, csaBase, NumTerm.maxVar]; omega) mTerm ρ L
          have hk := evalSub_upd1_fresh mv (t := kTerm) (by dsimp only [mv]; omega) mTerm ρ L
          dsimp only [mv, evalSub, NumTerm.evalLen] at ht hk ⊢
          rw [ht, hk, updateEnv_same]; try rfl⟩,
       csaNodeInvForm_shape Z X nTerm wTerm (.var mv) mTerm _ _
         (fun y _ _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
         (fun _ _ _ => by dsimp only [mv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; try rfl)⟩
      (v0W (.ax (.lt mTerm twoA)) (by v0m) (by v0m))
      (v0ImpElim _ _
        (v0W (.ax (.imp (.and (.lt .zero mTerm) (.le twoA (.add mTerm kTerm)))
          (csaNodeInvForm Z X nTerm wTerm mTerm))) (by v0m) (by v0m))
        (.andR _ _ (v0W (.ax (.lt .zero mTerm)) (by v0m) (by v0m))
          (v0W (.ax (.le twoA (.add mTerm kTerm))) (by v0m) (by v0m))))
  have hind : V0ExtProof [bfvForm spec Z] [mkDown twoA] :=
    v0IndClean kx mkDown twoA hmk_shape
      (by
        let mv0 := max (csaBase nTerm wTerm) NumTerm.zero.maxVar + 1
        exact v0BAllIntro mv0 twoA _
          (fun m => .imp (.and (.lt .zero (.var m)) (.le twoA (.add (.var m) .zero)))
            (csaNodeInvForm Z X nTerm wTerm (.var m)))
          (fun m _ => by
            have hmv0_b : csaBase nTerm wTerm < mv0 := by dsimp only [mv0]; omega
            exact ⟨⟨fun _ _ _ => by dsimp only [mv0, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl,
              fun ρ L _ => by
                have ht := evalSub_upd1_fresh mv0 (t := twoA)
                  (by dsimp only [mv0, twoA, csaTwoA, csaATerm, csaBase, NumTerm.maxVar]; omega) (.var m) ρ L
                dsimp only [mv0, evalSub, NumTerm.evalLen] at ht ⊢; rw [ht, updateEnv_same]; try rfl⟩,
            csaNodeInvForm_shape Z X nTerm wTerm (.var mv0) (.var m) _ _
              (fun y _ _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
              (fun _ _ _ => by dsimp only [mv0, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; try rfl)⟩)
          (fun m _ => v0ImpR _ _ (v0AndL _ _
            (v0ABot2 (.lt (.var m) twoA) (.le twoA (.add (.var m) .zero)) rfl rfl fun ρ L h1 h2 => by
              dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))))
      (fun k _ => by
        let k1 := NumTerm.add (.var k) .one
        let mvk1 := max (csaBase nTerm wTerm) k1.maxVar + 1
        exact v0BAllIntro mvk1 twoA _
          (fun m => .imp (.and (.lt .zero (.var m)) (.le twoA (.add (.var m) k1)))
            (csaNodeInvForm Z X nTerm wTerm (.var m)))
          (fun m _ => by
            have hmvk1_b : csaBase nTerm wTerm < mvk1 := by dsimp only [mvk1]; omega
            exact ⟨⟨fun _ _ _ => by dsimp only [mvk1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl,
              fun ρ L _ => by
                have ht := evalSub_upd1_fresh mvk1 (t := twoA)
                  (by dsimp only [mvk1, twoA, csaTwoA, csaATerm, csaBase, NumTerm.maxVar]; omega) (.var m) ρ L
                have hk := evalSub_upd1_fresh mvk1 (t := k1) (by dsimp only [mvk1]; omega) (.var m) ρ L
                dsimp only [mvk1, k1, evalSub, NumTerm.evalLen] at ht hk ⊢; rw [ht, hk, updateEnv_same]; try rfl⟩,
            csaNodeInvForm_shape Z X nTerm wTerm (.var mvk1) (.var m) _ _
              (fun y _ _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
              (fun _ _ _ => by dsimp only [mvk1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; try rfl)⟩)
          (fun m _ => v0ImpR _ _ (v0AndL _ _
            (v0ArithOr (.le twoA (.add (.var m) (.var k))) (.lt (.add (.var m) (.var k)) twoA) rfl rfl
              (fun ρ L => by
                dsimp only [satArithAtom, NumTerm.evalLen]
                by_cases h : twoA.evalLen ρ L ≤ ρ m + ρ k
                · left; exact decide_eq_true h
                · right; exact decide_eq_true (by omega))
              (v0W (hbody_use (.var k) (.var m)) (by v0m) (by v0m))
              (v0ArithOr (.le aTerm (.var m)) (.lt (.var m) aTerm) rfl rfl
                (fun ρ L => by
                  dsimp only [satArithAtom, NumTerm.evalLen]
                  by_cases h : aTerm.evalLen ρ L ≤ ρ m
                  · left; exact decide_eq_true h
                  · right; exact decide_eq_true (by omega))
                (v0W (v0_csa_leaf_inv X Z nTerm wTerm m) (by v0m) (by v0m))
                (by
                  let mL := NumTerm.add (.var m) (.var m)
                  let mR := NumTerm.add mL .one
                  have hmL_inv : V0ExtProof [.lt (.var m) aTerm, .lt .zero (.var m),
                      .le twoA (.add (.var m) k1), mkDown (.var k)]
                      [csaNodeInvForm Z X nTerm wTerm mL] :=
                    v0Cut1 (.lt mL twoA)
                      (v0A1 (.lt (.var m) aTerm) (.lt mL twoA) rfl rfl fun ρ L h1 => by
                        dsimp only [mL, twoA, csaTwoA, aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                      (v0Cut1 (.lt .zero mL)
                        (v0A1 (.lt .zero (.var m)) (.lt .zero mL) rfl rfl fun ρ L h1 => by
                          dsimp only [mL, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                        (v0Cut1 (.le twoA (.add mL (.var k)))
                          (v0A2 (.lt .zero (.var m)) (.le twoA (.add (.var m) k1))
                            (.le twoA (.add mL (.var k))) rfl rfl rfl fun ρ L h1 h2 => by
                              dsimp only [mL, k1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                          (v0W (hbody_use (.var k) mL) (by v0m) (by v0m))))
                  have hmR_inv : V0ExtProof [.lt (.var m) aTerm, .lt .zero (.var m),
                      .le twoA (.add (.var m) k1), mkDown (.var k)]
                      [csaNodeInvForm Z X nTerm wTerm mR] :=
                    v0Cut1 (.lt mR twoA)
                      (v0A1 (.lt (.var m) aTerm) (.lt mR twoA) rfl rfl fun ρ L h1 => by
                        dsimp only [mR, mL, twoA, csaTwoA, aTerm, csaATerm, satArithAtomP, NumTerm.evalLen]
                          at h1 ⊢; omega)
                      (v0Cut1 (.lt .zero mR)
                        (v0W (v0ArithTrue (.lt .zero mR) rfl fun _ _ => by
                          simp [mR, satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
                        (v0Cut1 (.le twoA (.add mR (.var k)))
                          (v0A2 (.lt .zero (.var m)) (.le twoA (.add (.var m) k1))
                            (.le twoA (.add mR (.var k))) rfl rfl rfl fun ρ L h1 h2 => by
                              dsimp only [mR, mL, k1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                          (v0W (hbody_use (.var k) mR) (by v0m) (by v0m))))
                  exact v0Cut1 _ (v0W hmL_inv (by v0m) (by v0m))
                    (v0Cut1 _ (v0W hmR_inv (by v0m) (by v0m))
                      (v0W (v0_csa_internal_inv X Z nTerm wTerm (.var m)) (by v0m) (by v0m)))))))))
  exact v0Cut1 _ hind
    (v0Cut1 (.lt .one twoA)
      (v0W (v0ArithTrue (.lt .one twoA) rfl fun _ _ => by
        dsimp only [twoA, csaTwoA, csaATerm, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
        (by v0m) (by v0m))
      (v0Cut1 (.lt .zero .one)
        (v0W (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
          (by v0m) (by v0m))
        (v0Cut1 (.le twoA (.add .one twoA))
          (v0W (v0ArithTrue (.le twoA (.add .one twoA)) rfl fun _ _ => by
            dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
            (by v0m) (by v0m))
          (v0W (hbody_use twoA .one) (by v0m) (by v0m)))))

private abbrev csaOutPsi (Z : Nat) (nTerm wTerm : NumTerm) : SigmaB0Form :=
  let idxVar := csaBase nTerm wTerm + 6
  let pVar := csaBase nTerm wTerm + 7
  let kVar := csaBase nTerm wTerm + 8
  .bEx pVar (csaATerm nTerm) (.bEx kVar wTerm
    (.and (.eq (.var idxVar) (.add (.mul (.var pVar) wTerm) (.var kVar)))
      ((csaSumBV Z (csaATerm nTerm) wTerm .one (.var pVar)).bitAt (.var kVar))))

private theorem csaOutPsi_step_iv (Z : Nat) (nTerm wTerm : NumTerm) (iv : Nat)
    (hiv : csaBase nTerm wTerm + 8 < iv) :
    let idxVar := csaBase nTerm wTerm + 6
    let pVar := csaBase nTerm wTerm + 7
    let kVar := csaBase nTerm wTerm + 8
    let a := csaATerm nTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var idxVar (.var iv)) NumTerm.var
      (csaOutPsi Z nTerm wTerm)
      (.bEx pVar a (.bEx kVar wTerm
        (.and (.eq (.var iv) (.add (.mul (.var pVar) wTerm) (.var kVar)))
          ((csaSumBV Z a wTerm .one (.var pVar)).bitAt (.var kVar))))) := by
  let idxVar := csaBase nTerm wTerm + 6
  let pVar := csaBase nTerm wTerm + 7
  let kVar := csaBase nTerm wTerm + 8
  let a := csaATerm nTerm
  have hvars : csaBase nTerm wTerm + 6 = idxVar ∧ csaBase nTerm wTerm + 7 = pVar ∧
      csaBase nTerm wTerm + 8 = kVar := ⟨rfl, rfl, rfl⟩
  refine ⟨fun ρ L _ => evalSub_upd1_fresh idxVar (t := a)
      (by dsimp only [a, csaATerm, idxVar, csaBase, NumTerm.maxVar]; omega) (.var iv) ρ L,
    fun sp => ⟨fun ρ L _ => evalSub_congr _ _ ρ L wTerm fun y hy => by
        rw [updateEnv_ne _ _ (by dsimp only [pVar, csaBase]; omega),
            updateEnv_ne _ _ (by dsimp only [idxVar, csaBase]; omega),
            updateEnv_ne _ _ (by dsimp only [pVar, csaBase]; omega)],
      fun sk => ?_⟩⟩
  let uL := updateEnv (updateEnv (updateEnv NumTerm.var idxVar (.var iv)) pVar sp) kVar sk
  let uR := updateEnv (updateEnv NumTerm.var pVar sp) kVar sk
  have hbase_u : ∀ y ≤ csaBase nTerm wTerm, uL y = uR y := fun y hy => by
    dsimp only [uL, uR]
    rw [updateEnv_ne _ _ (by dsimp only [kVar]; omega),
        updateEnv_ne _ _ (by dsimp only [pVar]; omega),
        updateEnv_ne _ _ (by dsimp only [idxVar]; omega),
        updateEnv_ne _ _ (by dsimp only [kVar]; omega),
        updateEnv_ne _ _ (by dsimp only [pVar]; omega)]
  have hw_u : ∀ ρ L, evalSub uL ρ L wTerm = evalSub uR ρ L wTerm := fun ρ L =>
    evalSub_congr uL uR ρ L wTerm fun y hy => by rw [hbase_u y (by dsimp only [csaBase]; omega)]
  have ha_u : ∀ ρ L, evalSub uL ρ L a = evalSub uR ρ L a := fun ρ L =>
    evalSub_congr uL uR ρ L a fun y hy => by
      rw [hbase_u y (by dsimp only [a, csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega)]
  have hp_u : ∀ ρ L, evalSub uL ρ L (.var pVar) = evalSub uR ρ L (.var pVar) := fun _ _ => by
    dsimp only [uL, uR, evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by dsimp only [pVar, kVar]; omega), updateEnv_same,
        updateEnv_ne _ _ (by dsimp only [pVar, kVar]; omega), updateEnv_same]
  have hk_u : ∀ ρ L, evalSub uL ρ L (.var kVar) = evalSub uR ρ L (.var kVar) := fun _ _ => by
    dsimp only [uL, uR, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  have hsum : SameBVEnv [] uL uR (csaSumBV Z a wTerm .one (.var pVar))
      (csaSumBV Z a wTerm .one (.var pVar)) :=
    sameBVEnv_binSumBV
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L _ => by
          have ha' := ha_u ρ L; have hp' := hp_u ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha' hp' ⊢; rw [ha', hp'])
        (fun ρ L _ => hw_u ρ L))
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L _ => by
          have ha' := ha_u ρ L; have hp' := hp_u ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha' hp' ⊢; rw [ha', hp'])
        (fun ρ L _ => hw_u ρ L))
  exact ⟨fun ρ L _ => by
      have hw' := hw_u ρ L; have hp' := hp_u ρ L; have hk' := hk_u ρ L
      dsimp only [uL, uR, idxVar, evalSub, NumTerm.evalLen] at hw' hp' hk' ⊢
      rw [updateEnv_ne _ _ (by omega),
          updateEnv_ne _ _ (by omega),
          updateEnv_same,
          updateEnv_ne _ _ (by omega : iv ≠ kVar),
          updateEnv_ne _ _ (by omega : iv ≠ pVar),
          hp', hw', hk'],
    hsum uL uR (.var kVar) (.var kVar) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun ρ L _ => hk_u ρ L)⟩

private theorem csaOutPsi_step_p (Z : Nat) (nTerm wTerm : NumTerm) (iv p : Nat)
    (hiv : csaBase nTerm wTerm + 8 < iv) (hp : csaBase nTerm wTerm + 8 < p) :
    let pVar := csaBase nTerm wTerm + 7
    let kVar := csaBase nTerm wTerm + 8
    let a := csaATerm nTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var pVar (.var p)) NumTerm.var
      (.bEx kVar wTerm
        (.and (.eq (.var iv) (.add (.mul (.var pVar) wTerm) (.var kVar)))
          ((csaSumBV Z a wTerm .one (.var pVar)).bitAt (.var kVar))))
      (.bEx kVar wTerm
        (.and (.eq (.var iv) (.add (.mul (.var p) wTerm) (.var kVar)))
          ((csaSumBV Z a wTerm .one (.var p)).bitAt (.var kVar)))) := by
  let pVar := csaBase nTerm wTerm + 7
  let kVar := csaBase nTerm wTerm + 8
  let a := csaATerm nTerm
  refine ⟨fun ρ L _ => evalSub_upd1_fresh pVar (t := wTerm)
      (by dsimp only [pVar, csaBase]; omega) (.var p) ρ L,
    fun sk => ?_⟩
  let uL := updateEnv (updateEnv NumTerm.var pVar (.var p)) kVar sk
  let uR := updateEnv NumTerm.var kVar sk
  have hbase_u : ∀ y ≤ csaBase nTerm wTerm, uL y = uR y := fun y hy => by
    dsimp only [uL, uR]
    rw [updateEnv_ne _ _ (by dsimp only [kVar]; omega),
        updateEnv_ne _ _ (by dsimp only [pVar]; omega),
        updateEnv_ne _ _ (by dsimp only [kVar]; omega)]
  have hw_u : ∀ ρ L, evalSub uL ρ L wTerm = evalSub uR ρ L wTerm := fun ρ L =>
    evalSub_congr uL uR ρ L wTerm fun y hy => by rw [hbase_u y (by dsimp only [csaBase]; omega)]
  have ha_u : ∀ ρ L, evalSub uL ρ L a = evalSub uR ρ L a := fun ρ L =>
    evalSub_congr uL uR ρ L a fun y hy => by
      rw [hbase_u y (by dsimp only [a, csaATerm, csaBase, NumTerm.maxVar] at hy ⊢; omega)]
  have hp_u : ∀ ρ L, evalSub uL ρ L (.var pVar) = evalSub uR ρ L (.var p) := fun _ _ => by
    dsimp only [uL, uR, evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by dsimp only [pVar, kVar]; omega), updateEnv_same,
        updateEnv_ne _ _ (by dsimp only [kVar]; omega : p ≠ kVar)]
  have hk_u : ∀ ρ L, evalSub uL ρ L (.var kVar) = evalSub uR ρ L (.var kVar) := fun _ _ => by
    dsimp only [uL, uR, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  have hsum : SameBVEnv [] uL uR (csaSumBV Z a wTerm .one (.var pVar))
      (csaSumBV Z a wTerm .one (.var p)) :=
    sameBVEnv_binSumBV
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L _ => by
          have ha' := ha_u ρ L; have hp' := hp_u ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha' hp' ⊢; rw [ha', hp'])
        (fun ρ L _ => hw_u ρ L))
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L _ => by
          have ha' := ha_u ρ L; have hp' := hp_u ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha' hp' ⊢; rw [ha', hp'])
        (fun ρ L _ => hw_u ρ L))
  exact ⟨fun ρ L _ => by
      have hw' := hw_u ρ L; have hp' := hp_u ρ L; have hk' := hk_u ρ L
      dsimp only [uL, uR, evalSub, NumTerm.evalLen] at hw' hp' hk' ⊢
      rw [updateEnv_ne _ _ (by dsimp only [kVar]; omega : iv ≠ kVar),
          updateEnv_ne _ _ (by dsimp only [pVar]; omega : iv ≠ pVar),
          updateEnv_ne _ _ (by dsimp only [kVar]; omega : iv ≠ kVar),
          hp', hw', hk'],
    hsum uL uR (.var kVar) (.var kVar) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun ρ L _ => hk_u ρ L)⟩

private theorem csaOutPsi_step_k (Z : Nat) (nTerm wTerm : NumTerm) (iv p k : Nat)
    (hiv : csaBase nTerm wTerm + 8 < iv) (hp : csaBase nTerm wTerm + 8 < p) :
    let kVar := csaBase nTerm wTerm + 8
    let a := csaATerm nTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var kVar (.var k)) NumTerm.var
      (.and (.eq (.var iv) (.add (.mul (.var p) wTerm) (.var kVar)))
        ((csaSumBV Z a wTerm .one (.var p)).bitAt (.var kVar)))
      (.and (.eq (.var iv) (.add (.mul (.var p) wTerm) (.var k)))
        ((csaSumBV Z a wTerm .one (.var p)).bitAt (.var k))) := by
  let kVar := csaBase nTerm wTerm + 8
  let a := csaATerm nTerm
  let uL := updateEnv NumTerm.var kVar (.var k)
  have hw_u : ∀ ρ L, evalSub uL ρ L wTerm = wTerm.evalLen ρ L :=
    evalSub_upd1_fresh kVar (t := wTerm) (by dsimp only [kVar, csaBase]; omega) (.var k)
  have ha_u : ∀ ρ L, evalSub uL ρ L a = a.evalLen ρ L :=
    evalSub_upd1_fresh kVar (t := a)
      (by dsimp only [a, csaATerm, kVar, csaBase, NumTerm.maxVar]; omega) (.var k)
  have hp_u : ∀ ρ L, evalSub uL ρ L (.var p) = ρ p := fun _ _ => by
    dsimp only [uL, evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (by dsimp only [kVar]; omega : p ≠ kVar)]; rfl
  have hsum : SameBVEnv [] uL NumTerm.var (csaSumBV Z a wTerm .one (.var p))
      (csaSumBV Z a wTerm .one (.var p)) :=
    sameBVEnv_binSumBV
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L _ => by
          have ha' := ha_u ρ L; have hp' := hp_u ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha' hp' ⊢; rw [ha', hp'])
        (fun ρ L _ => hw_u ρ L))
      (sameBVEnv_rowBV Z _ _ wTerm wTerm
        (fun ρ L _ => by
          have ha' := ha_u ρ L; have hp' := hp_u ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha' hp' ⊢; rw [ha', hp'])
        (fun ρ L _ => hw_u ρ L))
  exact ⟨fun ρ L _ => by
      have hw' := hw_u ρ L
      dsimp only [uL, evalSub, NumTerm.evalLen] at hw' ⊢
      rw [updateEnv_ne _ _ (by dsimp only [kVar]; omega : iv ≠ kVar),
          updateEnv_ne _ _ (by dsimp only [kVar]; omega : p ≠ kVar),
          updateEnv_same, hw']; rfl,
    hsum uL NumTerm.var (.var kVar) (.var k) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ => by dsimp only [uL, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩

private def v0_csaOut_row_eq (Z W : Nat) (nTerm wTerm pTerm : NumTerm) :
    let idxVar := csaBase nTerm wTerm + 6
    let aTerm := csaATerm nTerm
    let outLen := NumTerm.mul aTerm wTerm
    let compW := SigmaB0Form.bAll idxVar outLen (.iff (.mem (.var idxVar) W) (csaOutPsi Z nTerm wTerm))
    V0ExtProof [compW, .lt pTerm aTerm]
      [binEqForm (rowBV W pTerm wTerm) (csaSumBV Z aTerm wTerm .one pTerm) wTerm] := by
  dsimp (config := { failIfUnchanged := false }) only
  let idxVar := csaBase nTerm wTerm + 6
  let pVar := csaBase nTerm wTerm + 7
  let kVar := csaBase nTerm wTerm + 8
  let aTerm := csaATerm nTerm
  let outLen := NumTerm.mul aTerm wTerm
  let compW := SigmaB0Form.bAll idxVar outLen (.iff (.mem (.var idxVar) W) (csaOutPsi Z nTerm wTerm))
  exact v0_binEq_intro (rowBV W pTerm wTerm) (csaSumBV Z aTerm wTerm .one pTerm) wTerm _ [] fun k _ =>
    v0LetVar pTerm (csaBase nTerm wTerm + 8) fun pv hpv =>
      v0LetVar (.add (.mul pTerm wTerm) (.var k)) (csaBase nTerm wTerm + 8) fun iv hiv => by
        have hiv_c : csaBase nTerm wTerm + 8 < iv := by omega
        have hpv_c : csaBase nTerm wTerm + 8 < pv := by omega
        have hiv_lt : V0ExtProof [.eq (.var iv) (.add (.mul pTerm wTerm) (.var k)),
            .lt pTerm aTerm, .lt (.var k) wTerm] [.lt (.var iv) outLen] :=
          v0A3 (.eq (.var iv) (.add (.mul pTerm wTerm) (.var k)))
            (.lt pTerm aTerm) (.lt (.var k) wTerm) (.lt (.var iv) outLen) rfl rfl rfl rfl
            fun ρ L h1 h2 h3 => by
              dsimp only [outLen, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
              have hm := Nat.mul_le_mul_right (wTerm.evalLen ρ L)
                (show pTerm.evalLen ρ L + 1 ≤ aTerm.evalLen ρ L by omega)
              rw [Nat.add_mul, Nat.one_mul] at hm; omega
        let psiIv := SigmaB0Form.bEx pVar aTerm (.bEx kVar wTerm
          (.and (.eq (.var iv) (.add (.mul (.var pVar) wTerm) (.var kVar)))
            ((csaSumBV Z aTerm wTerm .one (.var pVar)).bitAt (.var kVar))))
        have hcomp_iv : V0ExtProof [compW, .lt (.var iv) outLen]
            [(SigmaB0Form.mem (.var iv) W).iff psiIv] :=
          v0BAllUse idxVar outLen (.var iv) _ ((SigmaB0Form.mem (.var iv) W).iff psiIv)
            ⟨⟨⟨rfl, fun _ _ _ => by dsimp only [idxVar, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩,
              csaOutPsi_step_iv Z nTerm wTerm iv hiv_c⟩,
             ⟨csaOutPsi_step_iv Z nTerm wTerm iv hiv_c,
              ⟨rfl, fun _ _ _ => by dsimp only [idxVar, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩⟩⟩
            (v0W (.ax (.lt (.var iv) outLen)) (by v0m) (by v0m))
            (v0W (.ax ((SigmaB0Form.mem (.var iv) W).iff psiIv)) (by v0m) (by v0m))
        have hmemW : V0ExtProof [.eq (.var iv) (.add (.mul pTerm wTerm) (.var k))]
            [(SigmaB0Form.mem (.var iv) W).iff ((rowBV W pTerm wTerm).bitAt (.var k))] :=
          v0W (v0_memCong_iff (.var iv) (.add (.mul pTerm wTerm) (.var k)) W) (by v0m) (by v0m)
        have hpsi_iff : V0ExtProof [.eq (.var iv) (.add (.mul pTerm wTerm) (.var k)),
            .eq (.var pv) pTerm, .lt pTerm aTerm, .lt (.var k) wTerm]
            [psiIv.iff ((csaSumBV Z aTerm wTerm .one pTerm).bitAt (.var k))] := by
          refine v0IffR _ _ ?_ ?_
          · exact v0BExElim pVar aTerm _
              (fun p => .bEx kVar wTerm (.and (.eq (.var iv) (.add (.mul (.var p) wTerm) (.var kVar)))
                ((csaSumBV Z aTerm wTerm .one (.var p)).bitAt (.var kVar))))
              (fun p hp => by
                have hgj := lt_of_bQuant_fresh hp
                exact csaOutPsi_step_p Z nTerm wTerm iv p hiv_c
                  (by dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega))
              (fun p hp => by
                have hgj := lt_of_bQuant_fresh hp
                have hp_c : csaBase nTerm wTerm + 8 < p := by
                  dsimp only [listMaxVar, SigmaB0Form.maxVar, NumTerm.maxVar] at hgj; omega
                exact v0SwapL _ _ (v0BExElim kVar wTerm _
                  (fun kv => .and (.eq (.var iv) (.add (.mul (.var p) wTerm) (.var kv)))
                    ((csaSumBV Z aTerm wTerm .one (.var p)).bitAt (.var kv)))
                  (fun kv _ => csaOutPsi_step_k Z nTerm wTerm iv p kv hiv_c hp_c)
                  (fun kv _ => v0SwapL _ _ (v0AndL _ _
                    (v0Cut1 (.eq (.add (.mul (.var p) wTerm) (.var kv))
                        (.add (.mul pTerm wTerm) (.var k)))
                      (v0A2 (.eq (.var iv) (.add (.mul (.var p) wTerm) (.var kv)))
                        (.eq (.var iv) (.add (.mul pTerm wTerm) (.var k)))
                        (.eq (.add (.mul (.var p) wTerm) (.var kv)) (.add (.mul pTerm wTerm) (.var k)))
                        rfl rfl rfl fun ρ L h1 h2 => by
                          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                      (v0Cut1 (.and (.eq (.var p) pTerm) (.eq (.var kv) (.var k)))
                        (v0W (v0_divMod_unique (.var p) (.var kv) pTerm (.var k) wTerm)
                          (by v0m) (by v0m))
                        (v0AndL _ _
                          (v0W (v0ShapeEqCond [.eq (.var p) pTerm, .eq (.var kv) (.var k)] (by v0m)
                            ((csaSumBV Z aTerm wTerm .one (.var p)).bitAt (.var kv))
                            ((csaSumBV Z aTerm wTerm .one pTerm).bitAt (.var k))
                            ((sameBVEnv_binSumBV
                              (sameBVEnv_rowBV Z _ _ wTerm wTerm
                                (fun ρ L hC => by
                                  have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
                                  dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; rw [h1])
                                (fun _ _ _ => rfl))
                              (sameBVEnv_rowBV Z _ _ wTerm wTerm
                                (fun ρ L hC => by
                                  have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
                                  dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; rw [h1])
                                (fun _ _ _ => rfl)))
                              NumTerm.var NumTerm.var (.var kv) (.var k)
                              (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
                              (fun ρ L hC => by
                                have h2 := of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self))
                                dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h2 ⊢; exact h2))).1
                            (by v0m) (by v0m)))))))))
          · exact v0LetVar (.var k) (csaBase nTerm wTerm + 8) fun kv hkv =>
              v0BExWit pVar aTerm (.var pv) _
                (.bEx kVar wTerm (.and (.eq (.var iv) (.add (.mul (.var pv) wTerm) (.var kVar)))
                  ((csaSumBV Z aTerm wTerm .one (.var pv)).bitAt (.var kVar))))
                (csaOutPsi_step_p Z nTerm wTerm iv pv hiv_c hpv_c)
                (v0A2 (.eq (.var pv) pTerm) (.lt pTerm aTerm) (.lt (.var pv) aTerm)
                  rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                (v0BExWit kVar wTerm (.var kv) _
                  (.and (.eq (.var iv) (.add (.mul (.var pv) wTerm) (.var kv)))
                    ((csaSumBV Z aTerm wTerm .one (.var pv)).bitAt (.var kv)))
                  (csaOutPsi_step_k Z nTerm wTerm iv pv kv hiv_c hpv_c)
                  (v0A2 (.eq (.var kv) (.var k)) (.lt (.var k) wTerm) (.lt (.var kv) wTerm)
                    rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                  (.andR _ _
                    (v0A3 (.eq (.var pv) pTerm) (.eq (.var kv) (.var k))
                      (.eq (.var iv) (.add (.mul pTerm wTerm) (.var k)))
                      (.eq (.var iv) (.add (.mul (.var pv) wTerm) (.var kv))) rfl rfl rfl rfl
                      fun ρ L h1 h2 h3 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2, h3])
                    (v0W (v0ShapeEqCond [.eq (.var pv) pTerm, .eq (.var kv) (.var k)] (by v0m)
                      ((csaSumBV Z aTerm wTerm .one (.var pv)).bitAt (.var kv))
                      ((csaSumBV Z aTerm wTerm .one pTerm).bitAt (.var k))
                      ((sameBVEnv_binSumBV
                        (sameBVEnv_rowBV Z _ _ wTerm wTerm
                          (fun ρ L hC => by
                            have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
                            dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; rw [h1])
                          (fun _ _ _ => rfl))
                        (sameBVEnv_rowBV Z _ _ wTerm wTerm
                          (fun ρ L hC => by
                            have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
                            dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; rw [h1])
                          (fun _ _ _ => rfl)))
                        NumTerm.var NumTerm.var (.var kv) (.var k)
                        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
                        (fun ρ L hC => by
                          have h2 := of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self))
                          dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h2 ⊢; exact h2))).2
                      (by v0m) (by v0m))))
        exact v0Cut1 (.lt (.var iv) outLen) (v0W hiv_lt (by v0m) (by v0m))
          (v0Cut1 _ (v0W hcomp_iv (by v0m) (by v0m))
            (v0Cut1 _ (v0W hmemW (by v0m) (by v0m))
              (v0Cut1 _ (v0W hpsi_iff (by v0m) (by v0m))
                (v0W (buildV0ExtTT (v0EnvOf [.mem (.var iv) W, psiIv,
                    (rowBV W pTerm wTerm).bitAt (.var k),
                    (csaSumBV Z aTerm wTerm .one pTerm).bitAt (.var k)]) 4
                  [.iff (.atom 0) (.atom 1), .iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3)]
                  [.iff (.atom 2) (.atom 3)] rfl) (by v0m) (by v0m)))))

private def v0_csa_extract_numOnes (X Z W : Nat) (nTerm wTerm : NumTerm) :
    let idxVar := csaBase nTerm wTerm + 6
    let outLen := NumTerm.mul (csaATerm nTerm) wTerm
    let compW := SigmaB0Form.bAll idxVar outLen (.iff (.mem (.var idxVar) W) (csaOutPsi Z nTerm wTerm))
    V0ExtProof [bfvForm (csaBFVSpec X nTerm wTerm) Z, compW] [numOnesForm X W nTerm wTerm] := by
  dsimp (config := { failIfUnchanged := false }) only
  let aTerm := csaATerm nTerm
  let pv1 := max (csaBase nTerm wTerm) NumTerm.one.maxVar + 1
  let ivN := max nTerm.maxVar wTerm.maxVar + 1
  refine v0Cut1 (csaNodeInvForm Z X nTerm wTerm .one)
    (v0W (v0_csa_root_inv X Z nTerm wTerm) (by v0m) (by v0m))
    (v0AndL _ _ (.andR _ _ ?_ ?_))
  · have h0lt : V0ExtProof [] [.lt .zero aTerm] :=
      v0ArithTrue (.lt .zero aTerm) rfl fun _ _ => by simp [aTerm, satArithAtom, NumTerm.evalLen]
    exact v0Cut1 (.lt .zero aTerm) (v0W h0lt (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_csaOut_row_eq Z W nTerm wTerm .zero) (by v0m) (by v0m))
        (v0W (v0_binEq_trans (rowBV W .zero wTerm) (csaSumBV Z aTerm wTerm .one .zero) zeroBV wTerm)
          (by v0m) (by v0m)))
  · exact v0BAllIntro ivN nTerm _
      (fun i => .and
        (.imp (.neg (.mem (.var i) X))
          (binEqForm (rowBV W (.add (.var i) .one) wTerm) (rowBV W (.var i) wTerm) wTerm))
        (.imp (.mem (.var i) X)
          (binSuccForm (rowBV W (.var i) wTerm) (rowBV W (.add (.var i) .one) wTerm) wTerm)))
      (fun i _ => by
        let s1 := updateEnv NumTerm.var ivN (.var i)
        have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L wTerm = wTerm.evalLen ρ L := fun ρ L _ =>
          evalSub_upd1_fresh ivN (t := wTerm) (by dsimp only [ivN]; omega) (.var i) ρ L
        have hrow0 := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var)
          W (.var ivN) (.var i) wTerm wTerm
          (fun _ _ _ => by dsimp only [ivN, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; try rfl) hw
        have hrow1 := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var)
          W (.add (.var ivN) .one) (.add (.var i) .one) wTerm wTerm
          (fun _ _ _ => by dsimp only [ivN, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; try rfl) hw
        have hsucc : SameArithShapeEnv [] s1 NumTerm.var
            (binSuccForm (rowBV W (.var ivN) wTerm) (rowBV W (.add (.var ivN) .one) wTerm) wTerm)
            (binSuccForm (rowBV W (.var i) wTerm) (rowBV W (.add (.var i) .one) wTerm) wTerm) := by
          let k1 := max (max (rowBV W (.var ivN) wTerm).boundVar
            (rowBV W (.add (.var ivN) .one) wTerm).boundVar) wTerm.maxVar + 1
          let k2 := max (max (rowBV W (.var i) wTerm).boundVar
            (rowBV W (.add (.var i) .one) wTerm).boundVar) wTerm.maxVar + 1
          refine ⟨hw, fun sk => ?_⟩
          have hb1 := hrow1 (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk) (.var k1) (.var k2)
            (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k1]; omega)])
            (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k2]; omega)])
            (fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
          have ha1 := hrow0 (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk) (.var k1) (.var k2)
            (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k1]; omega)])
            (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k2]; omega)])
            (fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
          have hall : SameArithShapeEnv [] (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk)
              (.bAll (k1 + 1) (.var k1) ((rowBV W (.var ivN) wTerm).bitAt (.var (k1 + 1))))
              (.bAll (k2 + 1) (.var k2) ((rowBV W (.var i) wTerm).bitAt (.var (k2 + 1)))) :=
            ⟨fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same],
              fun sj => hrow0 _ _ (.var (k1 + 1)) (.var (k2 + 1))
                (fun y hy _ _ _ => by
                  rw [updateEnv_ne _ _ (by dsimp only [k1]; omega),
                      updateEnv_ne _ _ (by dsimp only [k1]; omega)])
                (fun y hy _ _ _ => by
                  rw [updateEnv_ne _ _ (by dsimp only [k2]; omega),
                      updateEnv_ne _ _ (by dsimp only [k2]; omega)])
                (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩
          exact ⟨⟨hb1, ⟨⟨ha1, hall⟩, ⟨ha1, hall⟩⟩⟩, ⟨⟨⟨ha1, hall⟩, ⟨ha1, hall⟩⟩, hb1⟩⟩
        exact ⟨⟨⟨rfl, fun _ _ _ => by dsimp only [ivN, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; try rfl⟩,
          sameArithShapeEnv_binEq2 hrow1 hrow0 hw⟩,
          ⟨⟨rfl, fun _ _ _ => by dsimp only [ivN, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; try rfl⟩, hsucc⟩⟩)
      (fun i _ => by
        let Smp := csaSumBV Z aTerm wTerm .one (.var i)
        let Smp1 := csaSumBV Z aTerm wTerm .one (.add (.var i) .one)
        let Wi := rowBV W (.var i) wTerm
        let Wi1 := rowBV W (.add (.var i) .one) wTerm
        have hi_a : V0ExtProof [.lt (.var i) nTerm] [.lt (.var i) aTerm] :=
          v0A1 (.lt (.var i) nTerm) (.lt (.var i) aTerm) rfl rfl fun ρ L h1 => by
            dsimp only [aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hi1_a : V0ExtProof [.lt (.var i) nTerm] [.lt (.add (.var i) .one) aTerm] :=
          v0A1 (.lt (.var i) nTerm) (.lt (.add (.var i) .one) aTerm) rfl rfl fun ρ L h1 => by
            dsimp only [aTerm, csaATerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hhp1 : V0ExtProof [.lt (.var i) aTerm] [inHeapForm aTerm .one (.add aTerm (.var i))] :=
          v0Cut1 (.lt .zero aTerm)
            (v0W (v0ArithTrue (.lt .zero aTerm) rfl fun _ _ => by
              simp [aTerm, satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
            (v0Cut1 (.le aTerm (.add aTerm (.var i)))
              (v0W (v0ArithTrue (.le aTerm (.add aTerm (.var i))) rfl fun _ _ => by
                simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
              (v0Cut1 (.lt (.add aTerm (.var i)) (.add aTerm aTerm))
                (v0A1 (.lt (.var i) aTerm) (.lt (.add aTerm (.var i)) (.add aTerm aTerm))
                  rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                (v0W (v0_inHeap_root aTerm (.add aTerm (.var i))) (by v0m) (by v0m))))
        have hpv1_b : csaBase nTerm wTerm < pv1 := by dsimp only [pv1]; omega
        refine v0W (v0BAllUse pv1 nTerm (.var i)
            (Γ := [.lt (.var i) nTerm, bfvForm (csaBFVSpec X nTerm wTerm) Z,
              .bAll (csaBase nTerm wTerm + 6) (.mul (csaATerm nTerm) wTerm)
                (.iff (.mem (.var (csaBase nTerm wTerm + 6)) W) (csaOutPsi Z nTerm wTerm))])
            (Δ := [.and (.imp (.neg (.mem (.var i) X)) (binEqForm Wi1 Wi wTerm))
              (.imp (.mem (.var i) X) (binSuccForm Wi Wi1 wTerm))])
            (csaNodeInvStepBody Z X nTerm wTerm .one (.var pv1))
            (csaNodeInvStepBody Z X nTerm wTerm .one (.var i))
            (csaNodeInvStepBody_shape Z X nTerm wTerm .one .one (.var pv1) (.var i) _ _
              (fun y _ _ _ _ => by rw [updateEnv_ne _ _ (by omega)])
              (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [pv1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; try rfl))
            (v0W (.ax (.lt (.var i) nTerm)) (by v0m) (by v0m)) ?_)
          (by v0m) (by v0m)
        refine v0Cut1 (.lt (.var i) aTerm) (v0W hi_a (by v0m) (by v0m))
          (v0Cut1 (.lt (.add (.var i) .one) aTerm) (v0W hi1_a (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_csaOut_row_eq Z W nTerm wTerm (.var i)) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_csaOut_row_eq Z W nTerm wTerm (.add (.var i) .one)) (by v0m) (by v0m))
                (v0Cut1 _ (v0W hhp1 (by v0m) (by v0m))
                  (.andR _ _ (v0ImpR _ _ ?_) (v0ImpR _ _ ?_))))))
        · exact v0Cut1 (binEqForm Smp1 Smp wTerm)
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) X, inHeapForm aTerm .one (.add aTerm (.var i)),
                binEqForm Smp1 Smp wTerm, binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 4
              [.neg (.atom 0),
               .and (.imp (.neg (.atom 0)) (.atom 2))
                 (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                       (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 2] rfl)
              (by v0m) (by v0m))
            (v0Cut1 (binEqForm Wi1 Smp wTerm)
              (v0W (v0_binEq_trans Wi1 Smp1 Smp wTerm) (by v0m) (by v0m))
              (v0W (v0_binEq_both Wi1 Wi Smp wTerm) (by v0m) (by v0m)))
        · exact v0Cut1 (binEqForm Smp1 (binSumBV Smp oneBV) wTerm)
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) X, inHeapForm aTerm .one (.add aTerm (.var i)),
                binEqForm Smp1 Smp wTerm, binEqForm Smp1 (binSumBV Smp oneBV) wTerm]) 4
              [.atom 0, .atom 1,
               .and (.imp (.neg (.atom 0)) (.atom 2))
                 (.and (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2))
                       (.imp (.and (.atom 0) (.atom 1)) (.atom 3)))] [.atom 3] rfl)
              (by v0m) (by v0m))
            (v0Cut1 (binEqForm Wi1 (binSumBV Smp oneBV) wTerm)
              (v0W (v0_binEq_trans Wi1 Smp1 (binSumBV Smp oneBV) wTerm) (by v0m) (by v0m))
              (v0Cut1 (binEqForm (binSumBV Smp oneBV) (binSumBV Wi oneBV) wTerm)
                (v0Cut1 (binEqForm Smp Wi wTerm)
                  (v0W (v0_binEq_symm Wi Smp wTerm) (by v0m) (by v0m))
                  (v0Cut1 (binEqForm oneBV oneBV wTerm)
                    (v0W (v0_binEq_refl oneBV wTerm) (by v0m) (by v0m))
                    (v0W (v0_binEq_binSum_congr Smp Wi oneBV oneBV wTerm) (by v0m) (by v0m))))
                (v0Cut1 (binEqForm Wi1 (binSumBV Wi oneBV) wTerm)
                  (v0W (v0_binEq_trans Wi1 (binSumBV Smp oneBV) (binSumBV Wi oneBV) wTerm)
                    (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_binSum_one_iff_succ Wi Wi1 wTerm) (by v0m) (by v0m))
                    (v0W (buildV0ExtTT (v0EnvOf [binSuccForm Wi Wi1 wTerm,
                        binEqForm Wi1 (binSumBV Wi oneBV) wTerm]) 2
                      [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0m) (by v0m)))))))

/-- Renaming string variable `Y` to `W` inside `numOnesForm X Y nTerm wTerm` produces
`numOnesForm X W nTerm wTerm` whenever `Y ≠ X` and `Y` does not occur in `nTerm` or `wTerm`. -/
theorem sigmaB0RenameStr_numOnesForm (X Y W : Nat) (nTerm wTerm : NumTerm)
    (hYX : Y ≠ X) (hYn : nTerm.hasStrVar Y = false) (hYw : wTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y W (numOnesForm X Y nTerm wTerm) = numOnesForm X W nTerm wTerm := by
  have h1 : sigmaB0RenameStr Y W (binEqForm (rowBV Y .zero wTerm) zeroBV wTerm) =
      binEqForm (rowBV W .zero wTerm) zeroBV wTerm := by
    dsimp only [binEqForm, rowBV, zeroBV, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0RenameStr, numTermRenameStr]
    rw [numTermRenameStr_unused Y W wTerm hYw]; simp
  have h2 : sigmaB0RenameStr Y W
      (binEqForm (rowBV Y (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm)
        (rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm) wTerm) =
      binEqForm (rowBV W (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm)
        (rowBV W (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm) wTerm := by
    dsimp only [binEqForm, rowBV, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0RenameStr, numTermRenameStr]
    rw [numTermRenameStr_unused Y W wTerm hYw]; simp
  have h3 : sigmaB0RenameStr Y W
      (binSuccForm (rowBV Y (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm)
        (rowBV Y (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm) wTerm) =
      binSuccForm (rowBV W (.var (max nTerm.maxVar wTerm.maxVar + 1)) wTerm)
        (rowBV W (.add (.var (max nTerm.maxVar wTerm.maxVar + 1)) .one) wTerm) wTerm := by
    dsimp only [binSuccForm, rowBV, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm,
      sigmaB0RenameStr, numTermRenameStr]
    rw [numTermRenameStr_unused Y W wTerm hYw]; simp
  dsimp only [numOnesForm, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  rw [h1, numTermRenameStr_unused Y W nTerm hYn, h2, h3]
  simp [Ne.symm hYX]

/-- **Syntactic Derivation of `NUMONES` inside `VNC¹` (`Cook–Nguyen 2010, Ch. IX`):**
Every instance of the `VTC⁰` `NUMONES` axiom is syntactically derivable in `VNC¹` via a single
balanced 4-to-2 Carry-Save Adder `BFV` evaluation (`csaBFVSpec`) followed by `Σ^B_0`-comprehension
extracting `A_{1, p} + B_{1, p}` at the root (`m = 1`). -/
def vnc1_derives_numOnes (X Y : Nat) (nTerm wTerm : NumTerm)
    (hY_X : Y ≠ X) (hY_n : nTerm.hasStrVar Y = false) (hY_w : wTerm.hasStrVar Y = false) :
    VNC1Proof [] [] [.bExStr Y (.mul (.add nTerm .one) wTerm) (numOnesForm X Y nTerm wTerm)] := by
  let spec := csaBFVSpec X nTerm wTerm
  let outLen := NumTerm.mul (.add nTerm .one) wTerm
  let target := numOnesForm X Y nTerm wTerm
  let idxVar := csaBase nTerm wTerm + 6
  let Z := max (max X Y) (max spec.maxStrVar
    (max (numTermMaxStrVar outLen) (sigmaB0MaxStrVar target))) + 1
  let compPsi := csaOutPsi Z nTerm wTerm
  let W := max Z (max (numTermMaxStrVar spec.lenTerm)
    (max (sigmaB0MaxStrVar (bfvForm spec Z)) (sigmaB0MaxStrVar compPsi))) + 1
  let compForm := SigmaB0Form.bAll idxVar outLen (.iff (.mem (.var idxVar) W) compPsi)
  have hZ_spec : spec.hasStrVar Z = false := BFVSpec.hasStrVar_of_gt spec (by dsimp only [Z]; omega)
  have hZ_len : spec.lenTerm.hasStrVar Z = false := by
    dsimp only [BFVSpec.hasStrVar] at hZ_spec
    simp only [Bool.or_eq_false_iff] at hZ_spec
    dsimp only [BFVSpec.lenTerm, NumTerm.hasStrVar]
    simp [hZ_spec.1.1.1.1.1.1, hZ_spec.1.1.1.1.1.2]
  have hZ_outLen : outLen.hasStrVar Z = false := numTerm_hasStrVar_of_gt outLen (by dsimp only [Z]; omega)
  have hZ_target : target.hasStrVar Z = false := sigmaB0_hasStrVar_of_gt target (by dsimp only [Z]; omega)
  have hW_outLen : outLen.hasStrVar W = false := numTerm_hasStrVar_of_gt outLen (by dsimp only [W, Z]; omega)
  have hW_target : target.hasStrVar W = false := sigmaB0_hasStrVar_of_gt target (by dsimp only [W, Z]; omega)
  have hW_bfv : (bfvForm spec Z).hasStrVar W = false :=
    sigmaB0_hasStrVar_of_gt (bfvForm spec Z) (by dsimp only [W]; omega)
  have hW_psi : compPsi.hasStrVar W = false :=
    sigmaB0_hasStrVar_of_gt compPsi (by dsimp only [W]; omega)
  have hW_specLen : spec.lenTerm.hasStrVar W = false :=
    numTerm_hasStrVar_of_gt spec.lenTerm (by dsimp only [W]; omega)
  have hZY : Z ≠ Y := by dsimp only [Z]; omega
  have hWY : W ≠ Y := by dsimp only [W, Z]; omega
  have hWZ : W ≠ Z := by dsimp only [W]; omega
  refine .cutSigmaB1 Z Z spec.lenTerm (bfvForm spec Z)
    (fun _ h => (List.not_mem_nil h).elim) hZ_len
    (fun _ h => (List.not_mem_nil h).elim)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨beq_eq_false_iff_ne.mpr (Ne.symm hZY), hZ_outLen⟩,
        hZ_target⟩)
    (Or.inl rfl)
    (.bfvAx rfl spec Z hZ_spec) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 W W outLen compForm
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨Ne.symm hWZ, hW_specLen⟩)
    hW_outLen
    (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; exact hW_bfv)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      dsimp only [SigmaB1Form.hasStrVar]
      exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨beq_eq_false_iff_ne.mpr (Ne.symm hWY), hW_outLen⟩,
        hW_target⟩)
    (Or.inl rfl)
    (.comp W outLen compPsi idxVar
      (by dsimp only [outLen, idxVar, csaBase, NumTerm.maxVar]; omega)
      hW_outLen hW_psi) ?_
  rw [sigmaB0RenameStr_self]
  refine .exStrRename Y W outLen target List.mem_cons_self ?_
  rw [sigmaB0RenameStr_numOnesForm X Y W nTerm wTerm hY_X hY_n hY_w]
  exact soV0ExtSingle (v0W (Δ' := [numOnesForm X W nTerm wTerm])
    (v0_csa_extract_numOnes X Z W nTerm wTerm) (by v0m) (by v0m))

/-- **Syntactic Inclusion `VTC⁰ ⊆ VNC¹` (`Cook–Nguyen 2010, Ch. IX`):**
Every `VTC0Proof` translates syntactically into a `VNC1Proof` of the identical sequent by replacing
each `NUMONES` axiom instance with `vnc1_derives_numOnes`. -/
def vtc0_to_vnc1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    VTC0Proof L Γ Δ → VNC1Proof L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (vtc0_to_vnc1 π)
  | .weakL φ π => .weakL φ (vtc0_to_vnc1 π)
  | .weakR δ π => .weakR δ (vtc0_to_vnc1 π)
  | .contrL φ π => .contrL φ (vtc0_to_vnc1 π)
  | .contrR δ π => .contrR δ (vtc0_to_vnc1 π)
  | .exchL φ ψ π => .exchL φ ψ (vtc0_to_vnc1 π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vtc0_to_vnc1 π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vtc0_to_vnc1 π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (vtc0_to_vnc1 π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vtc0_to_vnc1 p1) (vtc0_to_vnc1 p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ (vtc0_to_vnc1 p1) (vtc0_to_vnc1 p2)
  | .numOnesAx _ X Y nTerm wTerm hY_X hY_n hY_w =>
      soLiftSingleton _ _ _ (vnc1_derives_numOnes X Y nTerm wTerm hY_X hY_n hY_w)
  | .bfvAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

end PNP.SecondOrderBoundedArith
