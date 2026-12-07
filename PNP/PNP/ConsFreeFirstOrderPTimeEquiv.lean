/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeFirstOrderMemoization

/-!
# First-Order `CONS`-Free Programs Characterize `PTIME`

This module completes the bidirectional characterization of deterministic polynomial time by
first-order `CONS`-free programs (`InConsFreeFO L ↔ ClockedAlternationCore.InBM_P L`),
formalizing Theorem 4 (`CF₁ = P`) of Neil D. Jones (*Journal of Functional Programming*
11(1):55–94, January 2001, `doi:10.1017/S0956796800003889`).

## Main Results

- **`consFreeFO_implies_inBM_P`**: Re-exported from `PNP.ConsFreeFirstOrderMemoization`
  (`InConsFreeFO L → ClockedAlternationCore.InBM_P L`).
- **`inBM_P_implies_consFreeFO`**: Simulates any clocked polynomial-time `BinaryMachine.Program`
  via step-and-cell recursion on base-`n` suffix counters, yielding
  `ClockedAlternationCore.InBM_P L → InConsFreeFO L`.
- **`consFreeFO_iff_inBM_P`** and **`consFreeFO_iff_secondOrderInBM_P`**: Unconditional
  characterizations `InConsFreeFO L ↔ InBM_P L`.
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

open PNP.ClockedAlternationCore hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge


mutual
private theorem evalCFExpr_fuel_mono {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) :
    ∀ (f₁ f₂ : Nat), f₁ ≤ f₂ → ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ)
      (ρ : CFEnv Γ) (v : τ.denote),
      evalCFExpr bodies f₁ e ρ = some v → evalCFExpr bodies f₂ e ρ = some v
  | 0, _, _, _, _, _, _, _, h => by simp [evalCFExpr] at h
  | f₁ + 1, 0, hle, _, _, _, _, _, _ => by omega
  | f₁ + 1, f₂ + 1, hle, _, _, .nil, _, _, h => by simpa [evalCFExpr] using h
  | f₁ + 1, f₂ + 1, hle, _, _, .boolLit _, _, _, h => by simpa [evalCFExpr] using h
  | f₁ + 1, f₂ + 1, hle, _, _, .var _, _, _, h => by simpa [evalCFExpr] using h
  | f₁ + 1, f₂ + 1, hle, _, _, .hd e', ρ, v, h => by
      simp only [evalCFExpr, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨w', hw', rfl⟩
      exact ⟨w', evalCFExpr_fuel_mono bodies f₁ f₂ (by omega) e' ρ w' hw', rfl⟩
  | f₁ + 1, f₂ + 1, hle, _, _, .tl e', ρ, v, h => by
      simp only [evalCFExpr, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨w', hw', rfl⟩
      exact ⟨w', evalCFExpr_fuel_mono bodies f₁ f₂ (by omega) e' ρ w' hw', rfl⟩
  | f₁ + 1, f₂ + 1, hle, _, _, .isNil e', ρ, v, h => by
      simp only [evalCFExpr, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨w', hw', rfl⟩
      exact ⟨w', evalCFExpr_fuel_mono bodies f₁ f₂ (by omega) e' ρ w' hw', rfl⟩
  | f₁ + 1, f₂ + 1, hle, _, _, .ite c t f, ρ, v, h => by
      simp only [evalCFExpr, Option.bind_eq_some_iff] at h ⊢
      rcases h with ⟨b, hc, hbr⟩
      refine ⟨b, evalCFExpr_fuel_mono bodies f₁ f₂ (by omega) c ρ b hc, ?_⟩
      cases b <;> exact evalCFExpr_fuel_mono bodies f₁ f₂ (by omega) _ ρ v hbr
  | f₁ + 1, f₂ + 1, hle, _, _, .call g args, ρ, v, h => by
      simp only [evalCFExpr, Option.bind_eq_some_iff] at h ⊢
      rcases h with ⟨vs, hargs, hbody⟩
      exact ⟨vs, evalCFArgs_fuel_mono bodies f₁ f₂ (by omega) args ρ vs hargs,
        evalCFExpr_fuel_mono bodies f₁ f₂ (by omega) (bodies g) vs v hbody⟩
termination_by f₁ _ _ _ _ e _ _ _ => (f₁, sizeOf e)
decreasing_by all_goals (try simp only [CFExpr.hd.sizeOf_spec, CFExpr.tl.sizeOf_spec,
  CFExpr.isNil.sizeOf_spec, CFExpr.ite.sizeOf_spec, CFExpr.call.sizeOf_spec]; omega)

private theorem evalCFArgs_fuel_mono {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) :
    ∀ (f₁ f₂ : Nat), f₁ ≤ f₂ → ∀ {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ)
      (ρ : CFEnv Γ) (vs : CFEnv Δ),
      evalCFArgs bodies f₁ args ρ = some vs → evalCFArgs bodies f₂ args ρ = some vs
  | 0, _, _, _, _, _, _, _, h => by simp [evalCFArgs] at h
  | f₁ + 1, 0, hle, _, _, _, _, _, _ => by omega
  | f₁ + 1, f₂ + 1, hle, _, _, .nil, _, _, h => by simpa [evalCFArgs] using h
  | f₁ + 1, f₂ + 1, hle, _, _, .cons e tl, ρ, vs, h => by
      simp only [evalCFArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨v, hv, vs', hvs', rfl⟩
      exact ⟨v, evalCFExpr_fuel_mono bodies f₁ f₂ (by omega) e ρ v hv,
        vs', evalCFArgs_fuel_mono bodies f₁ f₂ (by omega) tl ρ vs' hvs', rfl⟩
termination_by f₁ _ _ _ _ args _ _ _ => (f₁, sizeOf args)
decreasing_by all_goals (try simp only [CFArgs.cons.sizeOf_spec]; omega)
end

private theorem evalCFExpr_boolLit {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} (b : Bool) (ρ : CFEnv Γ) :
    evalCFExpr bodies (fuel + 1) (.boolLit b) ρ = some b := rfl

private theorem evalCFExpr_var {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} (i : Fin Γ.length) (ρ : CFEnv Γ) :
    evalCFExpr bodies (fuel + 1) (.var i) ρ = some (ρ.get i) := rfl

private theorem evalCFExpr_hd {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} (e : CFExpr sig Γ .word) (ρ : CFEnv Γ) :
    evalCFExpr bodies (fuel + 1) (.hd e) ρ = (evalCFExpr bodies fuel e ρ).map (fun w => w.headD false) :=
  rfl

private theorem evalCFExpr_tl {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} (e : CFExpr sig Γ .word) (ρ : CFEnv Γ) :
    evalCFExpr bodies (fuel + 1) (.tl e) ρ = (evalCFExpr bodies fuel e ρ).map List.tail :=
  rfl

private theorem evalCFExpr_isNil {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} (e : CFExpr sig Γ .word) (ρ : CFEnv Γ) :
    evalCFExpr bodies (fuel + 1) (.isNil e) ρ = (evalCFExpr bodies fuel e ρ).map List.isEmpty :=
  rfl

private theorem evalCFExpr_ite {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} {τ : CFBaseTy}
    (c : CFExpr sig Γ .bool) (t f : CFExpr sig Γ τ) (ρ : CFEnv Γ) :
    evalCFExpr bodies (fuel + 1) (.ite c t f) ρ =
      (evalCFExpr bodies fuel c ρ).bind (fun b =>
        if b then evalCFExpr bodies fuel t ρ else evalCFExpr bodies fuel f ρ) := rfl

private theorem evalCFExpr_call {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} (g : Fin sig.length) (args : CFArgs sig Γ sig[g].1) (ρ : CFEnv Γ) :
    evalCFExpr bodies (fuel + 1) (.call g args) ρ =
      (evalCFArgs bodies fuel args ρ).bind (fun vs => evalCFExpr bodies fuel (bodies g) vs) := rfl

private theorem evalCFArgs_nil {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} (ρ : CFEnv Γ) :
    evalCFArgs bodies (fuel + 1) .nil ρ = some .nil := rfl

private theorem evalCFArgs_cons {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (fuel : Nat) {Γ : List CFBaseTy} {τ : CFBaseTy} {Δ : List CFBaseTy}
    (e : CFExpr sig Γ τ) (tl : CFArgs sig Γ Δ) (ρ : CFEnv Γ) :
    evalCFArgs bodies (fuel + 1) (.cons e tl) ρ =
      (evalCFExpr bodies fuel e ρ).bind (fun v =>
        (evalCFArgs bodies fuel tl ρ).map (fun vs => CFEnv.cons v vs)) := rfl

private def smallOrMainExpr {sig : CFSig} (L : Word → Bool)
    (mainExpr : CFExpr sig [.word] .bool) : CFExpr sig [.word] .bool :=
  .ite (.isNil (.var ⟨0, by simp⟩)) (.boolLit (L []))
    (.ite (.isNil (.tl (.var ⟨0, by simp⟩)))
      (.ite (.hd (.var ⟨0, by simp⟩)) (.boolLit (L [true])) (.boolLit (L [false])))
      mainExpr)

private theorem evalCFExpr_smallOrMain_small {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (L : Word → Bool) (mainExpr : CFExpr sig [.word] .bool) (w : Word) (hw : w.length < 2) :
    evalCFExpr bodies 10 (smallOrMainExpr L mainExpr) (.cons w .nil) = some (L w) := by
  cases w with
  | nil => rfl
  | cons b tl =>
      cases tl with
      | nil => cases b <;> rfl
      | cons _ _ => simp at hw

private theorem ite_true_eq {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_false_eq {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

private theorem evalCFExpr_smallOrMain_large {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (L : Word → Bool) (mainExpr : CFExpr sig [.word] .bool) (w : Word) (hw : 2 ≤ w.length)
    (fuel : Nat) (v : Bool) (hm : evalCFExpr bodies fuel mainExpr (.cons w .nil) = some v) :
    evalCFExpr bodies (fuel + 5) (smallOrMainExpr L mainExpr) (.cons w .nil) = some v := by
  have hne1 : w.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil]; omega
  have hne2 : w.tail.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, List.length_tail]; omega
  have hm' := evalCFExpr_fuel_mono bodies fuel (fuel + 3) (by omega) mainExpr (.cons w .nil) v hm
  have hget : ∀ (h : 0 < [CFBaseTy.word].length), (CFEnv.cons w CFEnv.nil).get ⟨0, h⟩ = w :=
    fun _ => rfl
  dsimp only [smallOrMainExpr]
  change evalCFExpr bodies ((fuel + 4) + 1) _ _ = _
  rw [evalCFExpr_ite, evalCFExpr_isNil, evalCFExpr_var]
  simp only [hget, Option.map_some, Option.bind_some, hne1, Bool.false_eq_true, ↓reduceIte]
  change evalCFExpr bodies ((fuel + 3) + 1) _ _ = _
  rw [evalCFExpr_ite, evalCFExpr_isNil, evalCFExpr_tl, evalCFExpr_var]
  simp only [hget, Option.map_some, Option.bind_some, hne2, Bool.false_eq_true, ↓reduceIte, hm']

private structure AbsCfg where
  state : Nat
  pos : Int
  tape : Int → BinaryMachine.Symbol

private def absInit (w : Word) : AbsCfg where
  state := 0
  pos := 0
  tape := fun i => if 0 ≤ i ∧ i < (w.length : Int) then some (w.getD i.toNat false) else none

private def absStep (p : BinaryMachine.Program) (a : AbsCfg) : AbsCfg :=
  match BinaryMachine.lookup p a.state (a.tape a.pos) with
  | none => a
  | some ins =>
      if ins.1 < p.length then
        if ins.2 = 1 then ⟨ins.1, a.pos - 1, a.tape⟩
        else if ins.2 = 2 then ⟨ins.1, a.pos + 1, a.tape⟩
        else if ins.2 = 3 then ⟨ins.1, a.pos, fun i => if i = a.pos then none else a.tape i⟩
        else if ins.2 = 4 then ⟨ins.1, a.pos, fun i => if i = a.pos then some false else a.tape i⟩
        else if ins.2 = 5 then ⟨ins.1, a.pos, fun i => if i = a.pos then some true else a.tape i⟩
        else a
      else a

private def absRun (p : BinaryMachine.Program) (t : Nat) (w : Word) : AbsCfg :=
  Nat.rec (absInit w) (fun _ a => absStep p a) t

private theorem absRun_pos_bound (p : BinaryMachine.Program) (w : Word) :
    ∀ t, Int.natAbs (absRun p t w).pos ≤ t
  | 0 => by simp [absRun, absInit]
  | t + 1 => by
      have ih := absRun_pos_bound p w t
      change Int.natAbs (absStep p (absRun p t w)).pos ≤ t + 1
      dsimp only [absStep]
      cases BinaryMachine.lookup p (absRun p t w).state ((absRun p t w).tape (absRun p t w).pos) with
      | none => exact Nat.le_succ_of_le ih
      | some ins =>
          have hsub : ∀ x : Int, Int.natAbs (x - 1) ≤ Int.natAbs x + 1 := by
            intro x; cases x <;> simp; all_goals omega
          have hadd : ∀ x : Int, Int.natAbs (x + 1) ≤ Int.natAbs x + 1 := by
            intro x; cases x <;> simp; all_goals omega
          dsimp only
          split_ifs
          · exact le_trans (hsub _) (Nat.succ_le_succ ih)
          · exact le_trans (hadd _) (Nat.succ_le_succ ih)
          all_goals exact Nat.le_succ_of_le ih

private def AbsMatch (c : BinaryMachine.Config) (a : AbsCfg) : Prop :=
  c.1 = a.state ∧
  c.2.2.1 = a.tape a.pos ∧
  (∀ k : Nat, c.2.1.getD k none = a.tape (a.pos - (k + 1 : Int))) ∧
  (∀ k : Nat, c.2.2.2.getD k none = a.tape (a.pos + (k + 1 : Int)))

private theorem list_getD_eq_getElem?_getD {α : Type*} (xs : List α) (k : Nat) (d : α) :
    xs.getD k d = xs[k]?.getD d := by
  simp [List.getD]

private theorem absMatch_init (w : Word) : AbsMatch (BinaryMachine.initial w) (absInit w) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · cases w with
    | nil => simp [BinaryMachine.initial, absInit]
    | cons b tl => simp [BinaryMachine.initial, absInit]
  · intro k; simp [BinaryMachine.initial, absInit]; omega
  · intro k
    simp only [BinaryMachine.initial, absInit, list_getD_eq_getElem?_getD]
    rw [List.getElem?_tail, List.getElem?_map]
    cases h : w[k + 1]? with
    | none =>
        have hk : w.length ≤ k + 1 := List.getElem?_eq_none_iff.mp h
        have hlt : ¬ (0 ≤ (0 : Int) + (k + 1 : Int) ∧ (0 : Int) + (k + 1 : Int) < w.length) := by omega
        rw [ite_false_eq hlt]; rfl
    | some b =>
        have hk : k + 1 < w.length := (List.getElem?_eq_some_iff.mp h).1
        have hlt : 0 ≤ (0 : Int) + (k + 1 : Int) ∧ (0 : Int) + (k + 1 : Int) < w.length := by omega
        rw [ite_true_eq hlt]; simp [h]

private theorem absMatch_left {t : BinaryMachine.TapeData} {pos : Int} {tp : Int → BinaryMachine.Symbol}
    (hh : t.2.1 = tp pos)
    (hl : ∀ k : Nat, t.1.getD k none = tp (pos - (k + 1 : Int)))
    (hr : ∀ k : Nat, t.2.2.getD k none = tp (pos + (k + 1 : Int))) :
    (BinaryMachine.left t).2.1 = tp (pos - 1) ∧
    (∀ k : Nat, (BinaryMachine.left t).1.getD k none = tp (pos - 1 - (k + 1 : Int))) ∧
    (∀ k : Nat, (BinaryMachine.left t).2.2.getD k none = tp (pos - 1 + (k + 1 : Int))) := by
  obtain ⟨l, a, r⟩ := t
  dsimp only at hh hl hr
  cases l with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [BinaryMachine.left] using hl 0
      · intro k
        have h := hl (k + 1)
        simp only [BinaryMachine.left, list_getD_eq_getElem?_getD, List.getElem?_nil] at h ⊢
        exact h.trans (congrArg tp (by push_cast; omega))
      · intro k
        cases k with
        | zero => simp [BinaryMachine.left, hh]
        | succ k' =>
            have h := hr k'
            simp only [BinaryMachine.left, list_getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
            exact h.trans (congrArg tp (by push_cast; omega))
  | cons b l' =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [BinaryMachine.left] using hl 0
      · intro k
        have h := hl (k + 1)
        simp only [BinaryMachine.left, list_getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
        exact h.trans (congrArg tp (by push_cast; omega))
      · intro k
        cases k with
        | zero => simp [BinaryMachine.left, hh]
        | succ k' =>
            have h := hr k'
            simp only [BinaryMachine.left, list_getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
            exact h.trans (congrArg tp (by push_cast; omega))

private theorem absMatch_right {t : BinaryMachine.TapeData} {pos : Int} {tp : Int → BinaryMachine.Symbol}
    (hh : t.2.1 = tp pos)
    (hl : ∀ k : Nat, t.1.getD k none = tp (pos - (k + 1 : Int)))
    (hr : ∀ k : Nat, t.2.2.getD k none = tp (pos + (k + 1 : Int))) :
    (BinaryMachine.right t).2.1 = tp (pos + 1) ∧
    (∀ k : Nat, (BinaryMachine.right t).1.getD k none = tp (pos + 1 - (k + 1 : Int))) ∧
    (∀ k : Nat, (BinaryMachine.right t).2.2.getD k none = tp (pos + 1 + (k + 1 : Int))) := by
  obtain ⟨l, a, r⟩ := t
  dsimp only at hh hl hr
  cases r with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [BinaryMachine.right] using hr 0
      · intro k
        cases k with
        | zero => simp [BinaryMachine.right, hh]
        | succ k' =>
            have h := hl k'
            simp only [BinaryMachine.right, list_getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
            exact h.trans (congrArg tp (by push_cast; omega))
      · intro k
        have h := hr (k + 1)
        simp only [BinaryMachine.right, list_getD_eq_getElem?_getD, List.getElem?_nil] at h ⊢
        exact h.trans (congrArg tp (by push_cast; omega))
  | cons b r' =>
      refine ⟨?_, ?_, ?_⟩
      · simpa [BinaryMachine.right] using hr 0
      · intro k
        cases k with
        | zero => simp [BinaryMachine.right, hh]
        | succ k' =>
            have h := hl k'
            simp only [BinaryMachine.right, list_getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
            exact h.trans (congrArg tp (by push_cast; omega))
      · intro k
        have h := hr (k + 1)
        simp only [BinaryMachine.right, list_getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
        exact h.trans (congrArg tp (by push_cast; omega))

private theorem absMatch_step (p : BinaryMachine.Program) {c : BinaryMachine.Config} {a : AbsCfg}
    (hm : AbsMatch c a) :
    AbsMatch (BinaryMachine.tick p (c, 0)).1 (absStep p a) := by
  rcases c with ⟨st, l, hd, r⟩
  rcases hm with ⟨hs, hh, hl, hr⟩
  dsimp only at hs hh hl hr
  dsimp only [BinaryMachine.tick, absStep, BinaryMachine.step]
  rw [hs, hh]
  cases hlu : BinaryMachine.lookup p a.state (a.tape a.pos) with
  | none => exact ⟨rfl, rfl, hl, hr⟩
  | some ins =>
      dsimp only [Option.bind_some]
      split_ifs with hlt h1 h2 h3 h4 h5
      · simp only [BinaryMachine.action, h1, ↓reduceIte]
        exact ⟨rfl, absMatch_left rfl hl hr⟩
      · simp only [BinaryMachine.action, h2, ↓reduceIte]
        exact ⟨rfl, absMatch_right rfl hl hr⟩
      · simp only [BinaryMachine.action, h3, ↓reduceIte]
        refine ⟨rfl, by simp [BinaryMachine.write], ?_, ?_⟩
        · intro k; have hne : a.pos - (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only; rw [ite_false_eq hne]; exact hl k
        · intro k; have hne : a.pos + (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only; rw [ite_false_eq hne]; exact hr k
      · simp only [BinaryMachine.action, h4, ↓reduceIte]
        refine ⟨rfl, by simp [BinaryMachine.write], ?_, ?_⟩
        · intro k; have hne : a.pos - (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only; rw [ite_false_eq hne]; exact hl k
        · intro k; have hne : a.pos + (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only; rw [ite_false_eq hne]; exact hr k
      · simp only [BinaryMachine.action, h5, ↓reduceIte]
        refine ⟨rfl, by simp [BinaryMachine.write], ?_, ?_⟩
        · intro k; have hne : a.pos - (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only; rw [ite_false_eq hne]; exact hl k
        · intro k; have hne : a.pos + (k + 1 : Int) ≠ a.pos := by omega
          rw [BinaryMachine.write]; dsimp only; rw [ite_false_eq hne]; exact hr k
      · simp only [BinaryMachine.action, h1, h2, h3, h4, h5, ↓reduceIte, Option.map_none]
        exact ⟨rfl, rfl, hl, hr⟩
      · exact ⟨rfl, rfl, hl, hr⟩

private theorem absRun_match (p : BinaryMachine.Program) (w : Word) :
    ∀ t, AbsMatch (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1 (absRun p t w)
  | 0 => absMatch_init w
  | t + 1 => by
      have ih := absRun_match p w t
      rw [BinaryMachine.boundedRun_succ]
      have htick : (BinaryMachine.tick p (BinaryMachine.boundedRun p t (BinaryMachine.initial w))).1 =
          (BinaryMachine.tick p ((BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1, 0)).1 := by
        dsimp only [BinaryMachine.tick]
        cases BinaryMachine.step p (BinaryMachine.boundedRun p t (BinaryMachine.initial w)).1 <;> rfl
      rw [htick]
      exact absMatch_step p ih

private def absHaltOutput (p : BinaryMachine.Program) (a : AbsCfg) : Option Bool :=
  (BinaryMachine.lookup p a.state (a.tape a.pos)).bind fun ins =>
    if ins.2 = 0 then a.tape a.pos else none

private theorem absHaltOutput_eq (p : BinaryMachine.Program) (w : Word) (t : Nat) :
    BinaryMachine.evaluate p w t = absHaltOutput p (absRun p t w) := by
  rcases absRun_match p w t with ⟨hs, hh, _, _⟩
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput, absHaltOutput]
  rw [hs, hh]

private theorem pow_deg_bound {n ct kt : Nat} (hn : 2 ≤ n) :
    ct * (n + 2) ^ kt + 2 < n ^ (ct + 2 * kt + 3) := by
  have h2 : n + 2 ≤ n ^ 2 := by nlinarith
  have hkt : (n + 2) ^ kt ≤ n ^ (2 * kt) := by
    calc (n + 2) ^ kt ≤ (n ^ 2) ^ kt := Nat.pow_le_pow_left h2 kt
      _ = n ^ (2 * kt) := by rw [← Nat.pow_mul]
  have hct : ct + 1 ≤ n ^ ct := by
    induction ct with
    | zero => simp
    | succ k ih =>
        rw [Nat.pow_succ]
        have : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
        nlinarith
  have hmul : ct * (n + 2) ^ kt ≤ n ^ (ct + 2 * kt) := by
    calc ct * (n + 2) ^ kt ≤ n ^ ct * n ^ (2 * kt) := Nat.mul_le_mul (by omega) hkt
      _ = n ^ (ct + 2 * kt) := (Nat.pow_add _ _ _).symm
  have h3 : n ^ (ct + 2 * kt) + 2 < n ^ (ct + 2 * kt + 3) := by
    have hp : 1 ≤ n ^ (ct + 2 * kt) := Nat.one_le_pow _ _ (by omega)
    have h8 : n ^ (ct + 2 * kt + 3) = n ^ (ct + 2 * kt) * n ^ 3 := Nat.pow_add _ _ _
    have hn3 : 8 ≤ n ^ 3 := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    nlinarith
  omega

private def evalDig (w u : Word) : Nat := w.length - u.length

private def ValidDig (w u : Word) : Prop := ∃ d < w.length, u = w.drop d

private theorem validDig_tail {w u : Word} (h : ValidDig w u) (hne : u.tail.isEmpty = false) :
    ValidDig w u.tail ∧ evalDig w u.tail = evalDig w u + 1 := by
  rcases h with ⟨d, hd, rfl⟩
  have hne_nil : (w.drop d).tail ≠ [] := List.isEmpty_eq_false_iff.mp hne
  have hlen : 0 < (w.drop d).tail.length := List.length_pos_iff_ne_nil.mpr hne_nil
  rw [List.length_tail, List.length_drop] at hlen
  refine ⟨⟨d + 1, by omega, by rw [List.tail_drop]⟩, ?_⟩
  dsimp only [evalDig]
  rw [List.tail_drop, List.length_drop, List.length_drop]
  omega

private def evalCtr (w : Word) : (D : Nat) → (Fin D → Word) → Nat
  | 0, _ => 0
  | D + 1, ds => evalDig w (ds 0) + w.length * evalCtr w D (fun k => ds k.succ)

private def ValidCtr (w : Word) (D : Nat) (ds : Fin D → Word) : Prop :=
  ∀ k : Fin D, ValidDig w (ds k)

private theorem evalCtr_lt_pow (w : Word) :
    ∀ (D : Nat) (ds : Fin D → Word), ValidCtr w D ds → evalCtr w D ds < w.length ^ D
  | 0, _, _ => by simp [evalCtr]
  | D + 1, ds, hds => by
      have ih := evalCtr_lt_pow w D (fun k => ds k.succ) (fun k => hds k.succ)
      rcases hds 0 with ⟨d, hd, h0⟩
      have hd_eq : evalDig w (ds 0) = d := by
        dsimp only [evalDig]; rw [h0, List.length_drop]; omega
      dsimp only [evalCtr]
      rw [hd_eq, Nat.pow_succ, Nat.mul_comm (w.length ^ D)]
      nlinarith

private theorem evalCtr_max (w : Word) (hn : 2 ≤ w.length) :
    ∀ D : Nat, evalCtr w D (fun _ => w.drop (w.length - 1)) = w.length ^ D - 1
  | 0 => by simp [evalCtr]
  | D + 1 => by
      have ih := evalCtr_max w hn D
      dsimp only [evalCtr]
      rw [ih]
      have hd : evalDig w (w.drop (w.length - 1)) = w.length - 1 := by
        dsimp only [evalDig]; rw [List.length_drop]; omega
      rw [hd, Nat.pow_succ, Nat.mul_comm (w.length ^ D)]
      have hp : 1 ≤ w.length ^ D := Nat.one_le_pow _ _ (by omega)
      have hsub : w.length * (w.length ^ D - 1) = w.length * w.length ^ D - w.length := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hmul_le : w.length ≤ w.length * w.length ^ D := Nat.le_mul_of_pos_right _ hp
      omega

private theorem validDig_eq_of_length_eq {w u v : Word} (hu : ValidDig w u) (hv : ValidDig w v)
    (hlen : u.length = v.length) : u = v := by
  rcases hu with ⟨du, hdu, rfl⟩
  rcases hv with ⟨dv, hdv, rfl⟩
  simp only [List.length_drop] at hlen
  have : du = dv := by omega
  subst this
  rfl

private theorem evalDig_eq_zero_iff {w u : Word} (hu : ValidDig w u) :
    u.length = w.length ↔ evalDig w u = 0 := by
  rcases hu with ⟨d, hd, rfl⟩
  simp only [evalDig, List.length_drop]
  omega

private theorem validDig_tail_isEmpty_iff {w u : Word} (hu : ValidDig w u) :
    u.tail.isEmpty = true ↔ evalDig w u = w.length - 1 := by
  rcases hu with ⟨d, hd, rfl⟩
  simp only [evalDig, List.isEmpty_iff, ← List.length_eq_zero_iff, List.length_tail, List.length_drop]
  omega

private def decCtrDig (w : Word) (D : Nat) (ds : Fin D → Word) (k : Fin D) : Word :=
  if ∀ j : Nat, (hj : j < k.1) → (ds ⟨j, lt_trans hj k.2⟩).length = w.length then
    if (ds k).length = w.length then w.drop (w.length - 1)
    else w.drop (evalDig w (ds k) - 1)
  else ds k

private def incCtrDig (w : Word) (D : Nat) (ds : Fin D → Word) (k : Fin D) : Word :=
  if ∀ j : Nat, (hj : j < k.1) → (ds ⟨j, lt_trans hj k.2⟩).tail.isEmpty = true then
    if (ds k).tail.isEmpty then w else (ds k).tail
  else ds k

private theorem validCtr_decCtrDig {w : Word} (hn : 2 ≤ w.length) {D : Nat} {ds : Fin D → Word}
    (hds : ValidCtr w D ds) : ValidCtr w D (decCtrDig w D ds) := by
  intro k
  dsimp only [decCtrDig]
  split_ifs
  · exact ⟨w.length - 1, by omega, rfl⟩
  · rcases hds k with ⟨d, hd, hdk⟩
    refine ⟨d - 1, by omega, ?_⟩
    dsimp only [evalDig]
    rw [hdk, List.length_drop]
    have : w.length - (w.length - d) - 1 = d - 1 := by omega
    rw [this]
  · exact hds k

private theorem validCtr_incCtrDig {w : Word} (hn : 2 ≤ w.length) {D : Nat} {ds : Fin D → Word}
    (hds : ValidCtr w D ds) : ValidCtr w D (incCtrDig w D ds) := by
  intro k
  dsimp only [incCtrDig]
  split_ifs with _ htail
  · exact ⟨0, by omega, by simp⟩
  · have hne : (ds k).tail.isEmpty = false := Bool.eq_false_iff.mpr htail
    exact (validDig_tail (hds k) hne).1
  · exact hds k

private theorem evalCtr_decCtrDig (w : Word) (hn : 2 ≤ w.length) :
    ∀ {D : Nat} {ds : Fin D → Word}, ValidCtr w D ds → 0 < evalCtr w D ds →
      evalCtr w D (decCtrDig w D ds) = evalCtr w D ds - 1
  | 0, _, _, hpos => by simp [evalCtr] at hpos
  | D + 1, ds, hds, hpos => by
      have ih := @evalCtr_decCtrDig w hn D (fun k => ds k.succ) (fun k => hds k.succ)
      rcases hds 0 with ⟨d0, hd0, h0eq⟩
      have hd0_val : evalDig w (ds 0) = d0 := by
        dsimp only [evalDig]; rw [h0eq, List.length_drop]; omega
      dsimp only [evalCtr] at hpos ⊢
      rw [hd0_val] at hpos
      by_cases hz : d0 = 0
      · subst hz
        have hlen0 : (ds 0).length = w.length := by rw [h0eq]; simp
        have hdec0 : evalDig w (decCtrDig w (D + 1) ds 0) = w.length - 1 := by
          dsimp only [decCtrDig, evalDig]
          have hc : ∀ j (hj : j < (0 : Fin (D + 1)).1),
              (ds ⟨j, lt_trans hj (Nat.zero_lt_succ D)⟩).length = w.length := fun _ hj => by
            simp at hj
          rw [ite_true_eq hc, ite_true_eq hlen0]
          simp only [List.length_drop]
          omega
        have hsucc : (fun k : Fin D => decCtrDig w (D + 1) ds k.succ) =
            decCtrDig w D (fun k => ds k.succ) := by
          funext k
          dsimp only [decCtrDig]
          have heq : (∀ j (hj : j < k.succ.1),
              (ds ⟨j, lt_trans hj k.succ.2⟩).length = w.length) ↔
              (∀ j (hj : j < k.1),
                (ds (Fin.succ ⟨j, lt_trans hj k.2⟩)).length = w.length) := by
            constructor
            · intro h j hj; exact h (j + 1) (by simp; omega)
            · intro h j hj
              cases j with
              | zero => exact hlen0
              | succ j' => exact h j' (by simp at hj; omega)
          simp only [heq]
        have hrest : 0 < evalCtr w D (fun k => ds k.succ) := by
          by_contra hc
          have : evalCtr w D (fun k => ds k.succ) = 0 := by omega
          rw [this] at hpos; simp at hpos
        rw [hdec0, hsucc, ih hrest]
        have hm := Nat.mul_sub_left_distrib w.length (evalCtr w D (fun k => ds k.succ)) 1
        rw [Nat.mul_one] at hm
        have hwle : w.length ≤ w.length * evalCtr w D (fun k => ds k.succ) :=
          Nat.le_mul_of_pos_right _ hrest
        omega
      · have hne0 : (ds 0).length ≠ w.length := by
          rw [h0eq, List.length_drop]; omega
        have hdec0 : evalDig w (decCtrDig w (D + 1) ds 0) = d0 - 1 := by
          dsimp only [decCtrDig, evalDig]
          have hc : ∀ j (hj : j < (0 : Fin (D + 1)).1),
              (ds ⟨j, lt_trans hj (Nat.zero_lt_succ D)⟩).length = w.length := fun _ hj => by
            simp at hj
          rw [ite_true_eq hc, ite_false_eq hne0]
          have hlen_ds : (ds 0).length = w.length - d0 := by rw [h0eq, List.length_drop]
          rw [hlen_ds, List.length_drop]
          omega
        have hsucc : (fun k : Fin D => decCtrDig w (D + 1) ds k.succ) = fun k => ds k.succ := by
          funext k
          dsimp only [decCtrDig]
          have hc : ¬ (∀ j (hj : j < k.succ.1),
              (ds ⟨j, lt_trans hj k.succ.2⟩).length = w.length) := fun h =>
            hne0 (h 0 (Nat.zero_lt_succ _))
          rw [ite_false_eq hc]
        rw [hdec0, hsucc, hd0_val]
        omega

private theorem evalCtr_incCtrDig (w : Word) (hn : 2 ≤ w.length) :
    ∀ {D : Nat} {ds : Fin D → Word}, ValidCtr w D ds → evalCtr w D ds + 1 < w.length ^ D →
      evalCtr w D (incCtrDig w D ds) = evalCtr w D ds + 1
  | 0, _, _, hlt => by simp [evalCtr] at hlt
  | D + 1, ds, hds, hlt => by
      have ih := @evalCtr_incCtrDig w hn D (fun k => ds k.succ) (fun k => hds k.succ)
      rcases hds 0 with ⟨d0, hd0, h0eq⟩
      have hd0_val : evalDig w (ds 0) = d0 := by
        dsimp only [evalDig]; rw [h0eq, List.length_drop]; omega
      dsimp only [evalCtr] at hlt ⊢
      rw [hd0_val] at hlt
      by_cases hm : d0 = w.length - 1
      · subst hm
        have htail0 : (ds 0).tail.isEmpty = true :=
          (validDig_tail_isEmpty_iff (hds 0)).mpr hd0_val
        have hinc0 : evalDig w (incCtrDig w (D + 1) ds 0) = 0 := by
          dsimp only [incCtrDig, evalDig]
          have hc : ∀ j (hj : j < (0 : Fin (D + 1)).1),
              (ds ⟨j, lt_trans hj (Nat.zero_lt_succ D)⟩).tail.isEmpty = true :=
            fun _ hj => by simp at hj
          simp [htail0]
        have hsucc : (fun k : Fin D => incCtrDig w (D + 1) ds k.succ) =
            incCtrDig w D (fun k => ds k.succ) := by
          funext k
          dsimp only [incCtrDig]
          have heq : (∀ j (hj : j < k.succ.1),
              (ds ⟨j, lt_trans hj k.succ.2⟩).tail.isEmpty = true) ↔
              (∀ j (hj : j < k.1),
                (ds (Fin.succ ⟨j, lt_trans hj k.2⟩)).tail.isEmpty = true) := by
            constructor
            · intro h j hj; exact h (j + 1) (by simp; omega)
            · intro h j hj
              cases j with
              | zero => exact htail0
              | succ j' => exact h j' (by simp at hj; omega)
          simp only [heq]
        have hrest_lt : evalCtr w D (fun k => ds k.succ) + 1 < w.length ^ D := by
          rw [Nat.pow_succ, Nat.mul_comm (w.length ^ D)] at hlt
          by_contra hc
          have hge : w.length ^ D ≤ evalCtr w D (fun k => ds k.succ) + 1 := by omega
          have hge2 : w.length ^ D ≤ evalCtr w D (fun k => ds k.succ) := by
            have : evalCtr w D (fun k => ds k.succ) + 1 = w.length ^ D ∨
                w.length ^ D < evalCtr w D (fun k => ds k.succ) + 1 := by omega
            rcases this with heq | hlt2
            · have : w.length * evalCtr w D (fun k => ds k.succ) =
                  w.length * (w.length ^ D - 1) := by rw [← heq]; simp
              have hp : 1 ≤ w.length ^ D := Nat.one_le_pow _ _ (by omega)
              have hsub : w.length * (w.length ^ D - 1) = w.length * w.length ^ D - w.length := by
                rw [Nat.mul_sub_left_distrib, Nat.mul_one]
              omega
            · omega
          nlinarith
        rw [hinc0, hsucc, ih hrest_lt, hd0_val]
        have hw1 : w.length - 1 + 1 = w.length := by omega
        calc 0 + w.length * (evalCtr w D (fun k => ds k.succ) + 1)
            = w.length * evalCtr w D (fun k => ds k.succ) + w.length := by ring
          _ = w.length - 1 + w.length * evalCtr w D (fun k => ds k.succ) + 1 := by omega
      · have hntail : (ds 0).tail.isEmpty = false := by
          rw [Bool.eq_false_iff]
          intro h
          exact hm (hd0_val.symm.trans ((validDig_tail_isEmpty_iff (hds 0)).mp h))
        have hinc0 : evalDig w (incCtrDig w (D + 1) ds 0) = d0 + 1 := by
          dsimp only [incCtrDig]
          have hc : ∀ j (hj : j < (0 : Fin (D + 1)).1),
              (ds ⟨j, lt_trans hj (Nat.zero_lt_succ D)⟩).tail.isEmpty = true :=
            fun _ hj => by simp at hj
          have hnt_ne : (ds 0).tail.isEmpty ≠ true := fun h => by
            rw [hntail] at h; cases h
          rw [ite_true_eq hc, ite_false_eq hnt_ne]
          rw [(validDig_tail (hds 0) hntail).2, hd0_val]
        have hsucc : (fun k : Fin D => incCtrDig w (D + 1) ds k.succ) = fun k => ds k.succ := by
          funext k
          dsimp only [incCtrDig]
          have hc : ¬ (∀ j (hj : j < k.succ.1),
              (ds ⟨j, lt_trans hj k.succ.2⟩).tail.isEmpty = true) := fun h => by
            have h0 := h 0 (Nat.zero_lt_succ _)
            change (ds 0).tail.isEmpty = true at h0
            rw [hntail] at h0
            cases h0
          rw [ite_false_eq hc]
        rw [hinc0, hsucc, hd0_val]
        omega

private def signedInt (w : Word) (D : Nat) (s : Bool) (ps : Fin D → Word) : Int :=
  if s then (evalCtr w D ps : Int) else -(evalCtr w D ps : Int)

private def ValidSigned (w : Word) (D : Nat) (s : Bool) (ps : Fin D → Word) : Prop :=
  ValidCtr w D ps ∧ (s = false → 0 < evalCtr w D ps)

private def moveLeftSign (w : Word) (D : Nat) (s : Bool) (ps : Fin D → Word) : Bool :=
  if s then if ∀ k : Fin D, (ps k).length = w.length then false else true else false

private def moveLeftDig (w : Word) (D : Nat) (s : Bool) (ps : Fin D → Word) (k : Fin D) : Word :=
  if s then
    if ∀ j : Fin D, (ps j).length = w.length then incCtrDig w D ps k else decCtrDig w D ps k
  else incCtrDig w D ps k

private def moveRightSign (w : Word) (D : Nat) (s : Bool) (ps : Fin D → Word) : Bool :=
  if s then true
  else if ∀ k : Fin D, (decCtrDig w D ps k).length = w.length then true else false

private def moveRightDig (w : Word) (D : Nat) (s : Bool) (ps : Fin D → Word) (k : Fin D) : Word :=
  if s then incCtrDig w D ps k else decCtrDig w D ps k

private theorem validCtr_eq_zero_iff {w : Word} {D : Nat} {ds : Fin D → Word}
    (hds : ValidCtr w D ds) :
    (∀ k : Fin D, (ds k).length = w.length) ↔ evalCtr w D ds = 0 := by
  induction D with
  | zero => simp [evalCtr]
  | succ D ih =>
      have ih' := ih (fun k => hds k.succ)
      constructor
      · intro h
        have h0 := (evalDig_eq_zero_iff (hds 0)).mp (h 0)
        have h1 := ih'.mp (fun k => h k.succ)
        simp [evalCtr, h0, h1]
      · intro h k
        dsimp only [evalCtr] at h
        have h0 : evalDig w (ds 0) = 0 := by omega
        have h1 : evalCtr w D (fun k => ds k.succ) = 0 := by
          by_contra hc
          rcases hds 0 with ⟨d, hd, h0eq⟩
          have hd_eq : evalDig w (ds 0) = d := by dsimp [evalDig]; rw [h0eq, List.length_drop]; omega
          have hwpos : 0 < w.length := by omega
          have hpos' : 1 ≤ evalCtr w D (fun k => ds k.succ) := Nat.pos_of_ne_zero hc
          nlinarith
        refine Fin.cases ?_ ?_ k
        · exact (evalDig_eq_zero_iff (hds 0)).mpr h0
        · intro k'; exact ih'.mpr h1 k'

private theorem moveLeft_spec {w : Word} (hn : 2 ≤ w.length) {D : Nat}
    {s : Bool} {ps : Fin D → Word} (hvs : ValidSigned w D s ps)
    (hlt : evalCtr w D ps + 1 < w.length ^ D) :
    ValidSigned w D (moveLeftSign w D s ps) (moveLeftDig w D s ps) ∧
    signedInt w D (moveLeftSign w D s ps) (moveLeftDig w D s ps) = signedInt w D s ps - 1 := by
  rcases hvs with ⟨hctr, hpos⟩
  have hzero := validCtr_eq_zero_iff hctr
  dsimp only [moveLeftSign, moveLeftDig, signedInt]
  cases s with
  | false =>
      have h0 : 0 < evalCtr w D ps := hpos rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      change ValidSigned w D false (incCtrDig w D ps) ∧
        -(evalCtr w D (incCtrDig w D ps) : Int) = -(evalCtr w D ps : Int) - 1
      have hinc : evalCtr w D (incCtrDig w D ps) = evalCtr w D ps + 1 :=
        evalCtr_incCtrDig w hn hctr hlt
      refine ⟨⟨validCtr_incCtrDig hn hctr, fun _ => by omega⟩, by omega⟩
  | true =>
      by_cases hz : ∀ k : Fin D, (ps k).length = w.length
      · have he0 : evalCtr w D ps = 0 := hzero.mp hz
        have hm1 : moveLeftSign w D true ps = false := by simp [moveLeftSign, hz]
        have hm2 : moveLeftDig w D true ps = incCtrDig w D ps := by funext k; simp [moveLeftDig, hz]
        change ValidSigned w D (moveLeftSign w D true ps) (moveLeftDig w D true ps) ∧
          signedInt w D (moveLeftSign w D true ps) (moveLeftDig w D true ps) = (evalCtr w D ps : Int) - 1
        rw [hm1, hm2]
        dsimp only [signedInt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hinc : evalCtr w D (incCtrDig w D ps) = evalCtr w D ps + 1 :=
          evalCtr_incCtrDig w hn hctr hlt
        exact ⟨⟨validCtr_incCtrDig hn hctr, fun _ => by omega⟩, by omega⟩
      · have hne0 : 0 < evalCtr w D ps := by
          have := mt hzero.mpr hz
          omega
        have hm1 : moveLeftSign w D true ps = true := by simp [moveLeftSign, hz]
        have hm2 : moveLeftDig w D true ps = decCtrDig w D ps := by funext k; simp [moveLeftDig, hz]
        change ValidSigned w D (moveLeftSign w D true ps) (moveLeftDig w D true ps) ∧
          signedInt w D (moveLeftSign w D true ps) (moveLeftDig w D true ps) = (evalCtr w D ps : Int) - 1
        rw [hm1, hm2]
        dsimp only [signedInt]
        simp only [↓reduceIte]
        have hdec : evalCtr w D (decCtrDig w D ps) = evalCtr w D ps - 1 :=
          evalCtr_decCtrDig w hn hctr hne0
        refine ⟨⟨validCtr_decCtrDig hn hctr, fun hf => by cases hf⟩, by omega⟩

private theorem moveRight_spec {w : Word} (hn : 2 ≤ w.length) {D : Nat}
    {s : Bool} {ps : Fin D → Word} (hvs : ValidSigned w D s ps)
    (hlt : evalCtr w D ps + 1 < w.length ^ D) :
    ValidSigned w D (moveRightSign w D s ps) (moveRightDig w D s ps) ∧
    signedInt w D (moveRightSign w D s ps) (moveRightDig w D s ps) = signedInt w D s ps + 1 := by
  rcases hvs with ⟨hctr, hpos⟩
  dsimp only [moveRightSign, moveRightDig, signedInt]
  cases s with
  | true =>
      simp only [↓reduceIte]
      change ValidSigned w D true (incCtrDig w D ps) ∧
        (evalCtr w D (incCtrDig w D ps) : Int) = (evalCtr w D ps : Int) + 1
      have hinc : evalCtr w D (incCtrDig w D ps) = evalCtr w D ps + 1 :=
        evalCtr_incCtrDig w hn hctr hlt
      exact ⟨⟨validCtr_incCtrDig hn hctr, fun hf => by cases hf⟩, by omega⟩
  | false =>
      have h0 : 0 < evalCtr w D ps := hpos rfl
      have hdecV := validCtr_decCtrDig hn hctr
      have hdecE := evalCtr_decCtrDig w hn hctr h0
      have hzero := validCtr_eq_zero_iff hdecV
      simp only [Bool.false_eq_true, ↓reduceIte]
      change ValidSigned w D (if ∀ k : Fin D, (decCtrDig w D ps k).length = w.length then true else false)
          (decCtrDig w D ps) ∧
        (if (if ∀ k : Fin D, (decCtrDig w D ps k).length = w.length then true else false) = true
          then (evalCtr w D (decCtrDig w D ps) : Int)
          else -(evalCtr w D (decCtrDig w D ps) : Int)) = -(evalCtr w D ps : Int) + 1
      by_cases hz : ∀ k : Fin D, (decCtrDig w D ps k).length = w.length
      · have he1 : evalCtr w D (decCtrDig w D ps) = 0 := hzero.mp hz
        rw [ite_true_eq hz]
        simp only [↓reduceIte, he1]
        exact ⟨⟨hdecV, fun hf => by cases hf⟩, by omega⟩
      · have hne : 0 < evalCtr w D (decCtrDig w D ps) := by
          have := mt hzero.mpr hz
          omega
        rw [ite_false_eq hz]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨hdecV, fun _ => hne⟩, by omega⟩

private abbrev stateTy (D : Nat) : List CFBaseTy := .word :: List.replicate D .word

private abbrev tapeTy (D : Nat) : List CFBaseTy := .word :: .bool :: List.replicate (D + D) .word

private abbrev simSig (Q D : Nat) : CFSig :=
  [([.word], .bool), ([.word, .word], .bool), ([.word], .word), ([.word, .word, .word], .word),
    (stateTy D, .bool), (tapeTy D, .bool), (tapeTy D, .bool)] ++
  List.replicate Q (stateTy D, .bool) ++ List.replicate D (stateTy D, .word)

private theorem simSig_length (Q D : Nat) : (simSig Q D).length = 7 + Q + D := by
  simp [simSig]; omega

private abbrev idxSameLen (Q D : Nat) : Fin (simSig Q D).length := ⟨1, by rw [simSig_length]; omega⟩
private abbrev idxLastNE (Q D : Nat) : Fin (simSig Q D).length := ⟨2, by rw [simSig_length]; omega⟩
private abbrev idxPrevSuf (Q D : Nat) : Fin (simSig Q D).length := ⟨3, by rw [simSig_length]; omega⟩
private abbrev idxPosSign (Q D : Nat) : Fin (simSig Q D).length := ⟨4, by rw [simSig_length]; omega⟩
private abbrev idxTape0 (Q D : Nat) : Fin (simSig Q D).length := ⟨5, by rw [simSig_length]; omega⟩
private abbrev idxTape1 (Q D : Nat) : Fin (simSig Q D).length := ⟨6, by rw [simSig_length]; omega⟩

private def idxStateBit (Q D : Nat) (j : Fin Q) : Fin (simSig Q D).length :=
  ⟨j.1 + 7, by rw [simSig_length]; omega⟩

private def idxPosDig (Q D : Nat) (k : Fin D) : Fin (simSig Q D).length :=
  ⟨Q + k.1 + 7, by rw [simSig_length]; omega⟩

private theorem simSig_stateBit (Q D : Nat) (j : Fin Q) :
    GetElem.getElem (simSig Q D) (idxStateBit Q D j).1 (idxStateBit Q D j).2 = (stateTy D, .bool) := by
  have h : GetElem.getElem (simSig Q D) (j.1 + 7) (by rw [simSig_length]; omega) =
      (stateTy D, .bool) := by
    simp only [simSig]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  exact h

private theorem simSig_posDig (Q D : Nat) (k : Fin D) :
    GetElem.getElem (simSig Q D) (idxPosDig Q D k).1 (idxPosDig Q D k).2 = (stateTy D, .word) := by
  have h : GetElem.getElem (simSig Q D) (Q + k.1 + 7) (by rw [simSig_length]; omega) =
      (stateTy D, .word) := by
    simp only [simSig]
    rw [List.getElem_append_right (by simp)]
    simp
  exact h

private def mkRepArgs {sig : CFSig} {Γ : List CFBaseTy} :
    (k : Nat) → (Fin k → CFExpr sig Γ .word) → CFArgs sig Γ (List.replicate k .word)
  | 0, _ => .nil
  | k + 1, ds => .cons (ds 0) (mkRepArgs k (fun i => ds i.succ))

private def envOfFn : (k : Nat) → (Fin k → Word) → CFEnv (List.replicate k .word)
  | 0, _ => .nil
  | k + 1, f => .cons (f 0) (envOfFn k (fun i => f i.succ))

private theorem rep_getElem_word (k i : Nat) (hi : i < (List.replicate k CFBaseTy.word).length) :
    GetElem.getElem (List.replicate k CFBaseTy.word) i hi = .word := by simp

private theorem envOfFn_get :
    ∀ (k : Nat) (f : Fin k → Word) (i : Fin k),
      cast (congrArg CFBaseTy.denote (rep_getElem_word k i.1 (by simp)))
        ((envOfFn k f).get ⟨i.1, by simp⟩) = f i
  | k + 1, f, i => by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro i'; exact envOfFn_get k (fun j => f j.succ) i'

private theorem evalCFArgs_mkRepArgs {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat) :
    ∀ (k : Nat) (ds : Fin k → CFExpr sig Γ .word) (vs : Fin k → Word),
      (∀ i : Fin k, evalCFExpr bodies fuel (ds i) ρ = some (vs i)) →
      evalCFArgs bodies (fuel + k + 1) (mkRepArgs k ds) ρ = some (envOfFn k vs)
  | 0, _, _, _ => by
      change evalCFArgs bodies ((fuel + 0) + 1) .nil ρ = some .nil
      rfl
  | k + 1, ds, vs, h => by
      have h0 := evalCFExpr_fuel_mono bodies fuel (fuel + k + 1) (by omega) (ds 0) ρ (vs 0) (h 0)
      have htl := evalCFArgs_mkRepArgs bodies ρ fuel k (fun i => ds i.succ) (fun i => vs i.succ)
        (fun i => h i.succ)
      have hadd : fuel + (k + 1) + 1 = (fuel + k + 1) + 1 := by omega
      rw [hadd]
      dsimp only [mkRepArgs, envOfFn]
      rw [evalCFArgs_cons, h0, htl]
      rfl

private def cfCall {sig : CFSig} {Γ Δ : List CFBaseTy} {τ : CFBaseTy}
    (f : Fin sig.length) (hΔ : Δ = sig[f].1) (hτ : sig[f].2 = τ)
    (args : CFArgs sig Γ Δ) : CFExpr sig Γ τ :=
  hτ ▸ CFExpr.call f (hΔ ▸ args)

private theorem evalCFExpr_cfCall {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    {Γ Δ : List CFBaseTy} {τ : CFBaseTy} (fuel : Nat) (f : Fin sig.length)
    (hΔ : Δ = sig[f].1) (hτ : sig[f].2 = τ) (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ)
    {argVals : CFEnv Δ} {v : sig[f].2.denote}
    (ha : evalCFArgs bodies fuel args ρ = some argVals)
    (hb : evalCFExpr bodies fuel (bodies f) (hΔ ▸ argVals) = some v) :
    evalCFExpr bodies (fuel + 1) (cfCall f hΔ hτ args) ρ = some (hτ ▸ v) := by
  cases hΔ; cases hτ
  dsimp only [cfCall]
  rw [evalCFExpr_call, ha]
  dsimp only [Option.bind_some]
  rw [hb]

private def cfSameLenExpr {Q D : Nat} {Γ : List CFBaseTy}
    (a b : CFExpr (simSig Q D) Γ .word) : CFExpr (simSig Q D) Γ .bool :=
  cfCall (idxSameLen Q D) rfl rfl (.cons a (.cons b .nil))

private def cfLastNEExpr {Q D : Nat} {Γ : List CFBaseTy}
    (a : CFExpr (simSig Q D) Γ .word) : CFExpr (simSig Q D) Γ .word :=
  cfCall (idxLastNE Q D) rfl rfl (.cons a .nil)

private def cfPrevSufExpr {Q D : Nat} {Γ : List CFBaseTy}
    (w cur target : CFExpr (simSig Q D) Γ .word) : CFExpr (simSig Q D) Γ .word :=
  cfCall (idxPrevSuf Q D) rfl rfl (.cons w (.cons cur (.cons target .nil)))

private def cfAnd {sig : CFSig} {Γ : List CFBaseTy} :
    List (CFExpr sig Γ .bool) → CFExpr sig Γ .bool
  | [] => .boolLit true
  | e :: es => .ite e (cfAnd es) (.boolLit false)

private theorem evalCFExpr_cfAnd {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat) :
    ∀ (es : List (CFExpr sig Γ .bool)) (bs : List Bool) (hlen : es.length = bs.length),
      (∀ i : Fin es.length, evalCFExpr bodies fuel es[i] ρ = some (bs[i.1]'(hlen ▸ i.2))) →
      evalCFExpr bodies (fuel + es.length + 1) (cfAnd es) ρ = some (bs.all id)
  | [], [], _, _ => rfl
  | e :: es, b :: bs, hlen, he => by
      have hlen' : es.length = bs.length := by simp at hlen; omega
      have ih := evalCFExpr_cfAnd bodies ρ fuel es bs hlen' (fun i =>
        he ⟨i.1 + 1, by simp⟩)
      have he0 := evalCFExpr_fuel_mono bodies fuel (fuel + es.length + 1) (by omega) e ρ b
        (he ⟨0, Nat.zero_lt_succ _⟩)
      dsimp only [cfAnd]
      have hadd : fuel + (e :: es).length + 1 = (fuel + es.length + 1) + 1 := by simp; omega
      rw [hadd, evalCFExpr_ite, he0]
      cases b with
      | false => simp [evalCFExpr_boolLit]
      | true => simp [List.all_cons, ih]

private def cfEqBool {sig : CFSig} {Γ : List CFBaseTy}
    (a b : CFExpr sig Γ .bool) : CFExpr sig Γ .bool :=
  .ite a b (.ite b (.boolLit false) (.boolLit true))

private theorem evalCFExpr_cfEqBool {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (a b : CFExpr sig Γ .bool) (va vb : Bool)
    (ha : evalCFExpr bodies fuel a ρ = some va)
    (hb : evalCFExpr bodies fuel b ρ = some vb) :
    evalCFExpr bodies (fuel + 3) (cfEqBool a b) ρ = some (va == vb) := by
  have ha' := evalCFExpr_fuel_mono bodies fuel (fuel + 2) (by omega) a ρ va ha
  have hb2 := evalCFExpr_fuel_mono bodies fuel (fuel + 2) (by omega) b ρ vb hb
  have hb1 := evalCFExpr_fuel_mono bodies fuel (fuel + 1) (by omega) b ρ vb hb
  dsimp only [cfEqBool]
  rw [evalCFExpr_ite, ha']
  dsimp only [Option.bind_some]
  cases va with
  | true =>
      simp only [↓reduceIte, hb2]
      cases vb <;> rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalCFExpr_ite, hb1]
      cases vb <;> rfl

private def cfSelectNat {sig : CFSig} {Γ : List CFBaseTy} {τ : CFBaseTy} :
    (Q : Nat) → (Fin Q → CFExpr sig Γ .bool) → (Nat → CFExpr sig Γ τ) → Nat → Nat → CFExpr sig Γ τ
  | 0, _, f, off, _ => f off
  | Q + 1, bits, f, off, mult =>
      .ite (bits 0)
        (cfSelectNat Q (fun j => bits j.succ) f (off + mult) (2 * mult))
        (cfSelectNat Q (fun j => bits j.succ) f off (2 * mult))

private def bitsToNat : {Q : Nat} → (Fin Q → Bool) → Nat
  | 0, _ => 0
  | _Q + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat (fun j => b j.succ)

private theorem bitsToNat_natToBits (q : Nat) :
    ∀ Q : Nat, q < 2 ^ Q → bitsToNat (fun j : Fin Q => Nat.testBit q j.1) = q
  | 0, hlt => by simp at hlt; simp [bitsToNat, hlt]
  | Q + 1, hlt => by
      have ih := bitsToNat_natToBits (q / 2) Q (by rw [Nat.pow_succ] at hlt; omega)
      have hsucc : (fun j : Fin Q => Nat.testBit q j.succ.1) =
          (fun j : Fin Q => Nat.testBit (q / 2) j.1) := by
        funext j; simp [Nat.testBit_succ]
      dsimp only [bitsToNat]
      rw [hsucc, ih]
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases h : decide (q % 2 = 1) with
      | false =>
          have hmod : q % 2 = 0 := by
            have := Bool.eq_false_iff.mp h; simp at this; omega
          simp; omega
      | true =>
          have hmod : q % 2 = 1 := by simpa using h
          simp; omega

private theorem evalCFExpr_cfSelectNat {sig : CFSig} {Γ : List CFBaseTy} {τ : CFBaseTy}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (ρ : CFEnv Γ) (fuel : Nat) :
    ∀ (Q : Nat) (bits : Fin Q → CFExpr sig Γ .bool) (bs : Fin Q → Bool)
      (f : Nat → CFExpr sig Γ τ) (off mult : Nat) (v : τ.denote),
      (∀ j : Fin Q, evalCFExpr bodies fuel (bits j) ρ = some (bs j)) →
      evalCFExpr bodies fuel (f (off + mult * bitsToNat bs)) ρ = some v →
      evalCFExpr bodies (fuel + Q) (cfSelectNat Q bits f off mult) ρ = some v
  | 0, _, _, f, off, _, v, _, hf => by simpa [cfSelectNat, bitsToNat] using hf
  | Q + 1, bits, bs, f, off, mult, v, hb, hf => by
      have ih := evalCFExpr_cfSelectNat bodies ρ fuel Q (fun j => bits j.succ)
        (fun j => bs j.succ) f
      have hb0 := evalCFExpr_fuel_mono bodies fuel (fuel + Q) (by omega) (bits 0) ρ (bs 0) (hb 0)
      dsimp only [cfSelectNat]
      have hadd : fuel + (Q + 1) = (fuel + Q) + 1 := Nat.add_assoc fuel Q 1
      rw [hadd, evalCFExpr_ite, hb0]
      cases h0 : bs 0 with
      | false =>
          have hidx : off + 2 * mult * bitsToNat (fun j => bs j.succ) =
              off + mult * bitsToNat bs := by
            dsimp only [bitsToNat]; rw [h0]; simp; ring
          exact ih off (2 * mult) v (fun j => hb j.succ) (by rw [hidx]; exact hf)
      | true =>
          have hidx : off + mult + 2 * mult * bitsToNat (fun j => bs j.succ) =
              off + mult * bitsToNat bs := by
            dsimp only [bitsToNat]; rw [h0]; simp; ring
          exact ih (off + mult) (2 * mult) v (fun j => hb j.succ) (by rw [hidx]; exact hf)

private def cfSelectSym {sig : CFSig} {Γ : List CFBaseTy} {τ : CFBaseTy}
    (sym0 sym1 : CFExpr sig Γ .bool) (f : BinaryMachine.Symbol → CFExpr sig Γ τ) :
    CFExpr sig Γ τ :=
  .ite sym0 (.ite sym1 (f (some true)) (f (some false))) (f none)

private theorem evalCFExpr_cfSelectSym {sig : CFSig} {Γ : List CFBaseTy} {τ : CFBaseTy}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (ρ : CFEnv Γ) (fuel : Nat)
    (sym0 sym1 : CFExpr sig Γ .bool) (a : BinaryMachine.Symbol)
    (f : BinaryMachine.Symbol → CFExpr sig Γ τ) (v : τ.denote)
    (h0 : evalCFExpr bodies fuel sym0 ρ = some a.isSome)
    (h1 : evalCFExpr bodies fuel sym1 ρ = some (a == some true))
    (hf : evalCFExpr bodies fuel (f a) ρ = some v) :
    evalCFExpr bodies (fuel + 2) (cfSelectSym sym0 sym1 f) ρ = some v := by
  have h0' := evalCFExpr_fuel_mono bodies fuel (fuel + 1) (by omega) sym0 ρ a.isSome h0
  have h1' := evalCFExpr_fuel_mono bodies fuel fuel le_rfl sym1 ρ (a == some true) h1
  dsimp only [cfSelectSym]
  rw [evalCFExpr_ite, h0']
  cases a with
  | none =>
      simp only [Option.isSome_none, Option.bind_some]
      exact evalCFExpr_fuel_mono bodies fuel (fuel + 1) (by omega) (f none) ρ v hf
  | some b =>
      simp only [Option.isSome_some, Option.bind_some]
      rw [evalCFExpr_ite, h1']
      cases b <;> simpa using hf

private def cfIsZeroCtr {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word) (ds : Fin D → CFExpr (simSig Q D) Γ .word) :
    CFExpr (simSig Q D) Γ .bool :=
  cfAnd ((List.finRange D).map fun k => cfSameLenExpr wExpr (ds k))

private def cfIsZeroPrefix {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word) (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (k : Nat) (hk : k ≤ D) : CFExpr (simSig Q D) Γ .bool :=
  cfAnd ((List.finRange k).map fun j => cfSameLenExpr wExpr (ds ⟨j.1, lt_of_lt_of_le j.2 hk⟩))

private def cfIsMaxPrefix {Q D : Nat} {Γ : List CFBaseTy}
    (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (k : Nat) (hk : k ≤ D) : CFExpr (simSig Q D) Γ .bool :=
  cfAnd ((List.finRange k).map fun j => .isNil (.tl (ds ⟨j.1, lt_of_lt_of_le j.2 hk⟩)))

private def cfDecDig {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word) (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (k : Fin D) : CFExpr (simSig Q D) Γ .word :=
  .ite (cfIsZeroPrefix wExpr ds k.1 (Nat.le_of_lt k.2))
    (.ite (cfSameLenExpr wExpr (ds k)) (cfLastNEExpr wExpr) (cfPrevSufExpr wExpr wExpr (ds k)))
    (ds k)

private def cfIncDig {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word) (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (k : Fin D) : CFExpr (simSig Q D) Γ .word :=
  .ite (cfIsMaxPrefix ds k.1 (Nat.le_of_lt k.2))
    (.ite (.isNil (.tl (ds k))) wExpr (.tl (ds k)))
    (ds k)

private def cfEqCtr {Q D : Nat} {Γ : List CFBaseTy}
    (ds₁ ds₂ : Fin D → CFExpr (simSig Q D) Γ .word) : CFExpr (simSig Q D) Γ .bool :=
  cfAnd ((List.finRange D).map fun k => cfSameLenExpr (ds₁ k) (ds₂ k))

private def cfEqPos {Q D : Nat} {Γ : List CFBaseTy}
    (s₁ : CFExpr (simSig Q D) Γ .bool) (ds₁ : Fin D → CFExpr (simSig Q D) Γ .word)
    (s₂ : CFExpr (simSig Q D) Γ .bool) (ds₂ : Fin D → CFExpr (simSig Q D) Γ .word) :
    CFExpr (simSig Q D) Γ .bool :=
  .ite (cfEqBool s₁ s₂) (cfEqCtr ds₁ ds₂) (.boolLit false)

private def cfMoveLeftSign {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word)
    (s : CFExpr (simSig Q D) Γ .bool) (ds : Fin D → CFExpr (simSig Q D) Γ .word) :
    CFExpr (simSig Q D) Γ .bool :=
  .ite s (.ite (cfIsZeroCtr wExpr ds) (.boolLit false) (.boolLit true)) (.boolLit false)

private def cfMoveLeftDig {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word)
    (s : CFExpr (simSig Q D) Γ .bool) (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (k : Fin D) : CFExpr (simSig Q D) Γ .word :=
  .ite s (.ite (cfIsZeroCtr wExpr ds) (cfIncDig wExpr ds k) (cfDecDig wExpr ds k))
    (cfIncDig wExpr ds k)

private def cfMoveRightSign {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word)
    (s : CFExpr (simSig Q D) Γ .bool) (ds : Fin D → CFExpr (simSig Q D) Γ .word) :
    CFExpr (simSig Q D) Γ .bool :=
  .ite s (.boolLit true) (.ite (cfIsZeroCtr wExpr (fun k => cfDecDig wExpr ds k)) (.boolLit true) (.boolLit false))

private def cfMoveRightDig {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word)
    (s : CFExpr (simSig Q D) Γ .bool) (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (k : Fin D) : CFExpr (simSig Q D) Γ .word :=
  .ite s (cfIncDig wExpr ds k) (cfDecDig wExpr ds k)

private def mkStateArgs {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word) (ts : Fin D → CFExpr (simSig Q D) Γ .word) :
    CFArgs (simSig Q D) Γ (stateTy D) :=
  .cons wExpr (mkRepArgs D ts)

private def mkTapeArgs {Q D : Nat} {Γ : List CFBaseTy}
    (wExpr : CFExpr (simSig Q D) Γ .word) (sExpr : CFExpr (simSig Q D) Γ .bool)
    (ts ps : Fin D → CFExpr (simSig Q D) Γ .word) :
    CFArgs (simSig Q D) Γ (tapeTy D) :=
  .cons wExpr (.cons sExpr (mkRepArgs (D + D) fun i =>
    if h : i.1 < D then ts ⟨i.1, h⟩ else ps ⟨i.1 - D, by omega⟩))

private theorem cfEnv_get_cast_eq {τ : CFBaseTy} (h₁ h₂ : τ = .word) (v : τ.denote) :
    (h₁ ▸ v) = cast (congrArg CFBaseTy.denote h₂) v := by
  subst h₁; rfl

private theorem stateTy_getElem_word (D k : Nat) (hk : k < D) :
    GetElem.getElem (stateTy D) (k + 1) (by simp [stateTy]; omega) = .word := by
  simp [stateTy]

private theorem tapeTy_getElem_word (D x : Nat) (hx : 2 ≤ x) (hx2 : x < 2 + D + D) :
    GetElem.getElem (tapeTy D) x (by simp [tapeTy]; omega) = .word := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx
  simp [tapeTy, Nat.add_comm 2]

private def cfStateW {Q D : Nat} : CFExpr (simSig Q D) (stateTy D) .word :=
  .var ⟨0, by simp [stateTy]⟩

private def cfStateD {Q D : Nat} (k : Fin D) : CFExpr (simSig Q D) (stateTy D) .word :=
  stateTy_getElem_word D k.1 k.2 ▸ CFExpr.var ⟨k.1 + 1, by simp [stateTy]⟩

private def cfTapeW {Q D : Nat} : CFExpr (simSig Q D) (tapeTy D) .word :=
  .var ⟨0, by simp [tapeTy]⟩

private def cfTapeS {Q D : Nat} : CFExpr (simSig Q D) (tapeTy D) .bool :=
  .var ⟨1, by simp [tapeTy]⟩

private def cfTapeT {Q D : Nat} (k : Fin D) : CFExpr (simSig Q D) (tapeTy D) .word :=
  tapeTy_getElem_word D (k.1 + 2) (by omega) (by omega) ▸ CFExpr.var ⟨k.1 + 2, by simp [tapeTy]; omega⟩

private def cfTapeP {Q D : Nat} (k : Fin D) : CFExpr (simSig Q D) (tapeTy D) .word :=
  tapeTy_getElem_word D (D + k.1 + 2) (by omega) (by omega) ▸
    CFExpr.var ⟨D + k.1 + 2, by simp [tapeTy]⟩

private def cfCallStateBit {Q D : Nat} {Γ : List CFBaseTy} (j : Fin Q)
    (args : CFArgs (simSig Q D) Γ (stateTy D)) : CFExpr (simSig Q D) Γ .bool :=
  cfCall (idxStateBit Q D j) (congrArg Prod.fst (simSig_stateBit Q D j)).symm
    (congrArg Prod.snd (simSig_stateBit Q D j)) args

private def cfCallPosDig {Q D : Nat} {Γ : List CFBaseTy} (k : Fin D)
    (args : CFArgs (simSig Q D) Γ (stateTy D)) : CFExpr (simSig Q D) Γ .word :=
  cfCall (idxPosDig Q D k) (congrArg Prod.fst (simSig_posDig Q D k)).symm
    (congrArg Prod.snd (simSig_posDig Q D k)) args

private def absAction? (p : BinaryMachine.Program) (q : Nat) (a : BinaryMachine.Symbol) :
    Option (Nat × Nat) :=
  (BinaryMachine.lookup p q a).bind fun ins =>
    if ins.1 < p.length ∧ 1 ≤ ins.2 ∧ ins.2 ≤ 5 then some ins else none

private def sameLenBody (Q D : Nat) : CFExpr (simSig Q D) [.word, .word] .bool :=
  .ite (.isNil (.var ⟨0, by simp⟩)) (.isNil (.var ⟨1, by simp⟩))
    (.ite (.isNil (.var ⟨1, by simp⟩)) (.boolLit false)
      (cfSameLenExpr (.tl (.var ⟨0, by simp⟩)) (.tl (.var ⟨1, by simp⟩))))

private def lastNEBody (Q D : Nat) : CFExpr (simSig Q D) [.word] .word :=
  .ite (.isNil (.tl (.var ⟨0, by simp⟩))) (.var ⟨0, by simp⟩)
    (cfLastNEExpr (.tl (.var ⟨0, by simp⟩)))

private def prevSufBody (Q D : Nat) : CFExpr (simSig Q D) [.word, .word, .word] .word :=
  .ite (cfSameLenExpr (.tl (.var ⟨1, by simp⟩)) (.var ⟨2, by simp⟩)) (.var ⟨1, by simp⟩)
    (.ite (.isNil (.var ⟨1, by simp⟩)) (.var ⟨0, by simp⟩)
      (cfPrevSufExpr (.var ⟨0, by simp⟩) (.tl (.var ⟨1, by simp⟩)) (.var ⟨2, by simp⟩)))

private def stateBitBody (p : BinaryMachine.Program) (Q D : Nat) (j : Fin Q) :
    CFExpr (simSig Q D) (stateTy D) .bool :=
  let w : CFExpr (simSig Q D) (stateTy D) .word := cfStateW
  let ts : Fin D → CFExpr (simSig Q D) (stateTy D) .word := cfStateD
  let t' : Fin D → CFExpr (simSig Q D) (stateTy D) .word := fun k => cfDecDig w ts k
  let qBits : Fin Q → CFExpr (simSig Q D) (stateTy D) .bool := fun j' =>
    cfCallStateBit j' (mkStateArgs w t')
  let posS : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxPosSign Q D) rfl rfl (mkStateArgs w t')
  let posDs : Fin D → CFExpr (simSig Q D) (stateTy D) .word := fun k =>
    cfCallPosDig k (mkStateArgs w t')
  let sym0 : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxTape0 Q D) rfl rfl (mkTapeArgs w posS t' posDs)
  let sym1 : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxTape1 Q D) rfl rfl (mkTapeArgs w posS t' posDs)
  .ite (cfIsZeroCtr w ts) (.boolLit false)
    (cfSelectNat Q qBits (fun q => cfSelectSym sym0 sym1 (fun a =>
      match absAction? p q a with
      | some (q', _) => .boolLit (Nat.testBit q' j.1)
      | none => qBits j)) 0 1)

private def posSignBody (p : BinaryMachine.Program) (Q D : Nat) :
    CFExpr (simSig Q D) (stateTy D) .bool :=
  let w : CFExpr (simSig Q D) (stateTy D) .word := cfStateW
  let ts : Fin D → CFExpr (simSig Q D) (stateTy D) .word := cfStateD
  let t' : Fin D → CFExpr (simSig Q D) (stateTy D) .word := fun k => cfDecDig w ts k
  let qBits : Fin Q → CFExpr (simSig Q D) (stateTy D) .bool := fun j' =>
    cfCallStateBit j' (mkStateArgs w t')
  let posS : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxPosSign Q D) rfl rfl (mkStateArgs w t')
  let posDs : Fin D → CFExpr (simSig Q D) (stateTy D) .word := fun k =>
    cfCallPosDig k (mkStateArgs w t')
  let sym0 : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxTape0 Q D) rfl rfl (mkTapeArgs w posS t' posDs)
  let sym1 : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxTape1 Q D) rfl rfl (mkTapeArgs w posS t' posDs)
  .ite (cfIsZeroCtr w ts) (.boolLit true)
    (cfSelectNat Q qBits (fun q => cfSelectSym sym0 sym1 (fun a =>
      match absAction? p q a with
      | some (_, 1) => cfMoveLeftSign w posS posDs
      | some (_, 2) => cfMoveRightSign w posS posDs
      | _ => posS)) 0 1)

private def posDigBody (p : BinaryMachine.Program) (Q D : Nat) (k : Fin D) :
    CFExpr (simSig Q D) (stateTy D) .word :=
  let w : CFExpr (simSig Q D) (stateTy D) .word := cfStateW
  let ts : Fin D → CFExpr (simSig Q D) (stateTy D) .word := cfStateD
  let t' : Fin D → CFExpr (simSig Q D) (stateTy D) .word := fun k' => cfDecDig w ts k'
  let qBits : Fin Q → CFExpr (simSig Q D) (stateTy D) .bool := fun j' =>
    cfCallStateBit j' (mkStateArgs w t')
  let posS : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxPosSign Q D) rfl rfl (mkStateArgs w t')
  let posDs : Fin D → CFExpr (simSig Q D) (stateTy D) .word := fun k' =>
    cfCallPosDig k' (mkStateArgs w t')
  let sym0 : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxTape0 Q D) rfl rfl (mkTapeArgs w posS t' posDs)
  let sym1 : CFExpr (simSig Q D) (stateTy D) .bool :=
    cfCall (idxTape1 Q D) rfl rfl (mkTapeArgs w posS t' posDs)
  .ite (cfIsZeroCtr w ts) w
    (cfSelectNat Q qBits (fun q => cfSelectSym sym0 sym1 (fun a =>
      match absAction? p q a with
      | some (_, 1) => cfMoveLeftDig w posS posDs k
      | some (_, 2) => cfMoveRightDig w posS posDs k
      | _ => posDs k)) 0 1)

private def tapeBitBody (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D) (b : Bool) :
    CFExpr (simSig Q D) (tapeTy D) .bool :=
  let w : CFExpr (simSig Q D) (tapeTy D) .word := cfTapeW
  let s₀ : CFExpr (simSig Q D) (tapeTy D) .bool := cfTapeS
  let ts : Fin D → CFExpr (simSig Q D) (tapeTy D) .word := cfTapeT
  let ps₀ : Fin D → CFExpr (simSig Q D) (tapeTy D) .word := cfTapeP
  let hiZero : CFExpr (simSig Q D) (tapeTy D) .bool :=
    cfAnd ((List.finRange (D - 1)).map fun j =>
      cfSameLenExpr w (ps₀ ⟨j.1 + 1, by omega⟩))
  let initCase : CFExpr (simSig Q D) (tapeTy D) .bool :=
    .ite s₀ (.ite hiZero (if b then .hd (ps₀ ⟨0, by omega⟩) else .boolLit true) (.boolLit false))
      (.boolLit false)
  let t' : Fin D → CFExpr (simSig Q D) (tapeTy D) .word := fun k => cfDecDig w ts k
  let qBits : Fin Q → CFExpr (simSig Q D) (tapeTy D) .bool := fun j' =>
    cfCallStateBit j' (mkStateArgs w t')
  let posS : CFExpr (simSig Q D) (tapeTy D) .bool :=
    cfCall (idxPosSign Q D) rfl rfl (mkStateArgs w t')
  let posDs : Fin D → CFExpr (simSig Q D) (tapeTy D) .word := fun k =>
    cfCallPosDig k (mkStateArgs w t')
  let sym0 : CFExpr (simSig Q D) (tapeTy D) .bool :=
    cfCall (idxTape0 Q D) rfl rfl (mkTapeArgs w posS t' posDs)
  let sym1 : CFExpr (simSig Q D) (tapeTy D) .bool :=
    cfCall (idxTape1 Q D) rfl rfl (mkTapeArgs w posS t' posDs)
  let oldTape : CFExpr (simSig Q D) (tapeTy D) .bool :=
    cfCall (if b then idxTape1 Q D else idxTape0 Q D)
      (by cases b <;> rfl) (by cases b <;> rfl) (mkTapeArgs w s₀ t' ps₀)
  .ite (cfIsZeroCtr w ts) initCase
    (cfSelectNat Q qBits (fun q => cfSelectSym sym0 sym1 (fun a =>
      match absAction? p q a with
      | some (_, 3) => .ite (cfEqPos s₀ ps₀ posS posDs) (.boolLit false) oldTape
      | some (_, 4) => .ite (cfEqPos s₀ ps₀ posS posDs) (.boolLit (!b)) oldTape
      | some (_, 5) => .ite (cfEqPos s₀ ps₀ posS posDs) (.boolLit true) oldTape
      | _ => oldTape)) 0 1)

private def entryMainBody (p : BinaryMachine.Program) (Q D : Nat) (L : Word → Bool) :
    CFExpr (simSig Q D) [.word] .bool :=
  let w : CFExpr (simSig Q D) [.word] .word := .var ⟨0, by simp⟩
  let maxTs : Fin D → CFExpr (simSig Q D) [.word] .word := fun _ => cfLastNEExpr w
  let qBits : Fin Q → CFExpr (simSig Q D) [.word] .bool := fun j' =>
    cfCallStateBit j' (mkStateArgs w maxTs)
  let posS : CFExpr (simSig Q D) [.word] .bool :=
    cfCall (idxPosSign Q D) rfl rfl (mkStateArgs w maxTs)
  let posDs : Fin D → CFExpr (simSig Q D) [.word] .word := fun k =>
    cfCallPosDig k (mkStateArgs w maxTs)
  let sym0 : CFExpr (simSig Q D) [.word] .bool :=
    cfCall (idxTape0 Q D) rfl rfl (mkTapeArgs w posS maxTs posDs)
  let sym1 : CFExpr (simSig Q D) [.word] .bool :=
    cfCall (idxTape1 Q D) rfl rfl (mkTapeArgs w posS maxTs posDs)
  smallOrMainExpr L
    (cfSelectNat Q qBits (fun q => cfSelectSym sym0 sym1 (fun a =>
      match BinaryMachine.lookup p q a with
      | some ins =>
          if ins.2 = 0 then
            match a with
            | some b' => .boolLit b'
            | none => .boolLit false
          else .boolLit false
      | none => .boolLit false)) 0 1)

private def simBody (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D) (L : Word → Bool) :
    (f : Fin (simSig Q D).length) →
      CFExpr (simSig Q D)
        (GetElem.getElem (simSig Q D) f.1 f.2).1
        (GetElem.getElem (simSig Q D) f.1 f.2).2
  | ⟨0, _⟩ => entryMainBody p Q D L
  | ⟨1, _⟩ => sameLenBody Q D
  | ⟨2, _⟩ => lastNEBody Q D
  | ⟨3, _⟩ => prevSufBody Q D
  | ⟨4, _⟩ => posSignBody p Q D
  | ⟨5, _⟩ => tapeBitBody p Q D hD false
  | ⟨6, _⟩ => tapeBitBody p Q D hD true
  | ⟨n + 7, hn⟩ =>
      if hq : n < Q then
        have hsig : (stateTy D, CFBaseTy.bool) =
            GetElem.getElem (simSig Q D) (n + 7) hn := by
          have hidx : (idxStateBit Q D ⟨n, hq⟩).1 = n + 7 := by dsimp [idxStateBit]
          simpa [hidx] using (simSig_stateBit Q D ⟨n, hq⟩).symm
        (congrArg Prod.fst hsig) ▸ (congrArg Prod.snd hsig) ▸
          stateBitBody p Q D ⟨n, hq⟩
      else
        have hd : n - Q < D := by rw [simSig_length] at hn; omega
        have hsig : (stateTy D, CFBaseTy.word) =
            GetElem.getElem (simSig Q D) (n + 7) hn := by
          have hidx : (idxPosDig Q D ⟨n - Q, hd⟩).1 = n + 7 := by dsimp [idxPosDig]; omega
          simpa [hidx] using (simSig_posDig Q D ⟨n - Q, hd⟩).symm
        (congrArg Prod.fst hsig) ▸ (congrArg Prod.snd hsig) ▸
          posDigBody p Q D ⟨n - Q, hd⟩

private def simProg (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D) (L : Word → Bool) :
    CFProg where
  extraSig := (simSig Q D).tail
  entryBody := (simBody p Q D hD L) ⟨0, by rw [simSig_length]; omega⟩
  helperBodies f :=
    have h1 : f.1 + 1 < (simSig Q D).length := by
      have hf := Nat.lt_of_lt_of_eq f.2 List.length_tail
      omega
    (simBody p Q D hD L) ⟨f.1 + 1, h1⟩

private theorem evalCFExpr_congr_sig_bodies {sig₁ sig₂ : CFSig} (hsig : sig₁ = sig₂)
    (b₁ : (f : Fin sig₁.length) → CFExpr sig₁ sig₁[f].1 sig₁[f].2)
    (b₂ : (f : Fin sig₂.length) → CFExpr sig₂ sig₂[f].1 sig₂[f].2)
    (hb : ∀ (f₁ : Fin sig₁.length) (f₂ : Fin sig₂.length), f₁.1 = f₂.1 → HEq (b₁ f₁) (b₂ f₂)) :
    ∀ fuel {Γ τ} (e₁ : CFExpr sig₁ Γ τ) (e₂ : CFExpr sig₂ Γ τ), HEq e₁ e₂ →
      ∀ (ρ : CFEnv Γ), evalCFExpr b₁ fuel e₁ ρ = evalCFExpr b₂ fuel e₂ ρ := by
  subst hsig
  have hbeq : b₁ = b₂ := funext fun f => eq_of_heq (hb f f rfl)
  subst hbeq
  intro _ _ _ _ _ he _
  cases eq_of_heq he
  rfl

private theorem evalCFExpr_simProg_entry (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) (fuel : Nat) (w : Word) :
    evalCFExpr (simProg p Q D hD L).body fuel (simProg p Q D hD L).entryBody (.cons w .nil) =
      evalCFExpr (simBody p Q D hD L) fuel (entryMainBody p Q D L) (.cons w .nil) := by
  have hsig : (simProg p Q D hD L).sig = simSig Q D := rfl
  refine evalCFExpr_congr_sig_bodies hsig (simProg p Q D hD L).body (simBody p Q D hD L)
    (fun f₁ f₂ hfeq => ?_) fuel (simProg p Q D hD L).entryBody (entryMainBody p Q D L)
    (HEq.rfl) (.cons w .nil)
  rcases f₁ with ⟨i, hi1⟩
  rcases f₂ with ⟨j, hj2⟩
  dsimp only at hfeq
  subst hfeq
  cases i <;> exact HEq.rfl

private theorem evalCFExpr_cast_sig {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    {Γ₁ Γ₂ : List CFBaseTy} {τ₁ τ₂ : CFBaseTy}
    (h1 : Γ₁ = Γ₂) (h2 : τ₁ = τ₂) (e : CFExpr sig Γ₁ τ₁) (ρ : CFEnv Γ₂) (fuel : Nat)
    (v : τ₁.denote) (he : evalCFExpr bodies fuel e (h1.symm ▸ ρ) = some v) :
    evalCFExpr bodies fuel (h1 ▸ h2 ▸ e) ρ = some (h2 ▸ v) := by
  subst h1; subst h2; exact he

private theorem eq_ndrec_symm_cancel {α : Type*} {a b : α} (P : α → Type*) (h : a = b) (x : P b) :
    (h ▸ (h.symm ▸ x)) = x := by
  subst h; rfl

private theorem fin_exists_fuel {α : Type*} (P : Nat → α → Prop)
    (hmono : ∀ f₁ f₂ x, f₁ ≤ f₂ → P f₁ x → P f₂ x) :
    ∀ (k : Nat) (g : Fin k → α), (∀ i : Fin k, ∃ f, P f (g i)) → ∃ F, ∀ i : Fin k, P F (g i)
  | 0, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | k + 1, g, h => by
      rcases h 0 with ⟨f0, hf0⟩
      rcases fin_exists_fuel P hmono k (fun i => g i.succ) (fun i => h i.succ) with ⟨f1, hf1⟩
      refine ⟨max f0 f1, fun i => Fin.cases (hmono f0 _ _ (le_max_left _ _) hf0)
        (fun i' => hmono f1 _ _ (le_max_right _ _) (hf1 i')) i⟩

private theorem evalCFExpr_call_stateBit (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (wExpr : CFExpr (simSig Q D) Γ .word) (tsExpr : Fin D → CFExpr (simSig Q D) Γ .word)
    (w : Word) (ts : Fin D → Word) (j : Fin Q) (v : Bool)
    (hw : evalCFExpr (simBody p Q D hD L) fuel wExpr ρ = some w)
    (hts : ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel (tsExpr k) ρ = some (ts k))
    (hb : evalCFExpr (simBody p Q D hD L) fuel (stateBitBody p Q D j)
      (.cons w (envOfFn D ts)) = some v) :
    evalCFExpr (simBody p Q D hD L) (fuel + D + 3)
      (cfCallStateBit j (mkStateArgs wExpr tsExpr)) ρ = some v := by
  have ha : evalCFArgs (simBody p Q D hD L) (fuel + D + 2)
      (mkStateArgs wExpr tsExpr) ρ = some (.cons w (envOfFn D ts)) := by
    have hw' := evalCFExpr_fuel_mono _ fuel (fuel + D + 1) (by omega) wExpr ρ w hw
    have hts' := evalCFArgs_mkRepArgs (simBody p Q D hD L) ρ fuel D tsExpr ts hts
    dsimp only [mkStateArgs]
    rw [evalCFArgs_cons, hw', hts']
    rfl
  have h1 : stateTy D = (GetElem.getElem (simSig Q D) (idxStateBit Q D j).1 (idxStateBit Q D j).2).1 :=
    (congrArg Prod.fst (simSig_stateBit Q D j)).symm
  have h2 : (GetElem.getElem (simSig Q D) (idxStateBit Q D j).1 (idxStateBit Q D j).2).2 = CFBaseTy.bool :=
    congrArg Prod.snd (simSig_stateBit Q D j)
  have hb' : evalCFExpr (simBody p Q D hD L) (fuel + D + 2)
      ((simBody p Q D hD L) (idxStateBit Q D j))
      (h1 ▸ (.cons w (envOfFn D ts))) = some (h2.symm ▸ v) := by
    have hbm := evalCFExpr_fuel_mono (simBody p Q D hD L) fuel (fuel + D + 2) (by omega)
      (stateBitBody p Q D j) (.cons w (envOfFn D ts)) v hb
    dsimp only [simBody, idxStateBit]
    have hlt : j.1 < Q := j.2
    simp only [hlt, ↓reduceDIte]
    have hcast : ∀ {Δ₁ Δ₂ τ₁ τ₂} (e1 : Δ₁ = Δ₂) (e2 : τ₁ = τ₂)
        (e : CFExpr (simSig Q D) Δ₁ τ₁) (η : CFEnv Δ₁) (res : τ₁.denote),
        evalCFExpr (simBody p Q D hD L) (fuel + D + 2) e η = some res →
        evalCFExpr (simBody p Q D hD L) (fuel + D + 2) (e1 ▸ e2 ▸ e) (e1 ▸ η) =
          some (e2 ▸ res) := by
      intro _ _ _ _ e1 e2 _ _ _ he; subst e1; subst e2; exact he
    exact hcast h1 h2.symm (stateBitBody p Q D j) (.cons w (envOfFn D ts)) v hbm
  have hev := evalCFExpr_cfCall (simBody p Q D hD L) (fuel + D + 2) (idxStateBit Q D j)
    h1 h2 (mkStateArgs wExpr tsExpr) ρ ha hb'
  rwa [eq_ndrec_symm_cancel CFBaseTy.denote h2 v] at hev

private theorem evalCFExpr_call_posDig (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (wExpr : CFExpr (simSig Q D) Γ .word) (tsExpr : Fin D → CFExpr (simSig Q D) Γ .word)
    (w : Word) (ts : Fin D → Word) (k : Fin D) (v : Word)
    (hw : evalCFExpr (simBody p Q D hD L) fuel wExpr ρ = some w)
    (hts : ∀ i : Fin D, evalCFExpr (simBody p Q D hD L) fuel (tsExpr i) ρ = some (ts i))
    (hb : evalCFExpr (simBody p Q D hD L) fuel (posDigBody p Q D k)
      (.cons w (envOfFn D ts)) = some v) :
    evalCFExpr (simBody p Q D hD L) (fuel + D + 3)
      (cfCallPosDig k (mkStateArgs wExpr tsExpr)) ρ = some v := by
  have ha : evalCFArgs (simBody p Q D hD L) (fuel + D + 2)
      (mkStateArgs wExpr tsExpr) ρ = some (.cons w (envOfFn D ts)) := by
    have hw' := evalCFExpr_fuel_mono _ fuel (fuel + D + 1) (by omega) wExpr ρ w hw
    have hts' := evalCFArgs_mkRepArgs (simBody p Q D hD L) ρ fuel D tsExpr ts hts
    dsimp only [mkStateArgs]
    rw [evalCFArgs_cons, hw', hts']
    rfl
  have h1 : stateTy D = (GetElem.getElem (simSig Q D) (idxPosDig Q D k).1 (idxPosDig Q D k).2).1 :=
    (congrArg Prod.fst (simSig_posDig Q D k)).symm
  have h2 : (GetElem.getElem (simSig Q D) (idxPosDig Q D k).1 (idxPosDig Q D k).2).2 = CFBaseTy.word :=
    congrArg Prod.snd (simSig_posDig Q D k)
  have hb' : evalCFExpr (simBody p Q D hD L) (fuel + D + 2)
      ((simBody p Q D hD L) (idxPosDig Q D k))
      (h1 ▸ (.cons w (envOfFn D ts))) = some (h2.symm ▸ v) := by
    have hbm := evalCFExpr_fuel_mono (simBody p Q D hD L) fuel (fuel + D + 2) (by omega)
      (posDigBody p Q D k) (.cons w (envOfFn D ts)) v hb
    dsimp only [simBody, idxPosDig]
    have hnlt : ¬ (Q + k.1 < Q) := by omega
    simp only [hnlt, ↓reduceDIte]
    have hcast : ∀ {Δ₁ Δ₂ τ₁ τ₂} (e1 : Δ₁ = Δ₂) (e2 : τ₁ = τ₂)
        (e : CFExpr (simSig Q D) Δ₁ τ₁) (η : CFEnv Δ₁) (res : τ₁.denote),
        evalCFExpr (simBody p Q D hD L) (fuel + D + 2) e η = some res →
        evalCFExpr (simBody p Q D hD L) (fuel + D + 2) (e1 ▸ e2 ▸ e) (e1 ▸ η) =
          some (e2 ▸ res) := by
      intro _ _ _ _ e1 e2 _ _ _ he; subst e1; subst e2; exact he
    have hkfin : (⟨Q + k.1 - Q, by omega⟩ : Fin D) = k := Fin.ext (by simp)
    simp only [hkfin]
    exact hcast h1 h2.symm (posDigBody p Q D k) (.cons w (envOfFn D ts)) v hbm
  have hev := evalCFExpr_cfCall (simBody p Q D hD L) (fuel + D + 2) (idxPosDig Q D k)
    h1 h2 (mkStateArgs wExpr tsExpr) ρ ha hb'
  rwa [eq_ndrec_symm_cancel CFBaseTy.denote h2 v] at hev

private theorem evalCFExpr_sameLen_ex (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) :
    ∀ (x y : Word), ∃ fuel,
      evalCFExpr (simBody p Q D hD L) fuel (sameLenBody Q D) (.cons x (.cons y .nil)) =
        some (decide (x.length = y.length))
  | [], [] => ⟨3, rfl⟩
  | [], _ :: _ => ⟨3, rfl⟩
  | _ :: _, [] => ⟨4, rfl⟩
  | bx :: x, by' :: y => by
      rcases evalCFExpr_sameLen_ex p Q D hD L x y with ⟨f, hf⟩
      refine ⟨f + 7, ?_⟩
      have hcall : evalCFExpr (simBody p Q D hD L) (f + 5)
          (cfSameLenExpr (.tl (.var ⟨0, by simp⟩)) (.tl (.var ⟨1, by simp⟩)))
          (.cons (bx :: x) (.cons (by' :: y) .nil)) = some (decide (x.length = y.length)) := by
        have hf' := evalCFExpr_fuel_mono _ f (f + 4) (by omega) _ _ _ hf
        dsimp only [cfSameLenExpr, cfCall]
        change evalCFExpr (simBody p Q D hD L) (f + 4 + 1) _ _ = _
        rw [evalCFExpr_call]
        change (evalCFArgs (simBody p Q D hD L) (f + 3 + 1) _ _).bind _ = _
        rw [evalCFArgs_cons]
        have hsub0 : f + 3 = (f + 2) + 1 := by omega
        have hsub1 : f + 2 = (f + 1) + 1 := by omega
        rw [hsub0, evalCFExpr_tl, hsub1, evalCFExpr_var]
        change _ = some (decide (x.length = y.length))
        simp only [Option.map_some, Option.bind_some]
        rw [evalCFArgs_cons, hsub1, evalCFExpr_tl, evalCFExpr_var]
        simp only [Option.map_some, Option.bind_some, evalCFArgs_nil]
        have hbody : (simBody p Q D hD L) (idxSameLen Q D) = sameLenBody Q D := rfl
        rw [hbody]
        exact hf'
      have hc : evalCFExpr (simBody p Q D hD L) (f + 7) (sameLenBody Q D)
          (.cons (bx :: x) (.cons (by' :: y) .nil)) = some (decide (x.length = y.length)) := by
        dsimp only [sameLenBody]
        change evalCFExpr (simBody p Q D hD L) (f + 6 + 1) _ _ = _
        rw [evalCFExpr_ite, evalCFExpr_isNil, evalCFExpr_var]
        simp only [Option.map_some, Option.bind_some]
        change evalCFExpr (simBody p Q D hD L) (f + 5 + 1) _ _ = _
        rw [evalCFExpr_ite, evalCFExpr_isNil, evalCFExpr_var]
        simp only [Option.map_some, Option.bind_some]
        exact hcall
      simpa using hc

private theorem evalCFExpr_call_sameLen (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (a b : CFExpr (simSig Q D) Γ .word) (va vb : Word)
    (ha : evalCFExpr (simBody p Q D hD L) fuel a ρ = some va)
    (hb : evalCFExpr (simBody p Q D hD L) fuel b ρ = some vb) :
    ∃ fuel', evalCFExpr (simBody p Q D hD L) fuel' (cfSameLenExpr a b) ρ =
      some (decide (va.length = vb.length)) := by
  rcases evalCFExpr_sameLen_ex p Q D hD L va vb with ⟨fs, hfs⟩
  let F := max fuel fs
  refine ⟨F + 4, ?_⟩
  have ha' := evalCFExpr_fuel_mono _ fuel (F + 2) (by omega) a ρ va ha
  have hb' := evalCFExpr_fuel_mono _ fuel (F + 1) (by omega) b ρ vb hb
  have hs' := evalCFExpr_fuel_mono _ fs (F + 3) (by omega) _ _ _ hfs
  dsimp only [cfSameLenExpr, cfCall]
  rw [evalCFExpr_call, evalCFArgs_cons, ha', evalCFArgs_cons, hb', evalCFArgs_nil]
  dsimp only [Option.map_some, Option.bind_some]
  have hbody : (simBody p Q D hD L) (idxSameLen Q D) = sameLenBody Q D := rfl
  rw [hbody]
  exact hs'

private theorem evalCFExpr_lastNE_ex (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) :
    ∀ (cur : Word), 0 < cur.length → ∃ fuel,
      evalCFExpr (simBody p Q D hD L) fuel (lastNEBody Q D) (.cons cur .nil) =
        some (cur.drop (cur.length - 1))
  | [], h => by simp at h
  | [b], _ => ⟨4, rfl⟩
  | b :: a :: tl, _ => by
      rcases evalCFExpr_lastNE_ex p Q D hD L (a :: tl) (by simp) with ⟨f, hf⟩
      refine ⟨f + 5, ?_⟩
      have hf' := evalCFExpr_fuel_mono _ f (f + 3) (by omega) _ _ _ hf
      dsimp only [lastNEBody, cfLastNEExpr, cfCall]
      change evalCFExpr (simBody p Q D hD L) (f + 4 + 1) _ _ = _
      rw [evalCFExpr_ite, evalCFExpr_isNil, evalCFExpr_tl, evalCFExpr_var]
      simp only [Option.bind_some, Option.map_some]
      change evalCFExpr (simBody p Q D hD L) (f + 3 + 1) _ _ = _
      rw [evalCFExpr_call, evalCFArgs_cons, evalCFExpr_tl, evalCFExpr_var, evalCFArgs_nil]
      simp only [Option.map_some, Option.bind_some]
      have hbody : (simBody p Q D hD L) (idxLastNE Q D) = lastNEBody Q D := rfl
      rw [hbody]
      change evalCFExpr (simBody p Q D hD L) (f + 3) (lastNEBody Q D) (.cons (a :: tl) .nil) = _
      have hres : (b :: a :: tl).drop ((b :: a :: tl).length - 1) = (a :: tl).drop ((a :: tl).length - 1) := by
        simp [List.length_cons]
      rw [hres]
      exact hf'

private theorem evalCFExpr_prevSuf_ex (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) (w : Word) (d : Nat) (hd1 : 1 ≤ d) (hd : d < w.length) :
    ∀ (k : Nat) (j : Nat), j < d → d - j = k → ∃ fuel,
      evalCFExpr (simBody p Q D hD L) fuel (prevSufBody Q D)
        (.cons w (.cons (w.drop j) (.cons (w.drop d) .nil))) = some (w.drop (d - 1))
  | 0, j, hj, hk => by omega
  | 1, j, hj, hk => by
      have hjd : j = d - 1 := by omega
      subst hjd
      have hsame := evalCFExpr_sameLen_ex p Q D hD L (w.drop (d - 1)).tail (w.drop d)
      rcases hsame with ⟨fs, hfs⟩
      refine ⟨fs + 5, ?_⟩
      have htail_eq : (w.drop (d - 1)).tail = w.drop d := by
        rw [List.tail_drop]; congr 1; omega
      have hlen_eq : (w.drop (d - 1)).tail.length = (w.drop d).length := by rw [htail_eq]
      dsimp only [prevSufBody]
      change evalCFExpr (simBody p Q D hD L) (fs + 4 + 1) _ _ = _
      rw [evalCFExpr_ite]
      have hcond : evalCFExpr (simBody p Q D hD L) (fs + 4)
          (cfSameLenExpr (Γ := [.word, .word, .word]) (.tl (.var ⟨1, by simp⟩)) (.var ⟨2, by simp⟩))
          (.cons w (.cons (w.drop (d - 1)) (.cons (w.drop d) .nil))) = some true := by
        dsimp only [cfSameLenExpr, cfCall]
        change evalCFExpr (simBody p Q D hD L) (fs + 3 + 1) _ _ = _
        rw [evalCFExpr_call, evalCFArgs_cons, evalCFExpr_tl, evalCFExpr_var,
          evalCFArgs_cons, evalCFExpr_var, evalCFArgs_nil]
        simp only [Option.map_some, Option.bind_some]
        have hbody : (simBody p Q D hD L) (idxSameLen Q D) = sameLenBody Q D := rfl
        rw [hbody]
        change evalCFExpr (simBody p Q D hD L) (fs + 3) (sameLenBody Q D)
          (.cons (w.drop (d - 1)).tail (.cons (w.drop d) .nil)) = some true
        have hfs' := evalCFExpr_fuel_mono _ fs (fs + 3) (by omega) _ _ _ hfs
        rw [decide_eq_true hlen_eq] at hfs'
        exact hfs'
      rw [hcond]
      rfl
  | k + 2, j, hj, hk => by
      have ih := evalCFExpr_prevSuf_ex p Q D hD L w d hd1 hd (k + 1) (j + 1) (by omega) (by omega)
      rcases ih with ⟨fih, hfih⟩
      rcases evalCFExpr_sameLen_ex p Q D hD L (w.drop j).tail (w.drop d) with ⟨fs, hfs⟩
      let F := max fih fs
      refine ⟨F + 7, ?_⟩
      have hfih' := evalCFExpr_fuel_mono _ fih (F + 4) (by omega) _ _ _ hfih
      have htail_len : (w.drop j).tail.length ≠ (w.drop d).length := by
        rw [List.length_tail, List.length_drop, List.length_drop]; omega
      have hne_nil : (w.drop j).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, List.length_drop]; omega
      dsimp only [prevSufBody]
      change evalCFExpr (simBody p Q D hD L) (F + 6 + 1) _ _ = _
      rw [evalCFExpr_ite]
      have hcond : evalCFExpr (simBody p Q D hD L) (F + 6)
          (cfSameLenExpr (Γ := [.word, .word, .word]) (.tl (.var ⟨1, by simp⟩)) (.var ⟨2, by simp⟩))
          (.cons w (.cons (w.drop j) (.cons (w.drop d) .nil))) = some false := by
        dsimp only [cfSameLenExpr, cfCall]
        change evalCFExpr (simBody p Q D hD L) (F + 5 + 1) _ _ = _
        rw [evalCFExpr_call, evalCFArgs_cons, evalCFExpr_tl, evalCFExpr_var,
          evalCFArgs_cons, evalCFExpr_var, evalCFArgs_nil]
        simp only [Option.map_some, Option.bind_some]
        have hbody : (simBody p Q D hD L) (idxSameLen Q D) = sameLenBody Q D := rfl
        rw [hbody]
        change evalCFExpr (simBody p Q D hD L) (F + 5) (sameLenBody Q D)
          (.cons (w.drop j).tail (.cons (w.drop d) .nil)) = some false
        have hfs' := evalCFExpr_fuel_mono _ fs (F + 5) (by omega) _ _ _ hfs
        rw [decide_eq_false htail_len] at hfs'
        exact hfs'
      rw [hcond]
      dsimp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      change evalCFExpr (simBody p Q D hD L) (F + 5 + 1) (.ite _ _ _) _ = _
      rw [evalCFExpr_ite, evalCFExpr_isNil, evalCFExpr_var]
      simp only [Option.map_some, Option.bind_some]
      change (if (w.drop j).isEmpty = true then _ else _) = _
      rw [hne_nil]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [cfPrevSufExpr, cfCall]
      change evalCFExpr (simBody p Q D hD L) (F + 4 + 1) _ _ = _
      rw [evalCFExpr_call, evalCFArgs_cons, evalCFExpr_var,
        evalCFArgs_cons, evalCFExpr_tl, evalCFExpr_var,
        evalCFArgs_cons, evalCFExpr_var, evalCFArgs_nil]
      simp only [Option.map_some, Option.bind_some]
      have hbody : (simBody p Q D hD L) (idxPrevSuf Q D) = prevSufBody Q D := rfl
      rw [hbody]
      change evalCFExpr (simBody p Q D hD L) (F + 4) (prevSufBody Q D)
        (.cons w (.cons (w.drop j).tail (.cons (w.drop d) .nil))) = _
      rw [List.tail_drop]
      exact hfih'

private theorem evalCFExpr_cfIsZeroCtr (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (wExpr : CFExpr (simSig Q D) Γ .word) (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (w : Word) (vs : Fin D → Word)
    (hw : evalCFExpr (simBody p Q D hD L) fuel wExpr ρ = some w)
    (hds : ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel (ds k) ρ = some (vs k)) :
    ∃ fuel', evalCFExpr (simBody p Q D hD L) fuel' (cfIsZeroCtr wExpr ds) ρ =
      some (decide (∀ k : Fin D, (vs k).length = w.length)) := by
  have h1 : ∀ k : Fin D, ∃ f, evalCFExpr (simBody p Q D hD L) f
      (cfSameLenExpr wExpr (ds k)) ρ = some (decide (w.length = (vs k).length)) := fun k =>
    evalCFExpr_call_sameLen p Q D hD L ρ fuel wExpr (ds k) w (vs k) hw (hds k)
  rcases fin_exists_fuel (fun f k => evalCFExpr (simBody p Q D hD L) f
      (cfSameLenExpr wExpr (ds k)) ρ = some (decide (w.length = (vs k).length)))
      (fun f₁ f₂ k hle he => evalCFExpr_fuel_mono _ f₁ f₂ hle _ _ _ he) D (fun x => x) h1 with ⟨F, hF⟩
  let es := (List.finRange D).map fun k => cfSameLenExpr wExpr (ds k)
  let bs := (List.finRange D).map fun k => decide (w.length = (vs k).length)
  have heq := evalCFExpr_cfAnd (simBody p Q D hD L) ρ F es bs (by simp [es, bs]) (fun i => by
    have hidx : i.1 < D := by simpa [es] using i.2
    simpa [es, bs] using hF ⟨i.1, hidx⟩)
  refine ⟨F + es.length + 1, ?_⟩
  dsimp only [cfIsZeroCtr]
  rw [heq]
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  simp only [bs, List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_def, id_eq,
    decide_eq_true_eq, true_implies]
  exact ⟨fun h k => (h k).symm, fun h k => (h k).symm⟩

private theorem evalCFExpr_cfDecDig (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (wExpr : CFExpr (simSig Q D) Γ .word) (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (w : Word) (hn : 2 ≤ w.length) (vs : Fin D → Word) (hvs : ValidCtr w D vs)
    (hw : evalCFExpr (simBody p Q D hD L) fuel wExpr ρ = some w)
    (hds : ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel (ds k) ρ = some (vs k)) :
    ∃ fuel', ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel' (cfDecDig wExpr ds k) ρ =
      some (decCtrDig w D vs k) := by
  apply fin_exists_fuel (fun f k => evalCFExpr (simBody p Q D hD L) f (cfDecDig wExpr ds k) ρ =
      some (decCtrDig w D vs k))
    (fun f₁ f₂ k hle he => evalCFExpr_fuel_mono _ f₁ f₂ hle _ _ _ he)
  intro k
  have h1 : ∀ j : Fin k.1, ∃ f, evalCFExpr (simBody p Q D hD L) f
      (cfSameLenExpr wExpr (ds ⟨j.1, lt_trans j.2 k.2⟩)) ρ =
      some (decide (w.length = (vs ⟨j.1, lt_trans j.2 k.2⟩).length)) := fun j =>
    evalCFExpr_call_sameLen p Q D hD L ρ fuel wExpr (ds ⟨j.1, lt_trans j.2 k.2⟩) w _ hw
      (hds ⟨j.1, lt_trans j.2 k.2⟩)
  rcases fin_exists_fuel (fun f (j : Fin k.1) => evalCFExpr (simBody p Q D hD L) f
      (cfSameLenExpr wExpr (ds ⟨j.1, lt_trans j.2 k.2⟩)) ρ =
      some (decide (w.length = (vs ⟨j.1, lt_trans j.2 k.2⟩).length)))
      (fun f₁ f₂ j hle he => evalCFExpr_fuel_mono _ f₁ f₂ hle _ _ _ he) k.1 (fun x => x) h1 with ⟨Fp, hFp⟩
  have hpref := evalCFExpr_cfAnd (simBody p Q D hD L) ρ Fp
    ((List.finRange k.1).map fun j => cfSameLenExpr wExpr (ds ⟨j.1, lt_trans j.2 k.2⟩))
    ((List.finRange k.1).map fun j => decide (w.length = (vs ⟨j.1, lt_trans j.2 k.2⟩).length))
    (by simp) (fun i => by
      have hi : i.1 < k.1 := by simpa using i.2
      simpa using hFp ⟨i.1, hi⟩)
  rcases evalCFExpr_call_sameLen p Q D hD L ρ fuel wExpr (ds k) w (vs k) hw (hds k) with ⟨Fs, hFs⟩
  rcases evalCFExpr_lastNE_ex p Q D hD L w (by omega) with ⟨Fl, hFl⟩
  rcases hvs k with ⟨d, hd, hvsk⟩
  let FcallPrev : Nat := if hz : d = 0 then 0 else
    (evalCFExpr_prevSuf_ex p Q D hD L w d (by omega) hd d 0 (by omega) (by omega)).choose
  let F := max (max (Fp + k.1 + 1) (max Fs Fl)) (max fuel FcallPrev) + 10
  refine ⟨F, ?_⟩
  dsimp only [cfDecDig, decCtrDig]
  have hpref' : evalCFExpr (simBody p Q D hD L) (F - 1)
      (cfIsZeroPrefix wExpr ds k.1 (Nat.le_of_lt k.2)) ρ =
      some (decide (∀ j : Nat, (hj : j < k.1) → (vs ⟨j, lt_trans hj k.2⟩).length = w.length)) := by
    have hm := evalCFExpr_fuel_mono _ (Fp + ((List.finRange k.1).map _).length + 1) (F - 1)
      (by simp [F]; omega) _ _ _ hpref
    dsimp only [cfIsZeroPrefix]
    rw [hm]
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_def, id_eq,
      decide_eq_true_eq, Fin.forall_iff, true_implies]
    exact ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  change evalCFExpr (simBody p Q D hD L) ((F - 1) + 1) _ _ = _
  rw [evalCFExpr_ite, hpref']
  dsimp only [Option.bind_some]
  by_cases hp : ∀ j : Nat, (hj : j < k.1) → (vs ⟨j, lt_trans hj k.2⟩).length = w.length
  · have hp' : decide (∀ j : Nat, (hj : j < k.1) → (vs ⟨j, lt_trans hj k.2⟩).length = w.length) = true :=
      decide_eq_true hp
    rw [ite_true_eq hp]
    simp only [hp', ↓reduceIte]
    change evalCFExpr (simBody p Q D hD L) ((F - 2) + 1) _ _ = _
    rw [evalCFExpr_ite]
    have hFs' := evalCFExpr_fuel_mono _ Fs (F - 2) (by omega) _ _ _ hFs
    have hFl_call : evalCFExpr (simBody p Q D hD L) (F - 2) (cfLastNEExpr wExpr) ρ =
        some (w.drop (w.length - 1)) := by
      dsimp only [cfLastNEExpr, cfCall]
      have hw' := evalCFExpr_fuel_mono _ fuel (F - 4) (by omega) wExpr ρ w hw
      have hfl' := evalCFExpr_fuel_mono _ Fl (F - 3) (by omega) _ _ _ hFl
      have hsub4 : F - 3 = (F - 4) + 1 := by omega
      have hnil : evalCFArgs (simBody p Q D hD L) (F - 4) .nil ρ = some .nil := by
        rw [show F - 4 = (F - 5) + 1 by omega, evalCFArgs_nil]
      change evalCFExpr (simBody p Q D hD L) ((F - 3) + 1) _ ρ = _
      rw [evalCFExpr_call, hsub4, evalCFArgs_cons, hw', hnil]
      simp only [Option.map_some, Option.bind_some]
      have hbody : (simBody p Q D hD L) (idxLastNE Q D) = lastNEBody Q D := rfl
      rw [hbody, ← hsub4]
      simpa using hfl'
    rw [hFs']
    dsimp only [Option.bind_some]
    by_cases hlen : w.length = (vs k).length
    · have hlen' : decide (w.length = (vs k).length) = true := decide_eq_true hlen
      rw [ite_true_eq hlen.symm]
      simp only [hlen', ↓reduceIte, hFl_call]
    · have hlen' : decide (w.length = (vs k).length) = false := decide_eq_false hlen
      simp only [hlen', Bool.false_eq_true, ↓reduceIte]
      rw [ite_false_eq (fun h => hlen h.symm)]
      have hdpos : d ≠ 0 := by
        intro hdz; subst hdz; rw [hvsk] at hlen; simp at hlen
      dsimp only [evalDig]
      have hvlen : (vs k).length = w.length - d := by rw [hvsk, List.length_drop]
      have hev : w.length - (vs k).length = d := by omega
      rw [hev]
      have hspec := (evalCFExpr_prevSuf_ex p Q D hD L w d (by omega) hd d 0 (by omega)
        (by omega)).choose_spec
      have hfcp : FcallPrev =
          (evalCFExpr_prevSuf_ex p Q D hD L w d (by omega) hd d 0 (by omega) (by omega)).choose := by
        dsimp only [FcallPrev]; simp only [hdpos, ↓reduceDIte]
      rw [← hfcp] at hspec
      have hs' := evalCFExpr_fuel_mono _ FcallPrev (F - 6) (by omega) _ _ _ hspec
      have hw' := evalCFExpr_fuel_mono _ fuel (F - 5) (by omega) wExpr ρ w hw
      have hdsk' := evalCFExpr_fuel_mono _ fuel (F - 6) (by omega) (ds k) ρ (vs k) (hds k)
      dsimp only [cfPrevSufExpr, cfCall]
      change evalCFExpr (simBody p Q D hD L) ((F - 3) + 1) _ ρ = _
      rw [evalCFExpr_call]
      have hargs : evalCFArgs (simBody p Q D hD L) (F - 3)
          (.cons wExpr (.cons wExpr (.cons (ds k) .nil))) ρ =
          some (.cons w (.cons w (.cons (vs k) .nil))) := by
        have hw1 := evalCFExpr_fuel_mono _ fuel (F - 4) (by omega) wExpr ρ w hw
        have hsub3 : F - 3 = (F - 4) + 1 := by omega
        have hsub4 : F - 4 = (F - 5) + 1 := by omega
        have hsub5 : F - 5 = (F - 6) + 1 := by omega
        have hnil : evalCFArgs (simBody p Q D hD L) (F - 6) .nil ρ = some .nil := by
          rw [show F - 6 = (F - 7) + 1 by omega, evalCFArgs_nil]
        rw [hsub3, evalCFArgs_cons, hw1]; dsimp only [Option.bind_some]
        rw [hsub4, evalCFArgs_cons, hw']; dsimp only [Option.bind_some]
        rw [hsub5, evalCFArgs_cons, hdsk', hnil]; rfl
      rw [hargs]
      dsimp only [Option.bind_some]
      have hbody : (simBody p Q D hD L) (idxPrevSuf Q D) = prevSufBody Q D := rfl
      rw [hbody]
      have hs'' := evalCFExpr_fuel_mono _ (F - 6) (F - 3) (by omega) _ _ _ hs'
      simpa [hvsk, List.drop_zero] using hs''
  · have hp' : decide (∀ j : Nat, (hj : j < k.1) → (vs ⟨j, lt_trans hj k.2⟩).length = w.length) = false :=
      decide_eq_false hp
    rw [ite_false_eq hp]
    simp only [hp', Bool.false_eq_true, ↓reduceIte]
    exact evalCFExpr_fuel_mono _ fuel (F - 1) (by omega) (ds k) ρ (vs k) (hds k)

private theorem evalCFExpr_cfIncDig (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (wExpr : CFExpr (simSig Q D) Γ .word) (ds : Fin D → CFExpr (simSig Q D) Γ .word)
    (w : Word) (vs : Fin D → Word)
    (hw : evalCFExpr (simBody p Q D hD L) fuel wExpr ρ = some w)
    (hds : ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel (ds k) ρ = some (vs k)) :
    ∃ fuel', ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel' (cfIncDig wExpr ds k) ρ =
      some (incCtrDig w D vs k) := by
  apply fin_exists_fuel (fun f k => evalCFExpr (simBody p Q D hD L) f (cfIncDig wExpr ds k) ρ =
      some (incCtrDig w D vs k))
    (fun f₁ f₂ k hle he => evalCFExpr_fuel_mono _ f₁ f₂ hle _ _ _ he)
  intro k
  let es := (List.finRange k.1).map fun j => CFExpr.isNil (.tl (ds ⟨j.1, lt_trans j.2 k.2⟩))
  let bs := (List.finRange k.1).map fun j => (vs ⟨j.1, lt_trans j.2 k.2⟩).tail.isEmpty
  have heval : ∀ i : Fin es.length, evalCFExpr (simBody p Q D hD L) (fuel + 2) es[i] ρ =
      some (bs[i.1]'(by simp [es, bs]; simpa [es] using i.2)) := fun i => by
    have hi : i.1 < k.1 := by simpa [es] using i.2
    have hdm := evalCFExpr_fuel_mono _ fuel fuel le_rfl _ _ _ (hds ⟨i.1, lt_trans hi k.2⟩)
    simp only [es, bs, Fin.getElem_fin, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    change evalCFExpr _ (fuel + 2) (.isNil (.tl _)) ρ = _
    rw [evalCFExpr_isNil, evalCFExpr_tl, hdm]
    rfl
  have hand := evalCFExpr_cfAnd (simBody p Q D hD L) ρ (fuel + 2) es bs (by simp [es, bs]) heval
  let F := fuel + 2 + es.length + 5
  refine ⟨F, ?_⟩
  dsimp only [cfIncDig, incCtrDig]
  have hcond : evalCFExpr (simBody p Q D hD L) (F - 1)
      (cfIsMaxPrefix ds k.1 (Nat.le_of_lt k.2)) ρ =
      some (decide (∀ j : Nat, (hj : j < k.1) → (vs ⟨j, lt_trans hj k.2⟩).tail.isEmpty = true)) := by
    have hm := evalCFExpr_fuel_mono _ (fuel + 2 + es.length + 1) (F - 1) (by omega) _ _ _ hand
    dsimp only [cfIsMaxPrefix]
    rw [hm]
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp [bs, List.all_eq_true, Fin.forall_iff]
  change evalCFExpr (simBody p Q D hD L) ((F - 1) + 1) _ _ = _
  rw [evalCFExpr_ite, hcond]
  dsimp only [Option.bind_some]
  by_cases hm : ∀ j : Nat, (hj : j < k.1) → (vs ⟨j, lt_trans hj k.2⟩).tail.isEmpty = true
  · have hm' : decide (∀ j : Nat, (hj : j < k.1) → (vs ⟨j, lt_trans hj k.2⟩).tail.isEmpty = true) = true :=
      decide_eq_true hm
    rw [ite_true_eq hm]
    simp only [hm', ↓reduceIte]
    have htl : evalCFExpr (simBody p Q D hD L) (F - 2) (.isNil (.tl (ds k))) ρ =
        some (vs k).tail.isEmpty := by
      have hd := evalCFExpr_fuel_mono _ fuel (F - 4) (by omega) _ _ _ (hds k)
      have hsub1 : F - 2 = (F - 3) + 1 := by omega
      have hsub2 : F - 3 = (F - 4) + 1 := by omega
      rw [hsub1, evalCFExpr_isNil, hsub2, evalCFExpr_tl, hd]
      rfl
    have hsub1 : F - 1 = (F - 2) + 1 := by omega
    rw [hsub1, evalCFExpr_ite, htl]
    dsimp only [Option.bind_some]
    split_ifs with ht
    · exact evalCFExpr_fuel_mono _ fuel (F - 2) (by omega) wExpr ρ w hw
    · have hd := evalCFExpr_fuel_mono _ fuel (F - 3) (by omega) _ _ _ (hds k)
      have hsub2 : F - 2 = (F - 3) + 1 := by omega
      rw [hsub2, evalCFExpr_tl, hd]
      rfl
  · have hm' : decide (∀ j : Nat, (hj : j < k.1) → (vs ⟨j, lt_trans hj k.2⟩).tail.isEmpty = true) = false :=
      decide_eq_false hm
    rw [ite_false_eq hm]
    simp only [hm', Bool.false_eq_true, ↓reduceIte]
    exact evalCFExpr_fuel_mono _ fuel (F - 1) (by omega) (ds k) ρ (vs k) (hds k)

private theorem evalCFExpr_cfEqPos (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (s1Expr s2Expr : CFExpr (simSig Q D) Γ .bool)
    (ds1Expr ds2Expr : Fin D → CFExpr (simSig Q D) Γ .word)
    (w : Word) (s1 s2 : Bool) (ds1 ds2 : Fin D → Word)
    (h1 : ValidCtr w D ds1) (h2 : ValidCtr w D ds2)
    (hs1 : evalCFExpr (simBody p Q D hD L) fuel s1Expr ρ = some s1)
    (hs2 : evalCFExpr (simBody p Q D hD L) fuel s2Expr ρ = some s2)
    (hds1 : ∀ k, evalCFExpr (simBody p Q D hD L) fuel (ds1Expr k) ρ = some (ds1 k))
    (hds2 : ∀ k, evalCFExpr (simBody p Q D hD L) fuel (ds2Expr k) ρ = some (ds2 k)) :
    ∃ fuel', evalCFExpr (simBody p Q D hD L) fuel' (cfEqPos s1Expr ds1Expr s2Expr ds2Expr) ρ =
      some (decide (s1 = s2 ∧ ∀ k, ds1 k = ds2 k)) := by
  have heqs := evalCFExpr_cfEqBool (simBody p Q D hD L) ρ fuel s1Expr s2Expr s1 s2 hs1 hs2
  have h1k : ∀ k : Fin D, ∃ f, evalCFExpr (simBody p Q D hD L) f
      (cfSameLenExpr (ds1Expr k) (ds2Expr k)) ρ = some (decide ((ds1 k).length = (ds2 k).length)) :=
    fun k => evalCFExpr_call_sameLen p Q D hD L ρ fuel (ds1Expr k) (ds2Expr k) (ds1 k) (ds2 k)
      (hds1 k) (hds2 k)
  rcases fin_exists_fuel (fun f k => evalCFExpr (simBody p Q D hD L) f
      (cfSameLenExpr (ds1Expr k) (ds2Expr k)) ρ = some (decide ((ds1 k).length = (ds2 k).length)))
      (fun f₁ f₂ k hle he => evalCFExpr_fuel_mono _ f₁ f₂ hle _ _ _ he) D (fun x => x) h1k with
    ⟨Fk, hFk⟩
  let es := (List.finRange D).map fun k => cfSameLenExpr (ds1Expr k) (ds2Expr k)
  let bs := (List.finRange D).map fun k => decide ((ds1 k).length = (ds2 k).length)
  have hctr := evalCFExpr_cfAnd (simBody p Q D hD L) ρ Fk es bs (by simp [es, bs]) (fun i => by
    have hi : i.1 < D := by simpa [es] using i.2
    simpa [es, bs] using hFk ⟨i.1, hi⟩)
  let F := max (fuel + 3) (Fk + es.length + 1) + 2
  refine ⟨F, ?_⟩
  have heqs' := evalCFExpr_fuel_mono _ (fuel + 3) (F - 1) (by omega) _ _ _ heqs
  have hctr' := evalCFExpr_fuel_mono _ (Fk + es.length + 1) (F - 1) (by omega) _ _ _ hctr
  dsimp only [cfEqPos, cfEqCtr]
  change evalCFExpr (simBody p Q D hD L) ((F - 1) + 1) _ _ = _
  rw [evalCFExpr_ite, heqs']
  dsimp only [Option.bind_some]
  cases hsb : (s1 == s2) with
  | false =>
      have hne : ¬ (s1 = s2 ∧ ∀ k, ds1 k = ds2 k) := fun ⟨h, _⟩ => by simp [h] at hsb
      have hsub : F - 1 = (F - 2) + 1 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, hne, decide_false]
      rw [hsub, evalCFExpr_boolLit]
  | true =>
      have hseq : s1 = s2 := beq_iff_eq.mp hsb
      simp only [↓reduceIte]
      rw [hctr']
      apply congrArg some
      apply Bool.eq_iff_iff.mpr
      simp only [bs, List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_def, id_eq,
        decide_eq_true_eq]
      constructor
      · intro h; refine ⟨hseq, fun k => validDig_eq_of_length_eq (h1 k) (h2 k) (h k trivial)⟩
      · intro h k _; rw [h.2 k]

private theorem evalCFExpr_cfMoveLeft (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (wExpr : CFExpr (simSig Q D) Γ .word) (sExpr : CFExpr (simSig Q D) Γ .bool)
    (psExpr : Fin D → CFExpr (simSig Q D) Γ .word)
    (w : Word) (hn : 2 ≤ w.length) (s : Bool) (ps : Fin D → Word) (hps : ValidCtr w D ps)
    (hw : evalCFExpr (simBody p Q D hD L) fuel wExpr ρ = some w)
    (hs : evalCFExpr (simBody p Q D hD L) fuel sExpr ρ = some s)
    (hds : ∀ k, evalCFExpr (simBody p Q D hD L) fuel (psExpr k) ρ = some (ps k)) :
    ∃ fuel',
      evalCFExpr (simBody p Q D hD L) fuel' (cfMoveLeftSign wExpr sExpr psExpr) ρ =
        some (moveLeftSign w D s ps) ∧
      ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel' (cfMoveLeftDig wExpr sExpr psExpr k) ρ =
        some (moveLeftDig w D s ps k) := by
  rcases evalCFExpr_cfIsZeroCtr p Q D hD L ρ fuel wExpr psExpr w ps hw hds with ⟨Fz, hFz⟩
  rcases evalCFExpr_cfIncDig p Q D hD L ρ fuel wExpr psExpr w ps hw hds with ⟨Fi, hFi⟩
  rcases evalCFExpr_cfDecDig p Q D hD L ρ fuel wExpr psExpr w hn ps hps hw hds with ⟨Fd, hFd⟩
  let F := max fuel (max Fz (max Fi Fd)) + 4
  refine ⟨F, ?_, ?_⟩
  · dsimp only [cfMoveLeftSign, moveLeftSign]
    have hs' := evalCFExpr_fuel_mono _ fuel (F - 1) (by omega) sExpr ρ s hs
    have hFz' := evalCFExpr_fuel_mono _ Fz (F - 2) (by omega) _ _ _ hFz
    change evalCFExpr _ ((F - 1) + 1) _ _ = _
    rw [evalCFExpr_ite, hs']
    cases s with
    | false => rfl
    | true =>
        change evalCFExpr _ ((F - 2) + 1) _ _ = _
        rw [evalCFExpr_ite, hFz']
        dsimp only [Option.bind_some]
        have hsub2 : F - 2 = (F - 3) + 1 := by omega
        by_cases hzero : ∀ k : Fin D, (ps k).length = w.length
        · have hz' : decide (∀ k : Fin D, (ps k).length = w.length) = true := decide_eq_true hzero
          rw [ite_true_eq hzero]
          simp only [hz', ↓reduceIte]
          rw [hsub2, evalCFExpr_boolLit]
        · have hz' : decide (∀ k : Fin D, (ps k).length = w.length) = false := decide_eq_false hzero
          rw [ite_false_eq hzero]
          simp only [hz', Bool.false_eq_true, ↓reduceIte]
          rw [hsub2, evalCFExpr_boolLit]
  · intro k
    dsimp only [cfMoveLeftDig, moveLeftDig]
    have hs' := evalCFExpr_fuel_mono _ fuel (F - 1) (by omega) sExpr ρ s hs
    have hFz' := evalCFExpr_fuel_mono _ Fz (F - 2) (by omega) _ _ _ hFz
    have hFi' := evalCFExpr_fuel_mono _ Fi (F - 2) (by omega) _ _ _ (hFi k)
    have hFd' := evalCFExpr_fuel_mono _ Fd (F - 2) (by omega) _ _ _ (hFd k)
    change evalCFExpr _ ((F - 1) + 1) _ _ = _
    rw [evalCFExpr_ite, hs']
    cases s with
    | false => exact evalCFExpr_fuel_mono _ (F - 2) (F - 1) (by omega) _ _ _ hFi'
    | true =>
        change evalCFExpr _ ((F - 2) + 1) _ _ = _
        rw [evalCFExpr_ite, hFz']
        dsimp only [Option.bind_some]
        by_cases hzero : ∀ j : Fin D, (ps j).length = w.length
        · have hz' : decide (∀ j : Fin D, (ps j).length = w.length) = true := decide_eq_true hzero
          rw [ite_true_eq hzero]
          simp only [hz', ↓reduceIte, hFi']
        · have hz' : decide (∀ j : Fin D, (ps j).length = w.length) = false := decide_eq_false hzero
          rw [ite_false_eq hzero]
          simp only [hz', Bool.false_eq_true, ↓reduceIte, hFd']

private theorem evalCFExpr_cfMoveRight (p : BinaryMachine.Program) (Q D : Nat) (hD : 2 ≤ D)
    (L : Word → Bool) {Γ : List CFBaseTy} (ρ : CFEnv Γ) (fuel : Nat)
    (wExpr : CFExpr (simSig Q D) Γ .word) (sExpr : CFExpr (simSig Q D) Γ .bool)
    (psExpr : Fin D → CFExpr (simSig Q D) Γ .word)
    (w : Word) (hn : 2 ≤ w.length) (s : Bool) (ps : Fin D → Word) (hps : ValidCtr w D ps)
    (hw : evalCFExpr (simBody p Q D hD L) fuel wExpr ρ = some w)
    (hs : evalCFExpr (simBody p Q D hD L) fuel sExpr ρ = some s)
    (hds : ∀ k, evalCFExpr (simBody p Q D hD L) fuel (psExpr k) ρ = some (ps k)) :
    ∃ fuel',
      evalCFExpr (simBody p Q D hD L) fuel' (cfMoveRightSign wExpr sExpr psExpr) ρ =
        some (moveRightSign w D s ps) ∧
      ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel' (cfMoveRightDig wExpr sExpr psExpr k) ρ =
        some (moveRightDig w D s ps k) := by
  rcases evalCFExpr_cfIncDig p Q D hD L ρ fuel wExpr psExpr w ps hw hds with ⟨Fi, hFi⟩
  rcases evalCFExpr_cfDecDig p Q D hD L ρ fuel wExpr psExpr w hn ps hps hw hds with ⟨Fd, hFd⟩
  have hwFd := evalCFExpr_fuel_mono _ fuel (max fuel Fd) (le_max_left _ _) wExpr ρ w hw
  have hFdM := fun k => evalCFExpr_fuel_mono _ Fd (max fuel Fd) (le_max_right _ _) _ _ _ (hFd k)
  rcases evalCFExpr_cfIsZeroCtr p Q D hD L ρ (max fuel Fd) wExpr
    (fun k => cfDecDig wExpr psExpr k) w (decCtrDig w D ps) hwFd hFdM with ⟨Fz, hFz⟩
  let F := max fuel (max Fz (max Fi Fd)) + 4
  refine ⟨F, ?_, ?_⟩
  · dsimp only [cfMoveRightSign, moveRightSign]
    have hs' := evalCFExpr_fuel_mono _ fuel (F - 1) (by omega) sExpr ρ s hs
    have hFz' := evalCFExpr_fuel_mono _ Fz (F - 2) (by omega) _ _ _ hFz
    change evalCFExpr _ ((F - 1) + 1) _ _ = _
    rw [evalCFExpr_ite, hs']
    cases s with
    | true => rfl
    | false =>
        change evalCFExpr _ ((F - 2) + 1) _ _ = _
        rw [evalCFExpr_ite, hFz']
        dsimp only [Option.bind_some]
        have hsub2 : F - 2 = (F - 3) + 1 := by omega
        by_cases hzero : ∀ k : Fin D, (decCtrDig w D ps k).length = w.length
        · have hz' : decide (∀ k : Fin D, (decCtrDig w D ps k).length = w.length) = true :=
            decide_eq_true hzero
          rw [ite_true_eq hzero]
          simp only [hz', ↓reduceIte]
          rw [hsub2, evalCFExpr_boolLit]
          simp only [Bool.false_eq_true, ↓reduceIte]
        · have hz' : decide (∀ k : Fin D, (decCtrDig w D ps k).length = w.length) = false :=
            decide_eq_false hzero
          rw [ite_false_eq hzero]
          simp only [hz', Bool.false_eq_true, ↓reduceIte]
          rw [hsub2, evalCFExpr_boolLit]
  · intro k
    dsimp only [cfMoveRightDig, moveRightDig]
    have hs' := evalCFExpr_fuel_mono _ fuel (F - 1) (by omega) sExpr ρ s hs
    have hFi' := evalCFExpr_fuel_mono _ Fi (F - 1) (by omega) _ _ _ (hFi k)
    have hFd' := evalCFExpr_fuel_mono _ Fd (F - 1) (by omega) _ _ _ (hFd k)
    change evalCFExpr _ ((F - 1) + 1) _ _ = _
    rw [evalCFExpr_ite, hs']
    cases s <;> [exact hFd'; exact hFi']

private def tapeEnvFn (D : Nat) (ts ps : Fin D → Word) : Fin (D + D) → Word := fun i =>
  if h : i.1 < D then ts ⟨i.1, h⟩ else ps ⟨i.1 - D, by omega⟩

private theorem evalCFExpr_cast_ty {sig : CFSig}
    (bodies : (f : Fin sig.length) →
      CFExpr sig (GetElem.getElem sig f.1 f.2).1 (GetElem.getElem sig f.1 f.2).2)
    (fuel : Nat) {Γ : List CFBaseTy} {τ₁ τ₂ : CFBaseTy} (h : τ₁ = τ₂)
    (e : CFExpr sig Γ τ₁) (ρ : CFEnv Γ) (v : τ₁.denote)
    (hv : evalCFExpr bodies fuel e ρ = some v) :
    evalCFExpr bodies fuel (h ▸ e) ρ = some (h ▸ v) := by
  subst h; exact hv

private theorem evalCFExpr_cfStateVars {Q D : Nat}
    (bodies : (f : Fin (simSig Q D).length) →
      CFExpr (simSig Q D) (GetElem.getElem (simSig Q D) f.1 f.2).1
        (GetElem.getElem (simSig Q D) f.1 f.2).2)
    (w : Word) (ts : Fin D → Word) (fuel : Nat) :
    evalCFExpr bodies (fuel + 1) (cfStateW (Q := Q) (D := D)) (.cons w (envOfFn D ts)) = some w ∧
    ∀ k : Fin D, evalCFExpr bodies (fuel + 1) (cfStateD (Q := Q) (D := D) k)
      (.cons w (envOfFn D ts)) = some (ts k) := by
  refine ⟨rfl, fun k => ?_⟩
  dsimp only [cfStateD]
  have hev := evalCFExpr_cast_ty bodies (fuel + 1) (stateTy_getElem_word D k.1 k.2)
    (CFExpr.var ⟨k.1 + 1, by simp [stateTy]⟩) (.cons w (envOfFn D ts))
    ((envOfFn D ts).get ⟨k.1, by simp⟩) rfl
  rw [hev, cfEnv_get_cast_eq _ (rep_getElem_word D k.1 (by simp))]
  exact congrArg some (envOfFn_get D ts k)

private theorem evalCFExpr_cfTapeVars {Q D : Nat}
    (bodies : (f : Fin (simSig Q D).length) →
      CFExpr (simSig Q D) (GetElem.getElem (simSig Q D) f.1 f.2).1
        (GetElem.getElem (simSig Q D) f.1 f.2).2)
    (w : Word) (s : Bool) (ts ps : Fin D → Word) (fuel : Nat) :
    let ρ : CFEnv (tapeTy D) := .cons w (.cons s (envOfFn (D + D) (tapeEnvFn D ts ps)))
    evalCFExpr bodies (fuel + 1) (cfTapeW (Q := Q) (D := D)) ρ = some w ∧
    evalCFExpr bodies (fuel + 1) (cfTapeS (Q := Q) (D := D)) ρ = some s ∧
    (∀ k : Fin D, evalCFExpr bodies (fuel + 1) (cfTapeT (Q := Q) (D := D) k) ρ = some (ts k)) ∧
    (∀ k : Fin D, evalCFExpr bodies (fuel + 1) (cfTapeP (Q := Q) (D := D) k) ρ = some (ps k)) := by
  refine ⟨rfl, rfl, fun k => ?_, fun k => ?_⟩
  · dsimp only [cfTapeT]
    have hev := evalCFExpr_cast_ty bodies (fuel + 1)
      (tapeTy_getElem_word D (k.1 + 2) (by omega) (by omega))
      (CFExpr.var ⟨k.1 + 2, by simp [tapeTy]; omega⟩)
      (.cons w (.cons s (envOfFn (D + D) (tapeEnvFn D ts ps))))
      ((envOfFn (D + D) (tapeEnvFn D ts ps)).get ⟨k.1, by simp; omega⟩) rfl
    rw [hev, cfEnv_get_cast_eq _ (rep_getElem_word (D + D) k.1 (by simp; omega))]
    have hk := envOfFn_get (D + D) (tapeEnvFn D ts ps) ⟨k.1, by omega⟩
    dsimp only [tapeEnvFn] at hk
    simp only [k.2, ↓reduceDIte] at hk
    exact congrArg some hk
  · dsimp only [cfTapeP]
    have hev := evalCFExpr_cast_ty bodies (fuel + 1)
      (tapeTy_getElem_word D (D + k.1 + 2) (by omega) (by omega))
      (CFExpr.var ⟨D + k.1 + 2, by simp [tapeTy]⟩)
      (.cons w (.cons s (envOfFn (D + D) (tapeEnvFn D ts ps))))
      ((envOfFn (D + D) (tapeEnvFn D ts ps)).get ⟨D + k.1, by simp⟩) rfl
    rw [hev, cfEnv_get_cast_eq _ (rep_getElem_word (D + D) (D + k.1) (by simp))]
    have hk := envOfFn_get (D + D) (tapeEnvFn D ts ps) ⟨D + k.1, by omega⟩
    dsimp only [tapeEnvFn] at hk
    have hnot : ¬ (D + k.1 < D) := by omega
    simp only [hnot, ↓reduceDIte] at hk
    have hsub : D + k.1 - D = k.1 := by omega
    simpa [hsub] using congrArg some hk

private theorem absRun_state_lt (p : BinaryMachine.Program) (hp : 0 < p.length) (w : Word) :
    ∀ t, (absRun p t w).state < p.length
  | 0 => hp
  | t + 1 => by
      have ih := absRun_state_lt p hp w t
      change (absStep p (absRun p t w)).state < p.length
      dsimp only [absStep]
      cases BinaryMachine.lookup p (absRun p t w).state _ with
      | none => exact ih
      | some ins => dsimp only; split_ifs <;> simp [*]

private theorem absStep_eq_absAction (p : BinaryMachine.Program) (a : AbsCfg) :
    absStep p a = match absAction? p a.state (a.tape a.pos) with
      | none => a
      | some (q', 1) => ⟨q', a.pos - 1, a.tape⟩
      | some (q', 2) => ⟨q', a.pos + 1, a.tape⟩
      | some (q', 3) => ⟨q', a.pos, fun i => if i = a.pos then none else a.tape i⟩
      | some (q', 4) => ⟨q', a.pos, fun i => if i = a.pos then some false else a.tape i⟩
      | some (q', 5) => ⟨q', a.pos, fun i => if i = a.pos then some true else a.tape i⟩
      | some _ => a := by
  dsimp only [absStep, absAction?]
  cases BinaryMachine.lookup p a.state (a.tape a.pos) with
  | none => rfl
  | some ins =>
      dsimp only [Option.bind_some]
      by_cases hlt : ins.1 < p.length
      · rcases ins with ⟨q', op⟩
        rcases op with _ | _ | _ | _ | _ | _ | op' <;> simp [hlt]
        split_ifs <;> rfl
      · simp [hlt]

private theorem headD_drop_eq_getD :
    ∀ (w : Word) (d : Nat), d < w.length → (w.drop d).headD false = w.getD d false
  | [], _, hd => by simp at hd
  | b :: _, 0, _ => rfl
  | _ :: tl, d + 1, hd => headD_drop_eq_getD tl d (by simp at hd; omega)

private theorem simProg_step_spec (p : BinaryMachine.Program) (hp : 0 < p.length)
    (Q : Nat) (hQ : p.length < 2 ^ Q) (D : Nat) (hD : 2 ≤ D) (L : Word → Bool)
    (w : Word) (hn : 2 ≤ w.length) :
    ∀ (t : Nat), t < w.length ^ D →
      (∀ (ts : Fin D → Word), ValidCtr w D ts → evalCtr w D ts = t →
        (∀ j : Fin Q, ∃ fuel, evalCFExpr (simBody p Q D hD L) fuel (stateBitBody p Q D j)
          (.cons w (envOfFn D ts)) = some (Nat.testBit (absRun p t w).state j.1)) ∧
        (∃ fuel s ps, ValidSigned w D s ps ∧ signedInt w D s ps = (absRun p t w).pos ∧
          evalCFExpr (simBody p Q D hD L) fuel (posSignBody p Q D) (.cons w (envOfFn D ts)) = some s ∧
          ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) fuel (posDigBody p Q D k)
            (.cons w (envOfFn D ts)) = some (ps k)) ∧
        (∀ (s₀ : Bool) (ps₀ : Fin D → Word), ValidSigned w D s₀ ps₀ →
          ∃ fuel,
            evalCFExpr (simBody p Q D hD L) fuel (tapeBitBody p Q D hD false)
              (.cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D ts ps₀)))) =
              some ((absRun p t w).tape (signedInt w D s₀ ps₀)).isSome ∧
            evalCFExpr (simBody p Q D hD L) fuel (tapeBitBody p Q D hD true)
              (.cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D ts ps₀)))) =
              some ((absRun p t w).tape (signedInt w D s₀ ps₀) == some true))) := by
  intro t ht
  induction t with
  | zero =>
      intro ts hts _
      have hz := evalCFExpr_cfIsZeroCtr p Q D hD L (.cons w (envOfFn D ts)) 1
        cfStateW cfStateD w ts rfl (fun k => (evalCFExpr_cfStateVars _ w ts 0).2 k)
      rcases hz with ⟨Fz, hFz⟩
      have hzero : ∀ k : Fin D, (ts k).length = w.length := (validCtr_eq_zero_iff hts).mpr ‹_›
      refine ⟨fun j => ⟨Fz + 2, ?_⟩, ⟨Fz + 2, true, fun _ => w, ⟨fun _ => ⟨0, by omega, rfl⟩,
          fun h => by cases h⟩, ?_, ?_, fun k => ?_⟩, fun s₀ ps₀ hps₀ => ?_⟩
      · have hFz' := evalCFExpr_fuel_mono (simBody p Q D hD L) Fz (Fz + 1) (by omega) _ _ _ hFz
        dsimp only [stateBitBody]
        rw [evalCFExpr_ite, hFz']
        simp [hzero, absRun, absInit, evalCFExpr_boolLit]
      · dsimp only [signedInt, absRun, absInit]
        have hz0 : evalCtr w D (fun _ => w) = 0 :=
          (validCtr_eq_zero_iff (fun _ => ⟨0, by omega, rfl⟩)).mp (fun _ => rfl)
        rw [hz0]
        rfl
      · have hFz' := evalCFExpr_fuel_mono (simBody p Q D hD L) Fz (Fz + 1) (by omega) _ _ _ hFz
        dsimp only [posSignBody]
        rw [evalCFExpr_ite, hFz']
        simp [hzero, evalCFExpr_boolLit]
      · have hFz' := evalCFExpr_fuel_mono (simBody p Q D hD L) Fz (Fz + 1) (by omega) _ _ _ hFz
        dsimp only [posDigBody]
        rw [evalCFExpr_ite, hFz']
        simp [hzero]; rfl
      · have htv := evalCFExpr_cfTapeVars (simBody p Q D hD L) w s₀ ts ps₀ 0
        rcases evalCFExpr_cfIsZeroCtr p Q D hD L _ 1 cfTapeW cfTapeT w ts htv.1 htv.2.2.1 with ⟨Fzt, hFzt⟩
        have hhi : ∀ j : Fin (D - 1), ∃ f, evalCFExpr (simBody p Q D hD L) f
            (cfSameLenExpr cfTapeW (cfTapeP ⟨j.1 + 1, by omega⟩))
            (.cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D ts ps₀)))) =
            some (decide (w.length = (ps₀ ⟨j.1 + 1, by omega⟩).length)) := fun j =>
          evalCFExpr_call_sameLen p Q D hD L _ 1 _ _ w _ htv.1 (htv.2.2.2 ⟨j.1 + 1, by omega⟩)
        rcases fin_exists_fuel (fun f (j : Fin (D - 1)) => evalCFExpr (simBody p Q D hD L) f
            (cfSameLenExpr cfTapeW (cfTapeP ⟨j.1 + 1, by omega⟩))
            (.cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D ts ps₀)))) =
            some (decide (w.length = (ps₀ ⟨j.1 + 1, by omega⟩).length)))
            (fun f₁ f₂ j hle he => evalCFExpr_fuel_mono _ f₁ f₂ hle _ _ _ he) (D - 1) (fun x => x) hhi with
          ⟨Fhi, hFhi⟩
        have hhiAnd := evalCFExpr_cfAnd (simBody p Q D hD L)
          (.cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D ts ps₀)))) Fhi
          ((List.finRange (D - 1)).map fun j => cfSameLenExpr cfTapeW (cfTapeP ⟨j.1 + 1, by omega⟩))
          ((List.finRange (D - 1)).map fun j => decide (w.length = (ps₀ ⟨j.1 + 1, by omega⟩).length))
          (by simp) (fun i => by
            have hi : i.1 < D - 1 := by simpa using i.2
            simpa using hFhi ⟨i.1, hi⟩)
        let F := max Fzt (Fhi + D + 2) + 5
        refine ⟨F, ?_, ?_⟩
        · dsimp only [tapeBitBody]
          have hFzt' := evalCFExpr_fuel_mono _ Fzt (F - 1) (by omega) _ _ _ hFzt
          have hhi' := evalCFExpr_fuel_mono (simBody p Q D hD L) _ (F - 3) (by simp [F]; omega) _ _ _ hhiAnd
          change evalCFExpr _ ((F - 1) + 1) _ _ = _
          rw [evalCFExpr_ite, hFzt']
          have hzero' : decide (∀ k : Fin D, (ts k).length = w.length) = true := decide_eq_true hzero
          simp only [hzero', Option.bind_some, ↓reduceIte]
          change evalCFExpr _ ((F - 2) + 1) _ _ = _
          rw [evalCFExpr_ite]
          have hs' := evalCFExpr_fuel_mono _ 1 (F - 2) (by omega) _ _ _ htv.2.1
          rw [hs']
          cases s₀ with
          | false =>
              have hneg : signedInt w D false ps₀ < 0 := by
                have hpos0 := hps₀.2 rfl
                simp only [signedInt, Bool.false_eq_true, ↓reduceIte]
                omega
              have hsub2 : F - 2 = (F - 3) + 1 := by omega
              rw [hsub2, evalCFExpr_boolLit]
              have hnot_nonneg :
                  ¬ (0 ≤ signedInt w D false ps₀ ∧ signedInt w D false ps₀ < (w.length : Int)) := by omega
              simp [absRun, absInit, hnot_nonneg]
          | true =>
              change evalCFExpr _ ((F - 3) + 1) _ _ = _
              rw [evalCFExpr_ite, hhi']
              dsimp only [Option.bind_some]
              rcases hps₀.1 ⟨0, by omega⟩ with ⟨d0, hd0, h0eq⟩
              have hd0_val : evalDig w (ps₀ ⟨0, by omega⟩) = d0 := by
                dsimp [evalDig]; rw [h0eq, List.length_drop]; omega
              by_cases hhiAll : ∀ j : Fin (D - 1), (ps₀ ⟨j.1 + 1, by omega⟩).length = w.length
              · have hsuccZero : evalCtr w (D - 1) (fun j => ps₀ ⟨j.1 + 1, by omega⟩) = 0 := by
                  rw [← validCtr_eq_zero_iff (fun j => hps₀.1 ⟨j.1 + 1, by omega⟩)]
                  exact hhiAll
                have hposEq : evalCtr w D ps₀ = d0 := by
                  obtain ⟨D', hDeq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
                  subst hDeq
                  dsimp only [evalCtr]
                  change evalDig w (ps₀ ⟨0, by omega⟩) + _ = d0
                  rw [hd0_val]
                  have heq0 : evalCtr w D' (fun k => ps₀ k.succ) = 0 := by
                    rw [show (fun k : Fin D' => ps₀ k.succ) = (fun j : Fin D' => ps₀ ⟨j.1 + 1, by omega⟩) from rfl]
                    simpa only [Nat.succ_sub_one] using hsuccZero
                  rw [heq0]; simp
                have hall : ((List.finRange (D - 1)).map fun j =>
                    decide (w.length = (ps₀ ⟨j.1 + 1, by omega⟩).length)).all id = true := by
                  simp only [List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_def, id_eq,
                    decide_eq_true_eq, true_implies]
                  intro j; exact (hhiAll j).symm
                have hsub3 : F - 3 = (F - 4) + 1 := by omega
                have hbd : 0 ≤ (d0 : Int) ∧ (d0 : Int) < w.length := by omega
                simp [hall, absRun, absInit, signedInt, hposEq, hbd, hsub3, evalCFExpr_boolLit]
              · have hsuccPos : 0 < evalCtr w (D - 1) (fun j => ps₀ ⟨j.1 + 1, by omega⟩) := by
                  by_contra hc
                  have hz0 : evalCtr w (D - 1) (fun j => ps₀ ⟨j.1 + 1, by omega⟩) = 0 := by omega
                  rw [← validCtr_eq_zero_iff (fun j => hps₀.1 ⟨j.1 + 1, by omega⟩)] at hz0
                  exact hhiAll hz0
                have hposGe : w.length ≤ evalCtr w D ps₀ := by
                  obtain ⟨D', hDeq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
                  subst hDeq
                  dsimp only [evalCtr]
                  have hc : 1 ≤ evalCtr w D' (fun k => ps₀ k.succ) := by
                    rw [show (fun k : Fin D' => ps₀ k.succ) = (fun j : Fin D' => ps₀ ⟨j.1 + 1, by omega⟩) from rfl]
                    rw [Nat.succ_le_iff]
                    simpa only [Nat.succ_sub_one] using hsuccPos
                  nlinarith
                have hall : ((List.finRange (D - 1)).map fun j =>
                    decide (w.length = (ps₀ ⟨j.1 + 1, by omega⟩).length)).all id = false := by
                  rw [Bool.eq_false_iff]
                  intro h
                  simp only [List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_def, id_eq,
                    decide_eq_true_eq, true_implies] at h
                  exact hhiAll (fun j => (h j).symm)
                have hsub3 : F - 3 = (F - 4) + 1 := by omega
                have hlt_false : ¬ (evalCtr w D ps₀ < w.length) := not_lt_of_ge hposGe
                simp [hall, absRun, absInit, signedInt, hlt_false, hsub3, evalCFExpr_boolLit]
        · dsimp only [tapeBitBody]
          have hFzt' := evalCFExpr_fuel_mono _ Fzt (F - 1) (by omega) _ _ _ hFzt
          have hhi' := evalCFExpr_fuel_mono (simBody p Q D hD L) _ (F - 3) (by simp [F]; omega) _ _ _ hhiAnd
          change evalCFExpr _ ((F - 1) + 1) _ _ = _
          rw [evalCFExpr_ite, hFzt']
          have hzero' : decide (∀ k : Fin D, (ts k).length = w.length) = true := decide_eq_true hzero
          simp only [hzero', Option.bind_some, ↓reduceIte]
          change evalCFExpr _ ((F - 2) + 1) _ _ = _
          rw [evalCFExpr_ite]
          have hs' := evalCFExpr_fuel_mono _ 1 (F - 2) (by omega) _ _ _ htv.2.1
          rw [hs']
          cases s₀ with
          | false =>
              have hneg : signedInt w D false ps₀ < 0 := by
                have hpos0 := hps₀.2 rfl
                simp only [signedInt, Bool.false_eq_true, ↓reduceIte]
                omega
              have hsub2 : F - 2 = (F - 3) + 1 := by omega
              rw [hsub2, evalCFExpr_boolLit]
              have hnot_nonneg :
                  ¬ (0 ≤ signedInt w D false ps₀ ∧ signedInt w D false ps₀ < (w.length : Int)) := by omega
              simp [absRun, absInit, hnot_nonneg]
          | true =>
              change evalCFExpr _ ((F - 3) + 1) _ _ = _
              rw [evalCFExpr_ite, hhi']
              dsimp only [Option.bind_some]
              rcases hps₀.1 ⟨0, by omega⟩ with ⟨d0, hd0, h0eq⟩
              have hd0_val : evalDig w (ps₀ ⟨0, by omega⟩) = d0 := by
                dsimp [evalDig]; rw [h0eq, List.length_drop]; omega
              by_cases hhiAll : ∀ j : Fin (D - 1), (ps₀ ⟨j.1 + 1, by omega⟩).length = w.length
              · have hsuccZero : evalCtr w (D - 1) (fun j => ps₀ ⟨j.1 + 1, by omega⟩) = 0 := by
                  rw [← validCtr_eq_zero_iff (fun j => hps₀.1 ⟨j.1 + 1, by omega⟩)]
                  exact hhiAll
                have hposEq : evalCtr w D ps₀ = d0 := by
                  obtain ⟨D', hDeq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
                  subst hDeq
                  dsimp only [evalCtr]
                  change evalDig w (ps₀ ⟨0, by omega⟩) + _ = d0
                  rw [hd0_val]
                  have heq0 : evalCtr w D' (fun k => ps₀ k.succ) = 0 := by
                    rw [show (fun k : Fin D' => ps₀ k.succ) = (fun j : Fin D' => ps₀ ⟨j.1 + 1, by omega⟩) from rfl]
                    simpa only [Nat.succ_sub_one] using hsuccZero
                  rw [heq0]; simp
                have hall : ((List.finRange (D - 1)).map fun j =>
                    decide (w.length = (ps₀ ⟨j.1 + 1, by omega⟩).length)).all id = true := by
                  simp only [List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_def, id_eq,
                    decide_eq_true_eq, true_implies]
                  intro j; exact (hhiAll j).symm
                have hhd : evalCFExpr (simBody p Q D hD L) (F - 4)
                    (.hd (cfTapeP ⟨0, by omega⟩))
                    (.cons w (.cons true (envOfFn (D + D) (tapeEnvFn D ts ps₀)))) =
                    some (w.getD d0 false) := by
                  have hp0 := evalCFExpr_fuel_mono _ 1 (F - 5) (by omega) _ _ _ (htv.2.2.2 ⟨0, by omega⟩)
                  change evalCFExpr _ ((F - 5) + 1) (.hd _) _ = _
                  rw [evalCFExpr_hd, hp0, h0eq]
                  simp
                have hhd' := evalCFExpr_fuel_mono _ (F - 4) (F - 3) (by omega) _ _ _ hhd
                have hto : ((d0 : Int)).toNat = d0 := by omega
                have hbd : 0 ≤ (d0 : Int) ∧ (d0 : Int) < w.length := by omega
                simp [hall, absRun, absInit, signedInt, hposEq, hbd, hto, hhd']
              · have hsuccPos : 0 < evalCtr w (D - 1) (fun j => ps₀ ⟨j.1 + 1, by omega⟩) := by
                  by_contra hc
                  have hz0 : evalCtr w (D - 1) (fun j => ps₀ ⟨j.1 + 1, by omega⟩) = 0 := by omega
                  rw [← validCtr_eq_zero_iff (fun j => hps₀.1 ⟨j.1 + 1, by omega⟩)] at hz0
                  exact hhiAll hz0
                have hposGe : w.length ≤ evalCtr w D ps₀ := by
                  obtain ⟨D', hDeq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
                  subst hDeq
                  dsimp only [evalCtr]
                  have hc : 1 ≤ evalCtr w D' (fun k => ps₀ k.succ) := by
                    rw [show (fun k : Fin D' => ps₀ k.succ) = (fun j : Fin D' => ps₀ ⟨j.1 + 1, by omega⟩) from rfl]
                    rw [Nat.succ_le_iff]
                    simpa only [Nat.succ_sub_one] using hsuccPos
                  nlinarith
                have hall : ((List.finRange (D - 1)).map fun j =>
                    decide (w.length = (ps₀ ⟨j.1 + 1, by omega⟩).length)).all id = false := by
                  rw [Bool.eq_false_iff]
                  intro h
                  simp only [List.all_map, List.all_eq_true, List.mem_finRange, Function.comp_def, id_eq,
                    decide_eq_true_eq, true_implies] at h
                  exact hhiAll (fun j => (h j).symm)
                have hsub3 : F - 3 = (F - 4) + 1 := by omega
                have hlt_false : ¬ (evalCtr w D ps₀ < w.length) := not_lt_of_ge hposGe
                simp [hall, absRun, absInit, signedInt, hlt_false, hsub3, evalCFExpr_boolLit]
  | succ t ih =>
      intro ts hts hts_val
      have ih_t := ih (by omega) (decCtrDig w D ts) (validCtr_decCtrDig hn hts)
        (by rw [evalCtr_decCtrDig w hn hts (by omega), hts_val]; simp)
      rcases ih_t with ⟨ih_q, ih_pos, ih_tape⟩
      rcases fin_exists_fuel (fun f j => evalCFExpr (simBody p Q D hD L) f (stateBitBody p Q D j)
          (.cons w (envOfFn D (decCtrDig w D ts))) = some (Nat.testBit (absRun p t w).state j.1))
          (fun f₁ f₂ j hle he => evalCFExpr_fuel_mono _ f₁ f₂ hle _ _ _ he) Q (fun x => x) ih_q with ⟨Fq, hFq⟩
      rcases ih_pos with ⟨Fp, s', ps', hvs', hpos', hs', hps'⟩
      rcases ih_tape s' ps' hvs' with ⟨Ft, hFt0, hFt1⟩
      have hnot0 : ¬ (∀ k : Fin D, (ts k).length = w.length) := by
        rw [validCtr_eq_zero_iff hts]; omega
      let a := absRun p t w
      let sym := a.tape a.pos
      have hsym_eq : sym = a.tape (signedInt w D s' ps') := by rw [hpos']
      have hq_lt : a.state < 2 ^ Q := lt_trans (absRun_state_lt p hp w t) hQ
      have hpos_lt : evalCtr w D ps' + 1 < w.length ^ D := by
        have hnat := absRun_pos_bound p w t
        have habs : Int.natAbs (signedInt w D s' ps') = evalCtr w D ps' := by
          dsimp only [signedInt]; cases s' <;> simp
        rw [← hpos'] at hnat
        omega
      have hleft := moveLeft_spec hn hvs' hpos_lt
      have hright := moveRight_spec hn hvs' hpos_lt
      -- Helper to evaluate state-ctx calls at t'
      have mkDecState : ∀ {Γ : List CFBaseTy} (ρ : CFEnv Γ) (wExpr : CFExpr (simSig Q D) Γ .word)
          (tsExpr : Fin D → CFExpr (simSig Q D) Γ .word) (fIn : Nat),
          evalCFExpr (simBody p Q D hD L) fIn wExpr ρ = some w →
          (∀ k, evalCFExpr (simBody p Q D hD L) fIn (tsExpr k) ρ = some (ts k)) →
          ∃ F',
            (∀ j : Fin Q, evalCFExpr (simBody p Q D hD L) F'
              (cfCallStateBit j (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))) ρ =
              some (Nat.testBit a.state j.1)) ∧
            evalCFExpr (simBody p Q D hD L) F'
              (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))) ρ =
              some s' ∧
            (∀ k : Fin D, evalCFExpr (simBody p Q D hD L) F'
              (cfCallPosDig k (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))) ρ =
              some (ps' k)) ∧
            evalCFExpr (simBody p Q D hD L) F'
              (cfCall (idxTape0 Q D) rfl rfl (mkTapeArgs wExpr
                (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k)))
                (fun k => cfDecDig wExpr tsExpr k)
                (fun k => cfCallPosDig k (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))))) ρ =
              some sym.isSome ∧
            evalCFExpr (simBody p Q D hD L) F'
              (cfCall (idxTape1 Q D) rfl rfl (mkTapeArgs wExpr
                (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k)))
                (fun k => cfDecDig wExpr tsExpr k)
                (fun k => cfCallPosDig k (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))))) ρ =
              some (sym == some true) := by
        intro Γ ρ wExpr tsExpr fIn hwIn htsIn
        rcases evalCFExpr_cfDecDig p Q D hD L ρ fIn wExpr tsExpr w hn ts hts hwIn htsIn with ⟨Fd, hFd⟩
        let F1 := max fIn (max Fd (max Fq (max Fp Ft)))
        have hw1 := evalCFExpr_fuel_mono _ fIn F1 (by omega) _ _ _ hwIn
        have hFd1 := fun k => evalCFExpr_fuel_mono _ Fd F1 (by omega) _ _ _ (hFd k)
        have hFq1 := fun j => evalCFExpr_fuel_mono _ Fq F1 (by omega) _ _ _ (hFq j)
        have hs1' := evalCFExpr_fuel_mono _ Fp F1 (by omega) _ _ _ hs'
        have hps1' := fun k => evalCFExpr_fuel_mono _ Fp F1 (by omega) _ _ _ (hps' k)
        have ht0' := evalCFExpr_fuel_mono _ Ft F1 (by omega) _ _ _ hFt0
        have ht1' := evalCFExpr_fuel_mono _ Ft F1 (by omega) _ _ _ hFt1
        have hqC : ∀ j : Fin Q, evalCFExpr (simBody p Q D hD L) (F1 + D + 3)
            (cfCallStateBit j (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))) ρ =
            some (Nat.testBit a.state j.1) := fun j =>
          evalCFExpr_call_stateBit p Q D hD L ρ F1 wExpr _ w _ j _ hw1 hFd1 (hFq1 j)
        have hsC : evalCFExpr (simBody p Q D hD L) (F1 + D + 3)
            (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))) ρ =
            some s' := by
          have ha : evalCFArgs (simBody p Q D hD L) (F1 + D + 2)
              (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k)) ρ =
              some (.cons w (envOfFn D (decCtrDig w D ts))) := by
            dsimp only [mkStateArgs]
            rw [evalCFArgs_cons, evalCFExpr_fuel_mono _ F1 (F1 + D + 1) (by omega) _ _ _ hw1,
              evalCFArgs_mkRepArgs _ ρ F1 D _ _ hFd1]
            rfl
          have hb : evalCFExpr (simBody p Q D hD L) (F1 + D + 2)
              ((simBody p Q D hD L) (idxPosSign Q D)) (.cons w (envOfFn D (decCtrDig w D ts))) =
              some s' := by
            have hbody : (simBody p Q D hD L) (idxPosSign Q D) = posSignBody p Q D := rfl
            rw [hbody]
            exact evalCFExpr_fuel_mono _ F1 (F1 + D + 2) (by omega) _ _ _ hs1'
          exact evalCFExpr_cfCall _ (F1 + D + 2) (idxPosSign Q D) rfl rfl _ ρ ha hb
        have hpC : ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) (F1 + D + 3)
            (cfCallPosDig k (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))) ρ =
            some (ps' k) := fun k =>
          evalCFExpr_call_posDig p Q D hD L ρ F1 wExpr _ w _ k _ hw1 hFd1 (hps1' k)
        let F2 := F1 + D + 3
        have hTapeArgs : evalCFArgs (simBody p Q D hD L) (F2 + (D + D) + 3)
            (mkTapeArgs wExpr
              (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k)))
              (fun k => cfDecDig wExpr tsExpr k)
              (fun k => cfCallPosDig k (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k)))) ρ =
            some (.cons w (.cons s' (envOfFn (D + D) (tapeEnvFn D (decCtrDig w D ts) ps')))) := by
          have hw2 := evalCFExpr_fuel_mono _ F1 (F2 + (D + D) + 2) (by omega) _ _ _ hw1
          have hs2 := evalCFExpr_fuel_mono _ F2 (F2 + (D + D) + 1) (by omega) _ _ _ hsC
          have hrep := evalCFArgs_mkRepArgs (simBody p Q D hD L) ρ F2 (D + D)
            (fun i => if h : i.1 < D then cfDecDig wExpr tsExpr ⟨i.1, h⟩
              else cfCallPosDig ⟨i.1 - D, by omega⟩
                (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k)))
            (tapeEnvFn D (decCtrDig w D ts) ps') (fun i => by
              dsimp only [tapeEnvFn]
              split_ifs with hi
              · exact evalCFExpr_fuel_mono _ F1 F2 (by omega) _ _ _ (hFd1 ⟨i.1, hi⟩)
              · exact hpC ⟨i.1 - D, by omega⟩)
          dsimp only [mkTapeArgs]
          rw [evalCFArgs_cons, hw2]; dsimp only [Option.bind_some]
          rw [evalCFArgs_cons, hs2]; dsimp only [Option.bind_some]
          rw [hrep]; rfl
        have ht0C : evalCFExpr (simBody p Q D hD L) (F2 + (D + D) + 4)
            (cfCall (idxTape0 Q D) rfl rfl
              (mkTapeArgs wExpr
                (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k)))
                (fun k => cfDecDig wExpr tsExpr k)
                (fun k => cfCallPosDig k (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))))) ρ =
            some sym.isSome := by
          have hb : evalCFExpr (simBody p Q D hD L) (F2 + (D + D) + 3)
              ((simBody p Q D hD L) (idxTape0 Q D))
              (.cons w (.cons s' (envOfFn (D + D) (tapeEnvFn D (decCtrDig w D ts) ps')))) = some sym.isSome := by
            have hbody : (simBody p Q D hD L) (idxTape0 Q D) = tapeBitBody p Q D hD false := rfl
            rw [hbody, hsym_eq]
            exact evalCFExpr_fuel_mono _ F1 (F2 + (D + D) + 3) (by omega) _ _ _ ht0'
          exact evalCFExpr_cfCall _ (F2 + (D + D) + 3) (idxTape0 Q D) rfl rfl _ ρ hTapeArgs hb
        have ht1C : evalCFExpr (simBody p Q D hD L) (F2 + (D + D) + 4)
            (cfCall (idxTape1 Q D) rfl rfl
              (mkTapeArgs wExpr
                (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k)))
                (fun k => cfDecDig wExpr tsExpr k)
                (fun k => cfCallPosDig k (mkStateArgs wExpr (fun k => cfDecDig wExpr tsExpr k))))) ρ =
            some (sym == some true) := by
          have hb : evalCFExpr (simBody p Q D hD L) (F2 + (D + D) + 3)
              ((simBody p Q D hD L) (idxTape1 Q D))
              (.cons w (.cons s' (envOfFn (D + D) (tapeEnvFn D (decCtrDig w D ts) ps')))) =
                some (sym == some true) := by
            have hbody : (simBody p Q D hD L) (idxTape1 Q D) = tapeBitBody p Q D hD true := rfl
            rw [hbody, hsym_eq]
            exact evalCFExpr_fuel_mono _ F1 (F2 + (D + D) + 3) (by omega) _ _ _ ht1'
          exact evalCFExpr_cfCall _ (F2 + (D + D) + 3) (idxTape1 Q D) rfl rfl _ ρ hTapeArgs hb
        exact ⟨F2 + (D + D) + 4,
          fun j => evalCFExpr_fuel_mono _ F2 _ (by omega) _ _ _ (hqC j),
          evalCFExpr_fuel_mono _ F2 _ (by omega) _ _ _ hsC,
          fun k => evalCFExpr_fuel_mono _ F2 _ (by omega) _ _ _ (hpC k),
          ht0C, ht1C⟩
      -- Now prove parts (1), (2), (3) for (t + 1)
      have hSv := evalCFExpr_cfStateVars (simBody p Q D hD L) w ts 0
      rcases evalCFExpr_cfIsZeroCtr p Q D hD L (.cons w (envOfFn D ts)) 1
        cfStateW cfStateD w ts hSv.1 hSv.2 with ⟨Fzs, hFzs⟩
      rcases mkDecState (.cons w (envOfFn D ts)) cfStateW cfStateD 1 hSv.1 hSv.2 with
        ⟨Fds, hds_q, hds_s, hds_p, hds_t0, hds_t1⟩
      let Fds1 := max Fds 1
      have hmoveL := evalCFExpr_cfMoveLeft p Q D hD L (.cons w (envOfFn D ts)) Fds1
        cfStateW _ _ w hn s' ps' hvs'.1 (evalCFExpr_fuel_mono _ 1 Fds1 (by omega) _ _ _ hSv.1)
        (evalCFExpr_fuel_mono _ Fds Fds1 (le_max_left _ _) _ _ _ hds_s)
        (fun k => evalCFExpr_fuel_mono _ Fds Fds1 (le_max_left _ _) _ _ _ (hds_p k))
      have hmoveR := evalCFExpr_cfMoveRight p Q D hD L (.cons w (envOfFn D ts)) Fds1
        cfStateW _ _ w hn s' ps' hvs'.1 (evalCFExpr_fuel_mono _ 1 Fds1 (by omega) _ _ _ hSv.1)
        (evalCFExpr_fuel_mono _ Fds Fds1 (le_max_left _ _) _ _ _ hds_s)
        (fun k => evalCFExpr_fuel_mono _ Fds Fds1 (le_max_left _ _) _ _ _ (hds_p k))
      rcases hmoveL with ⟨FmL, hFmL_s, hFmL_p⟩
      rcases hmoveR with ⟨FmR, hFmR_s, hFmR_p⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        let F1 := max Fds 1
        let F2 := F1 + Q + 3
        refine ⟨max Fzs (F2 + 1) + 2, ?_⟩
        dsimp only [stateBitBody]
        have hFzs' := evalCFExpr_fuel_mono _ Fzs (max Fzs (F2 + 1) + 1) (by omega) _ _ _ hFzs
        change evalCFExpr _ ((max Fzs (F2 + 1) + 1) + 1) _ _ = _
        rw [evalCFExpr_ite, hFzs']
        simp only [hnot0, decide_false, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
        refine evalCFExpr_fuel_mono _ (F1 + 2 + Q) (max Fzs (F2 + 1) + 1) (by omega) _ _ _ ?_
        refine evalCFExpr_cfSelectNat (Γ := stateTy D) (τ := .bool) (simBody p Q D hD L)
          (.cons w (envOfFn D ts)) (F1 + 2) Q _ (fun j' => Nat.testBit a.state j'.1) _ 0 1
          (Nat.testBit (absRun p (t + 1) w).state j.1) ?_ ?_
        · intro j'; exact evalCFExpr_fuel_mono _ Fds (F1 + 2) (by omega) _ _ _ (hds_q j')
        · have hb : 0 + 1 * bitsToNat (fun j' : Fin Q => Nat.testBit a.state j'.1) = a.state := by
            rw [Nat.zero_add, Nat.one_mul, bitsToNat_natToBits a.state Q hq_lt]
          rw [hb]
          refine evalCFExpr_cfSelectSym (Γ := stateTy D) (τ := .bool) (simBody p Q D hD L)
            (.cons w (envOfFn D ts)) F1 _ _ sym _ (Nat.testBit (absRun p (t + 1) w).state j.1) ?_ ?_ ?_
          · exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ hds_t0
          · exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ hds_t1
          · have hgoal : absRun p (t + 1) w = absStep p a := rfl
            rw [hgoal, absStep_eq_absAction p a]
            cases ha : absAction? p a.state sym with
            | none => exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ (hds_q j)
            | some ins =>
                rcases ins with ⟨q', op⟩
                cases op with
                | zero =>
                    dsimp only [absAction?] at ha
                    cases hlu : BinaryMachine.lookup p a.state sym with
                    | none => rw [hlu] at ha; cases ha
                    | some _ =>
                        rw [hlu] at ha; dsimp only [Option.bind_some] at ha
                        split_ifs at ha with hcond
                        · cases ha; omega
                | succ op1 =>
                    rcases op1 with _ | _ | _ | _ | _ | op6
                    · rw [show F1 = (F1 - 1) + 1 by omega, evalCFExpr_boolLit]; rfl
                    · rw [show F1 = (F1 - 1) + 1 by omega, evalCFExpr_boolLit]; rfl
                    · rw [show F1 = (F1 - 1) + 1 by omega, evalCFExpr_boolLit]; rfl
                    · rw [show F1 = (F1 - 1) + 1 by omega, evalCFExpr_boolLit]; rfl
                    · rw [show F1 = (F1 - 1) + 1 by omega, evalCFExpr_boolLit]; rfl
                    · dsimp only [absAction?] at ha
                      cases hlu : BinaryMachine.lookup p a.state sym with
                      | none => rw [hlu] at ha; cases ha
                      | some _ =>
                          rw [hlu] at ha; dsimp only [Option.bind_some] at ha
                          split_ifs at ha with hcond
                          · cases ha; omega
      · let F1 := max Fds (max FmL FmR)
        let sNext := match absAction? p a.state sym with
          | some (_, 1) => moveLeftSign w D s' ps'
          | some (_, 2) => moveRightSign w D s' ps'
          | _ => s'
        let pNext := match absAction? p a.state sym with
          | some (_, 1) => moveLeftDig w D s' ps'
          | some (_, 2) => moveRightDig w D s' ps'
          | _ => ps'
        have hNextValid : ValidSigned w D sNext pNext ∧ signedInt w D sNext pNext = (absStep p a).pos := by
          rw [absStep_eq_absAction p a]
          dsimp only [sNext, pNext]
          cases ha : absAction? p a.state sym with
          | none => exact ⟨hvs', hpos'⟩
          | some ins =>
              rcases ins with ⟨q', op⟩
              rcases op with _ | _ | _ | _ | _ | _ | _
              · exact ⟨hvs', hpos'⟩
              · simpa [hpos'] using hleft
              · simpa [hpos'] using hright
              · exact ⟨hvs', hpos'⟩
              · exact ⟨hvs', hpos'⟩
              · exact ⟨hvs', hpos'⟩
              · exact ⟨hvs', hpos'⟩
        refine ⟨max Fzs (F1 + 2 + Q) + 2, sNext, pNext, hNextValid.1, hNextValid.2, ?_, ?_⟩
        · dsimp only [posSignBody]
          have hFzs' := evalCFExpr_fuel_mono _ Fzs (max Fzs (F1 + 2 + Q) + 1) (by omega) _ _ _ hFzs
          change evalCFExpr _ ((max Fzs (F1 + 2 + Q) + 1) + 1) _ _ = _
          rw [evalCFExpr_ite, hFzs']
          simp only [hnot0, decide_false, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
          refine evalCFExpr_fuel_mono _ (F1 + 2 + Q) (max Fzs (F1 + 2 + Q) + 1) (by omega) _ _ _ ?_
          refine evalCFExpr_cfSelectNat (Γ := stateTy D) (τ := .bool) (simBody p Q D hD L)
            (.cons w (envOfFn D ts)) (F1 + 2) Q _ (fun j' => Nat.testBit a.state j'.1) _ 0 1 sNext ?_ ?_
          · intro j'; exact evalCFExpr_fuel_mono _ Fds (F1 + 2) (by omega) _ _ _ (hds_q j')
          · have hb : 0 + 1 * bitsToNat (fun j' : Fin Q => Nat.testBit a.state j'.1) = a.state := by
              rw [Nat.zero_add, Nat.one_mul, bitsToNat_natToBits a.state Q hq_lt]
            rw [hb]
            refine evalCFExpr_cfSelectSym (Γ := stateTy D) (τ := .bool) (simBody p Q D hD L)
              (.cons w (envOfFn D ts)) F1 _ _ sym _ sNext ?_ ?_ ?_
            · exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ hds_t0
            · exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ hds_t1
            · dsimp only [sNext]
              cases absAction? p a.state sym with
              | none => exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ hds_s
              | some ins =>
                  rcases ins with ⟨q', op⟩
                  rcases op with _ | _ | _ | _ | _ | _ | _ <;>
                    try exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ hds_s
                  · exact evalCFExpr_fuel_mono _ FmL F1 (by omega) _ _ _ hFmL_s
                  · exact evalCFExpr_fuel_mono _ FmR F1 (by omega) _ _ _ hFmR_s
        · intro k
          dsimp only [posDigBody]
          have hFzs' := evalCFExpr_fuel_mono _ Fzs (max Fzs (F1 + 2 + Q) + 1) (by omega) _ _ _ hFzs
          change evalCFExpr _ ((max Fzs (F1 + 2 + Q) + 1) + 1) _ _ = _
          rw [evalCFExpr_ite, hFzs']
          simp only [hnot0, decide_false, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
          refine evalCFExpr_fuel_mono _ (F1 + 2 + Q) (max Fzs (F1 + 2 + Q) + 1) (by omega) _ _ _ ?_
          refine evalCFExpr_cfSelectNat (Γ := stateTy D) (τ := .word) (simBody p Q D hD L)
            (.cons w (envOfFn D ts)) (F1 + 2) Q _ (fun j' => Nat.testBit a.state j'.1) _ 0 1 (pNext k) ?_ ?_
          · intro j'; exact evalCFExpr_fuel_mono _ Fds (F1 + 2) (by omega) _ _ _ (hds_q j')
          · have hb : 0 + 1 * bitsToNat (fun j' : Fin Q => Nat.testBit a.state j'.1) = a.state := by
              rw [Nat.zero_add, Nat.one_mul, bitsToNat_natToBits a.state Q hq_lt]
            rw [hb]
            refine evalCFExpr_cfSelectSym (Γ := stateTy D) (τ := .word) (simBody p Q D hD L)
              (.cons w (envOfFn D ts)) F1 _ _ sym _ (pNext k) ?_ ?_ ?_
            · exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ hds_t0
            · exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ hds_t1
            · dsimp only [pNext]
              cases absAction? p a.state sym with
              | none => exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ (hds_p k)
              | some ins =>
                  rcases ins with ⟨q', op⟩
                  rcases op with _ | _ | _ | _ | _ | _ | _ <;>
                    try exact evalCFExpr_fuel_mono _ Fds F1 (by omega) _ _ _ (hds_p k)
                  · exact evalCFExpr_fuel_mono _ FmL F1 (by omega) _ _ _ (hFmL_p k)
                  · exact evalCFExpr_fuel_mono _ FmR F1 (by omega) _ _ _ (hFmR_p k)
      · intro s₀ ps₀ hvs₀
        rcases ih_tape s₀ ps₀ hvs₀ with ⟨Fold, hFold0, hFold1⟩
        let ρt : CFEnv (tapeTy D) := .cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D ts ps₀)))
        have hTv := evalCFExpr_cfTapeVars (simBody p Q D hD L) w s₀ ts ps₀ 0
        rcases evalCFExpr_cfIsZeroCtr p Q D hD L ρt 1 cfTapeW cfTapeT w ts hTv.1 hTv.2.2.1 with ⟨Fzt, hFzt⟩
        rcases mkDecState ρt cfTapeW cfTapeT 1 hTv.1 hTv.2.2.1 with
          ⟨Fdt, hdt_q, hdt_s, hdt_p, hdt_t0, hdt_t1⟩
        rcases evalCFExpr_cfDecDig p Q D hD L ρt 1 cfTapeW cfTapeT w hn ts hts hTv.1 hTv.2.2.1 with
          ⟨Fdd, hFdd⟩
        have hOld : ∀ b : Bool, ∃ Fo,
            evalCFExpr (simBody p Q D hD L) Fo
              (cfCall (if b then idxTape1 Q D else idxTape0 Q D) (by cases b <;> rfl)
                (by cases b <;> rfl) (mkTapeArgs cfTapeW cfTapeS (fun k => cfDecDig cfTapeW cfTapeT k) cfTapeP))
              ρt =
              some (if b then (a.tape (signedInt w D s₀ ps₀) == some true)
                else (a.tape (signedInt w D s₀ ps₀)).isSome) := fun b => by
          let Fb := max 1 (max Fdd Fold)
          have hArgs : evalCFArgs (simBody p Q D hD L) (Fb + (D + D) + 3)
              (mkTapeArgs cfTapeW cfTapeS (fun k => cfDecDig cfTapeW cfTapeT k) cfTapeP) ρt =
              some (.cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D (decCtrDig w D ts) ps₀)))) := by
            have hw1 := evalCFExpr_fuel_mono _ 1 (Fb + (D + D) + 2) (by omega) _ _ _ hTv.1
            have hs1 := evalCFExpr_fuel_mono _ 1 (Fb + (D + D) + 1) (by omega) _ _ _ hTv.2.1
            have hrep := evalCFArgs_mkRepArgs (simBody p Q D hD L) ρt Fb (D + D)
              (fun i => if h : i.1 < D then cfDecDig cfTapeW cfTapeT ⟨i.1, h⟩
                else cfTapeP ⟨i.1 - D, by omega⟩)
              (tapeEnvFn D (decCtrDig w D ts) ps₀) (fun i => by
                dsimp only [tapeEnvFn]
                split_ifs with hi
                · exact evalCFExpr_fuel_mono _ Fdd Fb (by omega) _ _ _ (hFdd ⟨i.1, hi⟩)
                · exact evalCFExpr_fuel_mono _ 1 Fb (by omega) _ _ _ (hTv.2.2.2 ⟨i.1 - D, by omega⟩))
            dsimp only [mkTapeArgs]
            rw [evalCFArgs_cons, hw1]; dsimp only [Option.bind_some]
            rw [evalCFArgs_cons, hs1]; dsimp only [Option.bind_some]
            rw [hrep]; rfl
          refine ⟨Fb + (D + D) + 4, ?_⟩
          cases b with
          | false =>
              have hb : evalCFExpr (simBody p Q D hD L) (Fb + (D + D) + 3)
                  ((simBody p Q D hD L) (idxTape0 Q D))
                  (.cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D (decCtrDig w D ts) ps₀)))) =
                  some (a.tape (signedInt w D s₀ ps₀)).isSome := by
                have hbody : (simBody p Q D hD L) (idxTape0 Q D) = tapeBitBody p Q D hD false := rfl
                rw [hbody]
                exact evalCFExpr_fuel_mono _ Fold (Fb + (D + D) + 3) (by omega) _ _ _ hFold0
              exact evalCFExpr_cfCall _ (Fb + (D + D) + 3) (idxTape0 Q D) rfl rfl _ ρt hArgs hb
          | true =>
              have hb : evalCFExpr (simBody p Q D hD L) (Fb + (D + D) + 3)
                  ((simBody p Q D hD L) (idxTape1 Q D))
                  (.cons w (.cons s₀ (envOfFn (D + D) (tapeEnvFn D (decCtrDig w D ts) ps₀)))) =
                  some (a.tape (signedInt w D s₀ ps₀) == some true) := by
                have hbody : (simBody p Q D hD L) (idxTape1 Q D) = tapeBitBody p Q D hD true := rfl
                rw [hbody]
                exact evalCFExpr_fuel_mono _ Fold (Fb + (D + D) + 3) (by omega) _ _ _ hFold1
              exact evalCFExpr_cfCall _ (Fb + (D + D) + 3) (idxTape1 Q D) rfl rfl _ ρt hArgs hb
        rcases hOld false with ⟨Fo0, hFo0⟩
        rcases hOld true with ⟨Fo1, hFo1⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hFo0
        simp only [↓reduceIte] at hFo1
        let hFdt_m := max Fdt 1
        rcases evalCFExpr_cfEqPos p Q D hD L ρt hFdt_m cfTapeS _ cfTapeP _ w s₀ s' ps₀ ps'
          hvs₀.1 hvs'.1 (evalCFExpr_fuel_mono _ 1 hFdt_m (by omega) _ _ _ hTv.2.1)
          (evalCFExpr_fuel_mono _ Fdt hFdt_m (by omega) _ _ _ hdt_s)
          (fun k => evalCFExpr_fuel_mono _ 1 hFdt_m (by omega) _ _ _ (hTv.2.2.2 k))
          (fun k => evalCFExpr_fuel_mono _ Fdt hFdt_m (by omega) _ _ _ (hdt_p k)) with ⟨Feq, hFeq⟩
        have heq_iff : (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) ↔ signedInt w D s₀ ps₀ = a.pos := by
          rw [← hpos']
          constructor
          · rintro ⟨rfl, hp⟩
            have : ps₀ = ps' := funext hp
            subst this; rfl
          · intro heq
            have hctr_eq : evalCtr w D ps₀ = evalCtr w D ps' := by
              dsimp only [signedInt] at heq
              cases s₀ <;> cases s' <;> simp at heq <;> omega
            have hs_eq : s₀ = s' := by
              dsimp only [signedInt] at heq
              cases s₀ with
              | true =>
                  cases s' with
                  | true => rfl
                  | false => have := hvs'.2 rfl; simp at heq; omega
              | false =>
                  cases s' with
                  | true => have := hvs₀.2 rfl; simp at heq; omega
                  | false => rfl
            have hdig_eq : ∀ k : Fin D, ps₀ k = ps' k := by
              suffices hinj : ∀ {M : Nat} {u v : Fin M → Word},
                  ValidCtr w M u → ValidCtr w M v → evalCtr w M u = evalCtr w M v → ∀ k, u k = v k from
                hinj hvs₀.1 hvs'.1 hctr_eq
              intro M
              induction M with
              | zero => intro _ _ _ _ _ k; exact Fin.elim0 k
              | succ M ih =>
                  intro u v hu hv heq k
                  rcases hu 0 with ⟨du, hdu, hu0⟩
                  rcases hv 0 with ⟨dv, hdv, hv0⟩
                  have hedu : evalDig w (u 0) = du := by dsimp [evalDig]; rw [hu0, List.length_drop]; omega
                  have hedv : evalDig w (v 0) = dv := by dsimp [evalDig]; rw [hv0, List.length_drop]; omega
                  dsimp only [evalCtr] at heq
                  rw [hedu, hedv] at heq
                  have hd_eq : du = dv := by
                    have hmod := congrArg (· % w.length) heq
                    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdu,
                      Nat.mod_eq_of_lt hdv] at hmod
                    exact hmod
                  have hr_eq : evalCtr w M (fun k => u k.succ) = evalCtr w M (fun k => v k.succ) := by
                    subst hd_eq
                    have hmul : w.length * evalCtr w M (fun k => u k.succ) =
                        w.length * evalCtr w M (fun k => v k.succ) := by omega
                    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
                  refine Fin.cases ?_ ?_ k
                  · rw [hu0, hv0, hd_eq]
                  · intro k'; exact ih (fun i => hu i.succ) (fun i => hv i.succ) hr_eq k'
            exact ⟨hs_eq, hdig_eq⟩
        let F1 := max Fdt (max Fo0 (max Fo1 Feq))
        refine ⟨max Fzt (F1 + 2 + Q + 2) + 2, ?_, ?_⟩
        · dsimp only [tapeBitBody]
          have hFzt' := evalCFExpr_fuel_mono _ Fzt (max Fzt (F1 + 2 + Q + 2) + 1) (by omega) _ _ _ hFzt
          change evalCFExpr _ ((max Fzt (F1 + 2 + Q + 2) + 1) + 1) _ _ = _
          rw [evalCFExpr_ite, hFzt']
          simp only [hnot0, decide_false, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
          refine evalCFExpr_fuel_mono _ (F1 + 2 + 2 + Q) (max Fzt (F1 + 2 + Q + 2) + 1) (by omega) _ _ _ ?_
          refine evalCFExpr_cfSelectNat (τ := .bool) (simBody p Q D hD L) ρt (F1 + 2 + 2)
            Q _ (fun j' => Nat.testBit a.state j'.1) _ 0 1
            ((absStep p a).tape (signedInt w D s₀ ps₀)).isSome ?_ ?_
          · intro j'; exact evalCFExpr_fuel_mono _ Fdt (F1 + 2 + 2) (by omega) _ _ _ (hdt_q j')
          · have hb : 0 + 1 * bitsToNat (fun j' : Fin Q => Nat.testBit a.state j'.1) = a.state := by
              rw [Nat.zero_add, Nat.one_mul, bitsToNat_natToBits a.state Q hq_lt]
            rw [hb]
            refine evalCFExpr_cfSelectSym (τ := .bool) (simBody p Q D hD L) ρt (F1 + 2)
              _ _ sym _ ((absStep p a).tape (signedInt w D s₀ ps₀)).isSome ?_ ?_ ?_
            · exact evalCFExpr_fuel_mono _ Fdt (F1 + 2) (by omega) _ _ _ hdt_t0
            · exact evalCFExpr_fuel_mono _ Fdt (F1 + 2) (by omega) _ _ _ hdt_t1
            · rw [absStep_eq_absAction p a]
              cases ha : absAction? p a.state sym with
              | none => exact evalCFExpr_fuel_mono _ Fo0 (F1 + 2) (by omega) _ _ _ hFo0
              | some ins =>
                  rcases ins with ⟨q', op⟩
                  rcases op with _ | _ | _ | _ | _ | _ | _ <;>
                    try exact evalCFExpr_fuel_mono _ Fo0 (F1 + 2) (by omega) _ _ _ hFo0
                  · change evalCFExpr _ ((F1 + 1) + 1) (.ite _ (.boolLit false) _) ρt = _
                    rw [evalCFExpr_ite, evalCFExpr_fuel_mono _ Feq (F1 + 1) (by omega) _ _ _ hFeq]
                    dsimp only [Option.bind_some]
                    dsimp
                    by_cases hposEq : signedInt w D s₀ ps₀ = a.pos
                    · have hc : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = true := decide_eq_true (heq_iff.mpr hposEq)
                      simp [hc, hposEq, evalCFExpr_boolLit]
                    · have hne : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = false :=
                        decide_eq_false (fun h => hposEq (heq_iff.mp h))
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, hposEq]
                      exact evalCFExpr_fuel_mono _ Fo0 (F1 + 1) (by omega) _ _ _ hFo0
                  · change evalCFExpr _ ((F1 + 1) + 1) (.ite _ (.boolLit (!false)) _) ρt = _
                    rw [evalCFExpr_ite, evalCFExpr_fuel_mono _ Feq (F1 + 1) (by omega) _ _ _ hFeq]
                    dsimp only [Option.bind_some]
                    dsimp
                    by_cases hposEq : signedInt w D s₀ ps₀ = a.pos
                    · have hc : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = true := decide_eq_true (heq_iff.mpr hposEq)
                      simp [hc, hposEq, evalCFExpr_boolLit]
                    · have hne : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = false :=
                        decide_eq_false (fun h => hposEq (heq_iff.mp h))
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, hposEq]
                      exact evalCFExpr_fuel_mono _ Fo0 (F1 + 1) (by omega) _ _ _ hFo0
                  · change evalCFExpr _ ((F1 + 1) + 1) (.ite _ (.boolLit true) _) ρt = _
                    rw [evalCFExpr_ite, evalCFExpr_fuel_mono _ Feq (F1 + 1) (by omega) _ _ _ hFeq]
                    dsimp only [Option.bind_some]
                    dsimp
                    by_cases hposEq : signedInt w D s₀ ps₀ = a.pos
                    · have hc : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = true := decide_eq_true (heq_iff.mpr hposEq)
                      simp [hc, hposEq, evalCFExpr_boolLit]
                    · have hne : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = false :=
                        decide_eq_false (fun h => hposEq (heq_iff.mp h))
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, hposEq]
                      exact evalCFExpr_fuel_mono _ Fo0 (F1 + 1) (by omega) _ _ _ hFo0
        · dsimp only [tapeBitBody]
          have hFzt' := evalCFExpr_fuel_mono _ Fzt (max Fzt (F1 + 2 + Q + 2) + 1) (by omega) _ _ _ hFzt
          change evalCFExpr _ ((max Fzt (F1 + 2 + Q + 2) + 1) + 1) _ _ = _
          rw [evalCFExpr_ite, hFzt']
          simp only [hnot0, decide_false, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
          refine evalCFExpr_fuel_mono _ (F1 + 2 + 2 + Q) (max Fzt (F1 + 2 + Q + 2) + 1) (by omega) _ _ _ ?_
          refine evalCFExpr_cfSelectNat (τ := .bool) (simBody p Q D hD L) ρt (F1 + 2 + 2)
            Q _ (fun j' => Nat.testBit a.state j'.1) _ 0 1
            ((absStep p a).tape (signedInt w D s₀ ps₀) == some true) ?_ ?_
          · intro j'; exact evalCFExpr_fuel_mono _ Fdt (F1 + 2 + 2) (by omega) _ _ _ (hdt_q j')
          · have hb : 0 + 1 * bitsToNat (fun j' : Fin Q => Nat.testBit a.state j'.1) = a.state := by
              rw [Nat.zero_add, Nat.one_mul, bitsToNat_natToBits a.state Q hq_lt]
            rw [hb]
            refine evalCFExpr_cfSelectSym (τ := .bool) (simBody p Q D hD L) ρt (F1 + 2)
              _ _ sym _ ((absStep p a).tape (signedInt w D s₀ ps₀) == some true) ?_ ?_ ?_
            · exact evalCFExpr_fuel_mono _ Fdt (F1 + 2) (by omega) _ _ _ hdt_t0
            · exact evalCFExpr_fuel_mono _ Fdt (F1 + 2) (by omega) _ _ _ hdt_t1
            · rw [absStep_eq_absAction p a]
              cases ha : absAction? p a.state sym with
              | none => exact evalCFExpr_fuel_mono _ Fo1 (F1 + 2) (by omega) _ _ _ hFo1
              | some ins =>
                  rcases ins with ⟨q', op⟩
                  rcases op with _ | _ | _ | _ | _ | _ | _ <;>
                    try exact evalCFExpr_fuel_mono _ Fo1 (F1 + 2) (by omega) _ _ _ hFo1
                  · change evalCFExpr _ ((F1 + 1) + 1) (.ite _ (.boolLit false) _) ρt = _
                    rw [evalCFExpr_ite, evalCFExpr_fuel_mono _ Feq (F1 + 1) (by omega) _ _ _ hFeq]
                    dsimp only [Option.bind_some]
                    dsimp
                    by_cases hposEq : signedInt w D s₀ ps₀ = a.pos
                    · have hc : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = true := decide_eq_true (heq_iff.mpr hposEq)
                      simp [hc, hposEq, evalCFExpr_boolLit]
                    · have hne : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = false :=
                        decide_eq_false (fun h => hposEq (heq_iff.mp h))
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, hposEq]
                      exact evalCFExpr_fuel_mono _ Fo1 (F1 + 1) (by omega) _ _ _ hFo1
                  · change evalCFExpr _ ((F1 + 1) + 1) (.ite _ (.boolLit (!true)) _) ρt = _
                    rw [evalCFExpr_ite, evalCFExpr_fuel_mono _ Feq (F1 + 1) (by omega) _ _ _ hFeq]
                    dsimp only [Option.bind_some]
                    dsimp
                    by_cases hposEq : signedInt w D s₀ ps₀ = a.pos
                    · have hc : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = true := decide_eq_true (heq_iff.mpr hposEq)
                      simp [hc, hposEq, evalCFExpr_boolLit]
                    · have hne : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = false :=
                        decide_eq_false (fun h => hposEq (heq_iff.mp h))
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, hposEq]
                      exact evalCFExpr_fuel_mono _ Fo1 (F1 + 1) (by omega) _ _ _ hFo1
                  · change evalCFExpr _ ((F1 + 1) + 1) (.ite _ (.boolLit true) _) ρt = _
                    rw [evalCFExpr_ite, evalCFExpr_fuel_mono _ Feq (F1 + 1) (by omega) _ _ _ hFeq]
                    dsimp only [Option.bind_some]
                    dsimp
                    by_cases hposEq : signedInt w D s₀ ps₀ = a.pos
                    · have hc : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = true := decide_eq_true (heq_iff.mpr hposEq)
                      simp [hc, hposEq, evalCFExpr_boolLit]
                    · have hne : decide (s₀ = s' ∧ ∀ k, ps₀ k = ps' k) = false :=
                        decide_eq_false (fun h => hposEq (heq_iff.mp h))
                      simp only [hne, Bool.false_eq_true, ↓reduceIte, hposEq]
                      exact evalCFExpr_fuel_mono _ Fo1 (F1 + 1) (by omega) _ _ _ hFo1

/-- Any polynomial-time `BinaryMachine` language (`ClockedAlternationCore.InBM_P`)
is computable by a first-order `CONS`-free program (`InConsFreeFO`). -/
theorem inBM_P_implies_consFreeFO {L : Word → Bool} (h : ClockedAlternationCore.InBM_P L) :
    InConsFreeFO L := by
  rcases h with ⟨p, ct, kt, hp⟩
  have hp_pos : 0 < p.length := by
    by_contra hc
    have h0 : p.length = 0 := by omega
    have hev := hp []
    rw [bmEvaluate_eq_evaluate, BinaryMachine.evaluate, BinaryMachine.haltOutput] at hev
    have hlu : BinaryMachine.lookup p (BinaryMachine.boundedRun p (ct * (([] : Word).length + 2) ^ kt)
        (BinaryMachine.initial [])).1.1
        (BinaryMachine.boundedRun p (ct * (([] : Word).length + 2) ^ kt)
        (BinaryMachine.initial [])).1.2.2.1 = none := by
      dsimp only [BinaryMachine.lookup]
      have : p[(BinaryMachine.boundedRun p (ct * (([] : Word).length + 2) ^ kt)
          (BinaryMachine.initial [])).1.1]? = none := by
        rw [List.getElem?_eq_none_iff]; omega
      rw [this]; rfl
    rw [hlu] at hev
    cases hev
  let Q := Nat.log2 p.length + 1
  have hQ : p.length < 2 ^ Q := by
    dsimp only [Q]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by omega) p.length
  let D := ct + 2 * kt + 3
  have hD : 2 ≤ D := by omega
  let P := simProg p Q D hD L
  refine ⟨P, fun w => ?_⟩
  by_cases hw : w.length < 2
  · refine ⟨10, ?_⟩
    dsimp only [CFProg.eval, P]
    rw [evalCFExpr_simProg_entry]
    exact evalCFExpr_smallOrMain_small (simBody p Q D hD L) L _ w hw
  · have hn : 2 ≤ w.length := by omega
    have hpoly : ct * (w.length + 2) ^ kt ≤ w.length ^ D - 1 := by
      have := pow_deg_bound (ct := ct) (kt := kt) hn
      dsimp only [D]; omega
    have hevalTmax : BinaryMachine.evaluate p w (w.length ^ D - 1) = some (L w) := by
      rw [← bmEvaluate_eq_evaluate]
      exact bmEvaluate_mono_fuel hpoly (hp w)
    rw [absHaltOutput_eq] at hevalTmax
    let Tmax := w.length ^ D - 1
    have hTmax_lt : Tmax < w.length ^ D := by
      have : 1 ≤ w.length ^ D := Nat.one_le_pow _ _ (by omega)
      dsimp only [Tmax]; omega
    let maxDig := w.drop (w.length - 1)
    let tsMax : Fin D → Word := fun _ => maxDig
    have htsMax_v : ValidCtr w D tsMax := fun _ => ⟨w.length - 1, by omega, rfl⟩
    have htsMax_e : evalCtr w D tsMax = Tmax := evalCtr_max w hn D
    rcases simProg_step_spec p hp_pos Q hQ D hD L w hn Tmax hTmax_lt tsMax htsMax_v htsMax_e with
      ⟨hq, ⟨Fp, s, ps, hvs, hpos, hs, hps⟩, htape⟩
    rcases fin_exists_fuel (fun f j => evalCFExpr (simBody p Q D hD L) f (stateBitBody p Q D j)
        (.cons w (envOfFn D tsMax)) = some (Nat.testBit (absRun p Tmax w).state j.1))
        (fun f₁ f₂ j hle he => evalCFExpr_fuel_mono _ f₁ f₂ hle _ _ _ he) Q (fun x => x) hq with ⟨Fq, hFq⟩
    rcases htape s ps hvs with ⟨Ft, hFt0, hFt1⟩
    rcases evalCFExpr_lastNE_ex p Q D hD L w (by omega) with ⟨Fl, hFl⟩
    have hLastCall : evalCFExpr (simBody p Q D hD L) (Fl + 3)
        (cfLastNEExpr (Γ := [.word]) (.var ⟨0, by simp⟩)) (.cons w .nil) =
        some maxDig := by
      dsimp only [cfLastNEExpr, cfCall]
      change evalCFExpr (simBody p Q D hD L) ((Fl + 2) + 1) _ _ = _
      have hnil : evalCFArgs (simBody p Q D hD L) (Fl + 1) (CFArgs.nil (Γ := [.word])) (.cons w .nil) =
          some .nil := by
        rw [show Fl + 1 = Fl + 1 from rfl, evalCFArgs_nil]
      rw [evalCFExpr_call, show Fl + 2 = (Fl + 1) + 1 by omega, evalCFArgs_cons, evalCFExpr_var, hnil]
      simp only [Option.bind_some, Option.map_some]
      have hbody : (simBody p Q D hD L) (idxLastNE Q D) = lastNEBody Q D := rfl
      rw [hbody]
      change evalCFExpr (simBody p Q D hD L) (Fl + 2) (lastNEBody Q D) (.cons w .nil) = _
      have hFl' := evalCFExpr_fuel_mono _ Fl (Fl + 2) (by omega) _ _ _ hFl
      simpa [maxDig] using hFl'
    let Fb := max (Fl + 3) (max Fq (max Fp Ft))
    have hLastFb := evalCFExpr_fuel_mono _ (Fl + 3) Fb (by omega) _ _ _ hLastCall
    have hWvar : evalCFExpr (simBody p Q D hD L) Fb (.var (Γ := [.word]) ⟨0, by simp⟩) (.cons w .nil) =
        some w := by
      rw [show Fb = (Fb - 1) + 1 by omega, evalCFExpr_var]; rfl
    have hqC : ∀ j : Fin Q, evalCFExpr (simBody p Q D hD L) (Fb + D + 3)
        (cfCallStateBit j (mkStateArgs (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))
        (.cons w .nil) = some (Nat.testBit (absRun p Tmax w).state j.1) := fun j =>
      evalCFExpr_call_stateBit p Q D hD L (.cons w .nil) Fb
        (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩)) w tsMax j _
        hWvar (fun _ => hLastFb) (evalCFExpr_fuel_mono _ Fq Fb (by omega) _ _ _ (hFq j))
    have hsC : evalCFExpr (simBody p Q D hD L) (Fb + D + 3)
        (cfCall (idxPosSign Q D) rfl rfl
          (mkStateArgs (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))
        (.cons w .nil) = some s := by
      have ha : evalCFArgs (simBody p Q D hD L) (Fb + D + 2)
          (mkStateArgs (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩)))
          (.cons w .nil) = some (.cons w (envOfFn D tsMax)) := by
        dsimp only [mkStateArgs]
        rw [evalCFArgs_cons, evalCFExpr_fuel_mono _ Fb (Fb + D + 1) (by omega) _ _ _ hWvar,
          evalCFArgs_mkRepArgs _ _ Fb D _ _ (fun _ => hLastFb)]
        rfl
      have hb : evalCFExpr (simBody p Q D hD L) (Fb + D + 2) ((simBody p Q D hD L) (idxPosSign Q D))
          (.cons w (envOfFn D tsMax)) = some s := by
        have hbody : (simBody p Q D hD L) (idxPosSign Q D) = posSignBody p Q D := rfl
        rw [hbody]
        exact evalCFExpr_fuel_mono _ Fp (Fb + D + 2) (by omega) _ _ _ hs
      exact evalCFExpr_cfCall _ (Fb + D + 2) (idxPosSign Q D) rfl rfl _ _ ha hb
    have hpC : ∀ k : Fin D, evalCFExpr (simBody p Q D hD L) (Fb + D + 3)
        (cfCallPosDig k (mkStateArgs (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))
        (.cons w .nil) = some (ps k) := fun k =>
      evalCFExpr_call_posDig p Q D hD L (.cons w .nil) Fb
        (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩)) w tsMax k _
        hWvar (fun _ => hLastFb) (evalCFExpr_fuel_mono _ Fp Fb (by omega) _ _ _ (hps k))
    let F2 := Fb + D + 3
    have hTapeArgs : evalCFArgs (simBody p Q D hD L) (F2 + (D + D) + 3)
        (mkTapeArgs (.var ⟨0, by simp⟩)
          (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs (.var ⟨0, by simp⟩)
            (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))
          (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))
          (fun k => cfCallPosDig k (mkStateArgs (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩)))))
        (.cons w .nil) =
        some (.cons w (.cons s (envOfFn (D + D) (tapeEnvFn D tsMax ps)))) := by
      have hw2 := evalCFExpr_fuel_mono _ Fb (F2 + (D + D) + 2) (by omega) _ _ _ hWvar
      have hs2 := evalCFExpr_fuel_mono _ F2 (F2 + (D + D) + 1) (by omega) _ _ _ hsC
      have hrep := evalCFArgs_mkRepArgs (simBody p Q D hD L) (.cons w .nil) F2 (D + D)
        (fun i => if h : i.1 < D then cfLastNEExpr (.var ⟨0, by simp⟩)
          else cfCallPosDig ⟨i.1 - D, by omega⟩
            (mkStateArgs (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))
        (tapeEnvFn D tsMax ps) (fun i => by
          dsimp only [tapeEnvFn]
          split_ifs with hi
          · exact evalCFExpr_fuel_mono _ Fb F2 (by omega) _ _ _ hLastFb
          · exact hpC ⟨i.1 - D, by omega⟩)
      dsimp only [mkTapeArgs]
      rw [evalCFArgs_cons, hw2]; dsimp only [Option.bind_some]
      rw [evalCFArgs_cons, hs2]; dsimp only [Option.bind_some]
      rw [hrep]; rfl
    let aFin := absRun p Tmax w
    let symFin := aFin.tape aFin.pos
    have hsym_eq : symFin = aFin.tape (signedInt w D s ps) := by rw [hpos]
    have ht0C : evalCFExpr (simBody p Q D hD L) (F2 + (D + D) + 4)
        (cfCall (idxTape0 Q D) rfl rfl
          (mkTapeArgs (.var ⟨0, by simp⟩)
            (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs (.var ⟨0, by simp⟩)
              (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))
            (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))
            (fun k => cfCallPosDig k (mkStateArgs (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))))
        (.cons w .nil) = some symFin.isSome := by
      have hb : evalCFExpr (simBody p Q D hD L) (F2 + (D + D) + 3) ((simBody p Q D hD L) (idxTape0 Q D))
          (.cons w (.cons s (envOfFn (D + D) (tapeEnvFn D tsMax ps)))) =
          some symFin.isSome := by
        have hbody : (simBody p Q D hD L) (idxTape0 Q D) = tapeBitBody p Q D hD false := rfl
        rw [hbody, hsym_eq]
        exact evalCFExpr_fuel_mono _ Ft (F2 + (D + D) + 3) (by omega) _ _ _ hFt0
      exact evalCFExpr_cfCall _ (F2 + (D + D) + 3) (idxTape0 Q D) rfl rfl _ _ hTapeArgs hb
    have ht1C : evalCFExpr (simBody p Q D hD L) (F2 + (D + D) + 4)
        (cfCall (idxTape1 Q D) rfl rfl
          (mkTapeArgs (.var ⟨0, by simp⟩)
            (cfCall (idxPosSign Q D) rfl rfl (mkStateArgs (.var ⟨0, by simp⟩)
              (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))
            (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))
            (fun k => cfCallPosDig k (mkStateArgs (.var ⟨0, by simp⟩) (fun _ => cfLastNEExpr (.var ⟨0, by simp⟩))))))
        (.cons w .nil) = some (symFin == some true) := by
      have hb : evalCFExpr (simBody p Q D hD L) (F2 + (D + D) + 3) ((simBody p Q D hD L) (idxTape1 Q D))
          (.cons w (.cons s (envOfFn (D + D) (tapeEnvFn D tsMax ps)))) =
          some (symFin == some true) := by
        have hbody : (simBody p Q D hD L) (idxTape1 Q D) = tapeBitBody p Q D hD true := rfl
        rw [hbody, hsym_eq]
        exact evalCFExpr_fuel_mono _ Ft (F2 + (D + D) + 3) (by omega) _ _ _ hFt1
      exact evalCFExpr_cfCall _ (F2 + (D + D) + 3) (idxTape1 Q D) rfl rfl _ _ hTapeArgs hb
    let F3 := F2 + (D + D) + 4
    have hq_lt : aFin.state < 2 ^ Q := lt_trans (absRun_state_lt p hp_pos w Tmax) hQ
    refine ⟨F3 + 2 + Q + 5, ?_⟩
    dsimp only [CFProg.eval, P]
    rw [evalCFExpr_simProg_entry]
    dsimp only [entryMainBody]
    refine evalCFExpr_smallOrMain_large (simBody p Q D hD L) L _ w hn (F3 + 2 + Q) (L w) ?_
    refine evalCFExpr_cfSelectNat (Γ := [.word]) (τ := .bool) (simBody p Q D hD L) (.cons w .nil) (F3 + 2) Q _
      (fun j' => Nat.testBit aFin.state j'.1) _ 0 1 (L w) ?_ ?_
    · intro j'; exact evalCFExpr_fuel_mono _ F2 (F3 + 2) (by omega) _ _ _ (hqC j')
    · have hb : 0 + 1 * bitsToNat (fun j' : Fin Q => Nat.testBit aFin.state j'.1) = aFin.state := by
        rw [Nat.zero_add, Nat.one_mul, bitsToNat_natToBits aFin.state Q hq_lt]
      rw [hb]
      refine evalCFExpr_cfSelectSym (Γ := [.word]) (τ := .bool) (simBody p Q D hD L) (.cons w .nil) F3
        _ _ symFin _ (L w) ?_ ?_ ?_
      · exact ht0C
      · exact ht1C
      · dsimp only [absHaltOutput] at hevalTmax
        change (BinaryMachine.lookup p aFin.state symFin).bind (fun ins => if ins.2 = 0 then symFin else none) =
          some (L w) at hevalTmax
        cases hlu : BinaryMachine.lookup p aFin.state symFin with
        | none => rw [hlu] at hevalTmax; cases hevalTmax
        | some ins =>
            rw [hlu] at hevalTmax
            dsimp only [Option.bind_some] at hevalTmax
            split_ifs at hevalTmax with h0
            · dsimp; rw [h0]; simp only [↓reduceIte]
              cases hsym : symFin with
              | none => rw [hsym] at hevalTmax; cases hevalTmax
              | some b' =>
                  rw [hsym] at hevalTmax; cases hevalTmax
                  rw [show F3 = (F3 - 1) + 1 by omega, evalCFExpr_boolLit]

/-! ## Section 3: Unconditional `CF₁ = P` Equivalence -/

/-- First-order `CONS`-free programs characterize deterministic polynomial time
(`InConsFreeFO L ↔ ClockedAlternationCore.InBM_P L`, Neil D. Jones 2001, Theorem 4). -/
theorem consFreeFO_iff_inBM_P (L : Word → Bool) :
    InConsFreeFO L ↔ ClockedAlternationCore.InBM_P L :=
  ⟨consFreeFO_implies_inBM_P, inBM_P_implies_consFreeFO⟩

/-- First-order `CONS`-free programs characterize deterministic polynomial time
under `SecondOrderBoundedArith.InBM_P`. -/
theorem consFreeFO_iff_secondOrderInBM_P (L : Word → Bool) :
    InConsFreeFO L ↔ SecondOrderBoundedArith.InBM_P L :=
  (consFreeFO_iff_inBM_P L).trans (inBM_P_iff_clockedInBM_P L).symm

end PNP.ConsFreePrograms
