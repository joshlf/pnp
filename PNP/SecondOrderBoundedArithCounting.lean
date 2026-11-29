/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 / MIT license as described in the file LICENSE.
-/
import PNP.SecondOrderBoundedArithCarrySave

/-!
# Cook–Nguyen Classic Counting Theorems in `VTC⁰` (`Parity`, `Majority`, and `PHP`)

This module formalizes the classic counting theorems provable in `VTC⁰` from Cook and Nguyen's
*Logical Foundations of Proof Complexity* (2010, Chapter IX) atop
`PNP.SecondOrderBoundedArithCarrySave`:

1. **Running-Parity Prefix Comprehension (`vtc0_proves_parity_comprehension`):**
   Constructs an explicit syntactic `VTC⁰` proof of `∃Y, IsParityPrefix(X₀, Y)` via width-`1`
   `NUMONES` prefix counting (`mod 2`), contrasting with `v0_cannot_prove_parity_comprehension`.
2. **Majority Witness Comprehension (`vtc0_proves_majority`, `isMajorityWitnessForm_bit_eq`):**
   Constructs an explicit syntactic `VTC⁰` proof computing both `countOnesPrefix X₀ |X₀|` and
   `|X₀|` in `(|X₀| + 2)`-bit binary and deciding `|X₀| ≤ 2 * countOnesPrefix X₀ |X₀|`.
3. **Relational Pigeonhole Principle (`phpSigmaB0Form`, `vtc0_refutes_php`, `vtc0_proves_php`):**
   Constructs an explicit syntactic `VTC⁰` refutation of `PHP^n_{n+1}` via `NUMONES` double-counting
   over the cumulative hole-occupancy table `Z_H` of length `(n + 2) * n`, establishing
   `A_{n+1} + (n + 1) ≤ A_{n+2} ≤ A_{n+1} + n` without exponential-width arithmetic.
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

private theorem rowBV_bitAt (Y : Nat) (r w t : NumTerm) :
    (rowBV Y r w).bitAt t = .mem (.add (.mul r w) t) Y := rfl
private theorem zeroBV_bitAt (t : NumTerm) : zeroBV.bitAt t = .const false := rfl
private theorem oneBV_bitAt (t : NumTerm) : oneBV.bitAt t = .eq t .zero := rfl
private theorem negBV_bitAt (A : BitVecForm) (t : NumTerm) : (negBV A).bitAt t = .neg (A.bitAt t) := rfl
private theorem binSumBV_bitAt (A B : BitVecForm) (t : NumTerm) :
    (binSumBV A B).bitAt t = ((A.bitAt t).xorForm (B.bitAt t)).xorForm (carryForm A B t) := rfl

local macro "v0step" : tactic => `(tactic| (first
  | with_reducible rfl
  | with_reducible_and_instances exact v0InHead
  | assumption
  | refine v0InTail ?_))
local macro "v0lhs1" : tactic => `(tactic| first | exact v0MemNil | refine v0MemCons ?_ ?_)

local macro "v0lhs5" : tactic => `(tactic| (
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
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm,
    rowBV_bitAt, zeroBV_bitAt, oneBV_bitAt, negBV_bitAt, binSumBV_bitAt]
  v0lhs5
  v0lhs5
  v0lhs5
  v0lhs5
  v0lhs5
  v0lhs5
  all_goals (try intro _ _)
  v0step6
  v0step6
  v0step6
  v0step6
  v0step6))

private theorem sameShape_iff {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ B₁ B₂ : SigmaB0Form}
    (hA : SameArithShapeEnv C s₁ s₂ A₁ A₂) (hB : SameArithShapeEnv C s₁ s₂ B₁ B₂) :
    SameArithShapeEnv C s₁ s₂ (A₁.iff B₁) (A₂.iff B₂) := ⟨⟨hA, hB⟩, ⟨hB, hA⟩⟩
private theorem evalSub_atVar (s : Nat → NumTerm) (ρ L : Nat → Nat) (x : Nat) :
    evalSub s ρ L (.var x) = (s x).evalLen ρ L := rfl
private theorem evalSub_add (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) :
    evalSub s ρ L (.add a b) = evalSub s ρ L a + evalSub s ρ L b := rfl
private theorem evalSub_mul (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) :
    evalSub s ρ L (.mul a b) = evalSub s ρ L a * evalSub s ρ L b := rfl
private theorem fresh_gt_of_let {a b c v : Nat} (hab : a ≤ b) (hv : max b c < v) : a < v :=
  Nat.lt_of_le_of_lt hab (Nat.lt_of_le_of_lt (Nat.le_max_left b c) hv)

private def v0BExElimBnd {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (bound : Nat) (mkBody : Nat → SigmaB0Form)
    (hshape : ∀ z, bound < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (mkBody z))
    (hbody : ∀ z, bound < z → V0ExtProof (.lt (.var z) b :: mkBody z :: Γ) Δ) :
    V0ExtProof (.bEx x b φ :: Γ) Δ := by
  let guardB := SigmaB0Form.eq (.var bound) (.var bound)
  refine v0Cut1 guardB
    (v0W (v0ArithTrue guardB rfl fun _ _ => by simp [satArithAtom, guardB]) (by v0m) (by v0m))
    (v0SwapL (.bEx x b φ) guardB (v0BExElim x b φ mkBody
      (fun z hz => by
        have hg1 := lt_of_bQuant_fresh hz
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg1
        exact hshape z (Nat.lt_of_le_of_lt (Nat.le_max_left bound bound)
          (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hg1)))
      fun z hz => by
        have hg1 := lt_of_bQuant_fresh hz
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg1
        exact v0W (hbody z (Nat.lt_of_le_of_lt (Nat.le_max_left bound bound)
            (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hg1)))
          (fun ψ hψ => match hψ with
            | .head _ => .head _
            | .tail _ (.head _) => .tail _ (.head _)
            | .tail _ (.tail _ hG) => .tail _ (.tail _ (.tail _ hG)))
          (fun _ h => h)))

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

private theorem evalSub_id {ρ L : Nat → Nat} (t : NumTerm) : evalSub NumTerm.var ρ L t = t.evalLen ρ L := by
  induction t with
  | zero | one | len _ | var _ => rfl
  | add a b iha ihb => exact congrArg₂ (· + ·) iha ihb
  | mul a b iha ihb => exact congrArg₂ (· * ·) iha ihb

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

private def v0_binEq_both (S₁ S₂ U : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm S₁ U wTerm, binEqForm S₂ U wTerm] [binEqForm S₁ S₂ wTerm] :=
  v0Cut1 (binEqForm U S₂ wTerm) (v0W (v0_binEq_symm S₂ U wTerm) (by v0m) (by v0m))
    (v0W (v0_binEq_trans S₁ U S₂ wTerm) (by v0m) (by v0m))

/-! ## Section 1: Shared `NUMONES` Helpers & Running-Parity Comprehension in `VTC⁰` -/

private abbrev numOnesStepBody (X U : Nat) (wTerm t : NumTerm) : SigmaB0Form :=
  .and
    (.imp (.neg (.mem t X))
      (binEqForm (rowBV U (.add t .one) wTerm) (rowBV U t wTerm) wTerm))
    (.imp (.mem t X)
      (binSuccForm (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm))

private theorem numOnes_step_shape (X U : Nat) (nTerm wTerm t : NumTerm) :
    let iv := max nTerm.maxVar wTerm.maxVar + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var iv t) NumTerm.var
      (numOnesStepBody X U wTerm (.var iv))
      (numOnesStepBody X U wTerm t) := by
  let iv := max nTerm.maxVar wTerm.maxVar + 1
  let s1 := updateEnv NumTerm.var iv t
  have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L wTerm = wTerm.evalLen ρ L := fun ρ L _ =>
    evalSub_upd1_fresh iv (t := wTerm) (by dsimp only [iv]; omega) t ρ L
  have hrow0 := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U (.var iv) t wTerm wTerm
    (fun _ _ _ => by dsimp only [iv, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]) hw
  have hrow1 := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var)
    U (.add (.var iv) .one) (.add t .one) wTerm wTerm
    (fun _ _ _ => by dsimp only [iv, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]) hw
  have hsucc : SameArithShapeEnv [] s1 NumTerm.var
      (binSuccForm (rowBV U (.var iv) wTerm) (rowBV U (.add (.var iv) .one) wTerm) wTerm)
      (binSuccForm (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm) := by
    let k1 := max (max (rowBV U (.var iv) wTerm).boundVar
      (rowBV U (.add (.var iv) .one) wTerm).boundVar) wTerm.maxVar + 1
    let k2 := max (max (rowBV U t wTerm).boundVar
      (rowBV U (.add t .one) wTerm).boundVar) wTerm.maxVar + 1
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
        (.bAll (k1 + 1) (.var k1) ((rowBV U (.var iv) wTerm).bitAt (.var (k1 + 1))))
        (.bAll (k2 + 1) (.var k2) ((rowBV U t wTerm).bitAt (.var (k2 + 1)))) :=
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
  exact ⟨⟨⟨rfl, fun _ _ _ => by dsimp only [iv, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩,
    sameArithShapeEnv_binEq2 hrow1 hrow0 hw⟩,
    ⟨⟨rfl, fun _ _ _ => by dsimp only [iv, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩, hsucc⟩⟩

private def v0_numOnes_base (X U : Nat) (nTerm wTerm : NumTerm) :
    V0ExtProof [numOnesForm X U nTerm wTerm] [binEqForm (rowBV U .zero wTerm) zeroBV wTerm] :=
  v0AndL _ _ (v0W (.ax (binEqForm (rowBV U .zero wTerm) zeroBV wTerm)) (by v0m) (by v0m))

private def v0_numOnes_step_at (X U : Nat) (nTerm wTerm t : NumTerm) :
    V0ExtProof [numOnesForm X U nTerm wTerm, .lt t nTerm] [numOnesStepBody X U wTerm t] := by
  let iv := max nTerm.maxVar wTerm.maxVar + 1
  exact v0AndL (binEqForm (rowBV U .zero wTerm) zeroBV wTerm)
    (.bAll iv nTerm (numOnesStepBody X U wTerm (.var iv)))
    (v0W (v0BAllUse iv nTerm t
      (Γ := [.lt t nTerm, binEqForm (rowBV U .zero wTerm) zeroBV wTerm])
      (Δ := [numOnesStepBody X U wTerm t])
      (numOnesStepBody X U wTerm (.var iv)) (numOnesStepBody X U wTerm t)
      (numOnes_step_shape X U nTerm wTerm t)
      (v0W (.ax (.lt t nTerm)) (by v0m) (by v0m))
      (v0W (.ax (numOnesStepBody X U wTerm t)) (by v0m) (by v0m)))
      (by v0m) (by v0m))

private def v0_numOnes_step_sum (X U : Nat) (nTerm wTerm t : NumTerm) :
    V0ExtProof [numOnesForm X U nTerm wTerm, .lt t nTerm]
      [.and
        (.imp (.neg (.mem t X))
          (binEqForm (rowBV U (.add t .one) wTerm) (rowBV U t wTerm) wTerm))
        (.imp (.mem t X)
          (binEqForm (rowBV U (.add t .one) wTerm) (binSumBV (rowBV U t wTerm) oneBV) wTerm))] :=
  v0Cut1 (numOnesStepBody X U wTerm t) (v0_numOnes_step_at X U nTerm wTerm t)
    (v0Cut1 _ (v0W (v0_binSum_one_iff_succ (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm)
        (by v0m) (by v0m))
      (v0W (buildV0ExtTT (v0EnvOf [.mem t X,
          binEqForm (rowBV U (.add t .one) wTerm) (rowBV U t wTerm) wTerm,
          binSuccForm (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm,
          binEqForm (rowBV U (.add t .one) wTerm) (binSumBV (rowBV U t wTerm) oneBV) wTerm]) 4
        [.and (.imp (.neg (.atom 0)) (.atom 1)) (.imp (.atom 0) (.atom 2)),
         .iff (.atom 2) (.atom 3)]
        [.and (.imp (.neg (.atom 0)) (.atom 1)) (.imp (.atom 0) (.atom 3))] rfl)
        (by dsimp only [numOnesStepBody]; v0m) (by v0m)))

private def v0_binEq_binSucc_congr (A₁ A₂ B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm, binSuccForm A₁ B₁ wTerm]
      [binSuccForm A₂ B₂ wTerm] :=
  v0Cut1 _ (v0W (v0_binSum_one_iff_succ A₁ B₁ wTerm) (by v0m) (by v0m))
    (v0Cut1 (binEqForm B₁ (binSumBV A₁ oneBV) wTerm)
      (v0W (buildV0ExtTT (v0EnvOf [binSuccForm A₁ B₁ wTerm, binEqForm B₁ (binSumBV A₁ oneBV) wTerm]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
      (v0Cut1 (binEqForm B₂ B₁ wTerm) (v0W (v0_binEq_symm B₁ B₂ wTerm) (by v0m) (by v0m))
        (v0Cut1 (binEqForm B₂ (binSumBV A₁ oneBV) wTerm)
          (v0W (v0_binEq_trans B₂ B₁ (binSumBV A₁ oneBV) wTerm) (by v0m) (by v0m))
          (v0Cut1 (binEqForm oneBV oneBV wTerm) (v0W (v0_binEq_refl oneBV wTerm) (by v0m) (by v0m))
            (v0Cut1 (binEqForm (binSumBV A₁ oneBV) (binSumBV A₂ oneBV) wTerm)
              (v0W (v0_binEq_binSum_congr A₁ A₂ oneBV oneBV wTerm) (by v0m) (by v0m))
              (v0Cut1 (binEqForm B₂ (binSumBV A₂ oneBV) wTerm)
                (v0W (v0_binEq_trans B₂ (binSumBV A₁ oneBV) (binSumBV A₂ oneBV) wTerm) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_binSum_one_iff_succ A₂ B₂ wTerm) (by v0m) (by v0m))
                  (v0W (buildV0ExtTT (v0EnvOf [binSuccForm A₂ B₂ wTerm,
                      binEqForm B₂ (binSumBV A₂ oneBV) wTerm]) 2
                    [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0m) (by v0m)))))))))

private def v0_binEq_shift1_congr (A₁ A₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm] [binEqForm (shift1BV A₁) (shift1BV A₂) wTerm] :=
  v0_binEq_intro (shift1BV A₁) (shift1BV A₂) wTerm [binEqForm A₁ A₂ wTerm] [] fun k _ =>
    v0ArithOr (.eq (.var k) .zero) (.lt .zero (.var k)) rfl rfl
      (fun ρ _ => by
        dsimp only [satArithAtom, NumTerm.evalLen]
        by_cases h0 : ρ k = 0; left; exact decide_eq_true h0; right; exact decide_eq_true (by omega))
      (v0Cut1 (.neg ((shift1BV A₁).bitAt (.var k)))
        (.negR _ (v0Cut1 ((shift1BV A₁).bitAt .zero)
          (v0W (v0BitAtEq (shift1BV A₁) (.var k) .zero) (by v0m) (by v0m))
          (v0W (v0_shift1_zero A₁) (by v0m) (by v0m))))
        (v0Cut1 (.neg ((shift1BV A₂).bitAt (.var k)))
          (.negR _ (v0Cut1 ((shift1BV A₂).bitAt .zero)
            (v0W (v0BitAtEq (shift1BV A₂) (.var k) .zero) (by v0m) (by v0m))
            (v0W (v0_shift1_zero A₂) (by v0m) (by v0m))))
          (v0W (buildV0ExtTT (v0EnvOf [(shift1BV A₁).bitAt (.var k), (shift1BV A₂).bitAt (.var k)]) 2
            [.neg (.atom 0), .neg (.atom 1)] [.iff (.atom 0) (.atom 1)] rfl) (by v0m) (by v0m))))
      (v0SubElim .one (.var k) (max A₁.boundVar A₂.boundVar)
        (v0A1 (.lt .zero (.var k)) (.le .one (.var k)) rfl rfl fun _ _ h => h)
        fun u _ =>
          v0Cut1 (.lt (.var u) wTerm)
            (v0A2 (.eq (.var k) (.add .one (.var u))) (.lt (.var k) wTerm) (.lt (.var u) wTerm)
              rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
            (v0Cut1 _ (v0W (v0_shift1_at_one_add A₁ k u) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_shift1_at_one_add A₂ k u) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_binEq_at A₁ A₂ wTerm (.var u)) (by v0m) (by v0m))
                  (v0W (buildV0ExtTT (v0EnvOf [(shift1BV A₁).bitAt (.var k),
                      (shift1BV A₂).bitAt (.var k), A₁.bitAt (.var u), A₂.bitAt (.var u)]) 4
                    [.iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3), .iff (.atom 2) (.atom 3)]
                    [.iff (.atom 0) (.atom 1)] rfl) (by v0m) (by v0m))))))

private def v0_binEq_negBV_congr (B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm B₁ B₂ wTerm] [binEqForm (negBV B₁) (negBV B₂) wTerm] :=
  v0_binEq_intro (negBV B₁) (negBV B₂) wTerm [binEqForm B₁ B₂ wTerm] [] fun z _ =>
    v0Cut1 _ (v0W (v0_binEq_at B₁ B₂ wTerm (.var z)) (by v0m) (by v0m))
      (v0W (buildV0ExtTT (v0EnvOf [B₁.bitAt (.var z), B₂.bitAt (.var z)]) 2
        [.iff (.atom 0) (.atom 1)] [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl) (by v0m) (by v0m))

private def v0_binEq_binLe_congr (A₁ A₂ B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm]
      [(binLeForm A₁ B₁ wTerm).iff (binLeForm A₂ B₂ wTerm)] :=
  v0Cut1 (binEqForm (negBV B₁) (negBV B₂) wTerm)
    (v0W (v0_binEq_negBV_congr B₁ B₂ wTerm) (by v0m) (by v0m))
    (v0Cut1 (.le wTerm wTerm)
      (v0W (v0ArithTrue (.le wTerm wTerm) rfl fun _ _ => by simp [satArithAtom]) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_binEq_carry_congr A₁ A₂ (negBV B₁) (negBV B₂) wTerm wTerm) (by v0m) (by v0m))
        (v0W (buildV0ExtTT (v0EnvOf [carryForm A₁ (negBV B₁) wTerm, carryForm A₂ (negBV B₂) wTerm]) 2
          [.iff (.atom 0) (.atom 1)] [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl)
          (by v0m) (by dsimp only [binLeForm]; v0m))))

private def v0_binLe_congr_left (A₁ A₂ B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binLeForm A₁ B wTerm] [binLeForm A₂ B wTerm] :=
  v0Cut1 (binEqForm B B wTerm) (v0W (v0_binEq_refl B wTerm) (by v0m) (by v0m))
    (v0Cut1 _ (v0W (v0_binEq_binLe_congr A₁ A₂ B B wTerm) (by v0m) (by v0m))
      (v0W (buildV0ExtTT (v0EnvOf [binLeForm A₁ B wTerm, binLeForm A₂ B wTerm]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m)))

private def v0_binLe_congr_right (A B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm B₁ B₂ wTerm, binLeForm A B₁ wTerm] [binLeForm A B₂ wTerm] :=
  v0Cut1 (binEqForm A A wTerm) (v0W (v0_binEq_refl A wTerm) (by v0m) (by v0m))
    (v0Cut1 _ (v0W (v0_binEq_binLe_congr A A B₁ B₂ wTerm) (by v0m) (by v0m))
      (v0W (buildV0ExtTT (v0EnvOf [binLeForm A B₁ wTerm, binLeForm A B₂ wTerm]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m)))

/-! ### 1.1: Running-Parity Prefix Comprehension in `VTC⁰` (`vtc0_proves_parity_comprehension`) -/

private def v0_numOnes_step_bit0 (X Z : Nat) (nTerm t : NumTerm) :
    V0ExtProof [numOnesForm X Z nTerm .one, .lt t nTerm]
      [((rowBV Z (.add t .one) .one).bitAt .zero).iff
        (((rowBV Z t .one).bitAt .zero).xorForm (.mem t X))] :=
  v0Cut1 (.lt .zero .one)
    (v0W (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
      (by v0m) (by v0m))
    (v0Cut1 (oneBV.bitAt .zero)
      (v0W (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) (by v0m) (by v0m))
      (v0Cut1 (.neg (carryForm (rowBV Z t .one) oneBV .zero))
        (v0W (.negR _ (v0_carry_zero (rowBV Z t .one) oneBV)) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_numOnes_step_sum X Z nTerm .one t) (by v0m) (by v0m))
          (v0AndL _ _
            (v0CaseSplit (.mem t X)
              (v0Cut1 (binEqForm (rowBV Z (.add t .one) .one) (binSumBV (rowBV Z t .one) oneBV) .one)
                (v0W (buildV0ExtTT (v0EnvOf [.mem t X,
                    binEqForm (rowBV Z (.add t .one) .one) (binSumBV (rowBV Z t .one) oneBV) .one]) 2
                  [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_binEq_at (rowBV Z (.add t .one) .one)
                    (binSumBV (rowBV Z t .one) oneBV) .one .zero) (by v0m) (by v0m))
                  (v0W (buildV0ExtTT (v0EnvOf [.mem t X,
                      (rowBV Z (.add t .one) .one).bitAt .zero,
                      (rowBV Z t .one).bitAt .zero,
                      oneBV.bitAt .zero,
                      carryForm (rowBV Z t .one) oneBV .zero]) 5
                    [.atom 0, .atom 3, .neg (.atom 4),
                     .iff (.atom 1) (.xorS (.xorS (.atom 2) (.atom 3)) (.atom 4))]
                    [.iff (.atom 1) (.xorS (.atom 2) (.atom 0))] rfl) (by v0m) (by v0m))))
              (v0Cut1 (binEqForm (rowBV Z (.add t .one) .one) (rowBV Z t .one) .one)
                (v0W (buildV0ExtTT (v0EnvOf [.mem t X,
                    binEqForm (rowBV Z (.add t .one) .one) (rowBV Z t .one) .one]) 2
                  [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_binEq_at (rowBV Z (.add t .one) .one)
                    (rowBV Z t .one) .one .zero) (by v0m) (by v0m))
                  (v0W (buildV0ExtTT (v0EnvOf [.mem t X,
                      (rowBV Z (.add t .one) .one).bitAt .zero,
                      (rowBV Z t .one).bitAt .zero]) 3
                    [.neg (.atom 0), .iff (.atom 1) (.atom 2)]
                    [.iff (.atom 1) (.xorS (.atom 2) (.atom 0))] rfl) (by v0m) (by v0m)))))))))

private def compParityPsi : SigmaB0Form :=
  (rowBV 2 (.add (.var 4) .one) .one).bitAt .zero

private def compParityForm : SigmaB0Form :=
  .bAll 4 (.len 0) (.iff (.mem (.var 4) 3) compParityPsi)

private def v0_compParity_at (t : NumTerm) :
    V0ExtProof [compParityForm, .lt t (.len 0)]
      [(SigmaB0Form.mem t 3).iff ((rowBV 2 (.add t .one) .one).bitAt .zero)] :=
  v0BAllUse 4 (.len 0) t
    (.iff (.mem (.var 4) 3) compParityPsi)
    ((SigmaB0Form.mem t 3).iff ((rowBV 2 (.add t .one) .one).bitAt .zero))
    ⟨⟨⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩,
      ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩⟩,
     ⟨⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩,
      ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩⟩⟩
    (v0W (.ax (.lt t (.len 0))) (by v0m) (by v0m))
    (v0W (.ax ((SigmaB0Form.mem t 3).iff ((rowBV 2 (.add t .one) .one).bitAt .zero))) (by v0m) (by v0m))

private def v0_parity_from_numOnes :
    V0ExtProof [compParityForm, numOnesForm 0 2 (.len 0) .one]
      [sigmaB0RenameStr 1 3 isParityPrefixForm] := by
  change V0ExtProof [compParityForm, numOnesForm 0 2 (.len 0) .one]
    [.and
      (.imp (.lt .zero (.len 0)) (.iff (.mem .zero 3) (.mem .zero 0)))
      (.bAll 2 (.len 0)
        (.imp (.lt (.add (.var 2) .one) (.len 0))
          (.iff (.mem (.add (.var 2) .one) 3)
            (.xorForm (.mem (.var 2) 3) (.mem (.add (.var 2) .one) 0)))))]
  refine .andR _ _ (v0ImpR _ _ ?_) ?_
  · exact v0Cut1 (.lt .zero .one)
      (v0W (v0ArithTrue (.lt .zero .one) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
        (by v0m) (by v0m))
      (v0Cut1 (binEqForm (rowBV 2 .zero .one) zeroBV .one)
        (v0W (v0_numOnes_base 0 2 (.len 0) .one) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_at (rowBV 2 .zero .one) zeroBV .one .zero) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_compParity_at .zero) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_numOnes_step_bit0 0 2 (.len 0) .zero) (by v0m) (by v0m))
              (v0W (buildV0ExtTT (v0EnvOf [.mem .zero 3, .mem .zero 0,
                  (rowBV 2 .zero .one).bitAt .zero,
                  (rowBV 2 (.add .zero .one) .one).bitAt .zero]) 4
                [.iff (.atom 2) (.const false),
                 .iff (.atom 0) (.atom 3),
                 .iff (.atom 3) (.xorS (.atom 2) (.atom 1))]
                [.iff (.atom 0) (.atom 1)] rfl) (by v0m) (by v0m))))))
  · exact v0BAllIntro 2 (.len 0) _
      (fun i => .imp (.lt (.add (.var i) .one) (.len 0))
        (.iff (.mem (.add (.var i) .one) 3)
          (.xorForm (.mem (.var i) 3) (.mem (.add (.var i) .one) 0))))
      (fun i _ => by
        have hv : ∀ ρ L, evalSub (updateEnv NumTerm.var 2 (.var i)) ρ L (.var 2) = ρ i :=
          fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
        have hv1 : ∀ ρ L, evalSub (updateEnv NumTerm.var 2 (.var i)) ρ L (.add (.var 2) .one) = ρ i + 1 :=
          fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
        exact ⟨fun ρ L _ => by rw [hv1 ρ L]; rfl,
          ⟨⟨⟨rfl, fun ρ L _ => hv1 ρ L⟩,
            ⟨⟨⟨rfl, fun ρ L _ => hv ρ L⟩, ⟨rfl, fun ρ L _ => hv1 ρ L⟩⟩,
             ⟨⟨rfl, fun ρ L _ => hv ρ L⟩, ⟨rfl, fun ρ L _ => hv1 ρ L⟩⟩⟩⟩,
           ⟨⟨⟨⟨rfl, fun ρ L _ => hv ρ L⟩, ⟨rfl, fun ρ L _ => hv1 ρ L⟩⟩,
             ⟨⟨rfl, fun ρ L _ => hv ρ L⟩, ⟨rfl, fun ρ L _ => hv1 ρ L⟩⟩⟩,
            ⟨rfl, fun ρ L _ => hv1 ρ L⟩⟩⟩⟩)
      (fun i _ =>
        v0ImpR _ _
          (v0Cut1 _ (v0W (v0_compParity_at (.var i)) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_compParity_at (.add (.var i) .one)) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_numOnes_step_bit0 0 2 (.len 0) (.add (.var i) .one)) (by v0m) (by v0m))
                (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) 3, .mem (.add (.var i) .one) 3,
                    .mem (.add (.var i) .one) 0,
                    (rowBV 2 (.add (.var i) .one) .one).bitAt .zero,
                    (rowBV 2 (.add (.add (.var i) .one) .one) .one).bitAt .zero]) 5
                  [.iff (.atom 0) (.atom 3),
                   .iff (.atom 1) (.atom 4),
                   .iff (.atom 4) (.xorS (.atom 3) (.atom 2))]
                  [.iff (.atom 1) (.xorS (.atom 0) (.atom 2))] rfl) (by v0m) (by v0m))))))

/-- **Explicit Syntactic Proof of Running-Parity Comprehension in `VTC⁰` (`Cook–Nguyen 2010, Ch. IX`):**
In stark contrast to `V⁰` (`v0_cannot_prove_parity_comprehension`), `VTC⁰` proves
`∀X₀, ∃Y` (of length `|X₀|`), `IsParityPrefix(X₀, Y)` by applying `NUMONES` at width `1` (`mod 2`)
and comprehending bit `0` of row `i + 1`. -/
def vtc0_proves_parity_comprehension :
    VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm] := by
  let len2 := NumTerm.mul (.add (.len 0) .one) .one
  refine .cutSigmaB1 2 2 len2 (numOnesForm 0 2 (.len 0) .one)
    (fun _ h => (List.not_mem_nil h).elim) rfl
    (fun _ h => (List.not_mem_nil h).elim)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      rfl)
    (Or.inl rfl)
    (.numOnesAx rfl 0 2 (.len 0) .one (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 3 3 (.len 0) compParityForm
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by decide, rfl⟩)
    rfl
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      exact sigmaB0_hasStrVar_of_gt (numOnesForm 0 2 (.len 0) .one) (by
        dsimp only [numOnesForm, binEqForm, binSuccForm, rowBV, zeroBV, SigmaB0Form.iff,
          SigmaB0Form.imp, SigmaB0Form.xorForm, sigmaB0MaxStrVar, numTermMaxStrVar]; omega))
    (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; rfl)
    (Or.inl rfl)
    (.comp 3 (.len 0) compParityPsi 4 (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  exact .exStrRename 1 3 (.len 0) isParityPrefixForm List.mem_cons_self
    (soV0ExtSingle (v0W (Δ' := [sigmaB0RenameStr 1 3 isParityPrefixForm])
      v0_parity_from_numOnes (by v0m) (by v0m)))

/-! ## Section 2: Majority Witness Comprehension in `VTC⁰` (`vtc0_proves_majority`) -/

/-- Input length term `|X₀|` used by `isMajorityWitnessForm`. -/
@[reducible] def majNTerm : NumTerm := .len 0

/-- Bit-width `|X₀| + 2` sufficient to represent `2 * |X₀|` without overflow. -/
@[reducible] def majWTerm : NumTerm := .add (.len 0) (.add .one .one)

/-- Row index `2 * |X₀| + 1` holding the binary representation of `|X₀|` in `isMajorityWitnessForm`. -/
@[reducible] def majRowN : NumTerm := .add (.add (.len 0) .one) (.len 0)

/-- Flat bit index `2 * (|X₀| + 1) * (|X₀| + 2)` storing the majority decision bit in `X₁`. -/
@[reducible] def majDecBitIdx : NumTerm :=
  .mul (.add (.add (.len 0) .one) (.add (.len 0) .one)) majWTerm

/-- Total witness string length `(2 * (|X₀| + 1) + 1) * (|X₀| + 2)` of `isMajorityWitnessForm`. -/
@[reducible] def majLenTerm : NumTerm :=
  .mul (.add (.add (.add (.len 0) .one) (.add (.len 0) .one)) .one) majWTerm

/-- Pure `Σ^B_0` specification of a `VTC⁰` majority witness table `X₁` for input `X₀`:
1. Rows `0 .. |X₀|` satisfy `numOnesForm 0 1 |X₀| w` (`cnt(i)` for `X₀`),
2. Rows `(|X₀| + 1) .. (2|X₀| + 1)` count `0, 1, ..., |X₀|` in `w`-bit binary,
3. Bit `majDecBitIdx` of `X₁` holds iff `|X₀| ≤ 2 * cnt(|X₀|)` (`2 * cnt(|X₀|) ≥ |X₀|`). -/
def isMajorityWitnessForm : SigmaB0Form :=
  .and (numOnesForm 0 1 majNTerm majWTerm)
    (.and
      (.and (binEqForm (rowBV 1 (.add majNTerm .one) majWTerm) zeroBV majWTerm)
        (.bAll 3 majNTerm
          (binSuccForm
            (rowBV 1 (.add (.add majNTerm .one) (.var 3)) majWTerm)
            (rowBV 1 (.add (.add majNTerm .one) (.add (.var 3) .one)) majWTerm)
            majWTerm)))
      (.iff (.mem majDecBitIdx 1)
        (binLeForm (rowBV 1 majRowN majWTerm) (shift1BV (rowBV 1 majNTerm majWTerm)) majWTerm)))

private abbrev majHalfIdx : NumTerm := .mul (.add majNTerm .one) majWTerm

private def majCompPsi : SigmaB0Form :=
  .or (.and (.lt (.var 6) majHalfIdx) (.mem (.var 6) 3))
    (.or
      (.and (.and (.le majHalfIdx (.var 6)) (.lt (.var 6) majDecBitIdx))
        (.bEx 7 majHalfIdx (.and (.eq (.var 6) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4))))
      (.and (.eq (.var 6) majDecBitIdx)
        (binLeForm (rowBV 4 majNTerm majWTerm) (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm)))

private abbrev majCompForm : SigmaB0Form :=
  .bAll 6 majLenTerm (.iff (.mem (.var 6) 5) majCompPsi)

private def v0_majComp_at (idx : NumTerm) (iv : Nat) (hiv : 8 < iv) :
    V0ExtProof [.eq (.var iv) idx, majCompForm, .lt (.var iv) majLenTerm]
      [(SigmaB0Form.mem idx 5).iff
        (.or (.and (.lt (.var iv) majHalfIdx) (.mem (.var iv) 3))
          (.or
            (.and (.and (.le majHalfIdx (.var iv)) (.lt (.var iv) majDecBitIdx))
              (.bEx 7 majHalfIdx
                (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4))))
            (.and (.eq (.var iv) majDecBitIdx)
              (binLeForm (rowBV 4 majNTerm majWTerm)
                (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm))))] := by
  let s1 := updateEnv NumTerm.var 6 (.var iv)
  have hconst : ∀ (t : NumTerm), t.maxVar = 0 → ∀ ρ L, evalSub s1 ρ L t = t.evalLen ρ L :=
    fun t ht ρ L => evalSub_upd1_fresh 6 (by omega) (.var iv) ρ L
  have h6 : ∀ ρ L, evalSub s1 ρ L (.var 6) = ρ iv :=
    fun _ _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  have hex_sh : SameArithShapeEnv [] s1 NumTerm.var
      (.bEx 7 majHalfIdx (.and (.eq (.var 6) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4)))
      (.bEx 7 majHalfIdx (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4))) :=
    ⟨fun ρ L _ => by rw [hconst majHalfIdx rfl ρ L, evalSub_id], fun s7 =>
      ⟨fun ρ L _ => by
        have hh : evalSub (updateEnv s1 7 s7) ρ L majHalfIdx = majHalfIdx.evalLen ρ L := by
          rw [evalSub_congr (updateEnv s1 7 s7) NumTerm.var ρ L majHalfIdx (fun y hy => by
            have hy0 : y = 0 := by dsimp only [majHalfIdx, majNTerm, majWTerm, NumTerm.maxVar] at hy; omega
            subst hy0; rfl), evalSub_id]
        have hh2 := evalSub_upd1_fresh 7 (t := majHalfIdx) (by decide) s7 ρ L
        have h6v : evalSub (updateEnv s1 7 s7) ρ L (.var 6) = ρ iv := by
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by decide : (6 : Nat) ≠ 7), updateEnv_same]; rfl
        have hivv : evalSub (updateEnv NumTerm.var 7 s7) ρ L (.var iv) = ρ iv := by
          dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by omega : iv ≠ 7)]; rfl
        have h7a : evalSub (updateEnv s1 7 s7) ρ L (.var 7) = s7.evalLen ρ L := by
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
        have h7b : evalSub (updateEnv NumTerm.var 7 s7) ρ L (.var 7) = s7.evalLen ρ L := by
          dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
        change (evalSub _ ρ L (.var 6) = evalSub _ ρ L majHalfIdx + evalSub _ ρ L (.var 7)) ↔
          (evalSub _ ρ L (.var iv) = evalSub _ ρ L majHalfIdx + evalSub _ ρ L (.var 7))
        rw [h6v, hh, h7a, hivv, hh2, h7b],
       ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]⟩⟩⟩
  have hle_sh : SameArithShapeEnv [] s1 NumTerm.var
      (binLeForm (rowBV 4 majNTerm majWTerm) (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm)
      (binLeForm (rowBV 4 majNTerm majWTerm) (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm) :=
    sameArithShapeEnv_self [] _ s1 NumTerm.var (fun y hy _ _ _ => by
      have hy0 : y ≤ 5 := by
        dsimp only [binLeForm, carryForm, negBV, shift1BV, rowBV, majNTerm, majWTerm,
          SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar] at hy
        omega
      dsimp only [s1]; rw [updateEnv_ne _ _ (by omega)])
  have hpsi_sh : SameArithShapeEnv [] s1 NumTerm.var majCompPsi
      (.or (.and (.lt (.var iv) majHalfIdx) (.mem (.var iv) 3))
        (.or
          (.and (.and (.le majHalfIdx (.var iv)) (.lt (.var iv) majDecBitIdx))
            (.bEx 7 majHalfIdx
              (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4))))
          (.and (.eq (.var iv) majDecBitIdx)
            (binLeForm (rowBV 4 majNTerm majWTerm)
              (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm)))) :=
    ⟨⟨fun ρ L _ => by
        change (evalSub s1 ρ L (.var 6) < evalSub s1 ρ L majHalfIdx) ↔
          (ρ iv < majHalfIdx.evalLen ρ L)
        rw [h6 ρ L, hconst majHalfIdx rfl ρ L],
      ⟨rfl, fun ρ L _ => h6 ρ L⟩⟩,
     ⟨⟨⟨fun ρ L _ => by
          change (evalSub s1 ρ L majHalfIdx ≤ evalSub s1 ρ L (.var 6)) ↔
            (majHalfIdx.evalLen ρ L ≤ ρ iv)
          rw [hconst majHalfIdx rfl ρ L, h6 ρ L],
        fun ρ L _ => by
          change (evalSub s1 ρ L (.var 6) < evalSub s1 ρ L majDecBitIdx) ↔
            (ρ iv < majDecBitIdx.evalLen ρ L)
          rw [h6 ρ L, hconst majDecBitIdx rfl ρ L]⟩, hex_sh⟩,
      ⟨fun ρ L _ => by
        change (evalSub s1 ρ L (.var 6) = evalSub s1 ρ L majDecBitIdx) ↔
          (ρ iv = majDecBitIdx.evalLen ρ L)
        rw [h6 ρ L, hconst majDecBitIdx rfl ρ L], hle_sh⟩⟩⟩
  let rhs : SigmaB0Form :=
    .or (.and (.lt (.var iv) majHalfIdx) (.mem (.var iv) 3))
      (.or (.and (.and (.le majHalfIdx (.var iv)) (.lt (.var iv) majDecBitIdx))
          (.bEx 7 majHalfIdx (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4))))
        (.and (.eq (.var iv) majDecBitIdx)
          (binLeForm (rowBV 4 majNTerm majWTerm) (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm)))
  exact v0W (v0BAllUse 6 majLenTerm (.var iv)
    (Γ := [.lt (.var iv) majLenTerm, .eq (.var iv) idx])
    (Δ := [(SigmaB0Form.mem idx 5).iff rhs])
    (.iff (.mem (.var 6) 5) majCompPsi)
    ((SigmaB0Form.mem (.var iv) 5).iff rhs)
    (sameShape_iff ⟨rfl, fun ρ L _ => h6 ρ L⟩ hpsi_sh)
    (v0W (.ax (.lt (.var iv) majLenTerm)) (by v0m) (by v0m))
    (v0Cut1 _ (v0W (v0_memCong_iff (.var iv) idx 5) (by v0m) (by v0m))
      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var iv) 5, .mem idx 5, rhs]) 3
        [.iff (.atom 0) (.atom 2), .iff (.atom 0) (.atom 1)]
        [.iff (.atom 1) (.atom 2)] rfl) (by v0m) (by v0m))))
    (by dsimp only [majCompForm]; v0m) (by v0m)

private def v0_maj_row_lo (r : NumTerm) :
    V0ExtProof [majCompForm, .lt r (.add majNTerm .one)]
      [binEqForm (rowBV 5 r majWTerm) (rowBV 3 r majWTerm) majWTerm] :=
  v0_binEq_intro (rowBV 5 r majWTerm) (rowBV 3 r majWTerm) majWTerm
    [majCompForm, .lt r (.add majNTerm .one)] [] fun k hk =>
      v0LetVar (.add (.mul r majWTerm) (.var k)) 9 fun iv hiv => by
        have hiv8 : 8 < iv := fresh_gt_of_let (by decide : 8 ≤ 9) hiv
        clear hk hiv
        let idx := NumTerm.add (.mul r majWTerm) (.var k)
        have hltH : V0ExtProof [.eq (.var iv) idx, .lt r (.add majNTerm .one), .lt (.var k) majWTerm]
            [.lt (.var iv) majHalfIdx] :=
          v0A3 (.eq (.var iv) idx) (.lt r (.add majNTerm .one)) (.lt (.var k) majWTerm)
            (.lt (.var iv) majHalfIdx) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
              dsimp only [idx, majHalfIdx, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
              have hm := Nat.mul_le_mul_right (L 0 + (1 + 1)) (show r.evalLen ρ L + 1 ≤ L 0 + 1 by omega)
              rw [Nat.add_mul, Nat.one_mul] at hm; omega
        have hltL : V0ExtProof [.lt (.var iv) majHalfIdx] [.lt (.var iv) majLenTerm] :=
          v0A1 (.lt (.var iv) majHalfIdx) (.lt (.var iv) majLenTerm) rfl rfl fun ρ L h1 => by
            dsimp only [majHalfIdx, majLenTerm, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢
            have hm := Nat.mul_le_mul_right (L 0 + (1 + 1))
              (show L 0 + 1 ≤ ((L 0 + 1) + (L 0 + 1)) + 1 by omega)
            omega
        have hnle : V0ExtProof [.lt (.var iv) majHalfIdx] [.neg (.le majHalfIdx (.var iv))] :=
          .negR _ (v0ABot2 (.lt (.var iv) majHalfIdx) (.le majHalfIdx (.var iv)) rfl rfl
            fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
        have hneqD : V0ExtProof [.lt (.var iv) majHalfIdx] [.neg (.eq (.var iv) majDecBitIdx)] :=
          .negR _ (v0ABot2 (.lt (.var iv) majHalfIdx) (.eq (.var iv) majDecBitIdx) rfl rfl
            fun ρ L h1 h2 => by
              dsimp only [majHalfIdx, majDecBitIdx, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 h2
              have hm := Nat.mul_le_mul_right (L 0 + (1 + 1)) (show L 0 + 1 ≤ (L 0 + 1) + (L 0 + 1) by omega)
              omega)
        exact v0Cut1 (.lt (.var iv) majHalfIdx) (v0W hltH (by v0m) (by v0m))
          (v0Cut1 (.lt (.var iv) majLenTerm) (v0W hltL (by v0m) (by v0m))
            (v0Cut1 _ (v0W hnle (by v0m) (by v0m))
              (v0Cut1 _ (v0W hneqD (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_majComp_at idx iv hiv8) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_memCong_iff (.var iv) idx 3) (by v0m) (by v0m))
                    (v0W (buildV0ExtTT (v0EnvOf [.mem idx 5, .lt (.var iv) majHalfIdx,
                        .mem (.var iv) 3, .mem idx 3, .le majHalfIdx (.var iv),
                        .lt (.var iv) majDecBitIdx,
                        .bEx 7 majHalfIdx (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4)),
                        .eq (.var iv) majDecBitIdx,
                        binLeForm (rowBV 4 majNTerm majWTerm) (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm]) 9
                      [.atom 1, .neg (.atom 4), .neg (.atom 7), .iff (.atom 2) (.atom 3),
                       .iff (.atom 0) (.or (.and (.atom 1) (.atom 2))
                         (.or (.and (.and (.atom 4) (.atom 5)) (.atom 6)) (.and (.atom 7) (.atom 8))))]
                      [.iff (.atom 0) (.atom 3)] rfl) (by v0m) (by v0m)))))))

private def v0_maj_row_hi (r : NumTerm) :
    V0ExtProof [majCompForm, .lt r (.add majNTerm .one)]
      [binEqForm (rowBV 5 (.add (.add majNTerm .one) r) majWTerm) (rowBV 4 r majWTerm) majWTerm] :=
  v0_binEq_intro (rowBV 5 (.add (.add majNTerm .one) r) majWTerm) (rowBV 4 r majWTerm) majWTerm
    [majCompForm, .lt r (.add majNTerm .one)] [] fun k hk =>
      v0LetVar (.add (.mul (.add (.add majNTerm .one) r) majWTerm) (.var k)) 9 fun iv hiv =>
        v0LetVar (.add (.mul r majWTerm) (.var k)) 9 fun qv hqv => by
          have hiv8 : 8 < iv := fresh_gt_of_let (by decide : 8 ≤ 9) hiv
          have hqv8 : 8 < qv := fresh_gt_of_let (by decide : 8 ≤ 9) hqv
          clear hk hiv hqv
          let idx5 := NumTerm.add (.mul (.add (.add majNTerm .one) r) majWTerm) (.var k)
          let idx4 := NumTerm.add (.mul r majWTerm) (.var k)
          have hqv_lt : V0ExtProof [.eq (.var qv) idx4, .lt r (.add majNTerm .one), .lt (.var k) majWTerm]
              [.lt (.var qv) majHalfIdx] :=
            v0A3 (.eq (.var qv) idx4) (.lt r (.add majNTerm .one)) (.lt (.var k) majWTerm)
              (.lt (.var qv) majHalfIdx) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [idx4, majHalfIdx, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
                have hm := Nat.mul_le_mul_right (L 0 + (1 + 1)) (show r.evalLen ρ L + 1 ≤ L 0 + 1 by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm; omega
          have hiv_eq : V0ExtProof [.eq (.var iv) idx5, .eq (.var qv) idx4]
              [.eq (.var iv) (.add majHalfIdx (.var qv))] :=
            v0A2 (.eq (.var iv) idx5) (.eq (.var qv) idx4)
              (.eq (.var iv) (.add majHalfIdx (.var qv))) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [idx5, idx4, majHalfIdx, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                rw [h1, h2, Nat.add_mul, Nat.add_assoc]
          have hiv_ge : V0ExtProof [.eq (.var iv) (.add majHalfIdx (.var qv))] [.le majHalfIdx (.var iv)] :=
            v0A1 (.eq (.var iv) (.add majHalfIdx (.var qv))) (.le majHalfIdx (.var iv)) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hiv_ltD : V0ExtProof [.eq (.var iv) (.add majHalfIdx (.var qv)), .lt (.var qv) majHalfIdx]
              [.lt (.var iv) majDecBitIdx] :=
            v0A2 (.eq (.var iv) (.add majHalfIdx (.var qv))) (.lt (.var qv) majHalfIdx)
              (.lt (.var iv) majDecBitIdx) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [majDecBitIdx, majHalfIdx, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                simp only [Nat.add_mul, Nat.one_mul] at *; omega
          have hiv_ltL : V0ExtProof [.lt (.var iv) majDecBitIdx] [.lt (.var iv) majLenTerm] :=
            v0A1 (.lt (.var iv) majDecBitIdx) (.lt (.var iv) majLenTerm) rfl rfl fun ρ L h1 => by
              dsimp only [majDecBitIdx, majLenTerm, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢
              rw [Nat.add_mul, Nat.one_mul]; omega
          have hnltH : V0ExtProof [.le majHalfIdx (.var iv)] [.neg (.lt (.var iv) majHalfIdx)] :=
            .negR _ (v0ABot2 (.le majHalfIdx (.var iv)) (.lt (.var iv) majHalfIdx) rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
          have hneqD : V0ExtProof [.lt (.var iv) majDecBitIdx] [.neg (.eq (.var iv) majDecBitIdx)] :=
            .negR _ (v0ABot2 (.lt (.var iv) majDecBitIdx) (.eq (.var iv) majDecBitIdx) rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
          have hex_iff : V0ExtProof [.eq (.var iv) (.add majHalfIdx (.var qv)),
              .lt (.var qv) majHalfIdx, .eq (.var qv) idx4]
              [(SigmaB0Form.bEx 7 majHalfIdx
                  (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4))).iff
                (.mem idx4 4)] := by
            refine v0IffR _ _ ?_ ?_
            · exact v0BExElimBnd 7 majHalfIdx
                (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4)) 9
                (fun z => .and (.eq (.var iv) (.add majHalfIdx (.var z))) (.mem (.var z) 4))
                (fun z _ =>
                  ⟨fun ρ L _ => by
                    have hh := evalSub_upd1_fresh 7 (t := majHalfIdx) (by decide) (.var z) ρ L
                    rw [evalSub_atVar, updateEnv_ne _ _ (by omega : iv ≠ 7), evalSub_add, hh,
                      evalSub_atVar, updateEnv_same]; rfl,
                   ⟨rfl, fun _ _ _ => by rw [evalSub_atVar, updateEnv_same]; rfl⟩⟩)
                (fun z _ => v0SwapL _ _ (v0AndL _ _
                  (v0Cut1 (.eq (.var z) idx4)
                    (v0A3 (.eq (.var iv) (.add majHalfIdx (.var z)))
                      (.eq (.var iv) (.add majHalfIdx (.var qv))) (.eq (.var qv) idx4)
                      (.eq (.var z) idx4) rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega)
                    (v0Cut1 _ (v0W (v0_memCong_iff (.var z) idx4 4) (by v0m) (by v0m))
                      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) 4, .mem idx4 4]) 2
                        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))))))
            · exact v0BExWit 7 majHalfIdx (.var qv)
                (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4))
                (.and (.eq (.var iv) (.add majHalfIdx (.var qv))) (.mem (.var qv) 4))
                ⟨fun ρ L _ => by
                  have hh := evalSub_upd1_fresh 7 (t := majHalfIdx) (by decide) (.var qv) ρ L
                  rw [evalSub_atVar, updateEnv_ne _ _ (by omega : iv ≠ 7), evalSub_add, hh,
                    evalSub_atVar, updateEnv_same]; rfl,
                 ⟨rfl, fun _ _ _ => by rw [evalSub_atVar, updateEnv_same]; rfl⟩⟩
                (v0W (.ax (.lt (.var qv) majHalfIdx)) (by v0m) (by v0m))
                (.andR _ _ (v0W (.ax (.eq (.var iv) (.add majHalfIdx (.var qv)))) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_memCong_iff (.var qv) idx4 4) (by v0m) (by v0m))
                    (v0W (buildV0ExtTT (v0EnvOf [.mem (.var qv) 4, .mem idx4 4]) 2
                      [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0m) (by v0m))))
          exact v0Cut1 (.lt (.var qv) majHalfIdx) (v0W hqv_lt (by v0m) (by v0m))
            (v0Cut1 (.eq (.var iv) (.add majHalfIdx (.var qv))) (v0W hiv_eq (by v0m) (by v0m))
              (v0Cut1 (.le majHalfIdx (.var iv)) (v0W hiv_ge (by v0m) (by v0m))
                (v0Cut1 (.lt (.var iv) majDecBitIdx) (v0W hiv_ltD (by v0m) (by v0m))
                  (v0Cut1 (.lt (.var iv) majLenTerm) (v0W hiv_ltL (by v0m) (by v0m))
                    (v0Cut1 _ (v0W hnltH (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hneqD (by v0m) (by v0m))
                        (v0Cut1 _ (v0W (v0_majComp_at idx5 iv hiv8) (by v0m) (by v0m))
                          (v0Cut1 _ (v0W hex_iff (by v0m) (by v0m))
                            (v0W (buildV0ExtTT (v0EnvOf [.mem idx5 5, .lt (.var iv) majHalfIdx,
                                .mem (.var iv) 3, .le majHalfIdx (.var iv),
                                .lt (.var iv) majDecBitIdx,
                                .bEx 7 majHalfIdx (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4)),
                                .mem idx4 4, .eq (.var iv) majDecBitIdx,
                                binLeForm (rowBV 4 majNTerm majWTerm)
                                  (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm]) 9
                              [.neg (.atom 1), .atom 3, .atom 4, .neg (.atom 7), .iff (.atom 5) (.atom 6),
                               .iff (.atom 0) (.or (.and (.atom 1) (.atom 2))
                                 (.or (.and (.and (.atom 3) (.atom 4)) (.atom 5)) (.and (.atom 7) (.atom 8))))]
                              [.iff (.atom 0) (.atom 6)] rfl) (by v0m) (by v0m))))))))))

private def v0_majority_from_tables :
    let compOnes2 := SigmaB0Form.bAll 8 majNTerm (.iff (.mem (.var 8) 2) (.const true))
    V0ExtProof [majCompForm, numOnesForm 2 4 majNTerm majWTerm,
        numOnesForm 0 3 majNTerm majWTerm, compOnes2]
      [sigmaB0RenameStr 1 5 isMajorityWitnessForm] := by
  dsimp (config := { failIfUnchanged := false }) only
  have hRen : sigmaB0RenameStr 1 5 isMajorityWitnessForm =
      .and (numOnesForm 0 5 majNTerm majWTerm)
        (.and
          (.and (binEqForm (rowBV 5 (.add majNTerm .one) majWTerm) zeroBV majWTerm)
            (.bAll 3 majNTerm
              (binSuccForm
                (rowBV 5 (.add (.add majNTerm .one) (.var 3)) majWTerm)
                (rowBV 5 (.add (.add majNTerm .one) (.add (.var 3) .one)) majWTerm)
                majWTerm)))
          (.iff (.mem majDecBitIdx 5)
            (binLeForm (rowBV 5 majRowN majWTerm)
              (shift1BV (rowBV 5 majNTerm majWTerm)) majWTerm))) := by
    rw [isMajorityWitnessForm, sigmaB0RenameStr, sigmaB0RenameStr_numOnesForm 0 1 5 majNTerm majWTerm
      (by decide) rfl rfl]
    rfl
  rw [hRen]
  have h0lt : V0ExtProof [] [.lt .zero (.add majNTerm .one)] :=
    v0ArithTrue (.lt .zero (.add majNTerm .one)) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]
  have hnlt : V0ExtProof [] [.lt majNTerm (.add majNTerm .one)] :=
    v0ArithTrue (.lt majNTerm (.add majNTerm .one)) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]
  refine .andR _ _ ?_ (.andR _ _ (.andR _ _ ?_ ?_) ?_)
  · refine .andR _ _ ?_ ?_
    · exact v0Cut1 (.lt .zero (.add majNTerm .one)) (v0W h0lt (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_maj_row_lo .zero) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_numOnes_base 0 3 majNTerm majWTerm) (by v0m) (by v0m))
            (v0W (v0_binEq_trans (rowBV 5 .zero majWTerm) (rowBV 3 .zero majWTerm) zeroBV majWTerm)
              (by v0m) (by v0m))))
    · exact v0BAllIntro 1 majNTerm _
        (fun i => numOnesStepBody 0 5 majWTerm (.var i))
        (fun i _ => numOnes_step_shape 0 5 majNTerm majWTerm (.var i))
        (fun i _ =>
          have hi1 : V0ExtProof [.lt (.var i) majNTerm] [.lt (.var i) (.add majNTerm .one)] :=
            v0A1 (.lt (.var i) majNTerm) (.lt (.var i) (.add majNTerm .one)) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hi2 : V0ExtProof [.lt (.var i) majNTerm] [.lt (.add (.var i) .one) (.add majNTerm .one)] :=
            v0A1 (.lt (.var i) majNTerm) (.lt (.add (.var i) .one) (.add majNTerm .one)) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          v0Cut1 (.lt (.var i) (.add majNTerm .one)) (v0W hi1 (by v0m) (by v0m))
            (v0Cut1 (.lt (.add (.var i) .one) (.add majNTerm .one)) (v0W hi2 (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_maj_row_lo (.var i)) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_maj_row_lo (.add (.var i) .one)) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_numOnes_step_at 0 3 majNTerm majWTerm (.var i)) (by v0m) (by v0m))
                    (v0AndL _ _
                      (.andR _ _
                        (v0ImpR _ _
                          (v0Cut1 (binEqForm (rowBV 3 (.add (.var i) .one) majWTerm)
                              (rowBV 3 (.var i) majWTerm) majWTerm)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) 0,
                                binEqForm (rowBV 3 (.add (.var i) .one) majWTerm)
                                  (rowBV 3 (.var i) majWTerm) majWTerm]) 2
                              [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl)
                              (by v0m) (by v0m))
                            (v0Cut1 (binEqForm (rowBV 5 (.add (.var i) .one) majWTerm)
                                (rowBV 3 (.var i) majWTerm) majWTerm)
                              (v0W (v0_binEq_trans (rowBV 5 (.add (.var i) .one) majWTerm)
                                (rowBV 3 (.add (.var i) .one) majWTerm)
                                (rowBV 3 (.var i) majWTerm) majWTerm) (by v0m) (by v0m))
                              (v0W (v0_binEq_both (rowBV 5 (.add (.var i) .one) majWTerm)
                                (rowBV 5 (.var i) majWTerm) (rowBV 3 (.var i) majWTerm) majWTerm)
                                (by v0m) (by v0m)))))
                        (v0ImpR _ _
                          (v0Cut1 (binSuccForm (rowBV 3 (.var i) majWTerm)
                              (rowBV 3 (.add (.var i) .one) majWTerm) majWTerm)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) 0,
                                binSuccForm (rowBV 3 (.var i) majWTerm)
                                  (rowBV 3 (.add (.var i) .one) majWTerm) majWTerm]) 2
                              [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                            (v0Cut1 (binEqForm (rowBV 3 (.var i) majWTerm) (rowBV 5 (.var i) majWTerm) majWTerm)
                              (v0W (v0_binEq_symm (rowBV 5 (.var i) majWTerm)
                                (rowBV 3 (.var i) majWTerm) majWTerm) (by v0m) (by v0m))
                              (v0Cut1 (binEqForm (rowBV 3 (.add (.var i) .one) majWTerm)
                                  (rowBV 5 (.add (.var i) .one) majWTerm) majWTerm)
                                (v0W (v0_binEq_symm (rowBV 5 (.add (.var i) .one) majWTerm)
                                  (rowBV 3 (.add (.var i) .one) majWTerm) majWTerm) (by v0m) (by v0m))
                                (v0W (v0_binEq_binSucc_congr
                                  (rowBV 3 (.var i) majWTerm) (rowBV 5 (.var i) majWTerm)
                                  (rowBV 3 (.add (.var i) .one) majWTerm)
                                  (rowBV 5 (.add (.var i) .one) majWTerm) majWTerm)
                                  (by v0m) (by v0m)))))))))))))
  · have hEqR : V0ExtProof [binEqForm (rowBV 5 (.add (.add majNTerm .one) .zero) majWTerm) zeroBV majWTerm]
        [binEqForm (rowBV 5 (.add majNTerm .one) majWTerm) zeroBV majWTerm] :=
      v0_binEq_intro (rowBV 5 (.add majNTerm .one) majWTerm) zeroBV majWTerm
        [binEqForm (rowBV 5 (.add (.add majNTerm .one) .zero) majWTerm) zeroBV majWTerm] [] fun k hk => by
          clear hk
          exact v0Cut1 (.eq (.add (.mul (.add majNTerm .one) majWTerm) (.var k))
              (.add (.mul (.add (.add majNTerm .one) .zero) majWTerm) (.var k)))
            (v0W (v0ArithTrue (.eq (.add (.mul (.add majNTerm .one) majWTerm) (.var k))
              (.add (.mul (.add (.add majNTerm .one) .zero) majWTerm) (.var k))) rfl fun _ _ => by
              dsimp only [satArithAtom, NumTerm.evalLen]; apply decide_eq_true; simp only [Nat.add_zero])
              (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_memCong_iff (.add (.mul (.add majNTerm .one) majWTerm) (.var k))
                (.add (.mul (.add (.add majNTerm .one) .zero) majWTerm) (.var k)) 5) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binEq_at (rowBV 5 (.add (.add majNTerm .one) .zero) majWTerm)
                  zeroBV majWTerm (.var k)) (by v0m) (by v0m))
                (v0W (buildV0ExtTT (v0EnvOf [(rowBV 5 (.add majNTerm .one) majWTerm).bitAt (.var k),
                    (rowBV 5 (.add (.add majNTerm .one) .zero) majWTerm).bitAt (.var k)]) 2
                  [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.const false)]
                  [.iff (.atom 0) (.const false)] rfl) (by v0m) (by v0m))))
    exact v0Cut1 (.lt .zero (.add majNTerm .one)) (v0W h0lt (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_maj_row_hi .zero) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_numOnes_base 2 4 majNTerm majWTerm) (by v0m) (by v0m))
          (v0Cut1 (binEqForm (rowBV 5 (.add (.add majNTerm .one) .zero) majWTerm) zeroBV majWTerm)
            (v0W (v0_binEq_trans (rowBV 5 (.add (.add majNTerm .one) .zero) majWTerm)
              (rowBV 4 .zero majWTerm) zeroBV majWTerm) (by v0m) (by v0m))
            (v0W hEqR (by v0m) (by v0m)))))
  · exact v0BAllIntro 3 majNTerm _
      (fun i => binSuccForm
        (rowBV 5 (.add (.add majNTerm .one) (.var i)) majWTerm)
        (rowBV 5 (.add (.add majNTerm .one) (.add (.var i) .one)) majWTerm) majWTerm)
      (fun i _ => by
        let s1 := updateEnv NumTerm.var 3 (.var i)
        have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L majWTerm = majWTerm.evalLen ρ L :=
          fun ρ L _ => evalSub_upd1_fresh 3 (t := majWTerm) (by decide) (.var i) ρ L
        have hr0 := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var)
          5 (.add (.add majNTerm .one) (.var 3)) (.add (.add majNTerm .one) (.var i)) majWTerm majWTerm
          (fun _ _ _ => by dsimp only [s1, majNTerm, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl) hw
        have hr1 := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var)
          5 (.add (.add majNTerm .one) (.add (.var 3) .one))
          (.add (.add majNTerm .one) (.add (.var i) .one)) majWTerm majWTerm
          (fun _ _ _ => by dsimp only [s1, majNTerm, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl) hw
        let k1 := max (max (rowBV 5 (.add (.add majNTerm .one) (.var 3)) majWTerm).boundVar
          (rowBV 5 (.add (.add majNTerm .one) (.add (.var 3) .one)) majWTerm).boundVar) majWTerm.maxVar + 1
        let k2 := max (max (rowBV 5 (.add (.add majNTerm .one) (.var i)) majWTerm).boundVar
          (rowBV 5 (.add (.add majNTerm .one) (.add (.var i) .one)) majWTerm).boundVar) majWTerm.maxVar + 1
        refine ⟨hw, fun sk => ?_⟩
        have hb1 := hr1 (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk) (.var k1) (.var k2)
          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k1]; omega)])
          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k2]; omega)])
          (fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
        have ha1 := hr0 (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk) (.var k1) (.var k2)
          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k1]; omega)])
          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k2]; omega)])
          (fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
        have hall : SameArithShapeEnv [] (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk)
            (.bAll (k1 + 1) (.var k1)
              ((rowBV 5 (.add (.add majNTerm .one) (.var 3)) majWTerm).bitAt (.var (k1 + 1))))
            (.bAll (k2 + 1) (.var k2)
              ((rowBV 5 (.add (.add majNTerm .one) (.var i)) majWTerm).bitAt (.var (k2 + 1)))) :=
          ⟨fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same],
            fun sj => hr0 _ _ (.var (k1 + 1)) (.var (k2 + 1))
              (fun y hy _ _ _ => by
                rw [updateEnv_ne _ _ (by dsimp only [k1]; omega),
                    updateEnv_ne _ _ (by dsimp only [k1]; omega)])
              (fun y hy _ _ _ => by
                rw [updateEnv_ne _ _ (by dsimp only [k2]; omega),
                    updateEnv_ne _ _ (by dsimp only [k2]; omega)])
              (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩
        exact ⟨⟨hb1, ⟨⟨ha1, hall⟩, ⟨ha1, hall⟩⟩⟩, ⟨⟨⟨ha1, hall⟩, ⟨ha1, hall⟩⟩, hb1⟩⟩)
      (fun i _ =>
        have hi1 : V0ExtProof [.lt (.var i) majNTerm] [.lt (.var i) (.add majNTerm .one)] :=
          v0A1 (.lt (.var i) majNTerm) (.lt (.var i) (.add majNTerm .one)) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hi2 : V0ExtProof [.lt (.var i) majNTerm] [.lt (.add (.var i) .one) (.add majNTerm .one)] :=
          v0A1 (.lt (.var i) majNTerm) (.lt (.add (.var i) .one) (.add majNTerm .one)) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hmem2 : V0ExtProof [.bAll 8 majNTerm (.iff (.mem (.var 8) 2) (.const true)),
            .lt (.var i) majNTerm] [.mem (.var i) 2] :=
          v0BAllUse 8 majNTerm (.var i) (.iff (.mem (.var 8) 2) (.const true))
            (.iff (.mem (.var i) 2) (.const true))
            ⟨⟨⟨rfl, fun _ _ _ => by rw [evalSub_atVar, updateEnv_same]; rfl⟩, rfl⟩,
             ⟨rfl, ⟨rfl, fun _ _ _ => by rw [evalSub_atVar, updateEnv_same]; rfl⟩⟩⟩
            (v0W (.ax (.lt (.var i) majNTerm)) (by v0m) (by v0m))
            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) 2]) 1
              [.iff (.atom 0) (.const true)] [.atom 0] rfl) (by v0m) (by v0m))
        v0Cut1 (.lt (.var i) (.add majNTerm .one)) (v0W hi1 (by v0m) (by v0m))
          (v0Cut1 (.lt (.add (.var i) .one) (.add majNTerm .one)) (v0W hi2 (by v0m) (by v0m))
            (v0Cut1 (.mem (.var i) 2) (v0W hmem2 (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_maj_row_hi (.var i)) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_maj_row_hi (.add (.var i) .one)) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_numOnes_step_at 2 4 majNTerm majWTerm (.var i)) (by v0m) (by v0m))
                    (v0AndL _ _
                      (v0Cut1 (binSuccForm (rowBV 4 (.var i) majWTerm)
                          (rowBV 4 (.add (.var i) .one) majWTerm) majWTerm)
                        (v0W (buildV0ExtTT (v0EnvOf [.mem (.var i) 2,
                            binSuccForm (rowBV 4 (.var i) majWTerm)
                              (rowBV 4 (.add (.var i) .one) majWTerm) majWTerm]) 2
                          [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                        (v0Cut1 (binEqForm (rowBV 4 (.var i) majWTerm)
                            (rowBV 5 (.add (.add majNTerm .one) (.var i)) majWTerm) majWTerm)
                          (v0W (v0_binEq_symm
                            (rowBV 5 (.add (.add majNTerm .one) (.var i)) majWTerm)
                            (rowBV 4 (.var i) majWTerm) majWTerm) (by v0m) (by v0m))
                          (v0Cut1 (binEqForm (rowBV 4 (.add (.var i) .one) majWTerm)
                              (rowBV 5 (.add (.add majNTerm .one) (.add (.var i) .one)) majWTerm) majWTerm)
                            (v0W (v0_binEq_symm
                              (rowBV 5 (.add (.add majNTerm .one) (.add (.var i) .one)) majWTerm)
                              (rowBV 4 (.add (.var i) .one) majWTerm) majWTerm) (by v0m) (by v0m))
                            (v0W (v0_binEq_binSucc_congr
                              (rowBV 4 (.var i) majWTerm)
                              (rowBV 5 (.add (.add majNTerm .one) (.var i)) majWTerm)
                              (rowBV 4 (.add (.var i) .one) majWTerm)
                              (rowBV 5 (.add (.add majNTerm .one) (.add (.var i) .one)) majWTerm)
                              majWTerm) (by v0m) (by v0m))))))))))))
  · exact v0LetVar majDecBitIdx 9 fun iv hiv => by
      have hiv8 : 8 < iv := fresh_gt_of_let (by decide : 8 ≤ 9) hiv
      have hiv_ltL : V0ExtProof [.eq (.var iv) majDecBitIdx] [.lt (.var iv) majLenTerm] :=
        v0A1 (.eq (.var iv) majDecBitIdx) (.lt (.var iv) majLenTerm) rfl rfl fun ρ L h1 => by
          dsimp only [majDecBitIdx, majLenTerm, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 ⊢
          simp only [h1, Nat.add_mul, Nat.one_mul]; omega
      have hnltH : V0ExtProof [.eq (.var iv) majDecBitIdx] [.neg (.lt (.var iv) majHalfIdx)] :=
        .negR _ (v0ABot2 (.eq (.var iv) majDecBitIdx) (.lt (.var iv) majHalfIdx) rfl rfl
          fun ρ L h1 h2 => by
            dsimp only [majDecBitIdx, majHalfIdx, majNTerm, majWTerm, satArithAtomP, NumTerm.evalLen] at h1 h2
            simp only [h1, Nat.add_mul, Nat.one_mul] at h2; omega)
      have hnltD : V0ExtProof [.eq (.var iv) majDecBitIdx] [.neg (.lt (.var iv) majDecBitIdx)] :=
        .negR _ (v0ABot2 (.eq (.var iv) majDecBitIdx) (.lt (.var iv) majDecBitIdx) rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
      exact v0Cut1 (.lt majNTerm (.add majNTerm .one)) (v0W hnlt (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_maj_row_lo majNTerm) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_maj_row_hi majNTerm) (by v0m) (by v0m))
            (v0Cut1 (binEqForm (shift1BV (rowBV 5 majNTerm majWTerm))
                (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm)
              (v0W (v0_binEq_shift1_congr (rowBV 5 majNTerm majWTerm)
                (rowBV 3 majNTerm majWTerm) majWTerm) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binEq_binLe_congr (rowBV 5 majRowN majWTerm) (rowBV 4 majNTerm majWTerm)
                  (shift1BV (rowBV 5 majNTerm majWTerm)) (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm)
                  (by v0m) (by v0m))
                (v0Cut1 (.lt (.var iv) majLenTerm) (v0W hiv_ltL (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hnltH (by v0m) (by v0m))
                    (v0Cut1 _ (v0W hnltD (by v0m) (by v0m))
                      (v0Cut1 _ (v0W (v0_majComp_at majDecBitIdx iv hiv8) (by v0m) (by v0m))
                        (v0W (buildV0ExtTT (v0EnvOf [.mem majDecBitIdx 5,
                            .lt (.var iv) majHalfIdx, .mem (.var iv) 3,
                            .le majHalfIdx (.var iv), .lt (.var iv) majDecBitIdx,
                            .bEx 7 majHalfIdx (.and (.eq (.var iv) (.add majHalfIdx (.var 7))) (.mem (.var 7) 4)),
                            .eq (.var iv) majDecBitIdx,
                            binLeForm (rowBV 4 majNTerm majWTerm)
                              (shift1BV (rowBV 3 majNTerm majWTerm)) majWTerm,
                            binLeForm (rowBV 5 majRowN majWTerm)
                              (shift1BV (rowBV 5 majNTerm majWTerm)) majWTerm]) 9
                          [.neg (.atom 1), .neg (.atom 4), .atom 6, .iff (.atom 8) (.atom 7),
                           .iff (.atom 0) (.or (.and (.atom 1) (.atom 2))
                             (.or (.and (.and (.atom 3) (.atom 4)) (.atom 5)) (.and (.atom 6) (.atom 7))))]
                          [.iff (.atom 0) (.atom 8)] rfl) (by v0m) (by v0m))))))))))

/-- **Explicit Syntactic Proof of Majority Comprehension in `VTC⁰` (`Cook–Nguyen 2010, Ch. IX`):**
`VTC⁰` proves `∀X₀, ∃Y, isMajorityWitnessForm(X₀, Y)` by combining `NUMONES` on `X₀` with `NUMONES`
on `1^{|X₀|}` and testing `|X₀| ≤ 2 * cnt(|X₀|)` via `binLeForm` on `shift1BV`. -/
def vtc0_proves_majority :
    VTC0Proof [] [] [.bExStr 1 majLenTerm isMajorityWitnessForm] := by
  let compOnes2 := SigmaB0Form.bAll 8 majNTerm (.iff (.mem (.var 8) 2) (.const true))
  have h1 : sigmaB0MaxStrVar isMajorityWitnessForm ≤ 1 := by
    dsimp only [isMajorityWitnessForm, numOnesForm, binEqForm, binSuccForm, binLeForm,
      carryForm, negBV, shift1BV, rowBV, zeroBV, majNTerm, majWTerm, majRowN, majDecBitIdx,
      SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, sigmaB0MaxStrVar, numTermMaxStrVar]
    omega
  refine .cutSigmaB1 2 2 majNTerm compOnes2
    (fun _ h => (List.not_mem_nil h).elim) rfl
    (fun _ h => (List.not_mem_nil h).elim)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact sigmaB1_hasStrVar_of_gt _ (by dsimp only [sigmaB1MaxStrVar, majLenTerm, majWTerm, numTermMaxStrVar]; omega))
    (Or.inl rfl)
    (.comp 2 majNTerm (.const true) 8 (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 3 3 majHalfIdx (numOnesForm 0 3 majNTerm majWTerm)
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by decide, rfl⟩)
    rfl
    (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; rfl)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact sigmaB1_hasStrVar_of_gt _ (by dsimp only [sigmaB1MaxStrVar, majLenTerm, majWTerm, numTermMaxStrVar]; omega))
    (Or.inl rfl)
    (.numOnesAx rfl 0 3 majNTerm majWTerm (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 4 4 majHalfIdx (numOnesForm 2 4 majNTerm majWTerm)
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp2
      · exact ⟨by decide, rfl⟩
      · rcases List.mem_singleton.mp hp2 with rfl; exact ⟨by decide, rfl⟩)
    rfl
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ2
      · exact sigmaB0_hasStrVar_of_gt _ (by
          dsimp only [numOnesForm, binEqForm, binSuccForm, rowBV, zeroBV, majNTerm, majWTerm,
            SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, sigmaB0MaxStrVar, numTermMaxStrVar]; omega)
      · rcases List.mem_singleton.mp hγ2 with rfl; rfl)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact sigmaB1_hasStrVar_of_gt _ (by dsimp only [sigmaB1MaxStrVar, majLenTerm, majWTerm, numTermMaxStrVar]; omega))
    (Or.inl rfl)
    (.numOnesAx rfl 2 4 majNTerm majWTerm (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 5 5 majLenTerm majCompForm
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp2
      · exact ⟨by decide, rfl⟩
      · rcases List.mem_cons.mp hp2 with rfl | hp3
        · exact ⟨by decide, rfl⟩
        · rcases List.mem_singleton.mp hp3 with rfl; exact ⟨by decide, rfl⟩)
    rfl
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ2
      · exact sigmaB0_hasStrVar_of_gt _ (by
          dsimp only [numOnesForm, binEqForm, binSuccForm, rowBV, zeroBV, majNTerm, majWTerm,
            SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, sigmaB0MaxStrVar, numTermMaxStrVar]; omega)
      · rcases List.mem_cons.mp hγ2 with rfl | hγ3
        · exact sigmaB0_hasStrVar_of_gt _ (by
            dsimp only [numOnesForm, binEqForm, binSuccForm, rowBV, zeroBV, majNTerm, majWTerm,
              SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, sigmaB0MaxStrVar, numTermMaxStrVar]; omega)
        · rcases List.mem_singleton.mp hγ3 with rfl; rfl)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact sigmaB1_hasStrVar_of_gt _ (by dsimp only [sigmaB1MaxStrVar, majLenTerm, majWTerm, numTermMaxStrVar]; omega))
    (Or.inl rfl)
    (.comp 5 majLenTerm majCompPsi 6
      (by
        dsimp only [majLenTerm, majWTerm, NumTerm.maxVar]; omega)
      rfl
      (sigmaB0_hasStrVar_of_gt majCompPsi (by
        dsimp only [majCompPsi, majHalfIdx, majDecBitIdx, majNTerm, majWTerm, binLeForm,
          carryForm, negBV, shift1BV, rowBV, SigmaB0Form.imp, sigmaB0MaxStrVar, numTermMaxStrVar]; omega))) ?_
  rw [sigmaB0RenameStr_self]
  exact .exStrRename 1 5 majLenTerm isMajorityWitnessForm List.mem_cons_self
    (soV0ExtSingle (v0W (Δ' := [sigmaB0RenameStr 1 5 isMajorityWitnessForm])
      v0_majority_from_tables (by v0m) (by v0m)))

private theorem shift1BV_evalNat_succ (A : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ m : Nat, (shift1BV A).evalNat ρ σ (m + 1) = 2 * A.evalNat ρ σ m
  | 0 => rfl
  | m + 1 => by
      have lhs : (shift1BV A).evalNat ρ σ (m + 1 + 1) =
          (shift1BV A).evalNat ρ σ (m + 1) +
            (if A.evalBit ρ σ m then 2 ^ (m + 1) else 0) := rfl
      have rhs : A.evalNat ρ σ (m + 1) =
          A.evalNat ρ σ m + (if A.evalBit ρ σ m then 2 ^ m else 0) := rfl
      rw [lhs, rhs, shift1BV_evalNat_succ A ρ σ m, Nat.pow_succ]
      cases A.evalBit ρ σ m with
      | false => simp
      | true => simp; omega

private theorem evalNat_eq_of_bits_eq2 (A B : BitVecForm) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word) :
    ∀ w : Nat, (∀ k < w, A.evalBit ρ₁ σ k = B.evalBit ρ₂ σ k) →
      A.evalNat ρ₁ σ w = B.evalNat ρ₂ σ w
  | 0, _ => rfl
  | w + 1, h => by
      dsimp only [BitVecForm.evalNat]
      rw [evalNat_eq_of_bits_eq2 A B ρ₁ ρ₂ σ w (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h w (Nat.lt_succ_self w)]

private theorem evalNat_lt_succ_eq (A : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) (m : Nat)
    (h0 : A.evalBit ρ σ m = false) :
    A.evalNat ρ σ (m + 1) = A.evalNat ρ σ m := by
  dsimp only [BitVecForm.evalNat]; rw [h0]; simp

private theorem pow2_gt_succ_Count (n : Nat) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- **Standard-Model Correctness of `isMajorityWitnessForm`:**
For every input word `x` and any witness `y` satisfying `isMajorityWitnessForm`, the decision bit
at `2 * (|x| + 1) * (|x| + 2)` equals `decide (|x| ≤ 2 * countOnesPrefix x |x|)`. -/
theorem isMajorityWitnessForm_bit_eq (x y : Word)
    (hsat : satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) isMajorityWitnessForm = true) :
    OracleCircuit.lookup y (2 * (x.length + 1) * (x.length + 2)) =
      decide (x.length ≤ 2 * countOnesPrefix x x.length) := by
  let ρ0 : Nat → Nat := fun _ => 0
  let σ : Nat → Word := updateEnv (singleStr x) 1 y
  let n := x.length
  let w := n + 2
  have hlen0 : (σ 0).length = n := by simp [σ, singleStr, n]
  have hw_eval : majWTerm.eval ρ0 σ = w := by simp [NumTerm.eval, NumTerm.evalLen, hlen0, w]
  have hn_eval : majNTerm.eval ρ0 σ = n := by simp [NumTerm.eval, NumTerm.evalLen, hlen0]
  have hpow1 : n < 2 ^ (n + 1) := pow2_gt_succ_Count n
  have hpow2 : n + 1 < 2 ^ w := by dsimp only [w]; rw [Nat.pow_succ]; omega
  dsimp only [isMajorityWitnessForm] at hsat
  simp only [satSigmaB0, Bool.and_eq_true, satSigmaB0_iff, beq_iff_eq] at hsat
  obtain ⟨hnum, ⟨hbaseN, hstepN⟩, hdec⟩ := hsat
  have hcnt : (rowBV 1 majNTerm majWTerm).evalNat ρ0 σ w = countOnesPrefix x n := by
    have hrow := numOnesForm_row_evalNat 0 1 majNTerm majWTerm ρ0 σ hnum n (by rw [hn_eval])
    rw [hw_eval, show σ 0 = x by simp [σ, singleStr]] at hrow
    have heq : (rowBV 1 majNTerm majWTerm).evalNat ρ0 σ w =
        (rowBV 1 (numConst n) majWTerm).evalNat ρ0 σ w :=
      evalNat_eq_of_bits_eq _ _ ρ0 σ w fun k _ => by
        dsimp only [rowBV]; rw [hn_eval, numConst_eval]
    rw [heq, hrow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (countOnesPrefix_le x n) (by omega))
  have hcnt_m1 : (rowBV 1 majNTerm majWTerm).evalNat ρ0 σ (n + 1) = countOnesPrefix x n := by
    have htop : (rowBV 1 majNTerm majWTerm).evalBit ρ0 σ (n + 1) = false := by
      cases hb : (rowBV 1 majNTerm majWTerm).evalBit ρ0 σ (n + 1)
      · rfl
      · exfalso
        have hge : 2 ^ (n + 1) ≤ (rowBV 1 majNTerm majWTerm).evalNat ρ0 σ w := by
          dsimp only [w, BitVecForm.evalNat]; rw [hb]; simp
        rw [hcnt] at hge
        have hc_le := countOnesPrefix_le x n
        omega
    have he := evalNat_lt_succ_eq (rowBV 1 majNTerm majWTerm) ρ0 σ (n + 1) htop
    simpa [w] using he.symm.trans hcnt
  have hcountN : ∀ i ≤ n,
      (rowBV 1 (.add (.add majNTerm .one) (numConst i)) majWTerm).evalNat ρ0 σ w = i := by
    intro i
    induction i with
    | zero =>
        intro _
        have hbits := (sat_binEqForm_iff (rowBV 1 (.add majNTerm .one) majWTerm) zeroBV majWTerm ρ0 σ).mp hbaseN
        rw [hw_eval] at hbits
        have heq1 : (rowBV 1 (.add (.add majNTerm .one) .zero) majWTerm).evalNat ρ0 σ w =
            (rowBV 1 (.add majNTerm .one) majWTerm).evalNat ρ0 σ w :=
          evalNat_eq_of_bits_eq _ _ ρ0 σ w fun k _ => by dsimp only [rowBV, NumTerm.eval, NumTerm.evalLen]
        have heq2 := evalNat_eq_of_bits_eq _ _ ρ0 σ w hbits
        have hz : ∀ m, zeroBV.evalNat ρ0 σ m = 0 := fun m => by
          induction m with | zero => rfl | succ m ih => dsimp only [BitVecForm.evalNat]; rw [ih]; rfl
        dsimp only [numConst]; rw [heq1, heq2, hz w]
    | succ i ih =>
        intro hi
        simp only [List.all_eq_true, List.mem_range] at hstepN
        have hst := hstepN i (by rw [hn_eval]; omega)
        let ρi := updateEnv ρ0 3 i
        have hsucc := (sat_binSuccForm_iff
          (rowBV 1 (.add (.add majNTerm .one) (.var 3)) majWTerm)
          (rowBV 1 (.add (.add majNTerm .one) (.add (.var 3) .one)) majWTerm)
          majWTerm ρi σ).mp hst
        have hwi : majWTerm.eval ρi σ = w := by simp [NumTerm.eval, NumTerm.evalLen, hlen0, w]
        rw [hwi] at hsucc
        have heqL : (rowBV 1 (.add (.add majNTerm .one) (.var 3)) majWTerm).evalNat ρi σ w =
            (rowBV 1 (.add (.add majNTerm .one) (numConst i)) majWTerm).evalNat ρ0 σ w :=
          evalNat_eq_of_bits_eq2 _ _ ρi ρ0 σ w fun k _ => by
            dsimp only [rowBV, majNTerm, majWTerm, ρi, NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_same, numConst_evalLen]
        have heqR : (rowBV 1 (.add (.add majNTerm .one) (.add (.var 3) .one)) majWTerm).evalNat ρi σ w =
            (rowBV 1 (.add (.add majNTerm .one) (numConst (i + 1))) majWTerm).evalNat ρ0 σ w :=
          evalNat_eq_of_bits_eq2 _ _ ρi ρ0 σ w fun k _ => by
            dsimp only [rowBV, majNTerm, majWTerm, ρi, NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_same, numConst_evalLen]
        rw [heqL, heqR, ih (by omega)] at hsucc
        rw [hsucc]
        exact Nat.mod_eq_of_lt (by omega)
  have hrowN_val : (rowBV 1 majRowN majWTerm).evalNat ρ0 σ w = n := by
    have heq : (rowBV 1 majRowN majWTerm).evalNat ρ0 σ w =
        (rowBV 1 (.add (.add majNTerm .one) (numConst n)) majWTerm).evalNat ρ0 σ w :=
      evalNat_eq_of_bits_eq _ _ ρ0 σ w fun k _ => by
        dsimp only [rowBV, majRowN, majNTerm, NumTerm.eval, NumTerm.evalLen]
        rw [numConst_evalLen, hlen0]
    rw [heq, hcountN n (Nat.le_refl n)]
  have hsh_val : (shift1BV (rowBV 1 majNTerm majWTerm)).evalNat ρ0 σ w = 2 * countOnesPrefix x n := by
    dsimp only [w]
    rw [shift1BV_evalNat_succ, hcnt_m1]
  have hidx_eq : OracleCircuit.lookup (σ 1) (majDecBitIdx.eval ρ0 σ) =
      OracleCircuit.lookup y (2 * (x.length + 1) * (x.length + 2)) := by
    dsimp only [σ, majDecBitIdx, majWTerm, NumTerm.eval, NumTerm.evalLen]
    rw [updateEnv_same, hlen0]
    congr 1
    have hmul2 : (n + 1) + (n + 1) = 2 * (n + 1) := by omega
    have hadd2 : n + (1 + 1) = n + 2 := rfl
    rw [hmul2, hadd2]
  rw [← hidx_eq, hdec]
  have hle_iff := sat_binLeForm_iff (rowBV 1 majRowN majWTerm)
    (shift1BV (rowBV 1 majNTerm majWTerm)) majWTerm ρ0 σ
  rw [hw_eval, hrowN_val, hsh_val] at hle_iff
  cases hb : decide (n ≤ 2 * countOnesPrefix x n)
  · cases hs : satSigmaB0 ρ0 σ
        (binLeForm (rowBV 1 majRowN majWTerm) (shift1BV (rowBV 1 majNTerm majWTerm)) majWTerm)
    · rfl
    · exact absurd (hle_iff.mp hs) (of_decide_eq_false hb)
  · exact hle_iff.mpr (of_decide_eq_true hb)

/-! ## Section 3: Relational Pigeonhole Principle in `VTC⁰` (`vtc0_refutes_php`, `vtc0_proves_php`) -/

private def zeroAbove (A : BitVecForm) (rTerm wTerm : NumTerm) : SigmaB0Form :=
  let qv := max A.boundVar (max rTerm.maxVar wTerm.maxVar) + 1
  .bAll qv wTerm (.imp (.le rTerm (.var qv)) (.neg (A.bitAt (.var qv))))

private theorem sameArithShapeEnv_zeroAbove {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ : BitVecForm} {r₁ r₂ w₁ w₂ : NumTerm}
    (hA : SameBVEnv C s₁ s₂ A₁ A₂)
    (hr : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L r₁ = evalSub s₂ ρ L r₂)
    (hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L w₁ = evalSub s₂ ρ L w₂) :
    SameArithShapeEnv C s₁ s₂ (zeroAbove A₁ r₁ w₁) (zeroAbove A₂ r₂ w₂) := by
  let q₁ := max A₁.boundVar (max r₁.maxVar w₁.maxVar) + 1
  let q₂ := max A₂.boundVar (max r₂.maxVar w₂.maxVar) + 1
  dsimp only [zeroAbove]
  refine ⟨hw, fun sq => ⟨?_, ?_⟩⟩
  · intro ρ L hC
    have hr1 := evalSub_congr (updateEnv s₁ q₁ sq) s₁ ρ L r₁
      (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [q₁]; omega)])
    have hr2 := evalSub_congr (updateEnv s₂ q₂ sq) s₂ ρ L r₂
      (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [q₂]; omega)])
    have hr' := hr ρ L hC
    dsimp only [q₁, q₂, evalSub, NumTerm.evalLen] at hr1 hr2 hr' ⊢
    rw [hr1, hr', ← hr2, updateEnv_same, updateEnv_same]
  · exact hA (updateEnv s₁ q₁ sq) (updateEnv s₂ q₂ sq) (.var q₁) (.var q₂)
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [q₁]; omega)])
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [q₂]; omega)])
      (fun _ _ _ => by dsimp only [q₁, q₂, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])

private def v0_zeroAbove_at (A : BitVecForm) (rTerm wTerm qTerm : NumTerm) :
    V0ExtProof [zeroAbove A rTerm wTerm, .lt qTerm wTerm, .le rTerm qTerm] [.neg (A.bitAt qTerm)] := by
  let qv := max A.boundVar (max rTerm.maxVar wTerm.maxVar) + 1
  exact v0BAllUse qv wTerm qTerm
    (.imp (.le rTerm (.var qv)) (.neg (A.bitAt (.var qv))))
    (.imp (.le rTerm qTerm) (.neg (A.bitAt qTerm)))
    ⟨fun ρ L _ => by
      have hr := evalSub_upd1_fresh qv (t := rTerm) (by dsimp only [qv]; omega) qTerm ρ L
      change (evalSub _ ρ L rTerm ≤ evalSub _ ρ L (.var qv)) ↔
        (evalSub NumTerm.var ρ L rTerm ≤ evalSub NumTerm.var ρ L qTerm)
      rw [hr, evalSub_atVar, updateEnv_same, evalSub_var, evalSub_var],
     A.bitAt_shape [] (updateEnv NumTerm.var qv qTerm) NumTerm.var (.var qv) qTerm
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [qv]; omega)])
      (fun _ _ _ => by rw [evalSub_atVar, updateEnv_same, evalSub_var])⟩
    (v0W (.ax (.lt qTerm wTerm)) (by v0m) (by v0m))
    (v0W (buildV0ExtTT (v0EnvOf [.le rTerm qTerm, A.bitAt qTerm]) 2
      [.atom 0, .imp (.atom 0) (.neg (.atom 1))] [.neg (.atom 1)] rfl) (by v0m) (by v0m))

private def v0_zeroAbove_zeroBV (wTerm : NumTerm) :
    V0ExtProof [] [zeroAbove zeroBV .zero wTerm] := by
  let qv := max zeroBV.boundVar (max NumTerm.zero.maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le .zero (.var qv)) (.neg (zeroBV.bitAt (.var qv))))
    (fun q => .imp (.le .zero (.var q)) (.neg (zeroBV.bitAt (.var q))))
    (fun q _ => ⟨fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl, rfl⟩)
    (fun q _ => v0ImpR _ _ (.negR _ (v0W (.ofV0 .constFalseL) (by v0m) (by v0m))))

private def v0_zeroAbove_oneBV (wTerm : NumTerm) :
    V0ExtProof [] [zeroAbove oneBV .one wTerm] := by
  let qv := max oneBV.boundVar (max NumTerm.one.maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le .one (.var qv)) (.neg (oneBV.bitAt (.var qv))))
    (fun q => .imp (.le .one (.var q)) (.neg (oneBV.bitAt (.var q))))
    (fun q _ => ⟨fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl,
      fun _ _ _ => by dsimp only [oneBV, qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩)
    (fun q _ => v0ImpR _ _ (.negR _
      (v0ABot2 (.le .one (.var q)) (.eq (.var q) .zero) rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)))

private def v0_zeroAbove_mono (A : BitVecForm) (r₁ r₂ wTerm : NumTerm) :
    V0ExtProof [.le r₁ r₂, zeroAbove A r₁ wTerm] [zeroAbove A r₂ wTerm] := by
  let qv := max A.boundVar (max r₂.maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le r₂ (.var qv)) (.neg (A.bitAt (.var qv))))
    (fun q => .imp (.le r₂ (.var q)) (.neg (A.bitAt (.var q))))
    (fun q _ =>
      ⟨fun ρ L _ => by
        have hr := evalSub_upd1_fresh qv (t := r₂) (by dsimp only [qv]; omega) (.var q) ρ L
        dsimp only [qv, evalSub, NumTerm.evalLen] at hr ⊢
        rw [hr, updateEnv_same]; rfl,
       A.bitAt_shape [] (updateEnv NumTerm.var qv (.var q)) NumTerm.var (.var qv) (.var q)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [qv]; omega)])
        (fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
    (fun q _ => v0ImpR _ _
      (v0Cut1 (.le r₁ (.var q))
        (v0A2 (.le r₁ r₂) (.le r₂ (.var q)) (.le r₁ (.var q)) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (v0W (v0_zeroAbove_at A r₁ wTerm (.var q)) (by v0m) (by v0m))))

private def v0_zeroAbove_congr (A B : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [binEqForm A B wTerm, zeroAbove A rTerm wTerm] [zeroAbove B rTerm wTerm] := by
  let qv := max B.boundVar (max rTerm.maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le rTerm (.var qv)) (.neg (B.bitAt (.var qv))))
    (fun q => .imp (.le rTerm (.var q)) (.neg (B.bitAt (.var q))))
    (fun q _ =>
      ⟨fun ρ L _ => by
        have hr := evalSub_upd1_fresh qv (t := rTerm) (by dsimp only [qv, NumTerm.maxVar]; omega) (.var q) ρ L
        dsimp only [qv, evalSub, NumTerm.evalLen] at hr ⊢
        rw [hr, updateEnv_same]; rfl,
       B.bitAt_shape [] (updateEnv NumTerm.var qv (.var q)) NumTerm.var (.var qv) (.var q)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [qv]; omega)])
        (fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
    (fun q _ => v0ImpR _ _
      (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var q)) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_at A B wTerm (.var q)) (by v0m) (by v0m))
          (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var q), B.bitAt (.var q)]) 2
            [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0m) (by v0m)))))

private def v0_noCarry_of_zeroAbove (A B : BitVecForm) (rTerm qTerm wTerm : NumTerm) :
    V0ExtProof [.le (.add rTerm .one) qTerm, .le qTerm wTerm,
        zeroAbove A rTerm wTerm, zeroAbove B rTerm wTerm]
      [.neg (carryForm A B qTerm)] :=
  v0SubElim .one qTerm (max A.boundVar (max B.boundVar (max rTerm.maxVar wTerm.maxVar)))
    (v0A1 (.le (.add rTerm .one) qTerm) (.le .one qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
    fun p _ => by
      have hp_eq : V0ExtProof [.eq qTerm (.add .one (.var p))] [.eq qTerm (.add (.var p) .one)] :=
        v0A1 (.eq qTerm (.add .one (.var p))) (.eq qTerm (.add (.var p) .one)) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have hp_lt : V0ExtProof [.eq qTerm (.add .one (.var p)), .le qTerm wTerm] [.lt (.var p) wTerm] :=
        v0A2 (.eq qTerm (.add .one (.var p))) (.le qTerm wTerm) (.lt (.var p) wTerm) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      have hp_ge : V0ExtProof [.eq qTerm (.add .one (.var p)), .le (.add rTerm .one) qTerm]
          [.le rTerm (.var p)] :=
        v0A2 (.eq qTerm (.add .one (.var p))) (.le (.add rTerm .one) qTerm) (.le rTerm (.var p))
          rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      have hc_eq : V0ExtProof [.eq qTerm (.add (.var p) .one), carryForm A B qTerm]
          [carryForm A B (.add (.var p) .one)] :=
        (v0ShapeEqCond [.eq qTerm (.add (.var p) .one)]
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
          (carryForm A B qTerm) (carryForm A B (.add (.var p) .one))
          ((TermPredForm.ofCarry A B).pred_shape [.eq qTerm (.add (.var p) .one)]
            NumTerm.var NumTerm.var qTerm (.add (.var p) .one) (fun _ _ _ _ _ => rfl)
            fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self))).1
      exact v0Cut1 (.eq qTerm (.add (.var p) .one)) (v0W hp_eq (by v0m) (by v0m))
        (v0Cut1 (.lt (.var p) wTerm) (v0W hp_lt (by v0m) (by v0m))
          (v0Cut1 (.le rTerm (.var p)) (v0W hp_ge (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var p)) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_zeroAbove_at B rTerm wTerm (.var p)) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_carry_succ A B (.var p)) (by v0m) (by v0m))
                  (.negR _ (v0Cut1 (carryForm A B (.add (.var p) .one))
                    (v0W hc_eq (by v0m) (by v0m))
                    (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var p), B.bitAt (.var p),
                        carryForm A B (.var p), carryForm A B (.add (.var p) .one)]) 4
                      [.neg (.atom 0), .neg (.atom 1), .atom 3,
                       .iff (.atom 3) (.majS (.atom 0) (.atom 1) (.atom 2))] [] rfl)
                      (by v0m) (by v0m)))))))))

private def v0_zeroAbove_binSum (A B : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [zeroAbove A rTerm wTerm, zeroAbove B rTerm wTerm]
      [zeroAbove (binSumBV A B) (.add rTerm .one) wTerm] := by
  let qv := max (binSumBV A B).boundVar (max (NumTerm.add rTerm .one).maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le (.add rTerm .one) (.var qv)) (.neg ((binSumBV A B).bitAt (.var qv))))
    (fun q => .imp (.le (.add rTerm .one) (.var q)) (.neg ((binSumBV A B).bitAt (.var q))))
    (fun q _ =>
      ⟨fun ρ L _ => by
        have hr := evalSub_upd1_fresh qv (t := rTerm) (by dsimp only [qv, NumTerm.maxVar]; omega) (.var q) ρ L
        dsimp only [qv, evalSub, NumTerm.evalLen] at hr ⊢
        rw [hr, updateEnv_same]; rfl,
       (binSumBV A B).bitAt_shape [] (updateEnv NumTerm.var qv (.var q)) NumTerm.var (.var qv) (.var q)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [qv]; omega)])
        (fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
    (fun q _ => v0ImpR _ _
      (v0Cut1 (.le (.var q) wTerm)
        (v0A1 (.lt (.var q) wTerm) (.le (.var q) wTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (v0Cut1 (.le rTerm (.var q))
          (v0A1 (.le (.add rTerm .one) (.var q)) (.le rTerm (.var q)) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0Cut1 _ (v0W (v0_noCarry_of_zeroAbove A B rTerm (.var q) wTerm) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var q)) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_zeroAbove_at B rTerm wTerm (.var q)) (by v0m) (by v0m))
                (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var q), B.bitAt (.var q),
                    carryForm A B (.var q)]) 3
                  [.neg (.atom 0), .neg (.atom 1), .neg (.atom 2)]
                  [.neg (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))] rfl)
                  (by v0m) (by v0m))))))))

private def v0_zeroAbove_add_one (A : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [zeroAbove A rTerm wTerm] [zeroAbove (binSumBV A oneBV) (.add rTerm .one) wTerm] :=
  v0ArithOr (.eq rTerm .zero) (.le .one rTerm) rfl rfl
    (fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]
      by_cases h0 : rTerm.evalLen ρ L = 0
      · left; exact decide_eq_true h0
      · right; exact decide_eq_true (by omega))
    (by
      have hA0 : V0ExtProof [.eq rTerm .zero, zeroAbove A rTerm wTerm] [binEqForm A zeroBV wTerm] :=
        v0_binEq_intro A zeroBV wTerm [.eq rTerm .zero, zeroAbove A rTerm wTerm] [] fun k _ =>
          v0Cut1 (.le rTerm (.var k))
            (v0A1 (.eq rTerm .zero) (.le rTerm (.var k)) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var k)) (by v0m) (by v0m))
              (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var k)]) 1
                [.neg (.atom 0)] [.iff (.atom 0) (.const false)] rfl) (by v0m) (by v0m)))
      have hSum1 : V0ExtProof [binEqForm A zeroBV wTerm] [binEqForm oneBV (binSumBV A oneBV) wTerm] :=
        v0Cut1 (binEqForm oneBV oneBV wTerm) (v0W (v0_binEq_refl oneBV wTerm) (by v0m) (by v0m))
          (v0Cut1 (binEqForm (binSumBV A oneBV) (binSumBV zeroBV oneBV) wTerm)
            (v0W (v0_binEq_binSum_congr A zeroBV oneBV oneBV wTerm) (by v0m) (by v0m))
            (v0Cut1 (binEqForm (binSumBV zeroBV oneBV) (binSumBV oneBV zeroBV) wTerm)
              (v0W (v0_binSum_comm zeroBV oneBV wTerm) (by v0m) (by v0m))
              (v0Cut1 (binEqForm (binSumBV oneBV zeroBV) oneBV wTerm)
                (v0W (v0_binSum_zero oneBV wTerm) (by v0m) (by v0m))
                (v0Cut1 (binEqForm (binSumBV zeroBV oneBV) oneBV wTerm)
                  (v0W (v0_binEq_trans (binSumBV zeroBV oneBV) (binSumBV oneBV zeroBV) oneBV wTerm)
                    (by v0m) (by v0m))
                  (v0Cut1 (binEqForm (binSumBV A oneBV) oneBV wTerm)
                    (v0W (v0_binEq_trans (binSumBV A oneBV) (binSumBV zeroBV oneBV) oneBV wTerm)
                      (by v0m) (by v0m))
                    (v0W (v0_binEq_symm (binSumBV A oneBV) oneBV wTerm) (by v0m) (by v0m)))))))
      exact v0Cut1 (binEqForm A zeroBV wTerm) (v0W hA0 (by v0m) (by v0m))
        (v0Cut1 (binEqForm oneBV (binSumBV A oneBV) wTerm) (v0W hSum1 (by v0m) (by v0m))
          (v0Cut1 (zeroAbove oneBV .one wTerm) (v0W (v0_zeroAbove_oneBV wTerm) (by v0m) (by v0m))
            (v0Cut1 (zeroAbove (binSumBV A oneBV) .one wTerm)
              (v0W (v0_zeroAbove_congr oneBV (binSumBV A oneBV) .one wTerm) (by v0m) (by v0m))
              (v0Cut1 (.le .one (.add rTerm .one))
                (v0A1 (.eq rTerm .zero) (.le .one (.add rTerm .one)) rfl rfl
                  fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                (v0W (v0_zeroAbove_mono (binSumBV A oneBV) .one (.add rTerm .one) wTerm)
                  (by v0m) (by v0m)))))))
    (v0Cut1 (zeroAbove oneBV .one wTerm) (v0W (v0_zeroAbove_oneBV wTerm) (by v0m) (by v0m))
      (v0Cut1 (zeroAbove oneBV rTerm wTerm)
        (v0W (v0_zeroAbove_mono oneBV .one rTerm wTerm) (by v0m) (by v0m))
        (v0W (v0_zeroAbove_binSum A oneBV rTerm wTerm) (by v0m) (by v0m))))

private def v0_numOnes_zeroAbove (X U : Nat) (nTerm wTerm rTerm : NumTerm) :
    V0ExtProof [numOnesForm X U nTerm wTerm, .le rTerm nTerm]
      [zeroAbove (rowBV U rTerm wTerm) rTerm wTerm] := by
  let rv := max nTerm.maxVar wTerm.maxVar + 1
  have hind : V0ExtProof [numOnesForm X U nTerm wTerm]
      [.imp (.le rTerm nTerm) (zeroAbove (rowBV U rTerm wTerm) rTerm wTerm)] :=
    v0IndClean rv (fun t => .imp (.le t nTerm) (zeroAbove (rowBV U t wTerm) t wTerm)) rTerm
      (fun s => by
        let s1 := updateEnv NumTerm.var rv s
        have hn : ∀ ρ L, evalSub s1 ρ L nTerm = nTerm.evalLen ρ L :=
          fun ρ L => evalSub_upd1_fresh rv (t := nTerm) (by dsimp only [rv]; omega) s ρ L
        have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L wTerm = wTerm.evalLen ρ L :=
          fun ρ L _ => evalSub_upd1_fresh rv (t := wTerm) (by dsimp only [rv]; omega) s ρ L
        have ht : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var rv) = evalSub NumTerm.var ρ L s :=
          fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
        exact ⟨fun ρ L hC => by
            change (evalSub s1 ρ L (.var rv) ≤ evalSub s1 ρ L nTerm) ↔
              (evalSub NumTerm.var ρ L s ≤ evalSub NumTerm.var ρ L nTerm)
            rw [ht ρ L hC, hn ρ L, evalSub_id nTerm],
          sameArithShapeEnv_zeroAbove (sameBVEnv_rowBV U (.var rv) s wTerm wTerm ht hw) ht hw⟩)
      (v0ImpR _ _
        (v0Cut1 _ (v0W (v0_numOnes_base X U nTerm wTerm) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binEq_symm (rowBV U .zero wTerm) zeroBV wTerm) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_zeroAbove_zeroBV wTerm) (by v0m) (by v0m))
              (v0W (v0_zeroAbove_congr zeroBV (rowBV U .zero wTerm) .zero wTerm) (by v0m) (by v0m))))))
      (fun z _ => v0ImpR _ _
        (v0Cut1 (.le (.var z) nTerm)
          (v0A1 (.le (.add (.var z) .one) nTerm) (.le (.var z) nTerm) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0Cut1 (.lt (.var z) nTerm)
            (v0A1 (.le (.add (.var z) .one) nTerm) (.lt (.var z) nTerm) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (v0Cut1 (zeroAbove (rowBV U (.var z) wTerm) (.var z) wTerm)
              (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) nTerm,
                  zeroAbove (rowBV U (.var z) wTerm) (.var z) wTerm]) 2
                [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_numOnes_step_sum X U nTerm wTerm (.var z)) (by v0m) (by v0m))
                (v0AndL _ _
                  (v0CaseSplit (.mem (.var z) X)
                    (v0Cut1 (binEqForm (rowBV U (.add (.var z) .one) wTerm)
                        (binSumBV (rowBV U (.var z) wTerm) oneBV) wTerm)
                      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) X,
                          binEqForm (rowBV U (.add (.var z) .one) wTerm)
                            (binSumBV (rowBV U (.var z) wTerm) oneBV) wTerm]) 2
                        [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                      (v0Cut1 (binEqForm (binSumBV (rowBV U (.var z) wTerm) oneBV)
                          (rowBV U (.add (.var z) .one) wTerm) wTerm)
                        (v0W (v0_binEq_symm (rowBV U (.add (.var z) .one) wTerm)
                          (binSumBV (rowBV U (.var z) wTerm) oneBV) wTerm) (by v0m) (by v0m))
                        (v0Cut1 (zeroAbove (binSumBV (rowBV U (.var z) wTerm) oneBV)
                            (.add (.var z) .one) wTerm)
                          (v0W (v0_zeroAbove_add_one (rowBV U (.var z) wTerm) (.var z) wTerm)
                            (by v0m) (by v0m))
                          (v0W (v0_zeroAbove_congr (binSumBV (rowBV U (.var z) wTerm) oneBV)
                            (rowBV U (.add (.var z) .one) wTerm) (.add (.var z) .one) wTerm)
                            (by v0m) (by v0m)))))
                    (v0Cut1 (binEqForm (rowBV U (.add (.var z) .one) wTerm)
                        (rowBV U (.var z) wTerm) wTerm)
                      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) X,
                          binEqForm (rowBV U (.add (.var z) .one) wTerm)
                            (rowBV U (.var z) wTerm) wTerm]) 2
                        [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl)
                        (by v0m) (by v0m))
                      (v0Cut1 (binEqForm (rowBV U (.var z) wTerm)
                          (rowBV U (.add (.var z) .one) wTerm) wTerm)
                        (v0W (v0_binEq_symm (rowBV U (.add (.var z) .one) wTerm)
                          (rowBV U (.var z) wTerm) wTerm) (by v0m) (by v0m))
                        (v0Cut1 (.le (.var z) (.add (.var z) .one))
                          (v0W (v0ArithTrue (.le (.var z) (.add (.var z) .one)) rfl
                            fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
                          (v0Cut1 (zeroAbove (rowBV U (.var z) wTerm) (.add (.var z) .one) wTerm)
                            (v0W (v0_zeroAbove_mono (rowBV U (.var z) wTerm) (.var z)
                              (.add (.var z) .one) wTerm) (by v0m) (by v0m))
                            (v0W (v0_zeroAbove_congr (rowBV U (.var z) wTerm)
                              (rowBV U (.add (.var z) .one) wTerm) (.add (.var z) .one) wTerm)
                              (by v0m) (by v0m)))))))))))))
  exact v0Cut1 _ (v0W hind (by v0m) (by v0m))
    (v0W (buildV0ExtTT (v0EnvOf [.le rTerm nTerm, zeroAbove (rowBV U rTerm wTerm) rTerm wTerm]) 2
      [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))

private def v0_rowBV_eq_congr (U : Nat) (r₁ r₂ wTerm : NumTerm) :
    V0ExtProof [.eq r₁ r₂] [binEqForm (rowBV U r₁ wTerm) (rowBV U r₂ wTerm) wTerm] :=
  v0_binEq_intro (rowBV U r₁ wTerm) (rowBV U r₂ wTerm) wTerm [.eq r₁ r₂] [] fun k _ =>
    v0Cut1 (.eq (.add (.mul r₁ wTerm) (.var k)) (.add (.mul r₂ wTerm) (.var k)))
      (v0A1 (.eq r₁ r₂) (.eq (.add (.mul r₁ wTerm) (.var k)) (.add (.mul r₂ wTerm) (.var k))) rfl rfl
        fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
      (v0W (v0_memCong_iff (.add (.mul r₁ wTerm) (.var k)) (.add (.mul r₂ wTerm) (.var k)) U)
        (by v0m) (by v0m))

private def v0_zeroBV_binLe (B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binLeForm zeroBV B wTerm] :=
  v0IndPred (TermPredForm.ofCarry zeroBV (negBV B)).neg [] [] wTerm
    (.negR _ (v0_carry_zero zeroBV (negBV B)))
    (fun z _ =>
      v0Cut1 _ (v0W (v0_carry_succ zeroBV (negBV B) (.var z)) (by v0m) (by v0m))
        (v0W (buildV0ExtTT (v0EnvOf [(negBV B).bitAt (.var z),
            carryForm zeroBV (negBV B) (.var z),
            carryForm zeroBV (negBV B) (.add (.var z) .one)]) 3
          [.neg (.atom 1), .iff (.atom 2) (.majS (.const false) (.atom 0) (.atom 1))]
          [.neg (.atom 2)] rfl)
          (by dsimp only [TermPredForm.neg, TermPredForm.ofCarry]; v0m)
          (by dsimp only [TermPredForm.neg, TermPredForm.ofCarry]; v0m)))

private def v0_binLe_self_add_one (A : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [.neg (carryForm oneBV A wTerm)] [binLeForm A (binSumBV A oneBV) wTerm] :=
  v0Cut1 (binLeForm zeroBV oneBV wTerm) (v0W (v0_zeroBV_binLe oneBV wTerm) (by v0m) (by v0m))
    (v0Cut1 _ (v0W (v0_binLe_add_mono zeroBV oneBV A wTerm) (by v0m) (by v0m))
      (v0AndL _ _
        (v0Cut1 (binEqForm (binSumBV zeroBV A) (binSumBV A zeroBV) wTerm)
          (v0W (v0_binSum_comm zeroBV A wTerm) (by v0m) (by v0m))
          (v0Cut1 (binEqForm (binSumBV A zeroBV) A wTerm)
            (v0W (v0_binSum_zero A wTerm) (by v0m) (by v0m))
            (v0Cut1 (binEqForm (binSumBV zeroBV A) A wTerm)
              (v0W (v0_binEq_trans (binSumBV zeroBV A) (binSumBV A zeroBV) A wTerm) (by v0m) (by v0m))
              (v0Cut1 (binEqForm (binSumBV oneBV A) (binSumBV A oneBV) wTerm)
                (v0W (v0_binSum_comm oneBV A wTerm) (by v0m) (by v0m))
                (v0Cut1 (binLeForm A (binSumBV oneBV A) wTerm)
                  (v0W (v0_binLe_congr_left (binSumBV zeroBV A) A (binSumBV oneBV A) wTerm)
                    (by v0m) (by v0m))
                  (v0W (v0_binLe_congr_right A (binSumBV oneBV A) (binSumBV A oneBV) wTerm)
                    (by v0m) (by v0m)))))))))

private def v0_php_add_mono_r (A B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binLeForm B₁ B₂ wTerm, .neg (carryForm B₂ A wTerm)]
      [binLeForm (binSumBV A B₁) (binSumBV A B₂) wTerm] :=
  v0Cut1 _ (v0W (v0_binLe_add_mono B₁ B₂ A wTerm) (by v0m) (by v0m))
    (v0AndL _ _
      (v0Cut1 (binEqForm (binSumBV B₁ A) (binSumBV A B₁) wTerm)
        (v0W (v0_binSum_comm B₁ A wTerm) (by v0m) (by v0m))
        (v0Cut1 (binEqForm (binSumBV B₂ A) (binSumBV A B₂) wTerm)
          (v0W (v0_binSum_comm B₂ A wTerm) (by v0m) (by v0m))
          (v0Cut1 (binLeForm (binSumBV A B₁) (binSumBV B₂ A) wTerm)
            (v0W (v0_binLe_congr_left (binSumBV B₁ A) (binSumBV A B₁) (binSumBV B₂ A) wTerm)
              (by v0m) (by v0m))
            (v0W (v0_binLe_congr_right (binSumBV A B₁) (binSumBV B₂ A) (binSumBV A B₂) wTerm)
              (by v0m) (by v0m))))))

private def v0_php_add_cancel_l (C A B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binLeForm (binSumBV C A) (binSumBV C B) wTerm,
        .neg (carryForm A C wTerm), .neg (carryForm B C wTerm)]
      [binLeForm A B wTerm] :=
  v0Cut1 (binEqForm (binSumBV C A) (binSumBV A C) wTerm)
    (v0W (v0_binSum_comm C A wTerm) (by v0m) (by v0m))
    (v0Cut1 (binEqForm (binSumBV C B) (binSumBV B C) wTerm)
      (v0W (v0_binSum_comm C B wTerm) (by v0m) (by v0m))
      (v0Cut1 (binLeForm (binSumBV A C) (binSumBV C B) wTerm)
        (v0W (v0_binLe_congr_left (binSumBV C A) (binSumBV A C) (binSumBV C B) wTerm) (by v0m) (by v0m))
        (v0Cut1 (binLeForm (binSumBV A C) (binSumBV B C) wTerm)
          (v0W (v0_binLe_congr_right (binSumBV A C) (binSumBV C B) (binSumBV B C) wTerm) (by v0m) (by v0m))
          (v0W (v0_binLe_add_cancel A B C wTerm) (by v0m) (by v0m)))))

/-- Totality clause of the relational Pigeonhole Principle `PHP^n_{n+1}` (`n = x₀` holes,
`n + 1` pigeons, relation encoded in string variable `X₀` via row-major index `i * n + j`):
`∀ i < n + 1, ∃ j < n, (i * n + j) ∈ X₀`. -/
@[reducible] def phpTotForm : SigmaB0Form :=
  .bAll 1 (.add (.var 0) .one)
    (.bEx 2 (.var 0) (.mem (.add (.mul (.var 1) (.var 0)) (.var 2)) 0))

/-- Injectivity clause of the relational Pigeonhole Principle `PHP^n_{n+1}`:
no two distinct pigeons `i₁ ≠ i₂ < n + 1` map to the same hole `j < n`. -/
def phpInjForm : SigmaB0Form :=
  .bAll 1 (.add (.var 0) .one)
    (.bAll 2 (.add (.var 0) .one)
      (.bAll 3 (.var 0)
        (.neg (.and (.neg (.eq (.var 1) (.var 2)))
          (.and (.mem (.add (.mul (.var 1) (.var 0)) (.var 3)) 0)
                (.mem (.add (.mul (.var 2) (.var 0)) (.var 3)) 0))))))

/-- Relational Pigeonhole Principle hypothesis `PHP^n_{n+1}` (`phpTotForm ∧ phpInjForm`), asserting
that `X₀` encodes a total injective relation from `n + 1` pigeons (`< x₀ + 1`) into `n` holes
(`< x₀`). Refutable in `VTC⁰` (`vtc0_refutes_php`), whereas `V⁰` cannot refute `PHP`. -/
@[reducible] def phpSigmaB0Form : SigmaB0Form := .and phpTotForm phpInjForm

private abbrev phpN : NumTerm := .var 0
private abbrev phpN1 : NumTerm := .add phpN .one
private abbrev phpM : NumTerm := .add phpN1 .one
private abbrev phpLZ : NumTerm := .mul phpM phpN
private abbrev phpBnd : NumTerm := .add phpLZ phpM
private abbrev phpBnd1 : NumTerm := .add phpBnd .one
private abbrev phpBnd2 : NumTerm := .add phpBnd1 .one
private abbrev phpW : NumTerm := .add phpBnd2 (.add .one .one)

private def phpCompOnesForm : SigmaB0Form :=
  .bAll 10 phpN1 (.iff (.mem (.var 10) 2) (.const true))

private def phpCompHPsi : SigmaB0Form :=
  .bEx 12 phpM
    (.bEx 13 phpN
      (.and (.eq (.var 11) (.add (.mul (.var 12) phpN) (.var 13)))
        (.bEx 14 (.var 12) (.mem (.add (.mul (.var 14) phpN) (.var 13)) 0))))

private abbrev phpCompHForm : SigmaB0Form :=
  .bAll 11 phpLZ (.iff (.mem (.var 11) 4) phpCompHPsi)

private theorem phpCompHPsi_shape (iv : Nat) (hiv : 14 < iv) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 11 (.var iv)) NumTerm.var phpCompHPsi
      (.bEx 12 phpM
        (.bEx 13 phpN
          (.and (.eq (.var iv) (.add (.mul (.var 12) phpN) (.var 13)))
            (.bEx 14 (.var 12) (.mem (.add (.mul (.var 14) phpN) (.var 13)) 0))))) := by
  let s1 := updateEnv NumTerm.var 11 (.var iv)
  refine ⟨fun _ _ _ => by dsimp only [s1, phpM, phpN1, phpN, evalSub, NumTerm.evalLen, updateEnv]; rfl,
    fun s12 => ?_⟩
  refine ⟨fun _ _ _ => by dsimp only [s1, phpN, evalSub, NumTerm.evalLen, updateEnv]; rfl,
    fun s13 => ?_⟩
  refine ⟨fun ρ L _ => ?_, ⟨fun _ _ _ => ?_, fun s14 => ⟨rfl, fun ρ L _ => ?_⟩⟩⟩
  · dsimp only [s1, phpN]
    simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
      updateEnv_ne _ _ (by decide : (11 : Nat) ≠ 13), updateEnv_ne _ _ (by decide : (11 : Nat) ≠ 12),
      updateEnv_ne _ _ (by omega : iv ≠ 13), updateEnv_ne _ _ (by omega : iv ≠ 12),
      updateEnv_ne _ _ (by decide : (12 : Nat) ≠ 13), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13),
      updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 12), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 11)]
  · simp only [evalSub_atVar, updateEnv_ne _ _ (by decide : (12 : Nat) ≠ 13), updateEnv_same]
  · dsimp only [s1, phpN]
    simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
      updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 14), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13),
      updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 12), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 11),
      updateEnv_ne _ _ (by decide : (13 : Nat) ≠ 14)]

private def v0_phpCompH_at (idx : NumTerm) (iv : Nat) (hiv : 14 < iv) :
    V0ExtProof [.eq (.var iv) idx, phpCompHForm, .lt (.var iv) phpLZ]
      [(SigmaB0Form.mem idx 4).iff
        (.bEx 12 phpM
          (.bEx 13 phpN
            (.and (.eq (.var iv) (.add (.mul (.var 12) phpN) (.var 13)))
              (.bEx 14 (.var 12) (.mem (.add (.mul (.var 14) phpN) (.var 13)) 0)))))] := by
  have hsh := phpCompHPsi_shape iv hiv
  have h11 : ∀ ρ L, evalSub (updateEnv NumTerm.var 11 (.var iv)) ρ L (.var 11) = ρ iv :=
    fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  exact v0W (v0BAllUse 11 phpLZ (.var iv)
    (Γ := [.eq (.var iv) idx, .lt (.var iv) phpLZ])
    (Δ := [(SigmaB0Form.mem idx 4).iff
      (.bEx 12 phpM (.bEx 13 phpN (.and (.eq (.var iv) (.add (.mul (.var 12) phpN) (.var 13)))
        (.bEx 14 (.var 12) (.mem (.add (.mul (.var 14) phpN) (.var 13)) 0)))))])
    (.iff (.mem (.var 11) 4) phpCompHPsi)
    (.iff (.mem (.var iv) 4) _)
    (sameShape_iff ⟨rfl, fun ρ L _ => h11 ρ L⟩ hsh)
    (v0W (.ax (.lt (.var iv) phpLZ)) (by v0m) (by v0m))
    (v0Cut1 _ (v0W (v0_memCong_iff (.var iv) idx 4) (by v0m) (by v0m))
      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var iv) 4, .mem idx 4,
          .bEx 12 phpM (.bEx 13 phpN
            (.and (.eq (.var iv) (.add (.mul (.var 12) phpN) (.var 13)))
              (.bEx 14 (.var 12) (.mem (.add (.mul (.var 14) phpN) (.var 13)) 0))))]) 3
        [.iff (.atom 0) (.atom 2), .iff (.atom 0) (.atom 1)] [.iff (.atom 1) (.atom 2)] rfl)
        (by v0m) (by v0m))))
    (by dsimp only [phpCompHForm]; v0m) (by v0m)

private def v0_phpH_mem_of_wit (kTerm jTerm iTerm : NumTerm) :
    V0ExtProof [phpCompHForm, .lt kTerm phpM, .lt jTerm phpN, .lt iTerm kTerm,
        .mem (.add (.mul iTerm phpN) jTerm) 0]
      [.mem (.add (.mul kTerm phpN) jTerm) 4] :=
  let idx := NumTerm.add (.mul kTerm phpN) jTerm
  let b0 := max kTerm.maxVar (max jTerm.maxVar iTerm.maxVar) + 15
  v0LetVar idx b0 fun iv hiv =>
    v0LetVar kTerm iv fun kv hkv =>
      v0LetVar jTerm kv fun jv hjv =>
        v0LetVar iTerm jv fun uv huv => by
          have hiv14 : 14 < iv := fresh_gt_of_let (by dsimp only [b0]; omega) hiv
          have h_iv_kv : iv < kv := fresh_gt_of_let le_rfl hkv
          have h_kv_jv : kv < jv := fresh_gt_of_let le_rfl hjv
          have h_jv_uv : jv < uv := fresh_gt_of_let le_rfl huv
          clear hiv hkv hjv huv
          have hltL : V0ExtProof [.eq (.var iv) idx, .lt kTerm phpM, .lt jTerm phpN]
              [.lt (.var iv) phpLZ] :=
            v0A3 (.eq (.var iv) idx) (.lt kTerm phpM) (.lt jTerm phpN) (.lt (.var iv) phpLZ)
              rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [idx, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
                have hm := Nat.mul_le_mul_right (ρ 0)
                  (show kTerm.evalLen ρ L + 1 ≤ ((ρ 0 + 1) + 1) by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm; omega
          have hkv_lt : V0ExtProof [.eq (.var kv) kTerm, .lt kTerm phpM] [.lt (.var kv) phpM] :=
            v0A2 (.eq (.var kv) kTerm) (.lt kTerm phpM) (.lt (.var kv) phpM) rfl rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          have hjv_lt : V0ExtProof [.eq (.var jv) jTerm, .lt jTerm phpN] [.lt (.var jv) phpN] :=
            v0A2 (.eq (.var jv) jTerm) (.lt jTerm phpN) (.lt (.var jv) phpN) rfl rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          have huv_lt : V0ExtProof [.eq (.var uv) iTerm, .eq (.var kv) kTerm, .lt iTerm kTerm]
              [.lt (.var uv) (.var kv)] :=
            v0A3 (.eq (.var uv) iTerm) (.eq (.var kv) kTerm) (.lt iTerm kTerm) (.lt (.var uv) (.var kv))
              rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; omega
          have hiv_eq : V0ExtProof [.eq (.var iv) idx, .eq (.var kv) kTerm, .eq (.var jv) jTerm]
              [.eq (.var iv) (.add (.mul (.var kv) phpN) (.var jv))] :=
            v0A3 (.eq (.var iv) idx) (.eq (.var kv) kTerm) (.eq (.var jv) jTerm)
              (.eq (.var iv) (.add (.mul (.var kv) phpN) (.var jv))) rfl rfl rfl rfl
              fun ρ L h1 h2 h3 => by
                dsimp only [idx, phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
                rw [h1, h2, h3]
          have hmem_uv : V0ExtProof [.eq (.var uv) iTerm, .eq (.var jv) jTerm,
              .mem (.add (.mul iTerm phpN) jTerm) 0]
              [.mem (.add (.mul (.var uv) phpN) (.var jv)) 0] :=
            v0Cut1 (.eq (.add (.mul iTerm phpN) jTerm) (.add (.mul (.var uv) phpN) (.var jv)))
              (v0A2 (.eq (.var uv) iTerm) (.eq (.var jv) jTerm)
                (.eq (.add (.mul iTerm phpN) jTerm) (.add (.mul (.var uv) phpN) (.var jv))) rfl rfl rfl
                fun ρ L h1 h2 => by
                  dsimp only [phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2])
              (v0Cut1 _ (v0W (v0_memCong_iff (.add (.mul iTerm phpN) jTerm)
                  (.add (.mul (.var uv) phpN) (.var jv)) 0) (by v0m) (by v0m))
                (v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul iTerm phpN) jTerm) 0,
                    .mem (.add (.mul (.var uv) phpN) (.var jv)) 0]) 2
                  [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m)))
          let mkEx14 (tk tj : NumTerm) : SigmaB0Form :=
            .bEx 14 tk (.mem (.add (.mul (.var 14) phpN) tj) 0)
          let mkAnd13 (tk tj : NumTerm) : SigmaB0Form :=
            .and (.eq (.var iv) (.add (.mul tk phpN) tj)) (mkEx14 tk tj)
          let mkEx13 (tk : NumTerm) : SigmaB0Form := .bEx 13 phpN (mkAnd13 tk (.var 13))
          have hex14 : V0ExtProof [.lt (.var uv) (.var kv),
              .mem (.add (.mul (.var uv) phpN) (.var jv)) 0] [mkEx14 (.var kv) (.var jv)] :=
            v0BExWit 14 (.var kv) (.var uv)
              (.mem (.add (.mul (.var 14) phpN) (.var jv)) 0)
              (.mem (.add (.mul (.var uv) phpN) (.var jv)) 0)
              ⟨rfl, fun _ _ _ => by
                dsimp only [phpN]
                simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                  updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 14),
                  updateEnv_ne _ _ (by omega : jv ≠ 14)]⟩
              (v0W (.ax (.lt (.var uv) (.var kv))) (by v0m) (by v0m))
              (v0W (.ax (.mem (.add (.mul (.var uv) phpN) (.var jv)) 0)) (by v0m) (by v0m))
          have hex13 : V0ExtProof [.lt (.var jv) phpN,
              .eq (.var iv) (.add (.mul (.var kv) phpN) (.var jv)),
              mkEx14 (.var kv) (.var jv)] [mkEx13 (.var kv)] :=
            v0BExWit 13 phpN (.var jv) (mkAnd13 (.var kv) (.var 13)) (mkAnd13 (.var kv) (.var jv))
              ⟨fun ρ L _ => by
                dsimp only [phpN]
                simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                  updateEnv_ne _ _ (by omega : iv ≠ 13), updateEnv_ne _ _ (by omega : kv ≠ 13),
                  updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13)],
               ⟨fun _ _ _ => by simp only [evalSub_atVar, updateEnv_ne _ _ (by omega : kv ≠ 13)],
                fun s14 => ⟨rfl, fun _ _ _ => by
                  dsimp only [phpN]
                  simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                    updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 14),
                    updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13),
                    updateEnv_ne _ _ (by decide : (13 : Nat) ≠ 14),
                    updateEnv_ne _ _ (by omega : jv ≠ 14)]⟩⟩⟩
              (v0W (.ax (.lt (.var jv) phpN)) (by v0m) (by v0m))
              (.andR _ _
                (v0W (.ax (.eq (.var iv) (.add (.mul (.var kv) phpN) (.var jv)))) (by v0m) (by v0m))
                (v0W (.ax (mkEx14 (.var kv) (.var jv))) (by v0m) (by v0m)))
          have hex12 : V0ExtProof [.lt (.var kv) phpM, mkEx13 (.var kv)]
              [.bEx 12 phpM (mkEx13 (.var 12))] :=
            v0BExWit 12 phpM (.var kv) (mkEx13 (.var 12)) (mkEx13 (.var kv))
              ⟨fun _ _ _ => by dsimp only [phpN, evalSub, NumTerm.evalLen, updateEnv]; rfl,
               fun s13 =>
                 ⟨fun ρ L _ => by
                    dsimp only [phpN]
                    simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                      updateEnv_ne _ _ (by omega : iv ≠ 13), updateEnv_ne _ _ (by omega : iv ≠ 12),
                      updateEnv_ne _ _ (by decide : (12 : Nat) ≠ 13),
                      updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13),
                      updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 12),
                      updateEnv_ne _ _ (by omega : kv ≠ 13)],
                  ⟨fun _ _ _ => by
                      simp only [evalSub_atVar, updateEnv_same,
                        updateEnv_ne _ _ (by decide : (12 : Nat) ≠ 13),
                        updateEnv_ne _ _ (by omega : kv ≠ 13)],
                   fun s14 => ⟨rfl, fun _ _ _ => by
                      dsimp only [phpN]
                      simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                        updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 14),
                        updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13),
                        updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 12),
                        updateEnv_ne _ _ (by decide : (13 : Nat) ≠ 14)]⟩⟩⟩⟩
              (v0W (.ax (.lt (.var kv) phpM)) (by v0m) (by v0m))
              (v0W (.ax (mkEx13 (.var kv))) (by v0m) (by v0m))
          exact v0Cut1 (.lt (.var iv) phpLZ) (v0W hltL (by v0m) (by v0m))
            (v0Cut1 (.lt (.var kv) phpM) (v0W hkv_lt (by v0m) (by v0m))
              (v0Cut1 (.lt (.var jv) phpN) (v0W hjv_lt (by v0m) (by v0m))
                (v0Cut1 (.lt (.var uv) (.var kv)) (v0W huv_lt (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hiv_eq (by v0m) (by v0m))
                    (v0Cut1 _ (v0W hmem_uv (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hex14 (by v0m) (by v0m))
                        (v0Cut1 _ (v0W hex13 (by v0m) (by v0m))
                          (v0Cut1 _ (v0W hex12 (by v0m) (by v0m))
                            (v0Cut1 _ (v0W (v0_phpCompH_at idx iv hiv14) (by v0m) (by v0m))
                              (v0W (buildV0ExtTT (v0EnvOf [.mem idx 4, .bEx 12 phpM (mkEx13 (.var 12))]) 2
                                [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl)
                                (by v0m) (by v0m)))))))))))

private def v0_phpH_elim {Γ Δ : List SigmaB0Form} (kTerm jTerm : NumTerm) (bound : Nat)
    (hComp : phpCompHForm ∈ Γ) (hk : SigmaB0Form.lt kTerm phpM ∈ Γ)
    (hj : SigmaB0Form.lt jTerm phpN ∈ Γ)
    (hm4 : SigmaB0Form.mem (.add (.mul kTerm phpN) jTerm) 4 ∈ Γ)
    (hbody : ∀ i : Nat, bound < i →
      V0ExtProof (.lt (.var i) kTerm :: .mem (.add (.mul (.var i) phpN) jTerm) 0 :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  let idx := NumTerm.add (.mul kTerm phpN) jTerm
  let b0 := bound + 15
  v0LetVar idx b0 fun iv hiv => by
    have hiv_b : bound < iv := fresh_gt_of_let (by dsimp only [b0]; omega) hiv
    have hiv14 : 14 < iv := fresh_gt_of_let (by dsimp only [b0]; omega) hiv
    clear hiv
    have hltL : V0ExtProof [.eq (.var iv) idx, .lt kTerm phpM, .lt jTerm phpN] [.lt (.var iv) phpLZ] :=
      v0A3 (.eq (.var iv) idx) (.lt kTerm phpM) (.lt jTerm phpN) (.lt (.var iv) phpLZ)
        rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
          dsimp only [idx, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
          have hm := Nat.mul_le_mul_right (ρ 0) (show kTerm.evalLen ρ L + 1 ≤ ((ρ 0 + 1) + 1) by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
    let mkAnd13 (tk tj : NumTerm) : SigmaB0Form :=
      .and (.eq (.var iv) (.add (.mul tk phpN) tj))
        (.bEx 14 tk (.mem (.add (.mul (.var 14) phpN) tj) 0))
    let mkEx13 (tk : NumTerm) : SigmaB0Form := .bEx 13 phpN (mkAnd13 tk (.var 13))
    have hiff := v0_phpCompH_at idx iv hiv14
    exact v0Cut1 (.lt (.var iv) phpLZ)
      (v0W hltL (v0MemCons (.head _) (v0MemCons (.tail _ hk) (v0MemCons (.tail _ hj) v0MemNil))) (by v0m))
      (v0Cut1 _
        (v0W hiff (v0MemCons (.tail _ (.head _))
          (v0MemCons (.tail _ (.tail _ hComp)) (v0MemCons (.head _) v0MemNil))) (by v0m))
        (v0Cut1 (.bEx 12 phpM (mkEx13 (.var 12)))
          (v0W (buildV0ExtTT (v0EnvOf [.mem idx 4, .bEx 12 phpM (mkEx13 (.var 12))]) 2
            [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl)
            (v0MemCons (.tail _ (.tail _ (.tail _ hm4))) (v0MemCons (.head _) v0MemNil)) (by v0m))
          (v0BExElimBnd 12 phpM (mkEx13 (.var 12)) iv (fun k2 => mkEx13 (.var k2))
            (fun k2 hk2 =>
              ⟨fun _ _ _ => by dsimp only [phpN, evalSub, NumTerm.evalLen, updateEnv]; rfl,
               fun s13 =>
                 ⟨fun ρ L _ => by
                    dsimp only [phpN]
                    simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                      updateEnv_ne _ _ (by omega : iv ≠ 13), updateEnv_ne _ _ (by omega : iv ≠ 12),
                      updateEnv_ne _ _ (by decide : (12 : Nat) ≠ 13), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13),
                      updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 12), updateEnv_ne _ _ (by omega : k2 ≠ 13)],
                  ⟨fun _ _ _ => by
                      simp only [evalSub_atVar, updateEnv_same,
                        updateEnv_ne _ _ (by decide : (12 : Nat) ≠ 13), updateEnv_ne _ _ (by omega : k2 ≠ 13)],
                   fun s14 => ⟨rfl, fun _ _ _ => by
                      dsimp only [phpN]
                      simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                        updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 14), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13),
                        updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 12),
                        updateEnv_ne _ _ (by decide : (13 : Nat) ≠ 14)]⟩⟩⟩⟩)
            fun k2 hk2 => v0SwapL _ _
              (v0BExElimBnd 13 phpN (mkAnd13 (.var k2) (.var 13)) k2
                (fun j2 => mkAnd13 (.var k2) (.var j2))
                (fun j2 hj2 =>
                  ⟨fun ρ L _ => by
                    dsimp only [phpN]
                    simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                      updateEnv_ne _ _ (by omega : iv ≠ 13), updateEnv_ne _ _ (by omega : k2 ≠ 13),
                      updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13)],
                   ⟨fun _ _ _ => by simp only [evalSub_atVar, updateEnv_ne _ _ (by omega : k2 ≠ 13)],
                    fun s14 => ⟨rfl, fun _ _ _ => by
                      dsimp only [phpN]
                      simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                        updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 14), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 13),
                        updateEnv_ne _ _ (by decide : (13 : Nat) ≠ 14), updateEnv_ne _ _ (by omega : j2 ≠ 14)]⟩⟩⟩)
                fun j2 hj2 => v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _
                  (v0BExElimBnd 14 (.var k2)
                    (.mem (.add (.mul (.var 14) phpN) (.var j2)) 0) j2
                    (fun i2 => .mem (.add (.mul (.var i2) phpN) (.var j2)) 0)
                    (fun i2 _ =>
                      ⟨rfl, fun _ _ _ => by
                        dsimp only [phpN]
                        simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                          updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 14),
                          updateEnv_ne _ _ (by omega : j2 ≠ 14)]⟩)
                    fun i2 hi2 => by
                      have hi_bnd : bound < i2 := by omega
                      have heq_idx : V0ExtProof [.eq (.var iv) idx,
                          .eq (.var iv) (.add (.mul (.var k2) phpN) (.var j2))]
                          [.eq idx (.add (.mul (.var k2) phpN) (.var j2))] :=
                        v0A2 (.eq (.var iv) idx) (.eq (.var iv) (.add (.mul (.var k2) phpN) (.var j2)))
                          (.eq idx (.add (.mul (.var k2) phpN) (.var j2))) rfl rfl rfl
                          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
                      have heq_k : V0ExtProof [.eq idx (.add (.mul (.var k2) phpN) (.var j2)),
                          .lt jTerm phpN, .lt (.var j2) phpN] [.eq (.var k2) kTerm] :=
                        v0A3 (.eq idx (.add (.mul (.var k2) phpN) (.var j2)))
                          (.lt jTerm phpN) (.lt (.var j2) phpN) (.eq (.var k2) kTerm)
                          rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                            dsimp only [idx, phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
                            if hlt : ρ k2 < kTerm.evalLen ρ L then
                              have hm := Nat.mul_le_mul_right (ρ 0) (show ρ k2 + 1 ≤ kTerm.evalLen ρ L by omega)
                              rw [Nat.add_mul, Nat.one_mul] at hm; omega
                            else if hgt : kTerm.evalLen ρ L < ρ k2 then
                              have hm := Nat.mul_le_mul_right (ρ 0) (show kTerm.evalLen ρ L + 1 ≤ ρ k2 by omega)
                              rw [Nat.add_mul, Nat.one_mul] at hm; omega
                            else
                              omega
                      have heq_j : V0ExtProof [.eq idx (.add (.mul (.var k2) phpN) (.var j2)),
                          .eq (.var k2) kTerm] [.eq (.var j2) jTerm] :=
                        v0A2 (.eq idx (.add (.mul (.var k2) phpN) (.var j2))) (.eq (.var k2) kTerm)
                          (.eq (.var j2) jTerm) rfl rfl rfl fun ρ L h1 h2 => by
                            dsimp only [idx, phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                            rw [h2] at h1; omega
                      have hi_lt : V0ExtProof [.lt (.var i2) (.var k2), .eq (.var k2) kTerm]
                          [.lt (.var i2) kTerm] :=
                        v0A2 (.lt (.var i2) (.var k2)) (.eq (.var k2) kTerm) (.lt (.var i2) kTerm)
                          rfl rfl rfl fun ρ L h1 h2 => by
                            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
                      have hmem_j : V0ExtProof [.eq (.var j2) jTerm,
                          .mem (.add (.mul (.var i2) phpN) (.var j2)) 0]
                          [.mem (.add (.mul (.var i2) phpN) jTerm) 0] :=
                        v0Cut1 (.eq (.add (.mul (.var i2) phpN) (.var j2))
                            (.add (.mul (.var i2) phpN) jTerm))
                          (v0A1 (.eq (.var j2) jTerm)
                            (.eq (.add (.mul (.var i2) phpN) (.var j2))
                              (.add (.mul (.var i2) phpN) jTerm)) rfl rfl
                            fun ρ L h1 => by dsimp only [phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
                          (v0Cut1 _ (v0W (v0_memCong_iff (.add (.mul (.var i2) phpN) (.var j2))
                              (.add (.mul (.var i2) phpN) jTerm) 0) (by v0m) (by v0m))
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var i2) phpN) (.var j2)) 0,
                                .mem (.add (.mul (.var i2) phpN) jTerm) 0]) 2
                              [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m)))
                      exact v0Cut1 (.eq idx (.add (.mul (.var k2) phpN) (.var j2)))
                        (v0W heq_idx (by v0m) (by v0m))
                        (v0Cut1 (.eq (.var k2) kTerm)
                          (v0W heq_k (by v0m) (by v0m))
                          (v0Cut1 (.eq (.var j2) jTerm) (v0W heq_j (by v0m) (by v0m))
                            (v0Cut1 (.lt (.var i2) kTerm) (v0W hi_lt (by v0m) (by v0m))
                              (v0Cut1 (.mem (.add (.mul (.var i2) phpN) jTerm) 0)
                                (v0W hmem_j (by v0m) (by v0m))
                                (v0W (hbody i2 hi_bnd)
                                  (fun x hx => match hx with
                                    | .head _ => .tail _ (.head _)
                                    | .tail _ (.head _) => .head _
                                    | .tail _ (.tail _ hx0) =>
                                      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                                        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx0)))))))))))))
                                  (fun _ h => h)))))))))))))

private abbrev phpC (r : NumTerm) : BitVecForm := rowBV 5 r phpW
private abbrev phpA (k : NumTerm) : BitVecForm := rowBV 5 (.mul k phpN) phpW
private abbrev phpCnt (r : NumTerm) : BitVecForm := rowBV 3 r phpW

private abbrev phpCtx : List SigmaB0Form :=
  [phpTotForm, phpInjForm, phpCompHForm,
   numOnesForm 4 5 phpLZ phpW, numOnesForm 2 3 phpN1 phpW, phpCompOnesForm]

private def v0_phpC_zeroAbove (rTerm : NumTerm) :
    V0ExtProof [.le rTerm phpLZ, numOnesForm 4 5 phpLZ phpW]
      [zeroAbove (phpC rTerm) phpBnd phpW] :=
  v0Cut1 (zeroAbove (phpC rTerm) rTerm phpW)
    (v0W (v0_numOnes_zeroAbove 4 5 phpLZ phpW rTerm) (by v0m) (by v0m))
    (v0Cut1 (.le rTerm phpBnd)
      (v0A1 (.le rTerm phpLZ) (.le rTerm phpBnd) rfl rfl
        fun ρ L h1 => by dsimp only [phpBnd, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (v0W (v0_zeroAbove_mono (phpC rTerm) rTerm phpBnd phpW) (by v0m) (by v0m)))

private def v0_phpCnt_zeroAbove (rTerm : NumTerm) :
    V0ExtProof [.le rTerm phpN1, numOnesForm 2 3 phpN1 phpW]
      [zeroAbove (phpCnt rTerm) phpBnd phpW] :=
  v0Cut1 (zeroAbove (phpCnt rTerm) rTerm phpW)
    (v0W (v0_numOnes_zeroAbove 2 3 phpN1 phpW rTerm) (by v0m) (by v0m))
    (v0Cut1 (.le rTerm phpBnd)
      (v0A1 (.le rTerm phpN1) (.le rTerm phpBnd) rfl rfl
        fun ρ L h1 => by
          dsimp only [phpBnd, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (v0W (v0_zeroAbove_mono (phpCnt rTerm) rTerm phpBnd phpW) (by v0m) (by v0m)))

private def v0_oneBV_phpBnd : V0ExtProof [] [zeroAbove oneBV phpBnd phpW] :=
  v0Cut1 (zeroAbove oneBV .one phpW) (v0_zeroAbove_oneBV phpW)
    (v0Cut1 (.le .one phpBnd)
      (v0W (v0ArithTrue (.le .one phpBnd) rfl fun _ _ => by
        dsimp only [phpBnd, phpM, phpN1, phpN, satArithAtom, NumTerm.evalLen]
        exact decide_eq_true (by omega)) (by v0m) (by v0m))
      (v0W (v0_zeroAbove_mono oneBV .one phpBnd phpW) (by v0m) (by v0m)))

private def v0_php_za0_to_1 (X : BitVecForm) :
    V0ExtProof [zeroAbove X phpBnd phpW] [zeroAbove X phpBnd1 phpW] :=
  v0Cut1 (.le phpBnd phpBnd1)
    (v0W (v0ArithTrue (.le phpBnd phpBnd1) rfl fun _ _ => by
      dsimp only [phpBnd1, satArithAtom, NumTerm.evalLen]
      exact decide_eq_true (by omega)) (by v0m) (by v0m))
    (v0W (v0_zeroAbove_mono X phpBnd phpBnd1 phpW) (by v0m) (by v0m))

private def v0_php_noCarry0 (X Y : BitVecForm) :
    V0ExtProof [zeroAbove X phpBnd phpW, zeroAbove Y phpBnd phpW]
      [.neg (carryForm X Y phpW)] :=
  v0Cut1 (.le (.add phpBnd .one) phpW)
    (v0W (v0ArithTrue (.le (.add phpBnd .one) phpW) rfl fun _ _ => by
      dsimp only [phpW, phpBnd2, phpBnd1, satArithAtom, NumTerm.evalLen]
      exact decide_eq_true (by omega)) (by v0m) (by v0m))
    (v0Cut1 (.le phpW phpW)
      (v0W (v0ArithTrue (.le phpW phpW) rfl fun _ _ => by simp [satArithAtom]) (by v0m) (by v0m))
      (v0W (v0_noCarry_of_zeroAbove X Y phpBnd phpW phpW) (by v0m) (by v0m)))

private def v0_php_noCarry1 (X Y : BitVecForm) :
    V0ExtProof [zeroAbove X phpBnd1 phpW, zeroAbove Y phpBnd1 phpW]
      [.neg (carryForm X Y phpW)] :=
  v0Cut1 (.le (.add phpBnd1 .one) phpW)
    (v0W (v0ArithTrue (.le (.add phpBnd1 .one) phpW) rfl fun _ _ => by
      dsimp only [phpW, phpBnd2, satArithAtom, NumTerm.evalLen]
      exact decide_eq_true (by omega)) (by v0m) (by v0m))
    (v0Cut1 (.le phpW phpW)
      (v0W (v0ArithTrue (.le phpW phpW) rfl fun _ _ => by simp [satArithAtom]) (by v0m) (by v0m))
      (v0W (v0_noCarry_of_zeroAbove X Y phpBnd1 phpW phpW) (by v0m) (by v0m)))

private def v0_php_cnt_step (t : NumTerm) :
    V0ExtProof [phpCompOnesForm, numOnesForm 2 3 phpN1 phpW, .lt t phpN1]
      [binEqForm (phpCnt (.add t .one)) (binSumBV (phpCnt t) oneBV) phpW] := by
  have hm2 : V0ExtProof [phpCompOnesForm, .lt t phpN1] [.mem t 2] :=
    v0BAllUse 10 phpN1 t (.iff (.mem (.var 10) 2) (.const true))
      (.iff (.mem t 2) (.const true))
      (sameShape_iff ⟨rfl, fun _ _ _ => by rw [evalSub_atVar, updateEnv_same, evalSub_var]⟩ rfl)
      (v0W (.ax (.lt t phpN1)) (by v0m) (by v0m))
      (v0W (buildV0ExtTT (v0EnvOf [.mem t 2]) 1
        [.iff (.atom 0) (.const true)] [.atom 0] rfl) (by v0m) (by v0m))
  exact v0Cut1 (.mem t 2) (v0W hm2 (by v0m) (by v0m))
    (v0Cut1 _ (v0W (v0_numOnes_step_sum 2 3 phpN1 phpW t) (by v0m) (by v0m))
      (v0AndL _ _
        (v0W (buildV0ExtTT (v0EnvOf [.mem t 2,
            binEqForm (phpCnt (.add t .one)) (binSumBV (phpCnt t) oneBV) phpW]) 2
          [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))))

private def v0_php_tot_elim {Γ Δ : List SigmaB0Form} (kTerm : NumTerm) (bound : Nat)
    (hTot : phpTotForm ∈ Γ) (hk : SigmaB0Form.lt kTerm phpN1 ∈ Γ)
    (hbody : ∀ j0 : Nat, bound < j0 →
      V0ExtProof (.lt (.var j0) phpN :: .mem (.add (.mul kTerm phpN) (.var j0)) 0 :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  let b0 := bound + 6
  v0LetVar kTerm b0 fun kv hkv => by
    have hkv_b : bound < kv := fresh_gt_of_let (by dsimp only [b0]; omega) hkv
    have hkv5 : 5 < kv := fresh_gt_of_let (by dsimp only [b0]; omega) hkv
    clear hkv
    have hkv_lt : V0ExtProof [.eq (.var kv) kTerm, .lt kTerm phpN1] [.lt (.var kv) phpN1] :=
      v0A2 (.eq (.var kv) kTerm) (.lt kTerm phpN1) (.lt (.var kv) phpN1) rfl rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
    have hex : V0ExtProof [.lt (.var kv) phpN1, phpTotForm]
        [.bEx 2 phpN (.mem (.add (.mul (.var kv) phpN) (.var 2)) 0)] :=
      v0W (v0BAllUse 1 phpN1 (.var kv)
        (Γ := [.lt (.var kv) phpN1])
        (Δ := [.bEx 2 phpN (.mem (.add (.mul (.var kv) phpN) (.var 2)) 0)])
        (.bEx 2 phpN (.mem (.add (.mul (.var 1) phpN) (.var 2)) 0))
        (.bEx 2 phpN (.mem (.add (.mul (.var kv) phpN) (.var 2)) 0))
        ⟨fun _ _ _ => by dsimp only [phpN, evalSub, NumTerm.evalLen, updateEnv]; rfl,
         fun s2 => ⟨rfl, fun _ _ _ => by
          dsimp only [phpN]
          simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
            updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2),
            updateEnv_ne _ _ (by omega : kv ≠ 2),
            updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2),
            updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1)]⟩⟩
        (v0W (.ax (.lt (.var kv) phpN1)) (by v0m) (by v0m))
        (v0W (.ax (.bEx 2 phpN (.mem (.add (.mul (.var kv) phpN) (.var 2)) 0))) (by v0m) (by v0m)))
        (by v0m) (by v0m)
    exact v0Cut1 (.lt (.var kv) phpN1)
      (v0W hkv_lt (v0MemCons (.head _) (v0MemCons (.tail _ hk) v0MemNil)) (by v0m))
      (v0Cut1 _
        (v0W hex (v0MemCons (.head _) (v0MemCons (.tail _ (.tail _ hTot)) v0MemNil)) (by v0m))
        (v0BExElimBnd 2 phpN (.mem (.add (.mul (.var kv) phpN) (.var 2)) 0) kv
          (fun j0 => .mem (.add (.mul (.var kv) phpN) (.var j0)) 0)
          (fun j0 _ => ⟨rfl, fun _ _ _ => by
            dsimp only [phpN, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega : kv ≠ 2),
                updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2), updateEnv_same]; rfl⟩)
          fun j0 hj0 => by
            have hj_bnd : bound < j0 := by omega
            have hmem_k : V0ExtProof [.eq (.var kv) kTerm,
                .mem (.add (.mul (.var kv) phpN) (.var j0)) 0]
                [.mem (.add (.mul kTerm phpN) (.var j0)) 0] :=
              v0Cut1 (.eq (.add (.mul (.var kv) phpN) (.var j0))
                  (.add (.mul kTerm phpN) (.var j0)))
                (v0A1 (.eq (.var kv) kTerm)
                  (.eq (.add (.mul (.var kv) phpN) (.var j0))
                    (.add (.mul kTerm phpN) (.var j0))) rfl rfl
                  fun ρ L h1 => by dsimp only [phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
                (v0Cut1 _ (v0W (v0_memCong_iff (.add (.mul (.var kv) phpN) (.var j0))
                    (.add (.mul kTerm phpN) (.var j0)) 0) (by v0m) (by v0m))
                  (v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var kv) phpN) (.var j0)) 0,
                      .mem (.add (.mul kTerm phpN) (.var j0)) 0]) 2
                    [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m)))
            exact v0Cut1 (.mem (.add (.mul kTerm phpN) (.var j0)) 0)
              (v0W hmem_k (v0MemCons (.tail _ (.tail _ (.tail _ (.head _))))
                (v0MemCons (.tail _ (.head _)) v0MemNil)) (by v0m))
              (v0W (hbody j0 hj_bnd)
                (fun x hx => match hx with
                  | .head _ => .tail _ (.head _)
                  | .tail _ (.head _) => .head _
                  | .tail _ (.tail _ hx0) => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx0)))))
                (fun _ h => h))))

private def v0_php_inj_contra (v1 v2 vj : Nat) (hv1 : 5 < v1) (hv2 : 5 < v2) (_hvj : 5 < vj) :
    V0ExtProof [phpInjForm, .lt (.var v1) phpN1, .lt (.var v2) phpN1, .lt (.var vj) phpN,
        .neg (.eq (.var v1) (.var v2)),
        .mem (.add (.mul (.var v1) phpN) (.var vj)) 0,
        .mem (.add (.mul (.var v2) phpN) (.var vj)) 0] [] := by
  let mkB (t1 t2 t3 : NumTerm) : SigmaB0Form :=
    .neg (.and (.neg (.eq t1 t2))
      (.and (.mem (.add (.mul t1 phpN) t3) 0) (.mem (.add (.mul t2 phpN) t3) 0)))
  have h1 : V0ExtProof [phpInjForm, .lt (.var v1) phpN1]
      [.bAll 2 phpN1 (.bAll 3 phpN (mkB (.var v1) (.var 2) (.var 3)))] :=
    v0BAllUse 1 phpN1 (.var v1)
      (.bAll 2 phpN1 (.bAll 3 phpN (mkB (.var 1) (.var 2) (.var 3))))
      (.bAll 2 phpN1 (.bAll 3 phpN (mkB (.var v1) (.var 2) (.var 3))))
      ⟨fun _ _ _ => by dsimp only [phpN1, phpN, evalSub, NumTerm.evalLen, updateEnv]; rfl,
       fun s2 => ⟨fun _ _ _ => by dsimp only [phpN, evalSub, NumTerm.evalLen, updateEnv]; rfl,
        fun s3 =>
          ⟨fun _ _ _ => by
            simp only [evalSub_atVar, updateEnv_same,
              updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2),
              updateEnv_ne _ _ (by omega : v1 ≠ 3), updateEnv_ne _ _ (by omega : v1 ≠ 2),
              updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3)],
           ⟨⟨rfl, fun _ _ _ => by
              dsimp only [phpN]
              simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (1 : Nat) ≠ 2),
                updateEnv_ne _ _ (by omega : v1 ≠ 3), updateEnv_ne _ _ (by omega : v1 ≠ 2),
                updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2),
                updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1)]⟩,
            ⟨rfl, fun _ _ _ => by
              dsimp only [phpN]
              simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
                updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 3),
                updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 1)]⟩⟩⟩⟩⟩
      (v0W (.ax (.lt (.var v1) phpN1)) (by v0m) (by v0m))
      (v0W (.ax (.bAll 2 phpN1 (.bAll 3 phpN (mkB (.var v1) (.var 2) (.var 3))))) (by v0m) (by v0m))
  have h2 : V0ExtProof [.bAll 2 phpN1 (.bAll 3 phpN (mkB (.var v1) (.var 2) (.var 3))),
      .lt (.var v2) phpN1] [.bAll 3 phpN (mkB (.var v1) (.var v2) (.var 3))] :=
    v0BAllUse 2 phpN1 (.var v2)
      (.bAll 3 phpN (mkB (.var v1) (.var 2) (.var 3)))
      (.bAll 3 phpN (mkB (.var v1) (.var v2) (.var 3)))
      ⟨fun _ _ _ => by dsimp only [phpN, evalSub, NumTerm.evalLen, updateEnv]; rfl,
       fun s3 =>
        ⟨fun _ _ _ => by
          simp only [evalSub_atVar, updateEnv_same,
            updateEnv_ne _ _ (by omega : v1 ≠ 3), updateEnv_ne _ _ (by omega : v1 ≠ 2),
            updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3), updateEnv_ne _ _ (by omega : v2 ≠ 3)],
         ⟨⟨rfl, fun _ _ _ => by
            dsimp only [phpN]
            simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
              updateEnv_ne _ _ (by omega : v1 ≠ 3), updateEnv_ne _ _ (by omega : v1 ≠ 2),
              updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2)]⟩,
          ⟨rfl, fun _ _ _ => by
            dsimp only [phpN]
            simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
              updateEnv_ne _ _ (by decide : (2 : Nat) ≠ 3), updateEnv_ne _ _ (by omega : v2 ≠ 3),
              updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 3), updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 2)]⟩⟩⟩⟩
      (v0W (.ax (.lt (.var v2) phpN1)) (by v0m) (by v0m))
      (v0W (.ax (.bAll 3 phpN (mkB (.var v1) (.var v2) (.var 3)))) (by v0m) (by v0m))
  have h3 : V0ExtProof [.bAll 3 phpN (mkB (.var v1) (.var v2) (.var 3)),
      .lt (.var vj) phpN] [mkB (.var v1) (.var v2) (.var vj)] :=
    v0BAllUse 3 phpN (.var vj)
      (mkB (.var v1) (.var v2) (.var 3))
      (mkB (.var v1) (.var v2) (.var vj))
      ⟨fun _ _ _ => by
        simp only [evalSub_atVar, updateEnv_ne _ _ (by omega : v1 ≠ 3),
          updateEnv_ne _ _ (by omega : v2 ≠ 3)],
       ⟨⟨rfl, fun _ _ _ => by
          dsimp only [phpN]
          simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
            updateEnv_ne _ _ (by omega : v1 ≠ 3),
            updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 3)]⟩,
        ⟨rfl, fun _ _ _ => by
          dsimp only [phpN]
          simp only [evalSub_add, evalSub_mul, evalSub_atVar, updateEnv_same,
            updateEnv_ne _ _ (by omega : v2 ≠ 3),
            updateEnv_ne _ _ (by decide : (0 : Nat) ≠ 3)]⟩⟩⟩
      (v0W (.ax (.lt (.var vj) phpN)) (by v0m) (by v0m))
      (v0W (.ax (mkB (.var v1) (.var v2) (.var vj))) (by v0m) (by v0m))
  exact v0Cut1 _ (v0W h1 (by v0m) (by v0m))
    (v0Cut1 _ (v0W h2 (by v0m) (by v0m))
      (v0Cut1 _ (v0W h3 (by v0m) (by v0m))
        (v0W (buildV0ExtTT (v0EnvOf [.eq (.var v1) (.var v2),
            .mem (.add (.mul (.var v1) phpN) (.var vj)) 0,
            .mem (.add (.mul (.var v2) phpN) (.var vj)) 0]) 3
          [.neg (.atom 0), .atom 1, .atom 2,
           .neg (.and (.neg (.atom 0)) (.and (.atom 1) (.atom 2)))] [] rfl)
          (by v0m) (by v0m))))

private def v0_php_A0_A1_zero :
    V0ExtProof phpCtx
      [.and (binEqForm (phpA .zero) zeroBV phpW)
            (binEqForm (phpA .one) zeroBV phpW)] := by
  have hA0 : V0ExtProof phpCtx [binEqForm (phpA .zero) zeroBV phpW] :=
    v0Cut1 (.eq (.mul .zero phpN) .zero)
      (v0W (v0ArithTrue (.eq (.mul .zero phpN) .zero) rfl
        fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.mul .zero phpN) .zero phpW) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_numOnes_base 4 5 phpLZ phpW) (by v0m) (by v0m))
          (v0W (v0_binEq_trans (phpA .zero) (phpC .zero) zeroBV phpW) (by v0m) (by v0m))))
  have hind : V0ExtProof phpCtx
      [.imp (.le phpN phpN) (binEqForm (phpC phpN) zeroBV phpW)] :=
    v0IndClean 20 (fun t => .imp (.le t phpN) (binEqForm (phpC t) zeroBV phpW)) phpN
      (fun s => by
        let s1 := updateEnv NumTerm.var 20 s
        have hn : ∀ ρ L, evalSub s1 ρ L phpN = phpN.evalLen ρ L :=
          fun ρ L => evalSub_upd1_fresh 20 (t := phpN) (by decide) s ρ L
        have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L phpW = phpW.evalLen ρ L :=
          fun ρ L _ => evalSub_upd1_fresh 20 (t := phpW) (by decide) s ρ L
        have ht : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var 20) = evalSub NumTerm.var ρ L s :=
          fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
        exact ⟨fun ρ L hC => by
            change (evalSub s1 ρ L (.var 20) ≤ evalSub s1 ρ L phpN) ↔ _
            rw [ht ρ L hC, hn ρ L, evalSub_id phpN],
          sameArithShapeEnv_binEq2 (sameBVEnv_rowBV 5 (.var 20) s phpW phpW ht hw)
            (sameBVEnv_refl zeroBV fun y hy _ _ _ => by
              rw [updateEnv_ne _ _ (by dsimp only [zeroBV] at hy; omega)]) hw⟩)
      (v0ImpR _ _ (v0W (v0_numOnes_base 4 5 phpLZ phpW) (by v0m) (by v0m)))
      (fun z hz => v0ImpR _ _ (by
        clear hz
        exact v0Cut1 (.le (.var z) phpN)
          (v0A1 (.le (.add (.var z) .one) phpN) (.le (.var z) phpN) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0Cut1 (.lt (.var z) phpN)
            (v0A1 (.le (.add (.var z) .one) phpN) (.lt (.var z) phpN) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (v0Cut1 (.lt (.var z) phpLZ)
              (v0A1 (.lt (.var z) phpN) (.lt (.var z) phpLZ) rfl rfl fun ρ L h1 => by
                dsimp only [phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢
                simp only [Nat.add_mul, Nat.one_mul]; omega)
              (v0Cut1 (binEqForm (phpC (.var z)) zeroBV phpW)
                (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) phpN, binEqForm (phpC (.var z)) zeroBV phpW]) 2
                  [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                (v0Cut1 (.neg (.mem (.var z) 4))
                  (.negR _
                    (v0Cut1 (.lt .zero phpM)
                      (v0W (v0ArithTrue (.lt .zero phpM) rfl fun _ _ => by
                        dsimp only [phpM, phpN1, phpN, satArithAtom, NumTerm.evalLen]
                        exact decide_eq_true (by omega)) (by v0m) (by v0m))
                      (v0Cut1 (.mem (.add (.mul .zero phpN) (.var z)) 4)
                        (v0Cut1 (.eq (.var z) (.add (.mul .zero phpN) (.var z)))
                          (v0W (v0ArithTrue (.eq (.var z) (.add (.mul .zero phpN) (.var z))) rfl
                            fun _ _ => by
                              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
                            (by v0m) (by v0m))
                          (v0Cut1 _ (v0W (v0_memCong_iff (.var z)
                              (.add (.mul .zero phpN) (.var z)) 4) (by v0m) (by v0m))
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) 4,
                                .mem (.add (.mul .zero phpN) (.var z)) 4]) 2
                              [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))))
                        (v0_phpH_elim .zero (.var z) 20 (by v0m) (by v0m) (by v0m) (by v0m)
                          fun i2 _ => v0W (v0ArithFalse (.lt (.var i2) .zero) rfl
                            fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m)))))
                  (v0Cut1 _ (v0W (v0_numOnes_step_sum 4 5 phpLZ phpW (.var z)) (by v0m) (by v0m))
                    (v0AndL _ _
                      (v0Cut1 (binEqForm (phpC (.add (.var z) .one)) (phpC (.var z)) phpW)
                        (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) 4,
                            binEqForm (phpC (.add (.var z) .one)) (phpC (.var z)) phpW]) 2
                          [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl)
                          (by v0m) (by v0m))
                        (v0W (v0_binEq_trans (phpC (.add (.var z) .one)) (phpC (.var z)) zeroBV phpW)
                          (by v0m) (by v0m)))))))))))
  refine .andR _ _ hA0 ?_
  exact v0Cut1 (.le phpN phpN)
    (v0W (v0ArithTrue (.le phpN phpN) rfl fun _ _ => by simp [satArithAtom]) (by v0m) (by v0m))
    (v0Cut1 _ (v0W hind (by v0m) (by v0m))
      (v0Cut1 (binEqForm (phpC phpN) zeroBV phpW)
        (v0W (buildV0ExtTT (v0EnvOf [.le phpN phpN, binEqForm (phpC phpN) zeroBV phpW]) 2
          [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
        (v0Cut1 (.eq (.mul .one phpN) phpN)
          (v0W (v0ArithTrue (.eq (.mul .one phpN) phpN) rfl
            fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.mul .one phpN) phpN phpW) (by v0m) (by v0m))
            (v0W (v0_binEq_trans (phpA .one) (phpC phpN) zeroBV phpW) (by v0m) (by v0m))))))

private def v0_php_upper :
    V0ExtProof phpCtx [binLeForm (phpA phpM) (binSumBV (phpA phpN1) (phpCnt phpN)) phpW] := by
  have hind : V0ExtProof phpCtx
      [.imp (.le phpN phpN)
        (binLeForm (phpC (.add (.mul phpN1 phpN) phpN)) (binSumBV (phpA phpN1) (phpCnt phpN)) phpW)] :=
    v0IndClean 20
      (fun t => .imp (.le t phpN)
        (binLeForm (phpC (.add (.mul phpN1 phpN) t)) (binSumBV (phpA phpN1) (phpCnt t)) phpW))
      phpN
      (fun s => by
        let s1 := updateEnv NumTerm.var 20 s
        have hn : ∀ ρ L, evalSub s1 ρ L phpN = phpN.evalLen ρ L :=
          fun ρ L => evalSub_upd1_fresh 20 (t := phpN) (by decide) s ρ L
        have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L phpW = phpW.evalLen ρ L :=
          fun ρ L _ => evalSub_upd1_fresh 20 (t := phpW) (by decide) s ρ L
        have ht : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var 20) = evalSub NumTerm.var ρ L s :=
          fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
        have hr1 : ∀ ρ L, satArithList [] ρ L →
            evalSub s1 ρ L (.add (.mul phpN1 phpN) (.var 20)) =
            evalSub NumTerm.var ρ L (.add (.mul phpN1 phpN) s) := fun ρ L hC => by
          have hmul := evalSub_upd1_fresh 20 (t := .mul phpN1 phpN) (by decide) s ρ L
          have ht' := ht ρ L hC; rw [evalSub_var] at ht'
          rw [evalSub_add, hmul, ht', evalSub_var]; rfl
        have ha : SameBVEnv [] s1 NumTerm.var (phpA phpN1) (phpA phpN1) :=
          sameBVEnv_refl (phpA phpN1) fun y hy _ _ _ => by
            dsimp only [s1]
            rw [updateEnv_ne _ _ (by dsimp only [phpA, rowBV, phpW, phpBnd2, phpBnd1, phpBnd,
              phpLZ, phpM, phpN1, phpN, NumTerm.maxVar] at hy; omega)]
        exact ⟨fun ρ L hC => by
            change (evalSub s1 ρ L (.var 20) ≤ evalSub s1 ρ L phpN) ↔ _
            rw [ht ρ L hC, hn ρ L, evalSub_id phpN],
          sameArithShapeEnv_binLe2
            (sameBVEnv_rowBV 5 _ _ phpW phpW hr1 hw)
            (sameBVEnv_binSumBV ha (sameBVEnv_rowBV 3 (.var 20) s phpW phpW ht hw)) hw⟩)
      (v0ImpR _ _
        (v0Cut1 (.eq (.add (.mul phpN1 phpN) .zero) (.mul phpN1 phpN))
          (v0W (v0ArithTrue (.eq (.add (.mul phpN1 phpN) .zero) (.mul phpN1 phpN)) rfl
            fun _ _ => by dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
            (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.add (.mul phpN1 phpN) .zero) (.mul phpN1 phpN) phpW)
              (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_binEq_symm (phpC (.add (.mul phpN1 phpN) .zero)) (phpA phpN1) phpW)
                (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_numOnes_base 2 3 phpN1 phpW) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_binEq_symm (phpCnt .zero) zeroBV phpW) (by v0m) (by v0m))
                  (v0Cut1 (binEqForm (phpA phpN1) (phpA phpN1) phpW)
                    (v0W (v0_binEq_refl (phpA phpN1) phpW) (by v0m) (by v0m))
                    (v0Cut1 (binEqForm (binSumBV (phpA phpN1) zeroBV)
                        (binSumBV (phpA phpN1) (phpCnt .zero)) phpW)
                      (v0W (v0_binEq_binSum_congr (phpA phpN1) (phpA phpN1) zeroBV (phpCnt .zero) phpW)
                        (by v0m) (by v0m))
                      (v0Cut1 _ (v0W (v0_binSum_zero (phpA phpN1) phpW) (by v0m) (by v0m))
                        (v0Cut1 _ (v0W (v0_binEq_symm (binSumBV (phpA phpN1) zeroBV) (phpA phpN1) phpW)
                            (by v0m) (by v0m))
                          (v0Cut1 (binEqForm (phpA phpN1) (binSumBV (phpA phpN1) (phpCnt .zero)) phpW)
                            (v0W (v0_binEq_trans (phpA phpN1) (binSumBV (phpA phpN1) zeroBV)
                              (binSumBV (phpA phpN1) (phpCnt .zero)) phpW) (by v0m) (by v0m))
                            (v0Cut1 (binLeForm (phpA phpN1) (phpA phpN1) phpW)
                              (v0W (v0_binLe_refl (phpA phpN1) phpW) (by v0m) (by v0m))
                              (v0Cut1 (binLeForm (phpC (.add (.mul phpN1 phpN) .zero)) (phpA phpN1) phpW)
                                (v0W (v0_binLe_congr_left (phpA phpN1)
                                  (phpC (.add (.mul phpN1 phpN) .zero)) (phpA phpN1) phpW)
                                  (by v0m) (by v0m))
                                (v0W (v0_binLe_congr_right (phpC (.add (.mul phpN1 phpN) .zero))
                                  (phpA phpN1) (binSumBV (phpA phpN1) (phpCnt .zero)) phpW)
                                  (by v0m) (by v0m)))))))))))))))
      (fun z hz => v0ImpR _ _ (by
        clear hz
        let r0 := NumTerm.add (.mul phpN1 phpN) (.var z)
        let r1 := NumTerm.add (.mul phpN1 phpN) (.add (.var z) .one)
        have hz_le : V0ExtProof [.le (.add (.var z) .one) phpN] [.le (.var z) phpN] :=
          v0A1 (.le (.add (.var z) .one) phpN) (.le (.var z) phpN) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hz_ltN : V0ExtProof [.le (.add (.var z) .one) phpN] [.lt (.var z) phpN] :=
          v0A1 (.le (.add (.var z) .one) phpN) (.lt (.var z) phpN) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hz_ltN1 : V0ExtProof [.lt (.var z) phpN] [.lt (.var z) phpN1] :=
          v0A1 (.lt (.var z) phpN) (.lt (.var z) phpN1) rfl rfl
            fun ρ L h1 => by dsimp only [phpN1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hz_leN1 : V0ExtProof [.lt (.var z) phpN1] [.le (.var z) phpN1] :=
          v0A1 (.lt (.var z) phpN1) (.le (.var z) phpN1) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hr0_lt : V0ExtProof [.lt (.var z) phpN] [.lt r0 phpLZ] :=
          v0A1 (.lt (.var z) phpN) (.lt r0 phpLZ) rfl rfl fun ρ L h1 => by
            dsimp only [r0, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢
            simp only [Nat.add_mul, Nat.one_mul]; omega
        have hr0_le : V0ExtProof [.lt r0 phpLZ] [.le r0 phpLZ] :=
          v0A1 (.lt r0 phpLZ) (.le r0 phpLZ) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have ha_le : V0ExtProof [] [.le (.mul phpN1 phpN) phpLZ] :=
          v0ArithTrue (.le (.mul phpN1 phpN) phpLZ) rfl fun _ _ => by
            dsimp only [phpLZ, phpM, phpN1, phpN, satArithAtom, NumTerm.evalLen]
            apply decide_eq_true; simp only [Nat.add_mul, Nat.one_mul]; omega
        have hStepC1 : V0ExtProof [numOnesForm 4 5 phpLZ phpW, .lt r0 phpLZ, .le r0 phpLZ]
            [binLeForm (phpC r1) (binSumBV (phpC r0) oneBV) phpW] :=
          v0Cut1 (.eq (.add r0 .one) r1)
            (v0W (v0ArithTrue (.eq (.add r0 .one) r1) rfl fun _ _ => by
              dsimp only [r0, r1, satArithAtom, NumTerm.evalLen]
              exact decide_eq_true (by omega)) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.add r0 .one) r1 phpW) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binEq_symm (phpC (.add r0 .one)) (phpC r1) phpW) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_phpC_zeroAbove r0) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W v0_oneBV_phpBnd (by v0m) (by v0m))
                    (v0Cut1 _ (v0W (v0_php_noCarry0 oneBV (phpC r0)) (by v0m) (by v0m))
                      (v0Cut1 _ (v0W (v0_binLe_self_add_one (phpC r0) phpW) (by v0m) (by v0m))
                        (v0Cut1 _ (v0W (v0_numOnes_step_sum 4 5 phpLZ phpW r0) (by v0m) (by v0m))
                          (v0AndL _ _
                            (v0CaseSplit (.mem r0 4)
                              (v0Cut1 (binEqForm (phpC (.add r0 .one)) (binSumBV (phpC r0) oneBV) phpW)
                                (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4,
                                    binEqForm (phpC (.add r0 .one)) (binSumBV (phpC r0) oneBV) phpW]) 2
                                  [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                                (v0Cut1 _ (v0W (v0_binEq_symm (phpC (.add r0 .one))
                                    (binSumBV (phpC r0) oneBV) phpW) (by v0m) (by v0m))
                                  (v0Cut1 _ (v0W (v0_binEq_trans (phpC r1) (phpC (.add r0 .one))
                                      (binSumBV (phpC r0) oneBV) phpW) (by v0m) (by v0m))
                                    (v0Cut1 _ (v0W (v0_binEq_symm (phpC r1)
                                        (binSumBV (phpC r0) oneBV) phpW) (by v0m) (by v0m))
                                      (v0Cut1 _ (v0W (v0_binLe_refl (binSumBV (phpC r0) oneBV) phpW)
                                          (by v0m) (by v0m))
                                        (v0W (v0_binLe_congr_left (binSumBV (phpC r0) oneBV) (phpC r1)
                                          (binSumBV (phpC r0) oneBV) phpW) (by v0m) (by v0m)))))))
                              (v0Cut1 (binEqForm (phpC (.add r0 .one)) (phpC r0) phpW)
                                (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4,
                                    binEqForm (phpC (.add r0 .one)) (phpC r0) phpW]) 2
                                  [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl)
                                  (by v0m) (by v0m))
                                (v0Cut1 _ (v0W (v0_binEq_trans (phpC r1) (phpC (.add r0 .one))
                                    (phpC r0) phpW) (by v0m) (by v0m))
                                  (v0Cut1 _ (v0W (v0_binEq_symm (phpC r1) (phpC r0) phpW)
                                      (by v0m) (by v0m))
                                    (v0W (v0_binLe_congr_left (phpC r0) (phpC r1)
                                      (binSumBV (phpC r0) oneBV) phpW) (by v0m) (by v0m))))))))))))))
        have hRhsEq : V0ExtProof [phpCompOnesForm, numOnesForm 2 3 phpN1 phpW, .lt (.var z) phpN1]
            [binEqForm (binSumBV (binSumBV (phpA phpN1) (phpCnt (.var z))) oneBV)
              (binSumBV (phpA phpN1) (phpCnt (.add (.var z) .one))) phpW] :=
          v0Cut1 _ (v0W (v0_php_cnt_step (.var z)) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_binEq_symm (phpCnt (.add (.var z) .one))
                (binSumBV (phpCnt (.var z)) oneBV) phpW) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binEq_refl (phpA phpN1) phpW) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_binEq_binSum_congr (phpA phpN1) (phpA phpN1)
                    (binSumBV (phpCnt (.var z)) oneBV) (phpCnt (.add (.var z) .one)) phpW)
                    (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_binSum_assoc (phpA phpN1) (phpCnt (.var z)) oneBV phpW)
                      (by v0m) (by v0m))
                    (v0W (v0_binEq_trans
                      (binSumBV (binSumBV (phpA phpN1) (phpCnt (.var z))) oneBV)
                      (binSumBV (phpA phpN1) (binSumBV (phpCnt (.var z)) oneBV))
                      (binSumBV (phpA phpN1) (phpCnt (.add (.var z) .one))) phpW) (by v0m) (by v0m))))))
        exact v0Cut1 (.le (.var z) phpN) (v0W hz_le (by v0m) (by v0m))
          (v0Cut1 (.lt (.var z) phpN) (v0W hz_ltN (by v0m) (by v0m))
            (v0Cut1 (.lt (.var z) phpN1) (v0W hz_ltN1 (by v0m) (by v0m))
              (v0Cut1 (.le (.var z) phpN1) (v0W hz_leN1 (by v0m) (by v0m))
                (v0Cut1 (.lt r0 phpLZ) (v0W hr0_lt (by v0m) (by v0m))
                  (v0Cut1 (.le r0 phpLZ) (v0W hr0_le (by v0m) (by v0m))
                    (v0Cut1 (.le (.mul phpN1 phpN) phpLZ) (v0W ha_le (by v0m) (by v0m))
                      (v0Cut1 (binLeForm (phpC r0) (binSumBV (phpA phpN1) (phpCnt (.var z))) phpW)
                        (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) phpN,
                            binLeForm (phpC r0) (binSumBV (phpA phpN1) (phpCnt (.var z))) phpW]) 2
                          [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                        (v0Cut1 _ (v0W hStepC1 (by v0m) (by v0m))
                          (v0Cut1 _ (v0W (v0_phpC_zeroAbove (.mul phpN1 phpN)) (by v0m) (by v0m))
                            (v0Cut1 _ (v0W (v0_phpCnt_zeroAbove (.var z)) (by v0m) (by v0m))
                              (v0Cut1 _ (v0W (v0_zeroAbove_binSum (phpA phpN1) (phpCnt (.var z))
                                  phpBnd phpW) (by v0m) (by v0m))
                                (v0Cut1 _ (v0W v0_oneBV_phpBnd (by v0m) (by v0m))
                                  (v0Cut1 _ (v0W (v0_php_za0_to_1 oneBV) (by v0m) (by v0m))
                                    (v0Cut1 _ (v0W (v0_php_noCarry1
                                        (binSumBV (phpA phpN1) (phpCnt (.var z))) oneBV)
                                        (by v0m) (by v0m))
                                      (v0Cut1 _ (v0W (v0_binLe_add_mono (phpC r0)
                                          (binSumBV (phpA phpN1) (phpCnt (.var z))) oneBV phpW)
                                          (by v0m) (by v0m))
                                        (v0AndL _ _
                                          (v0Cut1 _ (v0W (v0_binLe_trans (phpC r1)
                                              (binSumBV (phpC r0) oneBV)
                                              (binSumBV (binSumBV (phpA phpN1) (phpCnt (.var z))) oneBV)
                                              phpW) (by v0m) (by v0m))
                                            (v0Cut1 _ (v0W hRhsEq (by v0m) (by v0m))
                                              (v0W (v0_binLe_congr_right (phpC r1)
                                                (binSumBV (binSumBV (phpA phpN1) (phpCnt (.var z))) oneBV)
                                                (binSumBV (phpA phpN1) (phpCnt (.add (.var z) .one)))
                                                phpW) (by v0m) (by v0m))))))))))))))))))))))
  exact v0Cut1 (.le phpN phpN)
    (v0W (v0ArithTrue (.le phpN phpN) rfl fun _ _ => by simp [satArithAtom]) (by v0m) (by v0m))
    (v0Cut1 _ (v0W hind (by v0m) (by v0m))
      (v0Cut1 (binLeForm (phpC (.add (.mul phpN1 phpN) phpN))
          (binSumBV (phpA phpN1) (phpCnt phpN)) phpW)
        (v0W (buildV0ExtTT (v0EnvOf [.le phpN phpN,
            binLeForm (phpC (.add (.mul phpN1 phpN) phpN))
              (binSumBV (phpA phpN1) (phpCnt phpN)) phpW]) 2
          [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
        (v0Cut1 (.eq (.add (.mul phpN1 phpN) phpN) (.mul phpM phpN))
          (v0W (v0ArithTrue (.eq (.add (.mul phpN1 phpN) phpN) (.mul phpM phpN)) rfl fun _ _ => by
            dsimp only [phpM, phpN1, phpN, satArithAtom, NumTerm.evalLen]
            apply decide_eq_true; simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.add (.mul phpN1 phpN) phpN) (.mul phpM phpN) phpW)
              (by v0m) (by v0m))
            (v0W (v0_binLe_congr_left (phpC (.add (.mul phpN1 phpN) phpN)) (phpA phpM)
              (binSumBV (phpA phpN1) (phpCnt phpN)) phpW) (by v0m) (by v0m))))))

private def v0_php_alg_same (Ak1 Ak C0 C0' C1 C1' : BitVecForm) :
    V0ExtProof [binEqForm C0' C0 phpW, binEqForm C1' C1 phpW]
      [.and
        (.imp (binLeForm (binSumBV Ak1 C0) (binSumBV Ak C1) phpW)
              (binLeForm (binSumBV Ak1 C0') (binSumBV Ak C1') phpW))
        (.imp (binLeForm (binSumBV (binSumBV Ak1 C0) oneBV) (binSumBV Ak C1) phpW)
              (binLeForm (binSumBV (binSumBV Ak1 C0') oneBV) (binSumBV Ak C1') phpW))] := by
  let L0 := binSumBV Ak1 C0
  let L0' := binSumBV Ak1 C0'
  let R0 := binSumBV Ak C1
  let R0' := binSumBV Ak C1'
  have hL : V0ExtProof [binEqForm C0' C0 phpW] [binEqForm L0 L0' phpW] :=
    v0Cut1 _ (v0W (v0_binEq_symm C0' C0 phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_binEq_refl Ak1 phpW) (by v0m) (by v0m))
        (v0W (v0_binEq_binSum_congr Ak1 Ak1 C0 C0' phpW) (by v0m) (by v0m)))
  have hR : V0ExtProof [binEqForm C1' C1 phpW] [binEqForm R0 R0' phpW] :=
    v0Cut1 _ (v0W (v0_binEq_symm C1' C1 phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_binEq_refl Ak phpW) (by v0m) (by v0m))
        (v0W (v0_binEq_binSum_congr Ak Ak C1 C1' phpW) (by v0m) (by v0m)))
  have hL1 : V0ExtProof [binEqForm L0 L0' phpW]
      [binEqForm (binSumBV L0 oneBV) (binSumBV L0' oneBV) phpW] :=
    v0Cut1 _ (v0W (v0_binEq_refl oneBV phpW) (by v0m) (by v0m))
      (v0W (v0_binEq_binSum_congr L0 L0' oneBV oneBV phpW) (by v0m) (by v0m))
  exact v0Cut1 _ (v0W hL (by v0m) (by v0m))
    (v0Cut1 _ (v0W hR (by v0m) (by v0m))
      (v0Cut1 _ (v0W hL1 (by v0m) (by v0m))
        (.andR _ _
          (v0ImpR _ _
            (v0Cut1 _ (v0W (v0_binLe_congr_left L0 L0' R0 phpW) (by v0m) (by v0m))
              (v0W (v0_binLe_congr_right L0' R0 R0' phpW) (by v0m) (by v0m))))
          (v0ImpR _ _
            (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV L0 oneBV) (binSumBV L0' oneBV) R0 phpW)
                (by v0m) (by v0m))
              (v0W (v0_binLe_congr_right (binSumBV L0' oneBV) R0 R0' phpW) (by v0m) (by v0m)))))))

private def v0_php_alg_gain (Ak1 Ak C0 C0' C1 C1' : BitVecForm) :
    V0ExtProof [zeroAbove Ak1 phpBnd phpW, zeroAbove Ak phpBnd phpW,
        zeroAbove C0' phpBnd phpW, zeroAbove C1 phpBnd phpW,
        binEqForm C0' C0 phpW, binEqForm C1' (binSumBV C1 oneBV) phpW]
      [.and
        (.imp (binLeForm (binSumBV Ak1 C0) (binSumBV Ak C1) phpW)
              (binLeForm (binSumBV (binSumBV Ak1 C0') oneBV) (binSumBV Ak C1') phpW))
        (.and
          (.imp (binLeForm (binSumBV Ak1 C0) (binSumBV Ak C1) phpW)
                (binLeForm (binSumBV Ak1 C0') (binSumBV Ak C1') phpW))
          (.imp (binLeForm (binSumBV (binSumBV Ak1 C0) oneBV) (binSumBV Ak C1) phpW)
                (binLeForm (binSumBV (binSumBV Ak1 C0') oneBV) (binSumBV Ak C1') phpW)))] := by
  let L0 := binSumBV Ak1 C0
  let L0' := binSumBV Ak1 C0'
  let R0 := binSumBV Ak C1
  let R0' := binSumBV Ak C1'
  have hL1 : V0ExtProof [binEqForm C0' C0 phpW]
      [binEqForm (binSumBV L0 oneBV) (binSumBV L0' oneBV) phpW] :=
    v0Cut1 _ (v0W (v0_binEq_symm C0' C0 phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_binEq_refl Ak1 phpW) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_binSum_congr Ak1 Ak1 C0 C0' phpW) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binEq_refl oneBV phpW) (by v0m) (by v0m))
            (v0W (v0_binEq_binSum_congr L0 L0' oneBV oneBV phpW) (by v0m) (by v0m)))))
  have hR1 : V0ExtProof [binEqForm C1' (binSumBV C1 oneBV) phpW]
      [binEqForm (binSumBV R0 oneBV) R0' phpW] :=
    v0Cut1 _ (v0W (v0_binEq_symm C1' (binSumBV C1 oneBV) phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_binEq_refl Ak phpW) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_binSum_congr Ak Ak (binSumBV C1 oneBV) C1' phpW) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binSum_assoc Ak C1 oneBV phpW) (by v0m) (by v0m))
            (v0W (v0_binEq_trans (binSumBV R0 oneBV) (binSumBV Ak (binSumBV C1 oneBV)) R0' phpW)
              (by v0m) (by v0m)))))
  have hNoR : V0ExtProof [zeroAbove Ak phpBnd phpW, zeroAbove C1 phpBnd phpW]
      [.and (.neg (carryForm R0 oneBV phpW)) (.neg (carryForm oneBV R0 phpW))] :=
    v0Cut1 _ (v0W (v0_zeroAbove_binSum Ak C1 phpBnd phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W v0_oneBV_phpBnd (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_php_za0_to_1 oneBV) (by v0m) (by v0m))
          (.andR _ _
            (v0W (v0_php_noCarry1 R0 oneBV) (by v0m) (by v0m))
            (v0W (v0_php_noCarry1 oneBV R0) (by v0m) (by v0m)))))
  have hNoL : V0ExtProof [zeroAbove Ak1 phpBnd phpW, zeroAbove C0' phpBnd phpW]
      [binLeForm L0' (binSumBV L0' oneBV) phpW] :=
    v0Cut1 _ (v0W (v0_zeroAbove_binSum Ak1 C0' phpBnd phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W v0_oneBV_phpBnd (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_php_za0_to_1 oneBV) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_php_noCarry1 oneBV L0') (by v0m) (by v0m))
            (v0W (v0_binLe_self_add_one L0' phpW) (by v0m) (by v0m)))))
  have hMain : V0ExtProof [binEqForm (binSumBV L0 oneBV) (binSumBV L0' oneBV) phpW,
      binEqForm (binSumBV R0 oneBV) R0' phpW, .neg (carryForm R0 oneBV phpW),
      binLeForm L0 R0 phpW]
      [binLeForm (binSumBV L0' oneBV) R0' phpW] :=
    v0Cut1 _ (v0W (v0_binLe_add_mono L0 R0 oneBV phpW) (by v0m) (by v0m))
      (v0AndL _ _
        (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV L0 oneBV) (binSumBV L0' oneBV)
            (binSumBV R0 oneBV) phpW) (by v0m) (by v0m))
          (v0W (v0_binLe_congr_right (binSumBV L0' oneBV) (binSumBV R0 oneBV) R0' phpW)
            (by v0m) (by v0m))))
  exact v0Cut1 _ (v0W hL1 (by v0m) (by v0m))
    (v0Cut1 _ (v0W hR1 (by v0m) (by v0m))
      (v0Cut1 _ (v0W hNoR (by v0m) (by v0m))
        (v0AndL _ _
          (v0Cut1 _ (v0W hNoL (by v0m) (by v0m))
            (.andR _ _
              (v0ImpR _ _ (v0W hMain (by v0m) (by v0m)))
              (.andR _ _
                (v0ImpR _ _
                  (v0Cut1 _ (v0W hMain (by v0m) (by v0m))
                    (v0W (v0_binLe_trans L0' (binSumBV L0' oneBV) R0' phpW) (by v0m) (by v0m))))
                (v0ImpR _ _
                  (v0Cut1 _ (v0W (v0_binLe_self_add_one R0 phpW) (by v0m) (by v0m))
                    (v0Cut1 _ (v0W (v0_binLe_trans (binSumBV L0 oneBV) R0 (binSumBV R0 oneBV) phpW)
                        (by v0m) (by v0m))
                      (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV L0 oneBV) (binSumBV L0' oneBV)
                          (binSumBV R0 oneBV) phpW) (by v0m) (by v0m))
                        (v0W (v0_binLe_congr_right (binSumBV L0' oneBV) (binSumBV R0 oneBV) R0' phpW)
                          (by v0m) (by v0m))))))))))))

private def v0_php_alg_both (Ak1 Ak C0 C0' C1 C1' : BitVecForm) :
    V0ExtProof [zeroAbove Ak phpBnd phpW, zeroAbove C1 phpBnd phpW,
        binEqForm C0' (binSumBV C0 oneBV) phpW, binEqForm C1' (binSumBV C1 oneBV) phpW]
      [.and
        (.imp (binLeForm (binSumBV Ak1 C0) (binSumBV Ak C1) phpW)
              (binLeForm (binSumBV Ak1 C0') (binSumBV Ak C1') phpW))
        (.imp (binLeForm (binSumBV (binSumBV Ak1 C0) oneBV) (binSumBV Ak C1) phpW)
              (binLeForm (binSumBV (binSumBV Ak1 C0') oneBV) (binSumBV Ak C1') phpW))] := by
  let L0 := binSumBV Ak1 C0
  let L0' := binSumBV Ak1 C0'
  let R0 := binSumBV Ak C1
  let R0' := binSumBV Ak C1'
  have hL1 : V0ExtProof [binEqForm C0' (binSumBV C0 oneBV) phpW]
      [binEqForm (binSumBV L0 oneBV) L0' phpW] :=
    v0Cut1 _ (v0W (v0_binEq_symm C0' (binSumBV C0 oneBV) phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_binEq_refl Ak1 phpW) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_binSum_congr Ak1 Ak1 (binSumBV C0 oneBV) C0' phpW) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binSum_assoc Ak1 C0 oneBV phpW) (by v0m) (by v0m))
            (v0W (v0_binEq_trans (binSumBV L0 oneBV) (binSumBV Ak1 (binSumBV C0 oneBV)) L0' phpW)
              (by v0m) (by v0m)))))
  have hL2 : V0ExtProof [binEqForm (binSumBV L0 oneBV) L0' phpW]
      [binEqForm (binSumBV (binSumBV L0 oneBV) oneBV) (binSumBV L0' oneBV) phpW] :=
    v0Cut1 _ (v0W (v0_binEq_refl oneBV phpW) (by v0m) (by v0m))
      (v0W (v0_binEq_binSum_congr (binSumBV L0 oneBV) L0' oneBV oneBV phpW) (by v0m) (by v0m))
  have hR1 : V0ExtProof [binEqForm C1' (binSumBV C1 oneBV) phpW]
      [binEqForm (binSumBV R0 oneBV) R0' phpW] :=
    v0Cut1 _ (v0W (v0_binEq_symm C1' (binSumBV C1 oneBV) phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_binEq_refl Ak phpW) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_binSum_congr Ak Ak (binSumBV C1 oneBV) C1' phpW) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binSum_assoc Ak C1 oneBV phpW) (by v0m) (by v0m))
            (v0W (v0_binEq_trans (binSumBV R0 oneBV) (binSumBV Ak (binSumBV C1 oneBV)) R0' phpW)
              (by v0m) (by v0m)))))
  have hNoR : V0ExtProof [zeroAbove Ak phpBnd phpW, zeroAbove C1 phpBnd phpW]
      [.neg (carryForm R0 oneBV phpW)] :=
    v0Cut1 _ (v0W (v0_zeroAbove_binSum Ak C1 phpBnd phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W v0_oneBV_phpBnd (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_php_za0_to_1 oneBV) (by v0m) (by v0m))
          (v0W (v0_php_noCarry1 R0 oneBV) (by v0m) (by v0m))))
  exact v0Cut1 _ (v0W hL1 (by v0m) (by v0m))
    (v0Cut1 _ (v0W hL2 (by v0m) (by v0m))
      (v0Cut1 _ (v0W hR1 (by v0m) (by v0m))
        (v0Cut1 _ (v0W hNoR (by v0m) (by v0m))
          (.andR _ _
            (v0ImpR _ _
              (v0Cut1 _ (v0W (v0_binLe_add_mono L0 R0 oneBV phpW) (by v0m) (by v0m))
                (v0AndL _ _
                  (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV L0 oneBV) L0'
                      (binSumBV R0 oneBV) phpW) (by v0m) (by v0m))
                    (v0W (v0_binLe_congr_right L0' (binSumBV R0 oneBV) R0' phpW)
                      (by v0m) (by v0m))))))
            (v0ImpR _ _
              (v0Cut1 _ (v0W (v0_binLe_add_mono (binSumBV L0 oneBV) R0 oneBV phpW) (by v0m) (by v0m))
                (v0AndL _ _
                  (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV (binSumBV L0 oneBV) oneBV)
                      (binSumBV L0' oneBV) (binSumBV R0 oneBV) phpW) (by v0m) (by v0m))
                    (v0W (v0_binLe_congr_right (binSumBV L0' oneBV) (binSumBV R0 oneBV) R0' phpW)
                      (by v0m) (by v0m))))))))))

private def v0_php_row_step_eq (kTerm : NumTerm) (z : Nat) :
    V0ExtProof [.lt kTerm phpM, .lt (.var z) phpN, numOnesForm 4 5 phpLZ phpW]
      [.and
        (.imp (.neg (.mem (.add (.mul kTerm phpN) (.var z)) 4))
          (binEqForm (phpC (.add (.mul kTerm phpN) (.add (.var z) .one)))
            (phpC (.add (.mul kTerm phpN) (.var z))) phpW))
        (.imp (.mem (.add (.mul kTerm phpN) (.var z)) 4)
          (binEqForm (phpC (.add (.mul kTerm phpN) (.add (.var z) .one)))
            (binSumBV (phpC (.add (.mul kTerm phpN) (.var z))) oneBV) phpW))] := by
  let r0 := NumTerm.add (.mul kTerm phpN) (.var z)
  let r1 := NumTerm.add (.mul kTerm phpN) (.add (.var z) .one)
  have hr_lt : V0ExtProof [.lt kTerm phpM, .lt (.var z) phpN] [.lt r0 phpLZ] :=
    v0A2 (.lt kTerm phpM) (.lt (.var z) phpN) (.lt r0 phpLZ) rfl rfl rfl fun ρ L h1 h2 => by
      dsimp only [r0, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
      have hm := Nat.mul_le_mul_right (ρ 0) (show kTerm.evalLen ρ L + 1 ≤ ((ρ 0 + 1) + 1) by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hr_eq : V0ExtProof [] [binEqForm (phpC r1) (phpC (.add r0 .one)) phpW] :=
    v0Cut1 (.eq r1 (.add r0 .one))
      (v0ArithTrue (.eq r1 (.add r0 .one)) rfl fun _ _ => by
        dsimp only [r0, r1, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
      (v0W (v0_rowBV_eq_congr 5 r1 (.add r0 .one) phpW) (by v0m) (by v0m))
  exact v0Cut1 (.lt r0 phpLZ) (v0W hr_lt (by v0m) (by v0m))
    (v0Cut1 _ (v0W hr_eq (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_numOnes_step_sum 4 5 phpLZ phpW r0) (by v0m) (by v0m))
        (v0AndL _ _
          (.andR _ _
            (v0ImpR _ _
              (v0Cut1 (binEqForm (phpC (.add r0 .one)) (phpC r0) phpW)
                (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4,
                    binEqForm (phpC (.add r0 .one)) (phpC r0) phpW]) 2
                  [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl)
                  (by v0m) (by v0m))
                (v0W (v0_binEq_trans (phpC r1) (phpC (.add r0 .one)) (phpC r0) phpW)
                  (by v0m) (by v0m))))
            (v0ImpR _ _
              (v0Cut1 (binEqForm (phpC (.add r0 .one)) (binSumBV (phpC r0) oneBV) phpW)
                (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4,
                    binEqForm (phpC (.add r0 .one)) (binSumBV (phpC r0) oneBV) phpW]) 2
                  [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                (v0W (v0_binEq_trans (phpC r1) (phpC (.add r0 .one))
                  (binSumBV (phpC r0) oneBV) phpW) (by v0m) (by v0m))))))))

private def v0_php_pigeon_step (k : Nat) (hk_fresh : 15 < k) :
    V0ExtProof (.lt (.var k) phpN1 :: phpCtx)
      [binLeForm
        (binSumBV (binSumBV (phpA (.add (.var k) .one)) (phpA (.add (.var k) .one))) oneBV)
        (binSumBV (phpA (.var k)) (phpA (.add (.add (.var k) .one) .one))) phpW] :=
  v0_php_tot_elim (.var k) (k + 20) (by v0m) (by v0m) fun j0 hj0 => by
    let k1 := NumTerm.add (.var k) .one
    let k2 := NumTerm.add k1 .one
    let Ak := phpA (.var k)
    let Ak1 := phpA k1
    let tv := j0 + 5
    let mkC0 (t : NumTerm) := phpC (.add (.mul (.var k) phpN) t)
    let mkC1 (t : NumTerm) := phpC (.add (.mul k1 phpN) t)
    let mkInv (t : NumTerm) : SigmaB0Form :=
      .imp (.le t phpN)
        (.and
          (.imp (.le t (.var j0)) (binLeForm (binSumBV Ak1 (mkC0 t)) (binSumBV Ak (mkC1 t)) phpW))
          (.imp (.lt (.var j0) t)
            (binLeForm (binSumBV (binSumBV Ak1 (mkC0 t)) oneBV) (binSumBV Ak (mkC1 t)) phpW)))
    have hind : V0ExtProof (.lt (.var j0) phpN :: .mem (.add (.mul (.var k) phpN) (.var j0)) 0 ::
        .lt (.var k) phpN1 :: phpCtx) [mkInv phpN] :=
      v0IndClean tv mkInv phpN
        (fun s => by
          let s1 := updateEnv NumTerm.var tv s
          have hn : ∀ ρ L, evalSub s1 ρ L phpN = phpN.evalLen ρ L :=
            fun ρ L => evalSub_upd1_fresh tv (t := phpN)
              (by dsimp only [tv, phpN, NumTerm.maxVar]; omega) s ρ L
          have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L phpW = phpW.evalLen ρ L :=
            fun ρ L _ => evalSub_upd1_fresh tv (t := phpW)
              (by dsimp only [tv, phpW, phpBnd2, phpBnd1, phpBnd, phpLZ, phpM, phpN1, phpN,
                NumTerm.maxVar]; omega) s ρ L
          have hj : ∀ ρ L, evalSub s1 ρ L (.var j0) = ρ j0 := fun _ _ => by
            dsimp only [s1]; rw [evalSub_atVar, updateEnv_ne _ _ (by dsimp only [tv]; omega)]; rfl
          have ht : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var tv) = evalSub NumTerm.var ρ L s :=
            fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
          have hr0 : ∀ ρ L, satArithList [] ρ L →
              evalSub s1 ρ L (.add (.mul (.var k) phpN) (.var tv)) =
              evalSub NumTerm.var ρ L (.add (.mul (.var k) phpN) s) := fun ρ L hC => by
            have hm := evalSub_upd1_fresh tv (t := .mul (.var k) phpN) (by
              dsimp only [tv, phpN, NumTerm.maxVar]; omega) s ρ L
            have ht' := ht ρ L hC; rw [evalSub_var] at ht'
            rw [evalSub_add, hm, ht', evalSub_var]; rfl
          have hr1 : ∀ ρ L, satArithList [] ρ L →
              evalSub s1 ρ L (.add (.mul k1 phpN) (.var tv)) =
              evalSub NumTerm.var ρ L (.add (.mul k1 phpN) s) := fun ρ L hC => by
            have hm := evalSub_upd1_fresh tv (t := .mul k1 phpN) (by
              dsimp only [tv, k1, phpN, NumTerm.maxVar]; omega) s ρ L
            have ht' := ht ρ L hC; rw [evalSub_var] at ht'
            rw [evalSub_add, hm, ht', evalSub_var]; rfl
          have hAk1 : SameBVEnv [] s1 NumTerm.var Ak1 Ak1 :=
            sameBVEnv_refl Ak1 fun y hy _ _ _ => by
              dsimp only [s1]
              rw [updateEnv_ne _ _ (by
                dsimp only [Ak1, phpA, rowBV, k1, phpW, phpBnd2, phpBnd1, phpBnd, phpLZ,
                  phpM, phpN1, phpN, NumTerm.maxVar] at hy; dsimp only [tv]; omega)]
          have hAk : SameBVEnv [] s1 NumTerm.var Ak Ak :=
            sameBVEnv_refl Ak fun y hy _ _ _ => by
              dsimp only [s1]
              rw [updateEnv_ne _ _ (by
                dsimp only [Ak, phpA, rowBV, phpW, phpBnd2, phpBnd1, phpBnd, phpLZ,
                  phpM, phpN1, phpN, NumTerm.maxVar] at hy; dsimp only [tv]; omega)]
          have h1 : SameBVEnv [] s1 NumTerm.var oneBV oneBV :=
            sameBVEnv_refl oneBV fun y hy _ _ _ => by
              dsimp only [s1]
              rw [updateEnv_ne _ _ (by dsimp only [oneBV] at hy; dsimp only [tv]; omega)]
          have hc0 := sameBVEnv_rowBV 5 _ _ phpW phpW hr0 hw
          have hc1 := sameBVEnv_rowBV 5 _ _ phpW phpW hr1 hw
          exact ⟨fun ρ L hC => by
              change (evalSub s1 ρ L (.var tv) ≤ evalSub s1 ρ L phpN) ↔ _
              rw [ht ρ L hC, hn ρ L, evalSub_id phpN],
            ⟨⟨fun ρ L hC => by
                change (evalSub s1 ρ L (.var tv) ≤ evalSub s1 ρ L (.var j0)) ↔ _
                rw [ht ρ L hC, hj ρ L, evalSub_id]; rfl,
              sameArithShapeEnv_binLe2 (sameBVEnv_binSumBV hAk1 hc0) (sameBVEnv_binSumBV hAk hc1) hw⟩,
             ⟨fun ρ L hC => by
                change (evalSub s1 ρ L (.var j0) < evalSub s1 ρ L (.var tv)) ↔ _
                rw [hj ρ L, ht ρ L hC, evalSub_id]; rfl,
              sameArithShapeEnv_binLe2
                (sameBVEnv_binSumBV (sameBVEnv_binSumBV hAk1 hc0) h1)
                (sameBVEnv_binSumBV hAk hc1) hw⟩⟩⟩)
        (v0ImpR _ _
          (.andR _ _
            (v0ImpR _ _
              (v0Cut1 (.eq (.add (.mul (.var k) phpN) .zero) (.mul (.var k) phpN))
                (v0W (v0ArithTrue (.eq (.add (.mul (.var k) phpN) .zero) (.mul (.var k) phpN)) rfl
                  fun _ _ => by dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
                  (by v0m) (by v0m))
                (v0Cut1 (.eq (.add (.mul k1 phpN) .zero) (.mul k1 phpN))
                  (v0W (v0ArithTrue (.eq (.add (.mul k1 phpN) .zero) (.mul k1 phpN)) rfl
                    fun _ _ => by dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega))
                    (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.add (.mul (.var k) phpN) .zero)
                      (.mul (.var k) phpN) phpW) (by v0m) (by v0m))
                    (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.add (.mul k1 phpN) .zero)
                        (.mul k1 phpN) phpW) (by v0m) (by v0m))
                      (v0Cut1 _ (v0W (v0_binEq_refl Ak1 phpW) (by v0m) (by v0m))
                        (v0Cut1 _ (v0W (v0_binEq_refl Ak phpW) (by v0m) (by v0m))
                          (v0Cut1 _ (v0W (v0_binEq_binSum_congr Ak1 Ak1 (mkC0 .zero) Ak phpW)
                              (by v0m) (by v0m))
                            (v0Cut1 _ (v0W (v0_binEq_binSum_congr Ak Ak (mkC1 .zero) Ak1 phpW)
                                (by v0m) (by v0m))
                              (v0Cut1 _ (v0W (v0_binEq_symm (binSumBV Ak1 (mkC0 .zero))
                                  (binSumBV Ak1 Ak) phpW) (by v0m) (by v0m))
                                (v0Cut1 _ (v0W (v0_binEq_symm (binSumBV Ak (mkC1 .zero))
                                    (binSumBV Ak Ak1) phpW) (by v0m) (by v0m))
                                  (v0Cut1 _ (v0W (v0_binSum_comm Ak1 Ak phpW) (by v0m) (by v0m))
                                    (v0Cut1 _ (v0W (v0_binLe_refl (binSumBV Ak Ak1) phpW)
                                        (by v0m) (by v0m))
                                      (v0Cut1 _ (v0W (v0_binEq_symm (binSumBV Ak1 Ak)
                                          (binSumBV Ak Ak1) phpW) (by v0m) (by v0m))
                                        (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV Ak Ak1)
                                            (binSumBV Ak1 Ak) (binSumBV Ak Ak1) phpW)
                                            (by v0m) (by v0m))
                                          (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV Ak1 Ak)
                                              (binSumBV Ak1 (mkC0 .zero)) (binSumBV Ak Ak1) phpW)
                                              (by v0m) (by v0m))
                                            (v0W (v0_binLe_congr_right (binSumBV Ak1 (mkC0 .zero))
                                              (binSumBV Ak Ak1) (binSumBV Ak (mkC1 .zero)) phpW)
                                              (by v0m) (by v0m))))))))))))))))))
            (v0ImpR _ _
              (v0W (v0ArithFalse (.lt (.var j0) .zero) rfl
                fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m) (by v0m)))))
        (fun z hz => v0ImpR _ _ (by
          have hz_5 : 5 < z := by
            have hlt_tv : tv ≤ (mkInv (.var tv)).maxVar := by
              dsimp only [mkInv, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar]
              exact Nat.le_trans (Nat.le_max_left tv _) (Nat.le_max_left _ _)
            exact Nat.lt_of_le_of_lt (by dsimp only [tv]; omega) (fresh_gt_of_let hlt_tv hz)
          clear hz
          let z1 := NumTerm.add (.var z) .one
          let r0 := NumTerm.add (.mul (.var k) phpN) (.var z)
          let r1 := NumTerm.add (.mul k1 phpN) (.var z)
          let C0 := mkC0 (.var z)
          let C0' := mkC0 z1
          let C1 := mkC1 (.var z)
          let C1' := mkC1 z1
          have hz_le : V0ExtProof [.le z1 phpN] [.le (.var z) phpN] :=
            v0A1 (.le z1 phpN) (.le (.var z) phpN) rfl rfl
              fun ρ L h1 => by dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hz_lt : V0ExtProof [.le z1 phpN] [.lt (.var z) phpN] :=
            v0A1 (.le z1 phpN) (.lt (.var z) phpN) rfl rfl
              fun ρ L h1 => by dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hk_ltM : V0ExtProof [.lt (.var k) phpN1] [.lt (.var k) phpM] :=
            v0A1 (.lt (.var k) phpN1) (.lt (.var k) phpM) rfl rfl
              fun ρ L h1 => by dsimp only [phpM, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hk1_ltM : V0ExtProof [.lt (.var k) phpN1] [.lt k1 phpM] :=
            v0A1 (.lt (.var k) phpN1) (.lt k1 phpM) rfl rfl
              fun ρ L h1 => by dsimp only [k1, phpM, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
          have hb_Ak1 : V0ExtProof [.lt (.var k) phpN1, numOnesForm 4 5 phpLZ phpW]
              [zeroAbove Ak1 phpBnd phpW] :=
            v0Cut1 (.le (.mul k1 phpN) phpLZ)
              (v0A1 (.lt (.var k) phpN1) (.le (.mul k1 phpN) phpLZ) rfl rfl fun ρ L h1 => by
                dsimp only [k1, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢
                exact Nat.mul_le_mul_right _ (by omega))
              (v0W (v0_phpC_zeroAbove (.mul k1 phpN)) (by v0m) (by v0m))
          have hb_Ak : V0ExtProof [.lt (.var k) phpN1, numOnesForm 4 5 phpLZ phpW]
              [zeroAbove Ak phpBnd phpW] :=
            v0Cut1 (.le (.mul (.var k) phpN) phpLZ)
              (v0A1 (.lt (.var k) phpN1) (.le (.mul (.var k) phpN) phpLZ) rfl rfl fun ρ L h1 => by
                dsimp only [phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢
                exact Nat.mul_le_mul_right _ (by omega))
              (v0W (v0_phpC_zeroAbove (.mul (.var k) phpN)) (by v0m) (by v0m))
          have hb_C0' : V0ExtProof [.lt (.var k) phpN1, .lt (.var z) phpN, numOnesForm 4 5 phpLZ phpW]
              [zeroAbove C0' phpBnd phpW] :=
            v0Cut1 (.le (.add (.mul (.var k) phpN) z1) phpLZ)
              (v0A2 (.lt (.var k) phpN1) (.lt (.var z) phpN)
                (.le (.add (.mul (.var k) phpN) z1) phpLZ) rfl rfl rfl fun ρ L h1 h2 => by
                  dsimp only [z1, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                  have hm := Nat.mul_le_mul_right (ρ 0) (show ρ k + 1 ≤ (ρ 0 + 1) + 1 by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hm; omega)
              (v0W (v0_phpC_zeroAbove (.add (.mul (.var k) phpN) z1)) (by v0m) (by v0m))
          have hb_C1 : V0ExtProof [.lt (.var k) phpN1, .lt (.var z) phpN, numOnesForm 4 5 phpLZ phpW]
              [zeroAbove C1 phpBnd phpW] :=
            v0Cut1 (.le r1 phpLZ)
              (v0A2 (.lt (.var k) phpN1) (.lt (.var z) phpN) (.le r1 phpLZ) rfl rfl rfl
                fun ρ L h1 h2 => by
                  dsimp only [r1, k1, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
                  have hm := Nat.mul_le_mul_right (ρ 0) (show (ρ k + 1) + 1 ≤ (ρ 0 + 1) + 1 by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hm; omega)
              (v0W (v0_phpC_zeroAbove r1) (by v0m) (by v0m))
          have hMono4 : V0ExtProof [phpCompHForm, .lt (.var k) phpM, .lt k1 phpM,
              .lt (.var z) phpN, .mem r0 4] [.mem r1 4] :=
            v0_phpH_elim (.var k) (.var z) (z + 20) (by v0m) (by v0m) (by v0m) (by v0m)
              fun i2 _ =>
                v0Cut1 (.lt (.var i2) k1)
                  (v0A1 (.lt (.var i2) (.var k)) (.lt (.var i2) k1) rfl rfl
                    fun ρ L h1 => by dsimp only [k1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                  (v0W (v0_phpH_mem_of_wit k1 (.var z) (.var i2)) (by v0m) (by v0m))
          have hAtJ_T : V0ExtProof [.eq (.var z) (.var j0), phpCompHForm, .lt k1 phpM,
              .lt (.var z) phpN, .mem (.add (.mul (.var k) phpN) (.var j0)) 0] [.mem r1 4] :=
            v0Cut1 (.lt (.var k) k1)
              (v0W (v0ArithTrue (.lt (.var k) k1) rfl fun _ _ => by
                dsimp only [k1, satArithAtom, NumTerm.evalLen]
                exact decide_eq_true (by omega)) (by v0m) (by v0m))
              (v0Cut1 (.eq (.add (.mul (.var k) phpN) (.var j0)) r0)
                (v0A1 (.eq (.var z) (.var j0)) (.eq (.add (.mul (.var k) phpN) (.var j0)) r0) rfl rfl
                  fun ρ L h1 => by dsimp only [r0, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
                (v0Cut1 _ (v0W (v0_memCong_iff (.add (.mul (.var k) phpN) (.var j0)) r0 0)
                    (by v0m) (by v0m))
                  (v0Cut1 (.mem r0 0)
                    (v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var k) phpN) (.var j0)) 0,
                        .mem r0 0]) 2 [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl)
                      (by v0m) (by v0m))
                    (v0W (v0_phpH_mem_of_wit k1 (.var z) (.var k)) (by v0m) (by v0m)))))
          have hAtJ_F : V0ExtProof [.eq (.var z) (.var j0), phpInjForm, phpCompHForm,
              .lt (.var k) phpN1, .lt (.var k) phpM, .lt (.var z) phpN,
              .mem (.add (.mul (.var k) phpN) (.var j0)) 0, .mem r0 4] [] :=
            v0_phpH_elim (.var k) (.var z) (max z j0 + 20) (by v0m) (by v0m) (by v0m) (by v0m)
              fun i2 hi2 => by
                have hi2_5 : 5 < i2 := by omega
                have hk_5 : 5 < k := by omega
                exact v0Cut1 (.lt (.var i2) phpN1)
                  (v0A2 (.lt (.var i2) (.var k)) (.lt (.var k) phpN1) (.lt (.var i2) phpN1)
                    rfl rfl rfl fun ρ L h1 h2 => by
                      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                  (v0Cut1 (.neg (.eq (.var k) (.var i2)))
                    (.negR _ (v0ABot2 (.lt (.var i2) (.var k)) (.eq (.var k) (.var i2)) rfl rfl
                      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
                    (v0Cut1 (.eq (.add (.mul (.var k) phpN) (.var j0)) r0)
                      (v0A1 (.eq (.var z) (.var j0))
                        (.eq (.add (.mul (.var k) phpN) (.var j0)) r0) rfl rfl
                        fun ρ L h1 => by
                          dsimp only [r0, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
                      (v0Cut1 _ (v0W (v0_memCong_iff (.add (.mul (.var k) phpN) (.var j0)) r0 0)
                          (by v0m) (by v0m))
                        (v0Cut1 (.mem r0 0)
                          (v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var k) phpN) (.var j0)) 0,
                              .mem r0 0]) 2 [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl)
                            (by v0m) (by v0m))
                          (v0W (v0_php_inj_contra k i2 z hk_5 hi2_5 hz_5) (by v0m) (by v0m))))))
          let P0 := binLeForm (binSumBV Ak1 C0) (binSumBV Ak C1) phpW
          let P0' := binLeForm (binSumBV Ak1 C0') (binSumBV Ak C1') phpW
          let P1 := binLeForm (binSumBV (binSumBV Ak1 C0) oneBV) (binSumBV Ak C1) phpW
          let P1' := binLeForm (binSumBV (binSumBV Ak1 C0') oneBV) (binSumBV Ak C1') phpW
          have hAllAlg : V0ExtProof [zeroAbove Ak1 phpBnd phpW, zeroAbove Ak phpBnd phpW,
              zeroAbove C0' phpBnd phpW, zeroAbove C1 phpBnd phpW,
              phpCompHForm, .lt (.var k) phpM, .lt k1 phpM, .lt (.var z) phpN,
              numOnesForm 4 5 phpLZ phpW]
              [.and (.and (.imp P0 P0') (.imp P1 P1'))
                    (.imp (.and (.neg (.mem r0 4)) (.mem r1 4)) (.imp P0 P1'))] :=
            v0Cut1 _ (v0W (v0_php_row_step_eq (.var k) z) (by v0m) (by v0m))
              (v0AndL _ _
                (v0Cut1 _ (v0W (v0_php_row_step_eq k1 z) (by v0m) (by v0m))
                  (v0AndL _ _
                    (v0CaseSplit (.mem r0 4)
                      (v0Cut1 (.mem r1 4) (v0W hMono4 (by v0m) (by v0m))
                        (v0Cut1 (binEqForm C0' (binSumBV C0 oneBV) phpW)
                          (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4,
                              binEqForm C0' (binSumBV C0 oneBV) phpW]) 2
                            [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                          (v0Cut1 (binEqForm C1' (binSumBV C1 oneBV) phpW)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem r1 4,
                                binEqForm C1' (binSumBV C1 oneBV) phpW]) 2
                              [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                            (v0Cut1 _ (v0W (v0_php_alg_both Ak1 Ak C0 C0' C1 C1') (by v0m) (by v0m))
                              (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4, .mem r1 4,
                                  .imp P0 P0', .imp P1 P1', .imp P0 P1']) 5
                                [.atom 0, .and (.atom 2) (.atom 3)]
                                [.and (.and (.atom 2) (.atom 3))
                                      (.imp (.and (.neg (.atom 0)) (.atom 1)) (.atom 4))] rfl)
                                (by v0m) (by v0m))))))
                      (v0Cut1 (binEqForm C0' C0 phpW)
                        (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4, binEqForm C0' C0 phpW]) 2
                          [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl)
                          (by v0m) (by v0m))
                        (v0CaseSplit (.mem r1 4)
                          (v0Cut1 (binEqForm C1' (binSumBV C1 oneBV) phpW)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem r1 4,
                                binEqForm C1' (binSumBV C1 oneBV) phpW]) 2
                              [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                            (v0Cut1 _ (v0W (v0_php_alg_gain Ak1 Ak C0 C0' C1 C1') (by v0m) (by v0m))
                              (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4, .mem r1 4,
                                  .imp P0 P0', .imp P1 P1', .imp P0 P1']) 5
                                [.and (.atom 4) (.and (.atom 2) (.atom 3))]
                                [.and (.and (.atom 2) (.atom 3))
                                      (.imp (.and (.neg (.atom 0)) (.atom 1)) (.atom 4))] rfl)
                                (by v0m) (by v0m))))
                          (v0Cut1 (binEqForm C1' C1 phpW)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem r1 4, binEqForm C1' C1 phpW]) 2
                              [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl)
                              (by v0m) (by v0m))
                            (v0Cut1 _ (v0W (v0_php_alg_same Ak1 Ak C0 C0' C1 C1') (by v0m) (by v0m))
                              (v0W (buildV0ExtTT (v0EnvOf [.mem r0 4, .mem r1 4,
                                  .imp P0 P0', .imp P1 P1', .imp P0 P1']) 5
                                [.neg (.atom 1), .and (.atom 2) (.atom 3)]
                                [.and (.and (.atom 2) (.atom 3))
                                      (.imp (.and (.neg (.atom 0)) (.atom 1)) (.atom 4))] rfl)
                                (by v0m) (by v0m))))))))))
          exact v0Cut1 (.le (.var z) phpN) (v0W hz_le (by v0m) (by v0m))
            (v0Cut1 (.lt (.var z) phpN) (v0W hz_lt (by v0m) (by v0m))
              (v0Cut1 (.lt (.var k) phpM) (v0W hk_ltM (by v0m) (by v0m))
                (v0Cut1 (.lt k1 phpM) (v0W hk1_ltM (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hb_Ak1 (by v0m) (by v0m))
                    (v0Cut1 _ (v0W hb_Ak (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hb_C0' (by v0m) (by v0m))
                        (v0Cut1 _ (v0W hb_C1 (by v0m) (by v0m))
                          (v0Cut1 (.and (.imp (.le (.var z) (.var j0)) P0)
                              (.imp (.lt (.var j0) (.var z)) P1))
                            (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) phpN,
                                .and (.imp (.le (.var z) (.var j0)) P0)
                                     (.imp (.lt (.var j0) (.var z)) P1)]) 2
                              [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
                            (v0AndL _ _
                              (v0Cut1 _ (v0W hAllAlg (by v0m) (by v0m))
                                (v0AndL _ _ (v0AndL _ _
                                  (.andR _ _
                                    (v0ImpR _ _
                                      (v0Cut1 (.le (.var z) (.var j0))
                                        (v0A1 (.le z1 (.var j0)) (.le (.var z) (.var j0)) rfl rfl
                                          fun ρ L h1 => by
                                            dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                                        (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) (.var j0), P0, P0']) 3
                                          [.atom 0, .imp (.atom 0) (.atom 1), .imp (.atom 1) (.atom 2)]
                                          [.atom 2] rfl) (by v0m) (by v0m))))
                                    (v0ImpR _ _
                                      (v0ArithOr (.le (.var z) (.var j0)) (.lt (.var j0) (.var z)) rfl rfl
                                        (fun ρ _ => by
                                          dsimp only [satArithAtom, NumTerm.evalLen]
                                          if h0 : ρ z ≤ ρ j0 then
                                            left; exact decide_eq_true h0
                                          else
                                            right; exact decide_eq_true (by omega))
                                        (v0Cut1 (.eq (.var z) (.var j0))
                                          (v0A2 (.le (.var z) (.var j0)) (.lt (.var j0) z1)
                                            (.eq (.var z) (.var j0)) rfl rfl rfl fun ρ L h1 h2 => by
                                              dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                                          (v0Cut1 (.mem r1 4) (v0W hAtJ_T (by v0m) (by v0m))
                                            (v0Cut1 (.neg (.mem r0 4))
                                              (.negR _ (v0W hAtJ_F (by v0m) (by v0m)))
                                              (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) (.var j0),
                                                  .mem r0 4, .mem r1 4, P0, P1']) 5
                                                [.atom 0, .neg (.atom 1), .atom 2,
                                                 .imp (.atom 0) (.atom 3),
                                                 .imp (.and (.neg (.atom 1)) (.atom 2))
                                                   (.imp (.atom 3) (.atom 4))]
                                                [.atom 4] rfl) (by v0m) (by v0m)))))
                                        (v0W (buildV0ExtTT (v0EnvOf [.lt (.var j0) (.var z), P1, P1']) 3
                                          [.atom 0, .imp (.atom 0) (.atom 1), .imp (.atom 1) (.atom 2)]
                                          [.atom 2] rfl) (by v0m) (by v0m)))))))))))))))))))
    have hEnd0 : V0ExtProof [] [binEqForm (binSumBV (binSumBV Ak1 (mkC0 phpN)) oneBV)
        (binSumBV (binSumBV Ak1 Ak1) oneBV) phpW] :=
      v0Cut1 (.eq (.add (.mul (.var k) phpN) phpN) (.mul k1 phpN))
        (v0ArithTrue (.eq (.add (.mul (.var k) phpN) phpN) (.mul k1 phpN)) rfl fun _ _ => by
          dsimp only [k1, phpN, satArithAtom, NumTerm.evalLen]
          apply decide_eq_true; simp only [Nat.add_mul, Nat.one_mul])
        (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.add (.mul (.var k) phpN) phpN) (.mul k1 phpN) phpW)
            (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binEq_refl Ak1 phpW) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_binEq_binSum_congr Ak1 Ak1 (mkC0 phpN) Ak1 phpW) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binEq_refl oneBV phpW) (by v0m) (by v0m))
                (v0W (v0_binEq_binSum_congr (binSumBV Ak1 (mkC0 phpN)) (binSumBV Ak1 Ak1)
                  oneBV oneBV phpW) (by v0m) (by v0m))))))
    have hEnd1 : V0ExtProof [] [binEqForm (binSumBV Ak (mkC1 phpN)) (binSumBV Ak (phpA k2)) phpW] :=
      v0Cut1 (.eq (.add (.mul k1 phpN) phpN) (.mul k2 phpN))
        (v0ArithTrue (.eq (.add (.mul k1 phpN) phpN) (.mul k2 phpN)) rfl fun _ _ => by
          dsimp only [k2, k1, phpN, satArithAtom, NumTerm.evalLen]
          apply decide_eq_true; simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc])
        (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.add (.mul k1 phpN) phpN) (.mul k2 phpN) phpW)
            (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binEq_refl Ak phpW) (by v0m) (by v0m))
            (v0W (v0_binEq_binSum_congr Ak Ak (mkC1 phpN) (phpA k2) phpW) (by v0m) (by v0m))))
    exact v0Cut1 (.le phpN phpN)
      (v0W (v0ArithTrue (.le phpN phpN) rfl fun _ _ => by simp [satArithAtom]) (by v0m) (by v0m))
      (v0Cut1 _ (v0W hind (by v0m) (by v0m))
        (v0Cut1 (binLeForm (binSumBV (binSumBV Ak1 (mkC0 phpN)) oneBV) (binSumBV Ak (mkC1 phpN)) phpW)
          (v0W (buildV0ExtTT (v0EnvOf [.le phpN phpN, .lt (.var j0) phpN,
              .imp (.le phpN (.var j0)) (binLeForm (binSumBV Ak1 (mkC0 phpN)) (binSumBV Ak (mkC1 phpN)) phpW),
              binLeForm (binSumBV (binSumBV Ak1 (mkC0 phpN)) oneBV) (binSumBV Ak (mkC1 phpN)) phpW]) 4
            [.atom 0, .atom 1,
             .imp (.atom 0) (.and (.atom 2) (.imp (.atom 1) (.atom 3)))]
            [.atom 3] rfl) (by v0m) (by v0m))
          (v0Cut1 _ (v0W hEnd0 (by v0m) (by v0m))
            (v0Cut1 _ (v0W hEnd1 (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV (binSumBV Ak1 (mkC0 phpN)) oneBV)
                  (binSumBV (binSumBV Ak1 Ak1) oneBV) (binSumBV Ak (mkC1 phpN)) phpW)
                  (by v0m) (by v0m))
                (v0W (v0_binLe_congr_right (binSumBV (binSumBV Ak1 Ak1) oneBV)
                  (binSumBV Ak (mkC1 phpN)) (binSumBV Ak (phpA k2)) phpW) (by v0m) (by v0m)))))))

private def v0_php_reassoc_lower (Az Az1 Nz Nz1 : BitVecForm) :
    V0ExtProof [binEqForm Nz1 (binSumBV Nz oneBV) phpW]
      [binEqForm (binSumBV (binSumBV (binSumBV Az Nz) Az1) oneBV)
        (binSumBV Az (binSumBV Az1 Nz1)) phpW] := by
  have h1 : V0ExtProof [] [binEqForm (binSumBV (binSumBV Az Nz) Az1)
      (binSumBV Az (binSumBV Az1 Nz)) phpW] :=
    v0Cut1 _ (v0_binSum_assoc Az Nz Az1 phpW)
      (v0Cut1 _ (v0W (v0_binSum_comm Nz Az1 phpW) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_refl Az phpW) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binEq_binSum_congr Az Az (binSumBV Nz Az1) (binSumBV Az1 Nz) phpW)
              (by v0m) (by v0m))
            (v0W (v0_binEq_trans (binSumBV (binSumBV Az Nz) Az1)
              (binSumBV Az (binSumBV Nz Az1)) (binSumBV Az (binSumBV Az1 Nz)) phpW)
              (by v0m) (by v0m)))))
  have h2 : V0ExtProof [] [binEqForm (binSumBV (binSumBV (binSumBV Az Nz) Az1) oneBV)
      (binSumBV Az (binSumBV (binSumBV Az1 Nz) oneBV)) phpW] :=
    v0Cut1 _ h1
      (v0Cut1 _ (v0W (v0_binEq_refl oneBV phpW) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_binSum_congr (binSumBV (binSumBV Az Nz) Az1)
            (binSumBV Az (binSumBV Az1 Nz)) oneBV oneBV phpW) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binSum_assoc Az (binSumBV Az1 Nz) oneBV phpW) (by v0m) (by v0m))
            (v0W (v0_binEq_trans (binSumBV (binSumBV (binSumBV Az Nz) Az1) oneBV)
              (binSumBV (binSumBV Az (binSumBV Az1 Nz)) oneBV)
              (binSumBV Az (binSumBV (binSumBV Az1 Nz) oneBV)) phpW) (by v0m) (by v0m)))))
  have h3 : V0ExtProof [binEqForm Nz1 (binSumBV Nz oneBV) phpW]
      [binEqForm (binSumBV Az (binSumBV (binSumBV Az1 Nz) oneBV))
        (binSumBV Az (binSumBV Az1 Nz1)) phpW] :=
    v0Cut1 _ (v0W (v0_binEq_symm Nz1 (binSumBV Nz oneBV) phpW) (by v0m) (by v0m))
      (v0Cut1 _ (v0W (v0_binEq_refl Az1 phpW) (by v0m) (by v0m))
        (v0Cut1 _ (v0W (v0_binEq_binSum_congr Az1 Az1 (binSumBV Nz oneBV) Nz1 phpW) (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_binSum_assoc Az1 Nz oneBV phpW) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_binEq_trans (binSumBV (binSumBV Az1 Nz) oneBV)
                (binSumBV Az1 (binSumBV Nz oneBV)) (binSumBV Az1 Nz1) phpW) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binEq_refl Az phpW) (by v0m) (by v0m))
                (v0W (v0_binEq_binSum_congr Az Az (binSumBV (binSumBV Az1 Nz) oneBV)
                  (binSumBV Az1 Nz1) phpW) (by v0m) (by v0m)))))))
  exact v0Cut1 _ (v0W h2 (by v0m) (by v0m))
    (v0Cut1 _ (v0W h3 (by v0m) (by v0m))
      (v0W (v0_binEq_trans (binSumBV (binSumBV (binSumBV Az Nz) Az1) oneBV)
        (binSumBV Az (binSumBV (binSumBV Az1 Nz) oneBV))
        (binSumBV Az (binSumBV Az1 Nz1)) phpW) (by v0m) (by v0m)))

private def v0_php_lower :
    V0ExtProof phpCtx [binLeForm (binSumBV (phpA phpN1) (phpCnt phpN1)) (phpA phpM) phpW] := by
  let mkLow (k : NumTerm) : SigmaB0Form :=
    .imp (.le k phpN1) (binLeForm (binSumBV (phpA k) (phpCnt k)) (phpA (.add k .one)) phpW)
  have hind : V0ExtProof phpCtx [mkLow phpN1] :=
    v0IndClean 20 mkLow phpN1
      (fun s => by
        let s1 := updateEnv NumTerm.var 20 s
        have hn1 : ∀ ρ L, evalSub s1 ρ L phpN1 = phpN1.evalLen ρ L :=
          fun ρ L => evalSub_upd1_fresh 20 (t := phpN1) (by decide) s ρ L
        have hn : ∀ ρ L, evalSub s1 ρ L phpN = phpN.evalLen ρ L :=
          fun ρ L => evalSub_upd1_fresh 20 (t := phpN) (by decide) s ρ L
        have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L phpW = phpW.evalLen ρ L :=
          fun ρ L _ => evalSub_upd1_fresh 20 (t := phpW) (by decide) s ρ L
        have hk : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var 20) = evalSub NumTerm.var ρ L s :=
          fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
        have hm0 : ∀ ρ L, satArithList [] ρ L →
            evalSub s1 ρ L (.mul (.var 20) phpN) = evalSub NumTerm.var ρ L (.mul s phpN) :=
          fun ρ L hC => by
            have hk' := hk ρ L hC; rw [evalSub_id] at hk'
            have hn' := hn ρ L; rw [evalSub_id]
            change evalSub s1 ρ L (.var 20) * evalSub s1 ρ L phpN = s.evalLen ρ L * phpN.evalLen ρ L
            rw [hk', hn']
        have hm1 : ∀ ρ L, satArithList [] ρ L →
            evalSub s1 ρ L (.mul (.add (.var 20) .one) phpN) =
            evalSub NumTerm.var ρ L (.mul (.add s .one) phpN) :=
          fun ρ L hC => by
            have hk' := hk ρ L hC; rw [evalSub_id] at hk'
            have hn' := hn ρ L; rw [evalSub_id]
            change (evalSub s1 ρ L (.var 20) + 1) * evalSub s1 ρ L phpN = (s.evalLen ρ L + 1) * phpN.evalLen ρ L
            rw [hk', hn']
        exact ⟨fun ρ L hC => by
            change (evalSub s1 ρ L (.var 20) ≤ evalSub s1 ρ L phpN1) ↔ _
            rw [hk ρ L hC, hn1 ρ L, evalSub_id phpN1],
          sameArithShapeEnv_binLe2
            (sameBVEnv_binSumBV (sameBVEnv_rowBV 5 _ _ phpW phpW hm0 hw)
              (sameBVEnv_rowBV 3 (.var 20) s phpW phpW hk hw))
            (sameBVEnv_rowBV 5 _ _ phpW phpW hm1 hw) hw⟩)
      (v0ImpR _ _
        (v0Cut1 _ (v0W v0_php_A0_A1_zero (by v0m) (by v0m))
          (v0AndL _ _
            (v0Cut1 _ (v0W (v0_numOnes_base 2 3 phpN1 phpW) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binEq_binSum_congr (phpA .zero) zeroBV (phpCnt .zero) zeroBV phpW)
                  (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_binSum_zero zeroBV phpW) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_binEq_trans (binSumBV (phpA .zero) (phpCnt .zero))
                      (binSumBV zeroBV zeroBV) zeroBV phpW) (by v0m) (by v0m))
                    (v0Cut1 _ (v0W (v0_binEq_symm (binSumBV (phpA .zero) (phpCnt .zero)) zeroBV phpW)
                        (by v0m) (by v0m))
                      (v0Cut1 (.eq (.mul .one phpN) (.mul (.add .zero .one) phpN))
                        (v0W (v0ArithTrue (.eq (.mul .one phpN) (.mul (.add .zero .one) phpN)) rfl
                          fun _ _ => by dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true rfl)
                          (by v0m) (by v0m))
                        (v0Cut1 _ (v0W (v0_rowBV_eq_congr 5 (.mul .one phpN)
                            (.mul (.add .zero .one) phpN) phpW) (by v0m) (by v0m))
                          (v0Cut1 _ (v0W (v0_binEq_symm (phpA .one) zeroBV phpW) (by v0m) (by v0m))
                            (v0Cut1 _ (v0W (v0_binEq_trans zeroBV (phpA .one)
                                (phpA (.add .zero .one)) phpW) (by v0m) (by v0m))
                              (v0Cut1 _ (v0W (v0_binLe_refl zeroBV phpW) (by v0m) (by v0m))
                                (v0Cut1 _ (v0W (v0_binLe_congr_left zeroBV
                                    (binSumBV (phpA .zero) (phpCnt .zero)) zeroBV phpW)
                                    (by v0m) (by v0m))
                                  (v0W (v0_binLe_congr_right (binSumBV (phpA .zero) (phpCnt .zero))
                                    zeroBV (phpA (.add .zero .one)) phpW) (by v0m) (by v0m))))))))))))))))
      (fun z hz => v0ImpR _ _ (by
        have hz15 : 15 < z := by
          have hlt20 : 20 ≤ (mkLow (.var 20)).maxVar := by
            dsimp only [mkLow, SigmaB0Form.maxVar, SigmaB0Form.imp, NumTerm.maxVar]
            exact Nat.le_trans (Nat.le_max_left 20 _) (Nat.le_max_left _ _)
          exact Nat.lt_of_le_of_lt (by decide : 15 ≤ 20) (fresh_gt_of_let hlt20 hz)
        clear hz
        let z1 := NumTerm.add (.var z) .one
        let z2 := NumTerm.add z1 .one
        let Az := phpA (.var z)
        let Az1 := phpA z1
        let Az2 := phpA z2
        let Nz := phpCnt (.var z)
        let Nz1 := phpCnt z1
        have hz_le : V0ExtProof [.le z1 phpN1] [.le (.var z) phpN1] :=
          v0A1 (.le z1 phpN1) (.le (.var z) phpN1) rfl rfl
            fun ρ L h1 => by dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hz_lt : V0ExtProof [.le z1 phpN1] [.lt (.var z) phpN1] :=
          v0A1 (.le z1 phpN1) (.lt (.var z) phpN1) rfl rfl
            fun ρ L h1 => by dsimp only [z1, satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
        have hb_Az : V0ExtProof [.lt (.var z) phpN1, numOnesForm 4 5 phpLZ phpW]
            [zeroAbove Az phpBnd phpW] :=
          v0Cut1 (.le (.mul (.var z) phpN) phpLZ)
            (v0A1 (.lt (.var z) phpN1) (.le (.mul (.var z) phpN) phpLZ) rfl rfl fun ρ L h1 => by
              dsimp only [phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢
              exact Nat.mul_le_mul_right _ (by omega))
            (v0W (v0_phpC_zeroAbove (.mul (.var z) phpN)) (by v0m) (by v0m))
        have hb_Az1 : V0ExtProof [.lt (.var z) phpN1, numOnesForm 4 5 phpLZ phpW]
            [zeroAbove Az1 phpBnd phpW] :=
          v0Cut1 (.le (.mul z1 phpN) phpLZ)
            (v0A1 (.lt (.var z) phpN1) (.le (.mul z1 phpN) phpLZ) rfl rfl fun ρ L h1 => by
              dsimp only [z1, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢
              exact Nat.mul_le_mul_right _ (by omega))
            (v0W (v0_phpC_zeroAbove (.mul z1 phpN)) (by v0m) (by v0m))
        have hb_Az2 : V0ExtProof [.lt (.var z) phpN1, numOnesForm 4 5 phpLZ phpW]
            [zeroAbove Az2 phpBnd phpW] :=
          v0Cut1 (.le (.mul z2 phpN) phpLZ)
            (v0A1 (.lt (.var z) phpN1) (.le (.mul z2 phpN) phpLZ) rfl rfl fun ρ L h1 => by
              dsimp only [z2, z1, phpLZ, phpM, phpN1, phpN, satArithAtomP, NumTerm.evalLen] at h1 ⊢
              exact Nat.mul_le_mul_right _ (by omega))
            (v0W (v0_phpC_zeroAbove (.mul z2 phpN)) (by v0m) (by v0m))
        have hb_Nz1 : V0ExtProof [.le z1 phpN1, numOnesForm 2 3 phpN1 phpW]
            [zeroAbove Nz1 phpBnd phpW] :=
          v0_phpCnt_zeroAbove z1
        have hNoCancel : V0ExtProof [zeroAbove Az phpBnd phpW, zeroAbove Az1 phpBnd phpW,
            zeroAbove Az2 phpBnd phpW, zeroAbove Nz1 phpBnd phpW]
            [.and (.neg (carryForm Az1 Az1 phpW))
              (.and (.neg (carryForm (binSumBV Az1 Az1) oneBV phpW))
                (.and (.neg (carryForm (binSumBV Az1 Nz1) Az phpW))
                      (.neg (carryForm Az2 Az phpW))))] :=
          v0Cut1 _ (v0W (v0_zeroAbove_binSum Az1 Az1 phpBnd phpW) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_zeroAbove_binSum Az1 Nz1 phpBnd phpW) (by v0m) (by v0m))
              (v0Cut1 _ (v0W v0_oneBV_phpBnd (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_php_za0_to_1 oneBV) (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_php_za0_to_1 Az) (by v0m) (by v0m))
                    (.andR _ _
                      (v0W (v0_php_noCarry0 Az1 Az1) (by v0m) (by v0m))
                      (.andR _ _
                        (v0W (v0_php_noCarry1 (binSumBV Az1 Az1) oneBV) (by v0m) (by v0m))
                        (.andR _ _
                          (v0W (v0_php_noCarry1 (binSumBV Az1 Nz1) Az) (by v0m) (by v0m))
                          (v0W (v0_php_noCarry0 Az2 Az) (by v0m) (by v0m)))))))))
        exact v0Cut1 (.le (.var z) phpN1) (v0W hz_le (by v0m) (by v0m))
          (v0Cut1 (.lt (.var z) phpN1) (v0W hz_lt (by v0m) (by v0m))
            (v0Cut1 (binLeForm (binSumBV Az Nz) Az1 phpW)
              (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) phpN1,
                  binLeForm (binSumBV Az Nz) Az1 phpW]) 2
                [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m))
              (v0Cut1 _ (v0W hb_Az (by v0m) (by v0m))
                (v0Cut1 _ (v0W hb_Az1 (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hb_Az2 (by v0m) (by v0m))
                    (v0Cut1 _ (v0W hb_Nz1 (by v0m) (by v0m))
                      (v0Cut1 _ (v0W hNoCancel (by v0m) (by v0m))
                        (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _ (v0SwapL _ _ (v0AndL _ _
                          (v0Cut1 _ (v0W (v0_binLe_add_mono (binSumBV Az Nz) Az1 Az1 phpW)
                              (by v0m) (by v0m))
                            (v0AndL _ _
                              (v0Cut1 _ (v0W (v0_binLe_add_mono (binSumBV (binSumBV Az Nz) Az1)
                                  (binSumBV Az1 Az1) oneBV phpW) (by v0m) (by v0m))
                                (v0AndL _ _
                                  (v0Cut1 _ (v0W (v0_php_pigeon_step z hz15) (by v0m) (by v0m))
                                    (v0Cut1 _ (v0W (v0_binLe_trans
                                        (binSumBV (binSumBV (binSumBV Az Nz) Az1) oneBV)
                                        (binSumBV (binSumBV Az1 Az1) oneBV)
                                        (binSumBV Az Az2) phpW) (by v0m) (by v0m))
                                      (v0Cut1 _ (v0W (v0_php_cnt_step (.var z)) (by v0m) (by v0m))
                                        (v0Cut1 _ (v0W (v0_php_reassoc_lower Az Az1 Nz Nz1)
                                            (by v0m) (by v0m))
                                          (v0Cut1 _ (v0W (v0_binLe_congr_left
                                              (binSumBV (binSumBV (binSumBV Az Nz) Az1) oneBV)
                                              (binSumBV Az (binSumBV Az1 Nz1))
                                              (binSumBV Az Az2) phpW) (by v0m) (by v0m))
                                            (v0W (v0_php_add_cancel_l Az (binSumBV Az1 Nz1) Az2 phpW)
                                              (by v0m) (by v0m)))))))))))))))))))))))))
  exact v0Cut1 (.le phpN1 phpN1)
    (v0W (v0ArithTrue (.le phpN1 phpN1) rfl fun _ _ => by simp [satArithAtom]) (by v0m) (by v0m))
    (v0Cut1 _ (v0W hind (by v0m) (by v0m))
      (v0W (buildV0ExtTT (v0EnvOf [.le phpN1 phpN1,
          binLeForm (binSumBV (phpA phpN1) (phpCnt phpN1)) (phpA phpM) phpW]) 2
        [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m)))

private def v0_php_contra : V0ExtProof phpCtx [] :=
  v0ArithOr (.eq phpN .zero) (.lt .zero phpN) rfl rfl
    (fun ρ _ => by
      dsimp only [phpN, satArithAtom, NumTerm.evalLen]
      if h0 : ρ 0 = 0 then
        left; exact decide_eq_true h0
      else
        right; exact decide_eq_true (by omega))
    (v0Cut1 (.lt .zero phpN1)
      (v0W (v0ArithTrue (.lt .zero phpN1) rfl fun _ _ => by
        dsimp only [phpN1, phpN, satArithAtom, NumTerm.evalLen]
        exact decide_eq_true (by omega)) (by v0m) (by v0m))
      (v0_php_tot_elim .zero 20 (by v0m) (by v0m) fun j0 _ =>
        v0ABot2 (.eq phpN .zero) (.lt (.var j0) phpN) rfl rfl
          fun ρ L h1 h2 => by dsimp only [phpN, satArithAtomP, NumTerm.evalLen] at h1 h2; omega))
    (by
      let S := binSumBV (phpA phpN1) (phpCnt phpN)
      have hn_lt : V0ExtProof [] [.lt phpN phpN1] :=
        v0ArithTrue (.lt phpN phpN1) rfl fun _ _ => by
          dsimp only [phpN1, phpN, satArithAtom, NumTerm.evalLen]
          exact decide_eq_true (by omega)
      have hn_le : V0ExtProof [] [.le phpN phpN1] :=
        v0ArithTrue (.le phpN phpN1) rfl fun _ _ => by
          dsimp only [phpN1, phpN, satArithAtom, NumTerm.evalLen]
          exact decide_eq_true (by omega)
      have ha_le : V0ExtProof [] [.le (.mul phpN1 phpN) phpLZ] :=
        v0ArithTrue (.le (.mul phpN1 phpN) phpLZ) rfl fun _ _ => by
          dsimp only [phpLZ, phpM, phpN1, phpN, satArithAtom, NumTerm.evalLen]
          apply decide_eq_true; simp only [Nat.add_mul, Nat.one_mul]; omega
      have hw_pos : V0ExtProof [] [.lt .zero phpW] :=
        v0ArithTrue (.lt .zero phpW) rfl fun _ _ => by
          dsimp only [phpW, phpBnd2, phpBnd1, phpBnd, satArithAtom, NumTerm.evalLen]
          exact decide_eq_true (by omega)
      have hEqS : V0ExtProof [phpCompOnesForm, numOnesForm 2 3 phpN1 phpW]
          [binEqForm (binSumBV (phpA phpN1) (phpCnt phpN1)) (binSumBV S oneBV) phpW] :=
        v0Cut1 _ (v0W hn_lt (by v0m) (by v0m))
          (v0Cut1 _ (v0W (v0_php_cnt_step phpN) (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_binEq_refl (phpA phpN1) phpW) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binEq_binSum_congr (phpA phpN1) (phpA phpN1)
                  (phpCnt phpN1) (binSumBV (phpCnt phpN) oneBV) phpW) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_binSum_assoc (phpA phpN1) (phpCnt phpN) oneBV phpW)
                    (by v0m) (by v0m))
                  (v0Cut1 _ (v0W (v0_binEq_symm (binSumBV S oneBV)
                      (binSumBV (phpA phpN1) (binSumBV (phpCnt phpN) oneBV)) phpW) (by v0m) (by v0m))
                    (v0W (v0_binEq_trans (binSumBV (phpA phpN1) (phpCnt phpN1))
                      (binSumBV (phpA phpN1) (binSumBV (phpCnt phpN) oneBV))
                      (binSumBV S oneBV) phpW) (by v0m) (by v0m)))))))
      have hNoS : V0ExtProof [numOnesForm 4 5 phpLZ phpW, numOnesForm 2 3 phpN1 phpW]
          [.neg (carryForm S oneBV phpW)] :=
        v0Cut1 _ (v0W ha_le (by v0m) (by v0m))
          (v0Cut1 _ (v0W hn_le (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_phpC_zeroAbove (.mul phpN1 phpN)) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_phpCnt_zeroAbove phpN) (by v0m) (by v0m))
                (v0Cut1 _ (v0W (v0_zeroAbove_binSum (phpA phpN1) (phpCnt phpN) phpBnd phpW)
                    (by v0m) (by v0m))
                  (v0Cut1 _ (v0W v0_oneBV_phpBnd (by v0m) (by v0m))
                    (v0Cut1 _ (v0W (v0_php_za0_to_1 oneBV) (by v0m) (by v0m))
                      (v0W (v0_php_noCarry1 S oneBV) (by v0m) (by v0m))))))))
      exact v0Cut1 _ (v0W v0_php_lower (by v0m) (by v0m))
        (v0Cut1 _ (v0W v0_php_upper (by v0m) (by v0m))
          (v0Cut1 _ (v0W hEqS (by v0m) (by v0m))
            (v0Cut1 _ (v0W (v0_binLe_congr_left (binSumBV (phpA phpN1) (phpCnt phpN1))
                (binSumBV S oneBV) (phpA phpM) phpW) (by v0m) (by v0m))
              (v0Cut1 _ (v0W (v0_binLe_trans (binSumBV S oneBV) (phpA phpM) S phpW) (by v0m) (by v0m))
                (v0Cut1 _ (v0W hNoS (by v0m) (by v0m))
                  (v0Cut1 _ (v0W hw_pos (by v0m) (by v0m))
                    (v0W (v0_binLe_succ_self_contra S phpW) (by v0m) (by v0m)))))))))

/-- **Explicit Syntactic Refutation of the Pigeonhole Principle `PHP^n_{n+1}` in `VTC⁰`
(`Cook–Nguyen 2010, Ch. IX, Theorem IX.3.12`):**
`VTC⁰` refutes `phpSigmaB0Form` (`phpTotForm ∧ phpInjForm`) via `NUMONES` double-counting over the
cumulative hole-occupancy table `Z_H` of length `(n + 2) * n`, establishing `A_{n+1} + (n + 1) ≤
A_{n+2} ≤ A_{n+1} + n`, contradiction. -/
def vtc0_refutes_php : VTC0Proof [] [phpSigmaB0Form] [] := by
  let lenU1 := NumTerm.mul (.add phpN1 .one) phpW
  let lenUH := NumTerm.mul (.add phpLZ .one) phpW
  refine .cutSigmaB1 2 2 phpN1 phpCompOnesForm
    (fun _ h => (List.not_mem_nil h).elim) rfl
    (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; rfl)
    (fun _ h => (List.not_mem_nil h).elim)
    (Or.inl rfl)
    (.comp 2 phpN1 (.const true) 10 (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 3 3 lenU1 (numOnesForm 2 3 phpN1 phpW)
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by decide, rfl⟩)
    rfl
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ2
      · rfl
      · rcases List.mem_singleton.mp hγ2 with rfl; rfl)
    (fun _ h => (List.not_mem_nil h).elim)
    (Or.inl rfl)
    (.numOnesAx rfl 2 3 phpN1 phpW (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 4 4 phpLZ phpCompHForm
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp2
      · exact ⟨by decide, rfl⟩
      · rcases List.mem_singleton.mp hp2 with rfl; exact ⟨by decide, rfl⟩)
    rfl
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ2
      · exact sigmaB0_hasStrVar_of_gt _ (by
          dsimp only [numOnesForm, binEqForm, binSuccForm, rowBV, zeroBV, phpN1, phpN, phpW,
            phpBnd2, phpBnd1, phpBnd, phpLZ, phpM, SigmaB0Form.iff, SigmaB0Form.imp,
            SigmaB0Form.xorForm, sigmaB0MaxStrVar, numTermMaxStrVar]; omega)
      · rcases List.mem_cons.mp hγ2 with rfl | hγ3
        · rfl
        · rcases List.mem_singleton.mp hγ3 with rfl; rfl)
    (fun _ h => (List.not_mem_nil h).elim)
    (Or.inl rfl)
    (.comp 4 phpLZ phpCompHPsi 11 (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  refine .cutSigmaB1 5 5 lenUH (numOnesForm 4 5 phpLZ phpW)
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp2
      · exact ⟨by decide, rfl⟩
      · rcases List.mem_cons.mp hp2 with rfl | hp3
        · exact ⟨by decide, rfl⟩
        · rcases List.mem_singleton.mp hp3 with rfl; exact ⟨by decide, rfl⟩)
    rfl
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hγ2
      · rfl
      · rcases List.mem_cons.mp hγ2 with rfl | hγ3
        · exact sigmaB0_hasStrVar_of_gt _ (by
            dsimp only [numOnesForm, binEqForm, binSuccForm, rowBV, zeroBV, phpN1, phpN, phpW,
              phpBnd2, phpBnd1, phpBnd, phpLZ, phpM, SigmaB0Form.iff, SigmaB0Form.imp,
              SigmaB0Form.xorForm, sigmaB0MaxStrVar, numTermMaxStrVar]; omega)
        · rcases List.mem_cons.mp hγ3 with rfl | hγ4
          · rfl
          · rcases List.mem_singleton.mp hγ4 with rfl; rfl)
    (fun _ h => (List.not_mem_nil h).elim)
    (Or.inl rfl)
    (.numOnesAx rfl 4 5 phpLZ phpW (by decide) rfl rfl) ?_
  rw [sigmaB0RenameStr_self]
  have hFinal : V0ExtProof [numOnesForm 4 5 phpLZ phpW, phpCompHForm,
      numOnesForm 2 3 phpN1 phpW, phpCompOnesForm, phpSigmaB0Form] [] :=
    v0Cut1 phpSigmaB0Form (v0W (.ax phpSigmaB0Form) (by v0m) (by v0m))
      (v0AndL phpTotForm phpInjForm (v0W v0_php_contra (by v0m) (by v0m)))
  exact .ofV0Ext hFinal

/-- **Explicit Syntactic Proof of `¬PHP^n_{n+1}` in `VTC⁰` (`Cook–Nguyen 2010, Ch. IX`):**
In stark contrast to `V⁰` (where Ajtai's switching-lemma lower bound rules out `PHP`), `VTC⁰` proves
`¬phpSigmaB0Form` unconditionally via `NUMONES` prefix counting. -/
def vtc0_proves_php : VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)] :=
  .cutSigmaB0 phpSigmaB0Form
    (.ofV0Ext (buildV0ExtTT (v0EnvOf [phpSigmaB0Form]) 1 [] [.atom 0, .neg (.atom 0)] rfl))
    (.weakR (.s0 (.neg phpSigmaB0Form)) vtc0_refutes_php)

end PNP.SecondOrderBoundedArith
