/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLVNLSecondOrderAxioms
import PNP.SecondOrderBoundedArithInclusions

/-!
# General Layered-DAG Recursion Inside `VNL`

This module develops reusable `V⁰` proof combinators and the general layered-DAG recursion theorem
inside the two-sorted bounded-arithmetic theory `VNL` of Cook and Nguyen (2010, Chapter IX, §3,
*Logical Foundations of Proof Complexity*, Cambridge University Press), built over the sequent
calculi of `PNP.VLVNLSecondOrderAxioms` and `PNP.SecondOrderBoundedArithInclusions`:

1. **Sequent Proof Combinators & `CONN` Unpacking (`v0A1`–`v0A3`, `ldBExElimBnd`, `ldBAllIntroBnd`,
   `ld_conn_base`, `ld_conn_step`):**
   Membership-automated arithmetic/propositional combinators, fresh-bound quantifier introduction
   and elimination rules, and `V⁰` projections of the `connForm` reachability matrix.
2. **General Layered-DAG Recursion in `VNL` (`LayeredDagSpec`, `layeredDagForm`,
   `vnl_layered_dag_recursion`, `vnl_layered_dag_any`, `v0_layeredDag_base`,
   `v0_layeredDag_step`):**
   Reduces any `Σ^B_0`-definable layered transition system on `(L + 1)` layers of width `W > 0`
   to a single `CONN` reachability query (`connAx`) plus `Σ^B_0`-comprehension (`cnCompCut`),
   proving the base-and-step recursion equations inside `V⁰` via a layer-freeze `Σ^B_0`-induction.

All definitions and proof constructors are computable.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: `V⁰` Proof Combinators & `CONN` Access Lemmas -/

/-- Empty-list membership eliminator used by the `v0m` sequent membership tactic. -/
theorem v0MemNil {P : SigmaB0Form → Prop} : ∀ φ ∈ ([] : List SigmaB0Form), P φ :=
  fun _ h => nomatch h

/-- Cons-list membership splitter used by the `v0m` sequent membership tactic. -/
theorem v0MemCons {a : SigmaB0Form} {l : List SigmaB0Form} {P : SigmaB0Form → Prop}
    (ha : P a) (hl : ∀ φ ∈ l, P φ) : ∀ φ ∈ a :: l, P φ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'

/-- Head membership witness used by the `v0m` sequent membership tactic. -/
theorem v0InHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l

/-- Tail membership step used by the `v0m` sequent membership tactic. -/
theorem v0InTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l :=
  .tail b h

scoped macro "v0step" : tactic => `(tactic| (first
  | with_reducible rfl
  | with_reducible_and_instances exact v0InHead
  | assumption
  | refine v0InTail ?_))

scoped macro "v0lhs1" : tactic => `(tactic| first | exact v0MemNil | refine v0MemCons ?_ ?_)

scoped macro "v0lhs5" : tactic => `(tactic| (
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1
  all_goals try v0lhs1))

scoped macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step
  all_goals try v0step))

scoped macro "v0m" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm]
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

/-- Weakens only the antecedent context of a `V0ExtProof`. -/
def ldWL {Γ Γ' Δ : List SigmaB0Form} (π : V0ExtProof Γ Δ)
    (hL : ∀ φ ∈ Γ, φ ∈ Γ') : V0ExtProof Γ' Δ :=
  v0W π hL fun _ h => h

/-- Single-premise arithmetic deduction rule with `v0m` membership defaults. -/
def v0A1 {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (h : ∀
  ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b)
    (hma : a ∈ Γ := by v0m) (hmb : b ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0Arith1 a b ha hb h hma hmb

/-- Two-premise arithmetic deduction rule with `v0m` membership defaults. -/
def v0A2 {Γ Δ : List SigmaB0Form} (a b c : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc
  : c.isArithAtom = true) (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c)
  (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m) (hmc : c ∈ Δ := by v0m) :
    V0ExtProof Γ Δ :=
  v0Arith2 a b c ha hb hc h hma hmb hmc

/-- Three-premise arithmetic deduction rule with `v0m` membership defaults. -/
def v0A3 {Γ Δ : List SigmaB0Form} (a b c d : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
  (hc : c.isArithAtom = true) (hd : d.isArithAtom = true) (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b →
  satArithAtomP ρ L c → satArithAtomP ρ L d) (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m)
    (hmc : c ∈ Γ := by v0m) (hmd : d ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0Arith3 a b c d ha hb hc hd h hma hmb hmc hmd

/-- One-premise arithmetic contradiction rule in `V0ExtProof`. -/
def v0ABot1 {Γ Δ : List SigmaB0Form} (a : SigmaB0Form) (ha : a.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → False) (hma : a ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0W (v0ArithFalse a ha fun ρ L => by
    cases hsat : satArithAtom ρ L a with
    | false => rfl
    | true =>
        exfalso
        apply h ρ L
        cases a <;> simp [satArithAtom, satArithAtomP] at hsat ⊢ <;> exact hsat)
    (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hma)
    (fun _ h => nomatch h)

/-- Two-premise arithmetic contradiction rule with `v0m` membership defaults. -/
def v0ABot2 {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (h
  : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → False)
    (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0ArithBot2 a b ha hb h hma hmb

/-- Three-premise arithmetic contradiction rule with `v0m` membership defaults. -/
def v0ABot3 {Γ Δ : List SigmaB0Form} (a b c : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
  (hc : c.isArithAtom = true) (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c → False)
  (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m) (hmc : c ∈ Γ := by v0m) :
    V0ExtProof Γ Δ :=
  v0ArithBot3 a b c ha hb hc h hma hmb hmc

/-- Unconditional arithmetic truth rule weakened to arbitrary `(Γ, Δ)`. -/
def v0ATrue {Γ Δ : List SigmaB0Form} (a : SigmaB0Form) (ha : a.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a) (hma : a ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0W (v0ArithTrue a ha fun ρ L => by
    have hp := h ρ L
    cases a <;> simp [satArithAtom, satArithAtomP] at hp ⊢ <;> exact hp)
    (fun _ h => nomatch h)
    (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hma)

/-- Structural shape equivalence for `SigmaB0Form.iff`. -/
theorem sameShape_iff {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {A₁ A₂ B₁ B₂ : SigmaB0Form} (hA :
  SameArithShapeEnv C s₁ s₂ A₁ A₂) (hB : SameArithShapeEnv C s₁ s₂ B₁ B₂) : SameArithShapeEnv C s₁ s₂ (A₁.iff B₁)
  (A₂.iff B₂) := ⟨⟨hA, hB⟩, ⟨hB, hA⟩⟩

/-- Structural shape equivalence for `SigmaB0Form.imp`. -/
theorem sameShape_imp {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {A₁ A₂ B₁ B₂ : SigmaB0Form} (hA :
  SameArithShapeEnv C s₁ s₂ A₁ A₂) (hB : SameArithShapeEnv C s₁ s₂ B₁ B₂) : SameArithShapeEnv C s₁ s₂ (A₁.imp B₁)
  (A₂.imp B₂) := ⟨hA, hB⟩

/-- Evaluates `evalSub` congruently on variables `≤ t.maxVar`. -/
theorem evalSub_maxVar_ld (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) : ∀ t : NumTerm, (∀ y ≤ t.maxVar, (s₁
  y).evalLen ρ L = (s₂ y).evalLen ρ L) → evalSub s₁ ρ L t = evalSub s₂ ρ L t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var x, h => h x (Nat.le_refl x)
  | .add a b, h => congrArg₂ (· + ·)
      (evalSub_maxVar_ld s₁ s₂ ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_maxVar_ld s₁ s₂ ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .mul a b, h => congrArg₂ (· * ·)
      (evalSub_maxVar_ld s₁ s₂ ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_maxVar_ld s₁ s₂ ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

/-- Evaluating `.var x` under `evalSub` looks up `s x`. -/
@[simp] theorem evalSub_var_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (x : Nat) : evalSub s ρ L (.var x) = (s
  x).evalLen ρ L := rfl

/-- Evaluating `.zero` under `evalSub` is `0`. -/
@[simp] theorem evalSub_zero_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) : evalSub s ρ L .zero = 0 := rfl

/-- Evaluating `.one` under `evalSub` is `1`. -/
@[simp] theorem evalSub_one_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) : evalSub s ρ L .one = 1 := rfl

/-- Evaluating `.len X` under `evalSub` is `L X`. -/
@[simp] theorem evalSub_len_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (X : Nat) : evalSub s ρ L (.len X) = L X := rfl

/-- Evaluating `.add a b` under `evalSub` distributes over addition. -/
@[simp] theorem evalSub_add_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) : evalSub s ρ L (.add a b) =
  evalSub s ρ L a + evalSub s ρ L b := rfl

/-- Evaluating `.mul a b` under `evalSub` distributes over multiplication. -/
@[simp] theorem evalSub_mul_eq (s : Nat → NumTerm) (ρ L : Nat → Nat) (a b : NumTerm) : evalSub s ρ L (.mul a b) =
  evalSub s ρ L a * evalSub s ρ L b := rfl

/-- Evaluating `t` under two fresh single updates above `t.maxVar` returns `t.evalLen`. -/
theorem evalSub_upd2_fresh_id {t : NumTerm} (x₁ x₂ : Nat) (h1 : t.maxVar < x₁) (h2 : t.maxVar < x₂) (s₁ s₂ :
  NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv (updateEnv NumTerm.var x₁ s₁) x₂ s₂) ρ L t = t.evalLen ρ L :=
  evalSub_maxVar_ld _ NumTerm.var ρ L t fun y hy => by
    simp only [updateEnv_ne _ _ (show y ≠ x₂ by omega), updateEnv_ne _ _ (show y ≠ x₁ by omega)]

/-- Evaluating `t` under three fresh updates above `t.maxVar` returns `t.evalLen`. -/
theorem evalSub_upd3_fresh_id {t : NumTerm} (x₁ x₂ x₃ : Nat) (h1 : t.maxVar < x₁) (h2 : t.maxVar < x₂) (h3 :
  t.maxVar < x₃) (s₁ s₂ s₃ : NumTerm) (ρ L : Nat → Nat) : evalSub (updateEnv (updateEnv (updateEnv NumTerm.var x₁
  s₁) x₂ s₂) x₃ s₃) ρ L t =
      t.evalLen ρ L :=
  evalSub_maxVar_ld _ NumTerm.var ρ L t fun y hy => by
    simp only [updateEnv_ne _ _ (show y ≠ x₃ by omega), updateEnv_ne _ _ (show y ≠ x₂ by omega), updateEnv_ne _ _
      (show y ≠ x₁ by omega) ]

/-- Bounded existential elimination with an explicit lower bound `bound` on the fresh witness `z`. -/
def ldBExElimBnd {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form) (bound : Nat) (mkBody : Nat →
  SigmaB0Form) (hshape : ∀ z, bound < z → SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ
  (mkBody z)) (hbody : ∀ z, bound < z → V0ExtProof (.lt (.var z) b :: mkBody z :: Γ) Δ) :
    V0ExtProof (.bEx x b φ :: Γ) Δ := by
  let guardB := SigmaB0Form.eq (.var bound) (.var bound)
  refine v0Cut1 guardB (v0ATrue guardB rfl fun _ _ => rfl) (v0SwapL (.bEx x b φ) guardB (v0BExElim x b φ mkBody
      (fun z hz => by
        have hg1 := lt_of_bQuant_fresh hz
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg1
        exact hshape z (by omega))
      fun z hz => by
        have hg1 := lt_of_bQuant_fresh hz
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg1
        exact v0W (hbody z (by omega)) (fun ψ hψ => match hψ with
            | .head _ => .head _
            | .tail _ (.head _) => .tail _ (.head _)
            | .tail _ (.tail _ hG) => .tail _ (.tail _ (.tail _ hG)))
          (fun _ h => h)))

/-- Bounded universal introduction with an explicit lower bound `bound` on the fresh variable `z`. -/
def ldBAllIntroBnd {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form) (bound : Nat) (mkBody : Nat →
  SigmaB0Form) (hshape : ∀ z, bound < z → SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ
  (mkBody z)) (hbody : ∀ z, bound < z → V0ExtProof (.lt (.var z) b :: Γ) (mkBody z :: Δ)) :
    V0ExtProof Γ (.bAll x b φ :: Δ) := by
  let guardB := SigmaB0Form.eq (.var bound) (.var bound)
  refine v0Cut1 guardB (v0ATrue guardB rfl fun _ _ => rfl) (v0BAllIntro x b φ mkBody
      (fun z hz => by
        have hg1 := lt_of_bQuant_fresh hz
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg1
        exact hshape z (by omega))
      fun z hz => by
        have hg1 := lt_of_bQuant_fresh hz
        dsimp only [listMaxVar, guardB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg1
        exact v0W (hbody z (by omega)) (fun ψ hψ => match hψ with
            | .head _ => .head _
            | .tail _ hG => .tail _ (.tail _ hG))
          (fun _ h => h))

/-- Modus ponens for a biconditional `φ ↔ ψ` in `V0ExtProof` (left to right). -/
def ldIffMP {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) (hiff : V0ExtProof Γ (φ.iff ψ :: Δ)) (hφ : V0ExtProof Γ (φ
  :: Δ)) :
    V0ExtProof Γ (ψ :: Δ) :=
  .cut (φ.iff ψ) (v0SwapR _ _ (v0WeakR ψ hiff)) (.cut φ (v0SwapR _ _ (v0WeakR ψ (v0WeakL _ hφ))) (v0W (buildV0ExtTT
    (v0EnvOf [φ, ψ]) 2 [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0m) (by v0m) ))

/-- Modus ponens for a biconditional `φ ↔ ψ` in `V0ExtProof` (right to left). -/
def ldIffMPR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) (hiff : V0ExtProof Γ (φ.iff ψ :: Δ)) (hψ : V0ExtProof Γ (ψ
  :: Δ)) :
    V0ExtProof Γ (φ :: Δ) :=
  .cut (φ.iff ψ) (v0SwapR _ _ (v0WeakR φ hiff)) (.cut ψ (v0SwapR _ _ (v0WeakR φ (v0WeakL _ hψ))) (v0W (buildV0ExtTT
    (v0EnvOf [φ, ψ]) 2 [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl) (by v0m) (by v0m) ))

/-- Transfers string membership `U[t₁]` to `U[t₂]` from an arithmetic equality `t₁ = t₂` derived
in `V0ExtProof`. -/
def v0MemTransfer {Γ Δ : List SigmaB0Form} (U : Nat) (t₁ t₂ : NumTerm) (heq : V0ExtProof Γ (.eq t₁ t₂ :: Δ)) (hm :
  V0ExtProof Γ (.mem t₁ U :: Δ)) :
    V0ExtProof Γ (.mem t₂ U :: Δ) :=
  .cut (.eq t₁ t₂) (v0SwapR _ _ (v0WeakR (.mem t₂ U) heq)) (.cut (.mem t₁ U) (v0SwapR _ _ (v0WeakR (.mem t₂ U)
    (v0WeakL _ hm))) (v0W (.basicMemCong t₁ t₂ U) (by v0m) (by v0m)) )

/-- Instantiates the base clause of `connForm E R aTerm sTerm` at any `vTerm < aTerm`:
`R[vTerm] ↔ vTerm = 0`. -/
def ld_conn_base (E R : Nat) (aTerm sTerm vTerm : NumTerm) : V0ExtProof [connForm E R aTerm sTerm, .lt vTerm aTerm]
      [(SigmaB0Form.mem vTerm R).iff (.eq vTerm .zero)] := by
  let d := max aTerm.maxVar sTerm.maxVar + 1; let v := d + 1
  let goal := (SigmaB0Form.mem vTerm R).iff (.eq vTerm .zero)
  exact v0AndL _ _ (v0W (v0BAllUse v aTerm vTerm (Γ := [.lt vTerm aTerm]) (Δ := [goal]) ((SigmaB0Form.mem (.var v)
    R).iff (.eq (.var v) .zero)) goal
      (sameShape_iff ⟨rfl, fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]⟩
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen, updateEnv]) )
      (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m))
      (v0W (.ax goal) (by v0m) (by v0m))) (by v0m) (by v0m))

/-- Instantiates the step clause of `connForm E R aTerm sTerm` at any `dTerm < sTerm` and
`vTerm < aTerm`, using a caller-chosen fresh existential variable `uVar` strictly above
`aTerm`, `dTerm`, and `vTerm`. -/
def ld_conn_step (E R : Nat) (aTerm sTerm dTerm vTerm : NumTerm) (uVar : Nat) (hu : max aTerm.maxVar (max
  dTerm.maxVar vTerm.maxVar) < uVar) : V0ExtProof [connForm E R aTerm sTerm, .lt dTerm sTerm, .lt vTerm aTerm]
  [(SigmaB0Form.mem (.add (.mul (.add dTerm .one) aTerm) vTerm) R).iff (.or (.mem (.add (.mul dTerm aTerm) vTerm) R)
  (.bEx uVar aTerm (.and (.mem (.add (.mul dTerm aTerm) (.var uVar)) R)
              (.mem (.add (.mul (.var uVar) aTerm) vTerm) E))))] := by
  let d := max aTerm.maxVar sTerm.maxVar + 1; let v := d + 1; let u := v + 1
  let lhs0 := SigmaB0Form.mem (.add (.mul (.add (.var d) .one) aTerm) (.var v)) R
  let rhs0 := SigmaB0Form.or (.mem (.add (.mul (.var d) aTerm) (.var v)) R) (.bEx u aTerm (.and (.mem (.add (.mul
    (.var d) aTerm) (.var u)) R) (.mem (.add (.mul (.var u) aTerm) (.var v)) E)))
  let vFresh := max aTerm.maxVar (max dTerm.maxVar (max vTerm.maxVar uVar)) + 1
  let lhsD := SigmaB0Form.mem (.add (.mul (.add dTerm .one) aTerm) (.var vFresh)) R
  let rhsD := SigmaB0Form.or (.mem (.add (.mul dTerm aTerm) (.var vFresh)) R) (.bEx uVar aTerm (.and (.mem (.add
    (.mul dTerm aTerm) (.var uVar)) R) (.mem (.add (.mul (.var uVar) aTerm) (.var vFresh)) E)))
  let lhsDV := SigmaB0Form.mem (.add (.mul (.add dTerm .one) aTerm) vTerm) R
  let rhsDV := SigmaB0Form.or (.mem (.add (.mul dTerm aTerm) vTerm) R) (.bEx uVar aTerm (.and (.mem (.add (.mul
    dTerm aTerm) (.var uVar)) R) (.mem (.add (.mul (.var uVar) aTerm) vTerm) E)))
  have hshD : SameArithShapeEnv [] (updateEnv NumTerm.var d dTerm) NumTerm.var
      (.bAll v aTerm (lhs0.iff rhs0)) (.bAll vFresh aTerm (lhsD.iff rhsD)) := by
    refine ⟨fun ρ L _ => evalSub_upd1_fresh d (by dsimp only [d]; omega) dTerm ρ L, fun sv => ?_⟩
    have ha1 : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var d dTerm) v sv) ρ L aTerm =
        evalSub (updateEnv NumTerm.var vFresh sv) ρ L aTerm := fun ρ L => by
      rw [evalSub_upd2_fresh_id d v (by dsimp only [d]; omega) (by dsimp only [v, d]; omega), evalSub_upd1_fresh
        vFresh (by dsimp only [vFresh]; omega) ]
    have hd1 : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var d dTerm) v sv) ρ L (.var d) =
        evalSub (updateEnv NumTerm.var vFresh sv) ρ L dTerm := fun ρ L => by
      rw [evalSub_upd1_fresh vFresh (by dsimp only [vFresh]; omega)]; dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [v, d]; omega), updateEnv_same]
    refine sameShape_iff
      ⟨rfl, fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen] at ha1 hd1 ⊢
        rw [hd1 ρ L, ha1 ρ L, updateEnv_same, updateEnv_same]⟩
      ⟨⟨rfl, fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen] at ha1 hd1 ⊢
        rw [hd1 ρ L, ha1 ρ L, updateEnv_same, updateEnv_same]⟩,
       ⟨fun ρ L _ => ha1 ρ L, fun su => by
        have ha2 : ∀ ρ L, evalSub (updateEnv (updateEnv (updateEnv NumTerm.var d dTerm) v sv) u su)
            ρ L aTerm = evalSub (updateEnv (updateEnv NumTerm.var vFresh sv) uVar su) ρ L aTerm :=
          fun ρ L => by
            rw [evalSub_upd3_fresh_id d v u (by dsimp only [d]; omega) (by dsimp only [v, d]; omega)
              (by dsimp only [u, v, d]; omega) , evalSub_upd2_fresh_id vFresh uVar (by dsimp only [vFresh]; omega)
              (by omega) ]
        have hd2 : ∀ ρ L, evalSub (updateEnv (updateEnv (updateEnv NumTerm.var d dTerm) v sv) u su)
            ρ L (.var d) = evalSub (updateEnv (updateEnv NumTerm.var vFresh sv) uVar su) ρ L dTerm :=
          fun ρ L => by
            rw [evalSub_upd2_fresh_id vFresh uVar (by dsimp only [vFresh]; omega) (by omega)]
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [u, v, d]; omega), updateEnv_ne _ _ (by dsimp only [v, d]; omega) ,
              updateEnv_same]
        have hv2 : ∀ ρ L, evalSub (updateEnv (updateEnv (updateEnv NumTerm.var d dTerm) v sv) u su)
            ρ L (.var v) = evalSub (updateEnv (updateEnv NumTerm.var vFresh sv) uVar su) ρ L (.var vFresh) :=
          fun ρ L => by
            dsimp only [evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [u, v, d]; omega), updateEnv_same, updateEnv_ne _ _
              (by dsimp only [vFresh]; omega) , updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen] at ha2 hd2 ⊢
            rw [hd2 ρ L, ha2 ρ L, updateEnv_same, updateEnv_same]⟩,
          ⟨rfl, fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen] at ha2 hv2 ⊢
            rw [ha2 ρ L, hv2 ρ L, updateEnv_same, updateEnv_same]⟩⟩⟩⟩
  have hshV : SameArithShapeEnv [] (updateEnv NumTerm.var vFresh vTerm) NumTerm.var
      (lhsD.iff rhsD) (lhsDV.iff rhsDV) := by
    have ha1 : ∀ ρ L, evalSub (updateEnv NumTerm.var vFresh vTerm) ρ L aTerm = aTerm.evalLen ρ L :=
      fun ρ L => evalSub_upd1_fresh vFresh (by dsimp only [vFresh]; omega) vTerm ρ L
    have hd1 : ∀ ρ L, evalSub (updateEnv NumTerm.var vFresh vTerm) ρ L dTerm = dTerm.evalLen ρ L :=
      fun ρ L => evalSub_upd1_fresh vFresh (by dsimp only [vFresh]; omega) vTerm ρ L
    refine sameShape_iff
      ⟨rfl, fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen] at ha1 hd1 ⊢
        rw [hd1 ρ L, ha1 ρ L, updateEnv_same]⟩
      ⟨⟨rfl, fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen] at ha1 hd1 ⊢
        rw [hd1 ρ L, ha1 ρ L, updateEnv_same]⟩,
       ⟨fun ρ L _ => ha1 ρ L, fun su => by
        have ha2 : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var vFresh vTerm) uVar su) ρ L aTerm =
            evalSub (updateEnv NumTerm.var uVar su) ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id vFresh uVar (by dsimp only [vFresh]; omega) (by omega), evalSub_upd1_fresh uVar
            (by omega) ]
        have hd2 : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var vFresh vTerm) uVar su) ρ L dTerm =
            evalSub (updateEnv NumTerm.var uVar su) ρ L dTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id vFresh uVar (by dsimp only [vFresh]; omega) (by omega), evalSub_upd1_fresh uVar
            (by omega) ]
        have hv2 : ∀ ρ L, evalSub (updateEnv (updateEnv NumTerm.var vFresh vTerm) uVar su) ρ L (.var vFresh) =
            evalSub (updateEnv NumTerm.var uVar su) ρ L vTerm := fun ρ L => by
          rw [evalSub_upd1_fresh uVar (by omega)]; dsimp only [evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [vFresh]; omega), updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen] at ha2 hd2 ⊢
            rw [hd2 ρ L, ha2 ρ L, updateEnv_same, updateEnv_same]⟩,
          ⟨rfl, fun ρ L _ => by
            dsimp only [evalSub, NumTerm.evalLen] at ha2 hv2 ⊢
            rw [ha2 ρ L, hv2 ρ L, updateEnv_same, updateEnv_same]⟩⟩⟩⟩
  exact v0AndL _ _ (v0W (v0BAllUse d sTerm dTerm (Γ := [.lt dTerm sTerm, .lt vTerm aTerm]) (Δ := [lhsDV.iff rhsDV])
    (.bAll v aTerm (lhs0.iff rhs0)) (.bAll vFresh aTerm (lhsD.iff rhsD)) hshD
    (v0W (.ax (.lt dTerm sTerm)) (by v0m) (by v0m)) (v0BAllUse vFresh aTerm vTerm (Γ := [.lt dTerm sTerm, .lt vTerm
    aTerm]) (Δ := [lhsDV.iff rhsDV]) (lhsD.iff rhsD) (lhsDV.iff rhsDV) hshV
    (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m)) (v0W (.ax (lhsDV.iff rhsDV)) (by v0m) (by v0m)) )) (by v0m)
    (by v0m) )

/-! ## Section 2: General Layered-DAG Recursion in `VNL` -/

/-- Specification of a `Σ^B_0`-definable layered DAG with `layersTerm + 1` layers of uniform
width `widthTerm > 0` and term-parameterized transition relation `step l p q` from layer `l` to
layer `l + 1`. -/
structure LayeredDagSpec where
  -- Number of transition layers `L` (total layers `L + 1`, indexed `0 ≤ l ≤ L`).
  layersTerm : NumTerm
  -- Uniform layer width `W` (indices `0 ≤ p < W`, requiring `0 < W`).
  widthTerm : NumTerm
  -- Upper bound on all free numeric variables occurring in `layersTerm`, `widthTerm`, and `step`.
  baseVar : Nat
  -- `layersTerm` mentions only variables `≤ baseVar`.
  layers_le : layersTerm.maxVar ≤ baseVar
  -- `widthTerm` mentions only variables `≤ baseVar`.
  width_le : widthTerm.maxVar ≤ baseVar
  -- Pure `Σ^B_0` transition predicate `Step(l, p, q)` from `(l, p)` to `(l + 1, q)`.
  step : NumTerm → NumTerm → NumTerm → SigmaB0Form
  -- Structural shape invariance of `step` under conditional arithmetic equivalence.
  step_shape : ∀ (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (l₁ l₂ p₁ p₂ q₁ q₂ : NumTerm), (∀ y ≤ baseVar, ∀ ρ
    L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) → (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L
    l₁ = evalSub s₂ ρ L l₂) → (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂) → (∀ ρ L,
    satArithList C ρ L → evalSub s₁ ρ L q₁ = evalSub s₂ ρ L q₂) → SameArithShapeEnv C s₁ s₂ (step l₁ p₁ q₁) (step l₂
    p₂ q₂)
  -- Upper bound on all string variables occurring in `layersTerm`, `widthTerm`, and `step`.
  maxStrVar : Nat
  -- `layersTerm` mentions only string variables `≤ maxStrVar`.
  layers_str_le : numTermMaxStrVar layersTerm ≤ maxStrVar
  -- `widthTerm` mentions only string variables `≤ maxStrVar`.
  width_str_le : numTermMaxStrVar widthTerm ≤ maxStrVar
  -- `step l p q` mentions only string variables `≤ maxStrVar` on string-free terms `l, p, q`.
  step_str_le : ∀ l p q : NumTerm, numTermMaxStrVar l = 0 → numTermMaxStrVar p = 0 → numTermMaxStrVar q = 0 →
    sigmaB0MaxStrVar (step l p q) ≤ maxStrVar

/-- Canonical bound layer variable `baseVar + 1` of a `LayeredDagSpec`. -/
abbrev LayeredDagSpec.lVar (spec : LayeredDagSpec) : Nat := spec.baseVar + 1

/-- Canonical bound source-offset variable `baseVar + 2` of a `LayeredDagSpec`. -/
abbrev LayeredDagSpec.pVar (spec : LayeredDagSpec) : Nat := spec.baseVar + 2

/-- Canonical bound target-offset variable `baseVar + 3` of a `LayeredDagSpec`. -/
abbrev LayeredDagSpec.qVar (spec : LayeredDagSpec) : Nat := spec.baseVar + 3

/-- Total vertex count `(L + 1) * W` of a layered DAG specification. -/
def LayeredDagSpec.lenTerm (spec : LayeredDagSpec) : NumTerm :=
  .mul (.add spec.layersTerm .one) spec.widthTerm

/-- Flat vertex index `l * W + p` inside a layered DAG table of width `W = spec.widthTerm`. -/
def LayeredDagSpec.nodeIdx (spec : LayeredDagSpec) (lTerm pTerm : NumTerm) : NumTerm :=
  .add (.mul lTerm spec.widthTerm) pTerm

/-- Pure `Σ^B_0` layered-DAG recursion table specification `layeredDagForm spec T`:
`T` has `(L + 1)` rows of width `W` satisfying `T(0, q) ↔ q = 0` and
`T(l + 1, q) ↔ ∃ p < W, T(l, p) ∧ Step(l, p, q)`. -/
def layeredDagForm (spec : LayeredDagSpec) (T : Nat) : SigmaB0Form :=
  .and (.bAll spec.qVar spec.widthTerm (.iff (.mem (.var spec.qVar) T) (.eq (.var spec.qVar) .zero))) (.bAll
    spec.lVar spec.layersTerm (.bAll spec.qVar spec.widthTerm (.iff (.mem (spec.nodeIdx (.add (.var spec.lVar) .one)
    (.var spec.qVar)) T) (.bEx spec.pVar spec.widthTerm (.and (.mem (spec.nodeIdx (.var spec.lVar) (.var spec.pVar))
    T) (spec.step (.var spec.lVar) (.var spec.pVar) (.var spec.qVar)))))))

/-- Renaming string `T` to `T'` inside `layeredDagForm spec T` yields `layeredDagForm spec T'`
whenever `spec.maxStrVar < T`. -/
theorem sigmaB0RenameStr_layeredDagForm (spec : LayeredDagSpec) (T T' : Nat) (hT : spec.maxStrVar < T) :
    sigmaB0RenameStr T T' (layeredDagForm spec T) = layeredDagForm spec T' := by
  have hL := numTermRenameStr_unused T T' spec.layersTerm (numTerm_hasStrVar_of_gt spec.layersTerm
    (Nat.lt_of_le_of_lt spec.layers_str_le hT))
  have hW := numTermRenameStr_unused T T' spec.widthTerm (numTerm_hasStrVar_of_gt spec.widthTerm (Nat.lt_of_le_of_lt
    spec.width_str_le hT))
  have hS := sigmaB0RenameStr_unused T T' (spec.step (.var spec.lVar) (.var spec.pVar) (.var spec.qVar))
    (sigmaB0_hasStrVar_of_gt _ (Nat.lt_of_le_of_lt (spec.step_str_le _ _ _ rfl rfl rfl) hT))
  dsimp only [layeredDagForm, LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr,
    numTermRenameStr]
  simp [hL, hW, hS]

/-- Edge-matrix comprehension formula for `spec` on `V = (L + 1) * W` vertices. -/
def layeredDagEdgePsi (spec : LayeredDagSpec) (idxVar : Nat) : SigmaB0Form :=
  let V := spec.lenTerm
  .bEx spec.lVar spec.layersTerm (.bEx spec.pVar spec.widthTerm (.bEx spec.qVar spec.widthTerm (.and (.eq (.var
    idxVar) (.add (.mul (spec.nodeIdx (.var spec.lVar) (.var spec.pVar)) V) (spec.nodeIdx (.add (.var spec.lVar)
    .one) (.var spec.qVar)))) (spec.step (.var spec.lVar) (.var spec.pVar) (.var spec.qVar)))))

private def ldagCompE (spec : LayeredDagSpec) (E idxVar : Nat) : SigmaB0Form :=
  .bAll idxVar (.mul spec.lenTerm spec.lenTerm) (.iff (.mem (.var idxVar) E) (layeredDagEdgePsi spec idxVar))

private def ldagEdgeUnpacked (spec : LayeredDagSpec) (uTerm vTerm : NumTerm) : SigmaB0Form :=
  let V := spec.lenTerm; let lv := max spec.baseVar (max uTerm.maxVar vTerm.maxVar) + 1; let pv := lv + 1
  let qv := pv + 1
  .bEx lv spec.layersTerm (.bEx pv spec.widthTerm (.bEx qv spec.widthTerm (.and (.eq (.add (.mul uTerm V) vTerm)
    (.add (.mul (spec.nodeIdx (.var lv) (.var pv)) V) (spec.nodeIdx (.add (.var lv) .one) (.var qv)))) (spec.step
    (.var lv) (.var pv) (.var qv)))))

private def v0_ldag_edge_unpack (spec : LayeredDagSpec) (E idxVar : Nat) (hidx : spec.baseVar + 3 < idxVar) (uTerm
  vTerm : NumTerm) : V0ExtProof [ldagCompE spec E idxVar, .lt uTerm spec.lenTerm, .lt vTerm spec.lenTerm]
  [(SigmaB0Form.mem (.add (.mul uTerm spec.lenTerm) vTerm) E).iff
        (ldagEdgeUnpacked spec uTerm vTerm)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le; let tgt := NumTerm.add (.mul uTerm spec.lenTerm) vTerm
  let lv := max spec.baseVar (max uTerm.maxVar vTerm.maxVar) + 1; let pv := lv + 1; let qv := pv + 1
  let goal := (SigmaB0Form.mem tgt E).iff (ldagEdgeUnpacked spec uTerm vTerm)
  have hlt : V0ExtProof [.lt uTerm spec.lenTerm, .lt vTerm spec.lenTerm]
      [.lt tgt (.mul spec.lenTerm spec.lenTerm)] :=
    v0A2 (.lt uTerm spec.lenTerm) (.lt vTerm spec.lenTerm) (.lt tgt (.mul spec.lenTerm spec.lenTerm))
      rfl rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, tgt, NumTerm.evalLen] at h1 h2 ⊢
      have hm := Nat.mul_le_mul_right (spec.lenTerm.evalLen ρ L)
        (show uTerm.evalLen ρ L + 1 ≤ spec.lenTerm.evalLen ρ L by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hsh : SameArithShapeEnv [] (updateEnv NumTerm.var idxVar tgt) NumTerm.var
      ((SigmaB0Form.mem (.var idxVar) E).iff (layeredDagEdgePsi spec idxVar)) goal := by
    refine sameShape_iff
      ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩ ?_
    refine ⟨fun ρ L _ => evalSub_upd1_fresh idxVar (by omega) tgt ρ L, fun sl => ?_⟩
    refine ⟨fun ρ L _ => by
      rw [evalSub_upd2_fresh_id idxVar spec.lVar (by omega) (by dsimp only [LayeredDagSpec.lVar]; omega) ,
        evalSub_upd1_fresh lv (by dsimp only [lv]; omega) ], fun sp => ?_⟩
    refine ⟨fun ρ L _ => by
      rw [evalSub_upd3_fresh_id idxVar spec.lVar spec.pVar (by omega) (by dsimp only [LayeredDagSpec.lVar]; omega)
        (by dsimp only [LayeredDagSpec.pVar]; omega) , evalSub_upd2_fresh_id lv pv (by dsimp only [lv]; omega)
        (by dsimp only [pv, lv]; omega) ], fun sq => ?_⟩
    set s1 := updateEnv (updateEnv (updateEnv (updateEnv NumTerm.var idxVar tgt) spec.lVar sl) spec.pVar sp)
      spec.qVar sq
    set s2 := updateEnv (updateEnv (updateEnv NumTerm.var lv sl) pv sp) qv sq
    have hBase : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
        (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
      dsimp only [s1, s2, LayeredDagSpec.lVar, LayeredDagSpec.pVar, LayeredDagSpec.qVar]
      simp only [updateEnv_ne _ _ (show y ≠ spec.baseVar + 3 by omega), updateEnv_ne _ _
        (show y ≠ spec.baseVar + 2 by omega) , updateEnv_ne _ _ (show y ≠ spec.baseVar + 1 by omega) , updateEnv_ne
        _ _ (show y ≠ idxVar by omega) , updateEnv_ne _ _ (show y ≠ qv by dsimp only [qv, pv, lv]; omega) ,
        updateEnv_ne _ _ (show y ≠ pv by dsimp only [pv, lv]; omega) , updateEnv_ne _ _
        (show y ≠ lv by dsimp only [lv]; omega) ]
    have hlEq : ∀ ρ L, satArithList [] ρ L →
        evalSub s1 ρ L (.var spec.lVar) = evalSub s2 ρ L (.var lv) := fun ρ L _ => by
      dsimp only [s1, s2, evalSub, NumTerm.evalLen, LayeredDagSpec.lVar, LayeredDagSpec.pVar, LayeredDagSpec.qVar]
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _
        (by dsimp only [qv, pv, lv]; omega) , updateEnv_ne _ _ (by dsimp only [pv, lv]; omega) , updateEnv_same]
    have hpEq : ∀ ρ L, satArithList [] ρ L →
        evalSub s1 ρ L (.var spec.pVar) = evalSub s2 ρ L (.var pv) := fun ρ L _ => by
      dsimp only [s1, s2, evalSub, NumTerm.evalLen, LayeredDagSpec.pVar, LayeredDagSpec.qVar]
      rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by dsimp only [qv, pv, lv]; omega) ,
        updateEnv_same]
    have hqEq : ∀ ρ L, satArithList [] ρ L →
        evalSub s1 ρ L (.var spec.qVar) = evalSub s2 ρ L (.var qv) := fun ρ L _ => by
      dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 s2 _ _ _ _ _ _ hBase hlEq hpEq hqEq⟩
    have hi1 : evalSub s1 ρ L (.var idxVar) = tgt.evalLen ρ L := by
      dsimp only [s1, evalSub, NumTerm.evalLen, LayeredDagSpec.lVar, LayeredDagSpec.pVar, LayeredDagSpec.qVar]
      rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega) , updateEnv_same]
    have ht2 : evalSub s2 ρ L tgt = tgt.evalLen ρ L :=
      evalSub_upd3_fresh_id lv pv qv (by dsimp only [tgt, LayeredDagSpec.lenTerm, NumTerm.maxVar, lv]; omega)
        (by dsimp only [tgt, LayeredDagSpec.lenTerm, NumTerm.maxVar, pv, lv]; omega)
        (by dsimp only [tgt, LayeredDagSpec.lenTerm, NumTerm.maxVar, qv, pv, lv]; omega) sl sp sq ρ L
    have hV : evalSub s1 ρ L spec.lenTerm = evalSub s2 ρ L spec.lenTerm :=
      evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hBase y
        (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
    have hW : evalSub s1 ρ L spec.widthTerm = evalSub s2 ρ L spec.widthTerm :=
      evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
    have hle := hlEq ρ L hC; have hpe := hpEq ρ L hC; have hqe := hqEq ρ L hC
    dsimp only [tgt, LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hi1 ht2 hV hW hle hpe hqe ⊢
    rw [hi1, ht2, hV, hW, hle, hpe, hqe]
  exact v0BAllUse idxVar (.mul spec.lenTerm spec.lenTerm) tgt ((SigmaB0Form.mem (.var idxVar) E).iff
    (layeredDagEdgePsi spec idxVar)) goal hsh (v0W hlt (by v0m) (by v0m)) (v0W (.ax goal) (by v0m) (by v0m))

private def v0_ldag_elim_edge (spec : LayeredDagSpec) {Γ Δ : List SigmaB0Form} (uTerm vTerm : NumTerm) (bound : Nat)
  (hbody : ∀ l p q : Nat, bound < l → l < p → p < q → V0ExtProof (.lt (.var l) spec.layersTerm :: .lt (.var p)
  spec.widthTerm :: .lt (.var q) spec.widthTerm :: .eq (.add (.mul uTerm spec.lenTerm) vTerm) (.add (.mul
  (spec.nodeIdx (.var l) (.var p)) spec.lenTerm) (spec.nodeIdx (.add (.var l) .one) (.var q))) :: spec.step (.var l)
  (.var p) (.var q) :: Γ) Δ) :
    V0ExtProof (ldagEdgeUnpacked spec uTerm vTerm :: Γ) Δ := by
  have hLl := spec.layers_le; have hWl := spec.width_le
  let lv := max spec.baseVar (max uTerm.maxVar vTerm.maxVar) + 1; let pv := lv + 1; let qv := pv + 1
  let bnd := max bound qv
  refine ldBExElimBnd lv spec.layersTerm _ bnd (fun l => .bEx pv spec.widthTerm (.bEx qv spec.widthTerm (.and (.eq
    (.add (.mul uTerm spec.lenTerm) vTerm) (.add (.mul (spec.nodeIdx (.var l) (.var pv)) spec.lenTerm) (spec.nodeIdx
    (.add (.var l) .one) (.var qv)))) (spec.step (.var l) (.var pv) (.var qv)))))
    (fun l hl => by
      refine ⟨fun ρ L _ => evalSub_upd1_fresh lv (by dsimp only [lv]; omega) (.var l) ρ L, fun sp => ?_⟩
      refine ⟨fun ρ L _ => by
        rw [evalSub_upd2_fresh_id lv pv (by dsimp only [lv]; omega) (by dsimp only [pv, lv]; omega),
          evalSub_upd1_fresh pv (by dsimp only [pv, lv]; omega) ], fun sq => ?_⟩
      set s1 := updateEnv (updateEnv (updateEnv NumTerm.var lv (.var l)) pv sp) qv sq
      set s2 := updateEnv (updateEnv NumTerm.var pv sp) qv sq
      have hBase : ∀ y ≤ max spec.baseVar (max uTerm.maxVar vTerm.maxVar), ∀ ρ L, satArithList [] ρ L →
          (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
        dsimp only [s1, s2]
        simp only [updateEnv_ne _ _ (show y ≠ qv by dsimp only [qv, pv, lv]; omega), updateEnv_ne _ _
          (show y ≠ pv by dsimp only [pv, lv]; omega) , updateEnv_ne _ _ (show y ≠ lv by dsimp only [lv]; omega) ]
      have hl1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var lv) = evalSub s2 ρ L (.var l) :=
        fun ρ L _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [qv, pv, lv]; omega), updateEnv_ne _ _ (by dsimp only [pv, lv]; omega)
            , updateEnv_same, updateEnv_ne _ _ (by dsimp only [bnd, qv, pv, lv] at hl ⊢; omega) , updateEnv_ne _ _
            (by dsimp only [bnd, qv, pv, lv] at hl ⊢; omega) ]
      have hp1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var pv) = evalSub s2 ρ L (.var pv) :=
        fun ρ L _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [qv, pv]; omega), updateEnv_same, updateEnv_ne _ _
            (by dsimp only [qv, pv]; omega) , updateEnv_same]
      have hq1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub s2 ρ L (.var qv) :=
        fun ρ L _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
      refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 s2 _ _ _ _ _ _ (fun y hy => hBase y (by omega)) hl1 hp1 hq1⟩
      have hu := evalSub_maxVar_ld s1 s2 ρ L uTerm fun y hy => hBase y (by omega) ρ L hC
      have hv := evalSub_maxVar_ld s1 s2 ρ L vTerm fun y hy => hBase y (by omega) ρ L hC
      have hV := evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hBase y
        (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
      have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
      have hle := hl1 ρ L hC; have hpe := hp1 ρ L hC; have hqe := hq1 ρ L hC
      dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hu hv hV hW hle hpe hqe ⊢
      rw [hu, hv, hV, hW, hle, hpe, hqe])
    fun l hl => v0SwapL _ _ (ldBExElimBnd pv spec.widthTerm _ l (fun p => .bEx qv spec.widthTerm (.and (.eq (.add
      (.mul uTerm spec.lenTerm) vTerm) (.add (.mul (spec.nodeIdx (.var l) (.var p)) spec.lenTerm) (spec.nodeIdx
      (.add (.var l) .one) (.var qv)))) (spec.step (.var l) (.var p) (.var qv))))
      (fun p hp => by
        refine ⟨fun ρ L _ => evalSub_upd1_fresh pv (by dsimp only [pv, lv]; omega) (.var p) ρ L, fun sq => ?_⟩
        set s1 := updateEnv (updateEnv NumTerm.var pv (.var p)) qv sq; set s2 := updateEnv NumTerm.var qv sq
        have hBase : ∀ y ≤ max spec.baseVar (max uTerm.maxVar vTerm.maxVar), ∀ ρ L, satArithList [] ρ L →
            (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
          dsimp only [s1, s2]
          simp only [updateEnv_ne _ _ (show y ≠ qv by dsimp only [qv, pv, lv]; omega), updateEnv_ne _ _
            (show y ≠ pv by dsimp only [pv, lv]; omega) ]
        have hl1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var l) = evalSub s2 ρ L (.var l) :=
          fun ρ L _ => by
            dsimp only [s1, s2, evalSub, NumTerm.evalLen]
            simp only [updateEnv_ne _ _ (show l ≠ qv by dsimp only [bnd, qv, pv, lv] at hl ⊢; omega), updateEnv_ne _
              _ (show l ≠ pv by dsimp only [bnd, qv, pv, lv] at hl ⊢; omega) ]
        have hp1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var pv) = evalSub s2 ρ L (.var p) :=
          fun ρ L _ => by
            dsimp only [s1, s2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [qv, pv]; omega), updateEnv_same, updateEnv_ne _ _
              (by dsimp only [bnd, qv, pv, lv] at hl hp ⊢; omega) ]
        have hq1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub s2 ρ L (.var qv) :=
          fun ρ L _ => by
            dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 s2 _ _ _ _ _ _ (fun y hy => hBase y (by omega)) hl1 hp1 hq1⟩
        have hu := evalSub_maxVar_ld s1 s2 ρ L uTerm fun y hy => hBase y (by omega) ρ L hC
        have hv := evalSub_maxVar_ld s1 s2 ρ L vTerm fun y hy => hBase y (by omega) ρ L hC
        have hV := evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hBase y
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
        have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
        have hle := hl1 ρ L hC; have hpe := hp1 ρ L hC; have hqe := hq1 ρ L hC
        dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hu hv hV hW hle hpe hqe ⊢
        rw [hu, hv, hV, hW, hle, hpe, hqe])
      fun p hp => v0SwapL _ _ (ldBExElimBnd qv spec.widthTerm _ p (fun q => .and (.eq (.add (.mul uTerm
        spec.lenTerm) vTerm) (.add (.mul (spec.nodeIdx (.var l) (.var p)) spec.lenTerm) (spec.nodeIdx (.add (.var l)
        .one) (.var q)))) (spec.step (.var l) (.var p) (.var q)))
        (fun q hq => by
          set s1 := updateEnv NumTerm.var qv (.var q)
          have hBase : ∀ y ≤ max spec.baseVar (max uTerm.maxVar vTerm.maxVar), ∀ ρ L, satArithList [] ρ L →
              (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
            dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp only [qv, pv, lv]; omega)]
          have hl1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var l) = ρ l := fun ρ L _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [bnd, qv, pv, lv] at hl ⊢; omega)]; rfl
          have hp1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var p) = ρ p := fun ρ L _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp only [bnd, qv, pv, lv] at hl hp ⊢; omega)]; rfl
          have hq1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = ρ q := fun ρ L _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ (fun y hy => hBase y (by omega))
            hl1 hp1 hq1⟩
          have hu := evalSub_maxVar_ld s1 NumTerm.var ρ L uTerm fun y hy => hBase y (by omega) ρ L hC
          have hv := evalSub_maxVar_ld s1 NumTerm.var ρ L vTerm fun y hy => hBase y (by omega) ρ L hC
          have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hBase y
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
          have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
          have hle := hl1 ρ L hC; have hpe := hp1 ρ L hC; have hqe := hq1 ρ L hC
          dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hu hv hV hW hle hpe hqe ⊢
          rw [hu, hv, hV, hW, hle, hpe, hqe])
        fun q hq => v0SwapL _ _ (v0AndL _ _ (ldWL (hbody l p q (by dsimp only [bnd] at hl; omega) hp hq)
          (fun ψ hψ => by
            rcases List.mem_cons.mp hψ with rfl | h1
            · exact v0InTail (v0InTail (v0InTail (v0InTail v0InHead)))
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact v0InTail (v0InTail (v0InTail v0InHead))
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact v0InTail (v0InTail v0InHead)
                · rcases List.mem_cons.mp h3 with rfl | h4
                  · exact v0InHead
                  · rcases List.mem_cons.mp h4 with rfl | h5
                    · exact v0InTail v0InHead
                    · exact v0InTail (v0InTail (v0InTail (v0InTail (v0InTail h5)))))))))

private def v0_ldag_intro_edge (spec : LayeredDagSpec) {Γ Δ : List SigmaB0Form} (uTerm vTerm lTerm pTerm qTerm :
  NumTerm) (hlFresh : lTerm.maxVar ≤ max spec.baseVar (max uTerm.maxVar vTerm.maxVar)) (hpFresh : pTerm.maxVar ≤ max
  spec.baseVar (max uTerm.maxVar vTerm.maxVar)) (_hqFresh : qTerm.maxVar ≤ max spec.baseVar (max uTerm.maxVar
  vTerm.maxVar)) (hlLt : V0ExtProof Γ (.lt lTerm spec.layersTerm :: Δ)) (hpLt : V0ExtProof Γ (.lt pTerm
  spec.widthTerm :: Δ)) (hqLt : V0ExtProof Γ (.lt qTerm spec.widthTerm :: Δ)) (heq : V0ExtProof Γ (.eq (.add (.mul
  uTerm spec.lenTerm) vTerm) (.add (.mul (spec.nodeIdx lTerm pTerm) spec.lenTerm) (spec.nodeIdx (.add lTerm .one)
  qTerm)) :: Δ)) (hstep : V0ExtProof Γ (spec.step lTerm pTerm qTerm :: Δ)) :
    V0ExtProof Γ (ldagEdgeUnpacked spec uTerm vTerm :: Δ) := by
  have hLl := spec.layers_le; have hWl := spec.width_le
  let lv := max spec.baseVar (max uTerm.maxVar vTerm.maxVar) + 1; let pv := lv + 1; let qv := pv + 1
  refine v0BExWit lv spec.layersTerm lTerm _ (.bEx pv spec.widthTerm (.bEx qv spec.widthTerm (.and (.eq (.add (.mul
    uTerm spec.lenTerm) vTerm) (.add (.mul (spec.nodeIdx lTerm (.var pv)) spec.lenTerm) (spec.nodeIdx (.add lTerm
    .one) (.var qv)))) (spec.step lTerm (.var pv) (.var qv)))))
    (by
      refine ⟨fun ρ L _ => evalSub_upd1_fresh lv (by dsimp only [lv]; omega) lTerm ρ L, fun sp => ?_⟩
      refine ⟨fun ρ L _ => by
        rw [evalSub_upd2_fresh_id lv pv (by dsimp only [lv]; omega) (by dsimp only [pv, lv]; omega),
          evalSub_upd1_fresh pv (by dsimp only [pv, lv]; omega) ], fun sq => ?_⟩
      set s1 := updateEnv (updateEnv (updateEnv NumTerm.var lv lTerm) pv sp) qv sq
      set s2 := updateEnv (updateEnv NumTerm.var pv sp) qv sq
      have hBase : ∀ y ≤ max spec.baseVar (max uTerm.maxVar vTerm.maxVar), ∀ ρ L, satArithList [] ρ L →
          (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
        dsimp only [s1, s2]
        simp only [updateEnv_ne _ _ (show y ≠ qv by dsimp only [qv, pv, lv]; omega), updateEnv_ne _ _
          (show y ≠ pv by dsimp only [pv, lv]; omega) , updateEnv_ne _ _ (show y ≠ lv by dsimp only [lv]; omega) ]
      have hl1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var lv) = evalSub s2 ρ L lTerm :=
        fun ρ L _ => by
          rw [evalSub_upd2_fresh_id pv qv (by dsimp only [pv, lv]; omega) (by dsimp only [qv, pv, lv]; omega) ]
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [qv, pv, lv]; omega), updateEnv_ne _ _ (by dsimp only [pv, lv]; omega)
            , updateEnv_same]
      have hp1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var pv) = evalSub s2 ρ L (.var pv) :=
        fun ρ L _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [qv, pv]; omega), updateEnv_same, updateEnv_ne _ _
            (by dsimp only [qv, pv]; omega) , updateEnv_same]
      have hq1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub s2 ρ L (.var qv) :=
        fun ρ L _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
      refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 s2 _ _ _ _ _ _ (fun y hy => hBase y (by omega)) hl1 hp1 hq1⟩
      have hu := evalSub_maxVar_ld s1 s2 ρ L uTerm fun y hy => hBase y (by omega) ρ L hC
      have hv := evalSub_maxVar_ld s1 s2 ρ L vTerm fun y hy => hBase y (by omega) ρ L hC
      have hV := evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hBase y
        (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
      have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
      have hle := hl1 ρ L hC; have hpe := hp1 ρ L hC; have hqe := hq1 ρ L hC
      dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hu hv hV hW hle hpe hqe ⊢
      rw [hu, hv, hV, hW, hle, hpe, hqe]) hlLt ?_
  refine v0BExWit pv spec.widthTerm pTerm _ (.bEx qv spec.widthTerm (.and (.eq (.add (.mul uTerm spec.lenTerm)
    vTerm) (.add (.mul (spec.nodeIdx lTerm pTerm) spec.lenTerm) (spec.nodeIdx (.add lTerm .one) (.var qv))))
    (spec.step lTerm pTerm (.var qv))))
    (by
      refine ⟨fun ρ L _ => evalSub_upd1_fresh pv (by dsimp only [pv, lv]; omega) pTerm ρ L, fun sq => ?_⟩
      set s1 := updateEnv (updateEnv NumTerm.var pv pTerm) qv sq; set s2 := updateEnv NumTerm.var qv sq
      have hBase : ∀ y ≤ max spec.baseVar (max uTerm.maxVar vTerm.maxVar), ∀ ρ L, satArithList [] ρ L →
          (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
        dsimp only [s1, s2]
        simp only [updateEnv_ne _ _ (show y ≠ qv by dsimp only [qv, pv, lv]; omega), updateEnv_ne _ _
          (show y ≠ pv by dsimp only [pv, lv]; omega) ]
      have hl1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L lTerm = evalSub s2 ρ L lTerm :=
        fun ρ L hC => evalSub_maxVar_ld s1 s2 ρ L lTerm fun y hy => hBase y (by omega) ρ L hC
      have hp1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var pv) = evalSub s2 ρ L pTerm :=
        fun ρ L _ => by
          rw [evalSub_upd1_fresh qv (by dsimp only [qv, pv, lv]; omega)]; dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [qv, pv]; omega), updateEnv_same]
      have hq1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub s2 ρ L (.var qv) :=
        fun ρ L _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
      refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 s2 _ _ _ _ _ _ (fun y hy => hBase y (by omega)) hl1 hp1 hq1⟩
      have hu := evalSub_maxVar_ld s1 s2 ρ L uTerm fun y hy => hBase y (by omega) ρ L hC
      have hv := evalSub_maxVar_ld s1 s2 ρ L vTerm fun y hy => hBase y (by omega) ρ L hC
      have hV := evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hBase y
        (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
      have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
      have hle := hl1 ρ L hC; have hpe := hp1 ρ L hC; have hqe := hq1 ρ L hC
      dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hu hv hV hW hle hpe hqe ⊢
      rw [hu, hv, hV, hW, hle, hpe, hqe]) hpLt ?_
  refine v0BExWit qv spec.widthTerm qTerm _ (.and (.eq (.add (.mul uTerm spec.lenTerm) vTerm) (.add (.mul
    (spec.nodeIdx lTerm pTerm) spec.lenTerm) (spec.nodeIdx (.add lTerm .one) qTerm))) (spec.step lTerm pTerm qTerm))
    (by
      set s1 := updateEnv NumTerm.var qv qTerm
      have hBase : ∀ y ≤ max spec.baseVar (max uTerm.maxVar vTerm.maxVar), ∀ ρ L, satArithList [] ρ L →
          (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
        dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp only [qv, pv, lv]; omega)]
      have hl1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L lTerm = lTerm.evalLen ρ L :=
        fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC
      have hp1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L pTerm = pTerm.evalLen ρ L :=
        fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L pTerm fun y hy => hBase y (by omega) ρ L hC
      have hq1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = qTerm.evalLen ρ L :=
        fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ (fun y hy => hBase y (by omega)) hl1
        hp1 hq1⟩
      have hu := evalSub_maxVar_ld s1 NumTerm.var ρ L uTerm fun y hy => hBase y (by omega) ρ L hC
      have hv := evalSub_maxVar_ld s1 NumTerm.var ρ L vTerm fun y hy => hBase y (by omega) ρ L hC
      have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hBase y
        (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
      have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
      have hle := hl1 ρ L hC; have hpe := hp1 ρ L hC; have hqe := hq1 ρ L hC
      dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hu hv hV hW hle hpe hqe ⊢
      rw [hu, hv, hV, hW, hle, hpe, hqe]) hqLt (.andR _ _ heq hstep)

private def v0_ldag_no_edge_zero (spec : LayeredDagSpec) (E idxVar : Nat) (hidx : spec.baseVar + 3 < idxVar) (uTerm
  qTerm : NumTerm) : V0ExtProof [ldagCompE spec E idxVar, .lt uTerm spec.lenTerm, .lt qTerm spec.widthTerm,
      .mem (.add (.mul uTerm spec.lenTerm) qTerm) E] [] := by
  refine v0Cut1 (.lt qTerm spec.lenTerm)
    (v0A1 (.lt qTerm spec.widthTerm) (.lt qTerm spec.lenTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 ⊢
      have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
        (show 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
      rw [Nat.one_mul] at hm; omega) ?_
  refine v0Cut1 (ldagEdgeUnpacked spec uTerm qTerm) (ldIffMP _ _
    (v0W (v0_ldag_edge_unpack spec E idxVar hidx uTerm qTerm) (by v0m) (by v0m))
    (v0W (.ax (.mem (.add (.mul uTerm spec.lenTerm) qTerm) E)) (by v0m) (by v0m)) ) ?_
  refine v0_ldag_elim_edge spec uTerm qTerm (max spec.baseVar (max uTerm.maxVar qTerm.maxVar)) fun l p q _ _ _ => ?_
  refine v0Cut1 (.lt (spec.nodeIdx (.add (.var l) .one) (.var q)) spec.lenTerm) (v0A2 (.lt (.var l) spec.layersTerm)
    (.lt (.var q) spec.widthTerm)
      (.lt (spec.nodeIdx (.add (.var l) .one) (.var q)) spec.lenTerm) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 h2 ⊢
        have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
          (show ρ l + 1 + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega) ?_
  refine v0Cut1 (.and (.eq uTerm (spec.nodeIdx (.var l) (.var p))) (.eq qTerm (spec.nodeIdx (.add (.var l) .one)
    (.var q)))) (v0W (v0_divMod_unique uTerm qTerm (spec.nodeIdx (.var l) (.var p)) (spec.nodeIdx (.add (.var l)
    .one) (.var q)) spec.lenTerm) (by v0m) (by v0m) ) ?_
  refine v0AndL _ _ ?_; exact v0ABot2 (.eq qTerm (spec.nodeIdx (.add (.var l) .one) (.var q)))
    (.lt qTerm spec.widthTerm) rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, LayeredDagSpec.nodeIdx, NumTerm.evalLen] at h1 h2
      have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L) (show 1 ≤ ρ l + 1 by omega)
      rw [Nat.one_mul] at hm; omega

private def v0_ldag_edge_succ (spec : LayeredDagSpec) (E idxVar : Nat) (hidx : spec.baseVar + 3 < idxVar) (uTerm
  lTerm qTerm : NumTerm) (pVar : Nat) (hpVar : max spec.baseVar (max uTerm.maxVar (max lTerm.maxVar qTerm.maxVar)) <
  pVar) : V0ExtProof [ldagCompE spec E idxVar, .lt uTerm spec.lenTerm, .lt lTerm spec.layersTerm, .lt qTerm
  spec.widthTerm] [(SigmaB0Form.mem (.add (.mul uTerm spec.lenTerm) (spec.nodeIdx (.add lTerm .one) qTerm)) E).iff
  (.bEx pVar spec.widthTerm (.and (.eq uTerm (spec.nodeIdx lTerm (.var pVar)))
            (spec.step lTerm (.var pVar) qTerm)))] := by
  have hLl := spec.layers_le; have hWl := spec.width_le; let vTerm := spec.nodeIdx (.add lTerm .one) qTerm
  refine v0Cut1 (.lt vTerm spec.lenTerm) (v0A2 (.lt lTerm spec.layersTerm) (.lt qTerm spec.widthTerm) (.lt vTerm
    spec.lenTerm)
      rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, vTerm, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen]
          at h1 h2 ⊢
        have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
          (show lTerm.evalLen ρ L + 1 + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega) ?_
  have hpShape : ∀ p : Nat, SameArithShapeEnv [] (updateEnv NumTerm.var pVar (.var p)) NumTerm.var (.and (.eq uTerm
    (spec.nodeIdx lTerm (.var pVar))) (spec.step lTerm (.var pVar) qTerm))
        (.and (.eq uTerm (spec.nodeIdx lTerm (.var p))) (spec.step lTerm (.var p) qTerm)) := fun p => by
    set s1 := updateEnv NumTerm.var pVar (.var p)
    have hBase : ∀ y ≤ max spec.baseVar (max uTerm.maxVar (max lTerm.maxVar qTerm.maxVar)),
        ∀ ρ L, satArithList [] ρ L → (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L :=
      fun y hy ρ L _ => by dsimp only [s1]; rw [updateEnv_ne _ _ (by omega)]
    refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ (fun y hy => hBase y (by omega))
      (fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC)
      (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
      (fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L qTerm fun y hy => hBase y (by omega) ρ L hC) ⟩
    have hu := evalSub_maxVar_ld s1 NumTerm.var ρ L uTerm fun y hy => hBase y (by omega) ρ L hC
    have hl' := evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC
    have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
    dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hu hl' hW ⊢
    rw [hu, hl', hW, updateEnv_same]; rfl
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 (ldagEdgeUnpacked spec uTerm vTerm) (ldIffMP _ _
      (v0W (v0_ldag_edge_unpack spec E idxVar hidx uTerm vTerm) (by v0m) (by v0m))
      (v0W (.ax (.mem (.add (.mul uTerm spec.lenTerm) vTerm) E)) (by v0m) (by v0m)) ) ?_
    refine v0_ldag_elim_edge spec uTerm vTerm pVar fun l p q _ _ _ => ?_
    refine v0Cut1 (.lt (spec.nodeIdx (.add (.var l) .one) (.var q)) spec.lenTerm) (v0A2 (.lt (.var l)
      spec.layersTerm) (.lt (.var q) spec.widthTerm)
        (.lt (spec.nodeIdx (.add (.var l) .one) (.var q)) spec.lenTerm) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 h2 ⊢
          have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
            (show ρ l + 1 + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega) ?_
    refine v0Cut1 (.and (.eq uTerm (spec.nodeIdx (.var l) (.var p))) (.eq vTerm (spec.nodeIdx (.add (.var l) .one)
      (.var q)))) (v0W (v0_divMod_unique uTerm vTerm (spec.nodeIdx (.var l) (.var p)) (spec.nodeIdx (.add (.var l)
      .one) (.var q)) spec.lenTerm) (by v0m) (by v0m) ) ?_
    refine v0AndL _ _ ?_
    refine v0Cut1 (.and (.eq (.add lTerm .one) (.add (.var l) .one)) (.eq qTerm (.var q))) (v0W (v0_divMod_unique
      (.add lTerm .one) qTerm (.add (.var l) .one) (.var q) spec.widthTerm)
      (by dsimp only [vTerm, LayeredDagSpec.nodeIdx] at *; v0m) (by v0m) ) ?_
    refine v0AndL _ _ ?_
    refine v0BExWit pVar spec.widthTerm (.var p) _ (.and (.eq uTerm (spec.nodeIdx lTerm (.var p))) (spec.step lTerm
      (.var p) qTerm)) (hpShape p) (v0W (.ax (.lt (.var p) spec.widthTerm)) (by v0m) (by v0m)) ?_
    refine .andR _ _ (v0A2 (.eq (.add lTerm .one) (.add (.var l) .one)) (.eq uTerm (spec.nodeIdx (.var l) (.var p)))
        (.eq uTerm (spec.nodeIdx lTerm (.var p))) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, LayeredDagSpec.nodeIdx, NumTerm.evalLen] at h1 h2 ⊢
          have heq : lTerm.evalLen ρ L = ρ l := by omega
          rw [heq]; exact h2) ?_
    have hstepEq := (v0ShapeEqCond [.eq (.add lTerm .one) (.add (.var l) .one), .eq qTerm (.var q)]
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h2
        · rfl
        · rcases List.mem_singleton.mp h2 with rfl; rfl)
      (spec.step (.var l) (.var p) (.var q)) (spec.step lTerm (.var p) qTerm)
      (spec.step_shape _ NumTerm.var NumTerm.var _ _ _ _ _ _ (fun _ _ _ _ _ => rfl)
        (fun ρ L hC => by
          have h1 := of_decide_eq_true (hC _ List.mem_cons_self); dsimp only [satArithAtom, NumTerm.evalLen] at h1
          show ρ l = lTerm.evalLen ρ L; omega)
        (fun _ _ _ => rfl)
        (fun ρ L hC => by
          have h2 := of_decide_eq_true (hC _ (List.mem_cons_of_mem _ List.mem_cons_self))
          dsimp only [satArithAtom, NumTerm.evalLen] at h2
          show ρ q = qTerm.evalLen ρ L; exact h2.symm))).1
    exact v0W hstepEq (by v0m) (by v0m)
  · refine ldIffMPR _ _ (v0W (v0_ldag_edge_unpack spec E idxVar hidx uTerm vTerm) (by v0m) (by v0m)) ?_
    refine ldBExElimBnd pVar spec.widthTerm _ pVar (fun p => .and (.eq uTerm (spec.nodeIdx lTerm (.var p)))
      (spec.step lTerm (.var p) qTerm)) (fun p _ => hpShape p) fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
    let eqSelf := SigmaB0Form.eq (.add (.mul (spec.nodeIdx lTerm (.var p)) spec.lenTerm) vTerm) (.add (.mul
      (spec.nodeIdx lTerm (.var p)) spec.lenTerm) (spec.nodeIdx (.add lTerm .one) qTerm))
    refine v0Cut1 (ldagEdgeUnpacked spec (spec.nodeIdx lTerm (.var p)) vTerm) (v0_ldag_intro_edge spec (spec.nodeIdx
      lTerm (.var p)) vTerm lTerm (.var p) qTerm
      (by dsimp only [LayeredDagSpec.nodeIdx, vTerm, NumTerm.maxVar]; omega)
      (by dsimp only [LayeredDagSpec.nodeIdx, NumTerm.maxVar]; omega)
      (by dsimp only [LayeredDagSpec.nodeIdx, vTerm, NumTerm.maxVar]; omega)
      (v0W (.ax (.lt lTerm spec.layersTerm)) (by v0m) (by v0m))
      (v0W (.ax (.lt (.var p) spec.widthTerm)) (by v0m) (by v0m))
      (v0W (.ax (.lt qTerm spec.widthTerm)) (by v0m) (by v0m)) (v0ATrue eqSelf rfl fun _ _ => rfl)
      (v0W (.ax (spec.step lTerm (.var p) qTerm)) (by v0m) (by v0m)) ) ?_
    have hEqEdge := (v0ShapeEqCond [.eq uTerm (spec.nodeIdx lTerm (.var p))]
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl) (ldagEdgeUnpacked spec (spec.nodeIdx lTerm
      (.var p)) vTerm) (ldagEdgeUnpacked spec uTerm vTerm)
      (by
        dsimp only [ldagEdgeUnpacked]
        set lv1 := max spec.baseVar (max (spec.nodeIdx lTerm (.var p)).maxVar vTerm.maxVar) + 1
        set lv2 := max spec.baseVar (max uTerm.maxVar vTerm.maxVar) + 1
        refine ⟨fun _ _ _ => rfl, fun sl => ⟨fun ρ L _ => by
          rw [evalSub_upd1_fresh lv1 (by dsimp only [lv1]; omega),
              evalSub_upd1_fresh lv2 (by dsimp only [lv2]; omega)], fun sp => ⟨fun ρ L _ => by
          rw [evalSub_upd2_fresh_id lv1 (lv1 + 1) (by dsimp only [lv1]; omega) (by dsimp only [lv1]; omega),
            evalSub_upd2_fresh_id lv2 (lv2 + 1) (by dsimp only [lv2]; omega) (by dsimp only [lv2]; omega) ],
          fun sq => ?_⟩⟩⟩
        set s1 := updateEnv (updateEnv (updateEnv NumTerm.var lv1 sl) (lv1 + 1) sp) (lv1 + 2) sq
        set s2 := updateEnv (updateEnv (updateEnv NumTerm.var lv2 sl) (lv2 + 1) sp) (lv2 + 2) sq
        have hBase : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [.eq uTerm (spec.nodeIdx lTerm (.var p))] ρ L →
            (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
          dsimp only [s1, s2]
          simp only [updateEnv_ne _ _ (show y ≠ lv1 + 2 by dsimp only [lv1]; omega), updateEnv_ne _ _
            (show y ≠ lv1 + 1 by dsimp only [lv1]; omega) , updateEnv_ne _ _
            (show y ≠ lv1 by dsimp only [lv1]; omega) , updateEnv_ne _ _
            (show y ≠ lv2 + 2 by dsimp only [lv2]; omega) , updateEnv_ne _ _
            (show y ≠ lv2 + 1 by dsimp only [lv2]; omega) , updateEnv_ne _ _
            (show y ≠ lv2 by dsimp only [lv2]; omega) ]
        refine ⟨fun ρ L hC => ?_, spec.step_shape _ s1 s2 _ _ _ _ _ _ hBase
          (fun ρ L _ => by
            dsimp only [s1, s2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _
              (by omega) , updateEnv_ne _ _ (by omega) , updateEnv_same])
          (fun ρ L _ => by
            dsimp only [s1, s2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega) , updateEnv_same])
          (fun ρ L _ => by dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩
        have heq0 := of_decide_eq_true (hC _ List.mem_cons_self)
        have hu1 : evalSub s1 ρ L (spec.nodeIdx lTerm (.var p)) = (spec.nodeIdx lTerm (.var p)).evalLen ρ L :=
          evalSub_upd3_fresh_id lv1 (lv1 + 1) (lv1 + 2) (by dsimp only [lv1]; omega) (by dsimp only [lv1]; omega)
            (by dsimp only [lv1]; omega) sl sp sq ρ L
        have hu2 : evalSub s2 ρ L uTerm = uTerm.evalLen ρ L :=
          evalSub_upd3_fresh_id lv2 (lv2 + 1) (lv2 + 2) (by dsimp only [lv2]; omega) (by dsimp only [lv2]; omega)
            (by dsimp only [lv2]; omega) sl sp sq ρ L
        have hv1 : evalSub s1 ρ L vTerm = vTerm.evalLen ρ L :=
          evalSub_upd3_fresh_id lv1 (lv1 + 1) (lv1 + 2) (by dsimp only [lv1]; omega) (by dsimp only [lv1]; omega)
            (by dsimp only [lv1]; omega) sl sp sq ρ L
        have hv2 : evalSub s2 ρ L vTerm = vTerm.evalLen ρ L :=
          evalSub_upd3_fresh_id lv2 (lv2 + 1) (lv2 + 2) (by dsimp only [lv2]; omega) (by dsimp only [lv2]; omega)
            (by dsimp only [lv2]; omega) sl sp sq ρ L
        have hV1 : evalSub s1 ρ L spec.lenTerm = evalSub s2 ρ L spec.lenTerm :=
          evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hBase y
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
        have hW1 : evalSub s1 ρ L spec.widthTerm = evalSub s2 ρ L spec.widthTerm :=
          evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
        have hl1 : evalSub s1 ρ L (.var lv1) = evalSub s2 ρ L (.var lv2) := by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)
            , updateEnv_ne _ _ (by omega) , updateEnv_same]
        have hp1 : evalSub s1 ρ L (.var (lv1 + 1)) = evalSub s2 ρ L (.var (lv2 + 1)) := by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same]
        have hq1 : evalSub s1 ρ L (.var (lv1 + 2)) = evalSub s2 ρ L (.var (lv2 + 2)) := by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        dsimp only [satArithAtom, LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen]
          at heq0 hu1 hu2 hv1 hv2 hV1 hW1 hl1 hp1 hq1 ⊢
        rw [hu1, hu2, hv1, hv2, hV1, hW1, hl1, hp1, hq1, heq0])).1
    exact v0W hEqEdge (by v0m) (by v0m)

private def v0_ldag_bfs_zero (spec : LayeredDagSpec) (E R idxVar : Nat) (hidx : spec.baseVar + 3 < idxVar) (dTerm
  qTerm : NumTerm) : V0ExtProof [ldagCompE spec E idxVar, connForm E R spec.lenTerm spec.layersTerm, .lt dTerm
  spec.layersTerm, .lt qTerm spec.widthTerm] [(SigmaB0Form.mem (.add (.mul (.add dTerm .one) spec.lenTerm) qTerm)
  R).iff
        (.mem (.add (.mul dTerm spec.lenTerm) qTerm) R)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le
  let uVar := max spec.baseVar (max dTerm.maxVar qTerm.maxVar) + 1
  have hu : max spec.lenTerm.maxVar (max dTerm.maxVar qTerm.maxVar) < uVar := by
    dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, uVar]; omega
  let exU := SigmaB0Form.bEx uVar spec.lenTerm (.and (.mem (.add (.mul dTerm spec.lenTerm) (.var uVar)) R) (.mem
    (.add (.mul (.var uVar) spec.lenTerm) qTerm) E))
  refine v0Cut1 (.lt qTerm spec.lenTerm)
    (v0A1 (.lt qTerm spec.widthTerm) (.lt qTerm spec.lenTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 ⊢
      have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
        (show 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
      rw [Nat.one_mul] at hm; omega) ?_
  refine v0Cut1 ((SigmaB0Form.mem (.add (.mul (.add dTerm .one) spec.lenTerm) qTerm) R).iff (.or (.mem (.add (.mul
    dTerm spec.lenTerm) qTerm) R) exU))
    (v0W (ld_conn_step E R spec.lenTerm spec.layersTerm dTerm qTerm uVar hu) (by v0m) (by v0m)) ?_
  refine v0Cut1 (.neg exU) (.negR _ (ldBExElimBnd uVar spec.lenTerm _ uVar (fun u => .and (.mem (.add (.mul dTerm
    spec.lenTerm) (.var u)) R) (.mem (.add (.mul (.var u) spec.lenTerm) qTerm) E))
      (fun u _ =>
        ⟨⟨rfl, fun ρ L _ => by
            have hd := evalSub_upd1_fresh uVar (t := dTerm) (by dsimp only [uVar]; omega) (.var u) ρ L
            have hV := evalSub_upd1_fresh uVar (t := spec.lenTerm)
              (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, uVar]; omega) (.var u) ρ L
            dsimp only [evalSub, NumTerm.evalLen] at hd hV ⊢
            rw [hd, hV, updateEnv_same]; rfl⟩,
         ⟨rfl, fun ρ L _ => by
            have hq := evalSub_upd1_fresh uVar (t := qTerm) (by dsimp only [uVar]; omega) (.var u) ρ L
            have hV := evalSub_upd1_fresh uVar (t := spec.lenTerm)
              (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, uVar]; omega) (.var u) ρ L
            dsimp only [evalSub, NumTerm.evalLen] at hq hV ⊢
            rw [hq, hV, updateEnv_same]; rfl⟩⟩)
      fun u _ => v0SwapL _ _ (v0AndL _ _
        (v0W (v0_ldag_no_edge_zero spec E idxVar hidx (.var u) qTerm) (by v0m) (by v0m)) ))) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [ .mem (.add (.mul (.add dTerm .one) spec.lenTerm) qTerm) R, .mem (.add (.mul
    dTerm spec.lenTerm) qTerm) R, exU]) 3 [.iff (.atom 0) (.or (.atom 1) (.atom 2)), .neg (.atom 2)] [.iff (.atom 0)
    (.atom 1)] rfl) (by v0m) (by v0m)

private def ldagStepEx (spec : LayeredDagSpec) (R : Nat) (dTerm lTerm qTerm : NumTerm)
    (pVar : Nat) : SigmaB0Form :=
  .bEx pVar spec.widthTerm (.and (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm (.var pVar))) R)
    (spec.step lTerm (.var pVar) qTerm))

private def v0_ldag_bfs_succ (spec : LayeredDagSpec) (E R idxVar : Nat) (hidx : spec.baseVar + 3 < idxVar) (dTerm
  lTerm qTerm : NumTerm) (pVar : Nat) (hpVar : max spec.baseVar (max dTerm.maxVar (max lTerm.maxVar qTerm.maxVar)) <
  pVar) :
    let vTerm := spec.nodeIdx (.add lTerm .one) qTerm
    V0ExtProof [ldagCompE spec E idxVar, connForm E R spec.lenTerm spec.layersTerm, .lt dTerm spec.layersTerm, .lt
      lTerm spec.layersTerm, .lt qTerm spec.widthTerm] [(SigmaB0Form.mem (.add (.mul (.add dTerm .one) spec.lenTerm)
      vTerm) R).iff (.or (.mem (.add (.mul dTerm spec.lenTerm) vTerm) R)
          (ldagStepEx spec R dTerm lTerm qTerm pVar))] := by
  intro vTerm; have hLl := spec.layers_le; have hWl := spec.width_le
  let uVar := max spec.baseVar (max dTerm.maxVar (max lTerm.maxVar (max qTerm.maxVar pVar))) + 1
  have hu : max spec.lenTerm.maxVar (max dTerm.maxVar vTerm.maxVar) < uVar := by
    dsimp only [vTerm, LayeredDagSpec.lenTerm, LayeredDagSpec.nodeIdx, NumTerm.maxVar, uVar]; omega
  let exU := SigmaB0Form.bEx uVar spec.lenTerm (.and (.mem (.add (.mul dTerm spec.lenTerm) (.var uVar)) R) (.mem
    (.add (.mul (.var uVar) spec.lenTerm) vTerm) E))
  let exP := ldagStepEx spec R dTerm lTerm qTerm pVar
  have hpShape : ∀ p : Nat, SameArithShapeEnv [] (updateEnv NumTerm.var pVar (.var p)) NumTerm.var (.and (.mem (.add
    (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm (.var pVar))) R) (spec.step lTerm (.var pVar) qTerm)) (.and (.mem
    (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm (.var p))) R)
          (spec.step lTerm (.var p) qTerm)) := fun p => by
    set s1 := updateEnv NumTerm.var pVar (.var p)
    have hBase : ∀ y ≤ max spec.baseVar (max dTerm.maxVar (max lTerm.maxVar qTerm.maxVar)),
        ∀ ρ L, satArithList [] ρ L → (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L :=
      fun y hy ρ L _ => by dsimp only [s1]; rw [updateEnv_ne _ _ (by omega)]
    refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ (fun y hy => hBase y (by omega))
      (fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC)
      (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
      (fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L qTerm fun y hy => hBase y (by omega) ρ L hC) ⟩
    have hd := evalSub_maxVar_ld s1 NumTerm.var ρ L dTerm fun y hy => hBase y (by omega) ρ L hC
    have hl' := evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC
    have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hBase y
      (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
    have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
    dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hd hl' hV hW ⊢
    rw [hd, hl', hV, hW, updateEnv_same]; rfl
  refine v0Cut1 (.lt vTerm spec.lenTerm) (v0A2 (.lt lTerm spec.layersTerm) (.lt qTerm spec.widthTerm) (.lt vTerm
    spec.lenTerm)
      rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, vTerm, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen]
          at h1 h2 ⊢
        have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
          (show lTerm.evalLen ρ L + 1 + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm; omega) ?_
  refine v0Cut1 ((SigmaB0Form.mem (.add (.mul (.add dTerm .one) spec.lenTerm) vTerm) R).iff (.or (.mem (.add (.mul
    dTerm spec.lenTerm) vTerm) R) exU))
    (v0W (ld_conn_step E R spec.lenTerm spec.layersTerm dTerm vTerm uVar hu) (by v0m) (by v0m)) ?_
  refine v0Cut1 (exU.iff exP) (v0IffR _ _ ?_ ?_) ?_
  · refine ldBExElimBnd uVar spec.lenTerm _ uVar (fun u => .and (.mem (.add (.mul dTerm spec.lenTerm) (.var u)) R)
      (.mem (.add (.mul (.var u) spec.lenTerm) vTerm) E))
      (fun u _ =>
        ⟨⟨rfl, fun ρ L _ => by
            have hd := evalSub_upd1_fresh uVar (t := dTerm) (by dsimp only [uVar]; omega) (.var u) ρ L
            have hV := evalSub_upd1_fresh uVar (t := spec.lenTerm)
              (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, uVar]; omega) (.var u) ρ L
            dsimp only [evalSub, NumTerm.evalLen] at hd hV ⊢
            rw [hd, hV, updateEnv_same]; rfl⟩,
         ⟨rfl, fun ρ L _ => by
            have hv := evalSub_upd1_fresh uVar (t := vTerm)
              (by dsimp only [vTerm, LayeredDagSpec.nodeIdx, NumTerm.maxVar, uVar]; omega) (.var u) ρ L
            have hV := evalSub_upd1_fresh uVar (t := spec.lenTerm)
              (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, uVar]; omega) (.var u) ρ L
            dsimp only [evalSub, NumTerm.evalLen] at hv hV ⊢
            rw [hv, hV, updateEnv_same]; rfl⟩⟩)
      fun u hu' => v0SwapL _ _ (v0AndL _ _ ?_)
    let pVar' := u + 1
    have hpVar' : max spec.baseVar (max (NumTerm.var u).maxVar (max lTerm.maxVar qTerm.maxVar)) < pVar' := by
      dsimp only [pVar', uVar, NumTerm.maxVar] at hu' ⊢; omega
    refine v0Cut1 (.bEx pVar' spec.widthTerm (.and (.eq (.var u) (spec.nodeIdx lTerm (.var pVar'))) (spec.step lTerm
      (.var pVar') qTerm))) (ldIffMP _ _ (v0W (v0_ldag_edge_succ spec E idxVar hidx (.var u) lTerm qTerm pVar'
      hpVar') (by v0m) (by v0m) ) (v0W (.ax (.mem (.add (.mul (.var u) spec.lenTerm) vTerm) E)) (by v0m) (by v0m)) )
      ?_
    refine ldBExElimBnd pVar' spec.widthTerm _ pVar' (fun p => .and (.eq (.var u) (spec.nodeIdx lTerm (.var p)))
      (spec.step lTerm (.var p) qTerm))
      (fun p _ => by
        set s1 := updateEnv NumTerm.var pVar' (.var p)
        have hBase : ∀ y ≤ max spec.baseVar (max u (max lTerm.maxVar qTerm.maxVar)),
            ∀ ρ L, satArithList [] ρ L → (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L :=
          fun y hy ρ L _ => by dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp only [pVar'] at hpVar' ⊢; omega)]
        refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ (fun y hy => hBase y (by omega))
          (fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC)
          (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L qTerm fun y hy => hBase y (by omega) ρ L hC) ⟩
        have hu0 := hBase u (by omega) ρ L hC
        have hl' := evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC
        have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
        dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hu0 hl' hW ⊢
        rw [hu0, hl', hW, updateEnv_same]; rfl)
      fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
    refine v0BExWit pVar spec.widthTerm (.var p) _ (.and (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm
      (.var p))) R) (spec.step lTerm (.var p) qTerm)) (hpShape p)
      (v0W (.ax (.lt (.var p) spec.widthTerm)) (by v0m) (by v0m)) ?_
    refine .andR _ _ (v0MemTransfer R (.add (.mul dTerm spec.lenTerm) (.var u)) (.add (.mul dTerm spec.lenTerm)
      (spec.nodeIdx lTerm (.var p))) (v0A1 (.eq (.var u) (spec.nodeIdx lTerm (.var p))) (.eq (.add (.mul dTerm
      spec.lenTerm) (.var u)) (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm (.var p))))
          rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
        (v0W (.ax (.mem (.add (.mul dTerm spec.lenTerm) (.var u)) R)) (by v0m) (by v0m)))
      (v0W (.ax (spec.step lTerm (.var p) qTerm)) (by v0m) (by v0m))
  · refine ldBExElimBnd pVar spec.widthTerm _ uVar (fun p => .and (.mem (.add (.mul dTerm spec.lenTerm)
      (spec.nodeIdx lTerm (.var p))) R) (spec.step lTerm (.var p) qTerm)) (fun p _ => hpShape p) fun p hp' =>
      v0SwapL _ _ (v0AndL _ _ ?_)
    let uT := spec.nodeIdx lTerm (.var p)
    have huTLt : V0ExtProof [.mem (.add (.mul dTerm spec.lenTerm) uT) R, spec.step lTerm (.var p) qTerm, .lt (.var
      p) spec.widthTerm, (SigmaB0Form.mem (.add (.mul (.add dTerm .one) spec.lenTerm) vTerm) R).iff (.or (.mem (.add
      (.mul dTerm spec.lenTerm) vTerm) R) exU), .lt vTerm spec.lenTerm, ldagCompE spec E idxVar, connForm E R
      spec.lenTerm spec.layersTerm, .lt dTerm spec.layersTerm, .lt lTerm spec.layersTerm, .lt qTerm spec.widthTerm]
        [.lt uT spec.lenTerm] :=
      v0A2 (.lt lTerm spec.layersTerm) (.lt (.var p) spec.widthTerm) (.lt uT spec.lenTerm)
        rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, uT, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 h2 ⊢
          have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
            (show lTerm.evalLen ρ L + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
    refine v0Cut1 (.lt uT spec.lenTerm) huTLt ?_
    let pVar'' := max spec.baseVar (max uT.maxVar (max lTerm.maxVar qTerm.maxVar)) + 1
    have hE : V0ExtProof [.lt uT spec.lenTerm, .mem (.add (.mul dTerm spec.lenTerm) uT) R, spec.step lTerm (.var p)
      qTerm, .lt (.var p) spec.widthTerm, (SigmaB0Form.mem (.add (.mul (.add dTerm .one) spec.lenTerm) vTerm) R).iff
      (.or (.mem (.add (.mul dTerm spec.lenTerm) vTerm) R) exU), .lt vTerm spec.lenTerm, ldagCompE spec E idxVar,
      connForm E R spec.lenTerm spec.layersTerm, .lt dTerm spec.layersTerm, .lt lTerm spec.layersTerm, .lt qTerm
      spec.widthTerm]
        [.mem (.add (.mul uT spec.lenTerm) vTerm) E] := by
      refine ldIffMPR _ _ (v0W (v0_ldag_edge_succ spec E idxVar hidx uT lTerm qTerm pVar'' (Nat.lt_succ_self _))
        (by v0m) (by v0m) ) ?_
      refine v0BExWit pVar'' spec.widthTerm (.var p) (.and (.eq uT (spec.nodeIdx lTerm (.var pVar''))) (spec.step
        lTerm (.var pVar'') qTerm)) (.and (.eq uT (spec.nodeIdx lTerm (.var p))) (spec.step lTerm (.var p) qTerm))
        (by
          set s1 := updateEnv NumTerm.var pVar'' (.var p)
          have hBase : ∀ y ≤ max spec.baseVar (max uT.maxVar (max lTerm.maxVar qTerm.maxVar)),
              ∀ ρ L, satArithList [] ρ L → (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L :=
            fun y hy ρ L _ => by dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp only [pVar'']; omega)]
          refine ⟨fun ρ L hC => ?_, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ (fun y hy => hBase y (by omega))
            (fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC)
            (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            (fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L qTerm fun y hy => hBase y (by omega) ρ L hC) ⟩
          have hl' := evalSub_maxVar_ld s1 NumTerm.var ρ L lTerm fun y hy => hBase y (by omega) ρ L hC
          have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
          have hpne : p ≠ pVar'' := by dsimp only [pVar'', uT, LayeredDagSpec.nodeIdx, NumTerm.maxVar]; omega
          dsimp only [uT, LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hl' hW ⊢
          rw [hl', hW, updateEnv_ne _ _ hpne, updateEnv_same]; rfl)
        (v0W (.ax (.lt (.var p) spec.widthTerm)) (by v0m) (by v0m))
        (.andR _ _ (v0ATrue (.eq uT uT) rfl fun _ _ => rfl)
          (v0W (.ax (spec.step lTerm (.var p) qTerm)) (by v0m) (by v0m)) )
    refine v0BExWit uVar spec.lenTerm uT _ (.and (.mem (.add (.mul dTerm spec.lenTerm) uT) R) (.mem (.add (.mul uT
      spec.lenTerm) vTerm) E))
      ⟨⟨rfl, fun ρ L _ => by
          have hd := evalSub_upd1_fresh uVar (t := dTerm) (by dsimp only [uVar]; omega) uT ρ L
          have hV := evalSub_upd1_fresh uVar (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, uVar]; omega) uT ρ L
          dsimp only [evalSub, NumTerm.evalLen] at hd hV ⊢; rw [hd, hV, updateEnv_same]⟩,
       ⟨rfl, fun ρ L _ => by
          have hv := evalSub_upd1_fresh uVar (t := vTerm)
            (by dsimp only [vTerm, LayeredDagSpec.nodeIdx, NumTerm.maxVar, uVar]; omega) uT ρ L
          have hV := evalSub_upd1_fresh uVar (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, uVar]; omega) uT ρ L
          dsimp only [evalSub, NumTerm.evalLen] at hv hV ⊢; rw [hv, hV, updateEnv_same]⟩⟩
      (v0W (.ax (.lt uT spec.lenTerm)) (by v0m) (by v0m))
      (.andR _ _ (v0W (.ax (.mem (.add (.mul dTerm spec.lenTerm) uT) R)) (by v0m) (by v0m)) hE)
  · exact v0W (buildV0ExtTT (v0EnvOf [ .mem (.add (.mul (.add dTerm .one) spec.lenTerm) vTerm) R, .mem (.add (.mul
      dTerm spec.lenTerm) vTerm) R, exU, exP]) 4 [.iff (.atom 0) (.or (.atom 1) (.atom 2)), .iff (.atom 2) (.atom
      3)] [.iff (.atom 0) (.or (.atom 1) (.atom 3))] rfl) (by v0m) (by v0m)

private def ldagInvZeroAbove (spec : LayeredDagSpec) (R : Nat) (dTerm : NumTerm) : SigmaB0Form :=
  let lv := max spec.baseVar dTerm.maxVar + 1; let qv := lv + 1
  .bAll lv (.add spec.layersTerm .one) (.imp (.lt dTerm (.var lv)) (.bAll qv spec.widthTerm (.neg (.mem (.add (.mul
    dTerm spec.lenTerm) (spec.nodeIdx (.var lv) (.var qv))) R))))

private def ldagInvBase (spec : LayeredDagSpec) (R : Nat) (dTerm : NumTerm) : SigmaB0Form :=
  let qv := max spec.baseVar dTerm.maxVar + 1
  .bAll qv spec.widthTerm (.iff (.mem (.add (.mul dTerm spec.lenTerm) (.var qv)) R) (.eq (.var qv) .zero))

private def ldagInvStep (spec : LayeredDagSpec) (R : Nat) (dTerm : NumTerm) : SigmaB0Form :=
  let lv := max spec.baseVar dTerm.maxVar + 1; let qv := lv + 1; let pv := qv + 1
  .bAll lv dTerm (.bAll qv spec.widthTerm (.iff (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx (.add (.var lv)
    .one) (.var qv))) R) (ldagStepEx spec R dTerm (.var lv) (.var qv) pv)))

private def ldagInv (spec : LayeredDagSpec) (R : Nat) (dTerm : NumTerm) : SigmaB0Form :=
  .and (ldagInvZeroAbove spec R dTerm) (.and (ldagInvBase spec R dTerm) (ldagInvStep spec R dTerm))

private def notOcc (x : Nat) : NumTerm → Prop
  | .var y => y ≠ x
  | .zero | .one | .len _ => True
  | .add a b | .mul a b => notOcc x a ∧ notOcc x b

private theorem notOcc_of_lt {t : NumTerm} {x : Nat} : t.maxVar < x → notOcc x t := by
  induction t with
  | var y => intro h; dsimp only [NumTerm.maxVar] at h; exact Nat.ne_of_lt h
  | zero | one | len _ => intro _; trivial
  | add a b iha ihb | mul a b iha ihb =>
      intro h; dsimp only [NumTerm.maxVar] at h
      exact ⟨iha (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h), ihb (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)⟩

private theorem evalSub_upd_notOcc (s : Nat → NumTerm) (x : Nat) (v : NumTerm) (ρ L : Nat → Nat) : ∀ {t : NumTerm},
  notOcc x t → evalSub (updateEnv s x v) ρ L t = evalSub s ρ L t
  | .var _, h => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ h]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add _ _, ⟨ha, hb⟩ => congrArg₂ (· + ·) (evalSub_upd_notOcc s x v ρ L ha) (evalSub_upd_notOcc s x v ρ L hb)
  | .mul _ _, ⟨ha, hb⟩ => congrArg₂ (· * ·) (evalSub_upd_notOcc s x v ρ L ha) (evalSub_upd_notOcc s x v ρ L hb)

private theorem ldagStepEx_shape {C : List SigmaB0Form} (spec : LayeredDagSpec) (R : Nat) (s1 s2 : Nat → NumTerm)
  (d1 d2 l1 l2 q1 q2 : NumTerm) (p1 p2 : Nat) (hp1 : spec.baseVar < p1) (hp2 : spec.baseVar < p2) (hd1 : notOcc p1
  d1) (hd2 : notOcc p2 d2) (hl1 : notOcc p1 l1) (hl2 : notOcc p2 l2) (hq1 : notOcc p1 q1) (hq2 : notOcc p2 q2)
  (hBase : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList C ρ L → (s1 y).evalLen ρ L = (s2 y).evalLen ρ L) (hd : ∀ ρ L,
  satArithList C ρ L → evalSub s1 ρ L d1 = evalSub s2 ρ L d2) (hl : ∀ ρ L, satArithList C ρ L → evalSub s1 ρ L l1 =
  evalSub s2 ρ L l2) (hq : ∀ ρ L, satArithList C ρ L → evalSub s1 ρ L q1 = evalSub s2 ρ L q2) :
    SameArithShapeEnv C s1 s2 (ldagStepEx spec R d1 l1 q1 p1) (ldagStepEx spec R d2 l2 q2 p2) := by
  have hLl := spec.layers_le; have hWl := spec.width_le
  refine ⟨fun ρ L hC => evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC, fun sp
    => ?_⟩
  set s1' := updateEnv s1 p1 sp; set s2' := updateEnv s2 p2 sp
  have hBase' : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList C ρ L →
      (s1' y).evalLen ρ L = (s2' y).evalLen ρ L := fun y hy ρ L hC => by
    dsimp only [s1', s2']; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]; exact hBase y hy ρ L hC
  have hd' : ∀ ρ L, satArithList C ρ L → evalSub s1' ρ L d1 = evalSub s2' ρ L d2 := fun ρ L hC => by
    rw [evalSub_upd_notOcc s1 p1 sp ρ L hd1, evalSub_upd_notOcc s2 p2 sp ρ L hd2]; exact hd ρ L hC
  have hl' : ∀ ρ L, satArithList C ρ L → evalSub s1' ρ L l1 = evalSub s2' ρ L l2 := fun ρ L hC => by
    rw [evalSub_upd_notOcc s1 p1 sp ρ L hl1, evalSub_upd_notOcc s2 p2 sp ρ L hl2]; exact hl ρ L hC
  have hq' : ∀ ρ L, satArithList C ρ L → evalSub s1' ρ L q1 = evalSub s2' ρ L q2 := fun ρ L hC => by
    rw [evalSub_upd_notOcc s1 p1 sp ρ L hq1, evalSub_upd_notOcc s2 p2 sp ρ L hq2]; exact hq ρ L hC
  have hp' : ∀ ρ L, satArithList C ρ L → evalSub s1' ρ L (.var p1) = evalSub s2' ρ L (.var p2) :=
    fun ρ L _ => by dsimp only [s1', s2', evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape C s1' s2' _ _ _ _ _ _ hBase' hl' hp' hq'⟩
  have hV := evalSub_maxVar_ld s1' s2' ρ L spec.lenTerm fun y hy => hBase' y
    (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
  have hW := evalSub_maxVar_ld s1' s2' ρ L spec.widthTerm fun y hy => hBase' y (by omega) ρ L hC
  have hde := hd' ρ L hC; have hle := hl' ρ L hC; have hpe := hp' ρ L hC
  dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV hW hde hle hpe ⊢; rw [hV, hW, hde, hle, hpe]

private theorem ldagInv_shape (spec : LayeredDagSpec) (R : Nat) (x : Nat) (hx : spec.baseVar < x) (s : NumTerm) :
  SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var (.imp (.le (.var x) spec.layersTerm) (ldagInv spec R
  (.var x)))
      (.imp (.le s spec.layersTerm) (ldagInv spec R s)) := by
  have hLl := spec.layers_le; have hWl := spec.width_le; set s1 := updateEnv NumTerm.var x s
  have hBase : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
      (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
    dsimp only [s1]; rw [updateEnv_ne _ _ (by omega)]
  have hL : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L spec.layersTerm = spec.layersTerm.evalLen ρ L :=
    fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L spec.layersTerm fun y hy => hBase y (by omega) ρ L hC
  have hW : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L spec.widthTerm = spec.widthTerm.evalLen ρ L :=
    fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hBase y (by omega) ρ L hC
  have hV : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L spec.lenTerm = spec.lenTerm.evalLen ρ L :=
    fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hBase y
      (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
  have hxEq : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var x) = s.evalLen ρ L := fun ρ L _ => by
    dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
  refine sameShape_imp (fun ρ L hC => by
      have h1 := hxEq ρ L hC; have h2 := hL ρ L hC
      dsimp only [evalSub, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2]) ?_
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · -- ldagInvZeroAbove
    set l1 := max spec.baseVar (NumTerm.var x).maxVar + 1; set l2 := max spec.baseVar s.maxVar + 1
    refine ⟨fun ρ L hC => by
      have h2 := hL ρ L hC; dsimp only [evalSub, NumTerm.evalLen] at h2 ⊢; rw [h2], fun sl => ?_⟩
    set s1l := updateEnv s1 l1 sl; set s2l := updateEnv NumTerm.var l2 sl
    have hBl : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
        (s1l y).evalLen ρ L = (s2l y).evalLen ρ L := fun y hy ρ L hC => by
      dsimp only [s1l, s2l]
      rw [updateEnv_ne _ _ (by dsimp only [l1]; omega), updateEnv_ne _ _ (by dsimp only [l2]; omega)]
      exact hBase y hy ρ L hC
    have hxl : ∀ ρ L, satArithList [] ρ L → evalSub s1l ρ L (.var x) = evalSub s2l ρ L s := fun ρ L _ => by
      rw [evalSub_upd1_fresh l2 (t := s) (by dsimp only [l2]; omega)]
      dsimp only [s1l, s1, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [l1, NumTerm.maxVar]; omega), updateEnv_same]
    refine sameShape_imp (fun ρ L hC => by
        have h1 := hxl ρ L hC; dsimp only [s1l, s2l, evalSub, NumTerm.evalLen] at h1 ⊢
        rw [h1, updateEnv_same, updateEnv_same])
      ⟨fun ρ L hC => evalSub_maxVar_ld s1l s2l ρ L spec.widthTerm fun y hy => hBl y (by omega) ρ L hC,
       fun sq => ⟨rfl, fun ρ L hC => by
        set s1lq := updateEnv s1l (l1 + 1) sq; set s2lq := updateEnv s2l (l2 + 1) sq
        have hBlq : ∀ y ≤ spec.baseVar, (s1lq y).evalLen ρ L = (s2lq y).evalLen ρ L := fun y hy => by
          dsimp only [s1lq, s2lq]
          rw [updateEnv_ne _ _ (by dsimp only [l1]; omega), updateEnv_ne _ _ (by dsimp only [l2]; omega)]
          exact hBl y hy ρ L hC
        have hV' := evalSub_maxVar_ld s1lq s2lq ρ L spec.lenTerm fun y hy => hBlq y
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega)
        have hW' := evalSub_maxVar_ld s1lq s2lq ρ L spec.widthTerm fun y hy => hBlq y (by omega)
        have hx' : evalSub s1lq ρ L (.var x) = evalSub s2lq ρ L s := by
          rw [evalSub_upd2_fresh_id l2 (l2 + 1) (t := s) (by dsimp only [l2]; omega) (by dsimp only [l2]; omega) ]
          dsimp only [s1lq, s1l, s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [l1, NumTerm.maxVar]; omega), updateEnv_ne _ _
            (by dsimp only [l1, NumTerm.maxVar]; omega) , updateEnv_same]
        have hl' : evalSub s1lq ρ L (.var l1) = evalSub s2lq ρ L (.var l2) := by
          dsimp only [s1lq, s2lq, s1l, s2l, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same]
        have hq' : evalSub s1lq ρ L (.var (l1 + 1)) = evalSub s2lq ρ L (.var (l2 + 1)) := by
          dsimp only [s1lq, s2lq, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV' hW' hx' hl' hq' ⊢
        rw [hV', hW', hx', hl', hq']⟩⟩
  · -- ldagInvBase
    set q1 := max spec.baseVar (NumTerm.var x).maxVar + 1; set q2 := max spec.baseVar s.maxVar + 1
    refine ⟨hW, fun sq => sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩
      (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]) ⟩
    set s1q := updateEnv s1 q1 sq; set s2q := updateEnv NumTerm.var q2 sq
    have hV' := evalSub_maxVar_ld s1q s2q ρ L spec.lenTerm fun y hy => by
      dsimp only [s1q, s2q]
      rw [updateEnv_ne _ _ (by dsimp only [q1, LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy ⊢; omega), updateEnv_ne
        _ _ (by dsimp only [q2, LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy ⊢; omega) ]
      exact hBase y (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
    have hx' : evalSub s1q ρ L (.var x) = evalSub s2q ρ L s := by
      rw [evalSub_upd1_fresh q2 (t := s) (by dsimp only [q2]; omega)]
      dsimp only [s1q, s1, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [q1, NumTerm.maxVar]; omega), updateEnv_same]
    have hq' : evalSub s1q ρ L (.var q1) = evalSub s2q ρ L (.var q2) := by
      dsimp only [s1q, s2q, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    dsimp only [evalSub, NumTerm.evalLen] at hV' hx' hq' ⊢; rw [hV', hx', hq']
  · -- ldagInvStep
    set l1 := max spec.baseVar (NumTerm.var x).maxVar + 1; set l2 := max spec.baseVar s.maxVar + 1
    refine ⟨hxEq, fun sl => ?_⟩; set s1l := updateEnv s1 l1 sl; set s2l := updateEnv NumTerm.var l2 sl
    have hBl : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
        (s1l y).evalLen ρ L = (s2l y).evalLen ρ L := fun y hy ρ L hC => by
      dsimp only [s1l, s2l]
      rw [updateEnv_ne _ _ (by dsimp only [l1]; omega), updateEnv_ne _ _ (by dsimp only [l2]; omega)]
      exact hBase y hy ρ L hC
    refine ⟨fun ρ L hC => evalSub_maxVar_ld s1l s2l ρ L spec.widthTerm fun y hy => hBl y (by omega) ρ L hC, fun
      sq => ?_⟩
    set s1lq := updateEnv s1l (l1 + 1) sq; set s2lq := updateEnv s2l (l2 + 1) sq
    have hBlq : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
        (s1lq y).evalLen ρ L = (s2lq y).evalLen ρ L := fun y hy ρ L hC => by
      dsimp only [s1lq, s2lq]
      rw [updateEnv_ne _ _ (by dsimp only [l1]; omega), updateEnv_ne _ _ (by dsimp only [l2]; omega)]
      exact hBl y hy ρ L hC
    have hx' : ∀ ρ L, satArithList [] ρ L → evalSub s1lq ρ L (.var x) = evalSub s2lq ρ L s := fun ρ L _ => by
      rw [evalSub_upd2_fresh_id l2 (l2 + 1) (t := s) (by dsimp only [l2]; omega) (by dsimp only [l2]; omega) ]
      dsimp only [s1lq, s1l, s1, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [l1, NumTerm.maxVar]; omega), updateEnv_ne _ _
        (by dsimp only [l1, NumTerm.maxVar]; omega) , updateEnv_same]
    have hl' : ∀ ρ L, satArithList [] ρ L → evalSub s1lq ρ L (.var l1) = evalSub s2lq ρ L (.var l2) :=
      fun ρ L _ => by
        dsimp only [s1lq, s2lq, s1l, s2l, evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same]
    have hq' : ∀ ρ L, satArithList [] ρ L →
        evalSub s1lq ρ L (.var (l1 + 1)) = evalSub s2lq ρ L (.var (l2 + 1)) := fun ρ L _ => by
      dsimp only [s1lq, s2lq, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ (ldagStepEx_shape spec R s1lq s2lq (.var x) s (.var l1) (.var l2)
      (.var (l1 + 1)) (.var (l2 + 1)) (l1 + 2) (l2 + 2) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)
      (by dsimp +zetaDelta only [NumTerm.maxVar]; omega) (by dsimp +zetaDelta only [notOcc, NumTerm.maxVar]; omega)
      (notOcc_of_lt (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)) (by dsimp only [notOcc]; omega)
      (by dsimp only [notOcc]; omega) (by dsimp only [notOcc]; omega) (by dsimp only [notOcc]; omega) hBlq hx' hl'
      hq')
    have hV' := evalSub_maxVar_ld s1lq s2lq ρ L spec.lenTerm fun y hy => hBlq y
      (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
    have hW' := evalSub_maxVar_ld s1lq s2lq ρ L spec.widthTerm fun y hy => hBlq y (by omega) ρ L hC
    have hxe := hx' ρ L hC; have hle := hl' ρ L hC; have hqe := hq' ρ L hC
    dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV' hW' hxe hle hqe ⊢
    rw [hV', hW', hxe, hle, hqe]

private def v0_ldag_inv_use_zeroAbove (spec : LayeredDagSpec) (R : Nat) (dTerm lTerm qTerm : NumTerm) : V0ExtProof
  [ldagInvZeroAbove spec R dTerm, .lt lTerm (.add spec.layersTerm .one), .lt dTerm lTerm, .lt qTerm spec.widthTerm]
      [.neg (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm qTerm)) R)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le; let lv := max spec.baseVar dTerm.maxVar + 1
  let qv := lv + 1; let qf := max spec.baseVar (max dTerm.maxVar lTerm.maxVar) + 1
  let allQf := SigmaB0Form.bAll qf spec.widthTerm (.neg (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm
    (.var qf))) R))
  let goal := SigmaB0Form.neg (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm qTerm)) R)
  refine v0BAllUse lv (.add spec.layersTerm .one) lTerm (.imp (.lt dTerm (.var lv)) (.bAll qv spec.widthTerm (.neg
    (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx (.var lv) (.var qv))) R)))) (.imp (.lt dTerm lTerm) allQf)
    (sameShape_imp (fun ρ L _ => by
        have hd := evalSub_upd1_fresh lv (t := dTerm) (by dsimp only [lv]; omega) lTerm ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hd ⊢; rw [hd, updateEnv_same])
      ⟨fun ρ L _ => evalSub_upd1_fresh lv (t := spec.widthTerm) (by dsimp only [lv]; omega) lTerm ρ L,
       fun sq => ⟨rfl, fun ρ L _ => by
        have hd1 := evalSub_upd2_fresh_id lv qv (t := dTerm) (by dsimp only [lv]; omega)
          (by dsimp only [qv, lv]; omega) lTerm sq ρ L
        have hV1 := evalSub_upd2_fresh_id lv qv (t := spec.lenTerm)
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, lv]; omega)
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv, lv]; omega) lTerm sq ρ L
        have hW1 := evalSub_upd2_fresh_id lv qv (t := spec.widthTerm) (by dsimp only [lv]; omega)
          (by dsimp only [qv, lv]; omega) lTerm sq ρ L
        have hd2 := evalSub_upd1_fresh qf (t := dTerm) (by dsimp only [qf]; omega) sq ρ L
        have hV2 := evalSub_upd1_fresh qf (t := spec.lenTerm)
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qf]; omega) sq ρ L
        have hl2 := evalSub_upd1_fresh qf (t := lTerm) (by dsimp only [qf]; omega) sq ρ L
        have hW2 := evalSub_upd1_fresh qf (t := spec.widthTerm) (by dsimp only [qf]; omega) sq ρ L
        dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hd1 hV1 hW1 hd2 hV2 hl2 hW2 ⊢
        rw [hd1, hV1, hW1, hd2, hV2, hl2, hW2, updateEnv_ne _ _ (by dsimp only [qv, lv]; omega), updateEnv_same,
          updateEnv_same, updateEnv_same]⟩⟩)
    (v0W (.ax (.lt lTerm (.add spec.layersTerm .one))) (by v0m) (by v0m)) ?_
  refine v0Cut1 allQf (v0ImpElim (.lt dTerm lTerm) allQf
    (v0W (.ax (.imp (.lt dTerm lTerm) allQf)) (by v0m) (by v0m)) (v0W (.ax (.lt dTerm lTerm)) (by v0m) (by v0m)) )
    ?_
  exact v0BAllUse qf spec.widthTerm qTerm (.neg (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx lTerm (.var
    qf))) R)) goal
    ⟨rfl, fun ρ L _ => by
      have hd := evalSub_upd1_fresh qf (t := dTerm) (by dsimp only [qf]; omega) qTerm ρ L
      have hV := evalSub_upd1_fresh qf (t := spec.lenTerm)
        (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qf]; omega) qTerm ρ L
      have hl' := evalSub_upd1_fresh qf (t := lTerm) (by dsimp only [qf]; omega) qTerm ρ L
      have hW := evalSub_upd1_fresh qf (t := spec.widthTerm) (by dsimp only [qf]; omega) qTerm ρ L
      dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hd hV hl' hW ⊢
      rw [hd, hV, hl', hW, updateEnv_same]⟩
    (v0W (.ax (.lt qTerm spec.widthTerm)) (by v0m) (by v0m))
    (v0W (.ax goal) (by v0m) (by v0m))

private def v0_ldag_inv_use_base (spec : LayeredDagSpec) (R : Nat) (dTerm qTerm : NumTerm) : V0ExtProof [ldagInvBase
  spec R dTerm, .lt qTerm spec.widthTerm]
      [(SigmaB0Form.mem (.add (.mul dTerm spec.lenTerm) qTerm) R).iff (.eq qTerm .zero)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le; let qv := max spec.baseVar dTerm.maxVar + 1
  let goal := (SigmaB0Form.mem (.add (.mul dTerm spec.lenTerm) qTerm) R).iff (.eq qTerm .zero)
  exact v0BAllUse qv spec.widthTerm qTerm ((SigmaB0Form.mem (.add (.mul dTerm spec.lenTerm) (.var qv)) R).iff (.eq
    (.var qv) .zero)) goal
    (sameShape_iff ⟨rfl, fun ρ L _ => by
        have hd := evalSub_upd1_fresh qv (t := dTerm) (by dsimp only [qv]; omega) qTerm ρ L
        have hV := evalSub_upd1_fresh qv (t := spec.lenTerm)
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv]; omega) qTerm ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hd hV ⊢; rw [hd, hV, updateEnv_same]⟩
      (fun ρ L _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]))
    (v0W (.ax (.lt qTerm spec.widthTerm)) (by v0m) (by v0m))
    (v0W (.ax goal) (by v0m) (by v0m))

private def v0_ldag_inv_use_step (spec : LayeredDagSpec) (R : Nat) (dTerm lTerm qTerm : NumTerm) (pVar : Nat) (hpVar
  : max spec.baseVar (max dTerm.maxVar (max lTerm.maxVar qTerm.maxVar)) < pVar) : V0ExtProof [ldagInvStep spec R
  dTerm, .lt lTerm dTerm, .lt qTerm spec.widthTerm] [(SigmaB0Form.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx
  (.add lTerm .one) qTerm)) R).iff
        (ldagStepEx spec R dTerm lTerm qTerm pVar)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le; let lv := max spec.baseVar dTerm.maxVar + 1
  let qv := lv + 1; let pv := qv + 1
  let qf := max spec.baseVar (max dTerm.maxVar (max lTerm.maxVar (max qTerm.maxVar pVar))) + 1
  let midBody := (SigmaB0Form.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx (.add lTerm .one) (.var qf))) R).iff
    (ldagStepEx spec R dTerm lTerm (.var qf) (qf + 1))
  let mid := SigmaB0Form.bAll qf spec.widthTerm midBody
  let goal := (SigmaB0Form.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx (.add lTerm .one) qTerm)) R).iff
    (ldagStepEx spec R dTerm lTerm qTerm pVar)
  refine v0BAllUse lv dTerm lTerm (.bAll qv spec.widthTerm (.iff (.mem (.add (.mul dTerm spec.lenTerm) (spec.nodeIdx
    (.add (.var lv) .one) (.var qv))) R) (ldagStepEx spec R dTerm (.var lv) (.var qv) pv))) mid ⟨fun ρ L _ =>
    evalSub_upd1_fresh lv (t := spec.widthTerm) (by dsimp only [lv]; omega) lTerm ρ L, fun sq => ?_⟩
    (v0W (.ax (.lt lTerm dTerm)) (by v0m) (by v0m)) ?_
  · set s1 := updateEnv (updateEnv NumTerm.var lv lTerm) qv sq; set s2 := updateEnv NumTerm.var qf sq
    have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
        (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
      dsimp only [s1, s2]
      simp only [updateEnv_ne _ _ (show y ≠ qv by dsimp only [qv, lv]; omega), updateEnv_ne _ _
        (show y ≠ lv by dsimp only [lv]; omega) , updateEnv_ne _ _ (show y ≠ qf by dsimp only [qf]; omega) ]
    have hd : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L dTerm = evalSub s2 ρ L dTerm := fun ρ L _ => by
      rw [evalSub_upd2_fresh_id lv qv (t := dTerm) (by dsimp only [lv]; omega) (by dsimp only [qv, lv]; omega) ,
        evalSub_upd1_fresh qf (t := dTerm) (by dsimp only [qf]; omega) ]
    have hl : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var lv) = evalSub s2 ρ L lTerm := fun ρ L _ => by
      rw [evalSub_upd1_fresh qf (t := lTerm) (by dsimp only [qf]; omega)]; dsimp only [s1, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [qv, lv]; omega), updateEnv_same]
    have hq : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub s2 ρ L (.var qf) :=
      fun ρ L _ => by dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ (ldagStepEx_shape spec R s1 s2 dTerm dTerm (.var lv) lTerm (.var
      qv) (.var qf) pv (qf + 1) (by dsimp +zetaDelta only []; omega) (by dsimp +zetaDelta only []; omega)
      (notOcc_of_lt (by dsimp +zetaDelta only []; omega)) (notOcc_of_lt (by dsimp +zetaDelta only []; omega))
      (by dsimp +zetaDelta only [notOcc]; omega) (notOcc_of_lt (by dsimp +zetaDelta only []; omega))
      (by dsimp +zetaDelta only [notOcc]; omega) (by dsimp +zetaDelta only [notOcc]; omega) hB hd hl hq)
    have hV := evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hB y
      (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
    have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
    have hde := hd ρ L hC; have hle := hl ρ L hC; have hqe := hq ρ L hC
    dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV hW hde hle hqe ⊢; rw [hV, hW, hde, hle, hqe]
  · refine v0BAllUse qf spec.widthTerm qTerm midBody goal ?_
      (v0W (.ax (.lt qTerm spec.widthTerm)) (by v0m) (by v0m)) (v0W (.ax goal) (by v0m) (by v0m))
    set s1 := updateEnv NumTerm.var qf qTerm; have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
        (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
      dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp only [qf]; omega)]
    have hd : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm :=
      fun ρ L _ => evalSub_upd1_fresh qf (t := dTerm) (by dsimp only [qf]; omega) qTerm ρ L
    have hl : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L lTerm = evalSub NumTerm.var ρ L lTerm :=
      fun ρ L _ => evalSub_upd1_fresh qf (t := lTerm) (by dsimp only [qf]; omega) qTerm ρ L
    have hq : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qf) = evalSub NumTerm.var ρ L qTerm :=
      fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
    refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ (ldagStepEx_shape spec R s1 NumTerm.var dTerm dTerm lTerm lTerm
      (.var qf) qTerm (qf + 1) pVar (by dsimp +zetaDelta only []; omega) (by omega)
      (notOcc_of_lt (by dsimp +zetaDelta only []; omega)) (notOcc_of_lt (by omega))
      (notOcc_of_lt (by dsimp +zetaDelta only []; omega)) (notOcc_of_lt (by omega)) (by dsimp only [notOcc]; omega)
      (notOcc_of_lt (by omega)) hB hd hl hq)
    have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hB y
      (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
    have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
    have hde := hd ρ L hC; have hle := hl ρ L hC; have hqe := hq ρ L hC
    dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV hW hde hle hqe ⊢; rw [hV, hW, hde, hle, hqe]

private def v0_ldag_inv_base (spec : LayeredDagSpec) (E R idxVar : Nat) : V0ExtProof [ldagCompE spec E idxVar,
  connForm E R spec.lenTerm spec.layersTerm]
      [.imp (.le .zero spec.layersTerm) (ldagInv spec R .zero)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le; refine v0ImpR _ _ (.andR _ _ ?_ (.andR _ _ ?_ ?_))
  · let lv := max spec.baseVar NumTerm.zero.maxVar + 1; let qv := lv + 1
    refine ldBAllIntroBnd lv (.add spec.layersTerm .one) (.imp (.lt .zero (.var lv)) (.bAll qv spec.widthTerm (.neg
      (.mem (.add (.mul .zero spec.lenTerm) (spec.nodeIdx (.var lv) (.var qv))) R)))) qv (fun l => .imp (.lt .zero
      (.var l)) (.bAll qv spec.widthTerm (.neg (.mem (.add (.mul .zero spec.lenTerm) (spec.nodeIdx (.var l) (.var
      qv))) R)))) (fun l hl => sameShape_imp
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl) ⟨fun ρ L _ =>
      evalSub_upd1_fresh lv (t := spec.widthTerm) (by dsimp only [lv]; omega) (.var l) ρ L,
         fun sq => ⟨rfl, fun ρ L _ => by
          have hV1 := evalSub_upd2_fresh_id lv qv (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, lv]; omega)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv, lv]; omega) (.var l) sq ρ L
          have hW1 := evalSub_upd2_fresh_id lv qv (t := spec.widthTerm) (by dsimp only [lv]; omega)
            (by dsimp only [qv, lv]; omega) (.var l) sq ρ L
          have hV2 := evalSub_upd1_fresh qv (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv, lv]; omega) sq ρ L
          have hW2 := evalSub_upd1_fresh qv (t := spec.widthTerm) (by dsimp only [qv, lv]; omega) sq ρ L
          dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV1 hW1 hV2 hW2 ⊢
          rw [hV1, hW1, hV2, hW2, updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega), updateEnv_same,
            updateEnv_ne _ _ (Nat.ne_of_gt hl), updateEnv_same, updateEnv_same]⟩⟩)
      fun l hl => v0ImpR _ _ (ldBAllIntroBnd qv spec.widthTerm (.neg (.mem (.add (.mul .zero spec.lenTerm)
        (spec.nodeIdx (.var l) (.var qv))) R)) l (fun q => .neg (.mem (.add (.mul .zero spec.lenTerm) (spec.nodeIdx
        (.var l) (.var q))) R))
        (fun q hq => ⟨rfl, fun ρ L _ => by
          have hV := evalSub_upd1_fresh qv (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv, lv]; omega) (.var q) ρ L
          have hW := evalSub_upd1_fresh qv (t := spec.widthTerm) (by dsimp only [qv, lv]; omega) (.var q) ρ L
          dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV hW ⊢
          rw [hV, hW, updateEnv_ne _ _ (Nat.ne_of_gt hl), updateEnv_same]; rfl⟩)
        fun q _ => .negR _ ?_)
    let vT := spec.nodeIdx (.var l) (.var q)
    refine v0Cut1 (.lt vT spec.lenTerm) (v0A2 (.lt (.var l) (.add spec.layersTerm .one)) (.lt (.var q)
      spec.widthTerm) (.lt vT spec.lenTerm)
        rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, vT, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 h2 ⊢
          have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
            (show ρ l + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega) ?_
    refine v0Cut1 (.mem vT R) (v0MemTransfer R (.add (.mul .zero spec.lenTerm) vT) vT
        (v0ATrue (.eq (.add (.mul .zero spec.lenTerm) vT) vT) rfl fun _ _ => by
          dsimp only [satArithAtomP, NumTerm.evalLen]; simp)
        (v0W (.ax (.mem (.add (.mul .zero spec.lenTerm) vT) R)) (by v0m) (by v0m))) ?_
    refine v0Cut1 (.eq vT .zero) (ldIffMP _ _
      (v0W (ld_conn_base E R spec.lenTerm spec.layersTerm vT) (by v0m) (by v0m))
      (v0W (.ax (.mem vT R)) (by v0m) (by v0m)) ) ?_
    exact v0ABot3 (.eq vT .zero) (.lt .zero (.var l)) (.lt (.var q) spec.widthTerm)
      rfl rfl rfl fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, vT, LayeredDagSpec.nodeIdx, NumTerm.evalLen] at h1 h2 h3
        have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L) (show 1 ≤ ρ l by omega)
        rw [Nat.one_mul] at hm; omega
  · let qv := max spec.baseVar NumTerm.zero.maxVar + 1
    refine ldBAllIntroBnd qv spec.widthTerm ((SigmaB0Form.mem (.add (.mul .zero spec.lenTerm) (.var qv)) R).iff (.eq
      (.var qv) .zero)) qv (fun q => (SigmaB0Form.mem (.add (.mul .zero spec.lenTerm) (.var q)) R).iff (.eq (.var q)
      .zero))
      (fun q _ => sameShape_iff ⟨rfl, fun ρ L _ => by
          have hV := evalSub_upd1_fresh qv (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv]; omega) (.var q) ρ L
          dsimp only [evalSub, NumTerm.evalLen] at hV ⊢; rw [hV, updateEnv_same]; rfl⟩
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun q _ => ?_
    refine v0Cut1 (.lt (.var q) spec.lenTerm)
      (v0A1 (.lt (.var q) spec.widthTerm) (.lt (.var q) spec.lenTerm) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 ⊢
        have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
          (show 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
        rw [Nat.one_mul] at hm; omega) ?_
    refine v0Cut1 ((SigmaB0Form.mem (.var q) R).iff (.eq (.var q) .zero))
      (v0W (ld_conn_base E R spec.lenTerm spec.layersTerm (.var q)) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem (.add (.mul .zero spec.lenTerm) (.var q)) R).iff (.mem (.var q) R)) (v0Cut1 (.eq
      (.add (.mul .zero spec.lenTerm) (.var q)) (.var q))
        (v0ATrue (.eq (.add (.mul .zero spec.lenTerm) (.var q)) (.var q)) rfl fun _ _ => by
          dsimp only [satArithAtomP, NumTerm.evalLen]; omega)
        (v0W (v0_memCong_iff (.add (.mul .zero spec.lenTerm) (.var q)) (.var q) R) (by v0m) (by v0m))) ?_
    exact v0W (v0IffTrans _ (.mem (.var q) R) (.eq (.var q) .zero)) (by v0m) (by v0m)
  · let lv := max spec.baseVar NumTerm.zero.maxVar + 1; let qv := lv + 1; let pv := qv + 1
    refine ldBAllIntroBnd lv .zero (.bAll qv spec.widthTerm (.iff (.mem (.add (.mul .zero spec.lenTerm)
      (spec.nodeIdx (.add (.var lv) .one) (.var qv))) R) (ldagStepEx spec R .zero (.var lv) (.var qv) pv))) pv (fun
      l => .bAll qv spec.widthTerm (.iff (.mem (.add (.mul .zero spec.lenTerm) (spec.nodeIdx (.add (.var l) .one)
      (.var qv))) R) (ldagStepEx spec R .zero (.var l) (.var qv) pv))) (fun l hl => ⟨fun ρ L _ => evalSub_upd1_fresh
      lv (t := spec.widthTerm) (by dsimp only [lv]; omega) (.var l) ρ L,
       fun sq => by
        set s1 := updateEnv (updateEnv NumTerm.var lv (.var l)) qv sq; set s2 := updateEnv NumTerm.var qv sq
        have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
            (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
          dsimp only [s1, s2]
          simp only [updateEnv_ne _ _ (show y ≠ qv by dsimp only [qv, lv]; omega), updateEnv_ne _ _
            (show y ≠ lv by dsimp only [lv]; omega) ]
        have hl' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var lv) = evalSub s2 ρ L (.var l) :=
          fun ρ L _ => by
            dsimp only [s1, s2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega), updateEnv_same, updateEnv_ne _ _
              (by dsimp +zetaDelta only [] at hl ⊢; omega) ]
        have hq' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub s2 ρ L (.var qv) :=
          fun ρ L _ => by dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ (ldagStepEx_shape spec R s1 s2 .zero .zero (.var lv) (.var l)
          (.var qv) (.var qv) pv pv (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)
          (by dsimp +zetaDelta only [NumTerm.maxVar]; omega) trivial trivial
          (by dsimp +zetaDelta only [notOcc]; omega) (Nat.ne_of_gt hl) (by dsimp +zetaDelta only [notOcc]; omega)
          (by dsimp +zetaDelta only [notOcc]; omega) hB (fun _ _ _ => rfl) hl' hq')
        have hV := evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hB y
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
        have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
        have hle := hl' ρ L hC; have hqe := hq' ρ L hC
        dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV hW hle hqe ⊢
        rw [hV, hW, hle, hqe]⟩)
      fun l _ => v0ABot1 (.lt (.var l) .zero) rfl fun _ _ h => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h; omega

private def v0_ldag_inv_freeze (spec : LayeredDagSpec) (E R idxVar : Nat) (hidx : spec.baseVar + 3 < idxVar) (z :
  Nat) (hz : spec.baseVar < z) (jTerm qTerm : NumTerm) : V0ExtProof [ldagCompE spec E idxVar, connForm E R
  spec.lenTerm spec.layersTerm, ldagInv spec R (.var z), .lt (.var z) spec.layersTerm, .lt jTerm (.add (.var z)
  .one), .lt qTerm spec.widthTerm] [(SigmaB0Form.mem (.add (.mul (.add (.var z) .one) spec.lenTerm) (spec.nodeIdx
  jTerm qTerm)) R).iff
        (.mem (.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx jTerm qTerm)) R)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le
  refine v0Cut1 (ldagInvStep spec R (.var z)) (v0W (.andL₂ _ _ (.andL₂ _ _ (.ax (ldagInvStep spec R (.var z)))))
    (by dsimp only [ldagInv]; v0m) (by v0m) ) ?_
  refine v0ArithOr (.eq jTerm .zero) (.lt .zero jTerm) rfl rfl
    (fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]
      by_cases h0 : jTerm.evalLen ρ L = 0
      · left; exact decide_eq_true h0
      · right; exact decide_eq_true (by omega)) ?_ ?_
  · -- jTerm = 0: reduce via v0_ldag_bfs_zero
    let a1 := NumTerm.add (.mul (.add (.var z) .one) spec.lenTerm) (spec.nodeIdx jTerm qTerm)
    let a2 := NumTerm.add (.mul (.add (.var z) .one) spec.lenTerm) qTerm
    let b1 := NumTerm.add (.mul (.var z) spec.lenTerm) qTerm
    let b2 := NumTerm.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx jTerm qTerm)
    refine v0Cut1 (.eq a1 a2) (v0A1 (.eq jTerm .zero) (.eq a1 a2) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, a1, a2, LayeredDagSpec.nodeIdx, NumTerm.evalLen] at h1 ⊢; rw [h1]; simp) ?_
    refine v0Cut1 (.eq b1 b2) (v0A1 (.eq jTerm .zero) (.eq b1 b2) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, b1, b2, LayeredDagSpec.nodeIdx, NumTerm.evalLen] at h1 ⊢; rw [h1]; simp) ?_
    refine v0Cut1 ((SigmaB0Form.mem a1 R).iff (.mem a2 R)) (v0W (v0_memCong_iff a1 a2 R) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem a2 R).iff (.mem b1 R))
      (v0W (v0_ldag_bfs_zero spec E R idxVar hidx (.var z) qTerm) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem b1 R).iff (.mem b2 R)) (v0W (v0_memCong_iff b1 b2 R) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [.mem a1 R, .mem a2 R, .mem b1 R, .mem b2 R]) 4 [.iff (.atom 0) (.atom 1), .iff
      (.atom 1) (.atom 2), .iff (.atom 2) (.atom 3)] [.iff (.atom 0) (.atom 3)] rfl) (by v0m) (by v0m)
  · -- 0 < jTerm: write jTerm = 1 + j', use v0_ldag_bfs_succ + ldagInvStep
    refine v0SubElim .one jTerm (max spec.baseVar (max z (max jTerm.maxVar qTerm.maxVar)))
      (v0A1 (.lt .zero jTerm) (.le .one jTerm) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) fun jp hjp => ?_
    refine v0Cut1 (.lt (.var jp) (.var z)) (v0A2 (.eq jTerm (.add .one (.var jp))) (.lt jTerm (.add (.var z) .one))
        (.lt (.var jp) (.var z)) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    refine v0Cut1 (.lt (.var jp) spec.layersTerm) (v0A2 (.lt (.var jp) (.var z)) (.lt (.var z) spec.layersTerm)
        (.lt (.var jp) spec.layersTerm) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    let pVar := jp + 1
    have hpVar : max spec.baseVar (max (NumTerm.var z).maxVar (max (NumTerm.var jp).maxVar qTerm.maxVar)) < pVar := by
      dsimp only [pVar, NumTerm.maxVar] at hjp ⊢; omega
    let vP := spec.nodeIdx (.add (.var jp) .one) qTerm
    let a1 := NumTerm.add (.mul (.add (.var z) .one) spec.lenTerm) (spec.nodeIdx jTerm qTerm)
    let a2 := NumTerm.add (.mul (.add (.var z) .one) spec.lenTerm) vP
    let b1 := NumTerm.add (.mul (.var z) spec.lenTerm) vP
    let b2 := NumTerm.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx jTerm qTerm)
    let exP := ldagStepEx spec R (.var z) (.var jp) qTerm pVar
    refine v0Cut1 (.eq a1 a2) (v0A1 (.eq jTerm (.add .one (.var jp))) (.eq a1 a2) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, a1, a2, vP, LayeredDagSpec.nodeIdx, NumTerm.evalLen] at h1 ⊢
        rw [h1, Nat.add_comm 1 (ρ jp)]) ?_
    refine v0Cut1 (.eq b1 b2) (v0A1 (.eq jTerm (.add .one (.var jp))) (.eq b1 b2) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, b1, b2, vP, LayeredDagSpec.nodeIdx, NumTerm.evalLen] at h1 ⊢
        rw [h1, Nat.add_comm 1 (ρ jp)]) ?_
    refine v0Cut1 ((SigmaB0Form.mem a1 R).iff (.mem a2 R)) (v0W (v0_memCong_iff a1 a2 R) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem a2 R).iff (.or (.mem b1 R) exP))
      (v0W (v0_ldag_bfs_succ spec E R idxVar hidx (.var z) (.var jp) qTerm pVar hpVar) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem b1 R).iff exP)
      (v0W (v0_ldag_inv_use_step spec R (.var z) (.var jp) qTerm pVar hpVar) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem b1 R).iff (.mem b2 R)) (v0W (v0_memCong_iff b1 b2 R) (by v0m) (by v0m)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [.mem a1 R, .mem a2 R, .mem b1 R, .mem b2 R, exP]) 5 [.iff (.atom 0) (.atom 1),
      .iff (.atom 1) (.or (.atom 2) (.atom 4)), .iff (.atom 2) (.atom 4), .iff (.atom 2) (.atom 3)] [.iff (.atom 0)
      (.atom 3)] rfl) (by v0m) (by v0m)

private def v0_ldag_inv_step (spec : LayeredDagSpec) (E R idxVar : Nat) (hidx : spec.baseVar + 3 < idxVar) (z : Nat)
  (hz : spec.baseVar < z) : V0ExtProof [.imp (.le (.var z) spec.layersTerm) (ldagInv spec R (.var z)), ldagCompE
  spec E idxVar, connForm E R spec.lenTerm spec.layersTerm]
      [.imp (.le (.add (.var z) .one) spec.layersTerm) (ldagInv spec R (.add (.var z) .one))] := by
  have hLl := spec.layers_le; have hWl := spec.width_le; let z1 := NumTerm.add (.var z) .one; refine v0ImpR _ _ ?_
  refine v0Cut1 (.le (.var z) spec.layersTerm)
    (v0A1 (.le z1 spec.layersTerm) (.le (.var z) spec.layersTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, z1, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0Cut1 (.lt (.var z) spec.layersTerm)
    (v0A1 (.le z1 spec.layersTerm) (.lt (.var z) spec.layersTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, z1, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0Cut1 (ldagInv spec R (.var z)) (v0ImpElim (.le (.var z) spec.layersTerm) (ldagInv spec R (.var z))
    (v0W (.ax (.imp (.le (.var z) spec.layersTerm) (ldagInv spec R (.var z)))) (by v0m) (by v0m))
    (v0W (.ax (.le (.var z) spec.layersTerm)) (by v0m) (by v0m)) ) ?_
  refine .andR _ _ ?_ (.andR _ _ ?_ ?_)
  · -- Clause 1: ldagInvZeroAbove at z + 1
    let lv := max spec.baseVar z1.maxVar + 1; let qv := lv + 1
    refine ldBAllIntroBnd lv (.add spec.layersTerm .one) (.imp (.lt z1 (.var lv)) (.bAll qv spec.widthTerm (.neg
      (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var lv) (.var qv))) R)))) qv (fun l => .imp (.lt z1 (.var
      l)) (.bAll qv spec.widthTerm (.neg (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var l) (.var qv))) R))))
      (fun l hl => sameShape_imp
        (fun ρ L _ => by
          dsimp only [z1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [lv, z1, NumTerm.maxVar]; omega), updateEnv_same]; rfl)
        ⟨fun ρ L _ => evalSub_upd1_fresh lv (t := spec.widthTerm) (by dsimp only [lv]; omega) (.var l) ρ L,
         fun sq => ⟨rfl, fun ρ L _ => by
          have hz1 := evalSub_upd2_fresh_id lv qv (t := z1) (by dsimp only [lv]; omega)
            (by dsimp only [qv, lv]; omega) (.var l) sq ρ L
          have hV1 := evalSub_upd2_fresh_id lv qv (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, lv]; omega)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv, lv]; omega) (.var l) sq ρ L
          have hW1 := evalSub_upd2_fresh_id lv qv (t := spec.widthTerm) (by dsimp only [lv]; omega)
            (by dsimp only [qv, lv]; omega) (.var l) sq ρ L
          have hz2 := evalSub_upd1_fresh qv (t := z1) (by dsimp only [qv, lv]; omega) sq ρ L
          have hV2 := evalSub_upd1_fresh qv (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv, lv]; omega) sq ρ L
          have hW2 := evalSub_upd1_fresh qv (t := spec.widthTerm) (by dsimp only [qv, lv]; omega) sq ρ L
          dsimp only [z1, LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hz1 hV1 hW1 hz2 hV2 hW2 ⊢
          rw [hz1, hV1, hW1, hz2, hV2, hW2, updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega), updateEnv_same,
            updateEnv_ne _ _ (Nat.ne_of_gt hl), updateEnv_same, updateEnv_same]⟩⟩)
      fun l hl => v0ImpR _ _ (ldBAllIntroBnd qv spec.widthTerm (.neg (.mem (.add (.mul z1 spec.lenTerm)
        (spec.nodeIdx (.var l) (.var qv))) R)) l (fun q => .neg (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx
        (.var l) (.var q))) R))
        (fun q hq => ⟨rfl, fun ρ L _ => by
          have hV := evalSub_upd1_fresh qv (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv, lv]; omega) (.var q) ρ L
          have hW := evalSub_upd1_fresh qv (t := spec.widthTerm) (by dsimp only [qv, lv]; omega) (.var q) ρ L
          dsimp only [z1, LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV hW ⊢
          rw [hV, hW, updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar]; omega), updateEnv_ne _ _
            (Nat.ne_of_gt hl), updateEnv_same]; rfl⟩)
        fun q hq => .negR _ ?_)
    refine v0SubElim .one (.var l) (max z q)
      (v0A1 (.lt z1 (.var l)) (.le .one (.var l)) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, z1, NumTerm.evalLen] at h1 ⊢; omega) fun lp hlp => ?_
    refine v0Cut1 (.lt (.var lp) spec.layersTerm) (v0A2 (.eq (.var l) (.add .one (.var lp))) (.lt (.var l) (.add
      spec.layersTerm .one))
        (.lt (.var lp) spec.layersTerm) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    refine v0Cut1 (.lt (.var z) (.var lp)) (v0A2 (.eq (.var l) (.add .one (.var lp))) (.lt z1 (.var l))
        (.lt (.var z) (.var lp)) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
    refine v0Cut1 (.lt (.var z) (.add (.var lp) .one))
      (v0A1 (.lt (.var z) (.var lp)) (.lt (.var z) (.add (.var lp) .one)) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
    refine v0Cut1 (.lt (.add (.var lp) .one) (.add spec.layersTerm .one)) (v0A1 (.lt (.var lp) spec.layersTerm) (.lt
      (.add (.var lp) .one) (.add spec.layersTerm .one))
        rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
    refine v0Cut1 (.lt (.var lp) (.add spec.layersTerm .one)) (v0A1 (.lt (.var lp) spec.layersTerm) (.lt (.var lp)
      (.add spec.layersTerm .one))
        rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
    let pVar := lp + 1; have hpVar : max spec.baseVar
        (max (NumTerm.var z).maxVar (max (NumTerm.var lp).maxVar (NumTerm.var q).maxVar)) < pVar := by
      have hzq : max z q < lp := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hlp
      dsimp only [pVar, NumTerm.maxVar]; omega
    let vP := spec.nodeIdx (.add (.var lp) .one) (.var q)
    refine v0Cut1 (.mem (.add (.mul z1 spec.lenTerm) vP) R) (v0MemTransfer R (.add (.mul z1 spec.lenTerm)
      (spec.nodeIdx (.var l) (.var q))) (.add (.mul z1 spec.lenTerm) vP) (v0A1 (.eq (.var l) (.add .one (.var lp)))
      (.eq (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var l) (.var q)))
            (.add (.mul z1 spec.lenTerm) vP)) rfl rfl fun ρ L h1 => by
              dsimp only [satArithAtomP, vP, LayeredDagSpec.nodeIdx, NumTerm.evalLen] at h1 ⊢
              rw [h1, Nat.add_comm 1 (ρ lp)])
        (v0W (.ax (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var l) (.var q))) R)) (by v0m) (by v0m))) ?_
    refine v0Cut1 (.or (.mem (.add (.mul (.var z) spec.lenTerm) vP) R) (ldagStepEx spec R (.var z) (.var lp) (.var
      q) pVar)) (ldIffMP _ _ (v0W (v0_ldag_bfs_succ spec E R idxVar hidx (.var z) (.var lp) (.var q) pVar hpVar)
      (by v0m) (by v0m) ) (v0W (.ax (.mem (.add (.mul z1 spec.lenTerm) vP) R)) (by v0m) (by v0m)) ) ?_
    refine v0Cut1 (ldagInvZeroAbove spec R (.var z)) (v0W (.andL₁ _ _ (.ax (ldagInvZeroAbove spec R (.var z))))
      (by dsimp only [ldagInv]; v0m) (by v0m) ) ?_
    refine v0SwapL _ _ (.orL _ _ ?_ ?_)
    · -- First disjunct contradicts ldagInvZeroAbove at lp + 1
      refine v0Cut1 (.neg (.mem (.add (.mul (.var z) spec.lenTerm) vP) R))
        (v0W (v0_ldag_inv_use_zeroAbove spec R (.var z) (.add (.var lp) .one) (.var q)) (by v0m) (by v0m)) (v0W
        (buildV0ExtTT (v0EnvOf [.mem (.add (.mul (.var z) spec.lenTerm) vP) R]) 1 [.atom 0, .neg (.atom 0)] [] rfl)
        (by v0m) (by v0m) )
    · -- Second disjunct contradicts ldagInvZeroAbove at lp
      refine ldBExElimBnd pVar spec.widthTerm (.and (.mem (.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx (.var lp)
        (.var pVar))) R) (spec.step (.var lp) (.var pVar) (.var q))) pVar (fun p => .and (.mem (.add (.mul (.var z)
        spec.lenTerm) (spec.nodeIdx (.var lp) (.var p))) R) (spec.step (.var lp) (.var p) (.var q)))
        (fun p _ => by
          set s1 := updateEnv NumTerm.var pVar (.var p); have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
              (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
            dsimp only [s1]; rw [updateEnv_ne _ _ (by omega)]
          refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ hB
            (fun ρ L _ => by
              dsimp only [s1, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp only [pVar]; omega)]; rfl)
            (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl)⟩
          have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hB y
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
          have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
          dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hV hW ⊢
          rw [hV, hW, updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [pVar]; omega), updateEnv_same]; rfl)
        fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0Cut1 (.neg (.mem (.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx (.var lp) (.var p))) R))
        (v0W (v0_ldag_inv_use_zeroAbove spec R (.var z) (.var lp) (.var p)) (by v0m) (by v0m)) (v0W (buildV0ExtTT
        (v0EnvOf [.mem (.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx (.var lp) (.var p))) R]) 1 [.atom 0, .neg
        (.atom 0)] [] rfl) (by v0m) (by v0m) )
  · -- Clause 2: ldagInvBase at z + 1
    let qv := max spec.baseVar z1.maxVar + 1
    refine ldBAllIntroBnd qv spec.widthTerm ((SigmaB0Form.mem (.add (.mul z1 spec.lenTerm) (.var qv)) R).iff (.eq
      (.var qv) .zero)) qv (fun q => (SigmaB0Form.mem (.add (.mul z1 spec.lenTerm) (.var q)) R).iff (.eq (.var q)
      .zero))
      (fun q _ => sameShape_iff ⟨rfl, fun ρ L _ => by
          have hV := evalSub_upd1_fresh qv (t := spec.lenTerm)
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar, qv]; omega) (.var q) ρ L
          dsimp only [z1, evalSub, NumTerm.evalLen] at hV ⊢
          rw [hV, updateEnv_ne _ _ (by dsimp only [qv, z1, NumTerm.maxVar]; omega), updateEnv_same]; rfl⟩
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun q _ => ?_
    refine v0Cut1 (ldagInvBase spec R (.var z)) (v0W (.andL₂ _ _ (.andL₁ _ _ (.ax (ldagInvBase spec R (.var z)))))
      (by dsimp only [ldagInv]; v0m) (by v0m) ) ?_
    refine v0Cut1 ((SigmaB0Form.mem (.add (.mul z1 spec.lenTerm) (.var q)) R).iff (.mem (.add (.mul (.var z)
      spec.lenTerm) (.var q)) R)) (v0W (v0_ldag_bfs_zero spec E R idxVar hidx (.var z) (.var q)) (by v0m) (by v0m))
      ?_
    refine v0Cut1 ((SigmaB0Form.mem (.add (.mul (.var z) spec.lenTerm) (.var q)) R).iff (.eq (.var q) .zero))
      (v0W (v0_ldag_inv_use_base spec R (.var z) (.var q)) (by v0m) (by v0m)) ?_
    exact v0W (v0IffTrans _ (.mem (.add (.mul (.var z) spec.lenTerm) (.var q)) R) (.eq (.var q) .zero)) (by v0m)
      (by v0m)
  · -- Clause 3: ldagInvStep at z + 1
    let lv := max spec.baseVar z1.maxVar + 1; let qv := lv + 1; let pv := qv + 1
    refine ldBAllIntroBnd lv z1 (.bAll qv spec.widthTerm (.iff (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx
      (.add (.var lv) .one) (.var qv))) R) (ldagStepEx spec R z1 (.var lv) (.var qv) pv))) pv (fun l => .bAll qv
      spec.widthTerm (.iff (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.add (.var l) .one) (.var qv))) R)
      (ldagStepEx spec R z1 (.var l) (.var qv) pv))) (fun l hl => ⟨fun ρ L _ => evalSub_upd1_fresh lv (t :=
      spec.widthTerm) (by dsimp only [lv]; omega) (.var l) ρ L,
       fun sq => by
        set s1 := updateEnv (updateEnv NumTerm.var lv (.var l)) qv sq; set s2 := updateEnv NumTerm.var qv sq
        have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
            (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
          dsimp only [s1, s2]
          simp only [updateEnv_ne _ _ (show y ≠ qv by dsimp only [qv, lv]; omega), updateEnv_ne _ _
            (show y ≠ lv by dsimp only [lv]; omega) ]
        have hz1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L z1 = evalSub s2 ρ L z1 := fun ρ L _ => by
          rw [evalSub_upd2_fresh_id lv qv (t := z1) (by dsimp only [lv]; omega) (by dsimp only [qv, lv]; omega) ,
            evalSub_upd1_fresh qv (t := z1) (by dsimp only [qv, lv]; omega) ]
        have hl' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var lv) = evalSub s2 ρ L (.var l) :=
          fun ρ L _ => by
            dsimp only [s1, s2, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega), updateEnv_same, updateEnv_ne _ _
              (by dsimp +zetaDelta only [] at hl ⊢; omega) ]
        have hq' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub s2 ρ L (.var qv) :=
          fun ρ L _ => by dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ (ldagStepEx_shape spec R s1 s2 z1 z1 (.var lv) (.var l) (.var
          qv) (.var qv) pv pv (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)
          (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)
          (notOcc_of_lt (by dsimp +zetaDelta only [NumTerm.maxVar]; omega))
          (notOcc_of_lt (by dsimp +zetaDelta only [NumTerm.maxVar]; omega))
          (by dsimp +zetaDelta only [notOcc]; omega) (Nat.ne_of_gt hl) (by dsimp +zetaDelta only [notOcc]; omega)
          (by dsimp +zetaDelta only [notOcc]; omega) hB hz1 hl' hq')
        have hV := evalSub_maxVar_ld s1 s2 ρ L spec.lenTerm fun y hy => hB y
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
        have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
        have hze := hz1 ρ L hC; have hle := hl' ρ L hC; have hqe := hq' ρ L hC
        dsimp only [z1, LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV hW hze hle hqe ⊢
        rw [hV, hW, hze, hle, hqe]⟩)
      fun l hl => ldBAllIntroBnd qv spec.widthTerm ((SigmaB0Form.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx
        (.add (.var l) .one) (.var qv))) R).iff (ldagStepEx spec R z1 (.var l) (.var qv) pv)) (l + 1) (fun q =>
        (SigmaB0Form.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.add (.var l) .one) (.var q))) R).iff
        (ldagStepEx spec R z1 (.var l) (.var q) (l + 1)))
        (fun q hq => by
          set s1 := updateEnv NumTerm.var qv (.var q); have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
              (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
            dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp only [qv, lv]; omega)]
          have hz1 : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L z1 = evalSub NumTerm.var ρ L z1 :=
            fun ρ L _ => evalSub_upd1_fresh qv (t := z1) (by dsimp only [qv, lv]; omega) (.var q) ρ L
          have hl' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var l) = evalSub NumTerm.var ρ L (.var l) :=
            fun ρ L _ => by
              dsimp only [s1, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hl ⊢; omega)]; rfl
          have hq' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub NumTerm.var ρ L (.var q) :=
            fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
          refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ (ldagStepEx_shape spec R s1 NumTerm.var z1 z1 (.var l) (.var
            l) (.var qv) (.var q) pv (l + 1) (by dsimp +zetaDelta only [NumTerm.maxVar]; omega)
            (by dsimp +zetaDelta only [NumTerm.maxVar] at hl ⊢; omega)
            (notOcc_of_lt (by dsimp +zetaDelta only [NumTerm.maxVar]; omega))
            (notOcc_of_lt (by dsimp +zetaDelta only [NumTerm.maxVar] at hl ⊢; omega)) (Nat.ne_of_gt hl)
            (by dsimp only [notOcc]; omega) (by dsimp +zetaDelta only [notOcc]; omega) (Nat.ne_of_gt hq) hB hz1 hl'
            hq')
          have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hB y
            (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
          have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
          have hze := hz1 ρ L hC; have hle := hl' ρ L hC; have hqe := hq' ρ L hC
          dsimp only [z1, LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen] at hV hW hze hle hqe ⊢
          rw [hV, hW, hze, hle, hqe])
        fun q hq => ?_
    -- Prove exP_z1 ↔ exP_z using freeze at layer l (< z + 1)
    let pV := q + 1; have hpV : max spec.baseVar
        (max (NumTerm.var z).maxVar (max (NumTerm.var l).maxVar (NumTerm.var q).maxVar)) < pV := by
      dsimp +zetaDelta only [NumTerm.maxVar] at hl hq ⊢; omega
    let exZ := ldagStepEx spec R (.var z) (.var l) (.var q) pV
    let exZ1 := ldagStepEx spec R z1 (.var l) (.var q) (l + 1)
    have hexEq : V0ExtProof [.lt (.var q) spec.widthTerm, .lt (.var l) z1, ldagInv spec R (.var z), .lt (.var z)
      spec.layersTerm, .le (.var z) spec.layersTerm, .le z1 spec.layersTerm, .imp (.le (.var z) spec.layersTerm)
      (ldagInv spec R (.var z)), ldagCompE spec E idxVar, connForm E R spec.lenTerm spec.layersTerm]
        [exZ1.iff exZ] := by
      have hsh1 : ∀ p : Nat, SameArithShapeEnv [] (updateEnv NumTerm.var (l + 1) (.var p)) NumTerm.var (.and (.mem
        (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var l) (.var (l + 1)))) R) (spec.step (.var l) (.var (l + 1))
        (.var q))) (.and (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R)
              (spec.step (.var l) (.var p) (.var q))) := fun p => by
        set s1 := updateEnv NumTerm.var (l + 1) (.var p); have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
            (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
          dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar] at hl; omega)]
        refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ hB
          (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl)
          (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl) ⟩
        have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hB y
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
        have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
        dsimp only [z1, LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hV hW ⊢
        rw [hV, hW, updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar] at hl; omega), updateEnv_ne _ _
          (by omega) , updateEnv_same]; rfl
      have hsh2 : ∀ p : Nat, SameArithShapeEnv [] (updateEnv NumTerm.var pV (.var p)) NumTerm.var (.and (.mem (.add
        (.mul (.var z) spec.lenTerm) (spec.nodeIdx (.var l) (.var pV))) R) (spec.step (.var l) (.var pV) (.var q)))
        (.and (.mem (.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R)
              (spec.step (.var l) (.var p) (.var q))) := fun p => by
        set s1 := updateEnv NumTerm.var pV (.var p); have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
            (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
          dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar] at hl hq ⊢; omega)]
        refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ hB
          (fun ρ L _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hq ⊢; omega)]; rfl)
          (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          (fun ρ L _ => by
            dsimp only [s1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega)]; rfl)⟩
        have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hB y
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
        have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
        dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hV hW ⊢
        rw [hV, hW, updateEnv_ne _ _ (by dsimp +zetaDelta only [NumTerm.maxVar] at hl hq ⊢; omega), updateEnv_ne _ _
          (by dsimp +zetaDelta only [] at hq ⊢; omega) , updateEnv_same]; rfl
      refine v0IffR _ _ ?_ ?_
      · refine ldBExElimBnd (l + 1) spec.widthTerm (.and (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var l)
          (.var (l + 1)))) R) (spec.step (.var l) (.var (l + 1)) (.var q))) pV (fun p => .and (.mem (.add (.mul z1
          spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R) (spec.step (.var l) (.var p) (.var q))) (fun p _ =>
          hsh1 p) fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0BExWit pV spec.widthTerm (.var p) (.and (.mem (.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx
          (.var l) (.var pV))) R) (spec.step (.var l) (.var pV) (.var q))) (.and (.mem (.add (.mul (.var z)
          spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R) (spec.step (.var l) (.var p) (.var q))) (hsh2 p)
          (v0W (.ax (.lt (.var p) spec.widthTerm)) (by v0m) (by v0m)) (.andR _ _ (ldIffMP _ _
          (v0W (v0_ldag_inv_freeze spec E R idxVar hidx z hz (.var l) (.var p)) (by v0m) (by v0m))
          (v0W (.ax (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R)) (by v0m) (by v0m)) )
          (v0W (.ax (spec.step (.var l) (.var p) (.var q))) (by v0m) (by v0m)) )
      · refine ldBExElimBnd pV spec.widthTerm (.and (.mem (.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx (.var l)
          (.var pV))) R) (spec.step (.var l) (.var pV) (.var q))) pV (fun p => .and (.mem (.add (.mul (.var z)
          spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R) (spec.step (.var l) (.var p) (.var q))) (fun p _ =>
          hsh2 p) fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
        refine v0BExWit (l + 1) spec.widthTerm (.var p) (.and (.mem (.add (.mul z1 spec.lenTerm) (spec.nodeIdx (.var
          l) (.var (l + 1)))) R) (spec.step (.var l) (.var (l + 1)) (.var q))) (.and (.mem (.add (.mul z1
          spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R) (spec.step (.var l) (.var p) (.var q))) (hsh1 p)
          (v0W (.ax (.lt (.var p) spec.widthTerm)) (by v0m) (by v0m)) (.andR _ _ (ldIffMPR _ _
          (v0W (v0_ldag_inv_freeze spec E R idxVar hidx z hz (.var l) (.var p)) (by v0m) (by v0m)) (v0W (.ax (.mem
          (.add (.mul (.var z) spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R)) (by v0m) (by v0m) ))
          (v0W (.ax (spec.step (.var l) (.var p) (.var q))) (by v0m) (by v0m)) )
    refine v0Cut1 (exZ1.iff exZ) hexEq ?_; let vL1 := spec.nodeIdx (.add (.var l) .one) (.var q)
    refine v0ArithOr (.lt (.var l) (.var z)) (.le (.var z) (.var l)) rfl rfl
      (fun ρ _ => by
        dsimp only [satArithAtom, NumTerm.evalLen]
        by_cases hlt : ρ l < ρ z
        · left; exact decide_eq_true hlt
        · right; exact decide_eq_true (by omega)) ?_ ?_
    · -- l < z: freeze at l + 1 < z + 1 and ldagInvStep at l < z
      refine v0Cut1 (.lt (.add (.var l) .one) z1)
        (v0A1 (.lt (.var l) (.var z)) (.lt (.add (.var l) .one) z1) rfl rfl fun ρ L h1 => by
          dsimp only [satArithAtomP, z1, NumTerm.evalLen] at h1 ⊢; omega) ?_
      refine v0Cut1 (ldagInvStep spec R (.var z)) (v0W (.andL₂ _ _ (.andL₂ _ _ (.ax (ldagInvStep spec R (.var z)))))
        (by dsimp only [ldagInv]; v0m) (by v0m) ) ?_
      refine v0Cut1 ((SigmaB0Form.mem (.add (.mul z1 spec.lenTerm) vL1) R).iff (.mem (.add (.mul (.var z)
        spec.lenTerm) vL1) R)) (v0W (v0_ldag_inv_freeze spec E R idxVar hidx z hz (.add (.var l) .one) (.var q))
        (by v0m) (by v0m) ) ?_
      refine v0Cut1 ((SigmaB0Form.mem (.add (.mul (.var z) spec.lenTerm) vL1) R).iff exZ)
        (v0W (v0_ldag_inv_use_step spec R (.var z) (.var l) (.var q) pV hpV) (by v0m) (by v0m)) ?_
      exact v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul z1 spec.lenTerm) vL1) R, .mem (.add (.mul (.var z)
        spec.lenTerm) vL1) R, exZ, exZ1]) 4 [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 3)
        (.atom 2)] [.iff (.atom 0) (.atom 3)] rfl) (by v0m) (by v0m)
    · -- z ≤ l ∧ l < z + 1 ⇒ l = z: use v0_ldag_bfs_succ + ldagInvZeroAbove at z < l + 1
      refine v0Cut1 (.lt (.var l) spec.layersTerm) (v0A2 (.lt (.var l) z1) (.le z1 spec.layersTerm) (.lt (.var l)
        spec.layersTerm)
          rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, z1, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      refine v0Cut1 (.lt (.add (.var l) .one) (.add spec.layersTerm .one)) (v0A1 (.lt (.var l) spec.layersTerm) (.lt
        (.add (.var l) .one) (.add spec.layersTerm .one))
          rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
      refine v0Cut1 (.lt (.var z) (.add (.var l) .one))
        (v0A1 (.le (.var z) (.var l)) (.lt (.var z) (.add (.var l) .one)) rfl rfl fun ρ L h1 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
      refine v0Cut1 (ldagInvZeroAbove spec R (.var z)) (v0W (.andL₁ _ _ (.ax (ldagInvZeroAbove spec R (.var z))))
        (by dsimp only [ldagInv]; v0m) (by v0m) ) ?_
      refine v0Cut1 (.neg (.mem (.add (.mul (.var z) spec.lenTerm) vL1) R)) (v0W (v0_ldag_inv_use_zeroAbove spec R
        (.var z) (.add (.var l) .one) (.var q)) (by v0m) (by v0m) ) ?_
      refine v0Cut1 ((SigmaB0Form.mem (.add (.mul z1 spec.lenTerm) vL1) R).iff (.or (.mem (.add (.mul (.var z)
        spec.lenTerm) vL1) R) exZ)) (v0W (v0_ldag_bfs_succ spec E R idxVar hidx (.var z) (.var l) (.var q) pV hpV)
        (by v0m) (by v0m) ) ?_
      exact v0W (buildV0ExtTT (v0EnvOf [.mem (.add (.mul z1 spec.lenTerm) vL1) R, .mem (.add (.mul (.var z)
        spec.lenTerm) vL1) R, exZ, exZ1]) 4 [.neg (.atom 1), .iff (.atom 0) (.or (.atom 1) (.atom 2)), .iff (.atom
        3) (.atom 2)] [.iff (.atom 0) (.atom 3)] rfl) (by v0m) (by v0m)

private def ldagCompT (spec : LayeredDagSpec) (R T idxVar : Nat) : SigmaB0Form :=
  .bAll idxVar spec.lenTerm (.iff (.mem (.var idxVar) T) (.mem (.add (.mul spec.layersTerm spec.lenTerm) (.var
    idxVar)) R))

private def v0_ldag_compT_use (spec : LayeredDagSpec) (R T idxVar : Nat) (hidx : spec.baseVar < idxVar) (tTerm :
  NumTerm) : V0ExtProof [ldagCompT spec R T idxVar, .lt tTerm spec.lenTerm]
      [(SigmaB0Form.mem tTerm T).iff (.mem (.add (.mul spec.layersTerm spec.lenTerm) tTerm) R)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le
  let goal := (SigmaB0Form.mem tTerm T).iff (.mem (.add (.mul spec.layersTerm spec.lenTerm) tTerm) R)
  exact v0BAllUse idxVar spec.lenTerm tTerm _ goal
    (sameShape_iff ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
      ⟨rfl, fun ρ L _ => by
        have hL := evalSub_upd1_fresh idxVar (t := spec.layersTerm) (by omega) tTerm ρ L
        have hV := evalSub_upd1_fresh idxVar (t := spec.lenTerm)
          (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar]; omega) tTerm ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hL hV ⊢; rw [hL, hV, updateEnv_same]⟩)
    (v0W (.ax (.lt tTerm spec.lenTerm)) (by v0m) (by v0m))
    (v0W (.ax goal) (by v0m) (by v0m))

private def v0_ldag_derive (spec : LayeredDagSpec) (E R T idxE idxT : Nat) (hE : spec.baseVar + 3 < idxE) (hT :
  spec.baseVar < idxT) : V0ExtProof [ldagCompE spec E idxE, connForm E R spec.lenTerm spec.layersTerm,
      ldagCompT spec R T idxT] [layeredDagForm spec T] := by
  have hLl := spec.layers_le; have hWl := spec.width_le; let x := spec.baseVar + 1
  have hind : V0ExtProof [ldagCompE spec E idxE, connForm E R spec.lenTerm spec.layersTerm]
      [.imp (.le spec.layersTerm spec.layersTerm) (ldagInv spec R spec.layersTerm)] :=
    v0IndClean x (fun d => .imp (.le d spec.layersTerm) (ldagInv spec R d)) spec.layersTerm
      (fun s => ldagInv_shape spec R x (by dsimp only [x]; omega) s) (v0_ldag_inv_base spec E R idxE)
      (fun z hz => by
        have hzb : spec.baseVar < z := by
          have h1 : (SigmaB0Form.imp (.le (.var x) spec.layersTerm) (ldagInv spec R (.var x))).maxVar < z :=
            Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz
          dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar, x] at h1; omega
        exact v0_ldag_inv_step spec E R idxE hE z hzb)
  refine v0Cut1 (.imp (.le spec.layersTerm spec.layersTerm) (ldagInv spec R spec.layersTerm))
    (v0W hind (by v0m) (by v0m)) ?_
  refine v0Cut1 (ldagInv spec R spec.layersTerm) (v0ImpElim (.le spec.layersTerm spec.layersTerm) (ldagInv spec R
    spec.layersTerm)
    (v0W (.ax (.imp (.le spec.layersTerm spec.layersTerm) (ldagInv spec R spec.layersTerm))) (by v0m) (by v0m))
    (v0ATrue (.le spec.layersTerm spec.layersTerm) rfl fun _ _ => Nat.le_refl _)) ?_
  refine v0Cut1 (ldagInvBase spec R spec.layersTerm) (v0W (.andL₂ _ _ (.andL₁ _ _ (.ax (ldagInvBase spec R
    spec.layersTerm)))) (by dsimp only [ldagInv]; v0m) (by v0m) ) ?_
  refine v0Cut1 (ldagInvStep spec R spec.layersTerm) (v0W (.andL₂ _ _ (.andL₂ _ _ (.ax (ldagInvStep spec R
    spec.layersTerm)))) (by dsimp only [ldagInv]; v0m) (by v0m) ) ?_
  refine .andR _ _ ?_ ?_
  · -- Base row of layeredDagForm spec T
    refine ldBAllIntroBnd spec.qVar spec.widthTerm _ (spec.baseVar + 3) (fun q => (SigmaB0Form.mem (.var q) T).iff
      (.eq (.var q) .zero)) (fun q _ => sameShape_iff
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun q _ => ?_
    refine v0Cut1 (.lt (.var q) spec.lenTerm)
      (v0A1 (.lt (.var q) spec.widthTerm) (.lt (.var q) spec.lenTerm) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 ⊢
        have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
          (show 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
        rw [Nat.one_mul] at hm; omega) ?_
    refine v0Cut1 ((SigmaB0Form.mem (.var q) T).iff (.mem (.add (.mul spec.layersTerm spec.lenTerm) (.var q)) R))
      (v0W (v0_ldag_compT_use spec R T idxT hT (.var q)) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem (.add (.mul spec.layersTerm spec.lenTerm) (.var q)) R).iff (.eq (.var q) .zero))
      (v0W (v0_ldag_inv_use_base spec R spec.layersTerm (.var q)) (by v0m) (by v0m)) ?_
    exact v0W (v0IffTrans _ (.mem (.add (.mul spec.layersTerm spec.lenTerm) (.var q)) R) (.eq (.var q) .zero))
      (by v0m) (by v0m)
  · -- Step rows of layeredDagForm spec T
    refine ldBAllIntroBnd spec.lVar spec.layersTerm (.bAll spec.qVar spec.widthTerm (.iff (.mem (spec.nodeIdx (.add
      (.var spec.lVar) .one) (.var spec.qVar)) T) (.bEx spec.pVar spec.widthTerm (.and (.mem (spec.nodeIdx (.var
      spec.lVar) (.var spec.pVar)) T) (spec.step (.var spec.lVar) (.var spec.pVar) (.var spec.qVar))))))
      (spec.baseVar + 3) (fun l => .bAll spec.qVar spec.widthTerm (.iff (.mem (spec.nodeIdx (.add (.var l) .one)
      (.var spec.qVar)) T) (.bEx spec.pVar spec.widthTerm (.and (.mem (spec.nodeIdx (.var l) (.var spec.pVar)) T)
      (spec.step (.var l) (.var spec.pVar) (.var spec.qVar)))))) (fun l hl => ⟨fun ρ L _ => evalSub_upd1_fresh
      spec.lVar (t := spec.widthTerm)
          (by dsimp only [LayeredDagSpec.lVar]; omega) (.var l) ρ L, fun sq => by
        set s1 := updateEnv (updateEnv NumTerm.var spec.lVar (.var l)) spec.qVar sq
        set s2 := updateEnv NumTerm.var spec.qVar sq; have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
            (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
          dsimp only [s1, s2, LayeredDagSpec.lVar, LayeredDagSpec.qVar]
          simp only [updateEnv_ne _ _ (show y ≠ spec.baseVar + 3 by omega), updateEnv_ne _ _
            (show y ≠ spec.baseVar + 1 by omega) ]
        refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ ⟨fun ρ L hC => evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm
          fun y hy => hB y (by omega) ρ L hC, fun sp => ?_⟩
        · have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
          dsimp only [LayeredDagSpec.nodeIdx, s1, s2, LayeredDagSpec.lVar, LayeredDagSpec.qVar, evalSub,
            NumTerm.evalLen] at hW ⊢
          simp only [updateEnv_same, updateEnv_ne _ _ (show spec.baseVar + 1 ≠ spec.baseVar + 3 by omega),
            updateEnv_ne _ _ (show l ≠ spec.baseVar + 3 by omega) ]
          rw [hW]
        · set s1' := updateEnv s1 spec.pVar sp; set s2' := updateEnv s2 spec.pVar sp
          have hB' : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
              (s1' y).evalLen ρ L = (s2' y).evalLen ρ L := fun y hy ρ L hC => by
            dsimp only [s1', s2', LayeredDagSpec.pVar]
            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]; exact hB y hy ρ L hC
          refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1' s2' _ _ _ _ _ _ hB'
            (fun ρ L _ => by
              dsimp only [s1', s2', s1, s2, LayeredDagSpec.lVar, LayeredDagSpec.pVar, LayeredDagSpec.qVar, evalSub,
                NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _
                (by omega) , updateEnv_ne _ _ (by omega) ])
            (fun ρ L _ => by dsimp only [s1', s2', evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
            (fun ρ L _ => by
              dsimp only [s1', s2', s1, s2, LayeredDagSpec.pVar, LayeredDagSpec.qVar, evalSub, NumTerm.evalLen]
              rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega), updateEnv_same])⟩
          have hW := evalSub_maxVar_ld s1' s2' ρ L spec.widthTerm fun y hy => hB' y (by omega) ρ L hC
          dsimp only [LayeredDagSpec.nodeIdx, s1', s2', s1, s2, LayeredDagSpec.lVar, LayeredDagSpec.pVar,
            LayeredDagSpec.qVar, evalSub, NumTerm.evalLen] at hW ⊢
          simp only [updateEnv_same, updateEnv_ne _ _ (show spec.baseVar + 1 ≠ spec.baseVar + 2 by omega) ,
            updateEnv_ne _ _ (show spec.baseVar + 1 ≠ spec.baseVar + 3 by omega) , updateEnv_ne _ _
            (show l ≠ spec.baseVar + 2 by omega) , updateEnv_ne _ _ (show l ≠ spec.baseVar + 3 by omega) ]
          rw [hW]⟩)
      fun l hl => ldBAllIntroBnd spec.qVar spec.widthTerm (.iff (.mem (spec.nodeIdx (.add (.var l) .one) (.var
        spec.qVar)) T) (.bEx spec.pVar spec.widthTerm (.and (.mem (spec.nodeIdx (.var l) (.var spec.pVar)) T)
        (spec.step (.var l) (.var spec.pVar) (.var spec.qVar))))) (l + 1) (fun q => (SigmaB0Form.mem (spec.nodeIdx
        (.add (.var l) .one) (.var q)) T).iff (.bEx (l + 1) spec.widthTerm (.and (.mem (spec.nodeIdx (.var l) (.var
        (l + 1))) T) (spec.step (.var l) (.var (l + 1)) (.var q)))))
        (fun q hq => by
          set s1 := updateEnv NumTerm.var spec.qVar (.var q)
          have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
              (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
            dsimp only [s1, LayeredDagSpec.qVar]; rw [updateEnv_ne _ _ (by omega)]
          refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ ⟨fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L
            spec.widthTerm fun y hy => hB y (by omega) ρ L hC, fun sp => ?_⟩
          · have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
            dsimp only [LayeredDagSpec.nodeIdx, s1, LayeredDagSpec.qVar, evalSub, NumTerm.evalLen] at hW ⊢
            simp only [updateEnv_same, updateEnv_ne _ _ (show l ≠ spec.baseVar + 3 by omega)]; rw [hW]; rfl
          · set s1' := updateEnv s1 spec.pVar sp; set s2' := updateEnv NumTerm.var (l + 1) sp
            have hB' : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
                (s1' y).evalLen ρ L = (s2' y).evalLen ρ L := fun y hy ρ L hC => by
              dsimp only [s1', s2', LayeredDagSpec.pVar]
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]; exact hB y hy ρ L hC
            refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1' s2' _ _ _ _ _ _ hB'
              (fun ρ L _ => by
                dsimp only [s1', s2', s1, LayeredDagSpec.pVar, LayeredDagSpec.qVar, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega) ])
              (fun ρ L _ => by dsimp only [s1', s2', evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
              (fun ρ L _ => by
                dsimp only [s1', s2', s1, LayeredDagSpec.pVar, LayeredDagSpec.qVar, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by omega)])⟩
            have hW := evalSub_maxVar_ld s1' s2' ρ L spec.widthTerm fun y hy => hB' y (by omega) ρ L hC
            dsimp only [LayeredDagSpec.nodeIdx, s1', s2', s1, LayeredDagSpec.pVar, LayeredDagSpec.qVar, evalSub,
              NumTerm.evalLen] at hW ⊢
            simp only [updateEnv_same, updateEnv_ne _ _ (show l ≠ spec.baseVar + 2 by omega) , updateEnv_ne _ _
              (show l ≠ spec.baseVar + 3 by omega) , updateEnv_ne _ _ (show l ≠ l + 1 by omega) ]
            rw [hW])
        fun q hq => ?_
    let vL1 := spec.nodeIdx (.add (.var l) .one) (.var q); let pV := q + 1; have hpV : max spec.baseVar
        (max spec.layersTerm.maxVar (max (NumTerm.var l).maxVar (NumTerm.var q).maxVar)) < pV := by
      dsimp +zetaDelta only [NumTerm.maxVar] at hl hq ⊢; omega
    let exR := ldagStepEx spec R spec.layersTerm (.var l) (.var q) pV
    let exT := SigmaB0Form.bEx (l + 1) spec.widthTerm (.and (.mem (spec.nodeIdx (.var l) (.var (l + 1))) T)
      (spec.step (.var l) (.var (l + 1)) (.var q)))
    refine v0Cut1 (.lt vL1 spec.lenTerm) (v0A2 (.lt (.var l) spec.layersTerm) (.lt (.var q) spec.widthTerm) (.lt vL1
      spec.lenTerm)
        rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, vL1, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen]
            at h1 h2 ⊢
          have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
            (show ρ l + 1 + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega) ?_
    refine v0Cut1 ((SigmaB0Form.mem vL1 T).iff (.mem (.add (.mul spec.layersTerm spec.lenTerm) vL1) R))
      (v0W (v0_ldag_compT_use spec R T idxT hT vL1) (by v0m) (by v0m)) ?_
    refine v0Cut1 ((SigmaB0Form.mem (.add (.mul spec.layersTerm spec.lenTerm) vL1) R).iff exR)
      (v0W (v0_ldag_inv_use_step spec R spec.layersTerm (.var l) (.var q) pV hpV) (by v0m) (by v0m)) ?_
    have hshT : ∀ p : Nat, SameArithShapeEnv [] (updateEnv NumTerm.var (l + 1) (.var p)) NumTerm.var (.and (.mem
      (spec.nodeIdx (.var l) (.var (l + 1))) T) (spec.step (.var l) (.var (l + 1)) (.var q)))
          (.and (.mem (spec.nodeIdx (.var l) (.var p)) T) (spec.step (.var l) (.var p) (.var q))) := fun p => by
      set s1 := updateEnv NumTerm.var (l + 1) (.var p); have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
          (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
        dsimp only [s1]; rw [updateEnv_ne _ _ (by omega)]
      refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ hB
        (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl)
        (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
        (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)]; rfl) ⟩
      have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
      dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hW ⊢
      rw [hW, updateEnv_ne _ _ (by omega), updateEnv_same]; rfl
    have hshR : ∀ p : Nat, SameArithShapeEnv [] (updateEnv NumTerm.var pV (.var p)) NumTerm.var (.and (.mem (.add
      (.mul spec.layersTerm spec.lenTerm) (spec.nodeIdx (.var l) (.var pV))) R) (spec.step (.var l) (.var pV) (.var
      q))) (.and (.mem (.add (.mul spec.layersTerm spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R)
            (spec.step (.var l) (.var p) (.var q))) := fun p => by
      set s1 := updateEnv NumTerm.var pV (.var p); have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
          (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
        dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hl hq ⊢; omega)]
      refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1 NumTerm.var _ _ _ _ _ _ hB
        (fun ρ L _ => by
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hq ⊢; omega)]; rfl)
        (fun ρ L _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
        (fun ρ L _ => by
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp +zetaDelta only []; omega)]; rfl)⟩
      have hL := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.layersTerm fun y hy => hB y (by omega) ρ L hC
      have hV := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.lenTerm fun y hy => hB y
        (by dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar] at hy; omega) ρ L hC
      have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
      dsimp only [LayeredDagSpec.nodeIdx, evalSub, NumTerm.evalLen, s1] at hL hV hW ⊢
      rw [hL, hV, hW, updateEnv_ne _ _ (by dsimp +zetaDelta only [] at hq ⊢; omega), updateEnv_same]; rfl
    refine v0Cut1 (exR.iff exT) (v0IffR _ _ ?_ ?_) ?_
    · refine ldBExElimBnd pV spec.widthTerm (.and (.mem (.add (.mul spec.layersTerm spec.lenTerm) (spec.nodeIdx
        (.var l) (.var pV))) R) (spec.step (.var l) (.var pV) (.var q))) pV (fun p => .and (.mem (.add (.mul
        spec.layersTerm spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R) (spec.step (.var l) (.var p) (.var q)))
        (fun p _ => hshR p) fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0Cut1 (.lt (spec.nodeIdx (.var l) (.var p)) spec.lenTerm) (v0A2 (.lt (.var l) spec.layersTerm) (.lt
        (.var p) spec.widthTerm)
          (.lt (spec.nodeIdx (.var l) (.var p)) spec.lenTerm) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 h2 ⊢
            have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
              (show ρ l + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm; omega) ?_
      refine v0BExWit (l + 1) spec.widthTerm (.var p) (.and (.mem (spec.nodeIdx (.var l) (.var (l + 1))) T)
        (spec.step (.var l) (.var (l + 1)) (.var q))) (.and (.mem (spec.nodeIdx (.var l) (.var p)) T) (spec.step
        (.var l) (.var p) (.var q))) (hshT p) (v0W (.ax (.lt (.var p) spec.widthTerm)) (by v0m) (by v0m)) (.andR _ _
        (ldIffMPR _ _ (v0W (v0_ldag_compT_use spec R T idxT hT (spec.nodeIdx (.var l) (.var p))) (by v0m) (by v0m) )
        (v0W (.ax (.mem (.add (.mul spec.layersTerm spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R)) (by v0m)
        (by v0m) )) (v0W (.ax (spec.step (.var l) (.var p) (.var q))) (by v0m) (by v0m)) )
    · refine ldBExElimBnd (l + 1) spec.widthTerm (.and (.mem (spec.nodeIdx (.var l) (.var (l + 1))) T) (spec.step
        (.var l) (.var (l + 1)) (.var q))) pV (fun p => .and (.mem (spec.nodeIdx (.var l) (.var p)) T) (spec.step
        (.var l) (.var p) (.var q))) (fun p _ => hshT p) fun p _ => v0SwapL _ _ (v0AndL _ _ ?_)
      refine v0Cut1 (.lt (spec.nodeIdx (.var l) (.var p)) spec.lenTerm) (v0A2 (.lt (.var l) spec.layersTerm) (.lt
        (.var p) spec.widthTerm)
          (.lt (spec.nodeIdx (.var l) (.var p)) spec.lenTerm) rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, LayeredDagSpec.nodeIdx, LayeredDagSpec.lenTerm, NumTerm.evalLen] at h1 h2 ⊢
            have hm := Nat.mul_le_mul_right (spec.widthTerm.evalLen ρ L)
              (show ρ l + 1 ≤ spec.layersTerm.evalLen ρ L + 1 by omega)
            rw [Nat.add_mul, Nat.one_mul] at hm; omega) ?_
      refine v0BExWit pV spec.widthTerm (.var p) (.and (.mem (.add (.mul spec.layersTerm spec.lenTerm) (spec.nodeIdx
        (.var l) (.var pV))) R) (spec.step (.var l) (.var pV) (.var q))) (.and (.mem (.add (.mul spec.layersTerm
        spec.lenTerm) (spec.nodeIdx (.var l) (.var p))) R) (spec.step (.var l) (.var p) (.var q))) (hshR p)
        (v0W (.ax (.lt (.var p) spec.widthTerm)) (by v0m) (by v0m)) (.andR _ _ (ldIffMP _ _ (v0W (v0_ldag_compT_use
        spec R T idxT hT (spec.nodeIdx (.var l) (.var p))) (by v0m) (by v0m) )
        (v0W (.ax (.mem (spec.nodeIdx (.var l) (.var p)) T)) (by v0m) (by v0m)) )
        (v0W (.ax (spec.step (.var l) (.var p) (.var q))) (by v0m) (by v0m)) )
    · exact v0W (buildV0ExtTT (v0EnvOf [.mem vL1 T, .mem (.add (.mul spec.layersTerm spec.lenTerm) vL1) R, exR,
        exT]) 4 [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2), .iff (.atom 2) (.atom 3)] [.iff (.atom 0)
        (.atom 3)] rfl) (by v0m) (by v0m)

/-- **General Layered-DAG Recursion Theorem in `VNL`:**
For any `Σ^B_0`-definable layered DAG `spec`, `VNL` unconditionally proves the existence of the
`(L + 1) × W` reachability recursion table `T` satisfying `layeredDagForm spec T`. -/
def vnl_layered_dag_recursion (spec : LayeredDagSpec) (T : Nat) (hT : spec.maxStrVar < T) :
    VNLProof [] [] [.bExStr T spec.lenTerm (layeredDagForm spec T)] := by
  have hLl := spec.layers_le; have hWl := spec.width_le
  have hLstr := spec.layers_str_le; have hWstr := spec.width_str_le; let E := max T spec.maxStrVar + 1
  let R := E + 1; let T' := R + 1; let idxE := spec.baseVar + 4; let idxT := spec.baseVar + 1
  have hLenStr : numTermMaxStrVar spec.lenTerm ≤ spec.maxStrVar := by
    dsimp only [LayeredDagSpec.lenTerm, numTermMaxStrVar]; omega
  have hLenVar : spec.lenTerm.maxVar ≤ spec.baseVar := by
    dsimp only [LayeredDagSpec.lenTerm, NumTerm.maxVar]; omega
  have hPsiEStr : sigmaB0MaxStrVar (layeredDagEdgePsi spec idxE) ≤ spec.maxStrVar := by
    have hs := spec.step_str_le (.var spec.lVar) (.var spec.pVar) (.var spec.qVar) rfl rfl rfl
    dsimp only [layeredDagEdgePsi, LayeredDagSpec.nodeIdx, sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  have hE_len : (NumTerm.mul spec.lenTerm spec.lenTerm).hasStrVar E = false :=
    numTerm_hasStrVar_of_gt _ (by dsimp only [numTermMaxStrVar, E]; omega)
  have hE_psi : (layeredDagEdgePsi spec idxE).hasStrVar E = false :=
    sigmaB0_hasStrVar_of_gt _ (by dsimp only [E]; omega)
  have hE_V : spec.lenTerm.hasStrVar E = false :=
    numTerm_hasStrVar_of_gt _ (by dsimp only [E]; omega)
  have hE_L : spec.layersTerm.hasStrVar E = false :=
    numTerm_hasStrVar_of_gt _ (by dsimp only [E]; omega)
  have hE_goal : (SigmaB1Form.bExStr T spec.lenTerm (layeredDagForm spec T)).hasStrVar E = false := by
    refine sigmaB1_hasStrVar_of_gt _ ?_
    have hs := spec.step_str_le (.var spec.lVar) (.var spec.pVar) (.var spec.qVar) rfl rfl rfl
    dsimp only [sigmaB1MaxStrVar, layeredDagForm, LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0MaxStrVar, numTermMaxStrVar, E]
    omega
  refine cnCompCut E (.mul spec.lenTerm spec.lenTerm) (layeredDagEdgePsi spec idxE) idxE
    (by dsimp only [NumTerm.maxVar, idxE]; omega) hE_len hE_psi (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hE_goal) ?_
  have hR_V : spec.lenTerm.hasStrVar R = false := numTerm_hasStrVar_of_gt _ (by dsimp only [R, E]; omega)
  have hR_L : spec.layersTerm.hasStrVar R = false := numTerm_hasStrVar_of_gt _ (by dsimp only [R, E]; omega)
  have hR_pathLen : (pathLenTerm spec.lenTerm spec.layersTerm).hasStrVar R = false := by
    dsimp only [pathLenTerm, NumTerm.hasStrVar]; simp [hR_L, hR_V]
  have hR_compE : (ldagCompE spec E idxE).hasStrVar R = false := by
    refine sigmaB0_hasStrVar_of_gt _ ?_
    dsimp only [ldagCompE, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0MaxStrVar, numTermMaxStrVar, R, E]; omega
  have hR_goal : (SigmaB1Form.bExStr T spec.lenTerm (layeredDagForm spec T)).hasStrVar R = false := by
    refine sigmaB1_hasStrVar_of_gt _ ?_
    have hs := spec.step_str_le (.var spec.lVar) (.var spec.pVar) (.var spec.qVar) rfl rfl rfl
    dsimp only [sigmaB1MaxStrVar, layeredDagForm, LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0MaxStrVar, numTermMaxStrVar, R, E]
    omega
  refine .cutSigmaB1 R R (pathLenTerm spec.lenTerm spec.layersTerm) (connForm E R spec.lenTerm spec.layersTerm)
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨by dsimp only [R]; omega, by dsimp only [NumTerm.hasStrVar]; simp [hR_V]⟩)
    hR_pathLen
    (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; exact hR_compE)
    (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hR_goal)
    (Or.inl rfl)
    (.connAx rfl E R spec.lenTerm spec.layersTerm (by dsimp only [R]; omega) hR_V hR_L) ?_
  rw [sigmaB0RenameStr_self]; let psiT := SigmaB0Form.mem (.add (.mul spec.layersTerm spec.lenTerm) (.var idxT)) R
  have hT'_V : spec.lenTerm.hasStrVar T' = false := numTerm_hasStrVar_of_gt _ (by dsimp only [T', R, E]; omega)
  have hT'_L : spec.layersTerm.hasStrVar T' = false := numTerm_hasStrVar_of_gt _ (by dsimp only [T', R, E]; omega)
  have hT'_psiT : psiT.hasStrVar T' = false := by
    dsimp only [psiT, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
    simp [hT'_L, hT'_V, show R ≠ T' by dsimp only [T']; omega]
  have hT'_conn : (connForm E R spec.lenTerm spec.layersTerm).hasStrVar T' = false :=
    connForm_hasStrVar E R T' spec.lenTerm spec.layersTerm (by dsimp only [T', R]; omega)
      (by dsimp only [T']; omega) hT'_V hT'_L
  have hT'_compE : (ldagCompE spec E idxE).hasStrVar T' = false := by
    refine sigmaB0_hasStrVar_of_gt _ ?_
    dsimp only [ldagCompE, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0MaxStrVar, numTermMaxStrVar, T', R, E]; omega
  have hT'_goal : (SigmaB1Form.bExStr T spec.lenTerm (layeredDagForm spec T)).hasStrVar T' = false := by
    refine sigmaB1_hasStrVar_of_gt _ ?_
    have hs := spec.step_str_le (.var spec.lVar) (.var spec.pVar) (.var spec.qVar) rfl rfl rfl
    dsimp only [sigmaB1MaxStrVar, layeredDagForm, LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp,
      sigmaB0MaxStrVar, numTermMaxStrVar, T', R, E]
    omega
  refine cnCompCut T' spec.lenTerm psiT idxT (by dsimp only [idxT]; omega) hT'_V hT'_psiT
    (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h1
      · exact ⟨by dsimp only [T']; omega, by dsimp only [pathLenTerm, NumTerm.hasStrVar]; simp [hT'_L, hT'_V]⟩
      · rcases List.mem_singleton.mp h1 with rfl
        exact ⟨by dsimp only [T', R]; omega, by dsimp only [NumTerm.hasStrVar]; simp [hT'_V]⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · exact hT'_conn
      · rcases List.mem_singleton.mp h1 with rfl; exact hT'_compE)
    (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hT'_goal) ?_
  refine .exStrRename T T' spec.lenTerm (layeredDagForm spec T) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_layeredDagForm spec T T' hT]
  exact cnV0ExtSingle (v0W (v0_ldag_derive spec E R T' idxE idxT (by dsimp only [idxE]; omega)
    (by dsimp only [idxT]; omega) ) (by dsimp only [ldagCompE, ldagCompT]; v0m) (by v0m) )

/-- General `VNL` layered-DAG existence theorem for an arbitrary target string variable `T`, given
`sigmaB0RenameStr` invariance to fresh `T' > max T spec.maxStrVar`. -/
def vnl_layered_dag_any (spec : LayeredDagSpec) (T : Nat) (hren : ∀ T', max T spec.maxStrVar < T' → sigmaB0RenameStr
  T T' (layeredDagForm spec T) = layeredDagForm spec T') :
    VNLProof [] [] [.bExStr T spec.lenTerm (layeredDagForm spec T)] := by
  have hLstr := spec.layers_str_le; have hWstr := spec.width_str_le; let T' := max T spec.maxStrVar + 1
  have hT'_spec : spec.maxStrVar < T' := by dsimp +zetaDelta only []; omega
  have hLenStr : numTermMaxStrVar spec.lenTerm ≤ spec.maxStrVar := by
    dsimp only [LayeredDagSpec.lenTerm, numTermMaxStrVar]; omega
  have hT'_len : spec.lenTerm.hasStrVar T' = false :=
    numTerm_hasStrVar_of_gt _ (by dsimp +zetaDelta only []; omega)
  have hT'_goal : (SigmaB1Form.bExStr T spec.lenTerm (layeredDagForm spec T)).hasStrVar T' = false := by
    refine sigmaB1_hasStrVar_of_gt _ ?_
    have hs := spec.step_str_le (.var spec.lVar) (.var spec.pVar) (.var spec.qVar) rfl rfl rfl
    dsimp +zetaDelta only [sigmaB1MaxStrVar, layeredDagForm, LayeredDagSpec.nodeIdx, SigmaB0Form.iff,
      SigmaB0Form.imp, sigmaB0MaxStrVar, numTermMaxStrVar]
    omega
  refine .cutSigmaB1 T' T' spec.lenTerm (layeredDagForm spec T') (fun _ h => nomatch h) hT'_len (fun _ h => nomatch
    h) (fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; exact hT'_goal) (Or.inl rfl) (.exchR (Δ₁ := []) (Δ₂
    := []) _ _ (.weakR _ (vnl_layered_dag_recursion spec T' hT'_spec))) ?_
  rw [sigmaB0RenameStr_self]; refine .exStrRename T T' spec.lenTerm (layeredDagForm spec T) List.mem_cons_self ?_
  rw [hren T' (by dsimp +zetaDelta only []; omega)]; exact cnV0ExtSingle (.ax (layeredDagForm spec T'))

/-- Instantiates the base row of `layeredDagForm spec T` at any `qTerm < spec.widthTerm`. -/
def v0_layeredDag_base (spec : LayeredDagSpec) (T : Nat) (qTerm : NumTerm) : V0ExtProof [layeredDagForm spec T, .lt
  qTerm spec.widthTerm]
      [(SigmaB0Form.mem qTerm T).iff (.eq qTerm .zero)] := by
  let goal := (SigmaB0Form.mem qTerm T).iff (.eq qTerm .zero)
  exact v0AndL _ _ (v0W (v0BAllUse spec.qVar spec.widthTerm qTerm (Γ := [.lt qTerm spec.widthTerm]) (Δ := [goal])
    ((SigmaB0Form.mem (.var spec.qVar) T).iff (.eq (.var spec.qVar) .zero)) goal
      (sameShape_iff ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]) )
      (v0W (.ax (.lt qTerm spec.widthTerm)) (by v0m) (by v0m))
      (v0W (.ax goal) (by v0m) (by v0m))) (by v0m) (by v0m))

/-- Instantiates the step row of `layeredDagForm spec T` at any `lTerm < spec.layersTerm` and
`qTerm < spec.widthTerm`, using a caller-chosen fresh existential variable `pVar`. -/
def v0_layeredDag_step (spec : LayeredDagSpec) (T : Nat) (lTerm qTerm : NumTerm) (pVar : Nat) (hpVar : max
  spec.baseVar (max lTerm.maxVar qTerm.maxVar) < pVar) : V0ExtProof [layeredDagForm spec T, .lt lTerm
  spec.layersTerm, .lt qTerm spec.widthTerm] [(SigmaB0Form.mem (spec.nodeIdx (.add lTerm .one) qTerm) T).iff (.bEx
  pVar spec.widthTerm
          (.and (.mem (spec.nodeIdx lTerm (.var pVar)) T) (spec.step lTerm (.var pVar) qTerm)))] := by
  have hLl := spec.layers_le; have hWl := spec.width_le
  let qf := max spec.baseVar (max lTerm.maxVar (max qTerm.maxVar pVar)) + 1; let pf := qf + 1
  let origL := SigmaB0Form.bAll spec.qVar spec.widthTerm (.iff (.mem (spec.nodeIdx (.add (.var spec.lVar) .one)
    (.var spec.qVar)) T) (.bEx spec.pVar spec.widthTerm (.and (.mem (spec.nodeIdx (.var spec.lVar) (.var spec.pVar))
    T) (spec.step (.var spec.lVar) (.var spec.pVar) (.var spec.qVar)))))
  let midBody := (SigmaB0Form.mem (spec.nodeIdx (.add lTerm .one) (.var qf)) T).iff (.bEx pf spec.widthTerm (.and
    (.mem (spec.nodeIdx lTerm (.var pf)) T) (spec.step lTerm (.var pf) (.var qf))))
  let mid := SigmaB0Form.bAll qf spec.widthTerm midBody
  let goal := (SigmaB0Form.mem (spec.nodeIdx (.add lTerm .one) qTerm) T).iff (.bEx pVar spec.widthTerm (.and (.mem
    (spec.nodeIdx lTerm (.var pVar)) T) (spec.step lTerm (.var pVar) qTerm)))
  refine v0AndL _ _ (v0W (v0BAllUse spec.lVar spec.layersTerm lTerm (Γ := [.lt lTerm spec.layersTerm, .lt qTerm
    spec.widthTerm]) (Δ := [goal]) origL mid ?_ (v0W (.ax (.lt lTerm spec.layersTerm)) (by v0m) (by v0m)) ?_)
    (by v0m) (by v0m) )
  · refine ⟨fun ρ L _ => evalSub_upd1_fresh spec.lVar (by dsimp only [LayeredDagSpec.lVar]; omega) lTerm ρ L, fun sq
      => ?_⟩
    set s1 := updateEnv (updateEnv NumTerm.var spec.lVar lTerm) spec.qVar sq; set s2 := updateEnv NumTerm.var qf sq
    have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
        (s1 y).evalLen ρ L = (s2 y).evalLen ρ L := fun y hy ρ L _ => by
      dsimp only [s1, s2, LayeredDagSpec.lVar, LayeredDagSpec.qVar]
      simp only [updateEnv_ne _ _ (show y ≠ spec.baseVar + 3 by omega), updateEnv_ne _ _
        (show y ≠ spec.baseVar + 1 by omega) , updateEnv_ne _ _ (show y ≠ qf by dsimp only [qf]; omega) ]
    refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ ⟨fun ρ L hC => evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y
      hy => hB y (by omega) ρ L hC, fun sp => ?_⟩
    · have hW := evalSub_maxVar_ld s1 s2 ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
      have hl' : evalSub s1 ρ L (.var spec.lVar) = evalSub s2 ρ L lTerm := by
        rw [evalSub_upd1_fresh qf (t := lTerm) (by dsimp only [qf]; omega)]
        dsimp only [s1, LayeredDagSpec.lVar, LayeredDagSpec.qVar, evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by omega), updateEnv_same]
      dsimp only [LayeredDagSpec.nodeIdx, s1, s2, evalSub, NumTerm.evalLen] at hW hl' ⊢
      rw [hW, hl', updateEnv_same, updateEnv_same]
    · set s1' := updateEnv s1 spec.pVar sp; set s2' := updateEnv s2 pf sp
      have hB' : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
          (s1' y).evalLen ρ L = (s2' y).evalLen ρ L := fun y hy ρ L hC => by
        dsimp only [s1', s2', LayeredDagSpec.pVar]
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [pf, qf]; omega)]; exact hB y hy ρ L hC
      have hl' : ∀ ρ L, satArithList [] ρ L → evalSub s1' ρ L (.var spec.lVar) = evalSub s2' ρ L lTerm :=
        fun ρ L _ => by
          rw [evalSub_upd2_fresh_id qf pf (t := lTerm) (by dsimp only [qf]; omega) (by dsimp only [pf, qf]; omega) ]
          dsimp only [s1', s1, LayeredDagSpec.lVar, LayeredDagSpec.pVar, LayeredDagSpec.qVar, evalSub,
            NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
      refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1' s2' _ _ _ _ _ _ hB' hl'
        (fun ρ L _ => by dsimp only [s1', s2', evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
        (fun ρ L _ => by
          dsimp only [s1', s2', s1, s2, LayeredDagSpec.pVar, LayeredDagSpec.qVar, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by omega), updateEnv_same, updateEnv_ne _ _ (by dsimp only [pf, qf]; omega),
            updateEnv_same])⟩
      have hW := evalSub_maxVar_ld s1' s2' ρ L spec.widthTerm fun y hy => hB' y (by omega) ρ L hC
      have hle := hl' ρ L hC; dsimp only [LayeredDagSpec.nodeIdx, s1', s2', evalSub, NumTerm.evalLen] at hW hle ⊢
      rw [hW, hle, updateEnv_same, updateEnv_same]

  · refine v0BAllUse qf spec.widthTerm qTerm (Γ := [.lt lTerm spec.layersTerm, .lt qTerm spec.widthTerm]) (Δ :=
      [goal]) midBody goal ?_ (v0W (.ax (.lt qTerm spec.widthTerm)) (by v0m) (by v0m))
      (v0W (.ax goal) (by v0m) (by v0m))
    set s1 := updateEnv NumTerm.var qf qTerm; have hB : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
        (s1 y).evalLen ρ L = (NumTerm.var y).evalLen ρ L := fun y hy ρ L _ => by
      dsimp only [s1]; rw [updateEnv_ne _ _ (by dsimp only [qf]; omega)]
    refine sameShape_iff ⟨rfl, fun ρ L hC => ?_⟩ ⟨fun ρ L hC => evalSub_maxVar_ld s1 NumTerm.var ρ L
      spec.widthTerm fun y hy => hB y (by omega) ρ L hC, fun sp => ?_⟩
    · have hW := evalSub_maxVar_ld s1 NumTerm.var ρ L spec.widthTerm fun y hy => hB y (by omega) ρ L hC
      have hl' := evalSub_upd1_fresh qf (t := lTerm) (by dsimp only [qf]; omega) qTerm ρ L
      dsimp only [LayeredDagSpec.nodeIdx, s1, evalSub, NumTerm.evalLen] at hW hl' ⊢; rw [hW, hl', updateEnv_same]
    · set s1' := updateEnv s1 pf sp; set s2' := updateEnv NumTerm.var pVar sp
      have hB' : ∀ y ≤ spec.baseVar, ∀ ρ L, satArithList [] ρ L →
          (s1' y).evalLen ρ L = (s2' y).evalLen ρ L := fun y hy ρ L hC => by
        dsimp only [s1', s2']; rw [updateEnv_ne _ _ (by dsimp only [pf, qf]; omega), updateEnv_ne _ _ (by omega)]
        exact hB y hy ρ L hC
      have hl' : ∀ ρ L, satArithList [] ρ L → evalSub s1' ρ L lTerm = evalSub s2' ρ L lTerm :=
        fun ρ L _ => by
          rw [evalSub_upd2_fresh_id qf pf (t := lTerm) (by dsimp only [qf]; omega) (by dsimp only [pf, qf]; omega) ,
            evalSub_upd1_fresh pVar (t := lTerm) (by omega) ]
      refine ⟨⟨rfl, fun ρ L hC => ?_⟩, spec.step_shape [] s1' s2' _ _ _ _ _ _ hB' hl'
        (fun ρ L _ => by dsimp only [s1', s2', evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh pVar (t := qTerm) (by omega)]; dsimp only [s1', s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by dsimp only [pf, qf]; omega), updateEnv_same])⟩
      have hW := evalSub_maxVar_ld s1' s2' ρ L spec.widthTerm fun y hy => hB' y (by omega) ρ L hC
      have hle := hl' ρ L hC; dsimp only [LayeredDagSpec.nodeIdx, s1', s2', evalSub, NumTerm.evalLen] at hW hle ⊢
      rw [hW, hle, updateEnv_same, updateEnv_same]


end PNP.VLVNLSecondOrder
