/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLVNLSecondOrderAxioms

/-!
# `VL` Functional-Graph Path & Multi-Job Deterministic Execution Engine

This module builds general-purpose syntactic derivation combinators inside Cook–Nguyen's `VL`
(`VLProof = CookNguyenProof .vl`), together with lightweight `V0ExtProof` arithmetic, quantifier,
and Euclidean division combinators:

1. **Euclidean Division-Remainder in `V⁰` (`v0_pair_decode`, `v0_pair_inj`, `v0_pair_lt`):**
   Pure `V0ExtProof` derivation proving that every `w < a * b` decomposes as `w = q * b + r`
   with `q < a` and `r < b`, together with pair injectivity and product bounds.
2. **Functional-Graph `PATH` Lifting (`VLFuncGraphSpec`, `vl_det_func_path`, `v0_detPath_exists`,
   `v0_detPath_unique`):**
   Lifts `VL`'s string-adjacency `pathAx` to any `Σ^B_0`-definable total functional transition
   relation `step(u, v)` on `[0, V)`, proving `detEdgeForm E V u v ↔ step(u, v)` in `V⁰` and
   establishing step-by-step existence and uniqueness `∀ t ≤ S, ∃! v < V, P(t, v)`.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Lightweight `V0ExtProof` Helpers & Euclidean Division in `V⁰` -/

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

/-- Weakens only the antecedent list of a `V0ExtProof`. -/
def v0WL {Γ Γ' Δ : List SigmaB0Form} (π : V0ExtProof Γ Δ) (hL : ∀ φ ∈ Γ, φ ∈ Γ') :
    V0ExtProof Γ' Δ :=
  v0W π hL fun _ h => h

/-- Weakens only the succedent list of a `V0ExtProof`. -/
def v0WR {Γ Δ Δ' : List SigmaB0Form} (π : V0ExtProof Γ Δ) (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') :
    V0ExtProof Γ Δ' :=
  v0W π (fun _ h => h) hR

/-- Cuts a formula `φ` proved from a sub-context `Γ₀ ⊆ Γ` into `φ :: Γ ⊢ Δ`. -/
def v0CutW {Γ Γ₀ Δ : List SigmaB0Form} (φ : SigmaB0Form) (h1 : V0ExtProof Γ₀ [φ])
    (hL : ∀ ψ ∈ Γ₀, ψ ∈ Γ) (h2 : V0ExtProof (φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 φ (v0WL h1 hL) h2

/-- Left elimination of `φ.iff ψ` into both `φ → ψ` and `ψ → φ` on the LHS. -/
def v0IffL {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h : V0ExtProof (.imp φ ψ :: .imp ψ φ :: Γ) Δ) : V0ExtProof (φ.iff ψ :: Γ) Δ :=
  v0AndL (.imp φ ψ) (.imp ψ φ) h

/-- Left elimination of `φ.imp ψ`: if `Γ ⊢ φ :: Δ` and `ψ :: Γ ⊢ Δ`, then `φ.imp ψ :: Γ ⊢ Δ`. -/
def v0ImpL {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (hφ : V0ExtProof Γ (φ :: Δ)) (hψ : V0ExtProof (ψ :: Γ) Δ) :
    V0ExtProof (.imp φ ψ :: Γ) Δ :=
  .orL (.neg φ) ψ (.negL φ hφ) hψ

/-- Forward direction of `φ.iff ψ`: from `φ.iff ψ` and `φ`, derive `ψ`. -/
def v0IffMP {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (hiff : V0ExtProof Γ (φ.iff ψ :: Δ)) (hφ : V0ExtProof Γ (φ :: Δ)) :
    V0ExtProof Γ (ψ :: Δ) :=
  .cut (φ.iff ψ) (v0WR hiff (by v0m))
    (v0IffL φ ψ (v0ImpL φ ψ (v0W hφ (by v0m) (by v0m)) (v0W (.ax ψ) (by v0m) (by v0m))))

/-- Backward direction of `φ.iff ψ`: from `φ.iff ψ` and `ψ`, derive `φ`. -/
def v0IffMPR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (hiff : V0ExtProof Γ (φ.iff ψ :: Δ)) (hψ : V0ExtProof Γ (ψ :: Δ)) :
    V0ExtProof Γ (φ :: Δ) :=
  .cut (φ.iff ψ) (v0WR hiff (by v0m))
    (v0IffL φ ψ (v0SwapL _ _ (v0ImpL ψ φ (v0W hψ (by v0m) (by v0m)) (v0W (.ax φ) (by v0m) (by v0m)))))

/-- Congruence for `SigmaB0Form.iff` in `SameArithShapeEnv`. -/
theorem sameArithShapeEnv_iff {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ B₁ B₂ : SigmaB0Form}
    (hA : SameArithShapeEnv C s₁ s₂ A₁ A₂) (hB : SameArithShapeEnv C s₁ s₂ B₁ B₂) :
    SameArithShapeEnv C s₁ s₂ (A₁.iff B₁) (A₂.iff B₂) :=
  ⟨⟨hA, hB⟩, ⟨hB, hA⟩⟩

/-- Congruence for `SigmaB0Form.imp` in `SameArithShapeEnv`. -/
theorem sameArithShapeEnv_imp {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ B₁ B₂ : SigmaB0Form}
    (hA : SameArithShapeEnv C s₁ s₂ A₁ A₂) (hB : SameArithShapeEnv C s₁ s₂ B₁ B₂) :
    SameArithShapeEnv C s₁ s₂ (A₁.imp B₁) (A₂.imp B₂) :=
  ⟨hA, hB⟩

/-- `evalSub` agrees with `evalLen` when updating a variable above `t.maxVar`. -/
theorem evalSub_upd_fresh (x : Nat) {t : NumTerm} (hx : t.maxVar < x) (s : NumTerm)
    (ρ L : Nat → Nat) :
    evalSub (updateEnv NumTerm.var x s) ρ L t = t.evalLen ρ L :=
  evalLen_congr_vars _ ρ L t fun y hy => by
    rw [updateEnv_ne NumTerm.var s (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hx))]
    rfl

/-- Eliminates `.bEx x b φ` on the LHS with a fresh eigenvariable `z > bound` (avoiding expensive
`listMaxVar` unfolding). -/
def v0BExElimBnd {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (bound : Nat) (mkBody : Nat → SigmaB0Form)
    (hshape : ∀ z, bound < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (mkBody z))
    (hbody : ∀ z, bound < z → V0ExtProof (.lt (.var z) b :: mkBody z :: Γ) Δ) :
    V0ExtProof (.bEx x b φ :: Γ) Δ := by
  let gB := SigmaB0Form.eq (.var bound) (.var bound)
  refine v0Cut1 gB
    (v0WL (v0ArithTrue gB rfl fun _ _ => by simp [satArithAtom, gB]) (by v0m))
    (v0SwapL (.bEx x b φ) gB (v0BExElim x b φ mkBody
      (fun z hz => by
        have hg : gB.maxVar < z := by
          have := Nat.lt_of_le_of_lt (Nat.le_max_left (listMaxVar (gB :: Γ)) (listMaxVar Δ))
            (Nat.lt_of_le_of_lt (Nat.le_max_right φ.maxVar _)
              (Nat.lt_of_le_of_lt (Nat.le_max_right b.maxVar _) hz))
          exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) this
        dsimp only [gB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg
        exact hshape z (by omega))
      (fun z hz => by
        have hg : gB.maxVar < z := by
          have := Nat.lt_of_le_of_lt (Nat.le_max_left (listMaxVar (gB :: Γ)) (listMaxVar Δ))
            (Nat.lt_of_le_of_lt (Nat.le_max_right φ.maxVar _)
              (Nat.lt_of_le_of_lt (Nat.le_max_right b.maxVar _) hz))
          exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) this
        dsimp only [gB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg
        exact v0WL (hbody z (by omega))
          (fun _ h => match h with
            | .head _ => .head _
            | .tail _ (.head _) => .tail _ (.head _)
            | .tail _ (.tail _ hG) => .tail _ (.tail _ (.tail _ hG))))))

/-- Introduces `.bAll x b φ` on the RHS with a fresh eigenvariable `z > bound` (avoiding expensive
`listMaxVar` unfolding). -/
def v0BAllIntroBnd {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (bound : Nat) (mkBody : Nat → SigmaB0Form)
    (hshape : ∀ z, bound < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (mkBody z))
    (hbody : ∀ z, bound < z → V0ExtProof (.lt (.var z) b :: Γ) (mkBody z :: Δ)) :
    V0ExtProof Γ (.bAll x b φ :: Δ) := by
  let gB := SigmaB0Form.eq (.var bound) (.var bound)
  refine v0Cut1 gB
    (v0WL (v0ArithTrue gB rfl fun _ _ => by simp [satArithAtom, gB]) (by v0m))
    (v0BAllIntro x b φ mkBody
      (fun z hz => by
        have hg : gB.maxVar < z := by
          have := Nat.lt_of_le_of_lt (Nat.le_max_left (listMaxVar (gB :: Γ)) (listMaxVar Δ))
            (Nat.lt_of_le_of_lt (Nat.le_max_right φ.maxVar _)
              (Nat.lt_of_le_of_lt (Nat.le_max_right b.maxVar _) hz))
          exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) this
        dsimp only [gB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg
        exact hshape z (by omega))
      (fun z hz => by
        have hg : gB.maxVar < z := by
          have := Nat.lt_of_le_of_lt (Nat.le_max_left (listMaxVar (gB :: Γ)) (listMaxVar Δ))
            (Nat.lt_of_le_of_lt (Nat.le_max_right φ.maxVar _)
              (Nat.lt_of_le_of_lt (Nat.le_max_right b.maxVar _) hz))
          exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) this
        dsimp only [gB, SigmaB0Form.maxVar, NumTerm.maxVar] at hg
        exact v0WL (hbody z (by omega))
          (fun _ h => match h with
            | .head _ => .head _
            | .tail _ hG => .tail _ (.tail _ hG))))

/-- `evalSub` congruence across two term environments agreeing on variables `≤ t.maxVar`. -/
theorem evalSub_congr_maxVar (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) (t : NumTerm)
    (h : ∀ y ≤ t.maxVar, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) :
    evalSub s₁ ρ L t = evalSub s₂ ρ L t :=
  evalLen_congr_vars _ _ L t h

/-- Commutativity of two `updateEnv` calls at distinct keys. -/
theorem updateEnv_swap_term {x₁ x₂ : Nat} (hne : x₁ ≠ x₂) (s₁ s₂ : NumTerm) (f : Nat → NumTerm) :
    updateEnv (updateEnv f x₁ s₁) x₂ s₂ = updateEnv (updateEnv f x₂ s₂) x₁ s₁ := by
  funext y
  rcases Decidable.em (y = x₂) with rfl | h2
  · rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hne), updateEnv_same]
  · rw [updateEnv_ne _ _ h2]
    rcases Decidable.em (y = x₁) with rfl | h1
    · rw [updateEnv_same, updateEnv_same]
    · rw [updateEnv_ne _ _ h1, updateEnv_ne _ _ h1, updateEnv_ne _ _ h2]

/-- Four-premise arithmetic deduction rule in `V0ExtProof`. -/
def v0Arith4 {Γ Δ : List SigmaB0Form} (a b c d e : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hc : c.isArithAtom = true) (hd : d.isArithAtom = true) (he : e.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c →
      satArithAtomP ρ L d → satArithAtomP ρ L e)
    (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m) (hmc : c ∈ Γ := by v0m)
    (hmd : d ∈ Γ := by v0m) (hme : e ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0W (V0ExtProof.basicArith (Γ := [a, b, c, d]) (Δ := [e])
    (fun _ hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> assumption)
    fun ρ L hall => ⟨e, List.mem_cons_self, by
      have haP : satArithAtomP ρ L a := by
        have := hall a List.mem_cons_self
        cases a <;> simp [satArithAtom, satArithAtomP] at this ⊢ <;> exact this
      have hbP : satArithAtomP ρ L b := by
        have := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
        cases b <;> simp [satArithAtom, satArithAtomP] at this ⊢ <;> exact this
      have hcP : satArithAtomP ρ L c := by
        have := hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases c <;> simp [satArithAtom, satArithAtomP] at this ⊢ <;> exact this
      have hdP : satArithAtomP ρ L d := by
        have := hall d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))
        cases d <;> simp [satArithAtom, satArithAtomP] at this ⊢ <;> exact this
      have heP := h ρ L haP hbP hcP hdP
      cases e <;> simp [satArithAtom, satArithAtomP] at heP ⊢ <;> exact heP⟩)
    (fun _ hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (fun _ hx => by rw [List.mem_singleton.mp hx]; exact hme)

/-- `V⁰` proves Euclidean division: for every `w < a * b`, there exist `q < a` and `r < b` with
`w = q * b + r`. -/
def v0_pair_decode (wTerm aTerm bTerm : NumTerm) :
    let q := max wTerm.maxVar (max aTerm.maxVar bTerm.maxVar) + 1
    let r := q + 1
    V0ExtProof [.lt wTerm (.mul aTerm bTerm)]
      [.bEx q aTerm (.bEx r bTerm (.eq wTerm (.add (.mul (.var q) bTerm) (.var r))))] := by
  let baseMax := max wTerm.maxVar (max aTerm.maxVar bTerm.maxVar)
  let mkP (t : NumTerm) : SigmaB0Form :=
    let q := max baseMax t.maxVar + 1
    let r := q + 1
    .imp (.lt t (.mul aTerm bTerm))
      (.bEx q aTerm (.bEx r bTerm (.eq t (.add (.mul (.var q) bTerm) (.var r)))))
  let P : TermPredForm :=
    { boundVar := baseMax + 4
      pred := mkP
      pred_maxVar := fun t => by
        dsimp only [mkP, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      pred_shape := fun C s₁ s₂ t₁ t₂ hf ht => by
        let q1 := max baseMax t₁.maxVar + 1; let r1 := q1 + 1
        let q2 := max baseMax t₂.maxVar + 1; let r2 := q2 + 1
        have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L aTerm = evalSub s₂ ρ L aTerm :=
          fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L aTerm fun y hy =>
            hf y (by dsimp only [baseMax]; omega) ρ L hC
        have hb : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L bTerm = evalSub s₂ ρ L bTerm :=
          fun ρ L hC => evalSub_congr_maxVar s₁ s₂ ρ L bTerm fun y hy =>
            hf y (by dsimp only [baseMax]; omega) ρ L hC
        refine ⟨fun ρ L hC => by
            show evalSub s₁ ρ L t₁ < evalSub s₁ ρ L aTerm * evalSub s₁ ρ L bTerm ↔
              evalSub s₂ ρ L t₂ < evalSub s₂ ρ L aTerm * evalSub s₂ ρ L bTerm
            rw [ht ρ L hC, ha ρ L hC, hb ρ L hC],
          ⟨ha, fun sq => ⟨fun ρ L hC => by
            have hb1 := evalSub_congr_maxVar (updateEnv s₁ q1 sq) s₁ ρ L bTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [q1, baseMax]; omega)]
            have hb2 := evalSub_congr_maxVar (updateEnv s₂ q2 sq) s₂ ρ L bTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [q2, baseMax]; omega)]
            rw [hb1, hb2, hb ρ L hC],
          fun sr ρ L hC => by
            have ht1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ q1 sq) r1 sr) s₁ ρ L t₁
              fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp only [r1, q1]; omega),
                    updateEnv_ne _ _ (by dsimp only [q1]; omega)]
            have ht2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ q2 sq) r2 sr) s₂ ρ L t₂
              fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp only [r2, q2]; omega),
                    updateEnv_ne _ _ (by dsimp only [q2]; omega)]
            have hb1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ q1 sq) r1 sr) s₁ ρ L bTerm
              fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp only [r1, q1, baseMax]; omega),
                    updateEnv_ne _ _ (by dsimp only [q1, baseMax]; omega)]
            have hb2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ q2 sq) r2 sr) s₂ ρ L bTerm
              fun y hy => by
                rw [updateEnv_ne _ _ (by dsimp only [r2, q2, baseMax]; omega),
                    updateEnv_ne _ _ (by dsimp only [q2, baseMax]; omega)]
            show evalSub (updateEnv (updateEnv s₁ q1 sq) r1 sr) ρ L t₁ =
              (updateEnv (updateEnv s₁ q1 sq) r1 sr q1).evalLen ρ L *
                evalSub (updateEnv (updateEnv s₁ q1 sq) r1 sr) ρ L bTerm +
                (updateEnv (updateEnv s₁ q1 sq) r1 sr r1).evalLen ρ L ↔
              evalSub (updateEnv (updateEnv s₂ q2 sq) r2 sr) ρ L t₂ =
              (updateEnv (updateEnv s₂ q2 sq) r2 sr q2).evalLen ρ L *
                evalSub (updateEnv (updateEnv s₂ q2 sq) r2 sr) ρ L bTerm +
                (updateEnv (updateEnv s₂ q2 sq) r2 sr r2).evalLen ρ L
            rw [ht1, ht2, hb1, hb2, ht ρ L hC, hb ρ L hC,
              updateEnv_ne _ _ (by dsimp only [r1]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [r2]; omega), updateEnv_same, updateEnv_same]⟩⟩⟩ }
  have hBase : V0ExtProof [] [P.pred .zero] := by
    dsimp only [P, mkP]
    let q := max baseMax NumTerm.zero.maxVar + 1
    let r := q + 1
    refine v0ImpR _ _ ?_
    refine v0BExWit q aTerm .zero _ (.bEx r bTerm (.eq .zero (.add (.mul .zero bTerm) (.var r))))
      ⟨fun ρ L _ => evalSub_upd_fresh q (t := bTerm) (by dsimp only [q, baseMax]; omega) .zero ρ L,
       fun sr ρ L _ => by
         have hb' : evalSub (updateEnv (updateEnv NumTerm.var q .zero) r sr) ρ L bTerm =
             evalSub (updateEnv NumTerm.var r sr) ρ L bTerm :=
           evalSub_congr_maxVar _ _ ρ L bTerm fun y hy => by
             rw [updateEnv_ne _ _ (by dsimp only [r, q, baseMax]; omega),
                 updateEnv_ne _ _ (by dsimp only [q, baseMax]; omega),
                 updateEnv_ne _ _ (by dsimp only [r, q, baseMax]; omega)]
         show 0 = (updateEnv (updateEnv NumTerm.var q .zero) r sr q).evalLen ρ L *
             evalSub (updateEnv (updateEnv NumTerm.var q .zero) r sr) ρ L bTerm +
             (updateEnv (updateEnv NumTerm.var q .zero) r sr r).evalLen ρ L ↔
           0 = 0 * evalSub (updateEnv NumTerm.var r sr) ρ L bTerm +
             (updateEnv NumTerm.var r sr r).evalLen ρ L
         rw [hb', updateEnv_ne _ _ (by dsimp only [r]; omega), updateEnv_same,
             updateEnv_same, updateEnv_same]; rfl⟩
      (v0Arith1 (.lt .zero (.mul aTerm bTerm)) (.lt .zero aTerm) rfl rfl fun ρ L h1 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
        rcases Decidable.em (aTerm.evalLen ρ L = 0) with h0 | h0
        · rw [h0, Nat.zero_mul] at h1; omega
        · omega)
      (v0BExWit r bTerm .zero _ (.eq .zero (.add (.mul .zero bTerm) .zero))
        (fun ρ L _ => by
          have hb' := evalSub_upd_fresh r (t := bTerm) (by dsimp only [r, q, baseMax]; omega) .zero ρ L
          show 0 = 0 * evalSub (updateEnv NumTerm.var r .zero) ρ L bTerm +
              (updateEnv NumTerm.var r .zero r).evalLen ρ L ↔
            0 = 0 * bTerm.evalLen ρ L + 0
          rw [hb', updateEnv_same]; rfl)
        (v0Arith1 (.lt .zero (.mul aTerm bTerm)) (.lt .zero bTerm) rfl rfl fun ρ L h1 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢
          rcases Decidable.em (bTerm.evalLen ρ L = 0) with h0 | h0
          · rw [h0, Nat.mul_zero] at h1; omega
          · omega)
        (v0WL (v0ArithTrue (.eq .zero (.add (.mul .zero bTerm) .zero)) rfl fun ρ L => by
          simp [satArithAtom, NumTerm.evalLen]) (by v0m)))
  have hStep : ∀ z : Nat, max P.boundVar (max (listMaxVar []) (listMaxVar [])) < z →
      V0ExtProof [P.pred (.var z)] [P.pred (.add (.var z) .one)] := by
    intro z hz
    have hzb : baseMax + 4 < z := by dsimp only [P] at hz; omega
    dsimp only [P, mkP]
    let qz := max baseMax (NumTerm.var z).maxVar + 1
    let rz := qz + 1
    let qs := max baseMax (NumTerm.add (.var z) .one).maxVar + 1
    let rs := qs + 1
    have hqeq : qz = z + 1 := by dsimp only [qz, NumTerm.maxVar]; omega
    have hseq : qs = z + 1 := by dsimp only [qs, NumTerm.maxVar]; omega
    refine v0ImpR _ _ ?_
    refine v0SwapL _ _ (v0ImpL _ _
      (v0Arith1 (.lt (.add (.var z) .one) (.mul aTerm bTerm)) (.lt (.var z) (.mul aTerm bTerm))
        rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_)
    refine v0BExElimBnd qz aTerm _ (max rz rs)
      (fun q => .bEx rz bTerm (.eq (.var z) (.add (.mul (.var q) bTerm) (.var rz))))
      (fun q hq => ⟨fun ρ L _ => evalSub_upd_fresh qz (t := bTerm) (by omega) (.var q) ρ L,
        fun sr ρ L _ => by
          have hb1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var qz (.var q)) rz sr)
            (updateEnv NumTerm.var rz sr) ρ L bTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [rz]; omega),
                  updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by dsimp only [rz]; omega)]
          have hz1 : (updateEnv (updateEnv NumTerm.var qz (.var q)) rz sr z).evalLen ρ L =
              (updateEnv NumTerm.var rz sr z).evalLen ρ L := by
            rw [updateEnv_ne _ _ (by dsimp only [rz]; omega),
                updateEnv_ne _ _ (by omega),
                updateEnv_ne _ _ (by dsimp only [rz]; omega)]
          show (updateEnv (updateEnv NumTerm.var qz (.var q)) rz sr z).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var qz (.var q)) rz sr qz).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var qz (.var q)) rz sr) ρ L bTerm +
              (updateEnv (updateEnv NumTerm.var qz (.var q)) rz sr rz).evalLen ρ L ↔
            (updateEnv NumTerm.var rz sr z).evalLen ρ L =
            (updateEnv NumTerm.var rz sr q).evalLen ρ L *
              evalSub (updateEnv NumTerm.var rz sr) ρ L bTerm +
              (updateEnv NumTerm.var rz sr rz).evalLen ρ L
          have hqne : q ≠ rz := by omega
          have hqr : qz ≠ rz := by dsimp only [rz]; omega
          rw [hb1, hz1, updateEnv_ne _ sr hqr, updateEnv_same,
              updateEnv_same, updateEnv_same, updateEnv_ne _ sr hqne]⟩)
      (fun q hq => v0SwapL _ _ (v0BExElimBnd rz bTerm _ (max q (max rz rs))
        (fun r => .eq (.var z) (.add (.mul (.var q) bTerm) (.var r)))
        (fun r hr => fun ρ L _ => by
          have hb' := evalSub_upd_fresh rz (t := bTerm) (by dsimp only [rz]; omega) (.var r) ρ L
          have hqz_ne : q ≠ rz := by omega
          have hzz_ne : z ≠ rz := by dsimp only [rz]; omega
          show (updateEnv NumTerm.var rz (.var r) z).evalLen ρ L =
            (updateEnv NumTerm.var rz (.var r) q).evalLen ρ L *
              evalSub (updateEnv NumTerm.var rz (.var r)) ρ L bTerm +
              (updateEnv NumTerm.var rz (.var r) rz).evalLen ρ L ↔
            ρ z = ρ q * bTerm.evalLen ρ L + ρ r
          rw [hb', updateEnv_ne _ _ hzz_ne, updateEnv_ne _ _ hqz_ne, updateEnv_same]; rfl)
        (fun r hr => by
          have hqne_rs : q ≠ rs := by omega
          have hqs_rs : qs ≠ rs := by dsimp only [rs]; omega
          refine v0ArithOr (.lt (.add (.var r) .one) bTerm) (.le bTerm (.add (.var r) .one)) rfl rfl
            (fun ρ L => by
              simp only [satArithAtom, NumTerm.evalLen]
              exact (Nat.lt_or_ge (ρ r + 1) (bTerm.evalLen ρ L)).imp decide_eq_true decide_eq_true) ?_ ?_
          · refine v0BExWit qs aTerm (.var q) _
              (.bEx rs bTerm (.eq (.add (.var z) .one) (.add (.mul (.var q) bTerm) (.var rs))))
              ⟨fun ρ L _ => evalSub_upd_fresh qs (t := bTerm) (by omega) (.var q) ρ L,
               fun sr ρ L _ => by
                 have hb1 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var qs (.var q)) rs sr)
                   (updateEnv NumTerm.var rs sr) ρ L bTerm fun y hy => by
                     rw [updateEnv_ne _ _ (by dsimp only [rs]; omega),
                         updateEnv_ne _ _ (by omega),
                         updateEnv_ne _ _ (by dsimp only [rs]; omega)]
                 have hz1 : (updateEnv (updateEnv NumTerm.var qs (.var q)) rs sr z).evalLen ρ L =
                     (updateEnv NumTerm.var rs sr z).evalLen ρ L := by
                   rw [updateEnv_ne _ _ (by dsimp only [rs]; omega),
                       updateEnv_ne _ _ (by omega),
                       updateEnv_ne _ _ (by dsimp only [rs]; omega)]
                 show (updateEnv (updateEnv NumTerm.var qs (.var q)) rs sr z).evalLen ρ L + 1 =
                   (updateEnv (updateEnv NumTerm.var qs (.var q)) rs sr qs).evalLen ρ L *
                     evalSub (updateEnv (updateEnv NumTerm.var qs (.var q)) rs sr) ρ L bTerm +
                     (updateEnv (updateEnv NumTerm.var qs (.var q)) rs sr rs).evalLen ρ L ↔
                   (updateEnv NumTerm.var rs sr z).evalLen ρ L + 1 =
                   (updateEnv NumTerm.var rs sr q).evalLen ρ L *
                     evalSub (updateEnv NumTerm.var rs sr) ρ L bTerm +
                     (updateEnv NumTerm.var rs sr rs).evalLen ρ L
                 rw [hb1, hz1, updateEnv_ne _ sr hqs_rs, updateEnv_same,
                     updateEnv_same, updateEnv_same, updateEnv_ne _ sr hqne_rs]⟩
              (v0W (.ax (.lt (.var q) aTerm)) (by v0m) (by v0m))
              (v0BExWit rs bTerm (.add (.var r) .one) _
                (.eq (.add (.var z) .one) (.add (.mul (.var q) bTerm) (.add (.var r) .one)))
                (fun ρ L _ => by
                  have hb' := evalSub_upd_fresh rs (t := bTerm) (by dsimp only [rs]; omega)
                    (.add (.var r) .one) ρ L
                  show (updateEnv NumTerm.var rs (.add (.var r) .one) z).evalLen ρ L + 1 =
                    (updateEnv NumTerm.var rs (.add (.var r) .one) q).evalLen ρ L *
                      evalSub (updateEnv NumTerm.var rs (.add (.var r) .one)) ρ L bTerm +
                      (updateEnv NumTerm.var rs (.add (.var r) .one) rs).evalLen ρ L ↔
                    ρ z + 1 = ρ q * bTerm.evalLen ρ L + (ρ r + 1)
                  rw [hb', updateEnv_ne _ _ (by dsimp only [rs]; omega),
                      updateEnv_ne _ _ hqne_rs, updateEnv_same]; rfl)
                (v0W (.ax (.lt (.add (.var r) .one) bTerm)) (by v0m) (by v0m))
                (v0Arith1 (.eq (.var z) (.add (.mul (.var q) bTerm) (.var r)))
                  (.eq (.add (.var z) .one) (.add (.mul (.var q) bTerm) (.add (.var r) .one)))
                  rfl rfl fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega))
          · refine v0BExWit qs aTerm (.add (.var q) .one) _
              (.bEx rs bTerm (.eq (.add (.var z) .one) (.add (.mul (.add (.var q) .one) bTerm) (.var rs))))
              ⟨fun ρ L _ => evalSub_upd_fresh qs (t := bTerm) (by omega)
                  (.add (.var q) .one) ρ L,
               fun sr ρ L _ => by
                 have hb1 := evalSub_congr_maxVar
                   (updateEnv (updateEnv NumTerm.var qs (.add (.var q) .one)) rs sr)
                   (updateEnv NumTerm.var rs sr) ρ L bTerm fun y hy => by
                     rw [updateEnv_ne _ _ (by dsimp only [rs]; omega),
                         updateEnv_ne _ _ (by omega),
                         updateEnv_ne _ _ (by dsimp only [rs]; omega)]
                 have hz1 : (updateEnv (updateEnv NumTerm.var qs (.add (.var q) .one)) rs sr z).evalLen ρ L =
                     (updateEnv NumTerm.var rs sr z).evalLen ρ L := by
                   rw [updateEnv_ne _ _ (by dsimp only [rs]; omega),
                       updateEnv_ne _ _ (by omega),
                       updateEnv_ne _ _ (by dsimp only [rs]; omega)]
                 show (updateEnv (updateEnv NumTerm.var qs (.add (.var q) .one)) rs sr z).evalLen ρ L + 1 =
                   (updateEnv (updateEnv NumTerm.var qs (.add (.var q) .one)) rs sr qs).evalLen ρ L *
                     evalSub (updateEnv (updateEnv NumTerm.var qs (.add (.var q) .one)) rs sr) ρ L bTerm +
                     (updateEnv (updateEnv NumTerm.var qs (.add (.var q) .one)) rs sr rs).evalLen ρ L ↔
                   (updateEnv NumTerm.var rs sr z).evalLen ρ L + 1 =
                   ((updateEnv NumTerm.var rs sr q).evalLen ρ L + 1) *
                     evalSub (updateEnv NumTerm.var rs sr) ρ L bTerm +
                     (updateEnv NumTerm.var rs sr rs).evalLen ρ L
                 rw [hb1, hz1, updateEnv_ne _ sr hqs_rs, updateEnv_same,
                     updateEnv_same, updateEnv_same, updateEnv_ne _ sr hqne_rs]; rfl⟩
              (v0Arith4 (.lt (.add (.var z) .one) (.mul aTerm bTerm))
                (.eq (.var z) (.add (.mul (.var q) bTerm) (.var r)))
                (.lt (.var r) bTerm) (.le bTerm (.add (.var r) .one))
                (.lt (.add (.var q) .one) aTerm) rfl rfl rfl rfl rfl
                fun ρ L h1 h2 h3 h4 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 h4 ⊢
                  have hreq : ρ r + 1 = bTerm.evalLen ρ L := by omega
                  have hz1 : ρ z + 1 = (ρ q + 1) * bTerm.evalLen ρ L := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  rw [hz1] at h1
                  rcases Decidable.em (ρ q + 1 < aTerm.evalLen ρ L) with hlt | hge
                  · exact hlt
                  · have hle : aTerm.evalLen ρ L * bTerm.evalLen ρ L ≤
                        (ρ q + 1) * bTerm.evalLen ρ L := Nat.mul_le_mul_right _ (by omega)
                    omega)
              (v0BExWit rs bTerm .zero _
                (.eq (.add (.var z) .one) (.add (.mul (.add (.var q) .one) bTerm) .zero))
                (fun ρ L _ => by
                  have hb' := evalSub_upd_fresh rs (t := bTerm) (by dsimp only [rs]; omega) .zero ρ L
                  show (updateEnv NumTerm.var rs .zero z).evalLen ρ L + 1 =
                    ((updateEnv NumTerm.var rs .zero q).evalLen ρ L + 1) *
                      evalSub (updateEnv NumTerm.var rs .zero) ρ L bTerm +
                      (updateEnv NumTerm.var rs .zero rs).evalLen ρ L ↔
                    ρ z + 1 = (ρ q + 1) * bTerm.evalLen ρ L + 0
                  rw [hb', updateEnv_ne _ _ (by dsimp only [rs]; omega),
                      updateEnv_ne _ _ hqne_rs, updateEnv_same]; rfl)
                (v0Arith1 (.lt (.var r) bTerm) (.lt .zero bTerm) rfl rfl fun ρ L h1 => by
                  dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                (v0Arith3 (.eq (.var z) (.add (.mul (.var q) bTerm) (.var r)))
                  (.lt (.var r) bTerm) (.le bTerm (.add (.var r) .one))
                  (.eq (.add (.var z) .one) (.add (.mul (.add (.var q) .one) bTerm) .zero))
                  rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
                    dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
                    rw [Nat.add_mul, Nat.one_mul]; omega)))))
  have hind := v0IndPred P [] [] wTerm hBase hStep
  have hmax : max baseMax wTerm.maxVar + 1 = baseMax + 1 := by dsimp only [baseMax]; omega
  dsimp only [P, mkP] at hind
  rw [hmax] at hind
  exact v0ImpElim _ _ (v0WL hind (by v0m)) (v0W (.ax _) (by v0m) (by v0m))

/-- Pair encoding injectivity in `V⁰`: if `q₁ * b + r₁ = q₂ * b + r₂` with `r₁ < b` and `r₂ < b`,
then `q₁ = q₂ ∧ r₁ = r₂`. -/
def v0_pair_inj (q₁ r₁ q₂ r₂ bTerm : NumTerm) :
    V0ExtProof [.lt r₁ bTerm, .lt r₂ bTerm,
      .eq (.add (.mul q₁ bTerm) r₁) (.add (.mul q₂ bTerm) r₂)]
      [.and (.eq q₁ q₂) (.eq r₁ r₂)] :=
  .andR _ _
    (v0Arith3 (.lt r₁ bTerm) (.lt r₂ bTerm)
      (.eq (.add (.mul q₁ bTerm) r₁) (.add (.mul q₂ bTerm) r₂)) (.eq q₁ q₂)
      rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
        rcases Nat.lt_trichotomy (q₁.evalLen ρ L) (q₂.evalLen ρ L) with hlt | heq | hgt
        · have hle : (q₁.evalLen ρ L + 1) * bTerm.evalLen ρ L ≤
              q₂.evalLen ρ L * bTerm.evalLen ρ L := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at hle; omega
        · exact heq
        · have hle : (q₂.evalLen ρ L + 1) * bTerm.evalLen ρ L ≤
              q₁.evalLen ρ L * bTerm.evalLen ρ L := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at hle; omega)
    (v0Arith3 (.lt r₁ bTerm) (.lt r₂ bTerm)
      (.eq (.add (.mul q₁ bTerm) r₁) (.add (.mul q₂ bTerm) r₂)) (.eq r₁ r₂)
      rfl rfl rfl rfl fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢
        rcases Nat.lt_trichotomy (q₁.evalLen ρ L) (q₂.evalLen ρ L) with hlt | heq | hgt
        · have hle : (q₁.evalLen ρ L + 1) * bTerm.evalLen ρ L ≤
              q₂.evalLen ρ L * bTerm.evalLen ρ L := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at hle; omega
        · rw [heq] at h3; omega
        · have hle : (q₂.evalLen ρ L + 1) * bTerm.evalLen ρ L ≤
              q₁.evalLen ρ L * bTerm.evalLen ρ L := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at hle; omega)

/-- Pair encoding upper bound in `V⁰`: if `q < a` and `r < b`, then `q * b + r < a * b`. -/
def v0_pair_lt (q r aTerm bTerm : NumTerm) :
    V0ExtProof [.lt q aTerm, .lt r bTerm] [.lt (.add (.mul q bTerm) r) (.mul aTerm bTerm)] :=
  v0Arith2 (.lt q aTerm) (.lt r bTerm) (.lt (.add (.mul q bTerm) r) (.mul aTerm bTerm))
    rfl rfl rfl fun ρ L h1 h2 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
      have hle : (q.evalLen ρ L + 1) * bTerm.evalLen ρ L ≤
          aTerm.evalLen ρ L * bTerm.evalLen ρ L := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at hle; omega

/-! ## Section 2: `VL` Functional-Graph `PATH` Lifting (`VLFuncGraphSpec`, `vl_det_func_path`) -/

/-- Specification of a `Σ^B_0`-definable functional transition relation `step(uVar, vVar)` on
vertices `[0, aTerm)` for `sTerm` deterministic steps inside `VL`. -/
structure VLFuncGraphSpec where
  -- Numeric variable indexing source vertex `u < aTerm`.
  uVar : Nat
  -- Numeric variable indexing target vertex `v < aTerm`.
  vVar : Nat
  -- Distinctness of `uVar` and `vVar`.
  vars_distinct : uVar ≠ vVar
  -- Number of vertices `aTerm`.
  aTerm : NumTerm
  -- Number of path steps `sTerm`.
  sTerm : NumTerm
  -- Freshness of `(uVar, vVar)` relative to `aTerm`.
  aTerm_fresh : aTerm.maxVar < min uVar vVar
  -- Freshness of `(uVar, vVar)` relative to `sTerm`.
  sTerm_fresh : sTerm.maxVar < min uVar vVar
  -- `Σ^B_0` transition relation `step(uVar, vVar)`.
  step : SigmaB0Form

/-- Upper bound on all numeric variables occurring in a `VLFuncGraphSpec`. -/
def VLFuncGraphSpec.maxNumVar (spec : VLFuncGraphSpec) : Nat :=
  max (max spec.uVar spec.vVar) (max spec.step.maxVar (max spec.aTerm.maxVar spec.sTerm.maxVar))

/-- Upper bound on all string variables occurring in a `VLFuncGraphSpec`. -/
def VLFuncGraphSpec.maxStrVar (spec : VLFuncGraphSpec) : Nat :=
  max (sigmaB0MaxStrVar spec.step) (max (numTermMaxStrVar spec.aTerm) (numTermMaxStrVar spec.sTerm))

/-- Checks whether string variable `Y` occurs anywhere in a `VLFuncGraphSpec`. -/
def VLFuncGraphSpec.hasStrVar (spec : VLFuncGraphSpec) (Y : Nat) : Bool :=
  spec.aTerm.hasStrVar Y || spec.sTerm.hasStrVar Y || spec.step.hasStrVar Y

/-- Any string variable strictly above `spec.maxStrVar` does not occur in `spec`. -/
theorem VLFuncGraphSpec.hasStrVar_of_gt (spec : VLFuncGraphSpec) {Y : Nat}
    (hY : spec.maxStrVar < Y) : spec.hasStrVar Y = false := by
  dsimp only [VLFuncGraphSpec.maxStrVar] at hY
  dsimp only [VLFuncGraphSpec.hasStrVar]
  simp only [Bool.or_eq_false_iff]
  exact ⟨⟨numTerm_hasStrVar_of_gt spec.aTerm (by omega),
    numTerm_hasStrVar_of_gt spec.sTerm (by omega)⟩,
    sigmaB0_hasStrVar_of_gt spec.step (by omega)⟩

/-- Substitution of fresh numeric variables `(u, v)` into `spec.step`. -/
abbrev VLFuncGraphSpec.stepAt (spec : VLFuncGraphSpec) (u v : Nat) : SigmaB0Form :=
  (spec.step.substNum spec.uVar (.var u)).substNum spec.vVar (.var v)

private theorem freshen_next_ge : ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (nx : Nat),
    nx ≤ (φ.freshen ren nx).2
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => Nat.le_refl _
  | .neg φ, ren, nx => freshen_next_ge φ ren nx
  | .and φ₁ φ₂, ren, nx | .or φ₁ φ₂, ren, nx =>
      Nat.le_trans (freshen_next_ge φ₁ ren nx) (freshen_next_ge φ₂ ren (φ₁.freshen ren nx).2)
  | .bAll y _ φ, ren, nx | .bEx y _ φ, ren, nx =>
      Nat.le_trans (Nat.le_succ nx) (freshen_next_ge φ (updateEnv ren y nx) (nx + 1))

/-- Shape invariance for `detEdgeForm E a u v` under arbitrary term environments. -/
theorem sameArithShapeEnv_detEdge {C : List SigmaB0Form} (E : Nat)
    (s₁ s₂ : Nat → NumTerm) (a₁ a₂ u₁ u₂ v₁ v₂ : NumTerm)
    (ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hv : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    SameArithShapeEnv C s₁ s₂ (detEdgeForm E a₁ u₁ v₁) (detEdgeForm E a₂ u₂ v₂) := by
  dsimp only [detEdgeForm]
  let w1 := max a₁.maxVar (max u₁.maxVar v₁.maxVar) + 1
  let w2 := max a₂.maxVar (max u₂.maxVar v₂.maxVar) + 1
  have ha_w : ∀ (sw : NumTerm) (ρ L : Nat → Nat), satArithList C ρ L →
      evalSub (updateEnv s₁ w1 sw) ρ L a₁ = evalSub (updateEnv s₂ w2 sw) ρ L a₂ := fun sw ρ L hC => by
    rw [evalSub_congr_maxVar (updateEnv s₁ w1 sw) s₁ ρ L a₁ (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [w1]; omega)]),
        evalSub_congr_maxVar (updateEnv s₂ w2 sw) s₂ ρ L a₂ (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [w2]; omega)])]
    exact ha ρ L hC
  have hu_w : ∀ (sw : NumTerm) (ρ L : Nat → Nat), satArithList C ρ L →
      evalSub (updateEnv s₁ w1 sw) ρ L u₁ = evalSub (updateEnv s₂ w2 sw) ρ L u₂ := fun sw ρ L hC => by
    rw [evalSub_congr_maxVar (updateEnv s₁ w1 sw) s₁ ρ L u₁ (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [w1]; omega)]),
        evalSub_congr_maxVar (updateEnv s₂ w2 sw) s₂ ρ L u₂ (fun y hy => by
          rw [updateEnv_ne _ _ (by dsimp only [w2]; omega)])]
    exact hu ρ L hC
  refine ⟨⟨⟨rfl, fun ρ L hC => by
      show evalSub s₁ ρ L u₁ * evalSub s₁ ρ L a₁ + evalSub s₁ ρ L v₁ =
        evalSub s₂ ρ L u₂ * evalSub s₂ ρ L a₂ + evalSub s₂ ρ L v₂
      rw [hu ρ L hC, ha ρ L hC, hv ρ L hC]⟩,
    ⟨hv, fun sw => ⟨rfl, fun ρ L hC => by
      show evalSub (updateEnv s₁ w1 sw) ρ L u₁ * evalSub (updateEnv s₁ w1 sw) ρ L a₁ +
          (updateEnv s₁ w1 sw w1).evalLen ρ L =
        evalSub (updateEnv s₂ w2 sw) ρ L u₂ * evalSub (updateEnv s₂ w2 sw) ρ L a₂ +
          (updateEnv s₂ w2 sw w2).evalLen ρ L
      rw [hu_w sw ρ L hC, ha_w sw ρ L hC, updateEnv_same, updateEnv_same]⟩⟩⟩,
   ⟨⟨ha, fun sw => ⟨rfl, fun ρ L hC => by
      show evalSub (updateEnv s₁ w1 sw) ρ L u₁ * evalSub (updateEnv s₁ w1 sw) ρ L a₁ +
          (updateEnv s₁ w1 sw w1).evalLen ρ L =
        evalSub (updateEnv s₂ w2 sw) ρ L u₂ * evalSub (updateEnv s₂ w2 sw) ρ L a₂ +
          (updateEnv s₂ w2 sw w2).evalLen ρ L
      rw [hu_w sw ρ L hC, ha_w sw ρ L hC, updateEnv_same, updateEnv_same]⟩⟩,
    fun ρ L hC => by
      show evalSub s₁ ρ L v₁ = evalSub s₁ ρ L u₁ ↔ evalSub s₂ ρ L v₂ = evalSub s₂ ρ L u₂
      rw [hv ρ L hC, hu ρ L hC]⟩⟩

/-- General substitution-environment shape invariance for variable-to-variable `substNum`:
`SameArithShapeEnv A (updateEnv s x (s m)) s ψ (ψ.substNum x (.var m))`. -/
theorem sameArithShapeEnv_substVar {A : List SigmaB0Form} (x m : Nat) (ψ : SigmaB0Form)
    (s : Nat → NumTerm) :
    SameArithShapeEnv A (updateEnv s x (s m)) s ψ (ψ.substNum x (.var m)) := by
  let tm := s m
  have hterm : ∀ (s' : Nat → NumTerm) (_ : s' m = tm) (t : NumTerm) (ρ L : Nat → Nat),
      evalSub (updateEnv s' x tm) ρ L t = evalSub s' ρ L (t.substNum x (.var m)) := by
    intro s' hm' t ρ L
    induction t with
    | zero | one | len _ => rfl
    | var z =>
        dsimp only [NumTerm.substNum, evalSub, NumTerm.evalLen]
        rcases Decidable.em (z = x) with rfl | hz
        · simp [updateEnv, hm']
        · simp [updateEnv, hz]
    | add a b iha ihb => exact congrArg₂ (· + ·) iha ihb
    | mul a b iha ihb => exact congrArg₂ (· * ·) iha ihb
  have hfreshen : ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (nx : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ y ≤ φ.maxVar, ren y < nx) →
      (∀ y ≤ φ.maxVar, s₁ y = s₂ (ren y)) →
      SameArithShapeEnv A s₁ s₂ φ (φ.freshen ren nx).1 := by
    intro φ; induction φ with
    | eq a b | le a b | lt a b =>
        intro ren _ s₁ s₂ _ hs ρ L _
        have ha : evalSub s₁ ρ L a = evalSub s₂ ρ L (a.mapVar ren) :=
          (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (s₂ z).evalLen ρ L) L a
            (fun y hy => by rw [hs y (Nat.le_trans hy (Nat.le_max_left _ _))])).symm
        have hb : evalSub s₁ ρ L b = evalSub s₂ ρ L (b.mapVar ren) :=
          (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (s₂ z).evalLen ρ L) L b
            (fun y hy => by rw [hs y (Nat.le_trans hy (Nat.le_max_right _ _))])).symm
        rw [ha, hb]
    | mem a _ =>
        intro ren _ s₁ s₂ _ hs
        exact ⟨rfl, fun ρ L _ => (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
          (fun z => (s₂ z).evalLen ρ L) L a (fun y hy => by rw [hs y hy])).symm⟩
    | const _ => intro _ _ _ _ _ _; rfl
    | neg φ ih => intro ren nx s₁ s₂ hlt hs; exact ih ren nx s₁ s₂ hlt hs
    | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
        intro ren nx s₁ s₂ hlt hs
        exact ⟨ih1 ren nx s₁ s₂ (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => hs y (Nat.le_trans hy (Nat.le_max_left _ _))),
          ih2 ren (φ₁.freshen ren nx).2 s₁ s₂
            (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _)))
              (freshen_next_ge φ₁ ren nx))
            (fun y hy => hs y (Nat.le_trans hy (Nat.le_max_right _ _)))⟩
    | bAll y b φ ih | bEx y b φ ih =>
        intro ren nx s₁ s₂ hlt hs
        refine ⟨fun ρ L _ => (NumTerm.evalLen_mapVar ren (fun z => (s₁ z).evalLen ρ L)
            (fun z => (s₂ z).evalLen ρ L) L b
            (fun z hz => by
              rw [hs z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))])).symm,
          fun t => ih (updateEnv ren y nx) (nx + 1) (updateEnv s₁ y t) (updateEnv s₂ nx t)
            (fun z hz => by
              rcases Decidable.em (z = y) with rfl | hzy
              · simp [updateEnv]
              · simp only [updateEnv, hzy, ↓reduceIte]
                exact Nat.lt_succ_of_lt (hlt z (Nat.le_trans hz
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
            (fun z hz => by
              rcases Decidable.em (z = y) with rfl | hzy
              · simp [updateEnv]
              · have hne : ren z ≠ nx := Nat.ne_of_lt (hlt z (Nat.le_trans hz
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
                simp only [updateEnv, hzy, hne, ↓reduceIte]
                exact hs z (Nat.le_trans hz (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))⟩
  have hraw : ∀ (φ : SigmaB0Form) (s' : Nat → NumTerm),
      φ.boundVarsGe (m + 1) → s' m = tm →
      SameArithShapeEnv A (updateEnv s' x tm) s' φ (φ.substNumRaw x (.var m)) := by
    intro φ; induction φ with
    | eq a b | le a b | lt a b =>
        intro s' _ hm' ρ L _; rw [hterm s' hm' a ρ L, hterm s' hm' b ρ L]
    | mem a _ => intro s' _ hm'; exact ⟨rfl, fun ρ L _ => hterm s' hm' a ρ L⟩
    | const _ => intro _ _ _; rfl
    | neg φ ih => intro s' hbv hm'; exact ih s' hbv hm'
    | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
        intro s' hbv hm'; exact ⟨ih1 s' hbv.1 hm', ih2 s' hbv.2 hm'⟩
    | bAll y b φ ih | bEx y b φ ih =>
        intro s' hbv hm'
        have hyne : y ≠ m := by dsimp only [SigmaB0Form.boundVarsGe] at hbv; omega
        refine ⟨fun ρ L _ => hterm s' hm' b ρ L, fun t => ?_⟩
        rcases Decidable.em (y = x) with rfl | hyx
        · simp only [↓reduceIte]
          exact sameArithShapeEnv_self A φ _ _ fun z _ _ _ _ => by
            rcases Decidable.em (z = y) with rfl | hzy
            · simp [updateEnv]
            · simp [updateEnv, hzy]
        · simp only [hyx, ↓reduceIte]
          have hsw : updateEnv (updateEnv s' x tm) y t = updateEnv (updateEnv s' y t) x tm :=
            updateEnv_swap_term (Ne.symm hyx) tm t s'
          rw [hsw]
          exact ih (updateEnv s' y t) hbv.2 (by rw [updateEnv_ne _ _ (Ne.symm hyne), hm'])
  let nx := max ψ.maxVar (NumTerm.var m).maxVar + 1
  have h1 := hfreshen ψ id nx (updateEnv s x tm) (updateEnv s x tm)
    (fun y hy => by dsimp only [id, nx]; omega) (fun _ _ => rfl)
  have hbv : (ψ.freshen id nx).1.boundVarsGe (m + 1) :=
    boundVarsGe_mono (by dsimp only [nx, NumTerm.maxVar]; omega) _ (ψ.freshen_boundVarsGe id nx)
  exact sameArithShapeEnv_trans h1 (hraw _ s hbv rfl)

/-- `SameArithShapeEnv` relating `spec.step` under `(uVar ↦ u, vVar ↦ v)` to `spec.stepAt u v`. -/
theorem VLFuncGraphSpec.stepAt_shape (spec : VLFuncGraphSpec) {A : List SigmaB0Form} (u v : Nat)
    (hu : spec.maxNumVar < u) (_hv : spec.maxNumVar < v) :
    SameArithShapeEnv A
      (updateEnv (updateEnv NumTerm.var spec.uVar (.var u)) spec.vVar (.var v))
      NumTerm.var spec.step (spec.stepAt u v) := by
  have h1 := sameArithShapeEnv_substVar (A := A) spec.uVar u spec.step
    (updateEnv NumTerm.var spec.vVar (.var v))
  have h2 := sameArithShapeEnv_substVar (A := A) spec.vVar v
    (spec.step.substNum spec.uVar (.var u)) NumTerm.var
  have huv : u ≠ spec.vVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hu; omega
  rw [updateEnv_ne _ _ huv, updateEnv_swap_term (Ne.symm spec.vars_distinct)] at h1
  exact sameArithShapeEnv_trans h1 h2

/-- `V⁰` congruence of `spec.stepAt` under equalities `u₁ = u₂` and `v₁ = v₂`. -/
def VLFuncGraphSpec.stepAt_eq (spec : VLFuncGraphSpec) (u₁ v₁ u₂ v₂ : Nat)
    (hu₁ : spec.maxNumVar < u₁) (hv₁ : spec.maxNumVar < v₁)
    (hu₂ : spec.maxNumVar < u₂) (hv₂ : spec.maxNumVar < v₂) :
    V0ExtProof [.eq (.var u₁) (.var u₂), .eq (.var v₁) (.var v₂), spec.stepAt u₁ v₁]
      [spec.stepAt u₂ v₂] := by
  let A := [SigmaB0Form.eq (.var u₁) (.var u₂), .eq (.var v₁) (.var v₂)]
  let s₁ := updateEnv (updateEnv NumTerm.var spec.uVar (.var u₁)) spec.vVar (.var v₁)
  let s₂ := updateEnv (updateEnv NumTerm.var spec.uVar (.var u₂)) spec.vVar (.var v₂)
  have hmid : SameArithShapeEnv A s₁ s₂ spec.step spec.step :=
    sameArithShapeEnv_self A spec.step s₁ s₂ fun y _ ρ L hA => by
      have he1 : ρ u₁ = ρ u₂ := of_decide_eq_true (hA _ List.mem_cons_self)
      have he2 : ρ v₁ = ρ v₂ := of_decide_eq_true (hA _ (List.mem_cons_of_mem _ List.mem_cons_self))
      dsimp only [s₁, s₂]
      rcases Decidable.em (y = spec.vVar) with rfl | hyv
      · simp [updateEnv, he2]
      · rcases Decidable.em (y = spec.uVar) with rfl | hyu
        · simp [updateEnv, hyv, he1]
        · simp [updateEnv, hyv, hyu]
  have htot := sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ (spec.stepAt_shape u₁ v₁ hu₁ hv₁))
    (sameArithShapeEnv_trans hmid (spec.stepAt_shape u₂ v₂ hu₂ hv₂))
  have hsh := (v0ShapeEqCond A (fun φ hφ => by
    rcases List.mem_cons.mp hφ with rfl | h2; · rfl
    · rcases List.mem_singleton.mp h2 with rfl; rfl) _ _ htot).1
  exact v0WL hsh (by v0m)

/-- Pure `Σ^B_0` path-trace specification `funcPathForm spec Y` for a `Σ^B_0`-defined functional
graph `spec`: `Y[0, v] ↔ v = 0` and `Y[t + 1, v] ↔ ∃ u < a, Y[t, u] ∧ spec.step(u, v)`. -/
def funcPathForm (spec : VLFuncGraphSpec) (Y : Nat) : SigmaB0Form :=
  let t := spec.maxNumVar + 1
  .and
    (.bAll spec.vVar spec.aTerm (.iff (.mem (.var spec.vVar) Y) (.eq (.var spec.vVar) .zero)))
    (.bAll t spec.sTerm (.bAll spec.vVar spec.aTerm
      (.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var spec.vVar)) Y)
        (.bEx spec.uVar spec.aTerm
          (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) Y) spec.step)))))

/-- Renaming `Y` to `Z` in `funcPathForm spec Y` produces `funcPathForm spec Z` when `Y` is fresh
for `spec`. -/
theorem sigmaB0RenameStr_funcPathForm (spec : VLFuncGraphSpec) (Y Z : Nat)
    (hY : spec.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (funcPathForm spec Y) = funcPathForm spec Z := by
  dsimp only [VLFuncGraphSpec.hasStrVar] at hY
  simp only [Bool.or_eq_false_iff] at hY
  dsimp only [funcPathForm, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  rw [numTermRenameStr_unused Y Z spec.aTerm hY.1.1,
      numTermRenameStr_unused Y Z spec.sTerm hY.1.2,
      sigmaB0RenameStr_unused Y Z spec.step hY.2]
  simp

/-- `funcPathForm spec Y` does not reference any string variable `Z ≠ Y` absent from `spec`. -/
theorem funcPathForm_hasStrVar (spec : VLFuncGraphSpec) (Y Z : Nat)
    (hZ : spec.hasStrVar Z = false) (hne : Z ≠ Y) :
    (funcPathForm spec Y).hasStrVar Z = false := by
  dsimp only [VLFuncGraphSpec.hasStrVar] at hZ
  simp only [Bool.or_eq_false_iff] at hZ
  dsimp only [funcPathForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZ.1.1, hZ.1.2, hZ.2, Ne.symm hne]

/-- **Functional-Graph `PATH` Lifting inside `VL` (`vl_det_func_path`):**
Given any `Σ^B_0` transition relation `spec.step` proved total and functional on `[0, aTerm)` in
`V⁰`, `VL` proves the existence of its step-by-step path trace `funcPathForm spec Y` of length
`(sTerm + 1) * aTerm`. -/
def vl_det_func_path (spec : VLFuncGraphSpec) (Y : Nat) (hY : spec.hasStrVar Y = false)
    (hTot : ∀ u, spec.maxNumVar < u →
      V0ExtProof [.lt (.var u) spec.aTerm]
        [.bEx spec.vVar spec.aTerm (spec.step.substNum spec.uVar (.var u))])
    (hFun : ∀ u v₁ v₂, spec.maxNumVar < u → spec.maxNumVar < v₁ → spec.maxNumVar < v₂ →
      V0ExtProof [.lt (.var u) spec.aTerm, .lt (.var v₁) spec.aTerm, .lt (.var v₂) spec.aTerm,
        spec.stepAt u v₁, spec.stepAt u v₂] [.eq (.var v₁) (.var v₂)])
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form) :
    VLProof L Γ (.bExStr Y (pathLenTerm spec.aTerm spec.sTerm) (funcPathForm spec Y) :: Δ) := by
  suffices h0 : VLProof [] [] [.bExStr Y (pathLenTerm spec.aTerm spec.sTerm) (funcPathForm spec Y)] from
    cnLiftSingleton L Γ Δ h0
  let E := max spec.maxStrVar Y + 1
  let P := E + 1
  have hE_spec : spec.hasStrVar E = false := spec.hasStrVar_of_gt (by dsimp only [E]; omega)
  have hP_spec : spec.hasStrVar P = false := spec.hasStrVar_of_gt (by dsimp only [P, E]; omega)
  have hEP : P ≠ E := by dsimp only [P]; omega
  have hEY : E ≠ Y := by dsimp only [E]; omega
  have hPY : P ≠ Y := by dsimp only [P, E]; omega
  dsimp only [VLFuncGraphSpec.hasStrVar] at hE_spec hP_spec
  simp only [Bool.or_eq_false_iff] at hE_spec hP_spec
  have hE_a : spec.aTerm.hasStrVar E = false := hE_spec.1.1
  have hE_s : spec.sTerm.hasStrVar E = false := hE_spec.1.2
  have hE_st : spec.step.hasStrVar E = false := hE_spec.2
  have hP_a : spec.aTerm.hasStrVar P = false := hP_spec.1.1
  have hP_s : spec.sTerm.hasStrVar P = false := hP_spec.1.2
  have hP_st : spec.step.hasStrVar P = false := hP_spec.2
  -- Materialize the adjacency matrix `E` of length `aTerm * aTerm` for `spec.step`.
  let idxVar := spec.maxNumVar + 1
  let ePsi : SigmaB0Form :=
    .bEx spec.uVar spec.aTerm (.bEx spec.vVar spec.aTerm
      (.and (.eq (.var idxVar) (.add (.mul (.var spec.uVar) spec.aTerm) (.var spec.vVar)))
        spec.step))
  let eDef : SigmaB0Form :=
    .bAll idxVar (.mul spec.aTerm spec.aTerm) (.iff (.mem (.var idxVar) E) ePsi)
  have hE_aa : (NumTerm.mul spec.aTerm spec.aTerm).hasStrVar E = false := by
    simp [NumTerm.hasStrVar, hE_a]
  have hE_psi : ePsi.hasStrVar E = false := by
    simp [ePsi, SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hE_a, hE_st]
  have hIdx_lt : (NumTerm.mul spec.aTerm spec.aTerm).maxVar < idxVar := by
    dsimp only [idxVar, VLFuncGraphSpec.maxNumVar, NumTerm.maxVar]; omega
  refine cnCompCut E (.mul spec.aTerm spec.aTerm) ePsi idxVar hIdx_lt hE_aa hE_psi
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨Ne.symm hEY, by simp [pathLenTerm, NumTerm.hasStrVar, hE_a, hE_s]⟩,
        funcPathForm_hasStrVar spec Y E (by simp [VLFuncGraphSpec.hasStrVar, hE_a, hE_s, hE_st]) hEY⟩) ?_
  -- Apply `pathAx` to `E` to obtain `P` satisfying `pathForm E P aTerm sTerm`.
  refine .cutSigmaB1 P P (pathLenTerm spec.aTerm spec.sTerm) (pathForm E P spec.aTerm spec.sTerm)
    (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨Ne.symm hEP, by simp [NumTerm.hasStrVar, hP_a]⟩)
    (by simp [pathLenTerm, NumTerm.hasStrVar, hP_a, hP_s])
    (fun γ hγ => by
      rcases List.mem_singleton.mp hγ with rfl
      dsimp only [eDef, ePsi, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
      simp [hP_a, hP_st, Ne.symm hEP])
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      simp only [SigmaB1Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨Ne.symm hPY, by simp [pathLenTerm, NumTerm.hasStrVar, hP_a, hP_s]⟩,
        funcPathForm_hasStrVar spec Y P (by simp [VLFuncGraphSpec.hasStrVar, hP_a, hP_s, hP_st]) hPY⟩)
    (Or.inl rfl)
    (.pathAx rfl E P spec.aTerm spec.sTerm hEP hP_a hP_s) ?_
  rw [sigmaB0RenameStr_self]
  refine .exStrRename Y P (pathLenTerm spec.aTerm spec.sTerm) (funcPathForm spec Y) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_funcPathForm spec Y P hY]
  refine cnV0ExtSingle ?_
  -- Pure `V0ExtProof`: from `pathForm E P a s` and `eDef`, derive `funcPathForm spec P`.
  -- Step A: `eDef, u < a, v < a ⊢ E[u * a + v] ↔ spec.stepAt u v`.
  have hE_iff : ∀ u v, spec.maxNumVar + 1 < u → spec.maxNumVar + 1 < v →
      V0ExtProof [eDef, .lt (.var u) spec.aTerm, .lt (.var v) spec.aTerm]
        [(SigmaB0Form.mem (.add (.mul (.var u) spec.aTerm) (.var v)) E).iff (spec.stepAt u v)] := by
    intro u v hu hv
    have huM : spec.maxNumVar < u := by omega
    have hvM : spec.maxNumVar < v := by omega
    have hidx_ne_u : idxVar ≠ spec.uVar := by dsimp only [idxVar, VLFuncGraphSpec.maxNumVar]; omega
    have hidx_ne_v : idxVar ≠ spec.vVar := by dsimp only [idxVar, VLFuncGraphSpec.maxNumVar]; omega
    let uvTerm : NumTerm := .add (.mul (.var u) spec.aTerm) (.var v)
    have huv_upd : ∀ (s : Nat → NumTerm) (ρ L : Nat → Nat),
        s u = .var u → s v = .var v → (∀ y ≤ spec.aTerm.maxVar, s y = .var y) →
        evalSub s ρ L uvTerm = uvTerm.evalLen ρ L := fun s ρ L hsu hsv hsa => by
      have ha0 := evalSub_congr_maxVar s NumTerm.var ρ L spec.aTerm fun y hy => by rw [hsa y hy]
      show (s u).evalLen ρ L * evalSub s ρ L spec.aTerm + (s v).evalLen ρ L =
        ρ u * spec.aTerm.evalLen ρ L + ρ v
      rw [hsu, hsv, ha0]; rfl
    have hu_ne_u : u ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hu; omega
    have hu_ne_v : u ≠ spec.vVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hu; omega
    have hv_ne_u : v ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hv; omega
    have hv_ne_v : v ≠ spec.vVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hv; omega
    let ePsiAt : SigmaB0Form :=
      .bEx spec.uVar spec.aTerm (.bEx spec.vVar spec.aTerm
        (.and (.eq uvTerm (.add (.mul (.var spec.uVar) spec.aTerm) (.var spec.vVar))) spec.step))
    have hshape_e : SameArithShapeEnv [] (updateEnv NumTerm.var idxVar uvTerm) NumTerm.var
        (.iff (.mem (.var idxVar) E) ePsi) (.iff (.mem uvTerm E) ePsiAt) := by
      refine sameArithShapeEnv_iff ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩
        ⟨fun ρ L _ => evalSub_upd_fresh idxVar (t := spec.aTerm)
          (by dsimp only [idxVar, VLFuncGraphSpec.maxNumVar]; omega) uvTerm ρ L, fun su =>
          ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by have := spec.aTerm_fresh; omega),
                updateEnv_ne _ _ (by dsimp only [idxVar, VLFuncGraphSpec.maxNumVar]; omega),
                updateEnv_ne _ _ (by have := spec.aTerm_fresh; omega)],
           fun sv => ⟨fun ρ L _ => by
             have ha1 : evalSub (updateEnv (updateEnv (updateEnv NumTerm.var idxVar uvTerm) spec.uVar su) spec.vVar sv)
                 ρ L spec.aTerm =
                 evalSub (updateEnv (updateEnv NumTerm.var spec.uVar su) spec.vVar sv) ρ L spec.aTerm :=
               evalSub_congr_maxVar _ _ ρ L spec.aTerm fun y hy => by
                 rw [updateEnv_ne _ _ (by have := spec.aTerm_fresh; omega),
                     updateEnv_ne _ _ (by have := spec.aTerm_fresh; omega),
                     updateEnv_ne _ _ (by dsimp only [idxVar, VLFuncGraphSpec.maxNumVar]; omega),
                     updateEnv_ne _ _ (by have := spec.aTerm_fresh; omega),
                     updateEnv_ne _ _ (by have := spec.aTerm_fresh; omega)]
             have huv1 : evalSub (updateEnv (updateEnv NumTerm.var spec.uVar su) spec.vVar sv) ρ L uvTerm =
                 uvTerm.evalLen ρ L := by
               have ha0 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var spec.uVar su) spec.vVar sv)
                 NumTerm.var ρ L spec.aTerm fun y hy => by
                   have := spec.aTerm_fresh; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
               have hu_ne_u : u ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hu; omega
               have hu_ne_v : u ≠ spec.vVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hu; omega
               have hv_ne_u : v ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hv; omega
               have hv_ne_v : v ≠ spec.vVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hv; omega
               show (updateEnv (updateEnv NumTerm.var spec.uVar su) spec.vVar sv u).evalLen ρ L *
                   evalSub (updateEnv (updateEnv NumTerm.var spec.uVar su) spec.vVar sv) ρ L spec.aTerm +
                   (updateEnv (updateEnv NumTerm.var spec.uVar su) spec.vVar sv v).evalLen ρ L =
                 ρ u * spec.aTerm.evalLen ρ L + ρ v
               rw [ha0, updateEnv_ne _ sv hu_ne_v, updateEnv_ne _ su hu_ne_u,
                   updateEnv_ne _ sv hv_ne_v, updateEnv_ne _ su hv_ne_u]; rfl
             let envL := updateEnv (updateEnv (updateEnv NumTerm.var idxVar uvTerm) spec.uVar su) spec.vVar sv
             let envR := updateEnv (updateEnv NumTerm.var spec.uVar su) spec.vVar sv
             show (envL idxVar).evalLen ρ L =
               (envL spec.uVar).evalLen ρ L * evalSub envL ρ L spec.aTerm + (envL spec.vVar).evalLen ρ L ↔
               evalSub envR ρ L uvTerm =
               (envR spec.uVar).evalLen ρ L * evalSub envR ρ L spec.aTerm + (envR spec.vVar).evalLen ρ L
             dsimp only [envL, envR]
             rw [ha1, huv1, updateEnv_ne _ sv hidx_ne_v, updateEnv_ne _ su hidx_ne_u, updateEnv_same,
                 updateEnv_ne _ sv spec.vars_distinct, updateEnv_same, updateEnv_same,
                 updateEnv_ne _ sv spec.vars_distinct, updateEnv_same, updateEnv_same],
            sameArithShapeEnv_self [] spec.step _ _ fun y hy ρ L _ => by
              rcases Decidable.em (y = spec.vVar) with rfl | hyv
              · simp [updateEnv]
              · rcases Decidable.em (y = spec.uVar) with rfl | hyu
                · simp [updateEnv, hyv]
                · have hyi : y ≠ idxVar := by
                    dsimp only [idxVar, VLFuncGraphSpec.maxNumVar]; omega
                  simp [updateEnv, hyv, hyu, hyi]⟩⟩⟩
    refine v0BAllUse idxVar (.mul spec.aTerm spec.aTerm) uvTerm _ (.iff (.mem uvTerm E) ePsiAt)
      hshape_e (v0W (v0_pair_lt (.var u) (.var v) spec.aTerm spec.aTerm) (by v0m) (by v0m)) ?_
    -- Show `ePsiAt ↔ spec.stepAt u v`.
    have heq : V0ExtProof [.lt (.var u) spec.aTerm, .lt (.var v) spec.aTerm]
        [ePsiAt.iff (spec.stepAt u v)] := by
      refine v0IffR _ _ ?_ ?_
      · refine v0BExElimBnd spec.uVar spec.aTerm _ (max u v)
          (fun u' => .bEx spec.vVar spec.aTerm
            (.and (.eq uvTerm (.add (.mul (.var u') spec.aTerm) (.var spec.vVar)))
              (spec.step.substNum spec.uVar (.var u'))))
          (fun u' hu' => ⟨fun ρ L _ => evalSub_upd_fresh spec.uVar (t := spec.aTerm)
              (by have := spec.aTerm_fresh; omega) (.var u') ρ L,
            fun sv => ⟨fun ρ L _ => by
              have h1L := huv_upd (updateEnv (updateEnv NumTerm.var spec.uVar (.var u')) spec.vVar sv) ρ L
                (by rw [updateEnv_ne _ sv hu_ne_v, updateEnv_ne _ _ hu_ne_u])
                (by rw [updateEnv_ne _ sv hv_ne_v, updateEnv_ne _ _ hv_ne_u])
                (fun y hy => by have := spec.aTerm_fresh; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
              have h1R := huv_upd (updateEnv NumTerm.var spec.vVar sv) ρ L
                (by rw [updateEnv_ne _ sv hu_ne_v])
                (by rw [updateEnv_ne _ sv hv_ne_v])
                (fun y hy => by have := spec.aTerm_fresh; rw [updateEnv_ne _ _ (by omega)])
              have h2 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var spec.uVar (.var u')) spec.vVar sv)
                (updateEnv NumTerm.var spec.vVar sv) ρ L spec.aTerm fun y hy => by
                  have := spec.aTerm_fresh
                  rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
              have hu'v : u' ≠ spec.vVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hu hv; omega
              show evalSub (updateEnv (updateEnv NumTerm.var spec.uVar (.var u')) spec.vVar sv) ρ L uvTerm =
                (updateEnv (updateEnv NumTerm.var spec.uVar (.var u')) spec.vVar sv spec.uVar).evalLen ρ L *
                  evalSub (updateEnv (updateEnv NumTerm.var spec.uVar (.var u')) spec.vVar sv) ρ L spec.aTerm +
                  (updateEnv (updateEnv NumTerm.var spec.uVar (.var u')) spec.vVar sv spec.vVar).evalLen ρ L ↔
                evalSub (updateEnv NumTerm.var spec.vVar sv) ρ L uvTerm =
                (updateEnv NumTerm.var spec.vVar sv u').evalLen ρ L *
                  evalSub (updateEnv NumTerm.var spec.vVar sv) ρ L spec.aTerm +
                  (updateEnv NumTerm.var spec.vVar sv spec.vVar).evalLen ρ L
              rw [h1L, h1R, h2, updateEnv_ne _ sv spec.vars_distinct, updateEnv_same, updateEnv_same,
                  updateEnv_same, updateEnv_ne _ sv hu'v],
             by
               have hu'v : u' ≠ spec.vVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hu hv; omega
               have hsub := sameArithShapeEnv_substVar (A := []) spec.uVar u' spec.step
                 (updateEnv NumTerm.var spec.vVar sv)
               rw [updateEnv_ne _ _ hu'v, updateEnv_swap_term (Ne.symm spec.vars_distinct)] at hsub
               exact hsub⟩⟩)
          (fun u' hu' => v0SwapL _ _ (v0BExElimBnd spec.vVar spec.aTerm _ (max u' (max u v))
            (fun v' => .and (.eq uvTerm (.add (.mul (.var u') spec.aTerm) (.var v'))) (spec.stepAt u' v'))
            (fun v' hv' => ⟨fun ρ L _ => by
                have h1 := huv_upd (updateEnv NumTerm.var spec.vVar (.var v')) ρ L
                  (by rw [updateEnv_ne _ _ hu_ne_v]) (by rw [updateEnv_ne _ _ hv_ne_v])
                  (fun y hy => by have := spec.aTerm_fresh; rw [updateEnv_ne _ _ (by omega)])
                have h2 := evalSub_upd_fresh spec.vVar (t := spec.aTerm)
                  (by have := spec.aTerm_fresh; omega) (.var v') ρ L
                have hu'v : u' ≠ spec.vVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hu hv; omega
                show evalSub (updateEnv NumTerm.var spec.vVar (.var v')) ρ L uvTerm =
                  (updateEnv NumTerm.var spec.vVar (.var v') u').evalLen ρ L *
                    evalSub (updateEnv NumTerm.var spec.vVar (.var v')) ρ L spec.aTerm +
                    (updateEnv NumTerm.var spec.vVar (.var v') spec.vVar).evalLen ρ L ↔
                  uvTerm.evalLen ρ L = ρ u' * spec.aTerm.evalLen ρ L + ρ v'
                rw [h1, h2, updateEnv_ne _ _ hu'v, updateEnv_same]; rfl,
              sameArithShapeEnv_substVar (A := []) spec.vVar v'
                (spec.step.substNum spec.uVar (.var u')) NumTerm.var⟩)
            (fun v' hv' => v0SwapL _ _ (v0AndL _ _
              (v0Cut1 (.eq (.add (.mul (.var u') spec.aTerm) (.var v')) uvTerm)
                (v0Arith1 (.eq uvTerm (.add (.mul (.var u') spec.aTerm) (.var v')))
                  (.eq (.add (.mul (.var u') spec.aTerm) (.var v')) uvTerm)
                  rfl rfl fun ρ L h => h.symm)
                (v0CutW (.and (.eq (.var u') (.var u)) (.eq (.var v') (.var v)))
                  (v0_pair_inj (.var u') (.var v') (.var u) (.var v) spec.aTerm)
                  (by v0m)
                  (v0AndL _ _ (v0WL (spec.stepAt_eq u' v' u v (by omega) (by omega) huM hvM) (by v0m)))))))))
      · refine v0BExWit spec.uVar spec.aTerm (.var u) _
          (.bEx spec.vVar spec.aTerm
            (.and (.eq uvTerm (.add (.mul (.var u) spec.aTerm) (.var spec.vVar)))
              (spec.step.substNum spec.uVar (.var u))))
          ⟨fun ρ L _ => evalSub_upd_fresh spec.uVar (t := spec.aTerm)
            (by have := spec.aTerm_fresh; omega) (.var u) ρ L,
           fun sv => ⟨fun ρ L _ => by
             have h1L := huv_upd (updateEnv (updateEnv NumTerm.var spec.uVar (.var u)) spec.vVar sv) ρ L
               (by rw [updateEnv_ne _ sv hu_ne_v, updateEnv_ne _ _ hu_ne_u])
               (by rw [updateEnv_ne _ sv hv_ne_v, updateEnv_ne _ _ hv_ne_u])
               (fun y hy => by have := spec.aTerm_fresh; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)])
             have h1R := huv_upd (updateEnv NumTerm.var spec.vVar sv) ρ L
               (by rw [updateEnv_ne _ sv hu_ne_v])
               (by rw [updateEnv_ne _ sv hv_ne_v])
               (fun y hy => by have := spec.aTerm_fresh; rw [updateEnv_ne _ _ (by omega)])
             have h2 := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var spec.uVar (.var u)) spec.vVar sv)
               (updateEnv NumTerm.var spec.vVar sv) ρ L spec.aTerm fun y hy => by
                 have := spec.aTerm_fresh
                 rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
             show evalSub (updateEnv (updateEnv NumTerm.var spec.uVar (.var u)) spec.vVar sv) ρ L uvTerm =
               (updateEnv (updateEnv NumTerm.var spec.uVar (.var u)) spec.vVar sv spec.uVar).evalLen ρ L *
                 evalSub (updateEnv (updateEnv NumTerm.var spec.uVar (.var u)) spec.vVar sv) ρ L spec.aTerm +
                 (updateEnv (updateEnv NumTerm.var spec.uVar (.var u)) spec.vVar sv spec.vVar).evalLen ρ L ↔
               evalSub (updateEnv NumTerm.var spec.vVar sv) ρ L uvTerm =
               (updateEnv NumTerm.var spec.vVar sv u).evalLen ρ L *
                 evalSub (updateEnv NumTerm.var spec.vVar sv) ρ L spec.aTerm +
                 (updateEnv NumTerm.var spec.vVar sv spec.vVar).evalLen ρ L
             rw [h1L, h1R, h2, updateEnv_ne _ sv spec.vars_distinct, updateEnv_same, updateEnv_same,
                 updateEnv_same, updateEnv_ne _ sv hu_ne_v],
            by
              have hsub := sameArithShapeEnv_substVar (A := []) spec.uVar u spec.step
                (updateEnv NumTerm.var spec.vVar sv)
              rw [updateEnv_ne _ _ hu_ne_v, updateEnv_swap_term (Ne.symm spec.vars_distinct)] at hsub
              exact hsub⟩⟩
          (v0W (.ax (.lt (.var u) spec.aTerm)) (by v0m) (by v0m))
          (v0BExWit spec.vVar spec.aTerm (.var v) _
            (.and (.eq uvTerm uvTerm) (spec.stepAt u v))
            ⟨fun ρ L _ => by
              have h1 := huv_upd (updateEnv NumTerm.var spec.vVar (.var v)) ρ L
                (by rw [updateEnv_ne _ _ hu_ne_v]) (by rw [updateEnv_ne _ _ hv_ne_v])
                (fun y hy => by have := spec.aTerm_fresh; rw [updateEnv_ne _ _ (by omega)])
              have h2 := evalSub_upd_fresh spec.vVar (t := spec.aTerm)
                (by have := spec.aTerm_fresh; omega) (.var v) ρ L
              show evalSub (updateEnv NumTerm.var spec.vVar (.var v)) ρ L uvTerm =
                (updateEnv NumTerm.var spec.vVar (.var v) u).evalLen ρ L *
                  evalSub (updateEnv NumTerm.var spec.vVar (.var v)) ρ L spec.aTerm +
                  (updateEnv NumTerm.var spec.vVar (.var v) spec.vVar).evalLen ρ L ↔
                uvTerm.evalLen ρ L = uvTerm.evalLen ρ L
              rw [h1, h2, updateEnv_ne _ _ hu_ne_v, updateEnv_same]; rfl,
             sameArithShapeEnv_substVar (A := []) spec.vVar v
               (spec.step.substNum spec.uVar (.var u)) NumTerm.var⟩
            (v0W (.ax (.lt (.var v) spec.aTerm)) (by v0m) (by v0m))
            (.andR _ _ (v0WL (v0ArithTrue (.eq uvTerm uvTerm) rfl fun _ _ => by simp [satArithAtom]) (by v0m))
              (v0W (.ax (spec.stepAt u v)) (by v0m) (by v0m))))
    exact v0Cut1 (ePsiAt.iff (spec.stepAt u v)) (v0WL heq (by v0m))
      (v0WL (v0IffTrans (.mem uvTerm E) ePsiAt (spec.stepAt u v)) (by v0m))
  -- Step B: `eDef, u < a, v < a ⊢ detEdgeForm E aTerm (.var u) (.var v) ↔ spec.stepAt u v`.
  have hDet_iff : ∀ u v, spec.maxNumVar + 1 < u → spec.maxNumVar + 1 < v →
      V0ExtProof [eDef, .lt (.var u) spec.aTerm, .lt (.var v) spec.aTerm]
        [(detEdgeForm E spec.aTerm (.var u) (.var v)).iff (spec.stepAt u v)] := by
    intro u v hu hv
    have huM : spec.maxNumVar < u := by omega
    have hvM : spec.maxNumVar < v := by omega
    let wVar := max spec.aTerm.maxVar (max (NumTerm.var u).maxVar (NumTerm.var v).maxVar) + 1
    refine v0IffR _ _ ?_ ?_
    · dsimp only [detEdgeForm]
      refine .orL _ _
        (v0AndL _ _ (v0IffMP (.mem (.add (.mul (.var u) spec.aTerm) (.var v)) E) (spec.stepAt u v)
          (v0WL (hE_iff u v hu hv) (by v0m))
          (v0W (.ax (.mem (.add (.mul (.var u) spec.aTerm) (.var v)) E)) (by v0m) (by v0m))))
        (v0AndL _ _ ?_)
      -- Second disjunct: `∀ w < a, ¬E(u, w)` contradicts `hTot u`.
      refine v0CutW (.bEx spec.vVar spec.aTerm (spec.step.substNum spec.uVar (.var u)))
        (hTot u huM) (by v0m) ?_
      refine v0BExElimBnd spec.vVar spec.aTerm _ (max wVar (max u v))
        (fun w => spec.stepAt u w)
        (fun w _ => sameArithShapeEnv_substVar (A := []) spec.vVar w
          (spec.step.substNum spec.uVar (.var u)) NumTerm.var)
        (fun w hw => ?_)
      have hwM : spec.maxNumVar + 1 < w := by omega
      have hEw : V0ExtProof
          [.lt (.var w) spec.aTerm, spec.stepAt u w,
           .bAll wVar spec.aTerm (.neg (.mem (.add (.mul (.var u) spec.aTerm) (.var wVar)) E)),
           .eq (.var v) (.var u), eDef, .lt (.var u) spec.aTerm, .lt (.var v) spec.aTerm]
          [.mem (.add (.mul (.var u) spec.aTerm) (.var w)) E] :=
        v0IffMPR (.mem (.add (.mul (.var u) spec.aTerm) (.var w)) E) (spec.stepAt u w)
          (v0WL (hE_iff u w hu hwM) (by v0m))
          (v0W (.ax (spec.stepAt u w)) (by v0m) (by v0m))
      refine v0WR (v0Cut1 (.mem (.add (.mul (.var u) spec.aTerm) (.var w)) E) hEw ?_)
        (fun _ h => (List.not_mem_nil h).elim)
      refine v0WL (Γ := [.bAll wVar spec.aTerm
        (.neg (.mem (.add (.mul (.var u) spec.aTerm) (.var wVar)) E)),
        .lt (.var w) spec.aTerm, .mem (.add (.mul (.var u) spec.aTerm) (.var w)) E]) ?_ (by v0m)
      refine v0BAllUse wVar spec.aTerm (.var w) _ (.neg (.mem (.add (.mul (.var u) spec.aTerm) (.var w)) E))
        ⟨rfl, fun ρ L _ => by
          have ha := evalSub_upd_fresh wVar (t := spec.aTerm) (by dsimp only [wVar]; omega) (.var w) ρ L
          have huw : u ≠ wVar := by dsimp only [wVar, NumTerm.maxVar]; omega
          show (updateEnv NumTerm.var wVar (.var w) u).evalLen ρ L *
              evalSub (updateEnv NumTerm.var wVar (.var w)) ρ L spec.aTerm +
              (updateEnv NumTerm.var wVar (.var w) wVar).evalLen ρ L =
            ρ u * spec.aTerm.evalLen ρ L + ρ w
          rw [ha, updateEnv_ne _ _ huw, updateEnv_same]; rfl⟩
        (v0W (.ax (.lt (.var w) spec.aTerm)) (by v0m) (by v0m))
        (.negL _ (v0W (.ax (.mem (.add (.mul (.var u) spec.aTerm) (.var w)) E)) (by v0m) (by v0m)))
    · dsimp only [detEdgeForm]
      refine .orR₁ _ _ (.andR _ _
        (v0IffMPR (.mem (.add (.mul (.var u) spec.aTerm) (.var v)) E) (spec.stepAt u v)
          (v0WL (hE_iff u v hu hv) (by v0m))
          (v0W (.ax (spec.stepAt u v)) (by v0m) (by v0m))) ?_)
      refine v0BAllIntroBnd wVar (.var v) _ (max wVar (max u v))
        (fun w => .neg (.mem (.add (.mul (.var u) spec.aTerm) (.var w)) E))
        (fun w _ => ⟨rfl, fun ρ L _ => by
          have ha := evalSub_upd_fresh wVar (t := spec.aTerm) (by dsimp only [wVar]; omega) (.var w) ρ L
          have huw : u ≠ wVar := by dsimp only [wVar, NumTerm.maxVar]; omega
          show (updateEnv NumTerm.var wVar (.var w) u).evalLen ρ L *
              evalSub (updateEnv NumTerm.var wVar (.var w)) ρ L spec.aTerm +
              (updateEnv NumTerm.var wVar (.var w) wVar).evalLen ρ L =
            ρ u * spec.aTerm.evalLen ρ L + ρ w
          rw [ha, updateEnv_ne _ _ huw, updateEnv_same]; rfl⟩)
        (fun w hw => .negR _ ?_)
      have hwM : spec.maxNumVar + 1 < w := by omega
      refine v0Cut1 (.lt (.var w) spec.aTerm)
        (v0Arith2 (.lt (.var w) (.var v)) (.lt (.var v) spec.aTerm) (.lt (.var w) spec.aTerm)
          rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega) ?_
      refine v0Cut1 (spec.stepAt u w)
        (v0IffMP (.mem (.add (.mul (.var u) spec.aTerm) (.var w)) E) (spec.stepAt u w)
          (v0WL (hE_iff u w hu hwM) (by v0m))
          (v0W (.ax (.mem (.add (.mul (.var u) spec.aTerm) (.var w)) E)) (by v0m) (by v0m))) ?_
      refine v0CutW (.eq (.var w) (.var v)) (hFun u w v huM (by omega) hvM) (by v0m) ?_
      exact v0ArithBot2 (.eq (.var w) (.var v)) (.lt (.var w) (.var v)) rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega
  -- Step C: Combine `pathForm E P aTerm sTerm` with `hDet_iff` to obtain `funcPathForm spec P`.
  dsimp only [pathForm, funcPathForm]
  let t0 := max spec.aTerm.maxVar spec.sTerm.maxVar + 1
  let v0 := t0 + 1
  let u0 := v0 + 1
  let t1 := spec.maxNumVar + 1
  refine v0AndL _ _ (.andR _ _ ?_ ?_)
  · refine v0BAllIntroBnd spec.vVar spec.aTerm _ (max u0 (max t1 spec.maxNumVar))
      (fun v => .iff (.mem (.var v) P) (.eq (.var v) .zero))
      (fun v _ => sameArithShapeEnv_iff ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩
        (fun _ _ _ => by simp [evalSub, updateEnv]))
      (fun v _ => v0WL (Γ := [.bAll v0 spec.aTerm (.iff (.mem (.var v0) P) (.eq (.var v0) .zero)),
        .lt (.var v) spec.aTerm]) ?_ (by v0m))
    exact v0BAllUse v0 spec.aTerm (.var v) _ (.iff (.mem (.var v) P) (.eq (.var v) .zero))
      (sameArithShapeEnv_iff ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩
        (fun _ _ _ => by simp [evalSub, updateEnv]))
      (v0W (.ax (.lt (.var v) spec.aTerm)) (by v0m) (by v0m))
      (v0W (.ax (.iff (.mem (.var v) P) (.eq (.var v) .zero))) (by v0m) (by v0m))
  · refine v0BAllIntroBnd t1 spec.sTerm _ (max u0 (max t1 spec.maxNumVar))
      (fun t => .bAll spec.vVar spec.aTerm
        (.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var spec.vVar)) P)
          (.bEx spec.uVar spec.aTerm
            (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P) spec.step))))
      (fun t ht => ⟨fun ρ L _ => evalSub_upd_fresh t1 (t := spec.aTerm)
          (by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega) (.var t) ρ L,
        fun sv => sameArithShapeEnv_iff
          ⟨rfl, fun ρ L _ => by
            have ha := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv)
              (updateEnv NumTerm.var spec.vVar sv) ρ L spec.aTerm fun y hy => by
                have := spec.aTerm_fresh
                rw [updateEnv_ne _ _ (by omega),
                    updateEnv_ne _ _ (by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega),
                    updateEnv_ne _ _ (by omega)]
            have ht1v : t1 ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega
            have htv : t ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
            show ((updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv t1).evalLen ρ L + 1) *
                evalSub (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv) ρ L spec.aTerm +
                (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv spec.vVar).evalLen ρ L =
              ((updateEnv NumTerm.var spec.vVar sv t).evalLen ρ L + 1) *
                evalSub (updateEnv NumTerm.var spec.vVar sv) ρ L spec.aTerm +
                (updateEnv NumTerm.var spec.vVar sv spec.vVar).evalLen ρ L
            rw [ha, updateEnv_ne _ sv ht1v, updateEnv_same, updateEnv_same, updateEnv_same,
                updateEnv_ne _ sv htv]⟩
          ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L spec.aTerm fun y hy => by
              have := spec.aTerm_fresh
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega),
                  updateEnv_ne _ _ (by omega)],
           fun su => ⟨⟨rfl, fun ρ L _ => by
              have ha := evalSub_congr_maxVar
                (updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv) spec.uVar su)
                (updateEnv (updateEnv NumTerm.var spec.vVar sv) spec.uVar su) ρ L spec.aTerm fun y hy => by
                have := spec.aTerm_fresh
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                    updateEnv_ne _ _ (by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega),
                    updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
              have ht1u : t1 ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega
              have ht1v : t1 ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega
              have htu : t ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
              have htv : t ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
              let envL := updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv) spec.uVar su
              let envR := updateEnv (updateEnv NumTerm.var spec.vVar sv) spec.uVar su
              show (envL t1).evalLen ρ L * evalSub envL ρ L spec.aTerm + (envL spec.uVar).evalLen ρ L =
                (envR t).evalLen ρ L * evalSub envR ρ L spec.aTerm + (envR spec.uVar).evalLen ρ L
              dsimp only [envL, envR]
              rw [ha, updateEnv_ne _ su ht1u, updateEnv_ne _ sv ht1v, updateEnv_same, updateEnv_same,
                  updateEnv_same, updateEnv_ne _ su htu, updateEnv_ne _ sv htv]⟩,
            sameArithShapeEnv_self [] spec.step _ _ fun y hy ρ L _ => by
              rcases Decidable.em (y = spec.uVar) with rfl | hyu
              · simp [updateEnv]
              · rcases Decidable.em (y = spec.vVar) with rfl | hyv
                · simp [updateEnv, hyu]
                · have hyt1 : y ≠ t1 := by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega
                  simp [updateEnv, hyu, hyv, hyt1]⟩⟩⟩)
      (fun t ht => v0BAllIntroBnd spec.vVar spec.aTerm _ (max t (max u0 (max t1 spec.maxNumVar)))
        (fun v => .iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P)
          (.bEx spec.uVar spec.aTerm
            (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P)
              (spec.step.substNum spec.vVar (.var v)))))
        (fun v hv => sameArithShapeEnv_iff
          ⟨rfl, fun ρ L _ => by
            have ha := evalSub_upd_fresh spec.vVar (t := spec.aTerm)
              (by have := spec.aTerm_fresh; omega) (.var v) ρ L
            have htv : t ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
            show ((updateEnv NumTerm.var spec.vVar (.var v) t).evalLen ρ L + 1) *
                evalSub (updateEnv NumTerm.var spec.vVar (.var v)) ρ L spec.aTerm +
                (updateEnv NumTerm.var spec.vVar (.var v) spec.vVar).evalLen ρ L =
              (ρ t + 1) * spec.aTerm.evalLen ρ L + ρ v
            rw [ha, updateEnv_ne _ _ htv, updateEnv_same]; rfl⟩
          ⟨fun ρ L _ => evalSub_upd_fresh spec.vVar (t := spec.aTerm)
              (by have := spec.aTerm_fresh; omega) (.var v) ρ L,
           fun su => ⟨⟨rfl, fun ρ L _ => by
              have ha := evalSub_congr_maxVar
                (updateEnv (updateEnv NumTerm.var spec.vVar (.var v)) spec.uVar su)
                (updateEnv NumTerm.var spec.uVar su) ρ L spec.aTerm fun y hy => by
                have := spec.aTerm_fresh
                rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
              have htv : t ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
              show (updateEnv (updateEnv NumTerm.var spec.vVar (.var v)) spec.uVar su t).evalLen ρ L *
                  evalSub (updateEnv (updateEnv NumTerm.var spec.vVar (.var v)) spec.uVar su) ρ L spec.aTerm +
                  (updateEnv (updateEnv NumTerm.var spec.vVar (.var v)) spec.uVar su spec.uVar).evalLen ρ L =
                (updateEnv NumTerm.var spec.uVar su t).evalLen ρ L *
                  evalSub (updateEnv NumTerm.var spec.uVar su) ρ L spec.aTerm +
                  (updateEnv NumTerm.var spec.uVar su spec.uVar).evalLen ρ L
              have htu : t ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
              rw [ha, updateEnv_ne _ su htu, updateEnv_ne _ _ htv, updateEnv_same, updateEnv_same,
                  updateEnv_ne _ su htu]⟩,
            by
              have hvu : v ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at hv; omega
              have hsub := sameArithShapeEnv_substVar (A := []) spec.vVar v spec.step
                (updateEnv NumTerm.var spec.uVar su)
              rw [updateEnv_ne _ _ hvu, updateEnv_swap_term spec.vars_distinct] at hsub
              exact hsub⟩⟩)
        (fun v hv => by
          -- Extract `P(t+1, v) ↔ ∃ u < a, P(t, u) ∧ detEdgeForm E a u v` from `pathForm`.
          let rhsPath : SigmaB0Form :=
            .bEx u0 spec.aTerm (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var u0)) P)
              (detEdgeForm E spec.aTerm (.var u0) (.var v)))
          let rhsFunc : SigmaB0Form :=
            .bEx spec.uVar spec.aTerm (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P)
              (spec.step.substNum spec.vVar (.var v)))
          have hPstep : V0ExtProof
              [.bAll t0 spec.sTerm (.bAll v0 spec.aTerm
                (.iff (.mem (.add (.mul (.add (.var t0) .one) spec.aTerm) (.var v0)) P)
                  (.bEx u0 spec.aTerm (.and (.mem (.add (.mul (.var t0) spec.aTerm) (.var u0)) P)
                    (detEdgeForm E spec.aTerm (.var u0) (.var v0)))))),
               .lt (.var t) spec.sTerm, .lt (.var v) spec.aTerm]
              [SigmaB0Form.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P) rhsPath] := by
            let midV := SigmaB0Form.bAll v0 spec.aTerm
              (.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v0)) P)
                (.bEx u0 spec.aTerm (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var u0)) P)
                  (detEdgeForm E spec.aTerm (.var u0) (.var v0)))))
            refine v0BAllUse t0 spec.sTerm (.var t) _ midV
              ⟨fun ρ L _ => evalSub_upd_fresh t0 (t := spec.aTerm) (by dsimp only [t0]; omega) (.var t) ρ L,
               fun sv => sameArithShapeEnv_iff
                 ⟨rfl, fun ρ L _ => by
                   have ha := evalSub_congr_maxVar
                     (updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv)
                     (updateEnv NumTerm.var v0 sv) ρ L spec.aTerm fun y hy => by
                     rw [updateEnv_ne _ _ (by dsimp only [v0, t0]; omega),
                         updateEnv_ne _ _ (by dsimp only [t0]; omega),
                         updateEnv_ne _ _ (by dsimp only [v0, t0]; omega)]
                   have ht0v : t0 ≠ v0 := by dsimp only [v0]; omega
                   have htv0 : t ≠ v0 := by omega
                   show ((updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv t0).evalLen ρ L + 1) *
                       evalSub (updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv) ρ L spec.aTerm +
                       (updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv v0).evalLen ρ L =
                     ((updateEnv NumTerm.var v0 sv t).evalLen ρ L + 1) *
                       evalSub (updateEnv NumTerm.var v0 sv) ρ L spec.aTerm +
                       (updateEnv NumTerm.var v0 sv v0).evalLen ρ L
                   rw [ha, updateEnv_ne _ sv ht0v, updateEnv_same, updateEnv_same, updateEnv_same,
                       updateEnv_ne _ sv htv0]⟩
                 ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L spec.aTerm fun y hy => by
                    rw [updateEnv_ne _ _ (by dsimp only [v0, t0]; omega),
                        updateEnv_ne _ _ (by dsimp only [t0]; omega),
                        updateEnv_ne _ _ (by dsimp only [v0, t0]; omega)],
                  fun su => ⟨⟨rfl, fun ρ L _ => by
                    have ha := evalSub_congr_maxVar
                      (updateEnv (updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv) u0 su)
                      (updateEnv (updateEnv NumTerm.var v0 sv) u0 su) ρ L spec.aTerm fun y hy => by
                      rw [updateEnv_ne _ _ (by dsimp only [u0, v0, t0]; omega),
                          updateEnv_ne _ _ (by dsimp only [v0, t0]; omega),
                          updateEnv_ne _ _ (by dsimp only [t0]; omega),
                          updateEnv_ne _ _ (by dsimp only [u0, v0, t0]; omega),
                          updateEnv_ne _ _ (by dsimp only [v0, t0]; omega)]
                    have ht0u : t0 ≠ u0 := by dsimp only [u0, v0]; omega
                    have ht0v : t0 ≠ v0 := by dsimp only [v0]; omega
                    have htu0 : t ≠ u0 := by omega
                    have htv0 : t ≠ v0 := by omega
                    show (updateEnv (updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv) u0 su t0).evalLen ρ L *
                        evalSub (updateEnv (updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv) u0 su) ρ L spec.aTerm +
                        (updateEnv (updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv) u0 su u0).evalLen ρ L =
                      (updateEnv (updateEnv NumTerm.var v0 sv) u0 su t).evalLen ρ L *
                        evalSub (updateEnv (updateEnv NumTerm.var v0 sv) u0 su) ρ L spec.aTerm +
                        (updateEnv (updateEnv NumTerm.var v0 sv) u0 su u0).evalLen ρ L
                    rw [ha, updateEnv_ne _ su ht0u, updateEnv_ne _ sv ht0v, updateEnv_same, updateEnv_same,
                        updateEnv_same, updateEnv_ne _ su htu0, updateEnv_ne _ sv htv0]⟩,
                   sameArithShapeEnv_detEdge E _ _ spec.aTerm spec.aTerm (.var u0) (.var u0) (.var v0) (.var v0)
                     (fun ρ L _ => evalSub_congr_maxVar _ _ ρ L spec.aTerm fun y hy => by
                       rw [updateEnv_ne _ _ (by dsimp only [u0, v0, t0]; omega),
                           updateEnv_ne _ _ (by dsimp only [v0, t0]; omega),
                           updateEnv_ne _ _ (by dsimp only [t0]; omega),
                           updateEnv_ne _ _ (by dsimp only [u0, v0, t0]; omega),
                           updateEnv_ne _ _ (by dsimp only [v0, t0]; omega)])
                     (fun ρ L _ => by simp [evalSub, updateEnv])
                     (fun ρ L _ => by
                       have hv0u0 : v0 ≠ u0 := by dsimp only [u0]; omega
                       show (updateEnv (updateEnv (updateEnv NumTerm.var t0 (.var t)) v0 sv) u0 su v0).evalLen ρ L =
                         (updateEnv (updateEnv NumTerm.var v0 sv) u0 su v0).evalLen ρ L
                       rw [updateEnv_ne _ su hv0u0, updateEnv_same, updateEnv_ne _ su hv0u0, updateEnv_same])⟩⟩⟩
              (v0W (.ax (.lt (.var t) spec.sTerm)) (by v0m) (by v0m)) ?_
            refine v0BAllUse v0 spec.aTerm (.var v) _
              (SigmaB0Form.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P) rhsPath)
              (sameArithShapeEnv_iff
                ⟨rfl, fun ρ L _ => by
                  have ha := evalSub_upd_fresh v0 (t := spec.aTerm) (by dsimp only [v0, t0]; omega) (.var v) ρ L
                  have htv0 : t ≠ v0 := by omega
                  show ((updateEnv NumTerm.var v0 (.var v) t).evalLen ρ L + 1) *
                      evalSub (updateEnv NumTerm.var v0 (.var v)) ρ L spec.aTerm +
                      (updateEnv NumTerm.var v0 (.var v) v0).evalLen ρ L =
                    (ρ t + 1) * spec.aTerm.evalLen ρ L + ρ v
                  rw [ha, updateEnv_ne _ _ htv0, updateEnv_same]; rfl⟩
                ⟨fun ρ L _ => evalSub_upd_fresh v0 (t := spec.aTerm) (by dsimp only [v0, t0]; omega) (.var v) ρ L,
                 fun su => ⟨⟨rfl, fun ρ L _ => by
                   have ha := evalSub_congr_maxVar
                     (updateEnv (updateEnv NumTerm.var v0 (.var v)) u0 su)
                     (updateEnv NumTerm.var u0 su) ρ L spec.aTerm fun y hy => by
                     rw [updateEnv_ne _ _ (by dsimp only [u0, v0, t0]; omega),
                         updateEnv_ne _ _ (by dsimp only [v0, t0]; omega),
                         updateEnv_ne _ _ (by dsimp only [u0, v0, t0]; omega)]
                   have htv0 : t ≠ v0 := by omega
                   have htu0 : t ≠ u0 := by omega
                   show (updateEnv (updateEnv NumTerm.var v0 (.var v)) u0 su t).evalLen ρ L *
                       evalSub (updateEnv (updateEnv NumTerm.var v0 (.var v)) u0 su) ρ L spec.aTerm +
                       (updateEnv (updateEnv NumTerm.var v0 (.var v)) u0 su u0).evalLen ρ L =
                     (updateEnv NumTerm.var u0 su t).evalLen ρ L *
                       evalSub (updateEnv NumTerm.var u0 su) ρ L spec.aTerm +
                       (updateEnv NumTerm.var u0 su u0).evalLen ρ L
                   rw [ha, updateEnv_ne _ su htu0, updateEnv_ne _ _ htv0, updateEnv_same, updateEnv_same,
                       updateEnv_ne _ su htu0]⟩,
                  sameArithShapeEnv_detEdge E _ _ spec.aTerm spec.aTerm (.var u0) (.var u0) (.var v0) (.var v)
                    (fun ρ L _ => evalSub_congr_maxVar _ _ ρ L spec.aTerm fun y hy => by
                      rw [updateEnv_ne _ _ (by dsimp only [u0, v0, t0]; omega),
                          updateEnv_ne _ _ (by dsimp only [v0, t0]; omega),
                          updateEnv_ne _ _ (by dsimp only [u0, v0, t0]; omega)])
                    (fun ρ L _ => by simp [evalSub, updateEnv])
                    (fun ρ L _ => by
                      have hv_u0 : v ≠ u0 := by omega
                      have hv0_u0 : v0 ≠ u0 := by dsimp only [u0]; omega
                      show (updateEnv (updateEnv NumTerm.var v0 (.var v)) u0 su v0).evalLen ρ L =
                        (updateEnv NumTerm.var u0 su v).evalLen ρ L
                      rw [updateEnv_ne _ su hv0_u0, updateEnv_same, updateEnv_ne _ su hv_u0])⟩⟩)
              (v0W (.ax (.lt (.var v) spec.aTerm)) (by v0m) (by v0m))
              (v0W (.ax (SigmaB0Form.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P) rhsPath))
                (by v0m) (by v0m))
          -- Now prove `rhsPath ↔ rhsFunc` using `hDet_iff`!
          have hrhs_iff : V0ExtProof [eDef, .lt (.var v) spec.aTerm] [rhsPath.iff rhsFunc] := by
            refine v0IffR _ _ ?_ ?_
            · refine v0BExElimBnd u0 spec.aTerm _ (max t (max v (max u0 (max t1 spec.maxNumVar))))
                (fun u => .and (.mem (.add (.mul (.var t) spec.aTerm) (.var u)) P)
                  (detEdgeForm E spec.aTerm (.var u) (.var v)))
                (fun u hu => ⟨⟨rfl, fun ρ L _ => by
                  have ha := evalSub_upd_fresh u0 (t := spec.aTerm) (by dsimp only [u0, v0, t0]; omega) (.var u) ρ L
                  have htu0 : t ≠ u0 := by omega
                  show (updateEnv NumTerm.var u0 (.var u) t).evalLen ρ L *
                      evalSub (updateEnv NumTerm.var u0 (.var u)) ρ L spec.aTerm +
                      (updateEnv NumTerm.var u0 (.var u) u0).evalLen ρ L =
                    ρ t * spec.aTerm.evalLen ρ L + ρ u
                  rw [ha, updateEnv_ne _ _ htu0, updateEnv_same]; rfl⟩,
                  sameArithShapeEnv_detEdge E _ _ spec.aTerm spec.aTerm (.var u0) (.var u) (.var v) (.var v)
                    (fun ρ L _ => evalSub_upd_fresh u0 (t := spec.aTerm)
                      (by dsimp only [u0, v0, t0]; omega) (.var u) ρ L)
                    (fun ρ L _ => by simp [evalSub, updateEnv])
                    (fun ρ L _ => by
                      have hvu0 : v ≠ u0 := by omega
                      show (updateEnv NumTerm.var u0 (.var u) v).evalLen ρ L = ρ v
                      rw [updateEnv_ne _ _ hvu0]; rfl)⟩)
                (fun u hu => v0SwapL _ _ (v0AndL _ _ (v0BExWit spec.uVar spec.aTerm (.var u)
                  (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P)
                    (spec.step.substNum spec.vVar (.var v)))
                  (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var u)) P) (spec.stepAt u v))
                  ⟨⟨rfl, fun ρ L _ => by
                    have ha := evalSub_upd_fresh spec.uVar (t := spec.aTerm)
                      (by have := spec.aTerm_fresh; omega) (.var u) ρ L
                    have htu : t ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
                    show (updateEnv NumTerm.var spec.uVar (.var u) t).evalLen ρ L *
                        evalSub (updateEnv NumTerm.var spec.uVar (.var u)) ρ L spec.aTerm +
                        (updateEnv NumTerm.var spec.uVar (.var u) spec.uVar).evalLen ρ L =
                      ρ t * spec.aTerm.evalLen ρ L + ρ u
                    rw [ha, updateEnv_ne _ _ htu, updateEnv_same]; rfl⟩,
                   by
                     have h2 := sameArithShapeEnv_substVar (A := []) spec.vVar v spec.step
                       (updateEnv NumTerm.var spec.uVar (.var u))
                     have hvu : v ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at hv; omega
                     rw [updateEnv_ne _ _ hvu] at h2
                     exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2)
                       (spec.stepAt_shape u v (by omega) (by dsimp only [t1] at hv; omega))⟩
                  (v0W (.ax (.lt (.var u) spec.aTerm)) (by v0m) (by v0m))
                  (.andR _ _ (v0W (.ax (.mem (.add (.mul (.var t) spec.aTerm) (.var u)) P)) (by v0m) (by v0m))
                    (v0IffMP (detEdgeForm E spec.aTerm (.var u) (.var v)) (spec.stepAt u v)
                      (v0WL (hDet_iff u v (by omega) (by dsimp only [t1] at hv; omega)) (by v0m))
                      (v0W (.ax (detEdgeForm E spec.aTerm (.var u) (.var v))) (by v0m) (by v0m)))))))
            · refine v0BExElimBnd spec.uVar spec.aTerm _ (max t (max v (max u0 (max t1 spec.maxNumVar))))
                (fun u => .and (.mem (.add (.mul (.var t) spec.aTerm) (.var u)) P) (spec.stepAt u v))
                (fun u hu => ⟨⟨rfl, fun ρ L _ => by
                  have ha := evalSub_upd_fresh spec.uVar (t := spec.aTerm)
                    (by have := spec.aTerm_fresh; omega) (.var u) ρ L
                  have htu : t ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
                  show (updateEnv NumTerm.var spec.uVar (.var u) t).evalLen ρ L *
                      evalSub (updateEnv NumTerm.var spec.uVar (.var u)) ρ L spec.aTerm +
                      (updateEnv NumTerm.var spec.uVar (.var u) spec.uVar).evalLen ρ L =
                    ρ t * spec.aTerm.evalLen ρ L + ρ u
                  rw [ha, updateEnv_ne _ _ htu, updateEnv_same]; rfl⟩,
                  by
                    have h2 := sameArithShapeEnv_substVar (A := []) spec.vVar v spec.step
                      (updateEnv NumTerm.var spec.uVar (.var u))
                    have hvu : v ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at hv; omega
                    rw [updateEnv_ne _ _ hvu] at h2
                    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2)
                      (spec.stepAt_shape u v (by omega) (by dsimp only [t1] at hv; omega))⟩)
                (fun u hu => v0SwapL _ _ (v0AndL _ _ (v0BExWit u0 spec.aTerm (.var u)
                  (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var u0)) P)
                    (detEdgeForm E spec.aTerm (.var u0) (.var v)))
                  (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var u)) P)
                    (detEdgeForm E spec.aTerm (.var u) (.var v)))
                  ⟨⟨rfl, fun ρ L _ => by
                    have ha := evalSub_upd_fresh u0 (t := spec.aTerm) (by dsimp only [u0, v0, t0]; omega) (.var u) ρ L
                    have htu0 : t ≠ u0 := by omega
                    show (updateEnv NumTerm.var u0 (.var u) t).evalLen ρ L *
                        evalSub (updateEnv NumTerm.var u0 (.var u)) ρ L spec.aTerm +
                        (updateEnv NumTerm.var u0 (.var u) u0).evalLen ρ L =
                      ρ t * spec.aTerm.evalLen ρ L + ρ u
                    rw [ha, updateEnv_ne _ _ htu0, updateEnv_same]; rfl⟩,
                    sameArithShapeEnv_detEdge E _ _ spec.aTerm spec.aTerm (.var u0) (.var u) (.var v) (.var v)
                      (fun ρ L _ => evalSub_upd_fresh u0 (t := spec.aTerm)
                        (by dsimp only [u0, v0, t0]; omega) (.var u) ρ L)
                      (fun ρ L _ => by simp [evalSub, updateEnv])
                      (fun ρ L _ => by
                        have hvu0 : v ≠ u0 := by omega
                        show (updateEnv NumTerm.var u0 (.var u) v).evalLen ρ L = ρ v
                        rw [updateEnv_ne _ _ hvu0]; rfl)⟩
                  (v0W (.ax (.lt (.var u) spec.aTerm)) (by v0m) (by v0m))
                  (.andR _ _ (v0W (.ax (.mem (.add (.mul (.var t) spec.aTerm) (.var u)) P)) (by v0m) (by v0m))
                    (v0IffMPR (detEdgeForm E spec.aTerm (.var u) (.var v)) (spec.stepAt u v)
                      (v0WL (hDet_iff u v (by omega) (by dsimp only [t1] at hv; omega)) (by v0m))
                      (v0W (.ax (spec.stepAt u v)) (by v0m) (by v0m)))))))
          let lhsP : SigmaB0Form := .mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P
          exact v0Cut1 (lhsP.iff rhsPath) (v0WL hPstep (by v0m))
            (v0Cut1 (rhsPath.iff rhsFunc) (v0WL hrhs_iff (by v0m))
              (v0WL (v0IffTrans lhsP rhsPath rhsFunc) (by v0m)))))

/-- Membership congruence in `V⁰`: `t₁ = t₂` and `t₁ ∈ X` entail `t₂ ∈ X`. -/
def v0MemEq (t₁ t₂ : NumTerm) (X : Nat) :
    V0ExtProof [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X] :=
  v0WL (v0ShapeEqCond [.eq t₁ t₂] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
    (.mem t₁ X) (.mem t₂ X)
    ⟨rfl, fun ρ L hC => by
      have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
      dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢
      exact h1⟩).1 (by v0m)

/-- Base-step extractor for `funcPathForm`: `v < a` yields `P(0, v) ↔ v = 0`. -/
def v0_funcPath_base (spec : VLFuncGraphSpec) (P : Nat) (vTerm : NumTerm) :
    V0ExtProof [funcPathForm spec P, .lt vTerm spec.aTerm]
      [SigmaB0Form.iff (.mem vTerm P) (.eq vTerm .zero)] := by
  dsimp only [funcPathForm]
  refine v0AndL _ _ ?_
  refine v0WL (Γ := [.bAll spec.vVar spec.aTerm (.iff (.mem (.var spec.vVar) P) (.eq (.var spec.vVar) .zero)),
    .lt vTerm spec.aTerm]) ?_ (by v0m)
  exact v0BAllUse spec.vVar spec.aTerm vTerm _
    (SigmaB0Form.iff (.mem vTerm P) (.eq vTerm .zero))
    (sameArithShapeEnv_iff ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv]⟩
      (fun _ _ _ => by simp [evalSub, updateEnv]))
    (v0W (.ax (.lt vTerm spec.aTerm)) (by v0m) (by v0m))
    (v0W (.ax (SigmaB0Form.iff (.mem vTerm P) (.eq vTerm .zero))) (by v0m) (by v0m))

/-- Transition-step extractor for `funcPathForm`: for fresh `t, v > spec.maxNumVar + 1`,
`t < s` and `v < a` yield `P(t + 1, v) ↔ ∃ u < a, P(t, u) ∧ step(u, v)`. -/
def v0_funcPath_step (spec : VLFuncGraphSpec) (P t v : Nat)
    (ht : spec.maxNumVar + 1 < t) (hv : spec.maxNumVar + 1 < v) :
    V0ExtProof [funcPathForm spec P, .lt (.var t) spec.sTerm, .lt (.var v) spec.aTerm]
      [SigmaB0Form.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P)
        (.bEx spec.uVar spec.aTerm
          (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P)
            (spec.step.substNum spec.vVar (.var v))))] := by
  dsimp only [funcPathForm]
  let t1 := spec.maxNumVar + 1
  let rhs := SigmaB0Form.bEx spec.uVar spec.aTerm
    (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P)
      (spec.step.substNum spec.vVar (.var v)))
  let midV := SigmaB0Form.bAll spec.vVar spec.aTerm
    (.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var spec.vVar)) P)
      (.bEx spec.uVar spec.aTerm
        (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P) spec.step)))
  refine v0AndL _ _ (v0SwapL _ _ ?_)
  refine v0BAllUse t1 spec.sTerm (.var t) _ midV
    ⟨fun ρ L _ => evalSub_upd_fresh t1 (t := spec.aTerm)
        (by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega) (.var t) ρ L,
     fun sv => sameArithShapeEnv_iff
       ⟨rfl, fun ρ L _ => by
         have ha := evalSub_congr_maxVar
           (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv)
           (updateEnv NumTerm.var spec.vVar sv) ρ L spec.aTerm fun y hy => by
             have := spec.aTerm_fresh
             rw [updateEnv_ne _ _ (by omega),
                 updateEnv_ne _ _ (by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega),
                 updateEnv_ne _ _ (by omega)]
         have ht1v : t1 ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega
         have htv : t ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
         show ((updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv t1).evalLen ρ L + 1) *
             evalSub (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv) ρ L spec.aTerm +
             (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv spec.vVar).evalLen ρ L =
           ((updateEnv NumTerm.var spec.vVar sv t).evalLen ρ L + 1) *
             evalSub (updateEnv NumTerm.var spec.vVar sv) ρ L spec.aTerm +
             (updateEnv NumTerm.var spec.vVar sv spec.vVar).evalLen ρ L
         rw [ha, updateEnv_ne _ sv ht1v, updateEnv_same, updateEnv_same, updateEnv_same,
             updateEnv_ne _ sv htv]⟩
       ⟨fun ρ L _ => evalSub_congr_maxVar _ _ ρ L spec.aTerm fun y hy => by
          have := spec.aTerm_fresh
          rw [updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega),
              updateEnv_ne _ _ (by omega)],
        fun su => ⟨⟨rfl, fun ρ L _ => by
          have ha := evalSub_congr_maxVar
            (updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv) spec.uVar su)
            (updateEnv (updateEnv NumTerm.var spec.vVar sv) spec.uVar su) ρ L spec.aTerm fun y hy => by
              have := spec.aTerm_fresh
              rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
                  updateEnv_ne _ _ (by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega),
                  updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          have ht1u : t1 ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega
          have ht1v : t1 ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega
          have htu : t ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
          have htv : t ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
          show (updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv) spec.uVar su t1).evalLen ρ L *
              evalSub (updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv)
                spec.uVar su) ρ L spec.aTerm +
              (updateEnv (updateEnv (updateEnv NumTerm.var t1 (.var t)) spec.vVar sv)
                spec.uVar su spec.uVar).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var spec.vVar sv) spec.uVar su t).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var spec.vVar sv) spec.uVar su) ρ L spec.aTerm +
              (updateEnv (updateEnv NumTerm.var spec.vVar sv) spec.uVar su spec.uVar).evalLen ρ L
          rw [ha, updateEnv_ne _ su ht1u, updateEnv_ne _ sv ht1v, updateEnv_same, updateEnv_same,
              updateEnv_same, updateEnv_ne _ su htu, updateEnv_ne _ sv htv]⟩,
         sameArithShapeEnv_self [] spec.step _ _ fun y hy ρ L _ => by
           rcases Decidable.em (y = spec.uVar) with rfl | hyu
           · simp [updateEnv]
           · rcases Decidable.em (y = spec.vVar) with rfl | hyv
             · simp [updateEnv, hyu]
             · have hyt1 : y ≠ t1 := by dsimp only [t1, VLFuncGraphSpec.maxNumVar]; omega
               simp [updateEnv, hyu, hyv, hyt1]⟩⟩⟩
    (v0W (.ax (.lt (.var t) spec.sTerm)) (by v0m) (by v0m)) ?_
  refine v0BAllUse spec.vVar spec.aTerm (.var v) _
    (SigmaB0Form.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P) rhs)
    (sameArithShapeEnv_iff
      ⟨rfl, fun ρ L _ => by
        have ha := evalSub_upd_fresh spec.vVar (t := spec.aTerm)
          (by have := spec.aTerm_fresh; omega) (.var v) ρ L
        have htv : t ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
        show ((updateEnv NumTerm.var spec.vVar (.var v) t).evalLen ρ L + 1) *
            evalSub (updateEnv NumTerm.var spec.vVar (.var v)) ρ L spec.aTerm +
            (updateEnv NumTerm.var spec.vVar (.var v) spec.vVar).evalLen ρ L =
          (ρ t + 1) * spec.aTerm.evalLen ρ L + ρ v
        rw [ha, updateEnv_ne _ _ htv, updateEnv_same]; rfl⟩
      ⟨fun ρ L _ => evalSub_upd_fresh spec.vVar (t := spec.aTerm)
          (by have := spec.aTerm_fresh; omega) (.var v) ρ L,
       fun su => ⟨⟨rfl, fun ρ L _ => by
         have ha := evalSub_congr_maxVar
           (updateEnv (updateEnv NumTerm.var spec.vVar (.var v)) spec.uVar su)
           (updateEnv NumTerm.var spec.uVar su) ρ L spec.aTerm fun y hy => by
             have := spec.aTerm_fresh
             rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
         have htv : t ≠ spec.vVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
         have htu : t ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at ht; omega
         show (updateEnv (updateEnv NumTerm.var spec.vVar (.var v)) spec.uVar su t).evalLen ρ L *
             evalSub (updateEnv (updateEnv NumTerm.var spec.vVar (.var v)) spec.uVar su) ρ L spec.aTerm +
             (updateEnv (updateEnv NumTerm.var spec.vVar (.var v)) spec.uVar su spec.uVar).evalLen ρ L =
           (updateEnv NumTerm.var spec.uVar su t).evalLen ρ L *
             evalSub (updateEnv NumTerm.var spec.uVar su) ρ L spec.aTerm +
             (updateEnv NumTerm.var spec.uVar su spec.uVar).evalLen ρ L
         rw [ha, updateEnv_ne _ su htu, updateEnv_ne _ _ htv, updateEnv_same, updateEnv_same,
             updateEnv_ne _ su htu]⟩,
        by
          have hvu : v ≠ spec.uVar := by dsimp only [t1, VLFuncGraphSpec.maxNumVar] at hv; omega
          have hsub := sameArithShapeEnv_substVar (A := []) spec.vVar v spec.step
            (updateEnv NumTerm.var spec.uVar su)
          rw [updateEnv_ne _ _ hvu, updateEnv_swap_term spec.vars_distinct] at hsub
          exact hsub⟩⟩)
    (v0W (.ax (.lt (.var v) spec.aTerm)) (by v0m) (by v0m))
    (v0W (.ax (SigmaB0Form.iff (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P) rhs))
      (by v0m) (by v0m))

/-- Backward step introduction for `funcPathForm`: `P(t, u)` and `step(u, v)` yield `P(t + 1, v)`. -/
def v0_funcPath_step_bwd (spec : VLFuncGraphSpec) (P t u v : Nat)
    (ht : spec.maxNumVar + 1 < t) (hu : spec.maxNumVar + 1 < u) (hv : spec.maxNumVar + 1 < v) :
    V0ExtProof [funcPathForm spec P, .lt (.var t) spec.sTerm, .lt (.var u) spec.aTerm,
      .lt (.var v) spec.aTerm, .mem (.add (.mul (.var t) spec.aTerm) (.var u)) P, spec.stepAt u v]
      [.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P] := by
  let rhs := SigmaB0Form.bEx spec.uVar spec.aTerm
    (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P)
      (spec.step.substNum spec.vVar (.var v)))
  refine v0IffMPR (.mem (.add (.mul (.add (.var t) .one) spec.aTerm) (.var v)) P) rhs
    (v0WL (v0_funcPath_step spec P t v ht hv) (by v0m)) ?_
  refine v0BExWit spec.uVar spec.aTerm (.var u)
    (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var spec.uVar)) P)
      (spec.step.substNum spec.vVar (.var v)))
    (.and (.mem (.add (.mul (.var t) spec.aTerm) (.var u)) P) (spec.stepAt u v))
    ⟨⟨rfl, fun ρ L _ => by
      have ha := evalSub_upd_fresh spec.uVar (t := spec.aTerm)
        (by have := spec.aTerm_fresh; omega) (.var u) ρ L
      have htu : t ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at ht; omega
      show (updateEnv NumTerm.var spec.uVar (.var u) t).evalLen ρ L *
          evalSub (updateEnv NumTerm.var spec.uVar (.var u)) ρ L spec.aTerm +
          (updateEnv NumTerm.var spec.uVar (.var u) spec.uVar).evalLen ρ L =
        ρ t * spec.aTerm.evalLen ρ L + ρ u
      rw [ha, updateEnv_ne _ _ htu, updateEnv_same]; rfl⟩,
     by
       have h2 := sameArithShapeEnv_substVar (A := []) spec.vVar v spec.step
         (updateEnv NumTerm.var spec.uVar (.var u))
       have hvu : v ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hv; omega
       rw [updateEnv_ne _ _ hvu] at h2
       exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2)
         (spec.stepAt_shape u v (by omega) (by omega))⟩
    (v0W (.ax (.lt (.var u) spec.aTerm)) (by v0m) (by v0m))
    (.andR _ _
      (v0W (.ax (.mem (.add (.mul (.var t) spec.aTerm) (.var u)) P)) (by v0m) (by v0m))
      (v0W (.ax (spec.stepAt u v)) (by v0m) (by v0m)))

private def detPathExForm (spec : VLFuncGraphSpec) (P B : Nat) (τ : NumTerm) : SigmaB0Form :=
  let v := max B τ.maxVar + 1
  .imp (.le τ spec.sTerm) (.bEx v spec.aTerm (.mem (.add (.mul τ spec.aTerm) (.var v)) P))

private def detPathExPred (spec : VLFuncGraphSpec) (P B : Nat) (hB : spec.maxNumVar + 1 ≤ B) :
    TermPredForm :=
  { boundVar := B + 2
    pred := detPathExForm spec P B
    pred_maxVar := fun τ => by
      have hS : spec.sTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
      have hA : spec.aTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
      dsimp only [detPathExForm, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      repeat first | apply Nat.max_le.mpr; constructor | omega
    pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
      let v1 := max B τ₁.maxVar + 1
      let v2 := max B τ₂.maxVar + 1
      have hS : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L spec.sTerm = evalSub s₂ ρ L spec.sTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L spec.sTerm fun y hy =>
          hf y (by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega) ρ L hC
      have hA : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L spec.aTerm = evalSub s₂ ρ L spec.aTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L spec.aTerm fun y hy =>
          hf y (by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega) ρ L hC
      refine ⟨fun ρ L hC => by
          show evalSub s₁ ρ L τ₁ ≤ evalSub s₁ ρ L spec.sTerm ↔
            evalSub s₂ ρ L τ₂ ≤ evalSub s₂ ρ L spec.sTerm
          rw [hτ ρ L hC, hS ρ L hC],
        ⟨hA, fun sv => ⟨rfl, fun ρ L hC => by
          have hτ1 := evalSub_congr_maxVar (updateEnv s₁ v1 sv) s₁ ρ L τ₁ fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [v1]; omega)]
          have hτ2 := evalSub_congr_maxVar (updateEnv s₂ v2 sv) s₂ ρ L τ₂ fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [v2]; omega)]
          have hA1 := evalSub_congr_maxVar (updateEnv s₁ v1 sv) s₁ ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [v1, VLFuncGraphSpec.maxNumVar] at *; omega)]
          have hA2 := evalSub_congr_maxVar (updateEnv s₂ v2 sv) s₂ ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [v2, VLFuncGraphSpec.maxNumVar] at *; omega)]
          show evalSub (updateEnv s₁ v1 sv) ρ L τ₁ *
              evalSub (updateEnv s₁ v1 sv) ρ L spec.aTerm +
              (updateEnv s₁ v1 sv v1).evalLen ρ L =
            evalSub (updateEnv s₂ v2 sv) ρ L τ₂ *
              evalSub (updateEnv s₂ v2 sv) ρ L spec.aTerm +
              (updateEnv s₂ v2 sv v2).evalLen ρ L
          rw [hτ1, hτ2, hA1, hA2, hτ ρ L hC, hA ρ L hC, updateEnv_same, updateEnv_same]⟩⟩⟩ }

private def v0_detPath_exists_base (spec : VLFuncGraphSpec) (P B : Nat)
    (hB : spec.maxNumVar + 1 ≤ B) :
    V0ExtProof [funcPathForm spec P, .lt .zero spec.aTerm] [detPathExForm spec P B .zero] := by
  dsimp only [detPathExForm]
  have hA_le : spec.aTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
  refine v0ImpR _ _ ?_
  let v0 := max B NumTerm.zero.maxVar + 1
  have hP0 : V0ExtProof [funcPathForm spec P, .lt .zero spec.aTerm] [.mem .zero P] :=
    v0IffMPR (.mem .zero P) (.eq .zero .zero)
      (v0WL (v0_funcPath_base spec P .zero) (by v0m))
      (v0WL (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) (by v0m))
  have hP0' : V0ExtProof [funcPathForm spec P, .lt .zero spec.aTerm]
      [.mem (.add (.mul .zero spec.aTerm) .zero) P] :=
    v0Cut1 (.mem .zero P) hP0
      (v0CutW (.eq .zero (.add (.mul .zero spec.aTerm) .zero))
        (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m)
        (v0WL (v0MemEq .zero (.add (.mul .zero spec.aTerm) .zero) P) (by v0m)))
  exact v0BExWit v0 spec.aTerm .zero
    (.mem (.add (.mul .zero spec.aTerm) (.var v0)) P)
    (.mem (.add (.mul .zero spec.aTerm) .zero) P)
    ⟨rfl, fun ρ L _ => by
      have ha := evalSub_upd_fresh v0 (t := spec.aTerm) (by dsimp only [v0]; omega) .zero ρ L
      show 0 * evalSub (updateEnv NumTerm.var v0 .zero) ρ L spec.aTerm +
          (updateEnv NumTerm.var v0 .zero v0).evalLen ρ L =
        0 * spec.aTerm.evalLen ρ L + 0
      rw [ha, updateEnv_same]; rfl⟩
    (v0W (.ax (.lt .zero spec.aTerm)) (by v0m) (by v0m))
    (v0WL hP0' (by v0m))

private def v0_detPath_exists_step (spec : VLFuncGraphSpec) (P B z : Nat)
    (hTot : ∀ u, spec.maxNumVar < u →
      V0ExtProof [.lt (.var u) spec.aTerm]
        [.bEx spec.vVar spec.aTerm (spec.step.substNum spec.uVar (.var u))])
    (hB : spec.maxNumVar + 1 ≤ B) (hzB : B + 2 < z) :
    V0ExtProof (detPathExForm spec P B (.var z) :: [funcPathForm spec P, .lt .zero spec.aTerm])
      [detPathExForm spec P B (.add (.var z) .one)] := by
  dsimp only [detPathExForm]
  have hA_le : spec.aTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
  have hV_le : spec.vVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
  let vz := max B (NumTerm.var z).maxVar + 1
  let vz1 := max B (NumTerm.add (.var z) .one).maxVar + 1
  refine v0ImpR _ _ (v0SwapL _ _ (v0ImpL _ _
    (v0Arith1 (.le (.add (.var z) .one) spec.sTerm) (.le (.var z) spec.sTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_))
  refine v0BExElimBnd vz spec.aTerm _ (max z (max vz (max vz1 B)))
    (fun u => .mem (.add (.mul (.var z) spec.aTerm) (.var u)) P)
    (fun u _ => ⟨rfl, fun ρ L _ => by
      have ha := evalSub_upd_fresh vz (t := spec.aTerm) (by dsimp only [vz]; omega) (.var u) ρ L
      have hzvz : z ≠ vz := by dsimp only [vz, NumTerm.maxVar]; omega
      show (updateEnv NumTerm.var vz (.var u) z).evalLen ρ L *
          evalSub (updateEnv NumTerm.var vz (.var u)) ρ L spec.aTerm +
          (updateEnv NumTerm.var vz (.var u) vz).evalLen ρ L =
        ρ z * spec.aTerm.evalLen ρ L + ρ u
      rw [ha, updateEnv_ne _ _ hzvz, updateEnv_same]; rfl⟩)
    (fun u hu => ?_)
  have huM : spec.maxNumVar < u := by omega
  refine v0CutW (.bEx spec.vVar spec.aTerm (spec.step.substNum spec.uVar (.var u)))
    (hTot u huM) (by v0m) ?_
  refine v0BExElimBnd spec.vVar spec.aTerm _ (max u (max z (max vz (max vz1 B))))
    (fun v => spec.stepAt u v)
    (fun v hv => by
      have hsub := sameArithShapeEnv_substVar (A := []) spec.uVar u spec.step
        (updateEnv NumTerm.var spec.vVar (.var v))
      have huv : u ≠ spec.vVar := by omega
      rw [updateEnv_ne _ _ huv] at hsub
      have hsw := updateEnv_swap_term (Ne.symm spec.vars_distinct) (.var v) (.var u) NumTerm.var
      have h1 : SameArithShapeEnv []
          (updateEnv (updateEnv NumTerm.var spec.uVar (.var u)) spec.vVar (.var v))
          (updateEnv NumTerm.var spec.vVar (.var v))
          spec.step (spec.step.substNum spec.uVar (.var u)) := by
        rw [← hsw]; exact hsub
      exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
        (spec.stepAt_shape u v huM (by omega)))
    (fun v hv => ?_)
  refine v0Cut1 (.lt (.var z) spec.sTerm)
    (v0Arith1 (.le (.add (.var z) .one) spec.sTerm) (.lt (.var z) spec.sTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  refine v0CutW (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var v)) P)
    (v0_funcPath_step_bwd spec P z u v (by omega) (by omega) (by omega)) (by v0m) ?_
  exact v0BExWit vz1 spec.aTerm (.var v)
    (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var vz1)) P)
    (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var v)) P)
    ⟨rfl, fun ρ L _ => by
      have ha := evalSub_upd_fresh vz1 (t := spec.aTerm) (by dsimp only [vz1]; omega) (.var v) ρ L
      have hzvz1 : z ≠ vz1 := by dsimp only [vz1, NumTerm.maxVar]; omega
      show ((updateEnv NumTerm.var vz1 (.var v) z).evalLen ρ L + 1) *
          evalSub (updateEnv NumTerm.var vz1 (.var v)) ρ L spec.aTerm +
          (updateEnv NumTerm.var vz1 (.var v) vz1).evalLen ρ L =
        (ρ z + 1) * spec.aTerm.evalLen ρ L + ρ v
      rw [ha, updateEnv_ne _ _ hzvz1, updateEnv_same]; rfl⟩
    (v0W (.ax (.lt (.var v) spec.aTerm)) (by v0m) (by v0m))
    (v0W (.ax (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var v)) P)) (by v0m) (by v0m))

/-- Existence of a trajectory vertex at every step `t ≤ s` for a total functional `funcPathForm`. -/
def v0_detPath_exists (spec : VLFuncGraphSpec) (P : Nat)
    (hTot : ∀ u, spec.maxNumVar < u →
      V0ExtProof [.lt (.var u) spec.aTerm]
        [.bEx spec.vVar spec.aTerm (spec.step.substNum spec.uVar (.var u))])
    (tTerm : NumTerm) :
    let v0 := max (spec.maxNumVar + 1) tTerm.maxVar + 1
    V0ExtProof [funcPathForm spec P, .lt .zero spec.aTerm, .le tTerm spec.sTerm]
      [.bEx v0 spec.aTerm (.mem (.add (.mul tTerm spec.aTerm) (.var v0)) P)] := by
  let B := max (spec.maxNumVar + 1) tTerm.maxVar
  have hB : spec.maxNumVar + 1 ≤ B := Nat.le_max_left _ _
  let Pr := detPathExPred spec P B hB
  have hind := v0IndPred Pr [funcPathForm spec P, .lt .zero spec.aTerm] [] tTerm
    (v0_detPath_exists_base spec P B hB)
    (fun z hz => v0_detPath_exists_step spec P B z hTot hB
      (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz))
  dsimp only [Pr, detPathExPred, detPathExForm] at hind
  exact v0Cut1 (.imp (.le tTerm spec.sTerm)
      (.bEx (max B tTerm.maxVar + 1) spec.aTerm
        (.mem (.add (.mul tTerm spec.aTerm) (.var (max B tTerm.maxVar + 1))) P)))
    (v0WL hind (by v0m))
    (v0ImpL _ _ (v0W (.ax (.le tTerm spec.sTerm)) (by v0m) (by v0m))
      (by
        have hEq : max B tTerm.maxVar + 1 = max (spec.maxNumVar + 1) tTerm.maxVar + 1 := by
          dsimp only [B]; omega
        rw [hEq]
        exact v0W (.ax (.bEx (max (spec.maxNumVar + 1) tTerm.maxVar + 1) spec.aTerm
          (.mem (.add (.mul tTerm spec.aTerm)
            (.var (max (spec.maxNumVar + 1) tTerm.maxVar + 1))) P)))
          (by v0m) (by v0m)))

private def detPathUniqForm (spec : VLFuncGraphSpec) (P B : Nat) (τ : NumTerm) : SigmaB0Form :=
  let x1 := max B τ.maxVar + 1
  let x2 := x1 + 1
  .imp (.le τ spec.sTerm)
    (.bAll x1 spec.aTerm (.bAll x2 spec.aTerm
      (.imp (.and (.mem (.add (.mul τ spec.aTerm) (.var x1)) P)
                  (.mem (.add (.mul τ spec.aTerm) (.var x2)) P))
        (.eq (.var x1) (.var x2)))))

private def detPathUniqPred (spec : VLFuncGraphSpec) (P B : Nat) (hB : spec.maxNumVar + 1 ≤ B) :
    TermPredForm :=
  { boundVar := B + 4
    pred := detPathUniqForm spec P B
    pred_maxVar := fun τ => by
      have hS : spec.sTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
      have hA : spec.aTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
      dsimp only [detPathUniqForm, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
      repeat first | apply Nat.max_le.mpr; constructor | omega
    pred_shape := fun C s₁ s₂ τ₁ τ₂ hf hτ => by
      let x1 := max B τ₁.maxVar + 1; let x2 := x1 + 1
      let y1 := max B τ₂.maxVar + 1; let y2 := y1 + 1
      have hS : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L spec.sTerm = evalSub s₂ ρ L spec.sTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L spec.sTerm fun y hy =>
          hf y (by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega) ρ L hC
      have hA : ∀ ρ L, satArithList C ρ L →
          evalSub s₁ ρ L spec.aTerm = evalSub s₂ ρ L spec.aTerm := fun ρ L hC =>
        evalSub_congr_maxVar s₁ s₂ ρ L spec.aTerm fun y hy =>
          hf y (by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega) ρ L hC
      refine ⟨fun ρ L hC => by
          show evalSub s₁ ρ L τ₁ ≤ evalSub s₁ ρ L spec.sTerm ↔
            evalSub s₂ ρ L τ₂ ≤ evalSub s₂ ρ L spec.sTerm
          rw [hτ ρ L hC, hS ρ L hC],
        ⟨hA, fun sa => ⟨fun ρ L hC => by
          have hA1 := evalSub_congr_maxVar (updateEnv s₁ x1 sa) s₁ ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [x1, VLFuncGraphSpec.maxNumVar] at *; omega)]
          have hA2 := evalSub_congr_maxVar (updateEnv s₂ y1 sa) s₂ ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [y1, VLFuncGraphSpec.maxNumVar] at *; omega)]
          rw [hA1, hA2, hA ρ L hC],
        fun sb => ⟨⟨⟨rfl, fun ρ L hC => by
          have hτ1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ x1 sa) x2 sb) s₁ ρ L τ₁
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
                  updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hτ2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ y1 sa) y2 sb) s₂ ρ L τ₂
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
                  updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have hA1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ x1 sa) x2 sb) s₁ ρ L spec.aTerm
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [x2, x1, VLFuncGraphSpec.maxNumVar] at *; omega),
                  updateEnv_ne _ _ (by dsimp only [x1, VLFuncGraphSpec.maxNumVar] at *; omega)]
          have hA2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ y1 sa) y2 sb) s₂ ρ L spec.aTerm
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [y2, y1, VLFuncGraphSpec.maxNumVar] at *; omega),
                  updateEnv_ne _ _ (by dsimp only [y1, VLFuncGraphSpec.maxNumVar] at *; omega)]
          show evalSub (updateEnv (updateEnv s₁ x1 sa) x2 sb) ρ L τ₁ *
              evalSub (updateEnv (updateEnv s₁ x1 sa) x2 sb) ρ L spec.aTerm +
              (updateEnv (updateEnv s₁ x1 sa) x2 sb x1).evalLen ρ L =
            evalSub (updateEnv (updateEnv s₂ y1 sa) y2 sb) ρ L τ₂ *
              evalSub (updateEnv (updateEnv s₂ y1 sa) y2 sb) ρ L spec.aTerm +
              (updateEnv (updateEnv s₂ y1 sa) y2 sb y1).evalLen ρ L
          rw [hτ1, hτ2, hA1, hA2, hτ ρ L hC, hA ρ L hC,
            updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [y2]; omega), updateEnv_same]⟩,
         ⟨rfl, fun ρ L hC => by
          have hτ1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ x1 sa) x2 sb) s₁ ρ L τ₁
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
                  updateEnv_ne _ _ (by dsimp only [x1]; omega)]
          have hτ2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ y1 sa) y2 sb) s₂ ρ L τ₂
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
                  updateEnv_ne _ _ (by dsimp only [y1]; omega)]
          have hA1 := evalSub_congr_maxVar (updateEnv (updateEnv s₁ x1 sa) x2 sb) s₁ ρ L spec.aTerm
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [x2, x1, VLFuncGraphSpec.maxNumVar] at *; omega),
                  updateEnv_ne _ _ (by dsimp only [x1, VLFuncGraphSpec.maxNumVar] at *; omega)]
          have hA2 := evalSub_congr_maxVar (updateEnv (updateEnv s₂ y1 sa) y2 sb) s₂ ρ L spec.aTerm
            fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [y2, y1, VLFuncGraphSpec.maxNumVar] at *; omega),
                  updateEnv_ne _ _ (by dsimp only [y1, VLFuncGraphSpec.maxNumVar] at *; omega)]
          show evalSub (updateEnv (updateEnv s₁ x1 sa) x2 sb) ρ L τ₁ *
              evalSub (updateEnv (updateEnv s₁ x1 sa) x2 sb) ρ L spec.aTerm +
              (updateEnv (updateEnv s₁ x1 sa) x2 sb x2).evalLen ρ L =
            evalSub (updateEnv (updateEnv s₂ y1 sa) y2 sb) ρ L τ₂ *
              evalSub (updateEnv (updateEnv s₂ y1 sa) y2 sb) ρ L spec.aTerm +
              (updateEnv (updateEnv s₂ y1 sa) y2 sb y2).evalLen ρ L
          rw [hτ1, hτ2, hA1, hA2, hτ ρ L hC, hA ρ L hC, updateEnv_same, updateEnv_same]⟩⟩,
         fun ρ L _ => by
          show (updateEnv (updateEnv s₁ x1 sa) x2 sb x1).evalLen ρ L =
              (updateEnv (updateEnv s₁ x1 sa) x2 sb x2).evalLen ρ L ↔
            (updateEnv (updateEnv s₂ y1 sa) y2 sb y1).evalLen ρ L =
              (updateEnv (updateEnv s₂ y1 sa) y2 sb y2).evalLen ρ L
          rw [updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [y2]; omega), updateEnv_same, updateEnv_same]⟩⟩⟩⟩ }

private def v0_detPath_unique_base (spec : VLFuncGraphSpec) (P B : Nat)
    (hB : spec.maxNumVar + 1 ≤ B) :
    V0ExtProof [funcPathForm spec P] [detPathUniqForm spec P B .zero] := by
  dsimp only [detPathUniqForm]
  let x1 := max B NumTerm.zero.maxVar + 1; let x2 := x1 + 1
  have hA_le : spec.aTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
  refine v0ImpR _ _ ?_
  refine v0BAllIntroBnd x1 spec.aTerm _ (x2 + 1)
    (fun a => .bAll x2 spec.aTerm
      (.imp (.and (.mem (.add (.mul .zero spec.aTerm) (.var a)) P)
                  (.mem (.add (.mul .zero spec.aTerm) (.var x2)) P))
        (.eq (.var a) (.var x2))))
    (fun a ha => ⟨fun ρ L _ => evalSub_upd_fresh x1 (t := spec.aTerm)
        (by dsimp only [x1]; omega) (.var a) ρ L,
      fun sb => ⟨⟨⟨rfl, fun ρ L _ => by
        have hA := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb)
          (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
                updateEnv_ne _ _ (by dsimp only [x1]; omega),
                updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        show 0 * evalSub (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb) ρ L spec.aTerm +
            (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb x1).evalLen ρ L =
          0 * evalSub (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm +
            (updateEnv NumTerm.var x2 sb a).evalLen ρ L
        rw [hA, updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same,
            updateEnv_ne _ _ (by omega)]⟩,
       ⟨rfl, fun ρ L _ => by
        have hA := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb)
          (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
                updateEnv_ne _ _ (by dsimp only [x1]; omega),
                updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
        show 0 * evalSub (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb) ρ L spec.aTerm +
            (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb x2).evalLen ρ L =
          0 * evalSub (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm +
            (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
        rw [hA, updateEnv_same, updateEnv_same]⟩⟩,
       fun ρ L _ => by
        show (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb x1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var x1 (.var a)) x2 sb x2).evalLen ρ L ↔
          (updateEnv NumTerm.var x2 sb a).evalLen ρ L =
            (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
        rw [updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩⟩)
    (fun a ha => v0BAllIntroBnd x2 spec.aTerm _ (max a (x2 + 1))
      (fun b => .imp (.and (.mem (.add (.mul .zero spec.aTerm) (.var a)) P)
                           (.mem (.add (.mul .zero spec.aTerm) (.var b)) P))
        (.eq (.var a) (.var b)))
      (fun b hb => ⟨⟨⟨rfl, fun ρ L _ => by
        have hA := evalSub_upd_fresh x2 (t := spec.aTerm) (by dsimp only [x2, x1]; omega) (.var b) ρ L
        show 0 * evalSub (updateEnv NumTerm.var x2 (.var b)) ρ L spec.aTerm +
            (updateEnv NumTerm.var x2 (.var b) a).evalLen ρ L =
          0 * spec.aTerm.evalLen ρ L + ρ a
        rw [hA, updateEnv_ne _ _ (by omega)]; rfl⟩,
       ⟨rfl, fun ρ L _ => by
        have hA := evalSub_upd_fresh x2 (t := spec.aTerm) (by dsimp only [x2, x1]; omega) (.var b) ρ L
        show 0 * evalSub (updateEnv NumTerm.var x2 (.var b)) ρ L spec.aTerm +
            (updateEnv NumTerm.var x2 (.var b) x2).evalLen ρ L =
          0 * spec.aTerm.evalLen ρ L + ρ b
        rw [hA, updateEnv_same]; rfl⟩⟩,
       fun ρ L _ => by
        show (updateEnv NumTerm.var x2 (.var b) a).evalLen ρ L =
            (updateEnv NumTerm.var x2 (.var b) x2).evalLen ρ L ↔ ρ a = ρ b
        rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩)
      (fun b _ => v0ImpR _ _ (v0AndL _ _ (by
        refine v0CutW (.eq (.add (.mul .zero spec.aTerm) (.var a)) (.var a))
          (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m) ?_
        refine v0CutW (.eq (.add (.mul .zero spec.aTerm) (.var b)) (.var b))
          (v0ArithTrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]) (by v0m) ?_
        refine v0CutW (.mem (.var a) P)
          (v0MemEq (.add (.mul .zero spec.aTerm) (.var a)) (.var a) P) (by v0m) ?_
        refine v0CutW (.mem (.var b) P)
          (v0MemEq (.add (.mul .zero spec.aTerm) (.var b)) (.var b) P) (by v0m) ?_
        refine v0Cut1 (.eq (.var a) .zero)
          (v0IffMP (.mem (.var a) P) (.eq (.var a) .zero)
            (v0WL (v0_funcPath_base spec P (.var a)) (by v0m))
            (v0W (.ax (.mem (.var a) P)) (by v0m) (by v0m))) ?_
        refine v0Cut1 (.eq (.var b) .zero)
          (v0IffMP (.mem (.var b) P) (.eq (.var b) .zero)
            (v0WL (v0_funcPath_base spec P (.var b)) (by v0m))
            (v0W (.ax (.mem (.var b) P)) (by v0m) (by v0m))) ?_
        exact v0Arith2 (.eq (.var a) .zero) (.eq (.var b) .zero) (.eq (.var a) (.var b))
          rfl rfl rfl fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega))))

private def v0_detPath_unique_pair_step (spec : VLFuncGraphSpec) (P B z a b : Nat)
    (hFun : ∀ u v₁ v₂, spec.maxNumVar < u → spec.maxNumVar < v₁ → spec.maxNumVar < v₂ →
      V0ExtProof [.lt (.var u) spec.aTerm, .lt (.var v₁) spec.aTerm, .lt (.var v₂) spec.aTerm,
        spec.stepAt u v₁, spec.stepAt u v₂] [.eq (.var v₁) (.var v₂)])
    (hB : spec.maxNumVar + 1 ≤ B) (hzB : B + 4 < z)
    (ha : max z (max (max B (NumTerm.var z).maxVar + 2)
      (max B (NumTerm.add (.var z) .one).maxVar + 2)) + 1 < a)
    (hb : max a (max z (max (max B (NumTerm.var z).maxVar + 2)
      (max B (NumTerm.add (.var z) .one).maxVar + 2))) + 1 < b) :
    let x1 := max B (NumTerm.var z).maxVar + 1
    let x2 := x1 + 1
    V0ExtProof [funcPathForm spec P, .le (.add (.var z) .one) spec.sTerm,
      .lt (.var a) spec.aTerm, .lt (.var b) spec.aTerm,
      .mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var a)) P,
      .mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var b)) P,
      .bAll x1 spec.aTerm (.bAll x2 spec.aTerm
        (.imp (.and (.mem (.add (.mul (.var z) spec.aTerm) (.var x1)) P)
                    (.mem (.add (.mul (.var z) spec.aTerm) (.var x2)) P))
          (.eq (.var x1) (.var x2))))]
      [.eq (.var a) (.var b)] := by
  let x1 := max B (NumTerm.var z).maxVar + 1; let x2 := x1 + 1
  have hA_le : spec.aTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
  have hzM : spec.maxNumVar + 1 < z := by omega
  have haM : spec.maxNumVar + 1 < a := by omega
  have hbM : spec.maxNumVar + 1 < b := by omega
  refine v0Cut1 (.lt (.var z) spec.sTerm)
    (v0Arith1 (.le (.add (.var z) .one) spec.sTerm) (.lt (.var z) spec.sTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_
  let rhsA := SigmaB0Form.bEx spec.uVar spec.aTerm
    (.and (.mem (.add (.mul (.var z) spec.aTerm) (.var spec.uVar)) P)
      (spec.step.substNum spec.vVar (.var a)))
  let rhsB := SigmaB0Form.bEx spec.uVar spec.aTerm
    (.and (.mem (.add (.mul (.var z) spec.aTerm) (.var spec.uVar)) P)
      (spec.step.substNum spec.vVar (.var b)))
  refine v0Cut1 rhsA
    (v0IffMP (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var a)) P) rhsA
      (v0WL (v0_funcPath_step spec P z a hzM haM) (by v0m))
      (v0W (.ax (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var a)) P)) (by v0m) (by v0m))) ?_
  refine v0Cut1 rhsB
    (v0IffMP (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var b)) P) rhsB
      (v0WL (v0_funcPath_step spec P z b hzM hbM) (by v0m))
      (v0W (.ax (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var b)) P)) (by v0m) (by v0m))) ?_
  refine v0BExElimBnd spec.uVar spec.aTerm _ (max b (max a (max z x2)) + 1)
    (fun u2 => .and (.mem (.add (.mul (.var z) spec.aTerm) (.var u2)) P) (spec.stepAt u2 b))
    (fun u2 hu2 => ⟨⟨rfl, fun ρ L _ => by
      have hA := evalSub_upd_fresh spec.uVar (t := spec.aTerm)
        (by have := spec.aTerm_fresh; omega) (.var u2) ρ L
      have hzu : z ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hzM; omega
      show (updateEnv NumTerm.var spec.uVar (.var u2) z).evalLen ρ L *
          evalSub (updateEnv NumTerm.var spec.uVar (.var u2)) ρ L spec.aTerm +
          (updateEnv NumTerm.var spec.uVar (.var u2) spec.uVar).evalLen ρ L =
        ρ z * spec.aTerm.evalLen ρ L + ρ u2
      rw [hA, updateEnv_ne _ _ hzu, updateEnv_same]; rfl⟩,
     by
       have h2 := sameArithShapeEnv_substVar (A := []) spec.vVar b spec.step
         (updateEnv NumTerm.var spec.uVar (.var u2))
       have hbu : b ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hbM; omega
       rw [updateEnv_ne _ _ hbu] at h2
       exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2)
         (spec.stepAt_shape u2 b (by omega) (by omega))⟩)
    (fun u2 hu2 => ?_)
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  refine v0WL (Γ := rhsA :: [.lt (.var u2) spec.aTerm,
    .mem (.add (.mul (.var z) spec.aTerm) (.var u2)) P, spec.stepAt u2 b,
    .lt (.var a) spec.aTerm, .lt (.var b) spec.aTerm,
    .bAll x1 spec.aTerm (.bAll x2 spec.aTerm
      (.imp (.and (.mem (.add (.mul (.var z) spec.aTerm) (.var x1)) P)
                  (.mem (.add (.mul (.var z) spec.aTerm) (.var x2)) P))
        (.eq (.var x1) (.var x2))))]) ?_ (by v0m)
  refine v0BExElimBnd spec.uVar spec.aTerm _ (max u2 (max b (max a (max z x2))) + 1)
    (fun u1 => .and (.mem (.add (.mul (.var z) spec.aTerm) (.var u1)) P) (spec.stepAt u1 a))
    (fun u1 hu1 => ⟨⟨rfl, fun ρ L _ => by
      have hA := evalSub_upd_fresh spec.uVar (t := spec.aTerm)
        (by have := spec.aTerm_fresh; omega) (.var u1) ρ L
      have hzu : z ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at hzM; omega
      show (updateEnv NumTerm.var spec.uVar (.var u1) z).evalLen ρ L *
          evalSub (updateEnv NumTerm.var spec.uVar (.var u1)) ρ L spec.aTerm +
          (updateEnv NumTerm.var spec.uVar (.var u1) spec.uVar).evalLen ρ L =
        ρ z * spec.aTerm.evalLen ρ L + ρ u1
      rw [hA, updateEnv_ne _ _ hzu, updateEnv_same]; rfl⟩,
     by
       have h2 := sameArithShapeEnv_substVar (A := []) spec.vVar a spec.step
         (updateEnv NumTerm.var spec.uVar (.var u1))
       have hau : a ≠ spec.uVar := by dsimp only [VLFuncGraphSpec.maxNumVar] at haM; omega
       rw [updateEnv_ne _ _ hau] at h2
       exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h2)
         (spec.stepAt_shape u1 a (by omega) (by omega))⟩)
    (fun u1 hu1 => ?_)
  refine v0SwapL _ _ (v0AndL _ _ ?_)
  let mid2 := SigmaB0Form.bAll x2 spec.aTerm
    (.imp (.and (.mem (.add (.mul (.var z) spec.aTerm) (.var u1)) P)
                (.mem (.add (.mul (.var z) spec.aTerm) (.var x2)) P))
      (.eq (.var u1) (.var x2)))
  have hu1u2 : V0ExtProof
      [.bAll x1 spec.aTerm (.bAll x2 spec.aTerm
          (.imp (.and (.mem (.add (.mul (.var z) spec.aTerm) (.var x1)) P)
                      (.mem (.add (.mul (.var z) spec.aTerm) (.var x2)) P))
            (.eq (.var x1) (.var x2)))),
       .lt (.var u1) spec.aTerm, .lt (.var u2) spec.aTerm,
       .mem (.add (.mul (.var z) spec.aTerm) (.var u1)) P,
       .mem (.add (.mul (.var z) spec.aTerm) (.var u2)) P]
      [.eq (.var u1) (.var u2)] := by
    refine v0BAllUse x1 spec.aTerm (.var u1) _ mid2
      ⟨fun ρ L _ => evalSub_upd_fresh x1 (t := spec.aTerm) (by dsimp only [x1]; omega) (.var u1) ρ L,
        fun sb => ⟨⟨⟨rfl, fun ρ L _ => by
          have hA := evalSub_congr_maxVar
            (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb)
            (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
                  updateEnv_ne _ _ (by dsimp only [x1]; omega),
                  updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
          show (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb z).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb) ρ L spec.aTerm +
              (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb x1).evalLen ρ L =
            (updateEnv NumTerm.var x2 sb z).evalLen ρ L *
              evalSub (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm +
              (updateEnv NumTerm.var x2 sb u1).evalLen ρ L
          rw [hA, updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [x1, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same,
              updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by omega)]⟩,
         ⟨rfl, fun ρ L _ => by
          have hA := evalSub_congr_maxVar
            (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb)
            (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm fun y hy => by
              rw [updateEnv_ne _ _ (by dsimp only [x2, x1]; omega),
                  updateEnv_ne _ _ (by dsimp only [x1]; omega),
                  updateEnv_ne _ _ (by dsimp only [x2, x1]; omega)]
          show (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb z).evalLen ρ L *
              evalSub (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb) ρ L spec.aTerm +
              (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb x2).evalLen ρ L =
            (updateEnv NumTerm.var x2 sb z).evalLen ρ L *
              evalSub (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm +
              (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
          rw [hA, updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
              updateEnv_ne _ _ (by dsimp only [x1, NumTerm.maxVar]; omega),
              updateEnv_same, updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
              updateEnv_same]⟩⟩,
         fun ρ L _ => by
          show (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb x1).evalLen ρ L =
              (updateEnv (updateEnv NumTerm.var x1 (.var u1)) x2 sb x2).evalLen ρ L ↔
            (updateEnv NumTerm.var x2 sb u1).evalLen ρ L =
              (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
          rw [updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same, updateEnv_same,
              updateEnv_ne _ _ (by omega), updateEnv_same]⟩⟩
      (v0W (.ax (.lt (.var u1) spec.aTerm)) (by v0m) (by v0m)) ?_
    refine v0BAllUse x2 spec.aTerm (.var u2) _
      (.imp (.and (.mem (.add (.mul (.var z) spec.aTerm) (.var u1)) P)
                  (.mem (.add (.mul (.var z) spec.aTerm) (.var u2)) P))
        (.eq (.var u1) (.var u2)))
      ⟨⟨⟨rfl, fun ρ L _ => by
        have hA := evalSub_upd_fresh x2 (t := spec.aTerm) (by dsimp only [x2, x1]; omega) (.var u2) ρ L
        show (updateEnv NumTerm.var x2 (.var u2) z).evalLen ρ L *
            evalSub (updateEnv NumTerm.var x2 (.var u2)) ρ L spec.aTerm +
            (updateEnv NumTerm.var x2 (.var u2) u1).evalLen ρ L =
          ρ z * spec.aTerm.evalLen ρ L + ρ u1
        rw [hA, updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega)]; rfl⟩,
       ⟨rfl, fun ρ L _ => by
        have hA := evalSub_upd_fresh x2 (t := spec.aTerm) (by dsimp only [x2, x1]; omega) (.var u2) ρ L
        show (updateEnv NumTerm.var x2 (.var u2) z).evalLen ρ L *
            evalSub (updateEnv NumTerm.var x2 (.var u2)) ρ L spec.aTerm +
            (updateEnv NumTerm.var x2 (.var u2) x2).evalLen ρ L =
          ρ z * spec.aTerm.evalLen ρ L + ρ u2
        rw [hA, updateEnv_ne _ _ (by dsimp only [x2, x1, NumTerm.maxVar]; omega),
            updateEnv_same]; rfl⟩⟩,
       fun ρ L _ => by
        show (updateEnv NumTerm.var x2 (.var u2) u1).evalLen ρ L =
            (updateEnv NumTerm.var x2 (.var u2) x2).evalLen ρ L ↔ ρ u1 = ρ u2
        rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩
      (v0W (.ax (.lt (.var u2) spec.aTerm)) (by v0m) (by v0m))
      (v0ImpL _ _
        (.andR _ _
          (v0W (.ax (.mem (.add (.mul (.var z) spec.aTerm) (.var u1)) P)) (by v0m) (by v0m))
          (v0W (.ax (.mem (.add (.mul (.var z) spec.aTerm) (.var u2)) P)) (by v0m) (by v0m)))
        (v0W (.ax (.eq (.var u1) (.var u2))) (by v0m) (by v0m)))
  refine v0CutW (.eq (.var u1) (.var u2)) hu1u2 (by v0m) ?_
  have hstep_eq : SameArithShapeEnv [.eq (.var u1) (.var u2)] NumTerm.var NumTerm.var
      (spec.stepAt u1 a) (spec.stepAt u2 a) := by
    have h1 := spec.stepAt_shape (A := [.eq (.var u1) (.var u2)]) u1 a (by omega) (by omega)
    have h2 := spec.stepAt_shape (A := [.eq (.var u1) (.var u2)]) u2 a (by omega) (by omega)
    have hm : SameArithShapeEnv [.eq (.var u1) (.var u2)]
        (updateEnv (updateEnv NumTerm.var spec.uVar (.var u1)) spec.vVar (.var a))
        (updateEnv (updateEnv NumTerm.var spec.uVar (.var u2)) spec.vVar (.var a))
        spec.step spec.step :=
      sameArithShapeEnv_self _ spec.step _ _ fun y _ ρ L hC => by
        have heq := of_decide_eq_true (hC _ List.mem_cons_self)
        dsimp only [satArithAtom, NumTerm.evalLen] at heq
        rcases Decidable.em (y = spec.vVar) with rfl | hyv
        · simp [updateEnv]
        · rcases Decidable.em (y = spec.uVar) with rfl | hyu
          · simp [updateEnv, hyv]; exact heq
          · simp [updateEnv, hyv, hyu]
    exact sameArithShapeEnv_trans (sameArithShapeEnv_symm' _ _ _ _ h1)
      (sameArithShapeEnv_trans hm h2)
  refine v0CutW (spec.stepAt u2 a)
    (v0ShapeEqCond [.eq (.var u1) (.var u2)]
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
      (spec.stepAt u1 a) (spec.stepAt u2 a) hstep_eq).1 (by v0m) ?_
  exact v0WL (hFun u2 a b (by omega) (by omega) (by omega)) (by v0m)

private def v0_detPath_unique_step (spec : VLFuncGraphSpec) (P B z : Nat)
    (hFun : ∀ u v₁ v₂, spec.maxNumVar < u → spec.maxNumVar < v₁ → spec.maxNumVar < v₂ →
      V0ExtProof [.lt (.var u) spec.aTerm, .lt (.var v₁) spec.aTerm, .lt (.var v₂) spec.aTerm,
        spec.stepAt u v₁, spec.stepAt u v₂] [.eq (.var v₁) (.var v₂)])
    (hB : spec.maxNumVar + 1 ≤ B) (hzB : B + 4 < z) :
    V0ExtProof (detPathUniqForm spec P B (.var z) :: [funcPathForm spec P])
      [detPathUniqForm spec P B (.add (.var z) .one)] := by
  dsimp only [detPathUniqForm]
  let x1 := max B (NumTerm.var z).maxVar + 1; let x2 := x1 + 1
  let y1 := max B (NumTerm.add (.var z) .one).maxVar + 1; let y2 := y1 + 1
  have hA_le : spec.aTerm.maxVar ≤ B := by dsimp only [VLFuncGraphSpec.maxNumVar] at hB; omega
  refine v0ImpR _ _ (v0SwapL _ _ (v0ImpL _ _
    (v0Arith1 (.le (.add (.var z) .one) spec.sTerm) (.le (.var z) spec.sTerm) rfl rfl fun ρ L h1 => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) ?_))
  refine v0BAllIntroBnd y1 spec.aTerm _ (max z (max x2 y2) + 1)
    (fun a => .bAll y2 spec.aTerm
      (.imp (.and (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var a)) P)
                  (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var y2)) P))
        (.eq (.var a) (.var y2))))
    (fun a ha => ⟨fun ρ L _ => evalSub_upd_fresh y1 (t := spec.aTerm)
        (by dsimp only [y1]; omega) (.var a) ρ L,
      fun sb => ⟨⟨⟨rfl, fun ρ L _ => by
        have hA := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb)
          (updateEnv NumTerm.var y2 sb) ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
                updateEnv_ne _ _ (by dsimp only [y1]; omega),
                updateEnv_ne _ _ (by dsimp only [y2, y1]; omega)]
        show ((updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb z).evalLen ρ L + 1) *
            evalSub (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb) ρ L spec.aTerm +
            (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb y1).evalLen ρ L =
          ((updateEnv NumTerm.var y2 sb z).evalLen ρ L + 1) *
            evalSub (updateEnv NumTerm.var y2 sb) ρ L spec.aTerm +
            (updateEnv NumTerm.var y2 sb a).evalLen ρ L
        rw [hA, updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [y2]; omega), updateEnv_same,
            updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega)]⟩,
       ⟨rfl, fun ρ L _ => by
        have hA := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb)
          (updateEnv NumTerm.var y2 sb) ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [y2, y1]; omega),
                updateEnv_ne _ _ (by dsimp only [y1]; omega),
                updateEnv_ne _ _ (by dsimp only [y2, y1]; omega)]
        show ((updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb z).evalLen ρ L + 1) *
            evalSub (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb) ρ L spec.aTerm +
            (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb y2).evalLen ρ L =
          ((updateEnv NumTerm.var y2 sb z).evalLen ρ L + 1) *
            evalSub (updateEnv NumTerm.var y2 sb) ρ L spec.aTerm +
            (updateEnv NumTerm.var y2 sb y2).evalLen ρ L
        rw [hA, updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by dsimp only [y1, NumTerm.maxVar]; omega),
            updateEnv_same, updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_same]⟩⟩,
       fun ρ L _ => by
        show (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb y1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var y1 (.var a)) y2 sb y2).evalLen ρ L ↔
          (updateEnv NumTerm.var y2 sb a).evalLen ρ L =
            (updateEnv NumTerm.var y2 sb y2).evalLen ρ L
        rw [updateEnv_ne _ _ (by dsimp only [y2]; omega), updateEnv_same, updateEnv_same,
            updateEnv_ne _ _ (by omega), updateEnv_same]⟩⟩)
    (fun a ha => v0BAllIntroBnd y2 spec.aTerm _ (max a (max z (max x2 y2)) + 1)
      (fun b => .imp (.and (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var a)) P)
                           (.mem (.add (.mul (.add (.var z) .one) spec.aTerm) (.var b)) P))
        (.eq (.var a) (.var b)))
      (fun b hb => ⟨⟨⟨rfl, fun ρ L _ => by
        have hA := evalSub_upd_fresh y2 (t := spec.aTerm) (by dsimp only [y2, y1]; omega) (.var b) ρ L
        show ((updateEnv NumTerm.var y2 (.var b) z).evalLen ρ L + 1) *
            evalSub (updateEnv NumTerm.var y2 (.var b)) ρ L spec.aTerm +
            (updateEnv NumTerm.var y2 (.var b) a).evalLen ρ L =
          (ρ z + 1) * spec.aTerm.evalLen ρ L + ρ a
        rw [hA, updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_ne _ _ (by omega)]; rfl⟩,
       ⟨rfl, fun ρ L _ => by
        have hA := evalSub_upd_fresh y2 (t := spec.aTerm) (by dsimp only [y2, y1]; omega) (.var b) ρ L
        show ((updateEnv NumTerm.var y2 (.var b) z).evalLen ρ L + 1) *
            evalSub (updateEnv NumTerm.var y2 (.var b)) ρ L spec.aTerm +
            (updateEnv NumTerm.var y2 (.var b) y2).evalLen ρ L =
          (ρ z + 1) * spec.aTerm.evalLen ρ L + ρ b
        rw [hA, updateEnv_ne _ _ (by dsimp only [y2, y1, NumTerm.maxVar]; omega),
            updateEnv_same]; rfl⟩⟩,
       fun ρ L _ => by
        show (updateEnv NumTerm.var y2 (.var b) a).evalLen ρ L =
            (updateEnv NumTerm.var y2 (.var b) y2).evalLen ρ L ↔ ρ a = ρ b
        rw [updateEnv_ne _ _ (by omega), updateEnv_same]; rfl⟩)
      (fun b hb => v0ImpR _ _ (v0AndL _ _
        (v0WL (v0_detPath_unique_pair_step spec P B z a b hFun hB hzB ha hb) (by v0m)))))

/-- Uniqueness of the trajectory vertex at every step `t ≤ s` for a functional `funcPathForm`. -/
def v0_detPath_unique (spec : VLFuncGraphSpec) (P : Nat)
    (hFun : ∀ u v₁ v₂, spec.maxNumVar < u → spec.maxNumVar < v₁ → spec.maxNumVar < v₂ →
      V0ExtProof [.lt (.var u) spec.aTerm, .lt (.var v₁) spec.aTerm, .lt (.var v₂) spec.aTerm,
        spec.stepAt u v₁, spec.stepAt u v₂] [.eq (.var v₁) (.var v₂)])
    (tTerm : NumTerm) (v₁ v₂ : NumTerm) :
    V0ExtProof [funcPathForm spec P, .le tTerm spec.sTerm,
      .lt v₁ spec.aTerm, .lt v₂ spec.aTerm,
      .mem (.add (.mul tTerm spec.aTerm) v₁) P,
      .mem (.add (.mul tTerm spec.aTerm) v₂) P]
      [.eq v₁ v₂] := by
  let B := max (spec.maxNumVar + 1) (max tTerm.maxVar (max v₁.maxVar v₂.maxVar))
  have hB : spec.maxNumVar + 1 ≤ B := Nat.le_max_left _ _
  let Pr := detPathUniqPred spec P B hB
  have hind := v0IndPred Pr [funcPathForm spec P] [] tTerm
    (v0_detPath_unique_base spec P B hB)
    (fun z hz => v0_detPath_unique_step spec P B z hFun hB (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz))
  dsimp only [Pr, detPathUniqPred] at hind
  let x1 := max B tTerm.maxVar + 1; let x2 := x1 + 1
  refine v0CutW (detPathUniqForm spec P B tTerm) hind (by v0m) ?_
  dsimp only [detPathUniqForm]
  refine v0ImpL _ _ (v0W (.ax (.le tTerm spec.sTerm)) (by v0m) (by v0m)) ?_
  let mid2 := SigmaB0Form.bAll x2 spec.aTerm
    (.imp (.and (.mem (.add (.mul tTerm spec.aTerm) v₁) P)
                (.mem (.add (.mul tTerm spec.aTerm) (.var x2)) P))
      (.eq v₁ (.var x2)))
  refine v0BAllUse x1 spec.aTerm v₁ _ mid2
    ⟨fun ρ L _ => evalSub_upd_fresh x1 (t := spec.aTerm)
        (by dsimp only [x1, B, VLFuncGraphSpec.maxNumVar]; omega) v₁ ρ L,
      fun sb => ⟨⟨⟨rfl, fun ρ L _ => by
        have hT := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb)
          (updateEnv NumTerm.var x2 sb) ρ L tTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [x2, x1, B]; omega),
                updateEnv_ne _ _ (by dsimp only [x1, B]; omega),
                updateEnv_ne _ _ (by dsimp only [x2, x1, B]; omega)]
        have hA := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb)
          (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [x2, x1, B, VLFuncGraphSpec.maxNumVar]; omega),
                updateEnv_ne _ _ (by dsimp only [x1, B, VLFuncGraphSpec.maxNumVar]; omega),
                updateEnv_ne _ _ (by dsimp only [x2, x1, B, VLFuncGraphSpec.maxNumVar]; omega)]
        have hV1 := evalSub_upd_fresh x2 (t := v₁) (by dsimp only [x2, x1, B]; omega) sb ρ L
        show evalSub (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb) ρ L tTerm *
            evalSub (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb) ρ L spec.aTerm +
            (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb x1).evalLen ρ L =
          evalSub (updateEnv NumTerm.var x2 sb) ρ L tTerm *
            evalSub (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm +
            evalSub (updateEnv NumTerm.var x2 sb) ρ L v₁
        rw [hT, hA, hV1, updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same]⟩,
       ⟨rfl, fun ρ L _ => by
        have hT := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb)
          (updateEnv NumTerm.var x2 sb) ρ L tTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [x2, x1, B]; omega),
                updateEnv_ne _ _ (by dsimp only [x1, B]; omega),
                updateEnv_ne _ _ (by dsimp only [x2, x1, B]; omega)]
        have hA := evalSub_congr_maxVar (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb)
          (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm fun y hy => by
            rw [updateEnv_ne _ _ (by dsimp only [x2, x1, B, VLFuncGraphSpec.maxNumVar]; omega),
                updateEnv_ne _ _ (by dsimp only [x1, B, VLFuncGraphSpec.maxNumVar]; omega),
                updateEnv_ne _ _ (by dsimp only [x2, x1, B, VLFuncGraphSpec.maxNumVar]; omega)]
        show evalSub (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb) ρ L tTerm *
            evalSub (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb) ρ L spec.aTerm +
            (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb x2).evalLen ρ L =
          evalSub (updateEnv NumTerm.var x2 sb) ρ L tTerm *
            evalSub (updateEnv NumTerm.var x2 sb) ρ L spec.aTerm +
            (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
        rw [hT, hA, updateEnv_same, updateEnv_same]⟩⟩,
       fun ρ L _ => by
        have hV1 := evalSub_upd_fresh x2 (t := v₁) (by dsimp only [x2, x1, B]; omega) sb ρ L
        show (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb x1).evalLen ρ L =
            (updateEnv (updateEnv NumTerm.var x1 v₁) x2 sb x2).evalLen ρ L ↔
          evalSub (updateEnv NumTerm.var x2 sb) ρ L v₁ = (updateEnv NumTerm.var x2 sb x2).evalLen ρ L
        rw [hV1, updateEnv_ne _ _ (by dsimp only [x2]; omega), updateEnv_same, updateEnv_same,
            updateEnv_same]⟩⟩
    (v0W (.ax (.lt v₁ spec.aTerm)) (by v0m) (by v0m)) ?_
  exact v0BAllUse x2 spec.aTerm v₂ _
    (.imp (.and (.mem (.add (.mul tTerm spec.aTerm) v₁) P)
                (.mem (.add (.mul tTerm spec.aTerm) v₂) P))
      (.eq v₁ v₂))
    ⟨⟨⟨rfl, fun ρ L _ => by
      have hT := evalSub_upd_fresh x2 (t := tTerm) (by dsimp only [x2, x1, B]; omega) v₂ ρ L
      have hA := evalSub_upd_fresh x2 (t := spec.aTerm)
        (by dsimp only [x2, x1, B, VLFuncGraphSpec.maxNumVar]; omega) v₂ ρ L
      have hV1 := evalSub_upd_fresh x2 (t := v₁) (by dsimp only [x2, x1, B]; omega) v₂ ρ L
      show evalSub (updateEnv NumTerm.var x2 v₂) ρ L tTerm *
          evalSub (updateEnv NumTerm.var x2 v₂) ρ L spec.aTerm +
          evalSub (updateEnv NumTerm.var x2 v₂) ρ L v₁ =
        tTerm.evalLen ρ L * spec.aTerm.evalLen ρ L + v₁.evalLen ρ L
      rw [hT, hA, hV1]⟩,
     ⟨rfl, fun ρ L _ => by
      have hT := evalSub_upd_fresh x2 (t := tTerm) (by dsimp only [x2, x1, B]; omega) v₂ ρ L
      have hA := evalSub_upd_fresh x2 (t := spec.aTerm)
        (by dsimp only [x2, x1, B, VLFuncGraphSpec.maxNumVar]; omega) v₂ ρ L
      show evalSub (updateEnv NumTerm.var x2 v₂) ρ L tTerm *
          evalSub (updateEnv NumTerm.var x2 v₂) ρ L spec.aTerm +
          (updateEnv NumTerm.var x2 v₂ x2).evalLen ρ L =
        tTerm.evalLen ρ L * spec.aTerm.evalLen ρ L + v₂.evalLen ρ L
      rw [hT, hA, updateEnv_same]⟩⟩,
     fun ρ L _ => by
      have hV1 := evalSub_upd_fresh x2 (t := v₁) (by dsimp only [x2, x1, B]; omega) v₂ ρ L
      show evalSub (updateEnv NumTerm.var x2 v₂) ρ L v₁ =
          (updateEnv NumTerm.var x2 v₂ x2).evalLen ρ L ↔ v₁.evalLen ρ L = v₂.evalLen ρ L
      rw [hV1, updateEnv_same]⟩
    (v0W (.ax (.lt v₂ spec.aTerm)) (by v0m) (by v0m))
    (v0ImpL _ _
      (.andR _ _
        (v0W (.ax (.mem (.add (.mul tTerm spec.aTerm) v₁) P)) (by v0m) (by v0m))
        (v0W (.ax (.mem (.add (.mul tTerm spec.aTerm) v₂) P)) (by v0m) (by v0m)))
      (v0W (.ax (.eq v₁ v₂)) (by v0m) (by v0m)))

end PNP.VLVNLSecondOrder
