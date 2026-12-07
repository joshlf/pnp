/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeProgramsCore

/-!
# Suffix-Pointer Register Machines for Tail-Recursive `CONS`-Free Programs

This module provides multi-register, multi-flag suffix-pointer state machines (`SPGenMachine`)
and their compilation into tail-recursive `CONS`-free programs (`TailCFProg`) following
Neil D. Jones (*Journal of Functional Programming* 11(1):55–94, January 2001,
`doi:10.1017/S0956796800003889`).

## Main Results

- **`spGenMachine_computes_implies_tailCF`**: Compiles any `SPGenMachine` deciding `L` on inputs
  of length `≥ 4` (with inputs of length `< 4` handled directly by `smallWordEval`) into a
  witness for `InConsFreeTailRec L`.
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

private def smallWordEval (L : Word → Bool) {sig : CFSig} {Γ : List CFBaseTy}
    (wVar : CFExpr sig Γ .word) : CFExpr sig Γ .bool :=
  .ite (.isNil wVar) (.boolLit (L []))
    (.ite (.isNil (.tl wVar))
      (.ite (.hd wVar) (.boolLit (L [true])) (.boolLit (L [false])))
      (.ite (.isNil (.tl (.tl wVar)))
        (.ite (.hd wVar)
          (.ite (.hd (.tl wVar)) (.boolLit (L [true, true])) (.boolLit (L [true, false])))
          (.ite (.hd (.tl wVar)) (.boolLit (L [false, true])) (.boolLit (L [false, false]))))
        (.ite (.hd wVar)
          (.ite (.hd (.tl wVar))
            (.ite (.hd (.tl (.tl wVar)))
              (.boolLit (L [true, true, true])) (.boolLit (L [true, true, false])))
            (.ite (.hd (.tl (.tl wVar)))
              (.boolLit (L [true, false, true])) (.boolLit (L [true, false, false]))))
          (.ite (.hd (.tl wVar))
            (.ite (.hd (.tl (.tl wVar)))
              (.boolLit (L [false, true, true])) (.boolLit (L [false, true, false])))
            (.ite (.hd (.tl (.tl wVar)))
              (.boolLit (L [false, false, true])) (.boolLit (L [false, false, false])))))))

private theorem smallWordEval_callFree (L : Word → Bool) {sig : CFSig} {Γ : List CFBaseTy}
    (wVar : CFExpr sig Γ .word) (hw : IsCallFreeCFExpr wVar = true) :
    IsCallFreeCFExpr (smallWordEval L wVar) = true := by
  simp [smallWordEval, IsCallFreeCFExpr, hw]

private theorem smallWordEval_correct (L : Word → Bool) {sig : CFSig} {Γ : List CFBaseTy}
    (wVar : CFExpr sig Γ .word) (ρ : CFEnv Γ) (w : Word)
    (hw : evalCallFreeCFExpr wVar ρ = w) (hlen : w.length < 4) :
    evalCallFreeCFExpr (smallWordEval L wVar) ρ = L w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp [smallWordEval, evalCallFreeCFExpr, hw]
  · cases a <;> simp [smallWordEval, evalCallFreeCFExpr, hw]
  · cases a <;> cases b <;> simp [smallWordEval, evalCallFreeCFExpr, hw]
  · cases a <;> cases b <;> cases c <;> simp [smallWordEval, evalCallFreeCFExpr, hw]
  · exfalso; simp at hlen; omega

/-- Word register expression inside a suffix-pointer machine transition. -/
inductive SPWVal (R : Nat) : Type where
  | wFull : SPWVal R
  | wNil : SPWVal R
  | wVar (r : Fin R) : SPWVal R
  | wTl (r : Fin R) : SPWVal R

/-- Boolean register expression inside a suffix-pointer machine transition. -/
inductive SPBVal (R B : Nat) : Type where
  | bLit (v : Bool) : SPBVal R B
  | bVar (k : Fin B) : SPBVal R B
  | bIsNil (r : Fin R) : SPBVal R B
  | bHd (r : Fin R) : SPBVal R B

private inductive SPNode (R B F : Nat) : Type where
  | halt (out : Bool) : SPNode R B F
  | jump (nextW : Fin R → SPWVal R) (nextB : Fin B → SPBVal R B) (nextFn : Fin F) :
      SPNode R B F
  | ifNil (r : Fin R) (onT onF : SPNode R B F) : SPNode R B F
  | ifHd (r : Fin R) (onT onF : SPNode R B F) : SPNode R B F
  | ifBool (b : Fin B) (onT onF : SPNode R B F) : SPNode R B F

private structure SPProg where
  numW : Nat
  numB : Nat
  numStates : Nat
  numStates_pos : 0 < numStates
  nodes : Fin numStates → SPNode numW numB numStates

/-- Evaluate a word register expression against input `w` and word registers `ws`. -/
def evalSPWVal {R : Nat} (w : Word) (ws : Fin R → Word) : SPWVal R → Word
  | .wFull => w
  | .wNil => []
  | .wVar r => ws r
  | .wTl r => (ws r).tail

/-- Evaluate a Boolean register expression against registers `ws` and flags `bs`. -/
def evalSPBVal {R B : Nat} (ws : Fin R → Word) (bs : Fin B → Bool) :
    SPBVal R B → Bool
  | .bLit v => v
  | .bVar k => bs k
  | .bIsNil r => (ws r).isEmpty
  | .bHd r => (ws r).headD false

private def evalSPNode {R B F : Nat} (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) :
    SPNode R B F → Sum Bool ((Fin R → Word) × (Fin B → Bool) × Fin F)
  | .halt out => .inl out
  | .jump nextW nextB nextFn =>
      .inr (fun r => evalSPWVal w ws (nextW r), fun k => evalSPBVal ws bs (nextB k), nextFn)
  | .ifNil r onT onF =>
      if (ws r).isEmpty then evalSPNode w ws bs onT else evalSPNode w ws bs onF
  | .ifHd r onT onF =>
      if (ws r).headD false then evalSPNode w ws bs onT else evalSPNode w ws bs onF
  | .ifBool b onT onF =>
      if bs b then evalSPNode w ws bs onT else evalSPNode w ws bs onF

private def evalSPState (P : SPProg) (w : Word) :
    Nat → (Fin P.numW → Word) → (Fin P.numB → Bool) → Fin P.numStates → Option Bool
  | 0, _, _, _ => none
  | steps + 1, ws, bs, fn =>
      match evalSPNode w ws bs (P.nodes fn) with
      | .inl out => some out
      | .inr (ws', bs', fn') => evalSPState P w steps ws' bs' fn'

private abbrev spArgs (R B : Nat) : List CFBaseTy :=
  .word :: (List.replicate R CFBaseTy.word ++ List.replicate B CFBaseTy.bool)

private def mkSPBoolEnv {B : Nat} (bs : Fin B → Bool) :
    (k : Nat) → k ≤ B → CFEnv (List.replicate k CFBaseTy.bool)
  | 0, _ => .nil
  | k + 1, hk => .cons (bs ⟨B - (k + 1), by omega⟩) (mkSPBoolEnv bs k (by omega))

private def mkSPWordEnv {R B : Nat} (ws : Fin R → Word) (bs : Fin B → Bool) :
    (k : Nat) → k ≤ R → CFEnv (List.replicate k CFBaseTy.word ++ List.replicate B CFBaseTy.bool)
  | 0, _ => mkSPBoolEnv bs B le_rfl
  | k + 1, hk => .cons (ws ⟨R - (k + 1), by omega⟩) (mkSPWordEnv ws bs k (by omega))

private def mkSPEnv {R B : Nat} (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) :
    CFEnv (spArgs R B) :=
  .cons w (mkSPWordEnv ws bs R le_rfl)

private theorem mkSPBoolEnv_get {B : Nat} (bs : Fin B → Bool) :
    ∀ (k : Nat) (hk : k ≤ B) (j : Fin (List.replicate k CFBaseTy.bool).length),
      HEq ((mkSPBoolEnv bs k hk).get j) (bs ⟨B - k + j.1, by
        have hj := j.isLt; simp only [List.length_replicate] at hj; omega⟩)
  | 0, _, j => by exfalso; have := j.isLt; simp at this
  | k + 1, hk, ⟨0, _⟩ => by
      simp only [mkSPBoolEnv, Nat.add_zero]
      rfl
  | k + 1, hk, ⟨j + 1, hj⟩ => by
      dsimp only [mkSPBoolEnv, CFEnv.get]
      have ih := mkSPBoolEnv_get bs k (by omega) ⟨j, by simp at hj ⊢; omega⟩
      have hidx : (⟨B - k + j, by simp at hj ⊢; omega⟩ : Fin B) =
          ⟨B - (k + 1) + (j + 1), by simp at hj ⊢; omega⟩ := by
        apply Fin.ext; dsimp; omega
      exact ih.trans (by rw [hidx])

private theorem mkSPWordEnv_get_word {R B : Nat} (ws : Fin R → Word) (bs : Fin B → Bool) :
    ∀ (k : Nat) (hk : k ≤ R) (j : Nat) (hj : j < k)
      (hmem : j < (List.replicate k CFBaseTy.word ++ List.replicate B CFBaseTy.bool).length),
      HEq ((mkSPWordEnv ws bs k hk).get ⟨j, hmem⟩) (ws ⟨R - k + j, by omega⟩)
  | 0, _, j, hj, _ => by omega
  | k + 1, hk, 0, _, _ => by
      simp only [mkSPWordEnv, Nat.add_zero]
      rfl
  | k + 1, hk, j + 1, hj, hmem => by
      dsimp only [mkSPWordEnv, CFEnv.get]
      have ih := mkSPWordEnv_get_word ws bs k (by omega) j (by omega)
        (by simp at hmem ⊢; omega)
      have hidx : (⟨R - k + j, by omega⟩ : Fin R) = ⟨R - (k + 1) + (j + 1), by omega⟩ := by
        apply Fin.ext; dsimp; omega
      exact ih.trans (by rw [hidx])

private theorem mkSPWordEnv_get_bool {R B : Nat} (ws : Fin R → Word) (bs : Fin B → Bool) :
    ∀ (k : Nat) (hk : k ≤ R) (j : Nat) (hj : j < B)
      (hmem : k + j < (List.replicate k CFBaseTy.word ++ List.replicate B CFBaseTy.bool).length),
      HEq ((mkSPWordEnv ws bs k hk).get ⟨k + j, hmem⟩) (bs ⟨j, hj⟩)
  | 0, _, j, hj, hmem => by
      have h0 : 0 + j = j := Nat.zero_add j
      have hfin : (⟨0 + j, hmem⟩ :
          Fin (List.replicate 0 CFBaseTy.word ++ List.replicate B CFBaseTy.bool).length) =
          ⟨j, by simp at hmem ⊢; omega⟩ := Fin.ext h0
      rw [hfin]
      dsimp only [mkSPWordEnv]
      have ih := mkSPBoolEnv_get bs B le_rfl ⟨j, by simpa using hmem⟩
      have hidx : (⟨B - B + j, by simp at hmem ⊢; omega⟩ : Fin B) = ⟨j, hj⟩ := by
        apply Fin.ext; dsimp; omega
      exact ih.trans (by rw [hidx])
  | k + 1, hk, j, hj, hmem => by
      have hsucc : k + 1 + j = (k + j) + 1 := by omega
      have ih := mkSPWordEnv_get_bool ws bs k (by omega) j hj (by simp at hmem ⊢; omega)
      have hfin : (⟨k + 1 + j, hmem⟩ :
          Fin (List.replicate (k + 1) CFBaseTy.word ++ List.replicate B CFBaseTy.bool).length) =
          ⟨(k + j) + 1, by simp at hmem ⊢; omega⟩ := Fin.ext hsucc
      rw [hfin]
      exact ih

private theorem spArgs_ty_word {R B : Nat} (r : Fin R) :
    getElem (spArgs R B) (1 + r.1) (by have := r.isLt; simp [spArgs, List.length_append]; omega) =
      .word := by
  have hr : 1 + r.1 = r.1 + 1 := Nat.add_comm 1 r.1
  simp only [spArgs, hr, List.getElem_cons_succ, List.getElem_append_left,
    List.length_replicate, r.isLt, List.getElem_replicate]

private theorem spArgs_ty_bool {R B : Nat} (k : Fin B) :
    getElem (spArgs R B) (1 + R + k.1)
      (by have := k.isLt; simp [spArgs, List.length_append]; omega) = .bool := by
  have hk : 1 + R + k.1 = (R + k.1) + 1 := by omega
  have hge : (List.replicate R CFBaseTy.word).length ≤ R + k.1 := by
    simp only [List.length_replicate]; omega
  simp only [spArgs, hk, List.getElem_cons_succ]
  rw [List.getElem_append_right hge]
  simp only [List.length_replicate, Nat.add_sub_cancel_left, List.getElem_replicate]

private theorem spArgs_ty_zero {R B : Nat} :
    getElem (spArgs R B) 0 (by simp [spArgs]) = .word := rfl

private theorem cfEnv_get_word_eq {Γ : List CFBaseTy} (ρ : CFEnv Γ) (idx : Fin Γ.length)
    (hty : Γ[idx] = .word) (v : Word) (hv : HEq (ρ.get idx) v) :
    cast (congrArg CFBaseTy.denote hty) (ρ.get idx) = v := by
  exact eq_of_heq ((cast_heq (congrArg CFBaseTy.denote hty) (ρ.get idx)).trans hv)

private theorem mkSPEnv_get_zero {R B : Nat} (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) :
    (mkSPEnv w ws bs).get ⟨0, by simp [spArgs]⟩ = w := rfl

private theorem cfEnv_get_cons_one_add {τ : CFBaseTy} {Γ : List CFBaseTy}
    (x : τ.denote) (tl : CFEnv Γ) (j : Nat) (h1 : 1 + j < (τ :: Γ).length)
    (h2 : j < Γ.length) :
    HEq ((CFEnv.cons x tl).get ⟨1 + j, h1⟩) (tl.get ⟨j, h2⟩) := by
  have heq : 1 + j = j + 1 := Nat.add_comm 1 j
  have hfin : (⟨1 + j, h1⟩ : Fin (τ :: Γ).length) =
      ⟨j + 1, Nat.succ_lt_succ h2⟩ := Fin.ext heq
  have hg : ∀ (a b : Fin (τ :: Γ).length), a = b →
      HEq ((CFEnv.cons x tl).get a) ((CFEnv.cons x tl).get b) := by
    intro a b hab; subst hab; rfl
  exact (hg _ _ hfin).trans HEq.rfl

private theorem mkSPEnv_get_word {R B : Nat} (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool)
    (r : Fin R) :
    cast (congrArg CFBaseTy.denote (spArgs_ty_word (R := R) (B := B) r))
      ((mkSPEnv w ws bs).get
        ⟨1 + r.1, by have := r.isLt; simp [spArgs, List.length_append]; omega⟩) =
      ws r := by
  have h1 := mkSPWordEnv_get_word ws bs R le_rfl r.1 r.isLt
    (by have := r.isLt; simp only [List.length_append, List.length_replicate]; omega)
  have h2 := cfEnv_get_cons_one_add (τ := .word) w (mkSPWordEnv ws bs R le_rfl) r.1
    (by have := r.isLt; simp only [List.length_cons, List.length_append,
      List.length_replicate]; omega)
    (by have := r.isLt; simp only [List.length_append, List.length_replicate]; omega)
  have hidx : (⟨R - R + r.1, by omega⟩ : Fin R) = r := Fin.ext (by dsimp; omega)
  exact cfEnv_get_word_eq (mkSPEnv w ws bs)
    ⟨1 + r.1, by have := r.isLt; simp [spArgs, List.length_append]; omega⟩
    (spArgs_ty_word (R := R) (B := B) r) (ws r)
    (h2.trans (h1.trans (by rw [hidx])))

private theorem toBoolVal_eq_of_heq {τ₁ τ₂ : CFBaseTy} (h₁ : τ₁ = .bool) (h₂ : τ₂ = .bool)
    {x₁ : τ₁.denote} {x₂ : τ₂.denote} (hx : HEq x₁ x₂) :
    toBoolVal x₁ = toBoolVal x₂ := by
  subst h₁; subst h₂; cases hx; rfl

private theorem mkSPEnv_get_bool {R B : Nat} (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool)
    (k : Fin B) :
    toBoolVal ((mkSPEnv w ws bs).get
      ⟨1 + R + k.1, by have := k.isLt; simp [spArgs, List.length_append]; omega⟩) = bs k := by
  apply toBoolVal_eq_of_heq (spArgs_ty_bool (R := R) (B := B) k) rfl
  have h1 := mkSPWordEnv_get_bool ws bs R le_rfl k.1 k.isLt
    (by have := k.isLt; simp only [List.length_append, List.length_replicate]; omega)
  have h2 := cfEnv_get_cons_one_add (τ := .word) w (mkSPWordEnv ws bs R le_rfl) (R + k.1)
    (by have := k.isLt; simp only [List.length_cons, List.length_append,
      List.length_replicate]; omega)
    (by have := k.isLt; simp only [List.length_append, List.length_replicate]; omega)
  have hfin : (⟨1 + R + k.1, by have := k.isLt; simp [spArgs, List.length_append]; omega⟩ :
      Fin (spArgs R B).length) =
      ⟨1 + (R + k.1), by have := k.isLt; simp [spArgs, List.length_append]; omega⟩ :=
    Fin.ext (Nat.add_assoc 1 R k.1)
  have hg : ∀ (a b : Fin (spArgs R B).length), a = b →
      HEq ((mkSPEnv w ws bs).get a) ((mkSPEnv w ws bs).get b) := by
    intro a b hab; subst hab; rfl
  exact (hg _ _ hfin).trans (h2.trans h1)

private def spVar0 {sig : CFSig} {R B : Nat} : CFExpr sig (spArgs R B) .word :=
  .var ⟨0, by simp [spArgs]⟩

private def spVarW {sig : CFSig} {R B : Nat} (r : Fin R) : CFExpr sig (spArgs R B) .word :=
  cast (congrArg (CFExpr sig (spArgs R B)) (spArgs_ty_word r))
    (.var ⟨1 + r.1, by have := r.isLt; simp [spArgs, List.length_append]; omega⟩)

private def spVarB {sig : CFSig} {R B : Nat} (k : Fin B) : CFExpr sig (spArgs R B) .bool :=
  cast (congrArg (CFExpr sig (spArgs R B)) (spArgs_ty_bool k))
    (.var ⟨1 + R + k.1, by have := k.isLt; simp [spArgs, List.length_append]; omega⟩)

private theorem spVar0_callFree {sig : CFSig} {R B : Nat} :
    IsCallFreeCFExpr (sig := sig) (spVar0 (R := R) (B := B)) = true := by
  dsimp only [spVar0]
  simp only [IsCallFreeCFExpr]

private theorem evalCallFree_spVar0 {sig : CFSig} {R B : Nat}
    (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) :
    evalCallFreeCFExpr (sig := sig) (spVar0 (R := R) (B := B)) (mkSPEnv w ws bs) = w := by
  dsimp only [spVar0, mkSPEnv]
  simp only [evalCallFreeCFExpr]
  rfl

private theorem evalCallFree_spVarW {sig : CFSig} {R B : Nat}
    (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) (r : Fin R) :
    evalCallFreeCFExpr (sig := sig) (spVarW (R := R) (B := B) r) (mkSPEnv w ws bs) = ws r := by
  have hcast : ∀ {τ : CFBaseTy} (h : τ = .word) (e : CFExpr sig (spArgs R B) τ),
      evalCallFreeCFExpr (cast (congrArg (CFExpr sig (spArgs R B)) h) e) (mkSPEnv w ws bs) =
        cast (congrArg CFBaseTy.denote h) (evalCallFreeCFExpr e (mkSPEnv w ws bs)) := by
    intro τ h e; subst h; rfl
  rw [spVarW, hcast (spArgs_ty_word (R := R) (B := B) r), evalCallFreeCFExpr]
  exact mkSPEnv_get_word w ws bs r

private theorem evalCallFree_spVarB {sig : CFSig} {R B : Nat}
    (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) (k : Fin B) :
    evalCallFreeCFExpr (sig := sig) (spVarB (R := R) (B := B) k) (mkSPEnv w ws bs) = bs k := by
  have hcast : ∀ {τ : CFBaseTy} (h : τ = .bool) (e : CFExpr sig (spArgs R B) τ),
      evalCallFreeCFExpr (cast (congrArg (CFExpr sig (spArgs R B)) h) e) (mkSPEnv w ws bs) =
        toBoolVal (evalCallFreeCFExpr e (mkSPEnv w ws bs)) := by
    intro τ h e; subst h; rfl
  rw [spVarB, hcast (spArgs_ty_bool (R := R) (B := B) k), evalCallFreeCFExpr]
  exact mkSPEnv_get_bool w ws bs k

private theorem spVarW_callFree {sig : CFSig} {R B : Nat} (r : Fin R) :
    IsCallFreeCFExpr (sig := sig) (spVarW (R := R) (B := B) r) = true := by
  have hcast : ∀ {τ : CFBaseTy} (h : τ = .word) (e : CFExpr sig (spArgs R B) τ),
      IsCallFreeCFExpr (cast (congrArg (CFExpr sig (spArgs R B)) h) e) = IsCallFreeCFExpr e := by
    intro τ h e; subst h; rfl
  rw [spVarW, hcast (spArgs_ty_word (R := R) (B := B) r)]; simp [IsCallFreeCFExpr]

private theorem spVarB_callFree {sig : CFSig} {R B : Nat} (k : Fin B) :
    IsCallFreeCFExpr (sig := sig) (spVarB (R := R) (B := B) k) = true := by
  have hcast : ∀ {τ : CFBaseTy} (h : τ = .bool) (e : CFExpr sig (spArgs R B) τ),
      IsCallFreeCFExpr (cast (congrArg (CFExpr sig (spArgs R B)) h) e) = IsCallFreeCFExpr e := by
    intro τ h e; subst h; rfl
  rw [spVarB, hcast (spArgs_ty_bool (R := R) (B := B) k)]; simp [IsCallFreeCFExpr]

private def compileSPWVal {sig : CFSig} {R B : Nat} : SPWVal R → CFExpr sig (spArgs R B) .word
  | .wFull => spVar0
  | .wNil => .nil
  | .wVar r => spVarW r
  | .wTl r => .tl (spVarW r)

private def compileSPBVal {sig : CFSig} {R B : Nat} : SPBVal R B → CFExpr sig (spArgs R B) .bool
  | .bLit v => .boolLit v
  | .bVar k => spVarB k
  | .bIsNil r => .isNil (spVarW r)
  | .bHd r => .hd (spVarW r)

private theorem compileSPWVal_correct {sig : CFSig} {R B : Nat}
    (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) (v : SPWVal R) :
    IsCallFreeCFExpr (sig := sig) (compileSPWVal (R := R) (B := B) v) = true ∧
      evalCallFreeCFExpr (sig := sig) (compileSPWVal (R := R) (B := B) v) (mkSPEnv w ws bs) =
        evalSPWVal w ws v := by
  cases v with
  | wFull =>
      exact ⟨spVar0_callFree, evalCallFree_spVar0 w ws bs⟩
  | wNil => simp [compileSPWVal, evalSPWVal, IsCallFreeCFExpr, evalCallFreeCFExpr]
  | wVar r =>
      simp [compileSPWVal, evalSPWVal, spVarW_callFree, evalCallFree_spVarW]
  | wTl r =>
      simp [compileSPWVal, evalSPWVal, IsCallFreeCFExpr, spVarW_callFree, evalCallFreeCFExpr,
        evalCallFree_spVarW]

private theorem compileSPBVal_correct {sig : CFSig} {R B : Nat}
    (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) (v : SPBVal R B) :
    IsCallFreeCFExpr (sig := sig) (compileSPBVal v) = true ∧
      evalCallFreeCFExpr (sig := sig) (compileSPBVal v) (mkSPEnv w ws bs) =
        evalSPBVal ws bs v := by
  cases v with
  | bLit b => simp [compileSPBVal, evalSPBVal, IsCallFreeCFExpr, evalCallFreeCFExpr]
  | bVar k =>
      simp [compileSPBVal, evalSPBVal, spVarB_callFree, evalCallFree_spVarB]
  | bIsNil r =>
      simp [compileSPBVal, evalSPBVal, IsCallFreeCFExpr, spVarW_callFree, evalCallFreeCFExpr,
        evalCallFree_spVarW]
  | bHd r =>
      simp [compileSPBVal, evalSPBVal, IsCallFreeCFExpr, spVarW_callFree, evalCallFreeCFExpr,
        evalCallFree_spVarW]

private def compileSPBoolArgs {sig : CFSig} {R B : Nat} (nextB : Fin B → SPBVal R B) :
    (k : Nat) → k ≤ B → CFArgs sig (spArgs R B) (List.replicate k CFBaseTy.bool)
  | 0, _ => .nil
  | k + 1, hk =>
      .cons (compileSPBVal (nextB ⟨B - (k + 1), by omega⟩))
        (compileSPBoolArgs nextB k (by omega))

private def compileSPWordArgs {sig : CFSig} {R B : Nat} (nextW : Fin R → SPWVal R)
    (nextB : Fin B → SPBVal R B) :
    (k : Nat) → k ≤ R →
      CFArgs sig (spArgs R B) (List.replicate k CFBaseTy.word ++ List.replicate B CFBaseTy.bool)
  | 0, _ => compileSPBoolArgs nextB B le_rfl
  | k + 1, hk =>
      .cons (compileSPWVal (nextW ⟨R - (k + 1), by omega⟩))
        (compileSPWordArgs nextW nextB k (by omega))

private def compileSPCallArgs {sig : CFSig} {R B : Nat} (nextW : Fin R → SPWVal R)
    (nextB : Fin B → SPBVal R B) : CFArgs sig (spArgs R B) (spArgs R B) :=
  .cons spVar0 (compileSPWordArgs nextW nextB R le_rfl)

private theorem compileSPBoolArgs_correct {sig : CFSig} {R B : Nat} (w : Word)
    (ws : Fin R → Word) (bs : Fin B → Bool) (nextB : Fin B → SPBVal R B) :
    ∀ (k : Nat) (hk : k ≤ B),
      IsCallFreeCFArgs (sig := sig) (compileSPBoolArgs nextB k hk) = true ∧
        evalCallFreeCFArgs (sig := sig) (compileSPBoolArgs nextB k hk) (mkSPEnv w ws bs) =
          mkSPBoolEnv (fun j => evalSPBVal ws bs (nextB j)) k hk
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
      have ih := compileSPBoolArgs_correct (sig := sig) w ws bs nextB k (by omega)
      have hb := compileSPBVal_correct (sig := sig) w ws bs (nextB ⟨B - (k + 1), by omega⟩)
      refine ⟨?_, ?_⟩
      · simp only [compileSPBoolArgs, IsCallFreeCFArgs, hb.1, ih.1, Bool.and_self]
      · simp only [compileSPBoolArgs, evalCallFreeCFArgs, mkSPBoolEnv, hb.2, ih.2]

private theorem compileSPWordArgs_correct {sig : CFSig} {R B : Nat} (w : Word)
    (ws : Fin R → Word) (bs : Fin B → Bool) (nextW : Fin R → SPWVal R)
    (nextB : Fin B → SPBVal R B) :
    ∀ (k : Nat) (hk : k ≤ R),
      IsCallFreeCFArgs (sig := sig) (compileSPWordArgs nextW nextB k hk) = true ∧
        evalCallFreeCFArgs (sig := sig) (compileSPWordArgs nextW nextB k hk) (mkSPEnv w ws bs) =
          mkSPWordEnv (fun r => evalSPWVal w ws (nextW r))
            (fun j => evalSPBVal ws bs (nextB j)) k hk
  | 0, _ => compileSPBoolArgs_correct (sig := sig) w ws bs nextB B le_rfl
  | k + 1, hk => by
      have ih := compileSPWordArgs_correct (sig := sig) w ws bs nextW nextB k (by omega)
      have hw := compileSPWVal_correct (sig := sig) w ws bs (nextW ⟨R - (k + 1), by omega⟩)
      refine ⟨?_, ?_⟩
      · simp only [compileSPWordArgs, IsCallFreeCFArgs, hw.1, ih.1, Bool.and_self]
      · simp only [compileSPWordArgs, evalCallFreeCFArgs, mkSPWordEnv, hw.2, ih.2]

private theorem compileSPCallArgs_correct {sig : CFSig} {R B : Nat} (w : Word)
    (ws : Fin R → Word) (bs : Fin B → Bool) (nextW : Fin R → SPWVal R)
    (nextB : Fin B → SPBVal R B) :
    IsCallFreeCFArgs (sig := sig) (compileSPCallArgs nextW nextB) = true ∧
      evalCallFreeCFArgs (sig := sig) (compileSPCallArgs nextW nextB) (mkSPEnv w ws bs) =
        mkSPEnv w (fun r => evalSPWVal w ws (nextW r)) (fun j => evalSPBVal ws bs (nextB j)) := by
  have hrest := compileSPWordArgs_correct (sig := sig) w ws bs nextW nextB R le_rfl
  refine ⟨?_, ?_⟩
  · dsimp only [compileSPCallArgs]
    simp only [IsCallFreeCFArgs, spVar0_callFree, hrest.1, Bool.and_self]
  · dsimp only [compileSPCallArgs, mkSPEnv]
    simp only [evalCallFreeCFArgs]
    congr 1
    · exact evalCallFree_spVar0 w ws bs
    · exact hrest.2

private def spExtraSig (P : SPProg) : CFSig :=
  List.replicate P.numStates (spArgs P.numW P.numB, .bool)

private theorem spSig_length (P : SPProg) :
    (([(.word)], .bool) :: spExtraSig P).length = 1 + P.numStates := by
  simp [spExtraSig, Nat.add_comm]

private theorem spSig_entry (P : SPProg) (fn : Fin P.numStates) :
    getElem (([(.word)], .bool) :: spExtraSig P) (1 + fn.1) (by
      have := fn.isLt; rw [spSig_length]; omega) = (spArgs P.numW P.numB, .bool) := by
  have h1 : 1 + fn.1 = fn.1 + 1 := Nat.add_comm 1 fn.1
  simp only [h1, List.getElem_cons_succ, spExtraSig, List.getElem_replicate]

private def compileSPNode (P : SPProg) :
    SPNode P.numW P.numB P.numStates →
      CFExpr (([(.word)], .bool) :: spExtraSig P) (spArgs P.numW P.numB) .bool
  | .halt out => .boolLit out
  | .jump nextW nextB nextFn =>
      let idx : Fin (([(.word)], .bool) :: spExtraSig P).length :=
        ⟨1 + nextFn.1, by have := nextFn.isLt; rw [spSig_length]; omega⟩
      let hsig : (getElem (([(.word)], .bool) :: spExtraSig P) idx.1 idx.isLt).1 =
          spArgs P.numW P.numB := by
        simpa [idx] using congrArg Prod.fst (spSig_entry P nextFn)
      let hret : (getElem (([(.word)], .bool) :: spExtraSig P) idx.1 idx.isLt).2 = .bool := by
        simpa [idx] using congrArg Prod.snd (spSig_entry P nextFn)
      cast (congrArg (CFExpr (([(.word)], .bool) :: spExtraSig P) (spArgs P.numW P.numB)) hret)
        (.call idx (cast (congrArg (CFArgs (([(.word)], .bool) :: spExtraSig P) (spArgs P.numW P.numB)) hsig.symm)
          (compileSPCallArgs nextW nextB)))
  | .ifNil r onT onF => .ite (.isNil (spVarW r)) (compileSPNode P onT) (compileSPNode P onF)
  | .ifHd r onT onF => .ite (.hd (spVarW r)) (compileSPNode P onT) (compileSPNode P onF)
  | .ifBool b onT onF => .ite (spVarB b) (compileSPNode P onT) (compileSPNode P onF)

private theorem compileSPNode_tailRec (P : SPProg) (nd : SPNode P.numW P.numB P.numStates) :
    IsTailRecCFExpr (compileSPNode P nd) = true := by
  induction nd with
  | halt _ => simp only [compileSPNode, IsTailRecCFExpr]
  | jump nextW nextB nextFn =>
      dsimp only [compileSPNode]
      have hcast_tr : ∀ {τ₁ τ₂ : CFBaseTy} (h : τ₁ = τ₂)
          (e : CFExpr (([(.word)], .bool) :: spExtraSig P) (spArgs P.numW P.numB) τ₁),
          IsTailRecCFExpr (cast (congrArg (CFExpr (([(.word)], .bool) :: spExtraSig P)
            (spArgs P.numW P.numB)) h) e) = IsTailRecCFExpr e := by
        intro _ _ h e; subst h; rfl
      have hcast_cf : ∀ {Δ₁ Δ₂ : List CFBaseTy} (h : Δ₁ = Δ₂)
          (a : CFArgs (([(.word)], .bool) :: spExtraSig P) (spArgs P.numW P.numB) Δ₁),
          IsCallFreeCFArgs (cast (congrArg (CFArgs (([(.word)], .bool) :: spExtraSig P)
            (spArgs P.numW P.numB)) h) a) = IsCallFreeCFArgs a := by
        intro _ _ h a; subst h; rfl
      have hsig : (getElem (([(.word)], .bool) :: spExtraSig P) (1 + nextFn.1)
          (by have := nextFn.isLt; rw [spSig_length]; omega)).1 = spArgs P.numW P.numB :=
        congrArg Prod.fst (spSig_entry P nextFn)
      have hret : (getElem (([(.word)], .bool) :: spExtraSig P) (1 + nextFn.1)
          (by have := nextFn.isLt; rw [spSig_length]; omega)).2 = .bool :=
        congrArg Prod.snd (spSig_entry P nextFn)
      rw [hcast_tr hret]
      simp only [IsTailRecCFExpr]
      rw [hcast_cf hsig.symm]
      exact (compileSPCallArgs_correct (sig := ([(.word)], .bool) :: spExtraSig P)
        [] (fun _ => []) (fun _ => false) nextW nextB).1
  | ifNil r _ _ ihT ihF =>
      simp [compileSPNode, IsTailRecCFExpr, IsCallFreeCFExpr, spVarW_callFree, ihT, ihF]
  | ifHd r _ _ ihT ihF =>
      simp [compileSPNode, IsTailRecCFExpr, IsCallFreeCFExpr, spVarW_callFree, ihT, ihF]
  | ifBool b _ _ ihT ihF =>
      simp [compileSPNode, IsTailRecCFExpr, spVarB_callFree, ihT, ihF]

private def compileSPInitB (P : SPProg) :
    (k : Nat) →
      CFArgs (([(.word)], .bool) :: spExtraSig P) [.word] (List.replicate k CFBaseTy.bool)
  | 0 => .nil
  | k + 1 => .cons (.boolLit false) (compileSPInitB P k)

private def compileSPInitW (P : SPProg) :
    (k : Nat) →
      CFArgs (([(.word)], .bool) :: spExtraSig P) [.word]
        (List.replicate k CFBaseTy.word ++ List.replicate P.numB CFBaseTy.bool)
  | 0 => compileSPInitB P P.numB
  | k + 1 => .cons (.var ⟨0, by simp⟩) (compileSPInitW P k)

private def compileSPInitArgs (P : SPProg) :
    CFArgs (([(.word)], .bool) :: spExtraSig P) [.word] (spArgs P.numW P.numB) :=
  .cons (.var ⟨0, by simp⟩) (compileSPInitW P P.numW)

private theorem compileSPInitB_correct (P : SPProg) (w : Word) :
    ∀ (k : Nat) (hk : k ≤ P.numB),
      IsCallFreeCFArgs (compileSPInitB P k) = true ∧
        evalCallFreeCFArgs (compileSPInitB P k) (.cons w .nil) =
          mkSPBoolEnv (fun _ => false) k hk
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
      have ih := compileSPInitB_correct P w k (by omega)
      refine ⟨?_, ?_⟩
      · simp only [compileSPInitB, IsCallFreeCFArgs, IsCallFreeCFExpr, ih.1, Bool.and_self]
      · simp only [compileSPInitB, evalCallFreeCFArgs, evalCallFreeCFExpr, mkSPBoolEnv, ih.2]

private theorem isTailRec_of_callFree {sig : CFSig} :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ),
      IsCallFreeCFExpr e = true → IsTailRecCFExpr e = true
  | _, _, .nil, _ => by simp only [IsTailRecCFExpr]
  | _, _, .boolLit _, _ => by simp only [IsTailRecCFExpr]
  | _, _, .var _, _ => by simp only [IsTailRecCFExpr]
  | _, _, .hd _, h => by simp only [IsCallFreeCFExpr, IsTailRecCFExpr] at h ⊢; exact h
  | _, _, .tl _, h => by simp only [IsCallFreeCFExpr, IsTailRecCFExpr] at h ⊢; exact h
  | _, _, .isNil _, h => by simp only [IsCallFreeCFExpr, IsTailRecCFExpr] at h ⊢; exact h
  | _, _, .ite c t f, h => by
      simp only [IsCallFreeCFExpr, IsTailRecCFExpr, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, isTailRec_of_callFree t h.1.2⟩, isTailRec_of_callFree f h.2⟩
  | _, _, .call _ _, h => by simp [IsCallFreeCFExpr] at h

private theorem stepTailCFExpr_of_callFree {sig : CFSig} :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ),
      IsCallFreeCFExpr e = true → stepTailCFExpr e ρ = .inl (evalCallFreeCFExpr e ρ)
  | _, _, .nil, _, _ => by simp [stepTailCFExpr, evalCallFreeCFExpr]
  | _, _, .boolLit _, _, _ => by simp [stepTailCFExpr, evalCallFreeCFExpr]
  | _, _, .var _, _, _ => by simp [stepTailCFExpr, evalCallFreeCFExpr]
  | _, _, .hd _, _, _ => by simp [stepTailCFExpr, evalCallFreeCFExpr]
  | _, _, .tl _, _, _ => by simp [stepTailCFExpr, evalCallFreeCFExpr]
  | _, _, .isNil _, _, _ => by simp [stepTailCFExpr, evalCallFreeCFExpr]
  | _, _, .ite c t f, ρ, h => by
      simp only [IsCallFreeCFExpr, Bool.and_eq_true] at h
      simp only [stepTailCFExpr, evalCallFreeCFExpr]
      split_ifs
      · exact stepTailCFExpr_of_callFree t ρ h.1.2
      · exact stepTailCFExpr_of_callFree f ρ h.2
  | _, _, .call _ _, _, h => by simp [IsCallFreeCFExpr] at h

private theorem cfEnv_get_cons_zero {τ : CFBaseTy} {Γ : List CFBaseTy}
    (v : τ.denote) (tl : CFEnv Γ) (h : 0 < (τ :: Γ).length) :
    (CFEnv.cons v tl).get ⟨0, h⟩ = v := rfl

private theorem wordVar0_callFree {sig : CFSig} {h : 0 < ([CFBaseTy.word] : List CFBaseTy).length} :
    IsCallFreeCFExpr (sig := sig) (.var ⟨0, h⟩ : CFExpr sig [.word] .word) = true := by
  simp only [IsCallFreeCFExpr]

private theorem evalCallFree_wordVar0 {sig : CFSig}
    {h : 0 < ([CFBaseTy.word] : List CFBaseTy).length} (w : Word) :
    evalCallFreeCFExpr (sig := sig) (.var ⟨0, h⟩ : CFExpr sig [.word] .word)
      (.cons w .nil) = w := by
  simp only [evalCallFreeCFExpr]
  exact cfEnv_get_cons_zero w .nil h

private theorem compileSPInitW_correct (P : SPProg) (w : Word) :
    ∀ (k : Nat) (hk : k ≤ P.numW),
      IsCallFreeCFArgs (compileSPInitW P k) = true ∧
        evalCallFreeCFArgs (compileSPInitW P k) (.cons w .nil) =
          mkSPWordEnv (fun _ => w) (fun _ => false) k hk
  | 0, _ => compileSPInitB_correct P w P.numB le_rfl
  | k + 1, hk => by
      have ih := compileSPInitW_correct P w k (by omega)
      refine ⟨?_, ?_⟩
      · simp only [compileSPInitW, IsCallFreeCFArgs, wordVar0_callFree, ih.1, Bool.and_self]
      · simp only [compileSPInitW, evalCallFreeCFArgs, mkSPWordEnv, ih.2]
        congr 1
        exact evalCallFree_wordVar0 w

private theorem compileSPInitArgs_correct (P : SPProg) (w : Word) :
    IsCallFreeCFArgs (compileSPInitArgs P) = true ∧
      evalCallFreeCFArgs (compileSPInitArgs P) (.cons w .nil) =
        mkSPEnv w (fun _ => w) (fun _ => false) := by
  have hW := compileSPInitW_correct P w P.numW le_rfl
  refine ⟨?_, ?_⟩
  · simp only [compileSPInitArgs, IsCallFreeCFArgs, wordVar0_callFree, hW.1, Bool.and_self]
  · simp only [compileSPInitArgs, evalCallFreeCFArgs, mkSPEnv, hW.2]
    congr 1
    exact evalCallFree_wordVar0 w

private def spEntryBody (P : SPProg) (L : Word → Bool) :
    CFExpr (([(.word)], .bool) :: spExtraSig P) [.word] .bool :=
  let wVar : CFExpr (([(.word)], .bool) :: spExtraSig P) [.word] .word := .var ⟨0, by simp⟩
  let isShort : CFExpr (([(.word)], .bool) :: spExtraSig P) [.word] .bool :=
    .isNil (.tl (.tl (.tl wVar)))
  let h1lt : 1 < (([(.word)], .bool) :: spExtraSig P).length := by
    rw [spSig_length]; have := P.numStates_pos; omega
  let idx0 : Fin (([(.word)], .bool) :: spExtraSig P).length := ⟨1, h1lt⟩
  let hsig : (getElem (([(.word)], .bool) :: spExtraSig P) 1 h1lt).1 = spArgs P.numW P.numB := by
    simpa using congrArg Prod.fst (spSig_entry P ⟨0, P.numStates_pos⟩)
  let hret : (getElem (([(.word)], .bool) :: spExtraSig P) 1 h1lt).2 = .bool := by
    simpa using congrArg Prod.snd (spSig_entry P ⟨0, P.numStates_pos⟩)
  let call0 : CFExpr (([(.word)], .bool) :: spExtraSig P) [.word] .bool :=
    cast (congrArg (CFExpr _ [.word]) hret)
      (.call idx0 (cast (congrArg (CFArgs _ [.word]) hsig.symm) (compileSPInitArgs P)))
  .ite isShort (smallWordEval L wVar) call0

private def spProgToCFProg (P : SPProg) (L : Word → Bool) : CFProg where
  extraSig := spExtraSig P
  entryBody := spEntryBody P L
  helperBodies := fun j =>
    let hjlt : j.1 < P.numStates := by
      have h := j.isLt
      simp only [spExtraSig, List.length_replicate] at h
      exact h
    let fn : Fin P.numStates := ⟨j.1, hjlt⟩
    have hp : (spArgs P.numW P.numB, CFBaseTy.bool) = getElem (spExtraSig P) j.1 j.isLt := by
      simp [spExtraSig, List.getElem_replicate]
    cast (congrArg (fun p : List CFBaseTy × CFBaseTy =>
        CFExpr (([(.word)], .bool) :: spExtraSig P) p.1 p.2) hp)
      (compileSPNode P (P.nodes fn))

private theorem spEntryBody_tailRec (P : SPProg) (L : Word → Bool) :
    IsTailRecCFExpr (spEntryBody P L) = true := by
  dsimp only [spEntryBody]
  simp only [IsTailRecCFExpr, Bool.and_eq_true]
  have h1lt : 1 < (([(.word)], .bool) :: spExtraSig P).length := by
    rw [spSig_length]; have := P.numStates_pos; omega
  have hsig : (getElem (([(.word)], .bool) :: spExtraSig P) 1 h1lt).1 = spArgs P.numW P.numB := by
    simpa using congrArg Prod.fst (spSig_entry P ⟨0, P.numStates_pos⟩)
  have hret : (getElem (([(.word)], .bool) :: spExtraSig P) 1 h1lt).2 = .bool := by
    simpa using congrArg Prod.snd (spSig_entry P ⟨0, P.numStates_pos⟩)
  refine ⟨⟨by simp [IsCallFreeCFExpr], ?_⟩, ?_⟩
  · exact isTailRec_of_callFree _ (smallWordEval_callFree L _ wordVar0_callFree)
  · have hcast_tr : ∀ {τ₁ τ₂ : CFBaseTy} (h : τ₁ = τ₂)
        (e : CFExpr (([(.word)], .bool) :: spExtraSig P) [.word] τ₁),
        IsTailRecCFExpr (cast (congrArg (CFExpr (([(.word)], .bool) :: spExtraSig P) [.word]) h) e) =
          IsTailRecCFExpr e := by
      intro _ _ h e; subst h; rfl
    have hcast_cf : ∀ {Δ₁ Δ₂ : List CFBaseTy} (h : Δ₁ = Δ₂)
        (a : CFArgs (([(.word)], .bool) :: spExtraSig P) [.word] Δ₁),
        IsCallFreeCFArgs (cast (congrArg (CFArgs (([(.word)], .bool) :: spExtraSig P) [.word]) h) a) =
          IsCallFreeCFArgs a := by
      intro _ _ h a; subst h; rfl
    rw [hcast_tr hret]
    simp only [IsTailRecCFExpr]
    rw [hcast_cf hsig.symm]
    exact (compileSPInitArgs_correct P []).1

private theorem isTailRec_cast_pair {sig : CFSig} {Γ₁ Γ₂ : List CFBaseTy} {τ₁ τ₂ : CFBaseTy}
    (hp : (Γ₁, τ₁) = (Γ₂, τ₂)) (e : CFExpr sig Γ₁ τ₁) :
    IsTailRecCFExpr (cast (congrArg (fun p : List CFBaseTy × CFBaseTy => CFExpr sig p.1 p.2) hp) e) =
      IsTailRecCFExpr e := by
  cases hp; rfl

private def spProgToTailCF_helper (P : SPProg) (L : Word → Bool) :
    TailCFProg where
  prog := spProgToCFProg P L
  tailOk := by
    simp only [CFProg.isTailRec, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_true_left, decide_eq_true_eq]
    refine ⟨spEntryBody_tailRec P L, fun j => ?_⟩
    have hsig_j : (spProgToCFProg P L).extraSig[j].2 = .bool := by
      dsimp only [spProgToCFProg, spExtraSig]
      exact congrArg Prod.snd (List.getElem_replicate (n := P.numStates)
        (a := (spArgs P.numW P.numB, CFBaseTy.bool)) (i := j.1) (h := j.isLt))
    refine ⟨hsig_j, ?_⟩
    dsimp only [spProgToCFProg]
    have hjlt : j.1 < P.numStates := by
      simpa [spProgToCFProg, spExtraSig] using j.isLt
    have hp : (spArgs P.numW P.numB, CFBaseTy.bool) = getElem (spExtraSig P) j.1 j.isLt := by
      dsimp only [spExtraSig]
      exact (List.getElem_replicate (n := P.numStates)
        (a := (spArgs P.numW P.numB, CFBaseTy.bool)) (i := j.1) (h := j.isLt)).symm
    rw [isTailRec_cast_pair hp]
    exact compileSPNode_tailRec P (P.nodes ⟨j.1, hjlt⟩)

private theorem compileSPNode_step (P : SPProg) (w : Word)
    (ws : Fin P.numW → Word) (bs : Fin P.numB → Bool) (nd : SPNode P.numW P.numB P.numStates) :
    let sig0 : CFSig := ([(.word)], .bool) :: spExtraSig P
    match evalSPNode w ws bs nd with
    | .inl out =>
        stepTailCFExpr (sig := sig0) (compileSPNode P nd) (mkSPEnv w ws bs) = .inl out
    | .inr (ws', bs', fn') =>
        ∃ (f' : Fin sig0.length) (ρ' : CFEnv sig0[f'].1),
          f'.1 = 1 + fn'.1 ∧
          HEq ρ' (mkSPEnv w ws' bs') ∧
          stepTailCFExpr (sig := sig0) (compileSPNode P nd) (mkSPEnv w ws bs) =
            .inr ⟨f', ρ'⟩ := by
  intro sig0
  induction nd with
  | halt out => simp only [evalSPNode, compileSPNode, stepTailCFExpr]
  | jump nextW nextB nextFn =>
      dsimp only [evalSPNode, compileSPNode]
      have hlt : 1 + nextFn.1 < sig0.length := by
        have := nextFn.isLt
        simp only [sig0, spSig_length]
        omega
      let idx : Fin sig0.length := ⟨1 + nextFn.1, hlt⟩
      let hsig : (getElem sig0 idx.1 idx.isLt).1 = spArgs P.numW P.numB := by
        simpa [idx, sig0] using congrArg Prod.fst (spSig_entry P nextFn)
      let hret : (getElem sig0 idx.1 idx.isLt).2 = .bool := by
        simpa [idx, sig0] using congrArg Prod.snd (spSig_entry P nextFn)
      have hstep : stepTailCFExpr (sig := sig0)
          (cast (congrArg (CFExpr sig0 (spArgs P.numW P.numB)) hret)
            (.call idx (cast (congrArg (CFArgs sig0 (spArgs P.numW P.numB)) hsig.symm)
              (compileSPCallArgs nextW nextB)))) (mkSPEnv w ws bs) =
          .inr ⟨idx, evalCallFreeCFArgs (cast (congrArg (CFArgs sig0 (spArgs P.numW P.numB)) hsig.symm)
            (compileSPCallArgs nextW nextB)) (mkSPEnv w ws bs)⟩ := by
        have hg : ∀ {τ₁ τ₂ : CFBaseTy} (h : τ₁ = τ₂)
            (e : CFExpr sig0 (spArgs P.numW P.numB) τ₁),
            stepTailCFExpr (cast (congrArg (CFExpr sig0 (spArgs P.numW P.numB)) h) e) (mkSPEnv w ws bs) =
              match stepTailCFExpr e (mkSPEnv w ws bs) with
              | .inl v => .inl (cast (congrArg CFBaseTy.denote h) v)
              | .inr st => .inr st := by
          intro _ _ h e; subst h
          cases hs : stepTailCFExpr e (mkSPEnv w ws bs) with
          | inl v => simpa [cast_eq] using hs
          | inr st => simpa [cast_eq] using hs
        rw [hg hret]
        simp only [stepTailCFExpr]
      refine ⟨idx, _, rfl, ?_, hstep⟩
      have hargs := (compileSPCallArgs_correct (sig := sig0) w ws bs nextW nextB).2
      have hc : ∀ {Δ₁ Δ₂ : List CFBaseTy} (h : Δ₁ = Δ₂)
          (a : CFArgs sig0 (spArgs P.numW P.numB) Δ₁),
          HEq (evalCallFreeCFArgs (cast (congrArg (CFArgs sig0 (spArgs P.numW P.numB)) h) a) (mkSPEnv w ws bs))
            (evalCallFreeCFArgs a (mkSPEnv w ws bs)) := by
        intro _ _ h a; subst h; rfl
      exact (hc hsig.symm _).trans (heq_of_eq hargs)
  | ifNil r onT onF ihT ihF =>
      dsimp only [evalSPNode, compileSPNode]
      simp only [stepTailCFExpr, evalCallFreeCFExpr, evalCallFree_spVarW]
      cases (ws r).isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact ihF; exact ihT]
  | ifHd r onT onF ihT ihF =>
      dsimp only [evalSPNode, compileSPNode]
      simp only [stepTailCFExpr, evalCallFreeCFExpr, evalCallFree_spVarW]
      cases (ws r).headD false <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        [exact ihF; exact ihT]
  | ifBool b onT onF ihT ihF =>
      dsimp only [evalSPNode, compileSPNode]
      simp only [stepTailCFExpr, evalCallFree_spVarB]
      cases bs b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact ihF; exact ihT]

private theorem heq_cast_cfExpr {sig : CFSig} {Γ₁ Γ₂ : List CFBaseTy} {τ₁ τ₂ : CFBaseTy}
    (hp : (Γ₁, τ₁) = (Γ₂, τ₂)) (e : CFExpr sig Γ₁ τ₁) :
    HEq (cast (congrArg (fun p : List CFBaseTy × CFBaseTy => CFExpr sig p.1 p.2) hp) e) e := by
  cases hp; rfl

private theorem spProgToCFProg_body_succ (P : SPProg) (L : Word → Bool) (fn : Fin P.numStates)
    (hk : fn.1 + 1 < (spProgToCFProg P L).sig.length) :
    HEq ((spProgToCFProg P L).body ⟨fn.1 + 1, hk⟩) (compileSPNode P (P.nodes fn)) := by
  dsimp only [CFProg.body, spProgToCFProg]
  have hjlt : fn.1 < (spExtraSig P).length := by
    have := fn.isLt
    simp only [spExtraSig, List.length_replicate]
    exact this
  have hp : (spArgs P.numW P.numB, CFBaseTy.bool) = getElem (spExtraSig P) fn.1 hjlt := by
    simp [spExtraSig, List.getElem_replicate]
  exact heq_cast_cfExpr hp (compileSPNode P (P.nodes fn))

private theorem evalSPState_to_evalTail (P : SPProg) (L : Word → Bool) (w : Word) :
    ∀ (steps : Nat) (ws : Fin P.numW → Word) (bs : Fin P.numB → Bool) (fn : Fin P.numStates)
      {out : Bool},
      evalSPState P w steps ws bs fn = some out →
      ∀ (f : Fin (spProgToCFProg P L).sig.length) (ρ : CFEnv (spProgToCFProg P L).sig[f].1),
        f.1 = 1 + fn.1 → HEq ρ (mkSPEnv w ws bs) →
        evalTailState (spProgToTailCF_helper P L) steps ⟨f, ρ⟩ = some out
  | 0, _, _, _, _, hev, _, _, _, _ => by simp [evalSPState] at hev
  | steps + 1, ws, bs, fn, out, hev, ⟨k, hk⟩, ρ, hfk, hρ => by
      dsimp only [evalSPState] at hev
      dsimp only at hfk
      have hbody : HEq ((spProgToCFProg P L).body ⟨k, hk⟩) (compileSPNode P (P.nodes fn)) := by
        subst hfk
        have hlt : fn.1 + 1 < (spProgToCFProg P L).sig.length := by
          have := Nat.add_comm 1 fn.1; omega
        have hfin : (⟨1 + fn.1, hk⟩ : Fin (spProgToCFProg P L).sig.length) = ⟨fn.1 + 1, hlt⟩ :=
          Fin.ext (Nat.add_comm 1 fn.1)
        have hg : ∀ (a b : Fin (spProgToCFProg P L).sig.length), a = b →
            HEq ((spProgToCFProg P L).body a) ((spProgToCFProg P L).body b) := by
          intro a b hab; subst hab; rfl
        exact (hg _ _ hfin).trans (spProgToCFProg_body_succ P L fn hlt)
      have hst_eq : HEq (stepTailCFExpr ((spProgToCFProg P L).body ⟨k, hk⟩) ρ)
          (stepTailCFExpr (compileSPNode P (P.nodes fn)) (mkSPEnv w ws bs)) := by
        have hg : ∀ {Γ₁ Γ₂ : List CFBaseTy} {τ₁ τ₂ : CFBaseTy}
            (e₁ : CFExpr (spProgToCFProg P L).sig Γ₁ τ₁)
            (e₂ : CFExpr (spProgToCFProg P L).sig Γ₂ τ₂)
            (ρ₁ : CFEnv Γ₁) (ρ₂ : CFEnv Γ₂),
            Γ₁ = Γ₂ → τ₁ = τ₂ → HEq e₁ e₂ → HEq ρ₁ ρ₂ →
            HEq (stepTailCFExpr e₁ ρ₁) (stepTailCFExpr e₂ ρ₂) := by
          intro _ _ _ _ e₁ e₂ ρ₁ ρ₂ hΓ hτ he hρ'
          subst hΓ; subst hτ; cases he; cases hρ'; rfl
        have hΓeq : (spProgToCFProg P L).sig[k].1 = spArgs P.numW P.numB := by
          have h := congrArg Prod.fst (spSig_entry P fn)
          simpa [spProgToCFProg, CFProg.sig, hfk] using h
        have hτeq : (spProgToCFProg P L).sig[k].2 = .bool := by
          have h := congrArg Prod.snd (spSig_entry P fn)
          simpa [spProgToCFProg, CFProg.sig, hfk] using h
        exact hg _ _ ρ (mkSPEnv w ws bs) hΓeq hτeq hbody hρ
      have hnd := compileSPNode_step P w ws bs (P.nodes fn)
      dsimp only [evalTailState, stepTailState]
      cases hevn : evalSPNode w ws bs (P.nodes fn) with
      | inl b₀ =>
          rw [hevn] at hev hnd
          have hb0 : b₀ = out := Option.some.inj hev
          subst hb0
          have hτeq : (spProgToCFProg P L).sig[k].2 = .bool := by
            have h := congrArg Prod.snd (spSig_entry P fn)
            simpa [spProgToCFProg, CFProg.sig, hfk] using h
          have hstep_res : ∃ v, stepTailCFExpr ((spProgToCFProg P L).body ⟨k, hk⟩) ρ = .inl v ∧
              toBoolVal v = b₀ := by
            have hinl : ∀ {τ : CFBaseTy} (hτ : τ = .bool)
                {S : Type} (s₁ : τ.denote ⊕ S) (s₂ : Bool ⊕ S),
                HEq s₁ s₂ → s₂ = .inl b₀ → ∃ v, s₁ = .inl v ∧ toBoolVal v = b₀ := by
              intro τ hτ S s₁ s₂ hs hs2
              subst hτ
              cases hs
              rw [hs2]
              exact ⟨b₀, rfl, rfl⟩
            exact hinl hτeq _ _ hst_eq hnd
          rcases hstep_res with ⟨v, hv, hvb⟩
          dsimp only [spProgToTailCF_helper]
          rw [hv]
          exact congrArg some hvb
      | inr nxt =>
          rw [hevn] at hev hnd
          rcases nxt with ⟨ws', bs', fn'⟩
          rcases hnd with ⟨f', ρ', hf', hρ', hnd'⟩
          have hinr : ∀ {τ : CFBaseTy} (hτ : τ = .bool)
              {S : Type} (s₁ : τ.denote ⊕ S) (s₂ : Bool ⊕ S) (nxtS : S),
              HEq s₁ s₂ → s₂ = .inr nxtS → s₁ = .inr nxtS := by
            intro τ hτ S s₁ s₂ nxtS hs hs2
            subst hτ
            cases hs
            exact hs2
          have hτeq : (spProgToCFProg P L).sig[k].2 = .bool := by
            have h := congrArg Prod.snd (spSig_entry P fn)
            simpa [spProgToCFProg, CFProg.sig, hfk] using h
          let nxtS : (g : Fin (spProgToCFProg P L).sig.length) ×
              CFEnv (spProgToCFProg P L).sig[g].1 := ⟨f', ρ'⟩
          have hstep_res := hinr hτeq _ _ nxtS hst_eq hnd'
          dsimp only [spProgToTailCF_helper]
          rw [hstep_res]
          exact evalSPState_to_evalTail P L w steps ws' bs' fn' hev f' ρ' hf' hρ'

private theorem spProg_computes_implies_tailCF (P : SPProg) (L : Word → Bool)
    (hP : ∀ w : Word, 4 ≤ w.length →
      ∃ steps : Nat, evalSPState P w steps (fun _ => w) (fun _ => false)
        ⟨0, P.numStates_pos⟩ = some (L w)) :
    InConsFreeTailRec L := by
  let T := spProgToTailCF_helper P L
  refine ⟨T, (T.computes_iff_evalTail L).mpr (fun w => ?_)⟩
  by_cases hlen : w.length < 4
  · refine ⟨1, ?_⟩
    have hshort : (w.tail.tail.tail).isEmpty = true := by
      rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> (simp at hlen ⊢; try omega)
    have hstep_short : stepTailCFExpr (T.prog.body ⟨0, Nat.zero_lt_succ _⟩) (.cons w .nil) =
        .inl (L w) := by
      change stepTailCFExpr (spEntryBody P L) (.cons w .nil) = .inl (L w)
      dsimp only [spEntryBody]
      simp only [stepTailCFExpr]
      have hev : ∀ {h0 : 0 < ([CFBaseTy.word] : List CFBaseTy).length},
          evalCallFreeCFExpr (sig := ([(.word)], .bool) :: spExtraSig P)
            (.isNil (.tl (.tl (.tl (.var ⟨0, h0⟩))))) (.cons w .nil) = true := by
        intro h0
        simp only [evalCallFreeCFExpr, evalCallFree_wordVar0 w]
        exact hshort
      rw [hev]
      simp only [↓reduceIte, stepTailCFExpr_of_callFree _ _ (smallWordEval_callFree L _ wordVar0_callFree)]
      exact congrArg Sum.inl (smallWordEval_correct L (.var ⟨0, by simp⟩) (.cons w .nil)
        w (evalCallFree_wordVar0 w) hlen)
    dsimp only [TailCFProg.evalTail, evalTailState, stepTailState]
    rw [hstep_short]
    rfl
  · have hge : 4 ≤ w.length := Nat.le_of_not_lt hlen
    obtain ⟨steps, hsteps⟩ := hP w hge
    refine ⟨steps + 1, ?_⟩
    have hnot_short : (w.tail.tail.tail).isEmpty = false := by
      rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> (simp at hge ⊢; try omega)
    have h1lt : 1 < (([(.word)], .bool) :: spExtraSig P).length := by
      simp only [spSig_length]
      have := P.numStates_pos
      omega
    have hsig0 : (getElem (([(.word)], .bool) :: spExtraSig P) 1 h1lt).1 = spArgs P.numW P.numB :=
      congrArg Prod.fst (spSig_entry P ⟨0, P.numStates_pos⟩)
    have hret0 : (getElem (([(.word)], .bool) :: spExtraSig P) 1 h1lt).2 = .bool :=
      congrArg Prod.snd (spSig_entry P ⟨0, P.numStates_pos⟩)
    have hstep0 : ∃ ρ0 : CFEnv (getElem (T.prog.sig) 1 h1lt).1,
        HEq ρ0 (mkSPEnv (R := P.numW) (B := P.numB) w (fun _ => w) (fun _ => false)) ∧
        stepTailCFExpr (T.prog.body ⟨0, Nat.zero_lt_succ _⟩) (.cons w .nil) =
          .inr ⟨⟨1, h1lt⟩, ρ0⟩ := by
      refine ⟨evalCallFreeCFArgs (cast (congrArg (CFArgs _ [.word]) hsig0.symm)
        (compileSPInitArgs P)) (.cons w .nil), ?_, ?_⟩
      · have hc : ∀ {Δ₁ Δ₂ : List CFBaseTy} (h : Δ₁ = Δ₂)
            (a : CFArgs (([(.word)], .bool) :: spExtraSig P) [.word] Δ₁),
            HEq (evalCallFreeCFArgs (cast (congrArg (CFArgs _ [.word]) h) a) (.cons w .nil))
              (evalCallFreeCFArgs a (.cons w .nil)) := by
          intro _ _ h a; subst h; rfl
        exact (hc hsig0.symm (compileSPInitArgs P)).trans (heq_of_eq (compileSPInitArgs_correct P w).2)
      · change stepTailCFExpr (spEntryBody P L) (.cons w .nil) = .inr ⟨⟨1, h1lt⟩, _⟩
        have heval_short : ∀ {h0 : 0 < ([CFBaseTy.word] : List CFBaseTy).length},
            evalCallFreeCFExpr (sig := ([(.word)], .bool) :: spExtraSig P)
              (.isNil (.tl (.tl (.tl (.var ⟨0, h0⟩))))) (.cons w .nil) = false := by
          intro h0
          simp only [evalCallFreeCFExpr, evalCallFree_wordVar0 w]
          exact hnot_short
        have hcast_step : ∀ {τ₁ τ₂ : CFBaseTy} (h : τ₁ = τ₂)
            (e : CFExpr (([(.word)], .bool) :: spExtraSig P) [.word] τ₁),
            stepTailCFExpr (cast (congrArg (CFExpr (([(.word)], .bool) :: spExtraSig P) [.word]) h) e)
              (.cons w .nil) =
              match stepTailCFExpr e (.cons w .nil) with
              | .inl v => .inl (cast (congrArg CFBaseTy.denote h) v)
              | .inr st => .inr st := by
          intro _ _ h e; subst h
          cases hs : stepTailCFExpr e (.cons w .nil) with
          | inl v => simpa [cast_eq] using hs
          | inr st => simpa [cast_eq] using hs
        dsimp only [spEntryBody]
        simp only [stepTailCFExpr]
        rw [heval_short]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcast_step hret0]
        simp only [stepTailCFExpr]
        rfl
    rcases hstep0 with ⟨ρ0, hρ0, hst0⟩
    dsimp only [TailCFProg.evalTail, evalTailState, stepTailState]
    rw [hst0]
    exact evalSPState_to_evalTail P L w steps (fun _ => w) (fun _ => false)
      ⟨0, P.numStates_pos⟩ hsteps
      ⟨1, h1lt⟩
      ρ0 rfl hρ0

/-! ### Part B: `LogSpaceProg` Simulation (`inBM_L_implies_tailCF`) -/

/-- Decision-tree transition node parameterized over a finite state type `S`. -/
inductive SPGenNode (R B : Nat) (S : Type) : Type where
  | halt (out : Bool) : SPGenNode R B S
  | jump (nextW : Fin R → SPWVal R) (nextB : Fin B → SPBVal R B) (nextS : S) : SPGenNode R B S
  | ifNil (r : Fin R) (onT onF : SPGenNode R B S) : SPGenNode R B S
  | ifHd (r : Fin R) (onT onF : SPGenNode R B S) : SPGenNode R B S
  | ifBool (b : Fin B) (onT onF : SPGenNode R B S) : SPGenNode R B S

/-- Evaluate a generic transition node to either a halting bit or the next register state. -/
def evalSPGenNode {R B : Nat} {S : Type} (w : Word)
    (ws : Fin R → Word) (bs : Fin B → Bool) :
    SPGenNode R B S → Sum Bool ((Fin R → Word) × (Fin B → Bool) × S)
  | .halt out => .inl out
  | .jump nextW nextB nextS =>
      .inr (fun r => evalSPWVal w ws (nextW r), fun k => evalSPBVal ws bs (nextB k), nextS)
  | .ifNil r onT onF =>
      if (ws r).isEmpty then evalSPGenNode w ws bs onT else evalSPGenNode w ws bs onF
  | .ifHd r onT onF =>
      if (ws r).headD false then evalSPGenNode w ws bs onT else evalSPGenNode w ws bs onF
  | .ifBool b onT onF =>
      if bs b then evalSPGenNode w ws bs onT else evalSPGenNode w ws bs onF

/-- Suffix-pointer register machine with an explicit finite-cardinality state type. -/
structure SPGenMachine where
  numW : Nat
  numB : Nat
  State : Type
  numStates : Nat
  numStates_pos : 0 < numStates
  toFin : State → Fin numStates
  ofFin : Fin numStates → State
  left_inv : ∀ s, ofFin (toFin s) = s
  initState : State
  ofFin_zero : ofFin ⟨0, numStates_pos⟩ = initState
  nodes : State → SPGenNode numW numB State

private def spNodeToFin {R B N : Nat} {S : Type} (toFin : S → Fin N) :
    SPGenNode R B S → SPNode R B N
  | .halt out => .halt out
  | .jump nextW nextB nextS => .jump nextW nextB (toFin nextS)
  | .ifNil r onT onF => .ifNil r (spNodeToFin toFin onT) (spNodeToFin toFin onF)
  | .ifHd r onT onF => .ifHd r (spNodeToFin toFin onT) (spNodeToFin toFin onF)
  | .ifBool b onT onF => .ifBool b (spNodeToFin toFin onT) (spNodeToFin toFin onF)

private theorem evalSPNode_spNodeToFin {R B N : Nat} {S : Type} (toFin : S → Fin N)
    (w : Word) (ws : Fin R → Word) (bs : Fin B → Bool) (nd : SPGenNode R B S) :
    evalSPNode w ws bs (spNodeToFin toFin nd) =
      match evalSPGenNode w ws bs nd with
      | .inl out => .inl out
      | .inr (ws', bs', s') => .inr (ws', bs', toFin s') := by
  induction nd with
  | halt out => rfl
  | jump nextW nextB nextS => rfl
  | ifNil r onT onF ihT ihF =>
      dsimp only [spNodeToFin, evalSPNode, evalSPGenNode]
      split_ifs <;> [exact ihT; exact ihF]
  | ifHd r onT onF ihT ihF =>
      dsimp only [spNodeToFin, evalSPNode, evalSPGenNode]
      split_ifs <;> [exact ihT; exact ihF]
  | ifBool b onT onF ihT ihF =>
      dsimp only [spNodeToFin, evalSPNode, evalSPGenNode]
      split_ifs <;> [exact ihT; exact ihF]

private def SPGenMachine.toSPProg (P : SPGenMachine) : SPProg where
  numW := P.numW
  numB := P.numB
  numStates := P.numStates
  numStates_pos := P.numStates_pos
  nodes := fun f => spNodeToFin P.toFin (P.nodes (P.ofFin f))

/-- Run a generic suffix-pointer machine for up to `steps` transitions. -/
def evalSPGenState (P : SPGenMachine) (w : Word) :
    Nat → (Fin P.numW → Word) → (Fin P.numB → Bool) → P.State → Option Bool
  | 0, _, _, _ => none
  | steps + 1, ws, bs, s =>
      match evalSPGenNode w ws bs (P.nodes s) with
      | .inl out => some out
      | .inr (ws', bs', s') => evalSPGenState P w steps ws' bs' s'

/-- Execute a generic suffix-pointer machine for exactly `steps` transitions unless halted. -/
def runSPGenFrom (P : SPGenMachine) (w : Word) :
    Nat → (Fin P.numW → Word) × (Fin P.numB → Bool) × P.State →
      Sum Bool ((Fin P.numW → Word) × (Fin P.numB → Bool) × P.State)
  | 0, st => .inr st
  | steps + 1, (ws, bs, s) =>
      match evalSPGenNode w ws bs (P.nodes s) with
      | .inl out => .inl out
      | .inr nxt => runSPGenFrom P w steps nxt

/-- Composition law for `runSPGenFrom` over concatenated step budgets. -/
theorem runSPGenFrom_add (P : SPGenMachine) (w : Word) :
    ∀ (t₁ t₂ : Nat) (st : (Fin P.numW → Word) × (Fin P.numB → Bool) × P.State),
      runSPGenFrom P w (t₁ + t₂) st =
        match runSPGenFrom P w t₁ st with
        | .inl out => .inl out
        | .inr st' => runSPGenFrom P w t₂ st'
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | t₁ + 1, t₂, (ws, bs, s) => by
      rw [Nat.succ_add]
      dsimp only [runSPGenFrom]
      cases evalSPGenNode w ws bs (P.nodes s) with
      | inl out => rfl
      | inr nxt => exact runSPGenFrom_add P w t₁ t₂ nxt

private theorem evalSPGenState_eq_run (P : SPGenMachine) (w : Word) :
    ∀ (steps : Nat) (ws : Fin P.numW → Word) (bs : Fin P.numB → Bool) (s : P.State),
      evalSPGenState P w steps ws bs s =
        match runSPGenFrom P w steps (ws, bs, s) with
        | .inl out => some out
        | .inr _ => none
  | 0, _, _, _ => rfl
  | steps + 1, ws, bs, s => by
      dsimp only [evalSPGenState, runSPGenFrom]
      cases evalSPGenNode w ws bs (P.nodes s) with
      | inl out => rfl
      | inr nxt => exact evalSPGenState_eq_run P w steps nxt.1 nxt.2.1 nxt.2.2

private theorem evalSPGenState_to_evalSPState (P : SPGenMachine) (w : Word) :
    ∀ (steps : Nat) (ws : Fin P.numW → Word) (bs : Fin P.numB → Bool)
      (s : P.State) (f : Fin P.numStates),
      P.ofFin f = s →
      evalSPState P.toSPProg w steps ws bs f = evalSPGenState P w steps ws bs s
  | 0, _, _, _, _, _ => rfl
  | steps + 1, ws, bs, s, f, hfs => by
      dsimp only [evalSPState, evalSPGenState, SPGenMachine.toSPProg]
      rw [hfs, evalSPNode_spNodeToFin]
      cases evalSPGenNode w ws bs (P.nodes s) with
      | inl out => rfl
      | inr nxt =>
          exact evalSPGenState_to_evalSPState P w steps nxt.1 nxt.2.1 nxt.2.2
            (P.toFin nxt.2.2) (P.left_inv nxt.2.2)

/-- Any language decided on inputs of length `≥ 4` by an `SPGenMachine` lies in `InConsFreeTailRec` (Jones 2001). -/
theorem spGenMachine_computes_implies_tailCF (P : SPGenMachine) (L : Word → Bool)
    (hP : ∀ w : Word, 4 ≤ w.length →
      ∃ steps : Nat, evalSPGenState P w steps (fun _ => w) (fun _ => false) P.initState =
        some (L w)) :
    InConsFreeTailRec L := by
  refine spProg_computes_implies_tailCF P.toSPProg L (fun w hw => ?_)
  obtain ⟨steps, hsteps⟩ := hP w hw
  refine ⟨steps, ?_⟩
  exact (evalSPGenState_to_evalSPState P w steps (fun _ => w) (fun _ => false) P.initState
    ⟨0, P.numStates_pos⟩ P.ofFin_zero).trans hsteps


end PNP.ConsFreePrograms
