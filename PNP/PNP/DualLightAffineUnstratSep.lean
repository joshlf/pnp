/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DualLightAffineNormalization

/-!
# Dual Light Affine Logic (`DLAL`): Unstratified Contraction Separation

This file establishes the negative / separation half of Baillot–Terui (`DLAL`, *LICS 2004* /
*Information & Computation* 207(1):41–62, 2009), building on `PNP.DualLightAffineLogicCore` and
`PNP.DualLightAffineNormalization`:

- Patrick Baillot and Kazushige Terui (*LICS 2004* / *Information & Computation* 207(1):41–62,
  2009), *"Light types for polynomial time computation in lambda calculus"*;
- Jean-Yves Girard (1998), *Light Linear Logic*, and Andrea Asperti–Luca Roversi (2002),
  *Intuitionistic Light Affine Logic*;
- Yves Lafont (2004), *Soft Linear Logic and Polynomial Time*.

## Contents
1. **Uninhabitability of Dereliction**: `dlal_dereliction_uninhabited` proving no closed `DLAL`
   term inhabits `∀ α, §α ⊸ α`.
2. **Unstratified Witness Calculus & Evaluation Lower Bound**: `UnstratTy`, `UnstratTerm`,
   `UnstratStep`, `unstratStep_eval_drop_le_one`, and `unstrat_exp_blowup` showing linear-size
   (`≤ 8n + 5`) simply-typed contractible terms require `≥ 2^n` reduction steps along every
   normalizing path.
3. **Quantitative Fixed-Depth Separation**: `dlal_fixed_depth_vs_unstratified` contrasting
   `DLAL`'s `(fullSize t + 2) ^ (2 ^ (d + 1))` upper bound against the `2^n` unstratified blowup.
-/

namespace PNP.DualLightAffineLogic

private def isDLALNeutral : DLALTerm → Bool
  | .var _ => true
  | .appLin f _ => isDLALNeutral f
  | .appImp f _ _ => isDLALNeutral f
  | .tApp f _ => isDLALNeutral f
  | _ => false

private theorem ctxSplit_elem_left {Δ₁ Δ₂ Δ : LinCtx} (hsp : CtxSplit Δ₁ Δ₂ Δ) :
    ∀ (i : Nat) (T : DLALType), Δ₁[i]? = some T → Δ[i]? = some T := by
  induction hsp with
  | nil => intro _ _ h; cases h
  | cons he _ ih =>
      intro i T hi
      cases i with
      | zero => cases he <;> first | exact hi | simp at hi
      | succ n => exact ih n T hi

private theorem dlal_closed_nf_shape :
    ∀ {t A}, HasDLALType [] [] t A → IsDLALNormal t →
      (∃ B b, t = .lamLin B b) ∨ (∃ B b, t = .lamImp B b) ∨
      (∃ args b, t = .para args b) ∨ (∃ b, t = .tLam b)
  | .var _, _, ht, _ => by cases ht with | var h => simp at h
  | .lamLin B b, _, _, _ => .inl ⟨B, b, rfl⟩
  | .appLin f a, _, ht, hnf => by
      cases ht with
      | appLin hsp hf _ =>
          have h0 : ∀ Δ₁ Δ₂, CtxSplit Δ₁ Δ₂ [] → Δ₁ = [] := fun _ _ h => by cases h; rfl
          rcases dlal_closed_nf_shape (by rw [← h0 _ _ hsp]; exact hf)
              (fun _ hs => hnf _ (.appLinL hs)) with
            ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
          · exact False.elim (hnf _ (.step0 .betaLin))
          · cases hf
          · cases hf
          · cases hf
  | .lamImp B b, _, _, _ => .inr (.inl ⟨B, b, rfl⟩)
  | .appImp f _ _, _, ht, hnf => by
      cases ht with
      | appImp hf _ =>
          rcases dlal_closed_nf_shape hf (fun _ hs => hnf _ (.appImpL hs)) with
            ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
          · cases hf
          · exact False.elim (hnf _ (.step0 .betaImp))
          · cases hf
          · cases hf
  | .para args b, _, _, _ => .inr (.inr (.inl ⟨args, b, rfl⟩))
  | .tLam b, _, _, _ => .inr (.inr (.inr ⟨b, rfl⟩))
  | .tApp f _, _, ht, hnf => by
      cases ht with
      | tApp hf =>
          rcases dlal_closed_nf_shape hf (fun _ hs => hnf _ (.tApp hs)) with
            ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
          · cases hf
          · cases hf
          · cases hf
          · exact False.elim (hnf _ (.step0 .betaForall))

private theorem dlal_para_ctx_nf :
    ∀ {Δ t A}, HasDLALType [] Δ t A → IsDLALNormal t →
      (∀ (i : Nat) (T : DLALType), Δ[i]? = some T → ∃ C, T = DLALType.para C) →
      (∃ C, A = DLALType.para C) ∨ (∃ B b, t = .lamLin B b) ∨
      (∃ B b, t = .lamImp B b) ∨ (∃ as b, t = .para as b) ∨ (∃ b, t = .tLam b)
  | _, .var i, _, ht, _, hctx => by cases ht with | var h => exact .inl (hctx i _ h)
  | _, .lamLin B b, _, _, _, _ => .inr (.inl ⟨B, b, rfl⟩)
  | _, .appLin _ _, _, ht, hnf, hctx => by
      cases ht with
      | appLin hsp hf _ =>
          rcases dlal_para_ctx_nf hf (fun _ hs => hnf _ (.appLinL hs))
              (fun i T hi => hctx i T (ctxSplit_elem_left hsp i T hi)) with
            ⟨_, hEq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
          · cases hEq
          · exact False.elim (hnf _ (.step0 .betaLin))
          · cases hf
          · cases hf
          · cases hf
  | _, .lamImp B b, _, _, _, _ => .inr (.inr (.inl ⟨B, b, rfl⟩))
  | _, .appImp _ _ _, _, ht, hnf, hctx => by
      cases ht with
      | appImp hf _ =>
          rcases dlal_para_ctx_nf hf (fun _ hs => hnf _ (.appImpL hs)) hctx with
            ⟨_, hEq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
          · cases hEq
          · cases hf
          · exact False.elim (hnf _ (.step0 .betaImp))
          · cases hf
          · cases hf
  | _, .para as b, _, _, _, _ => .inr (.inr (.inr (.inl ⟨as, b, rfl⟩)))
  | _, .tLam b, _, _, _, _ => .inr (.inr (.inr (.inr ⟨b, rfl⟩)))
  | _, .tApp _ _, _, ht, hnf, hctx => by
      cases ht with
      | tApp hf =>
          rcases dlal_para_ctx_nf hf (fun _ hs => hnf _ (.tApp hs)) hctx with
            ⟨_, hEq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
          · cases hEq
          · cases hf
          · cases hf
          · cases hf
          · exact False.elim (hnf _ (.step0 .betaForall))

/-- Closed depth-`0` dereliction `∀ α, §α ⊸ α` is uninhabited in DLAL (`[] ; []`). -/
theorem dlal_dereliction_uninhabited :
    ¬ ∃ t : DLALTerm, HasDLALType [] [] t (.forallTy (.lolli (.para (.tvar 0)) (.tvar 0))) := by
  rintro ⟨t, ht⟩
  obtain ⟨nf, _, _, hnf, hnf_ty, _⟩ := dlal_poly_normalization ht
  rcases dlal_closed_nf_shape hnf_ty hnf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨b, rfl⟩
  · cases hnf_ty
  · cases hnf_ty
  · cases hnf_ty
  · cases hnf_ty with
    | tLam hb =>
        have hnf_b : IsDLALNormal b := fun _ hs => hnf _ (.tLam hs)
        rcases dlal_closed_nf_shape hb hnf_b with ⟨B, c, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
        · cases hb with
          | lamLin hc =>
              have hnf_c : IsDLALNormal c := fun _ hs => hnf_b _ (.lamLin hs)
              rcases dlal_para_ctx_nf hc hnf_c (fun i T hi => by
                  cases i with | zero => simp at hi; exact ⟨.tvar 0, hi.symm⟩ | succ _ => simp at hi) with
                ⟨_, hEq⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
              · cases hEq
              · cases hc
              · cases hc
              · cases hc
              · cases hc
        · cases hb
        · cases hb
        · cases hb

/-- Simple types for the unstratified affine-bit / contractible-arrow witness calculus. -/
inductive UnstratTy where
  | bit : UnstratTy
  | arr : UnstratTy → UnstratTy → UnstratTy
deriving DecidableEq, Repr

/-- Terms of the unstratified affine-bit / contractible-arrow witness calculus. -/
inductive UnstratTerm where
  | var : Nat → UnstratTerm
  | lam : UnstratTy → UnstratTerm → UnstratTerm
  | app : UnstratTerm → UnstratTerm → UnstratTerm
  | tt : UnstratTerm
  | flip : UnstratTerm → UnstratTerm
deriving DecidableEq, Repr

/-- AST size of an `UnstratTerm`. -/
def UnstratTerm.size : UnstratTerm → Nat
  | .var _ => 1
  | .tt => 1
  | .flip u => u.size + 1
  | .lam _ b => b.size + 1
  | .app f a => f.size + a.size + 1

/-- De Bruijn renaming on `UnstratTerm`. -/
def UnstratTerm.ren (ρ : Nat → Nat) : UnstratTerm → UnstratTerm
  | .var i => .var (ρ i)
  | .lam A b => .lam A (b.ren (fun | 0 => 0 | n + 1 => ρ n + 1))
  | .app f a => .app (f.ren ρ) (a.ren ρ)
  | .tt => .tt
  | .flip u => .flip (u.ren ρ)

/-- Single-slot capture-avoiding substitution `t[a/k]` on `UnstratTerm`. -/
def UnstratTerm.substK (t : UnstratTerm) (k : Nat) (a : UnstratTerm) : UnstratTerm :=
  match t with
  | .var i => if i = k then a else .var (if i < k then i else i - 1)
  | .lam A b => .lam A (b.substK (k + 1) (a.ren Nat.succ))
  | .app f u => .app (f.substK k a) (u.substK k a)
  | .tt => .tt
  | .flip u => .flip (u.substK k a)

/-- Full unconstrained single-step β- and `flip`-reduction on `UnstratTerm`. -/
inductive UnstratStep : UnstratTerm → UnstratTerm → Prop where
  -- Standard β-reduction (contraction allowed at unstratified arrow types).
  | beta (A : UnstratTy) (b a : UnstratTerm) : UnstratStep (.app (.lam A b) a) (b.substK 0 a)
  -- Contraction of a bit-flip constant `.flip .tt`.
  | flipBit : UnstratStep (.flip .tt) .tt
  -- Reduction under `lam`.
  | lam {A : UnstratTy} {b b' : UnstratTerm} : UnstratStep b b' → UnstratStep (.lam A b) (.lam A b')
  -- Reduction in function position of `app`.
  | appL {f f' a : UnstratTerm} : UnstratStep f f' → UnstratStep (.app f a) (.app f' a)
  -- Reduction in argument position of `app`.
  | appR {f a a' : UnstratTerm} : UnstratStep a a' → UnstratStep (.app f a) (.app f a')
  -- Reduction under `flip`.
  | flip {u u' : UnstratTerm} : UnstratStep u u' → UnstratStep (.flip u) (.flip u')

/-- Step-counted multi-step reduction sequence in `UnstratTerm`. -/
inductive UnstratStepsN : UnstratTerm → Nat → UnstratTerm → Prop where
  -- Zero reduction steps.
  | refl (t : UnstratTerm) : UnstratStepsN t 0 t
  -- One reduction step followed by `n` more steps.
  | step {t u v : UnstratTerm} {n : Nat} : UnstratStep t u → UnstratStepsN u n v → UnstratStepsN t (n + 1) v

/-- Predicate asserting `t` has no outgoing `UnstratStep` reduction. -/
def IsUnstratNormal (t : UnstratTerm) : Prop := ∀ t', ¬ UnstratStep t t'

/-- Type inference / checking for simply-typed unstratified witnesses. -/
def UnstratTerm.inferTy? (Γ : List UnstratTy) : UnstratTerm → Option UnstratTy
  | .var i => Γ[i]?
  | .lam A b => (b.inferTy? (A :: Γ)).map (.arr A)
  | .app f a =>
      match f.inferTy? Γ, a.inferTy? Γ with
      | some (.arr A B), some A' => if A == A' then some B else none
      | _, _ => none
  | .tt => some .bit
  | .flip u => match u.inferTy? Γ with | some .bit => some .bit | _ => none

/-- Defaulted type computed by structural recursion on `t` (agrees with `inferTy?` when well-typed). -/
private def unstratTyOf (Γ : List UnstratTy) : UnstratTerm → UnstratTy
  | .var i => Γ[i]?.getD .bit
  | .lam A b => .arr A (unstratTyOf (A :: Γ) b)
  | .app f _ => match unstratTyOf Γ f with | .arr _ B => B | .bit => .bit
  | .tt => .bit
  | .flip _ => .bit

private theorem unstratTyOf_eq_infer {Γ : List UnstratTy} {t : UnstratTerm} {A : UnstratTy}
    (h : t.inferTy? Γ = some A) : unstratTyOf Γ t = A := by
  induction t generalizing Γ A with
  | var i => simp only [UnstratTerm.inferTy?] at h; simp [unstratTyOf, h]
  | lam X b ih =>
      simp only [UnstratTerm.inferTy?, Option.map_eq_some_iff] at h
      obtain ⟨B, hB, rfl⟩ := h
      exact congrArg (UnstratTy.arr X) (ih hB)
  | app f a ihf _ =>
      simp only [UnstratTerm.inferTy?] at h
      cases hf : f.inferTy? Γ with
      | none => simp [hf] at h
      | some Tf =>
          cases Tf with
          | bit => simp [hf] at h
          | arr X Y =>
              cases ha : a.inferTy? Γ with
              | none => simp [hf, ha] at h
              | some Ta =>
                  simp only [hf, ha] at h
                  by_cases hxy : X = Ta
                  · subst hxy; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
                    subst h; simp [unstratTyOf, ihf hf]
                  · simp [hxy] at h
  | tt => simp only [UnstratTerm.inferTy?, Option.some.injEq] at h; subst h; rfl
  | flip u _ =>
      simp only [UnstratTerm.inferTy?] at h
      cases hu : u.inferTy? Γ with
      | none => simp [hu] at h
      | some Tu => cases Tu <;> simp [hu] at h; subst h; rfl

@[reducible] private def UnstratVal : UnstratTy → Type
  | .bit => Nat
  | .arr A B => UnstratVal A → UnstratVal B

private def UnstratVal.zero : ∀ A, UnstratVal A
  | .bit => (0 : Nat)
  | .arr _ B => fun _ => UnstratVal.zero B

private def unstratApply : ∀ {Tf Ta : UnstratTy}, UnstratVal Tf → UnstratVal Ta →
    UnstratVal (match Tf with | .arr _ B => B | .bit => .bit)
  | .arr A B, Ta, fn, x => if ha : Ta = A then fn (ha ▸ x) else UnstratVal.zero B
  | .bit, _, _, _ => UnstratVal.zero .bit

private def unstratFlipVal : ∀ {Tu : UnstratTy}, UnstratVal Tu → Nat
  | .bit, v => v + 1
  | .arr _ _, _ => 0

private def unstratEval (Γ : List UnstratTy) (t : UnstratTerm)
    (env : ∀ i : Nat, UnstratVal (Γ[i]?.getD .bit)) : UnstratVal (unstratTyOf Γ t) :=
  match t with
  | .var i => env i
  | .lam A b => fun x => unstratEval (A :: Γ) b fun | 0 => x | n + 1 => env n
  | .app f a => unstratApply (unstratEval Γ f env) (unstratEval Γ a env)
  | .tt => (0 : Nat)
  | .flip u => unstratFlipVal (unstratEval Γ u env)

@[reducible] private def EvalH : UnstratTy → Type
  | .bit => Nat × Bool
  | .arr A B => EvalH A → EvalH B

private def EvalH.zero : ∀ A, EvalH A
  | .bit => ((0, false) : Nat × Bool)
  | .arr _ B => fun _ => EvalH.zero B

private def evalHApply : ∀ {Tf Ta : UnstratTy}, EvalH Tf → EvalH Ta →
    EvalH (match Tf with | .arr _ B => B | .bit => .bit)
  | .arr A B, Ta, fn, x => if ha : Ta = A then fn (ha ▸ x) else EvalH.zero B
  | .bit, _, _, _ => EvalH.zero .bit

private def evalHFlipVal : ∀ {Tu : UnstratTy}, EvalH Tu → Nat × Bool
  | .bit, p => (p.1 + 1, p.2)
  | .arr _ _, _ => (0, false)

private def evalH (Γ : List UnstratTy) (t : UnstratTerm)
    (env : ∀ i : Nat, EvalH (Γ[i]?.getD .bit)) : EvalH (unstratTyOf Γ t) :=
  match t with
  | .var i => env i
  | .lam A b => fun x => evalH (A :: Γ) b fun | 0 => x | n + 1 => env n
  | .app f a => evalHApply (evalH Γ f env) (evalH Γ a env)
  | .tt => ((0, false) : Nat × Bool)
  | .flip u => evalHFlipVal (evalH Γ u env)

private def RelH (b : Bool) : ∀ A, EvalH A → UnstratVal A → Prop
  | .bit, p, n => n = p.1 + (if p.2 && b then 1 else 0)
  | .arr A B, fH, f => ∀ xH x, RelH b A xH x → RelH b B (fH xH) (f x)

private theorem relH_zero (b : Bool) : ∀ A, RelH b A (EvalH.zero A) (UnstratVal.zero A)
  | .bit => rfl
  | .arr _ B => fun _ _ _ => relH_zero b B

private theorem unstratApply_rel (b : Bool) :
    ∀ {Tf Ta : UnstratTy} {vfH : EvalH Tf} {vf : UnstratVal Tf}
      {vaH : EvalH Ta} {va : UnstratVal Ta},
      RelH b Tf vfH vf → RelH b Ta vaH va →
      RelH b _ (evalHApply vfH vaH) (unstratApply vf va)
  | .arr A B, Ta, _, _, _, _, hf, ha => by
      dsimp only [evalHApply, unstratApply]
      by_cases heq : Ta = A
      · subst heq; simp only [↓reduceDIte]; exact hf _ _ ha
      · simp only [heq, ↓reduceDIte]; exact relH_zero b B
  | .bit, _, _, _, _, _, _, _ => relH_zero b .bit

private theorem unstratFlipVal_rel (b : Bool) :
    ∀ {Tu : UnstratTy} {vuH : EvalH Tu} {vu : UnstratVal Tu},
      RelH b Tu vuH vu → RelH b .bit (evalHFlipVal vuH) (unstratFlipVal vu)
  | .bit, _, _, hu => by
      dsimp only [evalHFlipVal, unstratFlipVal, RelH] at hu ⊢
      rw [hu]; exact Nat.add_right_comm _ _ 1
  | .arr _ _, _, _, _ => rfl

private theorem evalH_rel (b : Bool) :
    ∀ (t : UnstratTerm) (Γ : List UnstratTy)
      (envH : ∀ i : Nat, EvalH (Γ[i]?.getD .bit)) (env : ∀ i : Nat, UnstratVal (Γ[i]?.getD .bit)),
      (∀ i : Nat, RelH b _ (envH i) (env i)) →
      RelH b (unstratTyOf Γ t) (evalH Γ t envH) (unstratEval Γ t env)
  | .var i, _, _, _, henv => henv i
  | .lam A bdy, Γ, envH, env, henv => fun xH x hx =>
      evalH_rel b bdy (A :: Γ) (fun | 0 => xH | n + 1 => envH n) (fun | 0 => x | n + 1 => env n)
        (fun | 0 => hx | n + 1 => henv n)
  | .app f a, Γ, envH, env, henv =>
      unstratApply_rel b (evalH_rel b f Γ envH env henv) (evalH_rel b a Γ envH env henv)
  | .tt, _, _, _, _ => rfl
  | .flip u, Γ, envH, env, henv => unstratFlipVal_rel b (evalH_rel b u Γ envH env henv)

private def ctxDrop (k : Nat) : List UnstratTy → List UnstratTy
  | [] => []
  | A :: Γ => match k with | 0 => Γ | k' + 1 => A :: ctxDrop k' Γ

private theorem ctxDrop_getElem?_lt {Γ : List UnstratTy} {k i : Nat} (hi : i < k) :
    (ctxDrop k Γ)[i]? = Γ[i]? := by
  induction k generalizing Γ i with
  | zero => omega
  | succ k ih =>
      cases Γ with
      | nil => simp [ctxDrop]
      | cons A Γ' => cases i with | zero => rfl | succ n => exact ih (by omega)

private theorem ctxDrop_getElem?_ge {Γ : List UnstratTy} {k i : Nat} (hi : k ≤ i) :
    (ctxDrop k Γ)[i]? = Γ[i + 1]? := by
  induction k generalizing Γ i with
  | zero => cases Γ <;> rfl
  | succ k ih =>
      cases Γ with
      | nil => simp [ctxDrop]
      | cons A Γ' => cases i with | zero => omega | succ n => exact ih (by omega)

private theorem unstratInfer_ren {Γ Γ' : List UnstratTy} {ρ : Nat → Nat} {t : UnstratTerm} {A : UnstratTy}
    (hρ : ∀ i T, Γ[i]? = some T → Γ'[ρ i]? = some T) (ht : t.inferTy? Γ = some A) :
    (t.ren ρ).inferTy? Γ' = some A := by
  induction t generalizing Γ Γ' ρ A with
  | var i => exact hρ i A ht
  | lam X b ih =>
      simp only [UnstratTerm.inferTy?, Option.map_eq_some_iff] at ht
      obtain ⟨B, hB, rfl⟩ := ht
      have hB' := ih (Γ := X :: Γ) (Γ' := X :: Γ') (ρ := fun | 0 => 0 | n + 1 => ρ n + 1)
        (fun i T hi => by
          cases i with
          | zero => exact hi
          | succ n => exact hρ n T hi) hB
      simp [UnstratTerm.ren, UnstratTerm.inferTy?, hB']
  | app f a ihf iha =>
      simp only [UnstratTerm.inferTy?] at ht
      cases hf : f.inferTy? Γ with
      | none => simp [hf] at ht
      | some Tf => cases Tf with
        | bit => simp [hf] at ht
        | arr X Y =>
            cases ha : a.inferTy? Γ with
            | none => simp [hf, ha] at ht
            | some Ta =>
                simp only [hf, ha] at ht
                by_cases hxy : X = Ta
                · subst hxy; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht; subst ht
                  simp [UnstratTerm.ren, UnstratTerm.inferTy?, ihf hρ hf, iha hρ ha]
                · simp [hxy] at ht
  | tt => exact ht
  | flip u ih =>
      simp only [UnstratTerm.inferTy?] at ht
      cases hu : u.inferTy? Γ with
      | none => simp [hu] at ht
      | some Tu => cases Tu <;> simp [hu] at ht; subst ht; simp [UnstratTerm.ren, UnstratTerm.inferTy?, ih hρ hu]

private theorem unstratInfer_substK {Γ : List UnstratTy} {k : Nat} {A B : UnstratTy} {a t : UnstratTerm}
    (hk : Γ[k]? = some A) (ha : a.inferTy? (ctxDrop k Γ) = some A) (ht : t.inferTy? Γ = some B) :
    (t.substK k a).inferTy? (ctxDrop k Γ) = some B := by
  induction t generalizing Γ k A B a with
  | var i =>
      dsimp only [UnstratTerm.substK]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte]; simp only [UnstratTerm.inferTy?] at ht; rw [hk] at ht
        cases ht; exact ha
      · by_cases hlt : i < k
        · simp only [hik, ↓reduceIte, hlt, UnstratTerm.inferTy?, ctxDrop_getElem?_lt hlt]; exact ht
        · simp only [hik, ↓reduceIte, hlt, UnstratTerm.inferTy?]
          rw [ctxDrop_getElem?_ge (by omega), show i - 1 + 1 = i by omega]; exact ht
  | lam X b ih =>
      simp only [UnstratTerm.inferTy?, Option.map_eq_some_iff] at ht
      obtain ⟨C, hC, rfl⟩ := ht
      have hk' : (X :: Γ)[k + 1]? = some A := hk
      have ha' : (a.ren Nat.succ).inferTy? (X :: ctxDrop k Γ) = some A :=
        unstratInfer_ren (fun _ _ h => h) ha
      have hb' : (b.substK (k + 1) (a.ren Nat.succ)).inferTy? (X :: ctxDrop k Γ) = some C :=
        ih hk' ha' hC
      simp [UnstratTerm.substK, UnstratTerm.inferTy?, hb']
  | app f u ihf ihu =>
      simp only [UnstratTerm.inferTy?] at ht
      cases hf : f.inferTy? Γ with
      | none => simp [hf] at ht
      | some Tf => cases Tf with
        | bit => simp [hf] at ht
        | arr X Y =>
            cases hu : u.inferTy? Γ with
            | none => simp [hf, hu] at ht
            | some Tu =>
                simp only [hf, hu] at ht
                by_cases hxy : X = Tu
                · subst hxy; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht; subst ht
                  simp [UnstratTerm.substK, UnstratTerm.inferTy?, ihf hk ha hf, ihu hk ha hu]
                · simp [hxy] at ht
  | tt => simpa [UnstratTerm.substK, UnstratTerm.inferTy?] using ht
  | flip u ih =>
      simp only [UnstratTerm.inferTy?] at ht
      cases hu : u.inferTy? Γ with
      | none => simp [hu] at ht
      | some Tu =>
          cases Tu <;> simp [hu] at ht
          subst ht; simp [UnstratTerm.substK, UnstratTerm.inferTy?, ih hk ha hu]

private theorem unstratStep_preserves_infer {Γ : List UnstratTy} {t t' : UnstratTerm} {A : UnstratTy}
    (ht : t.inferTy? Γ = some A) (hs : UnstratStep t t') : t'.inferTy? Γ = some A := by
  induction hs generalizing Γ A with
  | beta X b a =>
      simp only [UnstratTerm.inferTy?] at ht
      cases hb : b.inferTy? (X :: Γ) with
      | none => simp [hb] at ht
      | some B =>
          cases ha : a.inferTy? Γ with
          | none => simp [hb, ha] at ht
          | some X' =>
              simp only [hb, ha, Option.map_some] at ht
              by_cases hxx : X = X'
              · subst hxx; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht; subst ht
                exact unstratInfer_substK (Γ := X :: Γ) (k := 0) (A := X) rfl ha hb
              · simp [hxx] at ht
  | flipBit => simpa [UnstratTerm.inferTy?] using ht
  | lam _ ih =>
      simp only [UnstratTerm.inferTy?, Option.map_eq_some_iff] at ht
      obtain ⟨B, hB, rfl⟩ := ht; simp [UnstratTerm.inferTy?, ih hB]
  | @appL f f' a _ ih =>
      simp only [UnstratTerm.inferTy?] at ht ⊢
      cases hf : f.inferTy? Γ with
      | none => simp [hf] at ht
      | some Tf => cases Tf with
        | bit => simp [hf] at ht
        | arr X Y =>
            cases ha : a.inferTy? Γ with
            | none => simp [hf, ha] at ht
            | some Ta =>
                simp only [hf, ha] at ht
                simpa [ih hf, ha] using ht
  | @appR f a a' _ ih =>
      simp only [UnstratTerm.inferTy?] at ht ⊢
      cases hf : f.inferTy? Γ with
      | none => simp [hf] at ht
      | some Tf => cases Tf with
        | bit => simp [hf] at ht
        | arr X Y =>
            cases ha : a.inferTy? Γ with
            | none => simp [hf, ha] at ht
            | some Ta =>
                simp only [hf, ha] at ht
                simpa [hf, ih ha] using ht
  | @flip u u' _ ih =>
      simp only [UnstratTerm.inferTy?] at ht ⊢
      cases hu : u.inferTy? Γ with
      | none => simp [hu] at ht
      | some Tu => cases Tu <;> simp [hu] at ht; subst ht; simp [ih hu]

private theorem unstratTyOf_ren {Γ Γ' : List UnstratTy} {ρ : Nat → Nat}
    (hρ : ∀ i, Γ'[ρ i]? = Γ[i]?) :
    ∀ t : UnstratTerm, unstratTyOf Γ' (t.ren ρ) = unstratTyOf Γ t
  | .var i => by dsimp only [UnstratTerm.ren, unstratTyOf]; rw [hρ i]
  | .lam A b => congrArg (UnstratTy.arr A) (unstratTyOf_ren (fun | 0 => rfl | n + 1 => hρ n) b)
  | .app f _ => by dsimp only [UnstratTerm.ren, unstratTyOf]; rw [unstratTyOf_ren hρ f]
  | .tt => rfl
  | .flip _ => rfl

private theorem fun_heq_of_cod_heq {α β₁ β₂ : Type} (hβ : β₁ = β₂) {f₁ : α → β₁} {f₂ : α → β₂}
    (hf : ∀ x : α, HEq (f₁ x) (f₂ x)) : HEq f₁ f₂ := by
  subst hβ; exact heq_of_eq (funext fun x => eq_of_heq (hf x))

private theorem unstratEval_app_heq {Tf₁ Tf₂ Ta₁ Ta₂ : UnstratTy}
    (hf_ty : Tf₁ = Tf₂) (ha_ty : Ta₁ = Ta₂)
    {vf₁ : UnstratVal Tf₁} {vf₂ : UnstratVal Tf₂}
    {va₁ : UnstratVal Ta₁} {va₂ : UnstratVal Ta₂}
    (hfv : HEq vf₁ vf₂) (hav : HEq va₁ va₂) :
    HEq (unstratApply vf₁ va₁) (unstratApply vf₂ va₂) := by
  subst hf_ty; subst ha_ty; obtain rfl := eq_of_heq hfv; obtain rfl := eq_of_heq hav; exact .rfl

private theorem unstratEval_flip_eq {Tu₁ Tu₂ : UnstratTy} (hu_ty : Tu₁ = Tu₂)
    {vu₁ : UnstratVal Tu₁} {vu₂ : UnstratVal Tu₂} (huv : HEq vu₁ vu₂) :
    unstratFlipVal vu₁ = unstratFlipVal vu₂ := by
  subst hu_ty; obtain rfl := eq_of_heq huv; rfl

private theorem unstratEval_ren_heq :
    ∀ (t : UnstratTerm) (Γ Γ' : List UnstratTy) (ρ : Nat → Nat)
      (env : ∀ i : Nat, UnstratVal (Γ[i]?.getD .bit))
      (env' : ∀ i : Nat, UnstratVal (Γ'[i]?.getD .bit)),
      (∀ i : Nat, Γ'[ρ i]? = Γ[i]?) → (∀ i : Nat, HEq (env' (ρ i)) (env i)) →
      HEq (unstratEval Γ' (t.ren ρ) env') (unstratEval Γ t env)
  | .var i, _, _, _, _, _, _, henv => henv i
  | .lam A b, Γ, Γ', ρ, env, env', hρ, henv =>
      fun_heq_of_cod_heq (congrArg UnstratVal (unstratTyOf_ren (fun | 0 => rfl | n + 1 => hρ n) b)) fun x =>
        unstratEval_ren_heq b (A :: Γ) (A :: Γ') (fun | 0 => 0 | n + 1 => ρ n + 1)
          (fun | 0 => x | n + 1 => env n) (fun | 0 => x | n + 1 => env' n)
          (fun | 0 => rfl | n + 1 => hρ n) (fun | 0 => HEq.rfl | n + 1 => henv n)
  | .app f a, Γ, Γ', ρ, env, env', hρ, henv =>
      unstratEval_app_heq (unstratTyOf_ren hρ f) (unstratTyOf_ren hρ a)
        (unstratEval_ren_heq f Γ Γ' ρ env env' hρ henv)
        (unstratEval_ren_heq a Γ Γ' ρ env env' hρ henv)
  | .tt, _, _, _, _, _, _, _ => HEq.rfl
  | .flip u, Γ, Γ', ρ, env, env', hρ, henv =>
      heq_of_eq (unstratEval_flip_eq (unstratTyOf_ren hρ u) (unstratEval_ren_heq u Γ Γ' ρ env env' hρ henv))

private theorem unstratTyOf_substK :
    ∀ (t : UnstratTerm) (Γ : List UnstratTy) (k : Nat) (a : UnstratTerm),
      unstratTyOf (ctxDrop k Γ) a = Γ[k]?.getD .bit →
      unstratTyOf (ctxDrop k Γ) (t.substK k a) = unstratTyOf Γ t
  | .var i, Γ, k, a, ha => by
      dsimp only [UnstratTerm.substK]
      by_cases hik : i = k
      · subst hik; simp [unstratTyOf, ha]
      · by_cases hlt : i < k
        · simp [hik, hlt, unstratTyOf, ctxDrop_getElem?_lt hlt]
        · simp only [hik, ↓reduceIte, hlt, unstratTyOf]
          rw [ctxDrop_getElem?_ge (by omega), show i - 1 + 1 = i by omega]
  | .lam X b, Γ, k, a, ha => by
      have ha' : unstratTyOf (ctxDrop (k + 1) (X :: Γ)) (a.ren Nat.succ) = (X :: Γ)[k + 1]?.getD .bit := by
        change unstratTyOf (X :: ctxDrop k Γ) (a.ren Nat.succ) = Γ[k]?.getD .bit
        rw [unstratTyOf_ren (Γ := ctxDrop k Γ) (Γ' := X :: ctxDrop k Γ) (fun _ => rfl) a, ha]
      exact congrArg (UnstratTy.arr X) (unstratTyOf_substK b (X :: Γ) (k + 1) (a.ren Nat.succ) ha')
  | .app f _, Γ, k, a, ha => by
      dsimp only [UnstratTerm.substK, unstratTyOf]; rw [unstratTyOf_substK f Γ k a ha]
  | .tt, _, _, _, _ => rfl
  | .flip _, _, _, _, _ => rfl

private theorem unstratEval_congr_term {Γ : List UnstratTy} {t₁ t₂ : UnstratTerm} (h : t₁ = t₂)
    (env : ∀ i : Nat, UnstratVal (Γ[i]?.getD .bit)) :
    HEq (unstratEval Γ t₁ env) (unstratEval Γ t₂ env) := by
  subst h; exact HEq.rfl

private theorem unstratEval_substK_heq :
    ∀ (t : UnstratTerm) (Γ : List UnstratTy) (k : Nat) (a : UnstratTerm)
      (env : ∀ i : Nat, UnstratVal (Γ[i]?.getD .bit))
      (env' : ∀ i : Nat, UnstratVal ((ctxDrop k Γ)[i]?.getD .bit)),
      unstratTyOf (ctxDrop k Γ) a = Γ[k]?.getD .bit →
      (∀ i, i < k → HEq (env' i) (env i)) →
      HEq (unstratEval (ctxDrop k Γ) a env') (env k) →
      (∀ i, k < i → HEq (env' (i - 1)) (env i)) →
      HEq (unstratEval (ctxDrop k Γ) (t.substK k a) env') (unstratEval Γ t env)
  | .var i, Γ, k, a, env, env', _, hlt, heq, hgt => by
      dsimp only [UnstratTerm.substK]
      by_cases hik : i = k
      · have h1 : (if i = k then a else UnstratTerm.var (if i < k then i else i - 1)) = a := by simp [hik]
        refine (unstratEval_congr_term h1 env').trans ?_
        subst hik; exact heq
      · by_cases hik_lt : i < k
        · have h1 : (if i = k then a else UnstratTerm.var (if i < k then i else i - 1)) = .var i := by
            simp [hik, hik_lt]
          exact (unstratEval_congr_term h1 env').trans (hlt i hik_lt)
        · have h1 : (if i = k then a else UnstratTerm.var (if i < k then i else i - 1)) = .var (i - 1) := by
            simp [hik, hik_lt]
          exact (unstratEval_congr_term h1 env').trans (hgt i (by omega))
  | .lam X b, Γ, k, a, env, env', ha, hlt, heq, hgt => by
      have ha' : unstratTyOf (ctxDrop (k + 1) (X :: Γ)) (a.ren Nat.succ) = (X :: Γ)[k + 1]?.getD .bit := by
        change unstratTyOf (X :: ctxDrop k Γ) (a.ren Nat.succ) = Γ[k]?.getD .bit
        rw [unstratTyOf_ren (Γ := ctxDrop k Γ) (Γ' := X :: ctxDrop k Γ) (fun _ => rfl) a, ha]
      refine fun_heq_of_cod_heq
        (congrArg UnstratVal (unstratTyOf_substK b (X :: Γ) (k + 1) (a.ren Nat.succ) ha'))
        fun x => unstratEval_substK_heq b (X :: Γ) (k + 1) (a.ren Nat.succ)
          (fun | 0 => x | n + 1 => env n) (fun | 0 => x | n + 1 => env' n) ha' ?_ ?_ ?_
      · intro i hi; cases i with | zero => exact HEq.rfl | succ n => exact hlt n (by omega)
      · exact (unstratEval_ren_heq a (ctxDrop k Γ) (X :: ctxDrop k Γ) Nat.succ env'
          (fun | 0 => x | n + 1 => env' n) (fun _ => rfl) (fun _ => HEq.rfl)).trans heq
      · intro i hi; cases i with
        | zero => omega
        | succ n => cases n with | zero => omega | succ m => exact hgt (m + 1) (by omega)
  | .app f u, Γ, k, a, env, env', ha, hlt, heq, hgt =>
      unstratEval_app_heq (unstratTyOf_substK f Γ k a ha) (unstratTyOf_substK u Γ k a ha)
        (unstratEval_substK_heq f Γ k a env env' ha hlt heq hgt)
        (unstratEval_substK_heq u Γ k a env env' ha hlt heq hgt)
  | .tt, _, _, _, _, _, _, _, _, _ => HEq.rfl
  | .flip u, Γ, k, a, env, env', ha, hlt, heq, hgt =>
      heq_of_eq (unstratEval_flip_eq (unstratTyOf_substK u Γ k a ha)
        (unstratEval_substK_heq u Γ k a env env' ha hlt heq hgt))

private theorem unstratApply_arr_heq {Tf Ta A B : UnstratTy}
    (hf : Tf = .arr A B) (ha : Ta = A) (vf : UnstratVal Tf) (va : UnstratVal Ta) :
    HEq (unstratApply vf va)
      (cast (congrArg UnstratVal hf) vf (cast (congrArg UnstratVal ha) va)) := by
  subst hf; subst ha; dsimp only [unstratApply]
  split
  · simp only [cast_eq]; rfl
  · contradiction

private theorem eq_of_cast_heq {α β γ : Type} (h₁ : α = γ) (h₂ : β = γ)
    {x : α} {y : β} (hxy : HEq x y) : cast h₁ x = cast h₂ y := by
  subst h₁; subst h₂; exact eq_of_heq hxy

private theorem unstratEval_beta {Γ : List UnstratTy} {X B : UnstratTy} {b a : UnstratTerm}
    (_hb : b.inferTy? (X :: Γ) = some B) (ha : a.inferTy? Γ = some X)
    (env : ∀ i : Nat, UnstratVal (Γ[i]?.getD .bit)) :
    HEq (unstratEval Γ (.app (.lam X b) a) env) (unstratEval Γ (b.substK 0 a) env) := by
  have hty_a := unstratTyOf_eq_infer ha
  have hs := unstratEval_substK_heq b (X :: Γ) 0 a
    (fun | 0 => cast (congrArg UnstratVal hty_a) (unstratEval Γ a env) | n + 1 => env n) env hty_a
    (fun _ h => by omega) (cast_heq (congrArg UnstratVal hty_a) (unstratEval Γ a env)).symm
    (fun i hi => by cases i with | zero => omega | succ _ => rfl)
  exact (unstratApply_arr_heq rfl hty_a _ _).trans hs.symm

private def liftK (k : Nat) (ρ : Nat → Nat) : Nat → Nat
  | i => if i < k then i else ρ (i - k) + k

private theorem liftK_succ (k : Nat) (ρ : Nat → Nat) :
    liftK (k + 1) ρ = fun | 0 => 0 | n + 1 => liftK k ρ n + 1 := by
  funext i; cases i with
  | zero => simp [liftK]
  | succ n =>
      simp only [liftK, Nat.succ_lt_succ_iff]
      split <;> simp [Nat.succ_sub_succ_eq_sub, Nat.add_assoc]

private def swap01 : Nat → Nat | 0 => 1 | 1 => 0 | n + 2 => n + 2

private theorem substK_ren_liftK (t u : UnstratTerm) (k : Nat) :
    (t.ren (liftK k Nat.succ)).substK k u = t := by
  induction t generalizing k u with
  | var i =>
      dsimp only [UnstratTerm.ren, liftK, UnstratTerm.substK]
      by_cases hi : i < k
      · simp [hi, show i ≠ k by omega]
      · have hne : Nat.succ (i - k) + k ≠ k := by omega
        have hnl : ¬ (Nat.succ (i - k) + k < k) := by omega
        simp only [hi, ↓reduceIte, hne, hnl]; congr 1; omega
  | lam X b ih =>
      dsimp only [UnstratTerm.ren, UnstratTerm.substK]
      rw [← liftK_succ]
      exact congrArg (UnstratTerm.lam X) (ih _ _)
  | app f a ihf iha => simp [UnstratTerm.ren, UnstratTerm.substK, ihf, iha]
  | tt => rfl
  | flip v ih => simp [UnstratTerm.ren, UnstratTerm.substK, ih]

private theorem substK_ren_swap01 (u : UnstratTerm) (hu : ∀ ρ, u.ren ρ = u) (k : Nat) (t : UnstratTerm) :
    (t.ren (liftK k swap01)).substK (k + 1) u = t.substK k u := by
  induction t generalizing k u with
  | var i =>
      dsimp only [UnstratTerm.ren, liftK, UnstratTerm.substK]
      rcases Nat.lt_trichotomy i k with hlt | rfl | hgt
      · simp [hlt, show i ≠ k + 1 by omega, show i < k + 1 by omega, show i ≠ k by omega]
      · simp [swap01, Nat.add_comm 1]
      · obtain ⟨m, rfl⟩ : ∃ m, i = k + 1 + m := ⟨i - (k + 1), by omega⟩
        cases m with
        | zero => simp [swap01, show ¬ k + 1 < k by omega, show k < k + 1 by omega]
        | succ m =>
            have h1 : ¬ k + 1 + (m + 1) < k := by omega
            have h2 : swap01 (k + 1 + (m + 1) - k) + k = k + 2 + m := by
              rw [show k + 1 + (m + 1) - k = m + 2 by omega]; simp [swap01]; omega
            simp only [h1, ↓reduceIte, h2, show k + 2 + m ≠ k + 1 by omega, show ¬ k + 2 + m < k + 1 by omega,
              show k + 1 + (m + 1) ≠ k by omega]
            congr 1; omega
  | lam X b ih =>
      dsimp only [UnstratTerm.ren, UnstratTerm.substK]
      rw [← liftK_succ, hu Nat.succ]
      exact congrArg (UnstratTerm.lam X) (ih u hu (k + 1))
  | app f a ihf iha => simp [UnstratTerm.ren, UnstratTerm.substK, ihf u hu k, iha u hu k]
  | tt => rfl
  | flip v ih => simp [UnstratTerm.ren, UnstratTerm.substK, ih u hu k]

private theorem unstratStep_ctx_or_beta {Γ : List UnstratTy} {t t' : UnstratTerm} {A : UnstratTy}
    (ht : t.inferTy? Γ = some A) (hs : UnstratStep t t') :
    (∀ env : ∀ i : Nat, UnstratVal (Γ[i]?.getD .bit), HEq (unstratEval Γ t env) (unstratEval Γ t' env)) ∨
    ∃ C : UnstratTerm, C.inferTy? (.bit :: Γ) = some A ∧ t = C.substK 0 (.flip .tt) ∧ t' = C.substK 0 .tt := by
  induction hs generalizing Γ A with
  | beta X b a =>
      left; intro env
      simp only [UnstratTerm.inferTy?] at ht
      cases hb : b.inferTy? (X :: Γ) with
      | none => simp [hb] at ht
      | some B => cases ha : a.inferTy? Γ with
        | none => simp [hb, ha] at ht
        | some X' =>
            simp only [hb, ha, Option.map_some] at ht
            by_cases hxx : X = X'
            · subst hxx; exact unstratEval_beta hb ha env
            · simp [hxx] at ht
  | flipBit =>
      right; simp only [UnstratTerm.inferTy?, Option.some.injEq] at ht; subst ht
      exact ⟨.var 0, rfl, rfl, rfl⟩
  | @lam X b b' hbs ih =>
      simp only [UnstratTerm.inferTy?, Option.map_eq_some_iff] at ht
      obtain ⟨B, hB, rfl⟩ := ht
      rcases ih hB with hev | ⟨C, hC, rfl, rfl⟩
      · left; intro env
        refine fun_heq_of_cod_heq
          (congrArg UnstratVal ((unstratTyOf_eq_infer hB).trans
            (unstratTyOf_eq_infer (unstratStep_preserves_infer hB hbs)).symm))
          fun x => hev fun | 0 => x | n + 1 => env n
      · right
        have hC' : (C.ren swap01).inferTy? (X :: .bit :: Γ) = some B :=
          unstratInfer_ren (Γ := .bit :: X :: Γ) (Γ' := X :: .bit :: Γ) (ρ := swap01)
            (fun i T hi => by
              cases i with
              | zero => exact hi
              | succ n => cases n with | zero => exact hi | succ _ => exact hi) hC
        have h0 : liftK 0 swap01 = swap01 := funext fun i => by simp [liftK]
        refine ⟨.lam X (C.ren swap01), by simp [UnstratTerm.inferTy?, hC'], ?_, ?_⟩
        · exact congrArg (UnstratTerm.lam X) (by rw [← h0]; exact (substK_ren_swap01 _ (fun _ => rfl) 0 C).symm)
        · exact congrArg (UnstratTerm.lam X) (by rw [← h0]; exact (substK_ren_swap01 _ (fun _ => rfl) 0 C).symm)
  | @appL f f' a hfs ih =>
      simp only [UnstratTerm.inferTy?] at ht
      cases hf : f.inferTy? Γ with
      | none => simp [hf] at ht
      | some Tf => cases Tf with
        | bit => simp [hf] at ht
        | arr X Y =>
            cases ha : a.inferTy? Γ with
            | none => simp [hf, ha] at ht
            | some Ta =>
                simp only [hf, ha] at ht
                by_cases hxy : X = Ta
                · subst hxy; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht; subst ht
                  rcases ih hf with hev | ⟨C, hC, rfl, rfl⟩
                  · left; intro env
                    exact unstratEval_app_heq
                      ((unstratTyOf_eq_infer hf).trans
                        (unstratTyOf_eq_infer (unstratStep_preserves_infer hf hfs)).symm)
                      rfl (hev env) HEq.rfl
                  · right
                    have ha' : (a.ren Nat.succ).inferTy? (.bit :: Γ) = some X :=
                      unstratInfer_ren (fun _ _ h => h) ha
                    have h0 : liftK 0 Nat.succ = Nat.succ := funext fun i => by simp [liftK]
                    have hsub : ∀ u, (a.ren Nat.succ).substK 0 u = a := fun u => by
                      rw [← h0]; exact substK_ren_liftK a u 0
                    refine ⟨.app C (a.ren Nat.succ), ?_, by simp [UnstratTerm.substK, hsub],
                      by simp [UnstratTerm.substK, hsub]⟩
                    simp [UnstratTerm.inferTy?, hC, ha']
                · simp [hxy] at ht
  | @appR f a a' has ih =>
      simp only [UnstratTerm.inferTy?] at ht
      cases hf : f.inferTy? Γ with
      | none => simp [hf] at ht
      | some Tf => cases Tf with
        | bit => simp [hf] at ht
        | arr X Y =>
            cases ha : a.inferTy? Γ with
            | none => simp [hf, ha] at ht
            | some Ta =>
                simp only [hf, ha] at ht
                by_cases hxy : X = Ta
                · subst hxy; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht; subst ht
                  rcases ih ha with hev | ⟨C, hC, rfl, rfl⟩
                  · left; intro env
                    exact unstratEval_app_heq rfl
                      ((unstratTyOf_eq_infer ha).trans
                        (unstratTyOf_eq_infer (unstratStep_preserves_infer ha has)).symm)
                      HEq.rfl (hev env)
                  · right
                    have hf' : (f.ren Nat.succ).inferTy? (.bit :: Γ) = some (.arr X Y) :=
                      unstratInfer_ren (fun _ _ h => h) hf
                    have h0 : liftK 0 Nat.succ = Nat.succ := funext fun i => by simp [liftK]
                    have hsub : ∀ u, (f.ren Nat.succ).substK 0 u = f := fun u => by
                      rw [← h0]; exact substK_ren_liftK f u 0
                    refine ⟨.app (f.ren Nat.succ) C, ?_, by simp [UnstratTerm.substK, hsub],
                      by simp [UnstratTerm.substK, hsub]⟩
                    simp [UnstratTerm.inferTy?, hf', hC]
                · simp [hxy] at ht
  | @flip u u' hus ih =>
      simp only [UnstratTerm.inferTy?] at ht
      cases hu : u.inferTy? Γ with
      | none => simp [hu] at ht
      | some Tu => cases Tu with
        | arr _ _ => simp [hu] at ht
        | bit =>
            simp only [hu, Option.some.injEq] at ht; subst ht
            rcases ih hu with hev | ⟨C, hC, rfl, rfl⟩
            · left; intro env
              exact heq_of_eq (unstratEval_flip_eq
                ((unstratTyOf_eq_infer hu).trans
                  (unstratTyOf_eq_infer (unstratStep_preserves_infer hu hus)).symm)
                (hev env))
            · right
              exact ⟨.flip C, by simp [UnstratTerm.inferTy?, hC], rfl, rfl⟩

private def unstratEmptyEnv : ∀ i : Nat, UnstratVal (([][i]? : Option UnstratTy).getD .bit) :=
  fun _ => (0 : Nat)

private def unstratEvalBit (t : UnstratTerm) (ht : t.inferTy? [] = some .bit) : Nat :=
  cast (congrArg UnstratVal (unstratTyOf_eq_infer ht)) (unstratEval [] t unstratEmptyEnv)

private theorem relH_bit_eq {b : Bool} {A : UnstratTy} (hA : A = .bit)
    {pH : EvalH A} {v : UnstratVal A} (hrel : RelH b A pH v) :
    cast (congrArg UnstratVal hA) v =
      (cast (congrArg EvalH hA) pH).1 + (if (cast (congrArg EvalH hA) pH).2 && b then 1 else 0) := by
  subst hA; exact hrel

private theorem heq_bit_eq {A₁ A₂ : UnstratTy} (h₁ : A₁ = .bit) (h₂ : A₂ = .bit)
    {v₁ : UnstratVal A₁} {v₂ : UnstratVal A₂} (hv : HEq v₁ v₂) :
    cast (congrArg UnstratVal h₁) v₁ = cast (congrArg UnstratVal h₂) v₂ := by
  subst h₁; subst h₂; exact eq_of_heq hv

private theorem unstratStep_eval_drop_le_one {t t' : UnstratTerm}
    (ht : t.inferTy? [] = some .bit) (hs : UnstratStep t t') :
    unstratEvalBit t ht ≤ unstratEvalBit t' (unstratStep_preserves_infer ht hs) + 1 := by
  have ht' := unstratStep_preserves_infer ht hs
  rcases unstratStep_ctx_or_beta ht hs with hev | ⟨C, hC, rfl, rfl⟩
  · have h := heq_bit_eq (unstratTyOf_eq_infer ht) (unstratTyOf_eq_infer ht') (hev unstratEmptyEnv)
    change unstratEvalBit t ht = unstratEvalBit t' ht' at h
    omega
  · let envH : ∀ i : Nat, EvalH (([.bit] : List UnstratTy)[i]?.getD .bit) :=
      fun | 0 => (0, true) | _ + 1 => (0, false)
    let env_t : ∀ i : Nat, UnstratVal (([.bit] : List UnstratTy)[i]?.getD .bit) :=
      fun | 0 => (1 : Nat) | _ + 1 => (0 : Nat)
    let env_f : ∀ i : Nat, UnstratVal (([.bit] : List UnstratTy)[i]?.getD .bit) :=
      fun | 0 => (0 : Nat) | _ + 1 => (0 : Nat)
    have hrel_t := evalH_rel true C [.bit] envH env_t fun i => by cases i with | zero => rfl | succ _ => rfl
    have hrel_f := evalH_rel false C [.bit] envH env_f fun i => by cases i with | zero => rfl | succ _ => rfl
    have hsub_t := unstratEval_substK_heq C [.bit] 0 (.flip .tt) env_t unstratEmptyEnv rfl
      (fun _ h => by omega) HEq.rfl (fun i hi => by cases i with | zero => omega | succ _ => rfl)
    have hsub_f := unstratEval_substK_heq C [.bit] 0 .tt env_f unstratEmptyEnv rfl
      (fun _ h => by omega) HEq.rfl (fun i hi => by cases i with | zero => omega | succ _ => rfl)
    have hc_ty := unstratTyOf_eq_infer hC
    have ht1 : unstratEvalBit (C.substK 0 (.flip .tt)) ht =
        (cast (congrArg EvalH hc_ty) (evalH [.bit] C envH)).1 +
          (if (cast (congrArg EvalH hc_ty) (evalH [.bit] C envH)).2 && true then 1 else 0) :=
      (heq_bit_eq (unstratTyOf_eq_infer ht) hc_ty hsub_t).trans (relH_bit_eq hc_ty hrel_t)
    have ht2 : unstratEvalBit (C.substK 0 .tt) ht' =
        (cast (congrArg EvalH hc_ty) (evalH [.bit] C envH)).1 +
          (if (cast (congrArg EvalH hc_ty) (evalH [.bit] C envH)).2 && false then 1 else 0) :=
      (heq_bit_eq (unstratTyOf_eq_infer ht') hc_ty hsub_f).trans (relH_bit_eq hc_ty hrel_f)
    rw [ht1, ht2]
    cases (cast (congrArg EvalH hc_ty) (evalH [.bit] C envH)).2 <;> simp

private theorem unstrat_closed_nf_shape :
    ∀ {u : UnstratTerm} {A : UnstratTy}, u.inferTy? [] = some A → IsUnstratNormal u →
      (∃ X b, u = .lam X b) ∨ u = .tt
  | .var _, _, ht, _ => by simp [UnstratTerm.inferTy?] at ht
  | .lam X b, _, _, _ => .inl ⟨X, b, rfl⟩
  | .app f a, _, ht, hnf => by
      simp only [UnstratTerm.inferTy?] at ht
      cases hf : f.inferTy? [] with
      | none => simp [hf] at ht
      | some Tf => cases Tf with
        | bit => simp [hf] at ht
        | arr _ _ =>
            rcases unstrat_closed_nf_shape hf (fun _ hs => hnf _ (.appL hs)) with ⟨X, b, rfl⟩ | rfl
            · exact False.elim (hnf _ (.beta X b a))
            · simp [UnstratTerm.inferTy?] at hf
  | .tt, _, _, _ => .inr rfl
  | .flip v, _, ht, hnf => by
      simp only [UnstratTerm.inferTy?] at ht
      cases hv : v.inferTy? [] with
      | none => simp [hv] at ht
      | some Tv => cases Tv with
        | arr _ _ => simp [hv] at ht
        | bit =>
            rcases unstrat_closed_nf_shape hv (fun _ hs => hnf _ (.flip hs)) with ⟨X, b, rfl⟩ | rfl
            · simp [UnstratTerm.inferTy?] at hv
            · exact False.elim (hnf _ .flipBit)

private theorem unstrat_normal_bit_eq_tt {u : UnstratTerm}
    (ht : u.inferTy? [] = some .bit) (hnf : IsUnstratNormal u) : u = .tt := by
  rcases unstrat_closed_nf_shape ht hnf with ⟨_, _, rfl⟩ | rfl
  · simp [UnstratTerm.inferTy?] at ht
  · rfl

private theorem unstratStepsN_eval_bound :
    ∀ {t u : UnstratTerm} {m : Nat} (ht : t.inferTy? [] = some .bit),
      UnstratStepsN t m u → IsUnstratNormal u → u = .tt ∧ unstratEvalBit t ht ≤ m
  | t, _, 0, ht, .refl _, hnf => by
      have hu := unstrat_normal_bit_eq_tt ht hnf
      refine ⟨hu, ?_⟩
      subst hu; dsimp only [unstratEvalBit, unstratEval]; exact Nat.zero_le _
  | t, u, _ + 1, ht, .step hs hrest, hnf => by
      have ht' := unstratStep_preserves_infer ht hs
      obtain ⟨hu, hbd⟩ := unstratStepsN_eval_bound ht' hrest hnf
      have h1 := unstratStep_eval_drop_le_one ht hs
      exact ⟨hu, by omega⟩

/-- Closed simply-typed contraction combinator `(bit → bit) → (bit → bit)` of AST size `7`. -/
def unstratTwoBit : UnstratTerm :=
  .lam (.arr .bit .bit) (.lam .bit (.app (.var 1) (.app (.var 1) (.var 0))))

/-- Closed bit-flip successor `bit → bit` of AST size `3`. -/
def unstratSucc : UnstratTerm := .lam .bit (.flip (.var 0))

/-- Iterated exponential-size witness family `two^n succ` of linear AST size `8n + 3`. -/
def unstratIterDup : Nat → UnstratTerm
  | 0 => unstratSucc
  | n + 1 => .app unstratTwoBit (unstratIterDup n)

/-- Closed `UnstratTerm` of type `bit` and size `8n + 5` forcing `>= 2^n` reduction steps. -/
def unstratExpTerm (n : Nat) : UnstratTerm := .app (unstratIterDup n) .tt

private theorem unstratIterDup_size (n : Nat) : (unstratIterDup n).size = 8 * n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [unstratIterDup, UnstratTerm.size]
      rw [ih, show unstratTwoBit.size = 7 from rfl]; omega

private theorem unstratIterDup_infer (n : Nat) (Γ : List UnstratTy) :
    (unstratIterDup n).inferTy? Γ = some (.arr .bit .bit) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unstratIterDup, unstratTwoBit, UnstratTerm.inferTy?, ih]

private theorem unstratExpTerm_infer (n : Nat) : (unstratExpTerm n).inferTy? [] = some .bit := by
  simp [unstratExpTerm, UnstratTerm.inferTy?, unstratIterDup_infer n]

private theorem unstratIterDup_ren (n : Nat) (ρ : Nat → Nat) : (unstratIterDup n).ren ρ = unstratIterDup n := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih => simp [unstratIterDup, unstratTwoBit, UnstratTerm.ren, ih]

private theorem unstratIterDup_substK (n k : Nat) (a : UnstratTerm) :
    (unstratIterDup n).substK k a = unstratIterDup n := by
  induction n generalizing k a with
  | zero =>
      dsimp only [unstratIterDup, unstratSucc, UnstratTerm.substK]
      simp [show 0 < k + 1 by omega]
  | succ n ih =>
      have htwo : unstratTwoBit.substK k a = unstratTwoBit := by
        dsimp only [unstratTwoBit, UnstratTerm.substK]
        simp [show 1 < k + 2 by omega, show 0 < k + 2 by omega]
      simp only [unstratIterDup, UnstratTerm.substK, ih, htwo]

private def evalArrBit (t : UnstratTerm) (ht : t.inferTy? [] = some (.arr .bit .bit)) : Nat → Nat :=
  cast (congrArg UnstratVal (unstratTyOf_eq_infer ht)) (unstratEval [] t unstratEmptyEnv)

private theorem evalArrBit_two (f : UnstratTerm) (hf : f.inferTy? [] = some (.arr .bit .bit))
    (h2 : (UnstratTerm.app unstratTwoBit f).inferTy? [] = some (.arr .bit .bit)) :
    evalArrBit (.app unstratTwoBit f) h2 = fun x => evalArrBit f hf (evalArrBit f hf x) :=
  eq_of_cast_heq (congrArg UnstratVal (unstratTyOf_eq_infer h2)) rfl
    (unstratApply_arr_heq rfl (unstratTyOf_eq_infer hf) _ _)

private theorem unstratIterDup_eval (n : Nat) :
    evalArrBit (unstratIterDup n) (unstratIterDup_infer n []) = fun x => x + 2 ^ n := by
  induction n with
  | zero => funext x; rfl
  | succ n ih =>
      change evalArrBit (.app unstratTwoBit (unstratIterDup n)) (unstratIterDup_infer (n + 1) []) = _
      rw [evalArrBit_two (unstratIterDup n) (unstratIterDup_infer n []) (unstratIterDup_infer (n + 1) []), ih]
      funext x; simp only [Nat.pow_succ]; omega

private theorem unstratExpTerm_eval (n : Nat) :
    unstratEvalBit (unstratExpTerm n) (unstratExpTerm_infer n) = 2 ^ n := by
  have hstep : ∀ (f : UnstratTerm) (hf : f.inferTy? [] = some (.arr .bit .bit))
      (happ : (UnstratTerm.app f .tt).inferTy? [] = some .bit),
      unstratEvalBit (.app f .tt) happ = evalArrBit f hf 0 := fun f hf happ =>
    eq_of_cast_heq (congrArg UnstratVal (unstratTyOf_eq_infer happ)) rfl
      (unstratApply_arr_heq (unstratTyOf_eq_infer hf) rfl _ _)
  change unstratEvalBit (.app (unstratIterDup n) .tt) (unstratExpTerm_infer n) = 2 ^ n
  rw [hstep (unstratIterDup n) (unstratIterDup_infer n []) (unstratExpTerm_infer n),
    unstratIterDup_eval n]
  dsimp only; omega

private inductive UnstratSteps : UnstratTerm → UnstratTerm → Prop where
  | refl (t : UnstratTerm) : UnstratSteps t t
  | step {t u v : UnstratTerm} : UnstratStep t u → UnstratSteps u v → UnstratSteps t v

private theorem unstratSteps_trans {a b c : UnstratTerm} (h1 : UnstratSteps a b) (h2 : UnstratSteps b c) :
    UnstratSteps a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

private theorem unstratSteps_appL {f f' a : UnstratTerm} (h : UnstratSteps f f') :
    UnstratSteps (.app f a) (.app f' a) := by
  induction h with | refl => exact .refl _ | step s _ ih => exact .step (.appL s) ih

private theorem unstratSteps_appR {f a a' : UnstratTerm} (h : UnstratSteps a a') :
    UnstratSteps (.app f a) (.app f a') := by
  induction h with | refl => exact .refl _ | step s _ ih => exact .step (.appR s) ih

private theorem unstratSteps_flip {u u' : UnstratTerm} (h : UnstratSteps u u') :
    UnstratSteps (.flip u) (.flip u') := by
  induction h with | refl => exact .refl _ | step s _ ih => exact .step (.flip s) ih

private theorem unstratSteps_to_n {a b : UnstratTerm} (h : UnstratSteps a b) : ∃ m, UnstratStepsN a m b := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | step s _ ih => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, .step s hm⟩

private def iterFlip : Nat → UnstratTerm → UnstratTerm
  | 0, x => x
  | k + 1, x => .flip (iterFlip k x)

private theorem iterFlip_add (a b : Nat) (x : UnstratTerm) :
    iterFlip a (iterFlip b x) = iterFlip (a + b) x := by
  induction a with | zero => simp [iterFlip] | succ a ih => simp [iterFlip, ih, Nat.succ_add]

private theorem unstratSteps_app_iterDup (n : Nat) :
    ∀ x : UnstratTerm, UnstratSteps (.app (unstratIterDup n) x) (iterFlip (2 ^ n) x) := by
  induction n with
  | zero =>
      intro x
      exact .step (.beta .bit (.flip (.var 0)) x) (.refl _)
  | succ n ih =>
      intro x
      have h1 : UnstratSteps (.app (.app unstratTwoBit (unstratIterDup n)) x)
          (.app (.lam .bit (.app (unstratIterDup n) (.app (unstratIterDup n) (.var 0)))) x) := by
        refine unstratSteps_appL (.step (.beta (.arr .bit .bit) _ (unstratIterDup n)) ?_)
        simp [UnstratTerm.substK, unstratIterDup_ren]
        exact .refl _
      have h2 : UnstratSteps
          (.app (.lam .bit (.app (unstratIterDup n) (.app (unstratIterDup n) (.var 0)))) x)
          (.app (unstratIterDup n) (.app (unstratIterDup n) x)) := by
        refine .step (.beta .bit _ x) ?_
        simp only [UnstratTerm.substK, unstratIterDup_substK]
        exact .refl _
      have h3 : UnstratSteps (.app (unstratIterDup n) (.app (unstratIterDup n) x))
          (.app (unstratIterDup n) (iterFlip (2 ^ n) x)) := unstratSteps_appR (ih x)
      have h4 : UnstratSteps (.app (unstratIterDup n) (iterFlip (2 ^ n) x))
          (iterFlip (2 ^ n) (iterFlip (2 ^ n) x)) := ih _
      rw [iterFlip_add, show 2 ^ n + 2 ^ n = 2 ^ (n + 1) by rw [Nat.pow_succ]; omega] at h4
      exact unstratSteps_trans h1 (unstratSteps_trans h2 (unstratSteps_trans h3 h4))

private theorem unstratSteps_iterFlip_tt (k : Nat) : UnstratSteps (iterFlip k .tt) .tt := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact unstratSteps_trans (unstratSteps_flip ih) (.step .flipBit (.refl _))

/-- Explicit linear-size (`8n + 5`), simply-typed unstratified witnesses whose every
normalization sequence takes at least `2^n` steps (while normalizing to `tt`). -/
theorem unstrat_exp_blowup (n : Nat) :
    (unstratExpTerm n).inferTy? [] = some .bit ∧
    (unstratExpTerm n).size ≤ 8 * n + 5 ∧
    (∃ m, UnstratStepsN (unstratExpTerm n) m .tt) ∧
    (∀ m u, UnstratStepsN (unstratExpTerm n) m u → IsUnstratNormal u → u = .tt ∧ 2 ^ n ≤ m) := by
  refine ⟨unstratExpTerm_infer n, by simp [unstratExpTerm, UnstratTerm.size, unstratIterDup_size n], ?_, ?_⟩
  · exact unstratSteps_to_n (unstratSteps_trans (unstratSteps_app_iterDup n .tt) (unstratSteps_iterFlip_tt (2 ^ n)))
  · intro m u hm hnf
    obtain ⟨hu, hbd⟩ := unstratStepsN_eval_bound (unstratExpTerm_infer n) hm hnf
    rw [unstratExpTerm_eval n] at hbd
    exact ⟨hu, hbd⟩

/-- Quantitative separation: fixed-depth DLAL normalizes in polynomial time
`(fullSize t + 2) ^ (2 ^ (d + 1))`, whereas dropping paragraph stratification to contractible
simply-typed arrows allows linear-size witnesses (`<= 8n + 5`) with exponential (`>= 2^n`)
lower bounds on every normalization path. -/
theorem dlal_fixed_depth_vs_unstratified (d : Nat) :
    (∀ {t : DLALTerm} {A : DLALType}, HasDLALType [] [] t A → boxDepth t ≤ d →
      ∃ nf n, DLALStepsN t n nf ∧ IsDLALNormal nf ∧ n ≤ (fullSize t + 2) ^ (2 ^ (d + 1))) ∧
    (∀ n, ∃ t : UnstratTerm,
      t.inferTy? [] = some .bit ∧ t.size ≤ 8 * n + 5 ∧
      (∃ m, UnstratStepsN t m .tt) ∧
      ∀ m u, UnstratStepsN t m u → IsUnstratNormal u → u = .tt ∧ 2 ^ n ≤ m) := by
  refine ⟨fun ht hbd => ?_, fun n => ⟨unstratExpTerm n, unstrat_exp_blowup n⟩⟩
  obtain ⟨nf, m, hs, hnf, _, hle⟩ := dlal_poly_normalization ht
  exact ⟨nf, m, hs, hnf,
    Nat.le_trans hle (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))⟩

end PNP.DualLightAffineLogic
