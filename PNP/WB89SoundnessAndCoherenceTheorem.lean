/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WB89QualifiedTypesAndPredCore
import PNP.WB89DictionaryElaborationCore

/-!
# Type Preservation, Coherence, & Overlapping-Instance Sharpness (Wadler & Blott 1989)

This module proves the three flagship theorems of Philip Wadler and Stephen Blott's POPL '89
landmark (*How to make ad-hoc polymorphism less ad hoc*, pp. 60–76,
`doi:10.1145/75277.75283`):

1. **Flagship Theorem 1 — Type Preservation & Target Safety of Dictionary Elaboration
   (`wb89_elab_type_preservation`, `wb89_elab_soundness`):**
   Every dictionary-passing elaboration `E ; P ; Γ ⊢_k e : τ ⇝ t` under a well-formed,
   head-covering class environment and well-typed instance dictionary implementations produces a
   well-typed target expression `⟦P, Γ⟧ ; k ⊢ t : ⟦τ⟧`. Consequently, closed elaborated source
   programs satisfy full call-by-value Progress and Preservation and can never get stuck.
2. **Flagship Theorem 2 — Coherence Under Non-Overlapping Instances (`wb89_entails_coherence`,
   `wb89_coherence_theorem`, `wb89_closed_bool_coherence`, `wb89_closed_int_coherence`):**
   Using a Reynolds-style binary logical relation (`ValRel`, `ExprRel`) indexed by target types
   with partial-equivalence relations (`IsValPER`) at universal quantifiers—and proving its
   Fundamental Theorem (`target_fundamental`) together with strong termination
   (`target_terminates`)—we prove that under a coherent class environment (`CoherentClassEnv`:
   well-formed acyclic superclasses, head-variable coverage, non-overlapping instances, and
   superclass-dictionary coherence), any two dictionary-passing elaborations of the same source
   program are semantically equivalent (`ExprRel`), and any two elaborations of a closed ground
   (`Bool` or `Int`) program evaluate to the exact same observable literal value. We also prove
   syntactic uniqueness (`instOnly_unique`) for instance-only derivations.
3. **Flagship Theorem 3 — Overlapping-Instance Incoherence Sharpness & Executable Polymorphic
   Witnesses (`wb89_overlapping_incoherence_sharpness`, `wb89_polymorphic_eq_witnesses`):**
   - Exhibits concrete overlapping `Eq` (`Eq Int` vs. blanket `Eq a`) and `Show` (`Show Int`
     vs. blanket `Show a`) environments violating `NonOverlapping` while preserving
     `WellFormedClassEnv`, `HeadCoversVars`, and `WellTypedInstEnv`, together with closed source
     programs admitting two valid elaborations that evaluate (by kernel-checked `rfl` via
     `evalSteps`) to distinct observable values (`true ≠ false` and `1 ≠ 2`).
   - Builds the standard coherent `Eq`/`Ord`/`Show` environment (`stdClassEnv`, `stdInstEnv`),
     proves `CoherentClassEnv stdClassEnv stdInstEnv`, and verifies polymorphic `Eq Int`,
     `Eq Bool`, `Eq (List Int)`, `Eq (List Bool)`, `Eq (Int × Bool)`, polymorphic `letPoly`,
     and `Ord Int → Eq Int` superclass-diamond coherence witnesses via `rfl`.

## Prior Art Credit

The type-preservation and coherence theorems for dictionary-passing elaboration stem from Wadler
and Blott (1989), Jones (1994), and Hall–Hammond–Peyton Jones–Wadler (1996). Binary logical
relations for System F follow Reynolds (1983) and Wadler (1989). Prior mechanizations of
type-class elaboration and coherence include Bottu et al. (2017/2019) and Coq/Rocq, Agda, and
Lean typeclass libraries.
-/

namespace PNP.WB89SoundnessAndCoherenceTheorem

open PNP.WB89QualifiedTypesAndPredCore
open PNP.WB89DictionaryElaborationCore

/-! ### Section 1: Flagship Theorem 1 — Type Preservation & Target Safety of Elaboration -/

/-- If `bvar i` occurs in `pat` and `instTy args pat` is scoped in `k`, then `args[i]` is scoped
in `k`. -/
theorem tyBVarScoped_of_instTy_occurs {pat : Ty} {i k : Nat} {args : List Ty}
    (hocc : OccursBVar i pat) (hi : i < args.length)
    (hs : TyBVarScoped k (instTy args pat)) :
    TyBVarScoped k args[i] := by
  induction pat with
  | bvar j =>
    have hj : j = i := hocc
    subst hj
    simpa [instTy, substBVar, instSubst, hi] using hs
  | tvar _ | tInt | tBool | tUnit => exact False.elim hocc
  | tArr _ _ iha ihb =>
    rcases hocc with ha | hb
    · exact iha ha hs.1
    · exact ihb hb hs.2
  | tPair _ _ iha ihb =>
    rcases hocc with ha | hb
    · exact iha ha hs.1
    · exact ihb hb hs.2
  | tList _ iha => exact iha hocc hs

/-- Identity renaming on target expressions is the identity function. -/
theorem renExprTy_id (e : TargetExpr) : renExprTy id e = e := by
  induction e with
  | litInt _ | litBool _ | litUnit | var _ => rfl
  | lam _ _ _ ih => simp [renExprTy, renTargetTy_id, ih]
  | app _ _ ih1 ih2 => simp [renExprTy, ih1, ih2]
  | tLam _ ih => simp [renExprTy, upRen_id, ih]
  | tApp _ _ ih => simp [renExprTy, renTargetTy_id, ih]
  | letE _ _ _ ih1 ih2 => simp [renExprTy, ih1, ih2]
  | ifE _ _ _ ih1 ih2 ih3 => simp [renExprTy, ih1, ih2, ih3]
  | pair _ _ ih1 ih2 => simp [renExprTy, ih1, ih2]
  | fst _ ih => simp [renExprTy, ih]
  | snd _ ih => simp [renExprTy, ih]
  | nil _ => simp [renExprTy, renTargetTy_id]
  | cons _ _ ih1 ih2 => simp [renExprTy, ih1, ih2]
  | listRec _ _ _ _ _ ih1 ih2 ih3 => simp [renExprTy, renTargetTy_id, ih1, ih2, ih3]
  | binOp _ _ _ ih1 ih2 => simp [renExprTy, ih1, ih2]
  | unOp _ _ ih => simp [renExprTy, ih]

mutual

/-- Type preservation of dictionary elaboration for single constraint entailment derivations. -/
theorem elabEntails_typed {E : ClassEnv} {instEnv : InstDictEnv E}
    (hwf : WellFormedClassEnv E) (hcov : HeadCoversVars E) (hwt : WellTypedInstEnv E instEnv)
    {P : List Pred} {Γ : SrcCtx} {k : Nat} :
    ∀ {π : Pred} (d : EntailsDeriv E P π), PredScoped k π →
    TargetTyping (transEnv E P Γ) k (elabEntails instEnv d) (dictTy E π)
  | _, .byAssump i π hi, _ => .var (lookupTargetCtx_transEnv_dict E P Γ hi)
  | _, .bySuper c₁ c₂ τ j hsup d₀, hπ => by
    have hd₀ := elabEntails_typed hwf hcov hwt (Γ := Γ) d₀ hπ
    unfold ClassEnv.superclassesOf at hsup
    cases hfc : E.findClass c₁ with
    | none => simp [hfc] at hsup
    | some cd =>
      simp only [hfc] at hsup
      rw [dictTy_unfold hwf hfc τ] at hd₀
      have hlt : j < cd.superclasses.length := by
        cases hdec : decide (j < cd.superclasses.length) with
        | true => exact of_decide_eq_true hdec
        | false =>
          rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hdec))] at hsup
          simp at hsup
      have hget : (cd.superclasses.map (fun s => dictTy E ⟨s, τ⟩) ++
          cd.methods.map (fun (_, mty) => transTy (instTy [τ] mty)))[j]? =
          some (dictTy E ⟨c₂, τ⟩) := by
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map, hsup]; rfl
      exact targetTyping_dictProj j hd₀ hget
  | _, .byInst inst hmem args hlen subs, hπ => by
    have hargs_sc : ∀ t, t ∈ args → TyBVarScoped k t := by
      intro t ht
      rcases List.getElem_of_mem ht with ⟨i, hi, rfl⟩
      exact tyBVarScoped_of_instTy_occurs (hcov inst hmem i (by omega)) hi hπ
    have hctx_sc : ∀ q, q ∈ inst.context.map (instPred args) → PredScoped k q := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p₀, hp₀, rfl⟩
      have hwf_p := ((hwf.insts_wf inst hmem).2.2 p₀ hp₀).1
      exact tyBVarScoped_instTy hargs_sc (tyBVarScoped_mono (by omega) hwf_p)
    have hsubs := elabEntailsList_typed hwf hcov hwt (Γ := Γ) subs hctx_sc
    have himpl0 : TargetTyping [] 0 (instEnv.impl inst) (instDictTy E inst) := hwt inst hmem
    have himpl_k : TargetTyping (transEnv E P Γ) k (instEnv.impl inst) (instDictTy E inst) := by
      have hren := targetTyping_renTy himpl0 (k₂ := k) (r := id)
        (fun _ hi => absurd hi (Nat.not_lt_zero _))
      rw [renExprTy_id, renTargetTy_id] at hren
      exact targetTyping_weaken hren (fun _ _ h => by simp [renTargetCtx, lookupTargetCtx] at h)
    have himpl_w : TargetTyping (transEnv E P Γ) k (instEnv.impl inst)
        (wrapForall (args.map transTy).length
          (wrapArrows (inst.context.map (dictTy E)) (dictTy E ⟨inst.cls, inst.headTy⟩))) := by
      simpa [instDictTy, hlen] using himpl_k
    have htapp := targetTyping_applyTArgs himpl_w (fun A hA => by
      rcases List.mem_map.mp hA with ⟨t, ht, rfl⟩
      exact targetTyScoped_transTy (hargs_sc t ht))
    rw [instTargetTy, substTargetTy_wrapArrows] at htapp
    have hhead : substTargetTy (instTargetSubst (args.map transTy))
        (dictTy E ⟨inst.cls, inst.headTy⟩) =
        dictTy E ⟨inst.cls, instTy args inst.headTy⟩ := by
      simpa [instPred, instTargetTy] using (dictTy_inst hwf args ⟨inst.cls, inst.headTy⟩).symm
    have hargs_ty : (inst.context.map (dictTy E)).map
        (substTargetTy (instTargetSubst (args.map transTy))) =
        (inst.context.map (instPred args)).map (dictTy E) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _; simp only [Function.comp_apply]; exact (dictTy_inst hwf args p).symm
    rw [hhead, hargs_ty] at htapp
    refine targetTyping_applyArgs htapp (by simp [hsubs.1]) ?_
    intro i e A he hA
    rw [List.getElem?_map] at hA
    cases hq : (inst.context.map (instPred args))[i]? with
    | none => simp [hq] at hA
    | some q =>
      simp only [hq, Option.map_some, Option.some.injEq] at hA; subst hA
      exact hsubs.2 i e q he hq

/-- Type preservation of dictionary elaboration for lists of constraint entailment derivations. -/
theorem elabEntailsList_typed {E : ClassEnv} {instEnv : InstDictEnv E}
    (hwf : WellFormedClassEnv E) (hcov : HeadCoversVars E) (hwt : WellTypedInstEnv E instEnv)
    {P : List Pred} {Γ : SrcCtx} {k : Nat} :
    ∀ {Q : List Pred} (ds : EntailsListDeriv E P Q), (∀ q, q ∈ Q → PredScoped k q) →
    (elabEntailsList instEnv ds).length = Q.length ∧
    ∀ (i : Nat) (e : TargetExpr) (q : Pred),
      (elabEntailsList instEnv ds)[i]? = some e → Q[i]? = some q →
      TargetTyping (transEnv E P Γ) k e (dictTy E q)
  | _, .nil, _ => ⟨rfl, fun _ _ _ he _ => by simp [elabEntailsList] at he⟩
  | _, .cons hd tl, hQ => by
    have hhd := elabEntails_typed hwf hcov hwt (Γ := Γ) hd (hQ _ (by simp))
    have htl := elabEntailsList_typed hwf hcov hwt (Γ := Γ) tl (fun q hq => hQ q (by simp [hq]))
    refine ⟨by simp [elabEntailsList, htl.1], ?_⟩
    intro i e q he hq
    cases i with
    | zero =>
      simp only [elabEntailsList, List.getElem?_cons_zero, Option.some.injEq] at he hq
      subst he; subst hq; exact hhd
    | succ i' =>
      exact htl.2 i' e q (by simpa [elabEntailsList] using he) (by simpa using hq)

end

/-- **Flagship Theorem 1 (Type Preservation of Wadler–Blott Dictionary Elaboration):**
Every source dictionary-passing elaboration `E ; P ; Γ ⊢_k e : τ ⇝ t` under a well-formed,
head-covering class environment and well-typed instance implementations elaborates to a
well-typed target expression `⟦P, Γ⟧ ; k ⊢ t : ⟦τ⟧`. -/
theorem wb89_elab_type_preservation {E : ClassEnv} {instEnv : InstDictEnv E}
    (hwf : WellFormedClassEnv E) (hcov : HeadCoversVars E) (hwt : WellTypedInstEnv E instEnv)
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ : Ty} {t : TargetExpr}
    (h : Elab E instEnv P Γ k e τ t)
    (hΓ : ∀ x σ, lookupSrcCtx Γ x = some σ → SchemeScoped k σ) :
    TargetTyping (transEnv E P Γ) k t (transTy τ) := by
  induction h with
  | litInt n => exact .litInt n
  | litBool b => exact .litBool b
  | litUnit => exact .litUnit
  | @var P Γ k x σ args hlook hlen hargs ds =>
    have hσ : SchemeScoped k σ := hΓ x σ hlook
    have hvar : TargetTyping (transEnv E P Γ) k (.var (.src x)) (transScheme E σ) :=
      .var (by rw [lookupTargetCtx_transEnv_src, hlook]; rfl)
    have hvar_w : TargetTyping (transEnv E P Γ) k (.var (.src x))
        (wrapForall (args.map transTy).length
          (wrapArrows (σ.qual.preds.map (dictTy E)) (transTy σ.qual.ty))) := by
      simpa [transScheme, hlen] using hvar
    have htapp := targetTyping_applyTArgs hvar_w (fun A hA => by
      rcases List.mem_map.mp hA with ⟨t, ht, rfl⟩
      exact targetTyScoped_transTy (hargs t ht))
    rw [instTargetTy, substTargetTy_wrapArrows] at htapp
    have hret : substTargetTy (instTargetSubst (args.map transTy)) (transTy σ.qual.ty) =
        transTy (instTy args σ.qual.ty) := by
      simpa [instTargetTy] using (transTy_instTy args σ.qual.ty).symm
    have hpreds_ty : (σ.qual.preds.map (dictTy E)).map
        (substTargetTy (instTargetSubst (args.map transTy))) =
        (σ.qual.preds.map (instPred args)).map (dictTy E) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _; simp only [Function.comp_apply]; exact (dictTy_inst hwf args p).symm
    rw [hret, hpreds_ty] at htapp
    have hds := elabEntailsList_typed hwf hcov hwt (Γ := Γ) ds (fun q hq => by
      rcases List.mem_map.mp hq with ⟨p₀, hp₀, rfl⟩
      exact tyBVarScoped_instTy hargs (hlen.symm ▸ hσ.1 p₀ hp₀))
    refine targetTyping_applyArgs htapp (by simp [hds.1]) ?_
    intro i e' A he' hA
    rw [List.getElem?_map] at hA
    cases hq : (σ.qual.preds.map (instPred args))[i]? with
    | none => simp [hq] at hA
    | some q =>
      simp only [hq, Option.map_some, Option.some.injEq] at hA; subst hA
      exact hds.2 i e' q he' hq
  | @method P Γ k c m τ mty mIdx hmeth hτ d =>
    have hd := elabEntails_typed hwf hcov hwt (Γ := Γ) d hτ
    rcases ClassEnv.findMethodWithIdx_spec hmeth with ⟨cd, hfc, hget⟩
    have hsup_len : (E.superclassesOf c).length = cd.superclasses.length := by
      simp [ClassEnv.superclassesOf, hfc]
    rw [dictTy_unfold hwf hfc τ] at hd
    rw [hsup_len]
    apply targetTyping_dictProj (cd.superclasses.length + mIdx) hd
    rw [List.getElem?_append_right (by simp), List.length_map,
      Nat.add_sub_cancel_left, List.getElem?_map, hget]
    rfl
  | @lam P Γ k x argTy resTy body tbody harg _ ih =>
    refine .lam (targetTyScoped_transTy harg) ?_
    have hbody := ih (fun y σ hy => by
      simp only [lookupSrcCtx] at hy
      by_cases hxy : (x == y) = true
      · simp only [hxy, ite_true, Option.some.injEq] at hy; subst hy
        exact ⟨fun _ hp => by simp [monoScheme] at hp, by simpa [monoScheme] using harg⟩
      · simp only [hxy, Bool.false_eq_true, ite_false] at hy; exact hΓ y σ hy)
    exact targetTyping_weaken hbody (fun v A hv => by
      simpa [transScheme_mono] using lookupTargetCtx_transEnv_cons_src E P Γ x (monoScheme argTy) v A hv)
  | app _ _ ihf iha => exact .app (ihf hΓ) (iha hΓ)
  | @letPoly P Γ k x σ rhs body τ trhs tbody hσ _ _ ihr ihb =>
    refine .letE (T₁ := transScheme E σ) ?_ ?_
    · apply targetTyping_wrapTLam σ.arity
      rw [liftTargetCtx_transEnv hwf]
      apply targetTyping_wrapDictLams hwf P.length σ.qual.preds hσ.1
      · intro j hj
        unfold transEnv
        rw [lookupTargetCtx_append, lookupTargetCtx_dictEnv]
        have hnot : (P.map (liftPred σ.arity))[j - 0]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp only [Nat.zero_le, ite_true, hnot, Option.map_none]
        exact lookupTargetCtx_srcEnv_dict E _ j
      · have hr := ihr (fun y σ' hy => by
          rw [lookupSrcCtx_lift] at hy
          cases hl : lookupSrcCtx Γ y with
          | none => simp [hl] at hy
          | some σ₀ =>
            simp only [hl, Option.map_some, Option.some.injEq] at hy; subst hy
            exact schemeScoped_liftScheme (hΓ y σ₀ hl))
        exact targetTyping_weaken hr (lookupTargetCtx_transEnv_letRhs E σ.arity P σ.qual.preds Γ)
    · have hb := ihb (fun y σ' hy => by
        simp only [lookupSrcCtx] at hy
        by_cases hxy : (x == y) = true
        · simp only [hxy, ite_true, Option.some.injEq] at hy; subst hy; exact hσ
        · simp only [hxy, Bool.false_eq_true, ite_false] at hy; exact hΓ y σ' hy)
      exact targetTyping_weaken hb (lookupTargetCtx_transEnv_cons_src E P Γ x σ)
  | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hΓ) (iht hΓ) (ihf hΓ)
  | pair _ _ iha ihb => exact .pair (iha hΓ) (ihb hΓ)
  | fst _ ih => exact .fst (ih hΓ)
  | snd _ ih => exact .snd (ih hΓ)
  | nil hτ => exact .nil (targetTyScoped_transTy hτ)
  | cons _ _ ihh iht => exact .cons (ihh hΓ) (iht hΓ)
  | listRec ha hr _ _ _ ihs ihn ihc =>
    exact .listRec (targetTyScoped_transTy ha) (targetTyScoped_transTy hr)
      (ihs hΓ) (ihn hΓ) (ihc hΓ)
  | binOp _ _ ihl ihr => exact .binOp (ihl hΓ) (ihr hΓ)
  | unOp _ ih => exact .unOp (ih hΓ)

/-- **Flagship Theorem 1 Corollary (End-to-End Elaboration Soundness & Target Type Safety):**
Every closed source program `E ; [] ; [] ⊢_0 e : τ ⇝ t` elaborates to a closed well-typed
target term `[] ; 0 ⊢ t : ⟦τ⟧` whose call-by-value execution can never get stuck. -/
theorem wb89_elab_soundness {E : ClassEnv} {instEnv : InstDictEnv E}
    (hwf : WellFormedClassEnv E) (hcov : HeadCoversVars E) (hwt : WellTypedInstEnv E instEnv)
    {e : SrcExpr} {τ : Ty} {t : TargetExpr}
    (h : Elab E instEnv [] [] 0 e τ t) :
    TargetTyping [] 0 t (transTy τ) ∧
    ∀ t', TStepStar t t' →
      TargetTyping [] 0 t' (transTy τ) ∧ (IsVal t' ∨ ∃ t'', TStep t' t'') := by
  have ht : TargetTyping [] 0 t (transTy τ) :=
    wb89_elab_type_preservation hwf hcov hwt h (fun _ _ hl => by simp [lookupSrcCtx] at hl)
  exact ⟨ht, fun t' hstar => target_type_safety ht hstar⟩

/-! ### Section 2: Reynolds Binary Logical Relation (`ValRel`, `ExprRel`) & Fundamental Theorem -/

/-- Binary relation on target expressions. -/
abbrev Rel : Type := TargetExpr → TargetExpr → Prop

/-- A value partial equivalence relation (`IsValPER R`): every related pair consists of closed
CBV values, and `R` is symmetric and transitive. -/
structure IsValPER (R : Rel) : Prop where
  -- Left-related expressions are CBV values.
  valL : ∀ v₁ v₂, R v₁ v₂ → IsVal v₁
  -- Right-related expressions are CBV values.
  valR : ∀ v₁ v₂, R v₁ v₂ → IsVal v₂
  -- Left-related expressions are closed.
  closedL : ∀ v₁ v₂, R v₁ v₂ → ExprClosed v₁
  -- Right-related expressions are closed.
  closedR : ∀ v₁ v₂, R v₁ v₂ → ExprClosed v₂
  -- Symmetry of `R`.
  symm : ∀ v₁ v₂, R v₁ v₂ → R v₂ v₁
  -- Transitivity of `R`.
  trans : ∀ v₁ v₂ v₃, R v₁ v₂ → R v₂ v₃ → R v₁ v₃

/-- Expression relation lifting a value relation `R` via CBV evaluation to related values. -/
def ExprRel (R : Rel) (e₁ e₂ : TargetExpr) : Prop :=
  ∃ v₁ v₂, TStepStar e₁ v₁ ∧ TStepStar e₂ v₂ ∧ R v₁ v₂

/-- Lift a value relation `R` inductively to closed target list values. -/
inductive ListValRel (R : Rel) : TargetExpr → TargetExpr → Prop where
  | nil (A₁ A₂ : TargetTy) (hA₁ : TargetTyScoped 0 A₁) (hA₂ : TargetTyScoped 0 A₂) :
      ListValRel R (.nil A₁) (.nil A₂)
  | cons {h₁ t₁ h₂ t₂ : TargetExpr} :
      R h₁ h₂ → ListValRel R t₁ t₂ → ListValRel R (.cons h₁ t₁) (.cons h₂ t₂)

/-- Extend a semantic type-variable environment `ρ : Nat → Rel` with a relation `R` at index `0`. -/
def extRelEnv (ρ : Nat → Rel) (R : Rel) : Nat → Rel
  | 0 => R
  | i + 1 => ρ i

/-- Default semantic type-variable environment mapping every free variable to identity on closed
values. -/
def emptyRelEnv : Nat → Rel :=
  fun _ v₁ v₂ => IsVal v₁ ∧ ExprClosed v₁ ∧ v₁ = v₂

/-- `emptyRelEnv` assigns a valid `IsValPER` to every index. -/
theorem emptyRelEnv_isValPER (i : Nat) : IsValPER (emptyRelEnv i) :=
  ⟨fun _ _ h => h.1,
   fun _ _ h => h.2.2 ▸ h.1,
   fun _ _ h => h.2.1,
   fun _ _ h => h.2.2 ▸ h.2.1,
   fun _ _ h => ⟨h.2.2 ▸ h.1, h.2.2 ▸ h.2.1, h.2.2.symm⟩,
   fun _ _ _ h₁ h₂ => ⟨h₁.1, h₁.2.1, h₁.2.2.trans h₂.2.2⟩⟩

/-- Reynolds binary logical relation on closed CBV values, defined by structural recursion on
`TargetTy` with impredicative PER quantification at `tForall`. -/
def ValRel (ρ : Nat → Rel) : TargetTy → TargetExpr → TargetExpr → Prop
  | .tBVar i => ρ i
  | .tTVar _ => fun v₁ v₂ => IsVal v₁ ∧ ExprClosed v₁ ∧ v₁ = v₂
  | .tInt => fun v₁ v₂ => ∃ n, v₁ = .litInt n ∧ v₂ = .litInt n
  | .tBool => fun v₁ v₂ => ∃ b, v₁ = .litBool b ∧ v₂ = .litBool b
  | .tUnit => fun v₁ v₂ => v₁ = .litUnit ∧ v₂ = .litUnit
  | .tArr A B => fun v₁ v₂ =>
      IsVal v₁ ∧ IsVal v₂ ∧ ExprClosed v₁ ∧ ExprClosed v₂ ∧
      ∀ u₁ u₂, ValRel ρ A u₁ u₂ → ExprRel (ValRel ρ B) (.app v₁ u₁) (.app v₂ u₂)
  | .tPair A B => fun v₁ v₂ =>
      ∃ a₁ b₁ a₂ b₂, v₁ = .pair a₁ b₁ ∧ v₂ = .pair a₂ b₂ ∧
        ValRel ρ A a₁ a₂ ∧ ValRel ρ B b₁ b₂
  | .tList A => ListValRel (ValRel ρ A)
  | .tForall B => fun v₁ v₂ =>
      IsVal v₁ ∧ IsVal v₂ ∧ ExprClosed v₁ ∧ ExprClosed v₂ ∧
      ∀ (T₁ T₂ : TargetTy) (R : Rel),
        TargetTyScoped 0 T₁ → TargetTyScoped 0 T₂ → IsValPER R →
        ExprRel (ValRel (extRelEnv ρ R) B) (.tApp v₁ T₁) (.tApp v₂ T₂)

/-- `ExprRel R` is closed under CBV head expansion. -/
theorem exprRel_head_expand {R : Rel} {e₁ e₁' e₂ e₂' : TargetExpr}
    (h₁ : TStepStar e₁ e₁') (h₂ : TStepStar e₂ e₂') (hrel : ExprRel R e₁' e₂') :
    ExprRel R e₁ e₂ := by
  rcases hrel with ⟨v₁, v₂, hs₁, hs₂, hr⟩
  exact ⟨v₁, v₂, tstepStar_trans h₁ hs₁, tstepStar_trans h₂ hs₂, hr⟩

/-- `ExprRel R` is symmetric when `R` is an `IsValPER`. -/
theorem exprRel_symm {R : Rel} (hper : IsValPER R) {e₁ e₂ : TargetExpr}
    (h : ExprRel R e₁ e₂) : ExprRel R e₂ e₁ := by
  rcases h with ⟨v₁, v₂, hs₁, hs₂, hr⟩
  exact ⟨v₂, v₁, hs₂, hs₁, hper.symm v₁ v₂ hr⟩

/-- `ExprRel R` is transitive when `R` is an `IsValPER` (using determinism of `TStep`). -/
theorem exprRel_trans {R : Rel} (hper : IsValPER R) {e₁ e₂ e₃ : TargetExpr}
    (h₁ : ExprRel R e₁ e₂) (h₂ : ExprRel R e₂ e₃) : ExprRel R e₁ e₃ := by
  rcases h₁ with ⟨v₁, v₂, hs₁, hs₂, hr₁⟩
  rcases h₂ with ⟨v₂', v₃, hs₂', hs₃, hr₂⟩
  have heq : v₂ = v₂' :=
    tstepStar_val_unique hs₂ (hper.valR v₁ v₂ hr₁) hs₂' (hper.valL v₂' v₃ hr₂)
  subst heq
  exact ⟨v₁, v₃, hs₁, hs₃, hper.trans v₁ v₂ v₃ hr₁ hr₂⟩

/-- `ExprClosed` for literal integers. -/
theorem exprClosed_litInt (n : Int) : ExprClosed (.litInt n) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- `ExprClosed` for literal booleans. -/
theorem exprClosed_litBool (b : Bool) : ExprClosed (.litBool b) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- `ExprClosed` for `litUnit`. -/
theorem exprClosed_litUnit : ExprClosed .litUnit :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- `ExprClosed` for pairs. -/
theorem exprClosed_pair {a b : TargetExpr} (ha : ExprClosed a) (hb : ExprClosed b) :
    ExprClosed (.pair a b) :=
  ⟨fun x u => by simp [substTerm, ha.1 x u, hb.1 x u],
   fun r => by simp [renExprTy, ha.2.1 r, hb.2.1 r],
   fun σ => by simp [substExprTy, ha.2.2 σ, hb.2.2 σ]⟩

/-- `ExprClosed` for `nil A` when `TargetTyScoped 0 A`. -/
theorem exprClosed_nil {A : TargetTy} (hA : TargetTyScoped 0 A) : ExprClosed (.nil A) :=
  ⟨fun _ _ => rfl,
   fun r => by simp [renExprTy, renTargetTy_of_closed hA r],
   fun σ => by simp [substExprTy, substTargetTy_of_closed hA σ]⟩

/-- `ExprClosed` for `cons h t`. -/
theorem exprClosed_cons {h t : TargetExpr} (hh : ExprClosed h) (ht : ExprClosed t) :
    ExprClosed (.cons h t) :=
  ⟨fun x u => by simp [substTerm, hh.1 x u, ht.1 x u],
   fun r => by simp [renExprTy, hh.2.1 r, ht.2.1 r],
   fun σ => by simp [substExprTy, hh.2.2 σ, ht.2.2 σ]⟩

/-- `ListValRel R` inherits `IsValPER` from `R`. -/
theorem listValRel_isValPER {R : Rel} (hper : IsValPER R) : IsValPER (ListValRel R) where
  valL := by
    intro v₁ v₂ h
    induction h with
    | nil _ _ _ _ => rfl
    | cons hr _ ih => simp [IsVal, isValB, hper.valL _ _ hr, ih]
  valR := by
    intro v₁ v₂ h
    induction h with
    | nil _ _ _ _ => rfl
    | cons hr _ ih => simp [IsVal, isValB, hper.valR _ _ hr, ih]
  closedL := by
    intro v₁ v₂ h
    induction h with
    | nil _ _ hA₁ _ => exact exprClosed_nil hA₁
    | cons hr _ ih => exact exprClosed_cons (hper.closedL _ _ hr) ih
  closedR := by
    intro v₁ v₂ h
    induction h with
    | nil _ _ _ hA₂ => exact exprClosed_nil hA₂
    | cons hr _ ih => exact exprClosed_cons (hper.closedR _ _ hr) ih
  symm := by
    intro v₁ v₂ h
    induction h with
    | nil A₁ A₂ hA₁ hA₂ => exact .nil A₂ A₁ hA₂ hA₁
    | cons hr _ ih => exact .cons (hper.symm _ _ hr) ih
  trans := by
    intro v₁ v₂ v₃ h₁
    induction h₁ generalizing v₃ with
    | nil A₁ A₂ hA₁ _ =>
      intro h₂; cases h₂ with | nil _ A₃ _ hA₃ => exact .nil A₁ A₃ hA₁ hA₃
    | cons hr₁ _ ih =>
      intro h₂; cases h₂ with | cons hr₂ ht₂ => exact .cons (hper.trans _ _ _ hr₁ hr₂) (ih _ ht₂)

/-- Every target type `T` induces an `IsValPER` via `ValRel ρ T` whenever every `ρ i` is an
`IsValPER`. -/
theorem valRel_isValPER {ρ : Nat → Rel} (hρ : ∀ i, IsValPER (ρ i)) (T : TargetTy) :
    IsValPER (ValRel ρ T) := by
  induction T generalizing ρ with
  | tBVar i => exact hρ i
  | tTVar _ => exact emptyRelEnv_isValPER 0
  | tInt =>
    refine ⟨fun _ _ h => by rcases h with ⟨_, rfl, _⟩; rfl,
            fun _ _ h => by rcases h with ⟨_, _, rfl⟩; rfl,
            fun _ _ h => by rcases h with ⟨n, rfl, _⟩; exact exprClosed_litInt n,
            fun _ _ h => by rcases h with ⟨n, _, rfl⟩; exact exprClosed_litInt n,
            fun _ _ h => by rcases h with ⟨n, rfl, rfl⟩; exact ⟨n, rfl, rfl⟩,
            fun _ _ _ h₁ h₂ => by
              rcases h₁ with ⟨n, rfl, rfl⟩; rcases h₂ with ⟨m, hm, rfl⟩
              cases hm; exact ⟨n, rfl, rfl⟩⟩
  | tBool =>
    refine ⟨fun _ _ h => by rcases h with ⟨_, rfl, _⟩; rfl,
            fun _ _ h => by rcases h with ⟨_, _, rfl⟩; rfl,
            fun _ _ h => by rcases h with ⟨b, rfl, _⟩; exact exprClosed_litBool b,
            fun _ _ h => by rcases h with ⟨b, _, rfl⟩; exact exprClosed_litBool b,
            fun _ _ h => by rcases h with ⟨b, rfl, rfl⟩; exact ⟨b, rfl, rfl⟩,
            fun _ _ _ h₁ h₂ => by
              rcases h₁ with ⟨b, rfl, rfl⟩; rcases h₂ with ⟨c, hc, rfl⟩
              cases hc; exact ⟨b, rfl, rfl⟩⟩
  | tUnit =>
    refine ⟨fun _ _ h => by rcases h with ⟨rfl, _⟩; rfl,
            fun _ _ h => by rcases h with ⟨_, rfl⟩; rfl,
            fun _ _ h => by rcases h with ⟨rfl, _⟩; exact exprClosed_litUnit,
            fun _ _ h => by rcases h with ⟨_, rfl⟩; exact exprClosed_litUnit,
            fun _ _ h => ⟨h.2, h.1⟩,
            fun _ _ _ h₁ h₂ => ⟨h₁.1, h₂.2⟩⟩
  | tArr A B iha ihb =>
    have hA := iha hρ
    have hB := ihb hρ
    refine ⟨fun _ _ h => h.1, fun _ _ h => h.2.1, fun _ _ h => h.2.2.1, fun _ _ h => h.2.2.2.1,
            ?_, ?_⟩
    · intro v₁ v₂ h
      refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun u₁ u₂ hu =>
        exprRel_symm hB (h.2.2.2.2 u₂ u₁ (hA.symm u₁ u₂ hu))⟩
    · intro v₁ v₂ v₃ h₁ h₂
      refine ⟨h₁.1, h₂.2.1, h₁.2.2.1, h₂.2.2.2.1, fun u₁ u₃ hu => ?_⟩
      have hu₁ : ValRel ρ A u₁ u₁ := hA.trans u₁ u₃ u₁ hu (hA.symm u₁ u₃ hu)
      exact exprRel_trans hB (h₁.2.2.2.2 u₁ u₁ hu₁) (h₂.2.2.2.2 u₁ u₃ hu)
  | tPair A B iha ihb =>
    have hA := iha hρ
    have hB := ihb hρ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h
      rcases h with ⟨_, _, _, _, rfl, _, ha, hb⟩
      simp [IsVal, isValB, hA.valL _ _ ha, hB.valL _ _ hb]
    · intro _ _ h
      rcases h with ⟨_, _, _, _, _, rfl, ha, hb⟩
      simp [IsVal, isValB, hA.valR _ _ ha, hB.valR _ _ hb]
    · intro _ _ h
      rcases h with ⟨_, _, _, _, rfl, _, ha, hb⟩
      exact exprClosed_pair (hA.closedL _ _ ha) (hB.closedL _ _ hb)
    · intro _ _ h
      rcases h with ⟨_, _, _, _, _, rfl, ha, hb⟩
      exact exprClosed_pair (hA.closedR _ _ ha) (hB.closedR _ _ hb)
    · intro _ _ h
      rcases h with ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      exact ⟨a₂, b₂, a₁, b₁, rfl, rfl, hA.symm _ _ ha, hB.symm _ _ hb⟩
    · intro _ _ _ h₁ h₂
      rcases h₁ with ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha₁, hb₁⟩
      rcases h₂ with ⟨a₂', b₂', a₃, b₃, heq, rfl, ha₂, hb₂⟩
      cases heq
      exact ⟨a₁, b₁, a₃, b₃, rfl, rfl, hA.trans _ _ _ ha₁ ha₂, hB.trans _ _ _ hb₁ hb₂⟩
  | tList A iha => exact listValRel_isValPER (iha hρ)
  | tForall B ih =>
    refine ⟨fun _ _ h => h.1, fun _ _ h => h.2.1, fun _ _ h => h.2.2.1, fun _ _ h => h.2.2.2.1,
            ?_, ?_⟩
    · intro v₁ v₂ h
      refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
      have hB := ih (ρ := extRelEnv ρ R) (fun i => by cases i with | zero => exact hR | succ j => exact hρ j)
      exact exprRel_symm hB (h.2.2.2.2 T₂ T₁ R hT₂ hT₁ hR)
    · intro v₁ v₂ v₃ h₁ h₂
      refine ⟨h₁.1, h₂.2.1, h₁.2.2.1, h₂.2.2.2.1, fun T₁ T₃ R hT₁ hT₃ hR => ?_⟩
      have hB := ih (ρ := extRelEnv ρ R) (fun i => by cases i with | zero => exact hR | succ j => exact hρ j)
      exact exprRel_trans hB (h₁.2.2.2.2 T₁ T₁ R hT₁ hT₁ hR) (h₂.2.2.2.2 T₁ T₃ R hT₁ hT₃ hR)

/-- Extensionality of `ValRel` with respect to pointwise-equivalent relation environments. -/
theorem valRel_env_congr {ρ₁ ρ₂ : Nat → Rel} (h : ∀ i v₁ v₂, ρ₁ i v₁ v₂ ↔ ρ₂ i v₁ v₂)
    (T : TargetTy) : ∀ v₁ v₂, ValRel ρ₁ T v₁ v₂ ↔ ValRel ρ₂ T v₁ v₂ := by
  induction T generalizing ρ₁ ρ₂ with
  | tBVar i => exact h i
  | tTVar _ | tInt | tBool | tUnit => intro _ _; exact Iff.rfl
  | tArr A B iha ihb =>
    intro v₁ v₂
    simp only [ValRel, ExprRel]
    constructor
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun u₁ u₂ hu => ?_⟩
      rcases hv.2.2.2.2 u₁ u₂ ((iha h u₁ u₂).mpr hu) with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂, (ihb h w₁ w₂).mp hw⟩
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun u₁ u₂ hu => ?_⟩
      rcases hv.2.2.2.2 u₁ u₂ ((iha h u₁ u₂).mp hu) with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂, (ihb h w₁ w₂).mpr hw⟩
  | tPair A B iha ihb =>
    intro v₁ v₂; simp only [ValRel]
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      exact ⟨a₁, b₁, a₂, b₂, rfl, rfl, (iha h _ _).mp ha, (ihb h _ _).mp hb⟩
    · rintro ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      exact ⟨a₁, b₁, a₂, b₂, rfl, rfl, (iha h _ _).mpr ha, (ihb h _ _).mpr hb⟩
  | tList A iha =>
    intro v₁ v₂
    constructor
    · intro hl; induction hl with
      | nil A₁ A₂ h₁ h₂ => exact .nil A₁ A₂ h₁ h₂
      | cons hr _ ih => exact .cons ((iha h _ _).mp hr) ih
    · intro hl; induction hl with
      | nil A₁ A₂ h₁ h₂ => exact .nil A₁ A₂ h₁ h₂
      | cons hr _ ih => exact .cons ((iha h _ _).mpr hr) ih
  | tForall B ih =>
    intro v₁ v₂; simp only [ValRel, ExprRel]
    constructor
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
      rcases hv.2.2.2.2 T₁ T₂ R hT₁ hT₂ hR with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂, (ih (fun i a b => by
        cases i with | zero => exact Iff.rfl | succ j => exact h j a b) w₁ w₂).mp hw⟩
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
      rcases hv.2.2.2.2 T₁ T₂ R hT₁ hT₂ hR with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂, (ih (fun i a b => by
        cases i with | zero => exact Iff.rfl | succ j => exact h j a b) w₁ w₂).mpr hw⟩

/-- Renaming lemma for `ValRel`: `ValRel ρ (renTargetTy r T) ↔ ValRel (ρ ∘ r) T`. -/
theorem valRel_ren (ρ : Nat → Rel) (r : Nat → Nat) (T : TargetTy) :
    ∀ v₁ v₂, ValRel ρ (renTargetTy r T) v₁ v₂ ↔ ValRel (fun i => ρ (r i)) T v₁ v₂ := by
  induction T generalizing ρ r with
  | tBVar _ | tTVar _ | tInt | tBool | tUnit => intro _ _; exact Iff.rfl
  | tArr A B iha ihb =>
    intro v₁ v₂; simp only [renTargetTy, ValRel, ExprRel]
    constructor
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun u₁ u₂ hu => ?_⟩
      rcases hv.2.2.2.2 u₁ u₂ ((iha ρ r u₁ u₂).mpr hu) with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂, (ihb ρ r w₁ w₂).mp hw⟩
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun u₁ u₂ hu => ?_⟩
      rcases hv.2.2.2.2 u₁ u₂ ((iha ρ r u₁ u₂).mp hu) with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂, (ihb ρ r w₁ w₂).mpr hw⟩
  | tPair A B iha ihb =>
    intro v₁ v₂; simp only [renTargetTy, ValRel]
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      exact ⟨a₁, b₁, a₂, b₂, rfl, rfl, (iha ρ r _ _).mp ha, (ihb ρ r _ _).mp hb⟩
    · rintro ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      exact ⟨a₁, b₁, a₂, b₂, rfl, rfl, (iha ρ r _ _).mpr ha, (ihb ρ r _ _).mpr hb⟩
  | tList A iha =>
    intro v₁ v₂; simp only [renTargetTy, ValRel]
    constructor
    · intro hl; induction hl with
      | nil A₁ A₂ h₁ h₂ => exact .nil A₁ A₂ h₁ h₂
      | cons hr _ ih => exact .cons ((iha ρ r _ _).mp hr) ih
    · intro hl; induction hl with
      | nil A₁ A₂ h₁ h₂ => exact .nil A₁ A₂ h₁ h₂
      | cons hr _ ih => exact .cons ((iha ρ r _ _).mpr hr) ih
  | tForall B ih =>
    intro v₁ v₂; simp only [renTargetTy, ValRel, ExprRel]
    have henv : ∀ (R : Rel) i a b,
        extRelEnv ρ R (upRen r i) a b ↔ extRelEnv (fun j => ρ (r j)) R i a b := by
      intro R i a b; cases i <;> exact Iff.rfl
    constructor
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
      rcases hv.2.2.2.2 T₁ T₂ R hT₁ hT₂ hR with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂,
        (valRel_env_congr (henv R) B w₁ w₂).mp ((ih (extRelEnv ρ R) (upRen r) w₁ w₂).mp hw)⟩
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
      rcases hv.2.2.2.2 T₁ T₂ R hT₁ hT₂ hR with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂,
        (ih (extRelEnv ρ R) (upRen r) w₁ w₂).mpr ((valRel_env_congr (henv R) B w₁ w₂).mpr hw)⟩

/-- Substitution lemma for `ValRel`:
`ValRel ρ (substTargetTy σ T) ↔ ValRel (fun i => ValRel ρ (σ i)) T`. -/
theorem valRel_subst (ρ : Nat → Rel) (σ : Nat → TargetTy) (T : TargetTy) :
    ∀ v₁ v₂, ValRel ρ (substTargetTy σ T) v₁ v₂ ↔ ValRel (fun i => ValRel ρ (σ i)) T v₁ v₂ := by
  induction T generalizing ρ σ with
  | tBVar _ | tTVar _ | tInt | tBool | tUnit => intro _ _; exact Iff.rfl
  | tArr A B iha ihb =>
    intro v₁ v₂; simp only [substTargetTy, ValRel, ExprRel]
    constructor
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun u₁ u₂ hu => ?_⟩
      rcases hv.2.2.2.2 u₁ u₂ ((iha ρ σ u₁ u₂).mpr hu) with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂, (ihb ρ σ w₁ w₂).mp hw⟩
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun u₁ u₂ hu => ?_⟩
      rcases hv.2.2.2.2 u₁ u₂ ((iha ρ σ u₁ u₂).mp hu) with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂, (ihb ρ σ w₁ w₂).mpr hw⟩
  | tPair A B iha ihb =>
    intro v₁ v₂; simp only [substTargetTy, ValRel]
    constructor
    · rintro ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      exact ⟨a₁, b₁, a₂, b₂, rfl, rfl, (iha ρ σ _ _).mp ha, (ihb ρ σ _ _).mp hb⟩
    · rintro ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      exact ⟨a₁, b₁, a₂, b₂, rfl, rfl, (iha ρ σ _ _).mpr ha, (ihb ρ σ _ _).mpr hb⟩
  | tList A iha =>
    intro v₁ v₂; simp only [substTargetTy, ValRel]
    constructor
    · intro hl; induction hl with
      | nil A₁ A₂ h₁ h₂ => exact .nil A₁ A₂ h₁ h₂
      | cons hr _ ih => exact .cons ((iha ρ σ _ _).mp hr) ih
    · intro hl; induction hl with
      | nil A₁ A₂ h₁ h₂ => exact .nil A₁ A₂ h₁ h₂
      | cons hr _ ih => exact .cons ((iha ρ σ _ _).mpr hr) ih
  | tForall B ih =>
    intro v₁ v₂; simp only [substTargetTy, ValRel, ExprRel]
    have henv : ∀ (R : Rel) i a b,
        ValRel (extRelEnv ρ R) (upTySubst σ i) a b ↔
          extRelEnv (fun j => ValRel ρ (σ j)) R i a b := by
      intro R i a b
      cases i with
      | zero => exact Iff.rfl
      | succ j =>
        simp only [upTySubst, liftTargetTy, extRelEnv]
        exact valRel_ren (extRelEnv ρ R) (· + 1) (σ j) a b
    constructor
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
      rcases hv.2.2.2.2 T₁ T₂ R hT₁ hT₂ hR with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂,
        (valRel_env_congr (henv R) B w₁ w₂).mp ((ih (extRelEnv ρ R) (upTySubst σ) w₁ w₂).mp hw)⟩
    · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
      rcases hv.2.2.2.2 T₁ T₂ R hT₁ hT₂ hR with ⟨w₁, w₂, hs₁, hs₂, hw⟩
      exact ⟨w₁, w₂, hs₁, hs₂,
        (ih (extRelEnv ρ R) (upTySubst σ) w₁ w₂).mpr ((valRel_env_congr (henv R) B w₁ w₂).mpr hw)⟩

/-- Semantic typing context validity: `γ₁` and `γ₂` hold closed values related by `ValRel ρ`
at every variable in `Δ`, and all entries in `γ₁, γ₂` are closed. -/
structure RelCtxValid (ρ : Nat → Rel) (Δ : TargetCtx)
    (γ₁ γ₂ : TVar → Option TargetExpr) : Prop where
  -- All values stored in `γ₁` are closed.
  closed₁ : ∀ y w, γ₁ y = some w → ExprClosed w
  -- All values stored in `γ₂` are closed.
  closed₂ : ∀ y w, γ₂ y = some w → ExprClosed w
  -- Every variable in `Δ` is mapped to `ValRel ρ`-related values.
  lookup : ∀ x A, lookupTargetCtx Δ x = some A →
    ∃ v₁ v₂, γ₁ x = some v₁ ∧ γ₂ x = some v₂ ∧ ValRel ρ A v₁ v₂

/-- Extending `RelCtxValid` with a new `ValRel`-related value binding `(x, A)`. -/
theorem relCtxValid_cons {ρ : Nat → Rel} (hρ : ∀ i, IsValPER (ρ i))
    {Δ : TargetCtx} {γ₁ γ₂ : TVar → Option TargetExpr}
    (hctx : RelCtxValid ρ Δ γ₁ γ₂)
    {x : TVar} {A : TargetTy} {v₁ v₂ : TargetExpr} (hv : ValRel ρ A v₁ v₂) :
    RelCtxValid ρ ((x, A) :: Δ) (updateEnv x v₁ γ₁) (updateEnv x v₂ γ₂) := by
  have hper := valRel_isValPER hρ A
  refine ⟨?_, ?_, ?_⟩
  · intro y w hw
    unfold updateEnv at hw
    by_cases hyx : (y == x) = true
    · simp only [hyx, ite_true, Option.some.injEq] at hw; subst hw; exact hper.closedL _ _ hv
    · simp only [hyx, Bool.false_eq_true, ite_false] at hw; exact hctx.closed₁ y w hw
  · intro y w hw
    unfold updateEnv at hw
    by_cases hyx : (y == x) = true
    · simp only [hyx, ite_true, Option.some.injEq] at hw; subst hw; exact hper.closedR _ _ hv
    · simp only [hyx, Bool.false_eq_true, ite_false] at hw; exact hctx.closed₂ y w hw
  · intro y B hy
    simp only [lookupTargetCtx] at hy
    by_cases hxy : (x == y) = true
    · simp only [hxy, ite_true, Option.some.injEq] at hy
      have hyx : y = x := (beq_iff_eq.mp hxy).symm
      subst hyx; subst hy
      exact ⟨v₁, v₂, by simp [updateEnv], by simp [updateEnv], hv⟩
    · simp only [hxy, Bool.false_eq_true, ite_false] at hy
      have hyx : (y == x) = false := beq_false_of_ne (fun h => hxy (beq_iff_eq.mpr h.symm))
      rcases hctx.lookup y B hy with ⟨w₁, w₂, hw₁, hw₂, hrel⟩
      exact ⟨w₁, w₂, by simp [updateEnv, hyx, hw₁], by simp [updateEnv, hyx, hw₂], hrel⟩

/-- **Fundamental Theorem of Reynolds' Binary Logical Relation (`target_fundamental`):**
Every well-typed target expression `Δ ; k ⊢ e : T` preserves semantic relatedness `ExprRel`
across any `ValRel`-related closing substitutions `(θ₁, γ₁)` and `(θ₂, γ₂)`. -/
theorem target_fundamental {Δ : TargetCtx} {k : Nat} {e : TargetExpr} {T : TargetTy}
    (ht : TargetTyping Δ k e T) :
    ∀ {ρ : Nat → Rel}, (∀ i, IsValPER (ρ i)) →
    ∀ {θ₁ θ₂ : Nat → TargetTy},
    (∀ i, i < k → TargetTyScoped 0 (θ₁ i)) →
    (∀ i, i < k → TargetTyScoped 0 (θ₂ i)) →
    ∀ {γ₁ γ₂ : TVar → Option TargetExpr},
    RelCtxValid ρ Δ γ₁ γ₂ →
    ExprRel (ValRel ρ T) (substAll θ₁ γ₁ e) (substAll θ₂ γ₂ e) := by
  induction ht with
  | litInt n => intros; exact ⟨.litInt n, .litInt n, .refl _, .refl _, ⟨n, rfl, rfl⟩⟩
  | litBool b => intros; exact ⟨.litBool b, .litBool b, .refl _, .refl _, ⟨b, rfl, rfl⟩⟩
  | litUnit => intros; exact ⟨.litUnit, .litUnit, .refl _, .refl _, ⟨rfl, rfl⟩⟩
  | var hlook =>
    intro ρ _ θ₁ θ₂ _ _ γ₁ γ₂ hctx
    rcases hctx.lookup _ _ hlook with ⟨v₁, v₂, h1, h2, hrel⟩
    exact ⟨v₁, v₂, by simp [substAll, h1]; exact .refl _,
      by simp [substAll, h2]; exact .refl _, hrel⟩
  | @lam Δ k x argTy resTy body harg hbody ih =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    have hcl₁ := exprClosed_substAll (.lam harg hbody) hθ₁ hctx.closed₁
      (fun y A hy => let ⟨w, _, hw, _, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
    have hcl₂ := exprClosed_substAll (.lam harg hbody) hθ₂ hctx.closed₂
      (fun y A hy => let ⟨_, w, _, hw, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
    refine ⟨_, _, .refl _, .refl _, rfl, rfl, hcl₁, hcl₂, fun u₁ u₂ hu => ?_⟩
    have hperA := valRel_isValPER hρ argTy
    have hs₁ : TStep (TargetExpr.app (substAll θ₁ γ₁ (.lam x argTy body)) u₁)
        (substAll θ₁ (updateEnv x u₁ γ₁) body) := by
      simp only [substAll]
      rw [← substTerm_substAll x (hperA.closedL _ _ hu) θ₁ γ₁ hctx.closed₁ body]
      exact .appBeta (hperA.valL _ _ hu)
    have hs₂ : TStep (TargetExpr.app (substAll θ₂ γ₂ (.lam x argTy body)) u₂)
        (substAll θ₂ (updateEnv x u₂ γ₂) body) := by
      simp only [substAll]
      rw [← substTerm_substAll x (hperA.closedR _ _ hu) θ₂ γ₂ hctx.closed₂ body]
      exact .appBeta (hperA.valR _ _ hu)
    exact exprRel_head_expand (tstepStar_single hs₁) (tstepStar_single hs₂)
      (ih hρ hθ₁ hθ₂ (relCtxValid_cons hρ hctx hu))
  | app _ _ ihf iha =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ihf hρ hθ₁ hθ₂ hctx with ⟨vf₁, vf₂, hsf₁, hsf₂, hvf₁, hvf₂, _, _, hfn⟩
    rcases iha hρ hθ₁ hθ₂ hctx with ⟨va₁, va₂, hsa₁, hsa₂, hva⟩
    exact exprRel_head_expand
      (tstepStar_trans (tstepStar_appL hsf₁) (tstepStar_appR hvf₁ hsa₁))
      (tstepStar_trans (tstepStar_appL hsf₂) (tstepStar_appR hvf₂ hsa₂))
      (hfn va₁ va₂ hva)
  | @tLam Δ k body T hbody ih =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    have hcl₁ := exprClosed_substAll (.tLam hbody) hθ₁ hctx.closed₁
      (fun y A hy => let ⟨w, _, hw, _, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
    have hcl₂ := exprClosed_substAll (.tLam hbody) hθ₂ hctx.closed₂
      (fun y A hy => let ⟨_, w, _, hw, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
    refine ⟨_, _, .refl _, .refl _, rfl, rfl, hcl₁, hcl₂, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
    have hs₁ : TStep (.tApp (substAll θ₁ γ₁ (.tLam body)) T₁)
        (substAll (consTySubst T₁ θ₁) γ₁ body) := by
      simp only [substAll]; rw [← substExprTy0_substAll T₁ θ₁ γ₁ hctx.closed₁ body]; exact .tAppBeta
    have hs₂ : TStep (.tApp (substAll θ₂ γ₂ (.tLam body)) T₂)
        (substAll (consTySubst T₂ θ₂) γ₂ body) := by
      simp only [substAll]; rw [← substExprTy0_substAll T₂ θ₂ γ₂ hctx.closed₂ body]; exact .tAppBeta
    have hρ' : ∀ i, IsValPER (extRelEnv ρ R i) := fun i => by
      cases i with | zero => exact hR | succ j => exact hρ j
    have hθ₁' : ∀ i, i < k + 1 → TargetTyScoped 0 (consTySubst T₁ θ₁ i) := fun i hi => by
      cases i with | zero => exact hT₁ | succ j => exact hθ₁ j (by omega)
    have hθ₂' : ∀ i, i < k + 1 → TargetTyScoped 0 (consTySubst T₂ θ₂ i) := fun i hi => by
      cases i with | zero => exact hT₂ | succ j => exact hθ₂ j (by omega)
    have hctx' : RelCtxValid (extRelEnv ρ R) (liftTargetCtx 1 Δ) γ₁ γ₂ := by
      refine ⟨hctx.closed₁, hctx.closed₂, fun y A hy => ?_⟩
      rw [lookupTargetCtx_ren] at hy
      cases hl : lookupTargetCtx Δ y with
      | none => simp [hl] at hy
      | some A₀ =>
        simp only [hl, Option.map_some, Option.some.injEq] at hy; subst hy
        rcases hctx.lookup y A₀ hl with ⟨w₁, w₂, hw₁, hw₂, hrel⟩
        exact ⟨w₁, w₂, hw₁, hw₂, (valRel_ren (extRelEnv ρ R) (· + 1) A₀ w₁ w₂).mpr hrel⟩
    exact exprRel_head_expand (tstepStar_single hs₁) (tstepStar_single hs₂)
      (ih hρ' hθ₁' hθ₂' hctx')
  | @tApp Δ k f body argTy _ harg ihf =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ihf hρ hθ₁ hθ₂ hctx with ⟨vf₁, vf₂, hsf₁, hsf₂, _, _, _, _, hfn⟩
    have hA₁ := targetTyScoped_subst hθ₁ harg
    have hA₂ := targetTyScoped_subst hθ₂ harg
    have hR := valRel_isValPER hρ argTy
    rcases hfn (substTargetTy θ₁ argTy) (substTargetTy θ₂ argTy) (ValRel ρ argTy) hA₁ hA₂ hR with
      ⟨w₁, w₂, hsw₁, hsw₂, hw⟩
    refine ⟨w₁, w₂, tstepStar_trans (tstepStar_tApp hsf₁) hsw₁,
      tstepStar_trans (tstepStar_tApp hsf₂) hsw₂, ?_⟩
    rw [substTargetTy0, valRel_subst]
    exact (valRel_env_congr (fun i _ _ => by cases i <;> exact Iff.rfl) body w₁ w₂).mp hw
  | @letE Δ k x rhs body T₁ T₂ _ _ ihr ihb =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ihr hρ hθ₁ hθ₂ hctx with ⟨vr₁, vr₂, hsr₁, hsr₂, hvr⟩
    have hper₁ := valRel_isValPER hρ T₁
    have hs₁ : TStep (.letE x vr₁ (substAll θ₁ (eraseEnv x γ₁) body))
        (substAll θ₁ (updateEnv x vr₁ γ₁) body) := by
      rw [← substTerm_substAll x (hper₁.closedL _ _ hvr) θ₁ γ₁ hctx.closed₁ body]
      exact .letVal (hper₁.valL _ _ hvr)
    have hs₂ : TStep (.letE x vr₂ (substAll θ₂ (eraseEnv x γ₂) body))
        (substAll θ₂ (updateEnv x vr₂ γ₂) body) := by
      rw [← substTerm_substAll x (hper₁.closedR _ _ hvr) θ₂ γ₂ hctx.closed₂ body]
      exact .letVal (hper₁.valR _ _ hvr)
    exact exprRel_head_expand
      (tstepStar_trans (tstepStar_letRhs hsr₁) (tstepStar_single hs₁))
      (tstepStar_trans (tstepStar_letRhs hsr₂) (tstepStar_single hs₂))
      (ihb hρ hθ₁ hθ₂ (relCtxValid_cons hρ hctx hvr))
  | ifE _ _ _ ihc iht ihf =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ihc hρ hθ₁ hθ₂ hctx with ⟨_, _, hsc₁, hsc₂, ⟨b, rfl, rfl⟩⟩
    cases b
    · exact exprRel_head_expand
        (tstepStar_trans (tstepStar_ifCond hsc₁) (tstepStar_single .ifFalse))
        (tstepStar_trans (tstepStar_ifCond hsc₂) (tstepStar_single .ifFalse))
        (ihf hρ hθ₁ hθ₂ hctx)
    · exact exprRel_head_expand
        (tstepStar_trans (tstepStar_ifCond hsc₁) (tstepStar_single .ifTrue))
        (tstepStar_trans (tstepStar_ifCond hsc₂) (tstepStar_single .ifTrue))
        (iht hρ hθ₁ hθ₂ hctx)
  | @pair Δ k a b T₁ T₂ _ _ iha ihb =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases iha hρ hθ₁ hθ₂ hctx with ⟨va₁, va₂, hsa₁, hsa₂, hva⟩
    rcases ihb hρ hθ₁ hθ₂ hctx with ⟨vb₁, vb₂, hsb₁, hsb₂, hvb⟩
    have hper₁ := valRel_isValPER hρ T₁
    exact ⟨.pair va₁ vb₁, .pair va₂ vb₂,
      tstepStar_trans (tstepStar_pairL hsa₁) (tstepStar_pairR (hper₁.valL _ _ hva) hsb₁),
      tstepStar_trans (tstepStar_pairL hsa₂) (tstepStar_pairR (hper₁.valR _ _ hva) hsb₂),
      ⟨va₁, vb₁, va₂, vb₂, rfl, rfl, hva, hvb⟩⟩
  | @fst Δ k e T₁ T₂ _ ih =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ih hρ hθ₁ hθ₂ hctx with ⟨_, _, hs₁, hs₂, ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩⟩
    have hper₁ := valRel_isValPER hρ T₁
    have hper₂ := valRel_isValPER hρ T₂
    exact ⟨a₁, a₂,
      tstepStar_trans (tstepStar_fst hs₁) (tstepStar_single (.fstPair (hper₁.valL _ _ ha) (hper₂.valL _ _ hb))),
      tstepStar_trans (tstepStar_fst hs₂) (tstepStar_single (.fstPair (hper₁.valR _ _ ha) (hper₂.valR _ _ hb))),
      ha⟩
  | @snd Δ k e T₁ T₂ _ ih =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ih hρ hθ₁ hθ₂ hctx with ⟨_, _, hs₁, hs₂, ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩⟩
    have hper₁ := valRel_isValPER hρ T₁
    have hper₂ := valRel_isValPER hρ T₂
    exact ⟨b₁, b₂,
      tstepStar_trans (tstepStar_snd hs₁) (tstepStar_single (.sndPair (hper₁.valL _ _ ha) (hper₂.valL _ _ hb))),
      tstepStar_trans (tstepStar_snd hs₂) (tstepStar_single (.sndPair (hper₁.valR _ _ ha) (hper₂.valR _ _ hb))),
      hb⟩
  | nil hT =>
    intro ρ _ θ₁ θ₂ hθ₁ hθ₂ _ _ _
    exact ⟨.nil _, .nil _, .refl _, .refl _,
      .nil _ _ (targetTyScoped_subst hθ₁ hT) (targetTyScoped_subst hθ₂ hT)⟩
  | @cons Δ k h t T _ _ ihh iht =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ihh hρ hθ₁ hθ₂ hctx with ⟨vh₁, vh₂, hsh₁, hsh₂, hvh⟩
    rcases iht hρ hθ₁ hθ₂ hctx with ⟨vt₁, vt₂, hst₁, hst₂, hvt⟩
    have hper := valRel_isValPER hρ T
    exact ⟨.cons vh₁ vt₁, .cons vh₂ vt₂,
      tstepStar_trans (tstepStar_consL hsh₁) (tstepStar_consR (hper.valL _ _ hvh) hst₁),
      tstepStar_trans (tstepStar_consL hsh₂) (tstepStar_consR (hper.valR _ _ hvh) hst₂),
      .cons hvh hvt⟩
  | @listRec Δ k a r s n c _ _ _ _ _ ihs ihn ihc =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ihs hρ hθ₁ hθ₂ hctx with ⟨vs₁, vs₂, hss₁, hss₂, hvs⟩
    have hn_rel := ihn hρ hθ₁ hθ₂ hctx
    have hc_rel := ihc hρ hθ₁ hθ₂ hctx
    have hperA := valRel_isValPER hρ a
    have hperL := listValRel_isValPER hperA
    have hrec : ∀ {u₁ u₂ : TargetExpr}, ListValRel (ValRel ρ a) u₁ u₂ →
        ExprRel (ValRel ρ r)
          (.listRec (substTargetTy θ₁ a) (substTargetTy θ₁ r) u₁
            (substAll θ₁ γ₁ n) (substAll θ₁ γ₁ c))
          (.listRec (substTargetTy θ₂ a) (substTargetTy θ₂ r) u₂
            (substAll θ₂ γ₂ n) (substAll θ₂ γ₂ c)) := by
      intro u₁ u₂ hu
      induction hu with
      | nil _ _ _ _ =>
        exact exprRel_head_expand (tstepStar_single .listRecNil) (tstepStar_single .listRecNil) hn_rel
      | @cons h₁ t₁ h₂ t₂ hh ht ihu =>
        have hstep₁ : TStep
            (.listRec (substTargetTy θ₁ a) (substTargetTy θ₁ r) (.cons h₁ t₁)
              (substAll θ₁ γ₁ n) (substAll θ₁ γ₁ c))
            (.app (.app (.app (substAll θ₁ γ₁ c) h₁) t₁)
              (.listRec (substTargetTy θ₁ a) (substTargetTy θ₁ r) t₁
                (substAll θ₁ γ₁ n) (substAll θ₁ γ₁ c))) :=
          .listRecCons (hperA.valL _ _ hh) (hperL.valL _ _ ht)
        have hstep₂ : TStep
            (.listRec (substTargetTy θ₂ a) (substTargetTy θ₂ r) (.cons h₂ t₂)
              (substAll θ₂ γ₂ n) (substAll θ₂ γ₂ c))
            (.app (.app (.app (substAll θ₂ γ₂ c) h₂) t₂)
              (.listRec (substTargetTy θ₂ a) (substTargetTy θ₂ r) t₂
                (substAll θ₂ γ₂ n) (substAll θ₂ γ₂ c))) :=
          .listRecCons (hperA.valR _ _ hh) (hperL.valR _ _ ht)
        rcases hc_rel with ⟨_, _, hsc₁, hsc₂, _, _, _, _, hfn1⟩
        rcases hfn1 h₁ h₂ hh with ⟨_, _, hsf₁, hsf₂, _, _, _, _, hfn2⟩
        rcases hfn2 t₁ t₂ ht with ⟨vg₁, vg₂, hsg₁, hsg₂, hvg₁, hvg₂, _, _, hfn3⟩
        rcases ihu with ⟨vr₁, vr₂, hsr₁, hsr₂, hvr⟩
        have h1 : TStepStar
            (.app (.app (.app (substAll θ₁ γ₁ c) h₁) t₁)
              (.listRec (substTargetTy θ₁ a) (substTargetTy θ₁ r) t₁
                (substAll θ₁ γ₁ n) (substAll θ₁ γ₁ c)))
            (.app vg₁ vr₁) :=
          tstepStar_trans
            (tstepStar_appL (tstepStar_trans (tstepStar_appL (tstepStar_trans (tstepStar_appL hsc₁) hsf₁)) hsg₁))
            (tstepStar_appR hvg₁ hsr₁)
        have h2 : TStepStar
            (.app (.app (.app (substAll θ₂ γ₂ c) h₂) t₂)
              (.listRec (substTargetTy θ₂ a) (substTargetTy θ₂ r) t₂
                (substAll θ₂ γ₂ n) (substAll θ₂ γ₂ c)))
            (.app vg₂ vr₂) :=
          tstepStar_trans
            (tstepStar_appL (tstepStar_trans (tstepStar_appL (tstepStar_trans (tstepStar_appL hsc₂) hsf₂)) hsg₂))
            (tstepStar_appR hvg₂ hsr₂)
        exact exprRel_head_expand (tstepStar_trans (tstepStar_single hstep₁) h1)
          (tstepStar_trans (tstepStar_single hstep₂) h2) (hfn3 vr₁ vr₂ hvr)
    exact exprRel_head_expand (tstepStar_listRecS hss₁) (tstepStar_listRecS hss₂) (hrec hvs)
  | @binOp Δ k op a b _ _ iha ihb =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    cases op with
    | intEq =>
      rcases iha hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨na, rfl, rfl⟩⟩
      rcases ihb hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨nb, rfl, rfl⟩⟩
      exact ⟨.litBool (na == nb), .litBool (na == nb),
        tstepStar_trans (tstepStar_binOpL hsa₁)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
        tstepStar_trans (tstepStar_binOpL hsa₂)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
        ⟨na == nb, rfl, rfl⟩⟩
    | intLt =>
      rcases iha hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨na, rfl, rfl⟩⟩
      rcases ihb hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨nb, rfl, rfl⟩⟩
      exact ⟨.litBool (decide (na < nb)), .litBool (decide (na < nb)),
        tstepStar_trans (tstepStar_binOpL hsa₁)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
        tstepStar_trans (tstepStar_binOpL hsa₂)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
        ⟨decide (na < nb), rfl, rfl⟩⟩
    | intAdd =>
      rcases iha hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨na, rfl, rfl⟩⟩
      rcases ihb hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨nb, rfl, rfl⟩⟩
      exact ⟨.litInt (na + nb), .litInt (na + nb),
        tstepStar_trans (tstepStar_binOpL hsa₁)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
        tstepStar_trans (tstepStar_binOpL hsa₂)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
        ⟨na + nb, rfl, rfl⟩⟩
    | boolEq =>
      rcases iha hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨ba, rfl, rfl⟩⟩
      rcases ihb hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨bb, rfl, rfl⟩⟩
      exact ⟨.litBool (ba == bb), .litBool (ba == bb),
        tstepStar_trans (tstepStar_binOpL hsa₁)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
        tstepStar_trans (tstepStar_binOpL hsa₂)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
        ⟨ba == bb, rfl, rfl⟩⟩
    | boolAnd =>
      rcases iha hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨ba, rfl, rfl⟩⟩
      rcases ihb hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨bb, rfl, rfl⟩⟩
      exact ⟨.litBool (ba && bb), .litBool (ba && bb),
        tstepStar_trans (tstepStar_binOpL hsa₁)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
        tstepStar_trans (tstepStar_binOpL hsa₂)
          (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
        ⟨ba && bb, rfl, rfl⟩⟩
  | @unOp Δ k op a _ iha =>
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    cases op with
    | intNeg =>
      rcases iha hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨na, rfl, rfl⟩⟩
      exact ⟨.litInt (-na), .litInt (-na),
        tstepStar_trans (tstepStar_unOpE hsa₁) (tstepStar_single (.unOpVal rfl)),
        tstepStar_trans (tstepStar_unOpE hsa₂) (tstepStar_single (.unOpVal rfl)),
        ⟨-na, rfl, rfl⟩⟩
    | boolNot =>
      rcases iha hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨ba, rfl, rfl⟩⟩
      exact ⟨.litBool (!ba), .litBool (!ba),
        tstepStar_trans (tstepStar_unOpE hsa₁) (tstepStar_single (.unOpVal rfl)),
        tstepStar_trans (tstepStar_unOpE hsa₂) (tstepStar_single (.unOpVal rfl)),
        ⟨!ba, rfl, rfl⟩⟩

/-- Every closed well-typed target expression is `ExprRel`-self-related at any `IsValPER`
environment `ρ`. -/
theorem target_closed_self_rel {e : TargetExpr} {T : TargetTy}
    (ht : TargetTyping [] 0 e T) {ρ : Nat → Rel} (hρ : ∀ i, IsValPER (ρ i)) :
    ExprRel (ValRel ρ T) e e := by
  have h := target_fundamental ht hρ (θ₁ := TargetTy.tBVar) (θ₂ := TargetTy.tBVar)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (γ₁ := fun _ => none) (γ₂ := fun _ => none)
    ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h,
     fun _ _ h => by simp [lookupTargetCtx] at h⟩
  simpa [substAll_id] using h

/-- **Strong Termination Corollary (`target_terminates`):**
Every closed well-typed target Core `λ`-calculus expression evaluates in finitely many CBV steps
to a canonical value. -/
theorem target_terminates {e : TargetExpr} {T : TargetTy} (ht : TargetTyping [] 0 e T) :
    ∃ v, TStepStar e v ∧ IsVal v := by
  rcases target_closed_self_rel ht emptyRelEnv_isValPER with ⟨v, _, hs, _, hr⟩
  exact ⟨v, hs, (valRel_isValPER emptyRelEnv_isValPER T).valL _ _ hr⟩

/-! ### Section 3: Flagship Theorem 2 — Coherence Under Non-Overlapping Instances -/

/-- Congruence of `ExprRel` under `dictProj idx` on `dictTupleTy ts`. -/
theorem exprRel_dictProj {ρ : Nat → Rel} (hρ : ∀ i, IsValPER (ρ i)) :
    ∀ (idx : Nat) {ts : List TargetTy} {T : TargetTy} {e₁ e₂ : TargetExpr},
    ts[idx]? = some T →
    ExprRel (ValRel ρ (dictTupleTy ts)) e₁ e₂ →
    ExprRel (ValRel ρ T) (dictProj idx e₁) (dictProj idx e₂)
  | 0, [], _, _, _, hget, _ => by simp at hget
  | 0, T₀ :: rest, T, e₁, e₂, hget, hrel => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    rcases hrel with ⟨_, _, hs₁, hs₂, ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩⟩
    have hperA := valRel_isValPER hρ T₀
    have hperB := valRel_isValPER hρ (dictTupleTy rest)
    exact ⟨a₁, a₂,
      tstepStar_trans (tstepStar_fst hs₁) (tstepStar_single (.fstPair (hperA.valL _ _ ha) (hperB.valL _ _ hb))),
      tstepStar_trans (tstepStar_fst hs₂) (tstepStar_single (.fstPair (hperA.valR _ _ ha) (hperB.valR _ _ hb))),
      ha⟩
  | idx + 1, [], _, _, _, hget, _ => by simp at hget
  | idx + 1, T₀ :: rest, T, e₁, e₂, hget, hrel => by
    rcases hrel with ⟨_, _, hs₁, hs₂, ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩⟩
    have hperA := valRel_isValPER hρ T₀
    have hperB := valRel_isValPER hρ (dictTupleTy rest)
    have hsnd : ExprRel (ValRel ρ (dictTupleTy rest)) (.snd e₁) (.snd e₂) :=
      ⟨b₁, b₂,
        tstepStar_trans (tstepStar_snd hs₁) (tstepStar_single (.sndPair (hperA.valL _ _ ha) (hperB.valL _ _ hb))),
        tstepStar_trans (tstepStar_snd hs₂) (tstepStar_single (.sndPair (hperA.valR _ _ ha) (hperB.valR _ _ hb))),
        hb⟩
    exact exprRel_dictProj hρ idx (by simpa using hget) hsnd

/-- Congruence of `ExprRel` under `applyTArgs` against `wrapForall`. -/
theorem exprRel_applyTArgs {ρ : Nat → Rel} (hρ : ∀ i, IsValPER (ρ i)) :
    ∀ {args : List TargetTy} {T : TargetTy} {f₁ f₂ : TargetExpr},
    (∀ A, A ∈ args → TargetTyScoped 0 A) →
    ExprRel (ValRel ρ (wrapForall args.length T)) f₁ f₂ →
    ExprRel (ValRel ρ (instTargetTy args T)) (applyTArgs f₁ args) (applyTArgs f₂ args)
  | [], T, _, _, _, hf => by simpa [applyTArgs, wrapForall, instTargetTy_nil] using hf
  | A₀ :: rest, T, f₁, f₂, hargs, hf => by
    have hf' : ExprRel (ValRel ρ (wrapForall rest.length (.tForall T))) f₁ f₂ := by
      simpa [List.length_cons, wrapForall_succ_right] using hf
    have hrest := exprRel_applyTArgs hρ (fun A hA => hargs A (by simp [hA])) hf'
    have hinst : instTargetTy rest (.tForall T) =
        .tForall (substTargetTy (upTySubst (instTargetSubst rest)) T) := rfl
    rw [hinst] at hrest
    rcases hrest with ⟨_, _, hsf₁, hsf₂, _, _, _, _, hfn⟩
    have hA₀ := hargs A₀ (by simp)
    have hR := valRel_isValPER hρ A₀
    rcases hfn A₀ A₀ (ValRel ρ A₀) hA₀ hA₀ hR with ⟨w₁, w₂, hsw₁, hsw₂, hw⟩
    refine ⟨w₁, w₂, tstepStar_trans (tstepStar_tApp hsf₁) hsw₁,
      tstepStar_trans (tstepStar_tApp hsf₂) hsw₂, ?_⟩
    rw [← substTargetTy0_up_instTarget, substTargetTy0, valRel_subst]
    exact (valRel_env_congr (fun i _ _ => by cases i <;> exact Iff.rfl) _ w₁ w₂).mp hw

/-- Congruence of `ExprRel` under `applyArgs` against `wrapArrows`. -/
theorem exprRel_applyArgs {ρ : Nat → Rel} :
    ∀ {as : List TargetTy} {es₁ es₂ : List TargetExpr} {T : TargetTy} {f₁ f₂ : TargetExpr},
    ExprRel (ValRel ρ (wrapArrows as T)) f₁ f₂ →
    es₁.length = as.length → es₂.length = as.length →
    (∀ (i : Nat) (e₁ e₂ : TargetExpr) (A : TargetTy),
      es₁[i]? = some e₁ → es₂[i]? = some e₂ → as[i]? = some A →
      ExprRel (ValRel ρ A) e₁ e₂) →
    ExprRel (ValRel ρ T) (applyArgs f₁ es₁) (applyArgs f₂ es₂)
  | [], [], [], _, _, _, hf, _, _, _ => hf
  | A :: restA, e₁ :: rest₁, e₂ :: rest₂, T, f₁, f₂, hf, hl₁, hl₂, helems => by
    rcases hf with ⟨_, _, hsf₁, hsf₂, hvf₁, hvf₂, _, _, hfn⟩
    rcases helems 0 e₁ e₂ A (by simp) (by simp) (by simp) with ⟨va₁, va₂, hsa₁, hsa₂, hva⟩
    have happ : ExprRel (ValRel ρ (wrapArrows restA T)) (.app f₁ e₁) (.app f₂ e₂) :=
      exprRel_head_expand
        (tstepStar_trans (tstepStar_appL hsf₁) (tstepStar_appR hvf₁ hsa₁))
        (tstepStar_trans (tstepStar_appL hsf₂) (tstepStar_appR hvf₂ hsa₂))
        (hfn va₁ va₂ hva)
    exact exprRel_applyArgs (as := restA) (es₁ := rest₁) (es₂ := rest₂) happ
      (by simpa using hl₁) (by simpa using hl₂)
      (fun i u₁ u₂ B hu₁ hu₂ hB =>
        helems (i + 1) u₁ u₂ B (by simpa using hu₁) (by simpa using hu₂) (by simpa using hB))
  | [], _ :: _, _, _, _, _, _, hl₁, _, _ => by simp at hl₁
  | [], [], _ :: _, _, _, _, _, _, hl₂, _ => by simp at hl₂
  | _ :: _, [], _, _, _, _, _, hl₁, _, _ => by simp at hl₁
  | _ :: _, _ :: _, [], _, _, _, _, _, hl₂, _ => by simp at hl₂

mutual

/-- **Syntactic Uniqueness of Instance-Only Derivations (`instOnly_unique`):**
Under a non-overlapping class environment `NonOverlapping E`, any two instance-only entailment
derivations `d₁, d₂ : EntailsDeriv E [] π` are propositionally equal (`d₁ = d₂`). -/
theorem instOnly_unique {E : ClassEnv} (hno : NonOverlapping E) :
    ∀ {π : Pred} (d₁ d₂ : EntailsDeriv E [] π),
    IsInstanceOnly d₁ → IsInstanceOnly d₂ → d₁ = d₂
  | _, .byAssump _ _ hi, _, _, _ => absurd hi (by simp)
  | _, .bySuper _ _ _ _ _ _, _, h₁, _ => False.elim h₁
  | _, .byInst inst₁ hmem₁ args₁ hlen₁ subs₁, d₂, h₁, h₂ => by
    have hheq : ∀ {π' : Pred} (d₂' : EntailsDeriv E [] π'),
        π' = ⟨inst₁.cls, instTy args₁ inst₁.headTy⟩ →
        IsInstanceOnly d₂' →
        HEq (EntailsDeriv.byInst (P := []) inst₁ hmem₁ args₁ hlen₁ subs₁) d₂' := by
      intro π' d₂' hπ h₂'
      cases d₂' with
      | byAssump _ _ hi => exact absurd hi (by simp)
      | bySuper _ _ _ _ _ _ => exact False.elim h₂'
      | @byInst inst₂ hmem₂ args₂ hlen₂ subs₂ =>
        have hcls : inst₁.cls = inst₂.cls := (congrArg Pred.cls hπ).symm
        have hty : instTy args₁ inst₁.headTy = instTy args₂ inst₂.headTy :=
          (congrArg Pred.ty hπ).symm
        rcases hno inst₁ hmem₁ inst₂ hmem₂ args₁ args₂ hlen₁ hlen₂ hcls hty with ⟨rfl, rfl⟩
        have hsubs := instOnlyList_unique hno subs₁ subs₂ h₁ h₂'
        subst hsubs; exact HEq.rfl
    exact eq_of_heq (hheq d₂ rfl h₂)

/-- List counterpart of `instOnly_unique`. -/
theorem instOnlyList_unique {E : ClassEnv} (hno : NonOverlapping E) :
    ∀ {Q : List Pred} (ds₁ ds₂ : EntailsListDeriv E [] Q),
    IsInstanceOnlyList ds₁ → IsInstanceOnlyList ds₂ → ds₁ = ds₂
  | _, .nil, .nil, _, _ => rfl
  | _, .cons hd₁ tl₁, .cons hd₂ tl₂, h₁, h₂ => by
    have hh := instOnly_unique hno hd₁ hd₂ h₁.1 h₂.1
    have ht := instOnlyList_unique hno tl₁ tl₂ h₁.2 h₂.2
    subst hh; subst ht; rfl

end

/-- Superclass-dictionary coherence law: for every declared instance `inst` and every direct
superclass `c₂` at position `j` of `inst.cls`, projecting the `j`-th superclass dictionary from
any ground instance-only instantiation of `inst` is semantically equivalent (`ExprRel`) to an
instance-only derivation of `⟨c₂, instTy args inst.headTy⟩`. -/
def SuperDictCoherent (E : ClassEnv) (instEnv : InstDictEnv E) : Prop :=
  ∀ (inst : InstDecl) (hmem : inst ∈ E.instances)
    (j : Nat) (c₂ : ClassId),
    (E.superclassesOf inst.cls)[j]? = some c₂ →
    ∀ (args : List Ty) (hlen : args.length = inst.arity),
    (∀ t, t ∈ args → TyBVarScoped 0 t) →
    ∀ (subs : EntailsListDeriv E [] (inst.context.map (instPred args))),
    IsInstanceOnlyList subs →
    ∃ (dSup : EntailsDeriv E [] ⟨c₂, instTy args inst.headTy⟩),
      IsInstanceOnly dSup ∧
      ExprRel (ValRel emptyRelEnv (dictTy E ⟨c₂, instTy args inst.headTy⟩))
        (dictProj j (elabEntails instEnv (.byInst inst hmem args hlen subs)))
        (elabEntails instEnv dSup)

/-- Complete Wadler–Blott coherent class environment packaging well-formedness, head coverage,
non-overlapping instances, well-typed dictionary implementations, and superclass-dictionary
coherence. -/
structure CoherentClassEnv (E : ClassEnv) (instEnv : InstDictEnv E) : Prop where
  -- Well-formed acyclic class hierarchy and scoped declarations.
  wf : WellFormedClassEnv E
  -- Paterson head-variable coverage.
  headCovers : HeadCoversVars E
  -- Non-overlapping instance heads.
  nonOverlapping : NonOverlapping E
  -- Well-typed instance dictionary transformer implementations.
  wellTypedInsts : WellTypedInstEnv E instEnv
  -- Superclass dictionary projections agree semantically with instance-only derivations.
  superCoherent : SuperDictCoherent E instEnv

mutual

/-- Superclass-elimination normalization: under `CoherentClassEnv`, every closed derivation
`d : EntailsDeriv E [] π` is `ExprRel`-equivalent to an instance-only derivation `d'`. -/
theorem entails_elimSuper_equiv {E : ClassEnv} {instEnv : InstDictEnv E}
    (hcoh : CoherentClassEnv E instEnv) :
    ∀ {π : Pred} (d : EntailsDeriv E [] π), PredScoped 0 π →
    ∃ d' : EntailsDeriv E [] π, IsInstanceOnly d' ∧
      ExprRel (ValRel emptyRelEnv (dictTy E π))
        (elabEntails instEnv d) (elabEntails instEnv d')
  | _, .byAssump _ _ hi, _ => absurd hi (by simp)
  | _, .bySuper c₁ c₂ τ j hsup d₀, hπ => by
    rcases entails_elimSuper_equiv hcoh d₀ hπ with ⟨d₀', hio₀, hrel₀⟩
    cases d₀' with
    | byAssump _ _ hi => simp at hi
    | bySuper _ _ _ _ _ _ => exact False.elim hio₀
    | byInst inst hmem args hlen subs' =>
      have hargs_sc : ∀ t, t ∈ args → TyBVarScoped 0 t := by
        intro t ht
        rcases List.getElem_of_mem ht with ⟨i, hi, rfl⟩
        exact tyBVarScoped_of_instTy_occurs (hcoh.headCovers inst hmem i (by omega)) hi hπ
      rcases hcoh.superCoherent inst hmem j c₂ hsup args hlen hargs_sc subs' hio₀ with
        ⟨dSup, hioSup, hrelSup⟩
      unfold ClassEnv.superclassesOf at hsup
      cases hfc : E.findClass inst.cls with
      | none => simp [hfc] at hsup
      | some cd =>
        simp only [hfc] at hsup
        rw [dictTy_unfold hcoh.wf hfc (instTy args inst.headTy)] at hrel₀
        have hlt : j < cd.superclasses.length := by
          cases hdec : decide (j < cd.superclasses.length) with
          | true => exact of_decide_eq_true hdec
          | false =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hdec))] at hsup
            simp at hsup
        have hget : (cd.superclasses.map (fun s => dictTy E ⟨s, instTy args inst.headTy⟩) ++
            cd.methods.map (fun (_, mty) => transTy (instTy [instTy args inst.headTy] mty)))[j]? =
            some (dictTy E ⟨c₂, instTy args inst.headTy⟩) := by
          rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map, hsup]; rfl
        have hproj := exprRel_dictProj emptyRelEnv_isValPER j hget hrel₀
        have hper := valRel_isValPER emptyRelEnv_isValPER (dictTy E ⟨c₂, instTy args inst.headTy⟩)
        exact ⟨dSup, hioSup, exprRel_trans hper hproj hrelSup⟩
  | _, .byInst inst hmem args hlen subs, hπ => by
    have hargs_sc : ∀ t, t ∈ args → TyBVarScoped 0 t := by
      intro t ht
      rcases List.getElem_of_mem ht with ⟨i, hi, rfl⟩
      exact tyBVarScoped_of_instTy_occurs (hcoh.headCovers inst hmem i (by omega)) hi hπ
    have hctx_sc : ∀ q, q ∈ inst.context.map (instPred args) → PredScoped 0 q := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p₀, hp₀, rfl⟩
      have hwf_p := ((hcoh.wf.insts_wf inst hmem).2.2 p₀ hp₀).1
      exact tyBVarScoped_instTy hargs_sc (tyBVarScoped_mono (by omega) hwf_p)
    rcases entailsList_elimSuper_equiv hcoh subs hctx_sc with ⟨subs', hio', hrels⟩
    refine ⟨.byInst inst hmem args hlen subs', hio', ?_⟩
    have himpl := target_closed_self_rel (hcoh.wellTypedInsts inst hmem) emptyRelEnv_isValPER
    have himpl_w : ExprRel (ValRel emptyRelEnv
        (wrapForall (args.map transTy).length
          (wrapArrows (inst.context.map (dictTy E)) (dictTy E ⟨inst.cls, inst.headTy⟩))))
        (instEnv.impl inst) (instEnv.impl inst) := by simpa [instDictTy, hlen] using himpl
    have htapp := exprRel_applyTArgs emptyRelEnv_isValPER
      (fun A hA => by
        rcases List.mem_map.mp hA with ⟨t, ht, rfl⟩
        exact targetTyScoped_transTy (hargs_sc t ht)) himpl_w
    rw [instTargetTy, substTargetTy_wrapArrows] at htapp
    have hhead : substTargetTy (instTargetSubst (args.map transTy))
        (dictTy E ⟨inst.cls, inst.headTy⟩) =
        dictTy E ⟨inst.cls, instTy args inst.headTy⟩ := by
      simpa [instPred, instTargetTy] using (dictTy_inst hcoh.wf args ⟨inst.cls, inst.headTy⟩).symm
    have hargs_ty : (inst.context.map (dictTy E)).map
        (substTargetTy (instTargetSubst (args.map transTy))) =
        (inst.context.map (instPred args)).map (dictTy E) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _; simp only [Function.comp_apply]; exact (dictTy_inst hcoh.wf args p).symm
    rw [hhead, hargs_ty] at htapp
    have hl₁ := (elabEntailsList_typed hcoh.wf hcoh.headCovers hcoh.wellTypedInsts
      (P := []) (Γ := []) (k := 0) subs hctx_sc).1
    have hl₂ := (elabEntailsList_typed hcoh.wf hcoh.headCovers hcoh.wellTypedInsts
      (P := []) (Γ := []) (k := 0) subs' hctx_sc).1
    refine exprRel_applyArgs htapp (by simp [hl₁]) (by simp [hl₂]) ?_
    intro i e₁ e₂ A he₁ he₂ hA
    rw [List.getElem?_map] at hA
    cases hq : (inst.context.map (instPred args))[i]? with
    | none => simp [hq] at hA
    | some q =>
      simp only [hq, Option.map_some, Option.some.injEq] at hA; subst hA
      exact hrels i e₁ e₂ q he₁ he₂ hq

/-- List counterpart of `entails_elimSuper_equiv`. -/
theorem entailsList_elimSuper_equiv {E : ClassEnv} {instEnv : InstDictEnv E}
    (hcoh : CoherentClassEnv E instEnv) :
    ∀ {Q : List Pred} (ds : EntailsListDeriv E [] Q), (∀ q, q ∈ Q → PredScoped 0 q) →
    ∃ ds' : EntailsListDeriv E [] Q, IsInstanceOnlyList ds' ∧
      ∀ (i : Nat) (e₁ e₂ : TargetExpr) (q : Pred),
        (elabEntailsList instEnv ds)[i]? = some e₁ →
        (elabEntailsList instEnv ds')[i]? = some e₂ →
        Q[i]? = some q →
        ExprRel (ValRel emptyRelEnv (dictTy E q)) e₁ e₂
  | _, .nil, _ => ⟨.nil, trivial, fun _ _ _ _ he₁ _ _ => by simp [elabEntailsList] at he₁⟩
  | _, .cons hd tl, hQ => by
    rcases entails_elimSuper_equiv hcoh hd (hQ _ (by simp)) with ⟨hd', hio_hd, hrel_hd⟩
    rcases entailsList_elimSuper_equiv hcoh tl (fun q hq => hQ q (by simp [hq])) with
      ⟨tl', hio_tl, hrel_tl⟩
    refine ⟨.cons hd' tl', ⟨hio_hd, hio_tl⟩, ?_⟩
    intro i e₁ e₂ q he₁ he₂ hq
    cases i with
    | zero =>
      simp only [elabEntailsList, List.getElem?_cons_zero, Option.some.injEq] at he₁ he₂ hq
      subst he₁; subst he₂; subst hq; exact hrel_hd
    | succ i' =>
      exact hrel_tl i' e₁ e₂ q (by simpa [elabEntailsList] using he₁)
        (by simpa [elabEntailsList] using he₂) (by simpa using hq)

end

/-- **Entailment Coherence Theorem (`wb89_entails_coherence`):**
Under a coherent class environment `CoherentClassEnv E instEnv`, ANY two closed entailment
derivations `d₁, d₂ : EntailsDeriv E [] π` (even traversing different superclass paths)
elaborate to semantically equivalent (`ExprRel`) target dictionary expressions! -/
theorem wb89_entails_coherence {E : ClassEnv} {instEnv : InstDictEnv E}
    (hcoh : CoherentClassEnv E instEnv)
    {π : Pred} (hπ : PredScoped 0 π) (d₁ d₂ : EntailsDeriv E [] π) :
    ExprRel (ValRel emptyRelEnv (dictTy E π))
      (elabEntails instEnv d₁) (elabEntails instEnv d₂) := by
  rcases entails_elimSuper_equiv hcoh d₁ hπ with ⟨d₁', hio₁, hrel₁⟩
  rcases entails_elimSuper_equiv hcoh d₂ hπ with ⟨d₂', hio₂, hrel₂⟩
  have heq : d₁' = d₂' := instOnly_unique hcoh.nonOverlapping d₁' d₂' hio₁ hio₂
  subst heq
  have hper := valRel_isValPER emptyRelEnv_isValPER (dictTy E π)
  exact exprRel_trans hper hrel₁ (exprRel_symm hper hrel₂)

/-- Predicate-context coherence invariant at type-binder depth `k`: any two entailment
derivations of the same predicate `π` from `P` elaborate to `ExprRel`-equivalent dictionary
terms under every `ValRel ρ`-related closing substitution. -/
def PredCtxCoherent (E : ClassEnv) (instEnv : InstDictEnv E) (k : Nat) (P : List Pred) : Prop :=
  ∀ {π : Pred}, PredScoped k π →
  ∀ (d₁ d₂ : EntailsDeriv E P π),
  ∀ {ρ : Nat → Rel}, (∀ i, IsValPER (ρ i)) →
  ∀ {θ₁ θ₂ : Nat → TargetTy},
  (∀ i, i < k → TargetTyScoped 0 (θ₁ i)) →
  (∀ i, i < k → TargetTyScoped 0 (θ₂ i)) →
  ∀ {γ₁ γ₂ : TVar → Option TargetExpr},
  RelCtxValid ρ (dictEnv E 0 P) γ₁ γ₂ →
  ExprRel (ValRel ρ (dictTy E π))
    (substAll θ₁ γ₁ (elabEntails instEnv d₁))
    (substAll θ₂ γ₂ (elabEntails instEnv d₂))

/-- Helper: `ValRel ρ T` is independent of `ρ` on closed target types `TargetTyScoped 0 T`. -/
theorem valRel_closed_irrel {ρ₁ ρ₂ : Nat → Rel} {T : TargetTy} (hT : TargetTyScoped 0 T) :
    ∀ v₁ v₂, ValRel ρ₁ T v₁ v₂ ↔ ValRel ρ₂ T v₁ v₂ := by
  have haux : ∀ {k : Nat} {T : TargetTy} (hs : TargetTyScoped k T)
      {ρ₁ ρ₂ : Nat → Rel}, (∀ i, i < k → ∀ a b, ρ₁ i a b ↔ ρ₂ i a b) →
      ∀ v₁ v₂, ValRel ρ₁ T v₁ v₂ ↔ ValRel ρ₂ T v₁ v₂ := by
    intro k T
    induction T generalizing k with
    | tBVar i => intro hs ρ₁ ρ₂ h; exact h i hs
    | tTVar _ | tInt | tBool | tUnit => intros; exact Iff.rfl
    | tArr A B iha ihb =>
      intro hs ρ₁ ρ₂ h v₁ v₂; simp only [ValRel, ExprRel]
      constructor
      · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun u₁ u₂ hu => ?_⟩
        rcases hv.2.2.2.2 u₁ u₂ ((iha hs.1 h u₁ u₂).mpr hu) with ⟨w₁, w₂, hs₁, hs₂, hw⟩
        exact ⟨w₁, w₂, hs₁, hs₂, (ihb hs.2 h w₁ w₂).mp hw⟩
      · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun u₁ u₂ hu => ?_⟩
        rcases hv.2.2.2.2 u₁ u₂ ((iha hs.1 h u₁ u₂).mp hu) with ⟨w₁, w₂, hs₁, hs₂, hw⟩
        exact ⟨w₁, w₂, hs₁, hs₂, (ihb hs.2 h w₁ w₂).mpr hw⟩
    | tPair A B iha ihb =>
      intro hs ρ₁ ρ₂ h v₁ v₂; simp only [ValRel]
      constructor
      · rintro ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
        exact ⟨a₁, b₁, a₂, b₂, rfl, rfl, (iha hs.1 h _ _).mp ha, (ihb hs.2 h _ _).mp hb⟩
      · rintro ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
        exact ⟨a₁, b₁, a₂, b₂, rfl, rfl, (iha hs.1 h _ _).mpr ha, (ihb hs.2 h _ _).mpr hb⟩
    | tList A iha =>
      intro hs ρ₁ ρ₂ h v₁ v₂
      constructor
      · intro hl; induction hl with
        | nil A₁ A₂ h₁ h₂ => exact .nil A₁ A₂ h₁ h₂
        | cons hr _ ih => exact .cons ((iha hs h _ _).mp hr) ih
      · intro hl; induction hl with
        | nil A₁ A₂ h₁ h₂ => exact .nil A₁ A₂ h₁ h₂
        | cons hr _ ih => exact .cons ((iha hs h _ _).mpr hr) ih
    | tForall B ih =>
      intro hs ρ₁ ρ₂ h v₁ v₂; simp only [ValRel, ExprRel]
      constructor
      · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
        rcases hv.2.2.2.2 T₁ T₂ R hT₁ hT₂ hR with ⟨w₁, w₂, hs₁, hs₂, hw⟩
        exact ⟨w₁, w₂, hs₁, hs₂, (ih hs (fun i hi a b => by
          cases i with | zero => exact Iff.rfl | succ j => exact h j (by omega) a b) w₁ w₂).mp hw⟩
      · intro hv; refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
        rcases hv.2.2.2.2 T₁ T₂ R hT₁ hT₂ hR with ⟨w₁, w₂, hs₁, hs₂, hw⟩
        exact ⟨w₁, w₂, hs₁, hs₂, (ih hs (fun i hi a b => by
          cases i with | zero => exact Iff.rfl | succ j => exact h j (by omega) a b) w₁ w₂).mpr hw⟩
  exact haux hT (fun _ hi => absurd hi (Nat.not_lt_zero _))

/-- `substAll θ γ e = e` whenever `e` is closed (`TargetTyping [] 0 e T`). -/
theorem substAll_of_closed_typed {e : TargetExpr} {T : TargetTy}
    (ht : TargetTyping [] 0 e T) (θ : Nat → TargetTy) (γ : TVar → Option TargetExpr) :
    substAll θ γ e = e := by
  have haux : ∀ {Δ : TargetCtx} {k : Nat} {e : TargetExpr} {T : TargetTy},
      TargetTyping Δ k e T →
      ∀ {θ : Nat → TargetTy} {γ : TVar → Option TargetExpr},
      (∀ i, i < k → θ i = .tBVar i) →
      (∀ x A, lookupTargetCtx Δ x = some A → γ x = none) →
      substAll θ γ e = e := by
    intro Δ k e T ht'
    induction ht' with
    | litInt _ | litBool _ | litUnit => intros; rfl
    | var hlook => intro θ γ _ hγ; simp [substAll, hγ _ _ hlook]
    | @lam Δ k x argTy resTy body harg _ ih =>
      intro θ γ hθ hγ
      simp only [substAll, TargetExpr.lam.injEq, true_and]
      refine ⟨substTargetTy_id_scoped harg hθ, ih hθ ?_⟩
      intro y A hy
      simp only [lookupTargetCtx] at hy
      by_cases hxy : (x == y) = true
      · have hyx : (y == x) = true := by
          have := beq_iff_eq.mp hxy; subst this; exact beq_self_eq_true _
        simp [hyx]
      · simp only [hxy, Bool.false_eq_true, ite_false] at hy
        by_cases hyx : (y == x) = true <;> simp [hyx, hγ y A hy]
    | app _ _ ihf iha => intro θ γ hθ hγ; simp [substAll, ihf hθ hγ, iha hθ hγ]
    | @tLam Δ k body T _ ih =>
      intro θ γ hθ hγ
      simp only [substAll, TargetExpr.tLam.injEq]
      refine ih (fun i hi => by
        cases i with
        | zero => rfl
        | succ j => simp [upTySubst, liftTargetTy, hθ j (by omega), renTargetTy])
        (fun y A hy => by
          rw [lookupTargetCtx_ren] at hy
          cases hl : lookupTargetCtx Δ y with
          | none => simp [hl] at hy
          | some A₀ => simp [hγ y A₀ hl])
    | @tApp Δ k f body argTy _ harg ih =>
      intro θ γ hθ hγ; simp [substAll, ih hθ hγ, substTargetTy_id_scoped harg hθ]
    | @letE Δ k x rhs body T₁ T₂ _ _ ihr ihb =>
      intro θ γ hθ hγ
      simp only [substAll, TargetExpr.letE.injEq, true_and]
      refine ⟨ihr hθ hγ, ihb hθ ?_⟩
      intro y A hy
      simp only [lookupTargetCtx] at hy
      by_cases hxy : (x == y) = true
      · have hyx : (y == x) = true := by
          have := beq_iff_eq.mp hxy; subst this; exact beq_self_eq_true _
        simp [hyx]
      · simp only [hxy, Bool.false_eq_true, ite_false] at hy
        by_cases hyx : (y == x) = true <;> simp [hyx, hγ y A hy]
    | ifE _ _ _ ihc iht ihf => intro θ γ hθ hγ; simp [substAll, ihc hθ hγ, iht hθ hγ, ihf hθ hγ]
    | pair _ _ iha ihb => intro θ γ hθ hγ; simp [substAll, iha hθ hγ, ihb hθ hγ]
    | fst _ ih => intro θ γ hθ hγ; simp [substAll, ih hθ hγ]
    | snd _ ih => intro θ γ hθ hγ; simp [substAll, ih hθ hγ]
    | nil hT => intro θ γ hθ _; simp [substAll, substTargetTy_id_scoped hT hθ]
    | cons _ _ ihh iht => intro θ γ hθ hγ; simp [substAll, ihh hθ hγ, iht hθ hγ]
    | listRec ha hr _ _ _ ihs ihn ihc =>
      intro θ γ hθ hγ
      simp [substAll, substTargetTy_id_scoped ha hθ, substTargetTy_id_scoped hr hθ,
        ihs hθ hγ, ihn hθ hγ, ihc hθ hγ]
    | binOp _ _ iha ihb => intro θ γ hθ hγ; simp [substAll, iha hθ hγ, ihb hθ hγ]
    | unOp _ iha => intro θ γ hθ hγ; simp [substAll, iha hθ hγ]
  exact haux ht (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ h => by simp [lookupTargetCtx] at h)

/-- The empty predicate context `[]` at depth `0` is ALWAYS `PredCtxCoherent` under any
`CoherentClassEnv`. -/
theorem predCtxCoherent_nil {E : ClassEnv} {instEnv : InstDictEnv E}
    (hcoh : CoherentClassEnv E instEnv) :
    PredCtxCoherent E instEnv 0 [] := by
  intro π hπ d₁ d₂ ρ _ θ₁ θ₂ _ _ γ₁ γ₂ _
  have ht₁ := elabEntails_typed hcoh.wf hcoh.headCovers hcoh.wellTypedInsts (Γ := []) d₁ hπ
  have ht₂ := elabEntails_typed hcoh.wf hcoh.headCovers hcoh.wellTypedInsts (Γ := []) d₂ hπ
  rw [substAll_of_closed_typed ht₁, substAll_of_closed_typed ht₂]
  rcases wb89_entails_coherence hcoh hπ d₁ d₂ with ⟨v₁, v₂, hs₁, hs₂, hr⟩
  have hcl : TargetTyScoped 0 (dictTy E π) := targetTyScoped_dictTy hcoh.wf hπ
  exact ⟨v₁, v₂, hs₁, hs₂, (valRel_closed_irrel hcl v₁ v₂).mp hr⟩

/-- Any predicate context `P` with unique entailment derivations is automatically
`PredCtxCoherent` via `target_fundamental`. -/
theorem predCtxCoherent_of_unique {E : ClassEnv} {instEnv : InstDictEnv E}
    (hwf : WellFormedClassEnv E) (hcov : HeadCoversVars E) (hwt : WellTypedInstEnv E instEnv)
    {k : Nat} {P : List Pred}
    (huniq : ∀ {π : Pred} (d₁ d₂ : EntailsDeriv E P π), d₁ = d₂) :
    PredCtxCoherent E instEnv k P := by
  intro π hπ d₁ d₂ ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
  rw [huniq d₁ d₂]
  have ht : TargetTyping (dictEnv E 0 P) k (elabEntails instEnv d₂) (dictTy E π) := by
    simpa [transEnv, srcEnv] using elabEntails_typed hwf hcov hwt (Γ := []) d₂ hπ
  exact target_fundamental ht hρ hθ₁ hθ₂ hctx

/-- Inductive predicate asserting that every `letPoly` binding inside `e` introduces a
`PredCtxCoherent` predicate context. -/
def CoherentLetCtxs (E : ClassEnv) (instEnv : InstDictEnv E) :
    Nat → List Pred → SrcExpr → Prop
  | _, _, .litInt _ => True
  | _, _, .litBool _ => True
  | _, _, .litUnit => True
  | _, _, .var _ _ => True
  | _, _, .method _ _ _ => True
  | _, _, .nil _ => True
  | k, P, .lam _ _ body => CoherentLetCtxs E instEnv k P body
  | k, P, .app f a => CoherentLetCtxs E instEnv k P f ∧ CoherentLetCtxs E instEnv k P a
  | k, P, .letPoly _ σ rhs body =>
      PredCtxCoherent E instEnv (σ.arity + k) (P.map (liftPred σ.arity) ++ σ.qual.preds) ∧
      CoherentLetCtxs E instEnv (σ.arity + k) (P.map (liftPred σ.arity) ++ σ.qual.preds) rhs ∧
      CoherentLetCtxs E instEnv k P body
  | k, P, .ifE c t f =>
      CoherentLetCtxs E instEnv k P c ∧ CoherentLetCtxs E instEnv k P t ∧
      CoherentLetCtxs E instEnv k P f
  | k, P, .pair a b => CoherentLetCtxs E instEnv k P a ∧ CoherentLetCtxs E instEnv k P b
  | k, P, .fst e => CoherentLetCtxs E instEnv k P e
  | k, P, .snd e => CoherentLetCtxs E instEnv k P e
  | k, P, .cons h t => CoherentLetCtxs E instEnv k P h ∧ CoherentLetCtxs E instEnv k P t
  | k, P, .listRec _ _ s n c =>
      CoherentLetCtxs E instEnv k P s ∧ CoherentLetCtxs E instEnv k P n ∧
      CoherentLetCtxs E instEnv k P c
  | k, P, .binOp _ a b => CoherentLetCtxs E instEnv k P a ∧ CoherentLetCtxs E instEnv k P b
  | k, P, .unOp _ a => CoherentLetCtxs E instEnv k P a

/-- Helper: `PredCtxCoherent` lifts to `EntailsListDeriv`. -/
theorem predCtxCoherent_list {E : ClassEnv} {instEnv : InstDictEnv E} {k : Nat} {P : List Pred}
    (hP : PredCtxCoherent E instEnv k P)
    {ρ : Nat → Rel} (hρ : ∀ i, IsValPER (ρ i))
    {θ₁ θ₂ : Nat → TargetTy}
    (hθ₁ : ∀ i, i < k → TargetTyScoped 0 (θ₁ i))
    (hθ₂ : ∀ i, i < k → TargetTyScoped 0 (θ₂ i))
    {γ₁ γ₂ : TVar → Option TargetExpr}
    (hctx : RelCtxValid ρ (dictEnv E 0 P) γ₁ γ₂) :
    ∀ {Q : List Pred} (ds₁ ds₂ : EntailsListDeriv E P Q),
    (∀ q, q ∈ Q → PredScoped k q) →
    (elabEntailsList instEnv ds₁).length = Q.length ∧
    (elabEntailsList instEnv ds₂).length = Q.length ∧
    ∀ (i : Nat) (e₁ e₂ : TargetExpr) (q : Pred),
      (elabEntailsList instEnv ds₁)[i]? = some e₁ →
      (elabEntailsList instEnv ds₂)[i]? = some e₂ →
      Q[i]? = some q →
      ExprRel (ValRel ρ (dictTy E q)) (substAll θ₁ γ₁ e₁) (substAll θ₂ γ₂ e₂)
  | [], .nil, .nil, _ => ⟨rfl, rfl, fun _ _ _ _ he₁ _ _ => by simp [elabEntailsList] at he₁⟩
  | _ :: _, .cons hd₁ tl₁, .cons hd₂ tl₂, hQ => by
    have hhd := hP (hQ _ (by simp)) hd₁ hd₂ hρ hθ₁ hθ₂ hctx
    have htl := predCtxCoherent_list hP hρ hθ₁ hθ₂ hctx tl₁ tl₂ (fun q hq => hQ q (by simp [hq]))
    refine ⟨by simp [elabEntailsList, htl.1], by simp [elabEntailsList, htl.2.1], ?_⟩
    intro i e₁ e₂ q he₁ he₂ hq
    cases i with
    | zero =>
      simp only [elabEntailsList, List.getElem?_cons_zero, Option.some.injEq] at he₁ he₂ hq
      subst he₁; subst he₂; subst hq; exact hhd
    | succ i' =>
      exact htl.2.2 i' e₁ e₂ q (by simpa [elabEntailsList] using he₁)
        (by simpa [elabEntailsList] using he₂) (by simpa using hq)

/-- Helper: `RelCtxValid` restricts from `transEnv E P Γ` to `dictEnv E 0 P`. -/
theorem relCtxValid_restrict_dict {E : ClassEnv} {P : List Pred} {Γ : SrcCtx}
    {ρ : Nat → Rel} {γ₁ γ₂ : TVar → Option TargetExpr}
    (hctx : RelCtxValid ρ (transEnv E P Γ) γ₁ γ₂) :
    RelCtxValid ρ (dictEnv E 0 P) γ₁ γ₂ :=
  ⟨hctx.closed₁, hctx.closed₂, fun x A hx =>
    hctx.lookup x A (by unfold transEnv; rw [lookupTargetCtx_append, hx])⟩

/-- Helper: general open-context elaboration coherence for `wrapDictLams`. -/
theorem exprRel_wrapDictLams {E : ClassEnv} (hwf : WellFormedClassEnv E) :
    ∀ (offset : Nat) (Q : List Pred) {Δ : TargetCtx} {k : Nat}
      {body₁ body₂ : TargetExpr} {T : TargetTy}
      {ρ : Nat → Rel}, (∀ i, IsValPER (ρ i)) →
      ∀ {θ₁ θ₂ : Nat → TargetTy},
      (∀ i, i < k → TargetTyScoped 0 (θ₁ i)) →
      (∀ i, i < k → TargetTyScoped 0 (θ₂ i)) →
      ∀ {γ₁ γ₂ : TVar → Option TargetExpr},
      RelCtxValid ρ Δ γ₁ γ₂ →
      (∀ q, q ∈ Q → PredScoped k q) →
      (∀ j, offset ≤ j → lookupTargetCtx Δ (.dict j) = none) →
      TargetTyping (dictEnv E offset Q ++ Δ) k body₁ T →
      TargetTyping (dictEnv E offset Q ++ Δ) k body₂ T →
      (∀ γ₁' γ₂', RelCtxValid ρ (dictEnv E offset Q ++ Δ) γ₁' γ₂' →
        ExprRel (ValRel ρ T) (substAll θ₁ γ₁' body₁) (substAll θ₂ γ₂' body₂)) →
      ExprRel (ValRel ρ (wrapArrows (Q.map (dictTy E)) T))
        (substAll θ₁ γ₁ (wrapDictLams offset (Q.map (dictTy E)) body₁))
        (substAll θ₂ γ₂ (wrapDictLams offset (Q.map (dictTy E)) body₂))
  | _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, hctx, _, _, _, _, hbody => hbody _ _ hctx
  | offset, q :: qs, Δ, k, body₁, body₂, T, ρ, hρ, θ₁, θ₂, hθ₁, hθ₂, γ₁, γ₂, hctx,
      hQ, hfresh, ht₁, ht₂, hbody => by
    have hlam₁ := targetTyping_wrapDictLams hwf offset (q :: qs) hQ hfresh ht₁
    have hlam₂ := targetTyping_wrapDictLams hwf offset (q :: qs) hQ hfresh ht₂
    have hcl₁ := exprClosed_substAll hlam₁ hθ₁ hctx.closed₁
      (fun y A hy => let ⟨w, _, hw, _, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
    have hcl₂ := exprClosed_substAll hlam₂ hθ₂ hctx.closed₂
      (fun y A hy => let ⟨_, w, _, hw, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
    simp only [List.map_cons, wrapDictLams, wrapArrows] at hcl₁ hcl₂ ⊢
    refine ⟨_, _, .refl _, .refl _, rfl, rfl, hcl₁, hcl₂, fun u₁ u₂ hu => ?_⟩
    have hperQ := valRel_isValPER hρ (dictTy E q)
    have hs₁ : TStep (.app (substAll θ₁ γ₁ (.lam (.dict offset) (dictTy E q)
          (wrapDictLams (offset + 1) (qs.map (dictTy E)) body₁))) u₁)
        (substAll θ₁ (updateEnv (.dict offset) u₁ γ₁)
          (wrapDictLams (offset + 1) (qs.map (dictTy E)) body₁)) := by
      simp only [substAll]
      rw [← substTerm_substAll (.dict offset) (hperQ.closedL _ _ hu) θ₁ γ₁ hctx.closed₁]
      exact .appBeta (hperQ.valL _ _ hu)
    have hs₂ : TStep (.app (substAll θ₂ γ₂ (.lam (.dict offset) (dictTy E q)
          (wrapDictLams (offset + 1) (qs.map (dictTy E)) body₂))) u₂)
        (substAll θ₂ (updateEnv (.dict offset) u₂ γ₂)
          (wrapDictLams (offset + 1) (qs.map (dictTy E)) body₂)) := by
      simp only [substAll]
      rw [← substTerm_substAll (.dict offset) (hperQ.closedR _ _ hu) θ₂ γ₂ hctx.closed₂]
      exact .appBeta (hperQ.valR _ _ hu)
    have hshift : ∀ x A, lookupTargetCtx (dictEnv E offset (q :: qs) ++ Δ) x = some A →
        lookupTargetCtx (dictEnv E (offset + 1) qs ++ ((.dict offset, dictTy E q) :: Δ)) x =
          some A := by
      intro x A hx
      simp only [dictEnv, List.cons_append, lookupTargetCtx] at hx
      rw [lookupTargetCtx_append]
      by_cases hxo : (TVar.dict offset == x) = true
      · simp only [hxo, ite_true, Option.some.injEq] at hx; subst hx
        have hxe : x = .dict offset := (beq_iff_eq.mp hxo).symm; subst hxe
        rw [lookupTargetCtx_dictEnv_lt E (offset + 1) qs offset (by omega)]
        simp [lookupTargetCtx]
      · simp only [hxo, Bool.false_eq_true, ite_false] at hx
        rw [lookupTargetCtx_append] at hx
        cases h1 : lookupTargetCtx (dictEnv E (offset + 1) qs) x with
        | some A₁ => rw [h1] at hx; exact hx
        | none => rw [h1] at hx; simp [lookupTargetCtx, hxo, hx]
    have hrec := exprRel_wrapDictLams hwf (offset + 1) qs hρ hθ₁ hθ₂ (relCtxValid_cons hρ hctx hu)
      (fun p hp => hQ p (by simp [hp]))
      (fun j hj => by
        simp only [lookupTargetCtx]
        have hne : (TVar.dict offset == TVar.dict j) = false :=
          beq_false_of_ne (fun h => by have := TVar.dict.inj h; omega)
        simp only [hne, Bool.false_eq_true, ite_false]; exact hfresh j (by omega))
      (targetTyping_weaken ht₁ hshift) (targetTyping_weaken ht₂ hshift)
      (fun γ₁' γ₂' hctx' => hbody γ₁' γ₂'
        ⟨hctx'.closed₁, hctx'.closed₂, fun x A hx => hctx'.lookup x A (hshift x A hx)⟩)
    exact exprRel_head_expand (tstepStar_single hs₁) (tstepStar_single hs₂) hrec

/-- Helper: general open-context elaboration coherence for `wrapTLam n`. -/
theorem exprRel_wrapTLam :
    ∀ (n : Nat) {Δ : TargetCtx} {k : Nat} {body₁ body₂ : TargetExpr} {T : TargetTy}
      {ρ : Nat → Rel}, (∀ i, IsValPER (ρ i)) →
      ∀ {θ₁ θ₂ : Nat → TargetTy},
      (∀ i, i < k → TargetTyScoped 0 (θ₁ i)) →
      (∀ i, i < k → TargetTyScoped 0 (θ₂ i)) →
      ∀ {γ₁ γ₂ : TVar → Option TargetExpr},
      RelCtxValid ρ Δ γ₁ γ₂ →
      TargetTyping (liftTargetCtx n Δ) (n + k) body₁ T →
      TargetTyping (liftTargetCtx n Δ) (n + k) body₂ T →
      (∀ (ρ' : Nat → Rel), (∀ i, IsValPER (ρ' i)) →
        (∀ i v₁ v₂, ρ' (i + n) v₁ v₂ ↔ ρ i v₁ v₂) →
        ∀ (θ₁' θ₂' : Nat → TargetTy),
        (∀ i, i < n + k → TargetTyScoped 0 (θ₁' i)) →
        (∀ i, i < n + k → TargetTyScoped 0 (θ₂' i)) →
        RelCtxValid ρ' (liftTargetCtx n Δ) γ₁ γ₂ →
        ExprRel (ValRel ρ' T) (substAll θ₁' γ₁ body₁) (substAll θ₂' γ₂ body₂)) →
      ExprRel (ValRel ρ (wrapForall n T))
        (substAll θ₁ γ₁ (wrapTLam n body₁))
        (substAll θ₂ γ₂ (wrapTLam n body₂))
  | 0, Δ, k, body₁, body₂, T, ρ, hρ, θ₁, θ₂, hθ₁, hθ₂, γ₁, γ₂, hctx, ht₁, ht₂, hbody => by
    have hlift : liftTargetCtx 0 Δ = Δ := by
      clear ht₁ ht₂ hctx hbody
      unfold liftTargetCtx renTargetCtx
      induction Δ with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨x, A⟩
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
        exact ⟨by
          rw [renTargetTy_congr (r₁ := (· + 0)) (r₂ := id) (fun _ => rfl), renTargetTy_id], ih⟩
    have hctx' : RelCtxValid ρ (liftTargetCtx 0 Δ) γ₁ γ₂ := by rwa [hlift]
    exact hbody ρ hρ (fun _ _ _ => Iff.rfl) θ₁ θ₂ (by simpa using hθ₁) (by simpa using hθ₂) hctx'
  | n + 1, Δ, k, body₁, body₂, T, ρ, hρ, θ₁, θ₂, hθ₁, hθ₂, γ₁, γ₂, hctx, ht₁, ht₂, hbody => by
    have htl₁ := targetTyping_wrapTLam (n + 1) ht₁
    have htl₂ := targetTyping_wrapTLam (n + 1) ht₂
    have hcl₁ := exprClosed_substAll htl₁ hθ₁ hctx.closed₁
      (fun y A hy => let ⟨w, _, hw, _, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
    have hcl₂ := exprClosed_substAll htl₂ hθ₂ hctx.closed₂
      (fun y A hy => let ⟨_, w, _, hw, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
    simp only [wrapTLam, wrapForall] at hcl₁ hcl₂ ⊢
    refine ⟨_, _, .refl _, .refl _, rfl, rfl, hcl₁, hcl₂, fun T₁ T₂ R hT₁ hT₂ hR => ?_⟩
    have hs₁ : TStep (.tApp (substAll θ₁ γ₁ (.tLam (wrapTLam n body₁))) T₁)
        (substAll (consTySubst T₁ θ₁) γ₁ (wrapTLam n body₁)) := by
      simp only [substAll]; rw [← substExprTy0_substAll T₁ θ₁ γ₁ hctx.closed₁]; exact .tAppBeta
    have hs₂ : TStep (.tApp (substAll θ₂ γ₂ (.tLam (wrapTLam n body₂))) T₂)
        (substAll (consTySubst T₂ θ₂) γ₂ (wrapTLam n body₂)) := by
      simp only [substAll]; rw [← substExprTy0_substAll T₂ θ₂ γ₂ hctx.closed₂]; exact .tAppBeta
    have hρ' : ∀ i, IsValPER (extRelEnv ρ R i) := fun i => by
      cases i with | zero => exact hR | succ j => exact hρ j
    have hθ₁' : ∀ i, i < k + 1 → TargetTyScoped 0 (consTySubst T₁ θ₁ i) := fun i hi => by
      cases i with | zero => exact hT₁ | succ j => exact hθ₁ j (by omega)
    have hθ₂' : ∀ i, i < k + 1 → TargetTyScoped 0 (consTySubst T₂ θ₂ i) := fun i hi => by
      cases i with | zero => exact hT₂ | succ j => exact hθ₂ j (by omega)
    have hctx' : RelCtxValid (extRelEnv ρ R) (liftTargetCtx 1 Δ) γ₁ γ₂ := by
      refine ⟨hctx.closed₁, hctx.closed₂, fun y A hy => ?_⟩
      rw [lookupTargetCtx_ren] at hy
      cases hl : lookupTargetCtx Δ y with
      | none => simp [hl] at hy
      | some A₀ =>
        simp only [hl, Option.map_some, Option.some.injEq] at hy; subst hy
        rcases hctx.lookup y A₀ hl with ⟨w₁, w₂, hw₁, hw₂, hrel⟩
        exact ⟨w₁, w₂, hw₁, hw₂, (valRel_ren (extRelEnv ρ R) (· + 1) A₀ w₁ w₂).mpr hrel⟩
    have hlift_eq : liftTargetCtx n (liftTargetCtx 1 Δ) = liftTargetCtx (n + 1) Δ := by
      simp only [liftTargetCtx, renTargetCtx, List.map_map]
      apply List.map_congr_left
      intro p _; rcases p with ⟨x, A⟩
      simp only [Function.comp_apply, Prod.mk.injEq, true_and]
      rw [renTargetTy_comp]; apply renTargetTy_congr; intro i; omega
    have hk_eq : n + (k + 1) = n + 1 + k := by omega
    have hrec := exprRel_wrapTLam n hρ' hθ₁' hθ₂' hctx'
      (by rwa [hlift_eq, hk_eq]) (by rwa [hlift_eq, hk_eq])
      (fun ρ'' hρ'' hshift θ₁'' θ₂'' hθ₁'' hθ₂'' hctx'' =>
        hbody ρ'' hρ''
          (fun i v₁ v₂ => by
            have h1 := hshift (i + 1) v₁ v₂
            have hadd : i + 1 + n = i + (n + 1) := by omega
            rwa [hadd] at h1)
          θ₁'' θ₂'' (by rwa [← hk_eq]) (by rwa [← hk_eq]) (by rwa [← hlift_eq]))
    exact exprRel_head_expand (tstepStar_single hs₁) (tstepStar_single hs₂) hrec

/-- Inversion lemma for `Elab` on `.var x args`. -/
theorem elab_inv_var {E : ClassEnv} {instEnv : InstDictEnv E}
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {x : VarId} {args : List Ty} {τ : Ty} {t : TargetExpr}
    (h : Elab E instEnv P Γ k (.var x args) τ t) :
    ∃ σ : Scheme, lookupSrcCtx Γ x = some σ ∧ args.length = σ.arity ∧
      τ = instTy args σ.qual.ty ∧
      ∃ ds : EntailsListDeriv E P (σ.qual.preds.map (instPred args)),
        t = applyArgs (applyTArgs (.var (.src x)) (args.map transTy))
              (elabEntailsList instEnv ds) := by
  generalize he : SrcExpr.var x args = e at h
  cases h with
  | var hlook hlen _ ds =>
    cases he
    exact ⟨_, hlook, hlen, rfl, ds, rfl⟩
  | _ => cases he

/-- Inversion lemma for `Elab` on `.method c m τ`. -/
theorem elab_inv_method {E : ClassEnv} {instEnv : InstDictEnv E}
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {c : ClassId} {m : MethodId} {τ τRes : Ty}
    {t : TargetExpr}
    (h : Elab E instEnv P Γ k (.method c m τ) τRes t) :
    ∃ mIdx mty, E.findMethodWithIdx c m = some (mIdx, mty) ∧ τRes = instTy [τ] mty ∧
      ∃ d : EntailsDeriv E P ⟨c, τ⟩,
        t = dictProj ((E.superclassesOf c).length + mIdx) (elabEntails instEnv d) := by
  generalize he : SrcExpr.method c m τ = e at h
  cases h with
  | method hmeth _ d =>
    cases he
    exact ⟨_, _, hmeth, rfl, d, rfl⟩
  | _ => cases he

/-- Inversion lemma for `Elab` on `.fst e`. -/
theorem elab_inv_fst {E : ClassEnv} {instEnv : InstDictEnv E}
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ₁ : Ty} {t : TargetExpr}
    (h : Elab E instEnv P Γ k (.fst e) τ₁ t) :
    ∃ τ₂ te, Elab E instEnv P Γ k e (.tPair τ₁ τ₂) te ∧ t = .fst te := by
  generalize he : SrcExpr.fst e = e' at h
  cases h with
  | fst hsub => cases he; exact ⟨_, _, hsub, rfl⟩
  | _ => cases he

/-- Inversion lemma for `Elab` on `.snd e`. -/
theorem elab_inv_snd {E : ClassEnv} {instEnv : InstDictEnv E}
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ₂ : Ty} {t : TargetExpr}
    (h : Elab E instEnv P Γ k (.snd e) τ₂ t) :
    ∃ τ₁ te, Elab E instEnv P Γ k e (.tPair τ₁ τ₂) te ∧ t = .snd te := by
  generalize he : SrcExpr.snd e = e' at h
  cases h with
  | snd hsub => cases he; exact ⟨_, _, hsub, rfl⟩
  | _ => cases he

/-- General open-context coherence induction over `Elab`: any two elaborations of the same
source expression under a `PredCtxCoherent` context and `CoherentLetCtxs` produce
`ExprRel`-equivalent target terms. -/
theorem wb89_coherence_open {E : ClassEnv} {instEnv : InstDictEnv E}
    (hcoh : CoherentClassEnv E instEnv)
    {P : List Pred} {Γ : SrcCtx} {k : Nat} {e : SrcExpr} {τ : Ty} {t₁ t₂ : TargetExpr}
    (h₁ : Elab E instEnv P Γ k e τ t₁) (h₂ : Elab E instEnv P Γ k e τ t₂)
    (hΓ : ∀ x σ, lookupSrcCtx Γ x = some σ → SchemeScoped k σ)
    (hP : PredCtxCoherent E instEnv k P)
    (hlet : CoherentLetCtxs E instEnv k P e) :
    ∀ {ρ : Nat → Rel}, (∀ i, IsValPER (ρ i)) →
    ∀ {θ₁ θ₂ : Nat → TargetTy},
    (∀ i, i < k → TargetTyScoped 0 (θ₁ i)) →
    (∀ i, i < k → TargetTyScoped 0 (θ₂ i)) →
    ∀ {γ₁ γ₂ : TVar → Option TargetExpr},
    RelCtxValid ρ (transEnv E P Γ) γ₁ γ₂ →
    ExprRel (ValRel ρ (transTy τ)) (substAll θ₁ γ₁ t₁) (substAll θ₂ γ₂ t₂) := by
  induction h₁ generalizing t₂ with
  | litInt n =>
    cases h₂; intros; exact ⟨.litInt n, .litInt n, .refl _, .refl _, ⟨n, rfl, rfl⟩⟩
  | litBool b =>
    cases h₂; intros; exact ⟨.litBool b, .litBool b, .refl _, .refl _, ⟨b, rfl, rfl⟩⟩
  | litUnit =>
    cases h₂; intros; exact ⟨.litUnit, .litUnit, .refl _, .refl _, ⟨rfl, rfl⟩⟩
  | @var P Γ k x σ args hlook hlen hargs ds₁ =>
    rcases elab_inv_var h₂ with ⟨σ', hlook', _, _, ds₂, rfl⟩
    have hσ_eq : σ' = σ := by rw [hlook] at hlook'; exact (Option.some.inj hlook').symm
    subst σ'
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rw [substAll_applyArgs, substAll_applyTArgs, substAll_applyArgs, substAll_applyTArgs]
    have hlookup : lookupTargetCtx (transEnv E P Γ) (.src x) = some (transScheme E σ) := by
      rw [lookupTargetCtx_transEnv_src, hlook]; rfl
    rcases hctx.lookup (.src x) (transScheme E σ) hlookup with ⟨vx₁, vx₂, hx₁, hx₂, hvx⟩
    have hvar_rel : ExprRel (ValRel ρ (wrapForall (args.map transTy).length
        (wrapArrows (σ.qual.preds.map (dictTy E)) (transTy σ.qual.ty))))
        (substAll θ₁ γ₁ (.var (.src x))) (substAll θ₂ γ₂ (.var (.src x))) := by
      simp only [substAll, hx₁, hx₂, List.length_map, hlen]
      exact ⟨vx₁, vx₂, .refl _, .refl _, hvx⟩
    have hargs_ty : ∀ A, A ∈ (args.map transTy) → TargetTyScoped k A := fun A hA => by
      rcases List.mem_map.mp hA with ⟨t, ht, rfl⟩; exact targetTyScoped_transTy (hargs t ht)
    have htapp_gen : ∀ {as : List TargetTy} {T : TargetTy} {f₁ f₂ : TargetExpr},
        (∀ A, A ∈ as → TargetTyScoped k A) →
        ExprRel (ValRel ρ (wrapForall as.length T)) f₁ f₂ →
        ExprRel (ValRel ρ (instTargetTy as T))
          (applyTArgs f₁ (as.map (substTargetTy θ₁)))
          (applyTArgs f₂ (as.map (substTargetTy θ₂))) := by
      intro as
      induction as with
      | nil => intro T f₁ f₂ _ hf; simpa [applyTArgs, wrapForall, instTargetTy_nil] using hf
      | cons A₀ rest ih =>
        intro T f₁ f₂ has hf
        have hf' : ExprRel (ValRel ρ (wrapForall rest.length (.tForall T))) f₁ f₂ := by
          simpa [List.length_cons, wrapForall_succ_right] using hf
        have hrest := ih (fun A hA => has A (by simp [hA])) hf'
        have hinst : instTargetTy rest (.tForall T) =
            .tForall (substTargetTy (upTySubst (instTargetSubst rest)) T) := rfl
        rw [hinst] at hrest
        rcases hrest with ⟨_, _, hsf₁, hsf₂, _, _, _, _, hfn⟩
        have hA₁ := targetTyScoped_subst hθ₁ (has A₀ (by simp))
        have hA₂ := targetTyScoped_subst hθ₂ (has A₀ (by simp))
        have hR := valRel_isValPER hρ A₀
        rcases hfn (substTargetTy θ₁ A₀) (substTargetTy θ₂ A₀) (ValRel ρ A₀) hA₁ hA₂ hR with
          ⟨w₁, w₂, hsw₁, hsw₂, hw⟩
        refine ⟨w₁, w₂, tstepStar_trans (tstepStar_tApp hsf₁) hsw₁,
          tstepStar_trans (tstepStar_tApp hsf₂) hsw₂, ?_⟩
        rw [← substTargetTy0_up_instTarget, substTargetTy0, valRel_subst]
        exact (valRel_env_congr (fun i _ _ => by cases i <;> exact Iff.rfl) _ w₁ w₂).mp hw
    have htapp := htapp_gen hargs_ty hvar_rel
    rw [instTargetTy, substTargetTy_wrapArrows] at htapp
    have hret : substTargetTy (instTargetSubst (args.map transTy)) (transTy σ.qual.ty) =
        transTy (instTy args σ.qual.ty) := by
      simpa [instTargetTy] using (transTy_instTy args σ.qual.ty).symm
    have hpreds_ty : (σ.qual.preds.map (dictTy E)).map
        (substTargetTy (instTargetSubst (args.map transTy))) =
        (σ.qual.preds.map (instPred args)).map (dictTy E) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p _; simp only [Function.comp_apply]; exact (dictTy_inst hcoh.wf args p).symm
    rw [hret, hpreds_ty] at htapp
    have hσ := hΓ x σ hlook
    have hQ_sc : ∀ q, q ∈ σ.qual.preds.map (instPred args) → PredScoped k q := fun q hq => by
      rcases List.mem_map.mp hq with ⟨p₀, hp₀, rfl⟩
      exact tyBVarScoped_instTy hargs (hlen.symm ▸ hσ.1 p₀ hp₀)
    have hds := predCtxCoherent_list hP hρ hθ₁ hθ₂ (relCtxValid_restrict_dict hctx) ds₁ ds₂ hQ_sc
    refine exprRel_applyArgs htapp (by simp [hds.1]) (by simp [hds.2.1]) ?_
    intro i e₁ e₂ A he₁ he₂ hA
    rw [List.getElem?_map] at he₁ he₂ hA
    cases he₁₀ : (elabEntailsList instEnv ds₁)[i]? with
    | none => simp [he₁₀] at he₁
    | some d₁e =>
      cases he₂₀ : (elabEntailsList instEnv ds₂)[i]? with
      | none => simp [he₂₀] at he₂
      | some d₂e =>
        cases hq : (σ.qual.preds.map (instPred args))[i]? with
        | none => simp [hq] at hA
        | some q =>
          simp only [he₁₀, Option.map_some, Option.some.injEq] at he₁
          simp only [he₂₀, Option.map_some, Option.some.injEq] at he₂
          simp only [hq, Option.map_some, Option.some.injEq] at hA
          subst he₁; subst he₂; subst hA
          exact hds.2.2 i d₁e d₂e q he₁₀ he₂₀ hq
  | @method P Γ k c m τ mty mIdx hmeth hτ d₁ =>
    rcases elab_inv_method h₂ with ⟨mIdx', mty', hmeth', _, d₂, rfl⟩
    have hm_eq : mIdx' = mIdx := by
      rw [hmeth] at hmeth'; exact (Prod.mk.inj (Option.some.inj hmeth')).1.symm
    subst mIdx'
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rw [substAll_dictProj, substAll_dictProj]
    have hd := hP (π := ⟨c, τ⟩) hτ d₁ d₂ hρ hθ₁ hθ₂ (relCtxValid_restrict_dict hctx)
    rcases ClassEnv.findMethodWithIdx_spec hmeth with ⟨cd, hfc, hget⟩
    have hsup_len : (E.superclassesOf c).length = cd.superclasses.length := by
      simp [ClassEnv.superclassesOf, hfc]
    rw [dictTy_unfold hcoh.wf hfc τ] at hd
    rw [hsup_len]
    apply exprRel_dictProj hρ (cd.superclasses.length + mIdx) _ hd
    rw [List.getElem?_append_right (by simp), List.length_map,
      Nat.add_sub_cancel_left, List.getElem?_map, hget]
    rfl
  | @lam P Γ k x argTy resTy body tbody₁ harg hbody₁ ih =>
    cases h₂ with
    | @lam _ _ _ _ _ _ _ tbody₂ _ hbody₂ =>
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      have ht₁ := wb89_elab_type_preservation hcoh.wf hcoh.headCovers hcoh.wellTypedInsts
        (.lam harg hbody₁) hΓ
      have ht₂ := wb89_elab_type_preservation hcoh.wf hcoh.headCovers hcoh.wellTypedInsts
        (.lam harg hbody₂) hΓ
      have hcl₁ := exprClosed_substAll ht₁ hθ₁ hctx.closed₁
        (fun y A hy => let ⟨w, _, hw, _, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
      have hcl₂ := exprClosed_substAll ht₂ hθ₂ hctx.closed₂
        (fun y A hy => let ⟨_, w, _, hw, _⟩ := hctx.lookup y A hy; ⟨w, hw⟩)
      refine ⟨_, _, .refl _, .refl _, rfl, rfl, hcl₁, hcl₂, fun u₁ u₂ hu => ?_⟩
      have hperA := valRel_isValPER hρ (transTy argTy)
      have hs₁ : TStep (.app (substAll θ₁ γ₁ (.lam (.src x) (transTy argTy) tbody₁)) u₁)
          (substAll θ₁ (updateEnv (.src x) u₁ γ₁) tbody₁) := by
        simp only [substAll]
        rw [← substTerm_substAll (.src x) (hperA.closedL _ _ hu) θ₁ γ₁ hctx.closed₁ tbody₁]
        exact .appBeta (hperA.valL _ _ hu)
      have hs₂ : TStep (.app (substAll θ₂ γ₂ (.lam (.src x) (transTy argTy) tbody₂)) u₂)
          (substAll θ₂ (updateEnv (.src x) u₂ γ₂) tbody₂) := by
        simp only [substAll]
        rw [← substTerm_substAll (.src x) (hperA.closedR _ _ hu) θ₂ γ₂ hctx.closed₂ tbody₂]
        exact .appBeta (hperA.valR _ _ hu)
      have hΓ' : ∀ y σ, lookupSrcCtx ((x, monoScheme argTy) :: Γ) y = some σ → SchemeScoped k σ := by
        intro y σ hy; simp only [lookupSrcCtx] at hy
        by_cases hxy : (x == y) = true
        · simp only [hxy, ite_true, Option.some.injEq] at hy; subst hy
          exact ⟨fun _ hp => by simp [monoScheme] at hp, by simpa [monoScheme] using harg⟩
        · simp only [hxy, Bool.false_eq_true, ite_false] at hy; exact hΓ y σ hy
      have hc := relCtxValid_cons (x := .src x) hρ hctx hu
      have hctx' : RelCtxValid ρ (transEnv E P ((x, monoScheme argTy) :: Γ))
          (updateEnv (.src x) u₁ γ₁) (updateEnv (.src x) u₂ γ₂) :=
        ⟨hc.closed₁, hc.closed₂, fun v A hv => hc.lookup v A (by
          simpa [transScheme_mono] using lookupTargetCtx_transEnv_cons_src E P Γ x (monoScheme argTy) v A hv)⟩
      exact exprRel_head_expand (tstepStar_single hs₁) (tstepStar_single hs₂)
        (ih hbody₂ hΓ' hP hlet hρ hθ₁ hθ₂ hctx')
  | @app P Γ k fn arg dom cod tfn₁ targ₁ hfn₁ harg₁ ihf iha =>
    cases h₂ with
    | @app _ _ _ _ _ dom' _ tfn₂ targ₂ hfn₂ harg₂ =>
      have hdom : dom' = dom :=
        (Ty.tArr.inj (srcHasType_unique (elab_to_srcHasType hfn₂) (elab_to_srcHasType hfn₁))).1
      subst hdom
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      rcases ihf hfn₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsf₁, hsf₂, hvf₁, hvf₂, _, _, hfn⟩
      rcases iha harg₂ hΓ hP hlet.2 hρ hθ₁ hθ₂ hctx with ⟨va₁, va₂, hsa₁, hsa₂, hva⟩
      exact exprRel_head_expand
        (tstepStar_trans (tstepStar_appL hsf₁) (tstepStar_appR hvf₁ hsa₁))
        (tstepStar_trans (tstepStar_appL hsf₂) (tstepStar_appR hvf₂ hsa₂))
        (hfn va₁ va₂ hva)
  | @letPoly P Γ k x σ rhs body τ trhs₁ tbody₁ hσ hrhs₁ hbody₁ ihr ihb =>
    cases h₂ with
    | @letPoly _ _ _ _ _ _ _ _ trhs₂ tbody₂ _ hrhs₂ hbody₂ =>
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      have hΓ_lift : ∀ y σ', lookupSrcCtx (liftSrcCtx σ.arity Γ) y = some σ' →
          SchemeScoped (σ.arity + k) σ' := by
        intro y σ' hy; rw [lookupSrcCtx_lift] at hy
        cases hl : lookupSrcCtx Γ y with
        | none => simp [hl] at hy
        | some σ₀ =>
          simp only [hl, Option.map_some, Option.some.injEq] at hy; subst hy
          exact schemeScoped_liftScheme (hΓ y σ₀ hl)
      have ht_rhs₁ := wb89_elab_type_preservation hcoh.wf hcoh.headCovers hcoh.wellTypedInsts
        hrhs₁ hΓ_lift
      have ht_rhs₂ := wb89_elab_type_preservation hcoh.wf hcoh.headCovers hcoh.wellTypedInsts
        hrhs₂ hΓ_lift
      have hweaken_rhs : ∀ {e₀ : TargetExpr},
          TargetTyping (transEnv E (P.map (liftPred σ.arity) ++ σ.qual.preds)
            (liftSrcCtx σ.arity Γ)) (σ.arity + k) e₀ (transTy σ.qual.ty) →
          TargetTyping (dictEnv E P.length σ.qual.preds ++
            liftTargetCtx σ.arity (transEnv E P Γ)) (σ.arity + k) e₀ (transTy σ.qual.ty) := by
        intro e₀ he₀
        rw [liftTargetCtx_transEnv hcoh.wf]
        exact targetTyping_weaken he₀ (lookupTargetCtx_transEnv_letRhs E σ.arity P σ.qual.preds Γ)
      have hfresh : ∀ j, P.length ≤ j →
          lookupTargetCtx (liftTargetCtx σ.arity (transEnv E P Γ)) (.dict j) = none := by
        intro j hj
        rw [liftTargetCtx_transEnv hcoh.wf]; unfold transEnv
        rw [lookupTargetCtx_append, lookupTargetCtx_dictEnv]
        have hnot : (P.map (liftPred σ.arity))[j - 0]? = none :=
          List.getElem?_eq_none (by simp; omega)
        simp only [Nat.zero_le, ite_true, hnot, Option.map_none]
        exact lookupTargetCtx_srcEnv_dict E _ j
      have hrhs_rel : ExprRel (ValRel ρ (transScheme E σ))
          (substAll θ₁ γ₁ (wrapTLam σ.arity (wrapDictLams P.length (σ.qual.preds.map (dictTy E)) trhs₁)))
          (substAll θ₂ γ₂ (wrapTLam σ.arity (wrapDictLams P.length (σ.qual.preds.map (dictTy E)) trhs₂))) := by
        apply exprRel_wrapTLam σ.arity hρ hθ₁ hθ₂ hctx
          (targetTyping_wrapDictLams hcoh.wf P.length σ.qual.preds hσ.1 hfresh (hweaken_rhs ht_rhs₁))
          (targetTyping_wrapDictLams hcoh.wf P.length σ.qual.preds hσ.1 hfresh (hweaken_rhs ht_rhs₂))
        intro ρ' hρ' _ θ₁' θ₂' hθ₁' hθ₂' hctx'
        apply exprRel_wrapDictLams hcoh.wf P.length σ.qual.preds hρ' hθ₁' hθ₂' hctx'
          hσ.1 hfresh (hweaken_rhs ht_rhs₁) (hweaken_rhs ht_rhs₂)
        intro γ₁' γ₂' hctx''
        apply ihr hrhs₂ hΓ_lift hlet.1 hlet.2.1 hρ' hθ₁' hθ₂'
        exact ⟨hctx''.closed₁, hctx''.closed₂, fun v A hv => hctx''.lookup v A (by
          rw [liftTargetCtx_transEnv hcoh.wf]
          exact lookupTargetCtx_transEnv_letRhs E σ.arity P σ.qual.preds Γ v A hv)⟩
      rcases hrhs_rel with ⟨vr₁, vr₂, hsr₁, hsr₂, hvr⟩
      have hperS := valRel_isValPER hρ (transScheme E σ)
      have hs₁ : TStep (.letE (.src x) vr₁ (substAll θ₁ (eraseEnv (.src x) γ₁) tbody₁))
          (substAll θ₁ (updateEnv (.src x) vr₁ γ₁) tbody₁) := by
        rw [← substTerm_substAll (.src x) (hperS.closedL _ _ hvr) θ₁ γ₁ hctx.closed₁ tbody₁]
        exact .letVal (hperS.valL _ _ hvr)
      have hs₂ : TStep (.letE (.src x) vr₂ (substAll θ₂ (eraseEnv (.src x) γ₂) tbody₂))
          (substAll θ₂ (updateEnv (.src x) vr₂ γ₂) tbody₂) := by
        rw [← substTerm_substAll (.src x) (hperS.closedR _ _ hvr) θ₂ γ₂ hctx.closed₂ tbody₂]
        exact .letVal (hperS.valR _ _ hvr)
      have hΓ' : ∀ y σ', lookupSrcCtx ((x, σ) :: Γ) y = some σ' → SchemeScoped k σ' := by
        intro y σ' hy; simp only [lookupSrcCtx] at hy
        by_cases hxy : (x == y) = true
        · simp only [hxy, ite_true, Option.some.injEq] at hy; subst hy; exact hσ
        · simp only [hxy, Bool.false_eq_true, ite_false] at hy; exact hΓ y σ' hy
      have hc := relCtxValid_cons (x := .src x) hρ hctx hvr
      have hctx_b : RelCtxValid ρ (transEnv E P ((x, σ) :: Γ))
          (updateEnv (.src x) vr₁ γ₁) (updateEnv (.src x) vr₂ γ₂) :=
        ⟨hc.closed₁, hc.closed₂, fun v A hv =>
          hc.lookup v A (lookupTargetCtx_transEnv_cons_src E P Γ x σ v A hv)⟩
      exact exprRel_head_expand
        (tstepStar_trans (tstepStar_letRhs hsr₁) (tstepStar_single hs₁))
        (tstepStar_trans (tstepStar_letRhs hsr₂) (tstepStar_single hs₂))
        (ihb hbody₂ hΓ' hP hlet.2.2 hρ hθ₁ hθ₂ hctx_b)
  | ifE _ _ _ ihc iht ihf =>
    cases h₂ with
    | ifE hc₂ ht₂ hf₂ =>
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      rcases ihc hc₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsc₁, hsc₂, ⟨b, rfl, rfl⟩⟩
      cases b
      · exact exprRel_head_expand
          (tstepStar_trans (tstepStar_ifCond hsc₁) (tstepStar_single .ifFalse))
          (tstepStar_trans (tstepStar_ifCond hsc₂) (tstepStar_single .ifFalse))
          (ihf hf₂ hΓ hP hlet.2.2 hρ hθ₁ hθ₂ hctx)
      · exact exprRel_head_expand
          (tstepStar_trans (tstepStar_ifCond hsc₁) (tstepStar_single .ifTrue))
          (tstepStar_trans (tstepStar_ifCond hsc₂) (tstepStar_single .ifTrue))
          (iht ht₂ hΓ hP hlet.2.1 hρ hθ₁ hθ₂ hctx)
  | @pair P Γ k a b τ₁ τ₂ _ _ _ _ iha ihb =>
    cases h₂ with
    | pair ha₂ hb₂ =>
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      rcases iha ha₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨va₁, va₂, hsa₁, hsa₂, hva⟩
      rcases ihb hb₂ hΓ hP hlet.2 hρ hθ₁ hθ₂ hctx with ⟨vb₁, vb₂, hsb₁, hsb₂, hvb⟩
      have hper₁ := valRel_isValPER hρ (transTy τ₁)
      exact ⟨.pair va₁ vb₁, .pair va₂ vb₂,
        tstepStar_trans (tstepStar_pairL hsa₁) (tstepStar_pairR (hper₁.valL _ _ hva) hsb₁),
        tstepStar_trans (tstepStar_pairL hsa₂) (tstepStar_pairR (hper₁.valR _ _ hva) hsb₂),
        ⟨va₁, vb₁, va₂, vb₂, rfl, rfl, hva, hvb⟩⟩
  | @fst P Γ k e τ₁ τ₂ _ he₁ ih =>
    rcases elab_inv_fst h₂ with ⟨τ₂', te₂, he₂, rfl⟩
    have hτ₂ : τ₂' = τ₂ :=
      (Ty.tPair.inj (srcHasType_unique (elab_to_srcHasType he₂) (elab_to_srcHasType he₁))).2
    subst τ₂'
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ih he₂ hΓ hP hlet hρ hθ₁ hθ₂ hctx with ⟨_, _, hs₁, hs₂, ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩⟩
    have hper₁ := valRel_isValPER hρ (transTy τ₁)
    have hper₂ := valRel_isValPER hρ (transTy τ₂)
    exact ⟨a₁, a₂,
      tstepStar_trans (tstepStar_fst hs₁) (tstepStar_single (.fstPair (hper₁.valL _ _ ha) (hper₂.valL _ _ hb))),
      tstepStar_trans (tstepStar_fst hs₂) (tstepStar_single (.fstPair (hper₁.valR _ _ ha) (hper₂.valR _ _ hb))),
      ha⟩
  | @snd P Γ k e τ₁ τ₂ _ he₁ ih =>
    rcases elab_inv_snd h₂ with ⟨τ₁', te₂, he₂, rfl⟩
    have hτ₁ : τ₁' = τ₁ :=
      (Ty.tPair.inj (srcHasType_unique (elab_to_srcHasType he₂) (elab_to_srcHasType he₁))).1
    subst τ₁'
    intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
    rcases ih he₂ hΓ hP hlet hρ hθ₁ hθ₂ hctx with ⟨_, _, hs₁, hs₂, ⟨a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩⟩
    have hper₁ := valRel_isValPER hρ (transTy τ₁)
    have hper₂ := valRel_isValPER hρ (transTy τ₂)
    exact ⟨b₁, b₂,
      tstepStar_trans (tstepStar_snd hs₁) (tstepStar_single (.sndPair (hper₁.valL _ _ ha) (hper₂.valL _ _ hb))),
      tstepStar_trans (tstepStar_snd hs₂) (tstepStar_single (.sndPair (hper₁.valR _ _ ha) (hper₂.valR _ _ hb))),
      hb⟩
  | nil hτ =>
    cases h₂; intro ρ _ θ₁ θ₂ hθ₁ hθ₂ _ _ _
    exact ⟨.nil _, .nil _, .refl _, .refl _,
      .nil _ _ (targetTyScoped_subst hθ₁ (targetTyScoped_transTy hτ))
        (targetTyScoped_subst hθ₂ (targetTyScoped_transTy hτ))⟩
  | @cons P Γ k hd tl τ _ _ _ _ ihh iht =>
    cases h₂ with
    | cons hh₂ ht₂ =>
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      rcases ihh hh₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨vh₁, vh₂, hsh₁, hsh₂, hvh⟩
      rcases iht ht₂ hΓ hP hlet.2 hρ hθ₁ hθ₂ hctx with ⟨vt₁, vt₂, hst₁, hst₂, hvt⟩
      have hper := valRel_isValPER hρ (transTy τ)
      exact ⟨.cons vh₁ vt₁, .cons vh₂ vt₂,
        tstepStar_trans (tstepStar_consL hsh₁) (tstepStar_consR (hper.valL _ _ hvh) hst₁),
        tstepStar_trans (tstepStar_consL hsh₂) (tstepStar_consR (hper.valR _ _ hvh) hst₂),
        .cons hvh hvt⟩
  | @listRec P Γ k a r scrut onNil onCons ts₁ tn₁ tc₁ _ _ _ _ _ ihs ihn ihc =>
    cases h₂ with
    | @listRec _ _ _ _ _ _ _ _ ts₂ tn₂ tc₂ _ _ hs₂ hn₂ hc₂ =>
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      rcases ihs hs₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨vs₁, vs₂, hss₁, hss₂, hvs⟩
      have hn_rel := ihn hn₂ hΓ hP hlet.2.1 hρ hθ₁ hθ₂ hctx
      have hc_rel := ihc hc₂ hΓ hP hlet.2.2 hρ hθ₁ hθ₂ hctx
      have hperA := valRel_isValPER hρ (transTy a)
      have hperL := listValRel_isValPER hperA
      have hrec : ∀ {u₁ u₂ : TargetExpr}, ListValRel (ValRel ρ (transTy a)) u₁ u₂ →
          ExprRel (ValRel ρ (transTy r))
            (.listRec (substTargetTy θ₁ (transTy a)) (substTargetTy θ₁ (transTy r)) u₁
              (substAll θ₁ γ₁ tn₁) (substAll θ₁ γ₁ tc₁))
            (.listRec (substTargetTy θ₂ (transTy a)) (substTargetTy θ₂ (transTy r)) u₂
              (substAll θ₂ γ₂ tn₂) (substAll θ₂ γ₂ tc₂)) := by
        intro u₁ u₂ hu
        induction hu with
        | nil _ _ _ _ =>
          exact exprRel_head_expand (tstepStar_single .listRecNil) (tstepStar_single .listRecNil) hn_rel
        | @cons h₁ t₁ h₂ t₂ hh ht ihu =>
          have hstep₁ : TStep
              (.listRec (substTargetTy θ₁ (transTy a)) (substTargetTy θ₁ (transTy r)) (.cons h₁ t₁)
                (substAll θ₁ γ₁ tn₁) (substAll θ₁ γ₁ tc₁))
              (.app (.app (.app (substAll θ₁ γ₁ tc₁) h₁) t₁)
                (.listRec (substTargetTy θ₁ (transTy a)) (substTargetTy θ₁ (transTy r)) t₁
                  (substAll θ₁ γ₁ tn₁) (substAll θ₁ γ₁ tc₁))) :=
            .listRecCons (hperA.valL _ _ hh) (hperL.valL _ _ ht)
          have hstep₂ : TStep
              (.listRec (substTargetTy θ₂ (transTy a)) (substTargetTy θ₂ (transTy r)) (.cons h₂ t₂)
                (substAll θ₂ γ₂ tn₂) (substAll θ₂ γ₂ tc₂))
              (.app (.app (.app (substAll θ₂ γ₂ tc₂) h₂) t₂)
                (.listRec (substTargetTy θ₂ (transTy a)) (substTargetTy θ₂ (transTy r)) t₂
                  (substAll θ₂ γ₂ tn₂) (substAll θ₂ γ₂ tc₂))) :=
            .listRecCons (hperA.valR _ _ hh) (hperL.valR _ _ ht)
          rcases hc_rel with ⟨_, _, hsc₁, hsc₂, _, _, _, _, hfn1⟩
          rcases hfn1 h₁ h₂ hh with ⟨_, _, hsf₁, hsf₂, _, _, _, _, hfn2⟩
          rcases hfn2 t₁ t₂ ht with ⟨vg₁, vg₂, hsg₁, hsg₂, hvg₁, hvg₂, _, _, hfn3⟩
          rcases ihu with ⟨vr₁, vr₂, hsr₁, hsr₂, hvr⟩
          have h1 : TStepStar
              (.app (.app (.app (substAll θ₁ γ₁ tc₁) h₁) t₁)
                (.listRec (substTargetTy θ₁ (transTy a)) (substTargetTy θ₁ (transTy r)) t₁
                  (substAll θ₁ γ₁ tn₁) (substAll θ₁ γ₁ tc₁)))
              (.app vg₁ vr₁) :=
            tstepStar_trans
              (tstepStar_appL (tstepStar_trans (tstepStar_appL (tstepStar_trans (tstepStar_appL hsc₁) hsf₁)) hsg₁))
              (tstepStar_appR hvg₁ hsr₁)
          have h2 : TStepStar
              (.app (.app (.app (substAll θ₂ γ₂ tc₂) h₂) t₂)
                (.listRec (substTargetTy θ₂ (transTy a)) (substTargetTy θ₂ (transTy r)) t₂
                  (substAll θ₂ γ₂ tn₂) (substAll θ₂ γ₂ tc₂)))
              (.app vg₂ vr₂) :=
            tstepStar_trans
              (tstepStar_appL (tstepStar_trans (tstepStar_appL (tstepStar_trans (tstepStar_appL hsc₂) hsf₂)) hsg₂))
              (tstepStar_appR hvg₂ hsr₂)
          exact exprRel_head_expand (tstepStar_trans (tstepStar_single hstep₁) h1)
            (tstepStar_trans (tstepStar_single hstep₂) h2) (hfn3 vr₁ vr₂ hvr)
      exact exprRel_head_expand (tstepStar_listRecS hss₁) (tstepStar_listRecS hss₂) (hrec hvs)
  | @binOp P Γ k op lhs rhs _ _ _ _ ihl ihr =>
    cases h₂ with
    | binOp hl₂ hr₂ =>
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      cases op with
      | intEq =>
        rcases ihl hl₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨na, rfl, rfl⟩⟩
        rcases ihr hr₂ hΓ hP hlet.2 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨nb, rfl, rfl⟩⟩
        exact ⟨.litBool (na == nb), .litBool (na == nb),
          tstepStar_trans (tstepStar_binOpL hsa₁)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
          tstepStar_trans (tstepStar_binOpL hsa₂)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
          ⟨na == nb, rfl, rfl⟩⟩
      | intLt =>
        rcases ihl hl₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨na, rfl, rfl⟩⟩
        rcases ihr hr₂ hΓ hP hlet.2 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨nb, rfl, rfl⟩⟩
        exact ⟨.litBool (decide (na < nb)), .litBool (decide (na < nb)),
          tstepStar_trans (tstepStar_binOpL hsa₁)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
          tstepStar_trans (tstepStar_binOpL hsa₂)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
          ⟨decide (na < nb), rfl, rfl⟩⟩
      | intAdd =>
        rcases ihl hl₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨na, rfl, rfl⟩⟩
        rcases ihr hr₂ hΓ hP hlet.2 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨nb, rfl, rfl⟩⟩
        exact ⟨.litInt (na + nb), .litInt (na + nb),
          tstepStar_trans (tstepStar_binOpL hsa₁)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
          tstepStar_trans (tstepStar_binOpL hsa₂)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
          ⟨na + nb, rfl, rfl⟩⟩
      | boolEq =>
        rcases ihl hl₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨ba, rfl, rfl⟩⟩
        rcases ihr hr₂ hΓ hP hlet.2 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨bb, rfl, rfl⟩⟩
        exact ⟨.litBool (ba == bb), .litBool (ba == bb),
          tstepStar_trans (tstepStar_binOpL hsa₁)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
          tstepStar_trans (tstepStar_binOpL hsa₂)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
          ⟨ba == bb, rfl, rfl⟩⟩
      | boolAnd =>
        rcases ihl hl₂ hΓ hP hlet.1 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨ba, rfl, rfl⟩⟩
        rcases ihr hr₂ hΓ hP hlet.2 hρ hθ₁ hθ₂ hctx with ⟨_, _, hsb₁, hsb₂, ⟨bb, rfl, rfl⟩⟩
        exact ⟨.litBool (ba && bb), .litBool (ba && bb),
          tstepStar_trans (tstepStar_binOpL hsa₁)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₁) (tstepStar_single (.binOpVal rfl))),
          tstepStar_trans (tstepStar_binOpL hsa₂)
            (tstepStar_trans (tstepStar_binOpR rfl hsb₂) (tstepStar_single (.binOpVal rfl))),
          ⟨ba && bb, rfl, rfl⟩⟩
  | @unOp P Γ k op arg _ _ ih =>
    cases h₂ with
    | unOp ha₂ =>
      intro ρ hρ θ₁ θ₂ hθ₁ hθ₂ γ₁ γ₂ hctx
      cases op with
      | intNeg =>
        rcases ih ha₂ hΓ hP hlet hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨na, rfl, rfl⟩⟩
        exact ⟨.litInt (-na), .litInt (-na),
          tstepStar_trans (tstepStar_unOpE hsa₁) (tstepStar_single (.unOpVal rfl)),
          tstepStar_trans (tstepStar_unOpE hsa₂) (tstepStar_single (.unOpVal rfl)),
          ⟨-na, rfl, rfl⟩⟩
      | boolNot =>
        rcases ih ha₂ hΓ hP hlet hρ hθ₁ hθ₂ hctx with ⟨_, _, hsa₁, hsa₂, ⟨ba, rfl, rfl⟩⟩
        exact ⟨.litBool (!ba), .litBool (!ba),
          tstepStar_trans (tstepStar_unOpE hsa₁) (tstepStar_single (.unOpVal rfl)),
          tstepStar_trans (tstepStar_unOpE hsa₂) (tstepStar_single (.unOpVal rfl)),
          ⟨!ba, rfl, rfl⟩⟩

/-- **Flagship Theorem 2 (Coherence of Wadler–Blott Dictionary Elaboration):**
Under a coherent class environment `CoherentClassEnv E instEnv` (non-overlapping instances,
acyclic superclasses, head-variable coverage, and superclass-dictionary coherence), any two
elaborations `t₁, t₂` of a closed source program `e : τ` with coherent polymorphic `let`-bindings
are semantically equivalent (`ExprRel (ValRel emptyRelEnv (transTy τ)) t₁ t₂`). -/
theorem wb89_coherence_theorem {E : ClassEnv} {instEnv : InstDictEnv E}
    (hcoh : CoherentClassEnv E instEnv)
    {e : SrcExpr} {τ : Ty} {t₁ t₂ : TargetExpr}
    (h₁ : Elab E instEnv [] [] 0 e τ t₁) (h₂ : Elab E instEnv [] [] 0 e τ t₂)
    (hlet : CoherentLetCtxs E instEnv 0 [] e) :
    ExprRel (ValRel emptyRelEnv (transTy τ)) t₁ t₂ := by
  have h := wb89_coherence_open hcoh h₁ h₂
    (fun _ _ hl => by simp [lookupSrcCtx] at hl)
    (predCtxCoherent_nil hcoh) hlet emptyRelEnv_isValPER
    (θ₁ := TargetTy.tBVar) (θ₂ := TargetTy.tBVar)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (γ₁ := fun _ => none) (γ₂ := fun _ => none)
    ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h,
     fun _ _ h => by simp [transEnv, dictEnv, srcEnv, lookupTargetCtx] at h⟩
  simpa [substAll_id] using h

/-- **Observable Boolean Coherence Corollary (`wb89_closed_bool_coherence`):**
Any two elaborations of a closed `Bool` source program under a coherent class environment
evaluate to the exact same Boolean literal. -/
theorem wb89_closed_bool_coherence {E : ClassEnv} {instEnv : InstDictEnv E}
    (hcoh : CoherentClassEnv E instEnv)
    {e : SrcExpr} {t₁ t₂ : TargetExpr}
    (h₁ : Elab E instEnv [] [] 0 e .tBool t₁) (h₂ : Elab E instEnv [] [] 0 e .tBool t₂)
    (hlet : CoherentLetCtxs E instEnv 0 [] e) :
    ∃ b : Bool, TStepStar t₁ (.litBool b) ∧ TStepStar t₂ (.litBool b) := by
  rcases wb89_coherence_theorem hcoh h₁ h₂ hlet with ⟨_, _, hs₁, hs₂, ⟨b, rfl, rfl⟩⟩
  exact ⟨b, hs₁, hs₂⟩

/-- **Observable Integer Coherence Corollary (`wb89_closed_int_coherence`):**
Any two elaborations of a closed `Int` source program under a coherent class environment
evaluate to the exact same integer literal. -/
theorem wb89_closed_int_coherence {E : ClassEnv} {instEnv : InstDictEnv E}
    (hcoh : CoherentClassEnv E instEnv)
    {e : SrcExpr} {t₁ t₂ : TargetExpr}
    (h₁ : Elab E instEnv [] [] 0 e .tInt t₁) (h₂ : Elab E instEnv [] [] 0 e .tInt t₂)
    (hlet : CoherentLetCtxs E instEnv 0 [] e) :
    ∃ n : Int, TStepStar t₁ (.litInt n) ∧ TStepStar t₂ (.litInt n) := by
  rcases wb89_coherence_theorem hcoh h₁ h₂ hlet with ⟨_, _, hs₁, hs₂, ⟨n, rfl, rfl⟩⟩
  exact ⟨n, hs₁, hs₂⟩

/-! ### Section 4: Standard Coherent `Eq`/`Ord`/`Show`, Polymorphic Witnesses, & Flagship Theorem 3 -/

/-- Class declaration `class Eq a where eq : a → a → Bool`. -/
def eqClassDecl : ClassDecl :=
  ⟨eqClass, [], [(eqMethod, .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))]⟩

/-- Class declaration `class Eq a => Ord a where lt : a → a → Bool`. -/
def ordClassDecl : ClassDecl :=
  ⟨ordClass, [eqClass], [(ltMethod, .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))]⟩

/-- Class declaration `class Show a where show : a → Int`. -/
def showClassDecl : ClassDecl :=
  ⟨showClass, [], [(showMethod, .tArr (.bvar 0) .tInt)]⟩

/-- Instance declaration `instance Eq Int`. -/
def instEqInt : InstDecl := ⟨0, eqClass, 0, .tInt, []⟩

/-- Instance declaration `instance Eq Bool`. -/
def instEqBool : InstDecl := ⟨1, eqClass, 0, .tBool, []⟩

/-- Instance declaration `instance Eq a => Eq (List a)`. -/
def instEqList : InstDecl := ⟨2, eqClass, 1, .tList (.bvar 0), [⟨eqClass, .bvar 0⟩]⟩

/-- Instance declaration `instance (Eq a, Eq b) => Eq (a × b)`. -/
def instEqPair : InstDecl :=
  ⟨3, eqClass, 2, .tPair (.bvar 0) (.bvar 1), [⟨eqClass, .bvar 0⟩, ⟨eqClass, .bvar 1⟩]⟩

/-- Instance declaration `instance Ord Int`. -/
def instOrdInt : InstDecl := ⟨4, ordClass, 0, .tInt, []⟩

/-- Instance declaration `instance Show Int`. -/
def instShowInt : InstDecl := ⟨5, showClass, 0, .tInt, []⟩

/-- Standard coherent Wadler–Blott class environment (`Eq`, `Ord` with superclass `Eq`, `Show`,
and non-overlapping constructor-headed instances). -/
def stdClassEnv : ClassEnv :=
  ⟨[eqClassDecl, ordClassDecl, showClassDecl],
   [instEqInt, instEqBool, instEqList, instEqPair, instOrdInt, instShowInt]⟩

/-- Target dictionary value for `Eq Int`: `(λ x y. intEq x y, ())`. -/
def dictEqInt : TargetExpr :=
  dictTupleExpr
    [.lam (.src 0) .tInt (.lam (.src 1) .tInt (.binOp .intEq (.var (.src 0)) (.var (.src 1))))]

/-- Target dictionary value for `Eq Bool`: `(λ x y. boolEq x y, ())`. -/
def dictEqBool : TargetExpr :=
  dictTupleExpr
    [.lam (.src 0) .tBool (.lam (.src 1) .tBool (.binOp .boolEq (.var (.src 0)) (.var (.src 1))))]

/-- Target dictionary transformer for `Eq a => Eq (List a)` using structural list recursion
`listRec` to decide elementwise equality of arbitrarily nested lists. -/
def dictEqList : TargetExpr :=
  .tLam
    (.lam (.dict 0) (dictTupleTy [.tArr (.tBVar 0) (.tArr (.tBVar 0) .tBool)])
      (dictTupleExpr
        [.lam (.src 0) (.tList (.tBVar 0))
          (.listRec (.tBVar 0) (.tArr (.tList (.tBVar 0)) .tBool)
            (.var (.src 0))
            (.lam (.src 1) (.tList (.tBVar 0))
              (.listRec (.tBVar 0) .tBool (.var (.src 1)) (.litBool true)
                (.lam (.src 2) (.tBVar 0)
                  (.lam (.src 3) (.tList (.tBVar 0))
                    (.lam (.src 4) .tBool (.litBool false))))))
            (.lam (.src 2) (.tBVar 0)
              (.lam (.src 3) (.tList (.tBVar 0))
                (.lam (.src 4) (.tArr (.tList (.tBVar 0)) .tBool)
                  (.lam (.src 1) (.tList (.tBVar 0))
                    (.listRec (.tBVar 0) .tBool (.var (.src 1)) (.litBool false)
                      (.lam (.src 5) (.tBVar 0)
                        (.lam (.src 6) (.tList (.tBVar 0))
                          (.lam (.src 7) .tBool
                            (.binOp .boolAnd
                              (.app (.app (dictProj 0 (.var (.dict 0))) (.var (.src 2))) (.var (.src 5)))
                              (.app (.var (.src 4)) (.var (.src 6)))))))))))))]))

/-- Target dictionary transformer for `(Eq a, Eq b) => Eq (a × b)`. -/
def dictEqPair : TargetExpr :=
  .tLam (.tLam
    (.lam (.dict 0) (dictTupleTy [.tArr (.tBVar 0) (.tArr (.tBVar 0) .tBool)])
      (.lam (.dict 1) (dictTupleTy [.tArr (.tBVar 1) (.tArr (.tBVar 1) .tBool)])
        (dictTupleExpr
          [.lam (.src 0) (.tPair (.tBVar 0) (.tBVar 1))
            (.lam (.src 1) (.tPair (.tBVar 0) (.tBVar 1))
              (.binOp .boolAnd
                (.app (.app (dictProj 0 (.var (.dict 0))) (.fst (.var (.src 0)))) (.fst (.var (.src 1))))
                (.app (.app (dictProj 0 (.var (.dict 1))) (.snd (.var (.src 0)))) (.snd (.var (.src 1))))))]))))

/-- Target dictionary value for `Ord Int`: `(dictEqInt, (λ x y. intLt x y, ()))`. -/
def dictOrdInt : TargetExpr :=
  dictTupleExpr
    [dictEqInt,
     .lam (.src 0) .tInt (.lam (.src 1) .tInt (.binOp .intLt (.var (.src 0)) (.var (.src 1))))]

/-- Target dictionary value for `Show Int`: `(λ _ : Int. 1, ())`. -/
def dictShowInt : TargetExpr :=
  dictTupleExpr [.lam (.src 0) .tInt (.litInt 1)]

/-- Standard coherent instance dictionary implementation environment. -/
def stdInstEnv : InstDictEnv stdClassEnv where
  impl inst :=
    if inst.instId == 0 then dictEqInt
    else if inst.instId == 1 then dictEqBool
    else if inst.instId == 2 then dictEqList
    else if inst.instId == 3 then dictEqPair
    else if inst.instId == 4 then dictOrdInt
    else dictShowInt

/-- `stdClassEnv` is a well-formed acyclic class environment. -/
theorem stdClassEnv_wf : WellFormedClassEnv stdClassEnv := by
  refine ⟨⟨fun c => if c == ordClass then 1 else 0, ?_, ?_⟩, ?_, ?_⟩
  · intro cd hcd
    simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl | rfl <;> decide
  · intro cd hcd s hs
    simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl | rfl
    · simp [eqClassDecl] at hs
    · simp only [ordClassDecl, List.mem_singleton] at hs; subst hs
      exact ⟨⟨eqClassDecl, rfl⟩, by decide⟩
    · simp [showClassDecl] at hs
  · intro cd hcd p hp
    simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl | rfl <;>
      (simp only [eqClassDecl, ordClassDecl, showClassDecl, List.mem_singleton] at hp; subst hp;
       exact ⟨by simp [TyBVarScoped], by simp [HasNoTVar]⟩)
  · intro inst hinst
    simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at hinst
    rcases hinst with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, trivial, fun _ hp => by simp [instEqInt] at hp⟩
    · exact ⟨trivial, trivial, fun _ hp => by simp [instEqBool] at hp⟩
    · refine ⟨by simp [instEqList, TyBVarScoped], trivial, fun p hp => ?_⟩
      simp only [instEqList, List.mem_singleton] at hp; subst hp
      exact ⟨by simp [instEqList, TyBVarScoped], trivial⟩
    · refine ⟨⟨by simp [instEqPair, TyBVarScoped], by simp [instEqPair, TyBVarScoped]⟩,
        ⟨trivial, trivial⟩, fun p hp => ?_⟩
      simp only [instEqPair, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by simp [instEqPair, TyBVarScoped], trivial⟩
    · exact ⟨trivial, trivial, fun _ hp => by simp [instOrdInt] at hp⟩
    · exact ⟨trivial, trivial, fun _ hp => by simp [instShowInt] at hp⟩

/-- `stdClassEnv` satisfies Paterson head-variable coverage. -/
theorem stdClassEnv_headCovers : HeadCoversVars stdClassEnv := by
  intro inst hinst i hi
  simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at hinst
  rcases hinst with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [instEqInt] at hi
  · simp [instEqBool] at hi
  · have hi0 : i = 0 := by simp [instEqList] at hi; omega
    subst hi0; rfl
  · simp only [instEqPair] at hi ⊢
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp [instOrdInt] at hi
  · simp [instShowInt] at hi

/-- `stdClassEnv` satisfies `NonOverlapping`. -/
theorem stdClassEnv_nonOverlapping : NonOverlapping stdClassEnv := by
  intro inst₁ h₁ inst₂ h₂ args₁ args₂ hl₁ hl₂ hcls hty
  simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [instEqInt, instEqBool, instEqList, instEqPair, instOrdInt, instShowInt,
    eqClass, ordClass, showClass] at hcls; done)
  all_goals try (simp [instEqInt, instEqBool, instEqList, instEqPair, instOrdInt, instShowInt,
    instTy, substBVar, instSubst] at hty; done)
  · cases args₁ with
    | nil => cases args₂ with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp [instEqInt] at hl₂
    | cons _ _ => simp [instEqInt] at hl₁
  · cases args₁ with
    | nil => cases args₂ with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp [instEqBool] at hl₂
    | cons _ _ => simp [instEqBool] at hl₁
  · refine ⟨rfl, instTy_args_unique (pat := .tList (.bvar 0)) (arity := 1) (fun i hi => by
      have : i = 0 := by omega
      subst this; rfl) hl₁ hl₂ hty⟩
  · refine ⟨rfl, instTy_args_unique (pat := .tPair (.bvar 0) (.bvar 1)) (arity := 2) (fun i hi => by
      have h01 : i = 0 ∨ i = 1 := by omega
      rcases h01 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl) hl₁ hl₂ hty⟩
  · cases args₁ with
    | nil => cases args₂ with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp [instOrdInt] at hl₂
    | cons _ _ => simp [instOrdInt] at hl₁
  · cases args₁ with
    | nil => cases args₂ with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp [instShowInt] at hl₂
    | cons _ _ => simp [instShowInt] at hl₁

/-- `stdClassEnv` satisfies Paterson size decrease (for decidable `resolvePred` completeness). -/
theorem stdClassEnv_paterson : PatersonDecreasing stdClassEnv := by
  intro inst hinst args hlen p hp
  simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at hinst
  rcases hinst with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [instEqInt] at hp
  · simp [instEqBool] at hp
  · simp only [instEqList, List.mem_singleton] at hp; subst hp
    simp only [instEqList] at hlen ⊢
    cases args with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp [instTy, substBVar, instSubst, tySize]
      | cons _ _ => simp at hlen
  · simp only [instEqPair, List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [instEqPair] at hlen
    cases args with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest' =>
        cases rest' with
        | nil =>
          rcases hp with rfl | rfl <;>
            (simp [instEqPair, instTy, substBVar, instSubst, tySize]; omega)
        | cons _ _ => simp at hlen
  · simp [instOrdInt] at hp
  · simp [instShowInt] at hp

/-- `stdInstEnv` implements every instance in `stdClassEnv` with exact target type. -/
theorem stdInstEnv_wellTyped : WellTypedInstEnv stdClassEnv stdInstEnv := by
  intro inst hinst
  simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at hinst
  rcases hinst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .pair (.lam trivial (.lam trivial (.binOp (.var rfl) (.var rfl)))) .litUnit
  · exact .pair (.lam trivial (.lam trivial (.binOp (.var rfl) (.var rfl)))) .litUnit
  · refine .tLam (.lam ⟨⟨by simp [TargetTyScoped], by simp [TargetTyScoped], trivial⟩, trivial⟩ ?_)
    refine .pair (.lam (by simp [TargetTyScoped]) ?_) .litUnit
    refine .listRec (by simp [TargetTyScoped]) ⟨by simp [TargetTyScoped], trivial⟩ (.var rfl) ?_ ?_
    · refine .lam (by simp [TargetTyScoped]) ?_
      exact .listRec (by simp [TargetTyScoped]) trivial (.var rfl) (.litBool true)
        (.lam (by simp [TargetTyScoped]) (.lam (by simp [TargetTyScoped]) (.lam trivial (.litBool false))))
    · refine .lam (by simp [TargetTyScoped]) (.lam (by simp [TargetTyScoped])
        (.lam ⟨by simp [TargetTyScoped], trivial⟩ (.lam (by simp [TargetTyScoped]) ?_)))
      refine .listRec (by simp [TargetTyScoped]) trivial (.var rfl) (.litBool false) ?_
      refine .lam (by simp [TargetTyScoped]) (.lam (by simp [TargetTyScoped]) (.lam trivial ?_))
      exact .binOp
        (.app (.app (.fst (.var rfl)) (.var rfl)) (.var rfl))
        (.app (.var rfl) (.var rfl))
  · refine .tLam (.tLam (.lam ⟨⟨by simp [TargetTyScoped], by simp [TargetTyScoped], trivial⟩, trivial⟩
      (.lam ⟨⟨by simp [TargetTyScoped], by simp [TargetTyScoped], trivial⟩, trivial⟩ ?_)))
    refine .pair (.lam ⟨by simp [TargetTyScoped], by simp [TargetTyScoped]⟩
      (.lam ⟨by simp [TargetTyScoped], by simp [TargetTyScoped]⟩ ?_)) .litUnit
    exact .binOp
      (.app (.app (.fst (.var rfl)) (.fst (.var rfl))) (.fst (.var rfl)))
      (.app (.app (.fst (.var rfl)) (.snd (.var rfl))) (.snd (.var rfl)))
  · exact .pair (.pair (.lam trivial (.lam trivial (.binOp (.var rfl) (.var rfl)))) .litUnit)
      (.pair (.lam trivial (.lam trivial (.binOp (.var rfl) (.var rfl)))) .litUnit)
  · exact .pair (.lam trivial (.litInt 1)) .litUnit

/-- `stdClassEnv` with `stdInstEnv` satisfies full superclass-dictionary coherence (`Ord Int`
projects directly to `dictEqInt`). -/
theorem stdClassEnv_superCoherent : SuperDictCoherent stdClassEnv stdInstEnv := by
  intro inst hmem j c₂ hsup args hlen _ subs _
  simp only [stdClassEnv, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [ClassEnv.superclassesOf, ClassEnv.findClass, stdClassEnv, eqClassDecl, instEqInt] at hsup
  · simp [ClassEnv.superclassesOf, ClassEnv.findClass, stdClassEnv, eqClassDecl, instEqBool] at hsup
  · simp [ClassEnv.superclassesOf, ClassEnv.findClass, stdClassEnv, eqClassDecl, instEqList] at hsup
  · simp [ClassEnv.superclassesOf, ClassEnv.findClass, stdClassEnv, eqClassDecl, instEqPair] at hsup
  · cases j with
    | succ k =>
      have hnone : (stdClassEnv.superclassesOf instOrdInt.cls)[k + 1]? = none := rfl
      rw [hnone] at hsup; simp at hsup
    | zero =>
      have h0 : (stdClassEnv.superclassesOf instOrdInt.cls)[0]? = some eqClass := rfl
      rw [h0] at hsup
      have hc₂ : c₂ = eqClass := (Option.some.inj hsup).symm
      subst hc₂
      cases args with
      | cons _ _ => simp [instOrdInt] at hlen
      | nil =>
        cases subs with
        | nil =>
          refine ⟨.byInst instEqInt (by simp [stdClassEnv]) [] rfl .nil,
            by simp [IsInstanceOnly, IsInstanceOnlyList], ?_⟩
          have hstep : TStep (dictProj 0 (elabEntails stdInstEnv
              (.byInst (P := []) instOrdInt (by simp [stdClassEnv]) [] rfl .nil))) dictEqInt :=
            .fstPair (by decide) (by decide)
          have hself : ExprRel (ValRel emptyRelEnv (dictTy stdClassEnv ⟨eqClass, .tInt⟩))
              dictEqInt dictEqInt :=
            target_closed_self_rel
              (stdInstEnv_wellTyped instEqInt (by simp [stdClassEnv]))
              emptyRelEnv_isValPER
          exact exprRel_head_expand (tstepStar_single hstep) (.refl _) hself
  · simp [ClassEnv.superclassesOf, ClassEnv.findClass, stdClassEnv, eqClassDecl, ordClassDecl,
      showClassDecl, instShowInt, eqClass, ordClass, showClass] at hsup

/-- The standard `Eq`/`Ord`/`Show` class environment is a full `CoherentClassEnv`. -/
theorem stdClassEnv_coherent : CoherentClassEnv stdClassEnv stdInstEnv :=
  ⟨stdClassEnv_wf, stdClassEnv_headCovers, stdClassEnv_nonOverlapping,
   stdInstEnv_wellTyped, stdClassEnv_superCoherent⟩

/-- Helper source constructor for a literal list of integers `[n₁, ..., nₖ]`. -/
def srcIntList : List Int → SrcExpr
  | [] => .nil .tInt
  | n :: rest => .cons (.litInt n) (srcIntList rest)

/-- Helper source constructor for a literal list of booleans. -/
def srcBoolList : List Bool → SrcExpr
  | [] => .nil .tBool
  | b :: rest => .cons (.litBool b) (srcBoolList rest)

/-- Source program testing `eq @Int a b`. -/
def progEqInt (a b : Int) : SrcExpr :=
  .app (.app (.method eqClass eqMethod .tInt) (.litInt a)) (.litInt b)

/-- Source program testing `eq @Bool a b`. -/
def progEqBool (a b : Bool) : SrcExpr :=
  .app (.app (.method eqClass eqMethod .tBool) (.litBool a)) (.litBool b)

/-- Source program testing `eq @(List Int) xs ys`. -/
def progEqIntList (xs ys : List Int) : SrcExpr :=
  .app (.app (.method eqClass eqMethod (.tList .tInt)) (srcIntList xs)) (srcIntList ys)

/-- Source program testing `eq @(List Bool) xs ys`. -/
def progEqBoolList (xs ys : List Bool) : SrcExpr :=
  .app (.app (.method eqClass eqMethod (.tList .tBool)) (srcBoolList xs)) (srcBoolList ys)

/-- Source program testing `eq @(Int × Bool) (a₁, b₁) (a₂, b₂)`. -/
def progEqPair (a₁ : Int) (b₁ : Bool) (a₂ : Int) (b₂ : Bool) : SrcExpr :=
  .app (.app (.method eqClass eqMethod (.tPair .tInt .tBool))
    (.pair (.litInt a₁) (.litBool b₁)))
    (.pair (.litInt a₂) (.litBool b₂))

/-- Polymorphic scheme `∀ a. Eq a ⇒ a → Bool` for `eqSelf`. -/
def eqSelfScheme : Scheme :=
  ⟨1, ⟨[⟨eqClass, .bvar 0⟩], .tArr (.bvar 0) .tBool⟩⟩

/-- Polymorphic source program `let eqSelf : ∀ a. Eq a ⇒ a → Bool = λ x. eq @a x x in
(eqSelf @Int 5, eqSelf @(List Int) [1, 2])`. -/
def progPolyEqSelf : SrcExpr :=
  .letPoly 0 eqSelfScheme
    (.lam 1 (.bvar 0)
      (.app (.app (.method eqClass eqMethod (.bvar 0)) (.var 1 [])) (.var 1 [])))
    (.pair
      (.app (.var 0 [.tInt]) (.litInt 5))
      (.app (.var 0 [.tList .tInt]) (srcIntList [1, 2])))

/-- Direct derivation of `Eq Int` in `stdClassEnv`. -/
def derivEqIntDirect : EntailsDeriv stdClassEnv [] ⟨eqClass, .tInt⟩ :=
  .byInst instEqInt (by simp [stdClassEnv]) [] rfl .nil

/-- Superclass derivation of `Eq Int` via `Ord Int` in `stdClassEnv`. -/
def derivEqIntViaOrd : EntailsDeriv stdClassEnv [] ⟨eqClass, .tInt⟩ :=
  .bySuper ordClass eqClass .tInt 0 rfl
    (.byInst instOrdInt (by simp [stdClassEnv]) [] rfl .nil)

/-- Direct derivation of `Eq Bool` in `stdClassEnv`. -/
def derivEqBool : EntailsDeriv stdClassEnv [] ⟨eqClass, .tBool⟩ :=
  .byInst instEqBool (by simp [stdClassEnv]) [] rfl .nil

/-- Derivation of `Eq (List Int)` in `stdClassEnv`. -/
def derivEqListInt : EntailsDeriv stdClassEnv [] ⟨eqClass, .tList .tInt⟩ :=
  .byInst instEqList (by simp [stdClassEnv]) [.tInt] rfl (.cons derivEqIntDirect .nil)

/-- Derivation of `Eq (List Bool)` in `stdClassEnv`. -/
def derivEqListBool : EntailsDeriv stdClassEnv [] ⟨eqClass, .tList .tBool⟩ :=
  .byInst instEqList (by simp [stdClassEnv]) [.tBool] rfl (.cons derivEqBool .nil)

/-- Derivation of `Eq (Int × Bool)` in `stdClassEnv`. -/
def derivEqPairIntBool : EntailsDeriv stdClassEnv [] ⟨eqClass, .tPair .tInt .tBool⟩ :=
  .byInst instEqPair (by simp [stdClassEnv]) [.tInt, .tBool] rfl
    (.cons derivEqIntDirect (.cons derivEqBool .nil))

/-- Elaborated target term for `eq @Int a b` via direct `Eq Int` instance. -/
def targetEqInt (a b : Int) : TargetExpr :=
  .app (.app (dictProj 0 (elabEntails stdInstEnv derivEqIntDirect)) (.litInt a)) (.litInt b)

/-- Elaborated target term for `eq @Int a b` via superclass projection from `Ord Int`. -/
def targetEqIntViaOrd (a b : Int) : TargetExpr :=
  .app (.app (dictProj 0 (elabEntails stdInstEnv derivEqIntViaOrd)) (.litInt a)) (.litInt b)

/-- Elaborated target term for `eq @Bool a b`. -/
def targetEqBool (a b : Bool) : TargetExpr :=
  .app (.app (dictProj 0 (elabEntails stdInstEnv derivEqBool)) (.litBool a)) (.litBool b)

/-- Elaborated target term for `eq @(List Int) xs ys`. -/
def targetEqIntList (xs ys : List Int) : TargetExpr :=
  let rec enc : List Int → TargetExpr
    | [] => .nil .tInt
    | n :: rest => .cons (.litInt n) (enc rest)
  .app (.app (dictProj 0 (elabEntails stdInstEnv derivEqListInt)) (enc xs)) (enc ys)

/-- Elaborated target term for `eq @(List Bool) xs ys`. -/
def targetEqBoolList (xs ys : List Bool) : TargetExpr :=
  let rec enc : List Bool → TargetExpr
    | [] => .nil .tBool
    | b :: rest => .cons (.litBool b) (enc rest)
  .app (.app (dictProj 0 (elabEntails stdInstEnv derivEqListBool)) (enc xs)) (enc ys)

/-- Elaborated target term for `eq @(Int × Bool) (a₁, b₁) (a₂, b₂)`. -/
def targetEqPair (a₁ : Int) (b₁ : Bool) (a₂ : Int) (b₂ : Bool) : TargetExpr :=
  .app (.app (dictProj 0 (elabEntails stdInstEnv derivEqPairIntBool))
    (.pair (.litInt a₁) (.litBool b₁)))
    (.pair (.litInt a₂) (.litBool b₂))

/-- Kernel-checked `rfl` execution witness: `eq @Int 3 3 ↦* true`. -/
theorem witness_eqInt_true : evalSteps 20 (targetEqInt 3 3) = .litBool true := rfl

/-- Kernel-checked `rfl` execution witness: `eq @Int 3 4 ↦* false`. -/
theorem witness_eqInt_false : evalSteps 20 (targetEqInt 3 4) = .litBool false := rfl

/-- Kernel-checked `rfl` execution witness: `eq @Int 5 5` via superclass `Ord Int → Eq Int`
also reduces to `true` (demonstrating semantic coherence across distinct target terms!). -/
theorem witness_eqInt_viaOrd_true : evalSteps 20 (targetEqIntViaOrd 5 5) = .litBool true := rfl

/-- Kernel-checked `rfl` execution witness: `eq @Bool true true ↦* true`. -/
theorem witness_eqBool_true : evalSteps 20 (targetEqBool true true) = .litBool true := rfl

/-- Kernel-checked `rfl` execution witness: `eq @Bool true false ↦* false`. -/
theorem witness_eqBool_false : evalSteps 20 (targetEqBool true false) = .litBool false := rfl

/-- Kernel-checked `rfl` execution witness: `eq @(List Int) [1, 2] [1, 2] ↦* true`. -/
theorem witness_eqListInt_true :
    evalSteps 80 (targetEqIntList [1, 2] [1, 2]) = .litBool true := rfl

/-- Kernel-checked `rfl` execution witness: `eq @(List Int) [1, 2] [1, 3] ↦* false`. -/
theorem witness_eqListInt_false :
    evalSteps 80 (targetEqIntList [1, 2] [1, 3]) = .litBool false := rfl

/-- Kernel-checked `rfl` execution witness: `eq @(List Int) [1] [1, 2] ↦* false`. -/
theorem witness_eqListInt_len_false :
    evalSteps 80 (targetEqIntList [1] [1, 2]) = .litBool false := rfl

/-- Kernel-checked `rfl` execution witness: `eq @(List Bool) [true, false] [true, false] ↦* true`. -/
theorem witness_eqListBool_true :
    evalSteps 80 (targetEqBoolList [true, false] [true, false]) = .litBool true := rfl

/-- Kernel-checked `rfl` execution witness: `eq @(Int × Bool) (7, true) (7, true) ↦* true`. -/
theorem witness_eqPair_true :
    evalSteps 40 (targetEqPair 7 true 7 true) = .litBool true := rfl

/-- Kernel-checked `rfl` execution witness: `eq @(Int × Bool) (7, true) (7, false) ↦* false`. -/
theorem witness_eqPair_false :
    evalSteps 40 (targetEqPair 7 true 7 false) = .litBool false := rfl

/-- Decidable resolution witness that `resolvePred` automatically resolves `Eq (List Int)` in
`stdClassEnv`. -/
theorem witness_resolve_eqListInt :
    (resolvePred stdClassEnv [] (tySize (.tList .tInt)) ⟨eqClass, .tList .tInt⟩).isSome = true :=
  resolvePred_complete_instOnly stdClassEnv_wf stdClassEnv_headCovers stdClassEnv_paterson
    derivEqListInt ⟨trivial, trivial⟩

/-- Elaborated target term for polymorphic `progPolyEqSelf`. -/
def targetPolyEqSelf : TargetExpr :=
  .letE (.src 0)
    (wrapTLam 1
      (wrapDictLams 0 [dictTy stdClassEnv ⟨eqClass, .bvar 0⟩]
        (.lam (.src 1) (.tBVar 0)
          (.app (.app (dictProj 0 (.var (.dict 0))) (.var (.src 1))) (.var (.src 1))))))
    (.pair
      (.app (applyArgs (applyTArgs (.var (.src 0)) [.tInt])
        [elabEntails stdInstEnv derivEqIntDirect]) (.litInt 5))
      (.app (applyArgs (applyTArgs (.var (.src 0)) [.tList .tInt])
        [elabEntails stdInstEnv derivEqListInt])
        (.cons (.litInt 1) (.cons (.litInt 2) (.nil .tInt)))))

/-- Kernel-checked `rfl` execution witness for polymorphic `letPoly`:
`let eqSelf : ∀ a. Eq a ⇒ a → Bool = ... in (eqSelf @Int 5, eqSelf @(List Int) [1, 2])`
evaluates to `(true, true)`. -/
theorem witness_polyEqSelf :
    evalSteps 120 targetPolyEqSelf = .pair (.litBool true) (.litBool true) := rfl

/-- Consolidated polymorphic `Eq Int` / `Eq Bool` / `Eq (List a)` / `Ord Int → Eq Int` / `letPoly`
elaboration and execution witnesses in `stdClassEnv`. -/
theorem wb89_polymorphic_eq_witnesses :
    Elab stdClassEnv stdInstEnv [] [] 0 (progEqInt 5 5) .tBool (targetEqInt 5 5) ∧
    Elab stdClassEnv stdInstEnv [] [] 0 (progEqInt 5 5) .tBool (targetEqIntViaOrd 5 5) ∧
    targetEqInt 5 5 ≠ targetEqIntViaOrd 5 5 ∧
    TStepStar (targetEqInt 5 5) (.litBool true) ∧
    TStepStar (targetEqIntViaOrd 5 5) (.litBool true) ∧
    Elab stdClassEnv stdInstEnv [] [] 0 (progEqBool true false) .tBool (targetEqBool true false) ∧
    TStepStar (targetEqBool true false) (.litBool false) ∧
    Elab stdClassEnv stdInstEnv [] [] 0
      (progEqIntList [1, 2] [1, 2]) .tBool (targetEqIntList [1, 2] [1, 2]) ∧
    TStepStar (targetEqIntList [1, 2] [1, 2]) (.litBool true) ∧
    Elab stdClassEnv stdInstEnv [] [] 0 progPolyEqSelf (.tPair .tBool .tBool) targetPolyEqSelf ∧
    TStepStar targetPolyEqSelf (.pair (.litBool true) (.litBool true)) := by
  refine ⟨?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .app (.app (.method (τ := .tInt) (mIdx := 0)
      (mty := .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))
      rfl trivial derivEqIntDirect) (.litInt 5)) (.litInt 5)
  · exact .app (.app (.method (τ := .tInt) (mIdx := 0)
      (mty := .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))
      rfl trivial derivEqIntViaOrd) (.litInt 5)) (.litInt 5)
  · exact evalSteps_sound 20 (targetEqInt 5 5)
  · exact evalSteps_sound 20 (targetEqIntViaOrd 5 5)
  · exact .app (.app (.method (τ := .tBool) (mIdx := 0)
      (mty := .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))
      rfl trivial derivEqBool) (.litBool true)) (.litBool false)
  · exact evalSteps_sound 20 (targetEqBool true false)
  · exact .app (.app (.method (τ := .tList .tInt) (mIdx := 0)
      (mty := .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))
      rfl trivial derivEqListInt)
      (.cons (.litInt 1) (.cons (.litInt 2) (.nil trivial))))
      (.cons (.litInt 1) (.cons (.litInt 2) (.nil trivial)))
  · exact evalSteps_sound 80 (targetEqIntList [1, 2] [1, 2])
  · refine .letPoly (σ := eqSelfScheme)
      ⟨fun p hp => by simp [eqSelfScheme] at hp; subst hp; simp [eqSelfScheme, PredScoped, TyBVarScoped],
       by simp [eqSelfScheme, TyBVarScoped]⟩ ?_ ?_
    · refine .lam (by simp [eqSelfScheme, TyBVarScoped]) ?_
      have hm : Elab stdClassEnv stdInstEnv
          (List.map (liftPred eqSelfScheme.arity) [] ++ eqSelfScheme.qual.preds)
          ((1, monoScheme (.bvar 0)) :: liftSrcCtx eqSelfScheme.arity [])
          (eqSelfScheme.arity + 0) (.method eqClass eqMethod (.bvar 0))
          (.tArr (.bvar 0) (.tArr (.bvar 0) .tBool))
          (dictProj 0 (.var (.dict 0))) :=
        .method (E := stdClassEnv) (instEnv := stdInstEnv) (P := [⟨eqClass, .bvar 0⟩])
          (k := 1) (c := eqClass) (m := eqMethod) (τ := .bvar 0)
          (mIdx := 0) (mty := .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))
          rfl (by simp [TyBVarScoped]) (.byAssump 0 ⟨eqClass, .bvar 0⟩ rfl)
      exact .app (.app hm
        (.var (σ := monoScheme (.bvar 0)) (args := []) rfl rfl (fun _ h => by simp at h) .nil))
        (.var (σ := monoScheme (.bvar 0)) (args := []) rfl rfl (fun _ h => by simp at h) .nil)
    · refine .pair ?_ ?_
      · exact .app (.var (σ := eqSelfScheme) (args := [.tInt]) rfl rfl
          (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; trivial)
          (.cons derivEqIntDirect .nil)) (.litInt 5)
      · exact .app (.var (σ := eqSelfScheme) (args := [.tList .tInt]) rfl rfl
          (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; trivial)
          (.cons derivEqListInt .nil))
          (.cons (.litInt 1) (.cons (.litInt 2) (.nil trivial)))
  · exact evalSteps_sound 120 targetPolyEqSelf

/-! #### Flagship Theorem 3: Overlapping-Instance Incoherence Sharpness Counterexamples -/

/-- Overlapping blanket instance `instance Eq a` (returning constant `false`), conflicting with
`instance Eq Int` (`intEq`). -/
def instEqBlanket : InstDecl := ⟨10, eqClass, 1, .bvar 0, []⟩

/-- Overlapping `Eq` class environment containing both `instance Eq Int` and blanket
`instance Eq a`. -/
def overlapEqEnv : ClassEnv :=
  ⟨[eqClassDecl], [instEqInt, instEqBlanket]⟩

/-- Target dictionary transformer for blanket `instance Eq a`: `Λ a. (λ _ _ : a. false, ())`. -/
def dictEqBlanket : TargetExpr :=
  .tLam (dictTupleExpr [.lam (.src 0) (.tBVar 0) (.lam (.src 1) (.tBVar 0) (.litBool false))])

/-- Well-typed instance dictionary implementations for `overlapEqEnv`. -/
def overlapEqInstEnv : InstDictEnv overlapEqEnv where
  impl inst := if inst.instId == 0 then dictEqInt else dictEqBlanket

/-- `overlapEqEnv` is well-formed (`WellFormedClassEnv`). -/
theorem overlapEqEnv_wf : WellFormedClassEnv overlapEqEnv := by
  refine ⟨⟨fun _ => 0, ?_, ?_⟩, ?_, ?_⟩
  · intro cd hcd; simp only [overlapEqEnv, List.mem_singleton] at hcd; subst hcd; decide
  · intro cd hcd s hs; simp only [overlapEqEnv, List.mem_singleton] at hcd; subst hcd; simp [eqClassDecl] at hs
  · intro cd hcd p hp
    simp only [overlapEqEnv, List.mem_singleton] at hcd; subst hcd
    simp only [eqClassDecl, List.mem_singleton] at hp; subst hp
    exact ⟨by simp [TyBVarScoped], by simp [HasNoTVar]⟩
  · intro inst hinst
    simp only [overlapEqEnv, List.mem_cons, List.not_mem_nil, or_false] at hinst
    rcases hinst with rfl | rfl
    · exact ⟨trivial, trivial, fun _ hp => by simp [instEqInt] at hp⟩
    · exact ⟨by simp [instEqBlanket, TyBVarScoped], trivial, fun _ hp => by simp [instEqBlanket] at hp⟩

/-- `overlapEqEnv` satisfies `HeadCoversVars`. -/
theorem overlapEqEnv_headCovers : HeadCoversVars overlapEqEnv := by
  intro inst hinst i hi
  simp only [overlapEqEnv, List.mem_cons, List.not_mem_nil, or_false] at hinst
  rcases hinst with rfl | rfl
  · simp [instEqInt] at hi
  · have hi0 : i = 0 := by simp [instEqBlanket] at hi; omega
    subst hi0; rfl

/-- `overlapEqInstEnv` is well-typed (`WellTypedInstEnv`). -/
theorem overlapEqInstEnv_wellTyped : WellTypedInstEnv overlapEqEnv overlapEqInstEnv := by
  intro inst hinst
  simp only [overlapEqEnv, List.mem_cons, List.not_mem_nil, or_false] at hinst
  rcases hinst with rfl | rfl
  · exact .pair (.lam trivial (.lam trivial (.binOp (.var rfl) (.var rfl)))) .litUnit
  · exact .tLam (.pair (.lam (by simp [TargetTyScoped]) (.lam (by simp [TargetTyScoped]) (.litBool false))) .litUnit)

/-- `overlapEqEnv` violates `NonOverlapping` (both `instEqInt` and `instEqBlanket` match
`Eq Int`). -/
theorem overlapEqEnv_not_nonOverlapping : ¬ NonOverlapping overlapEqEnv := by
  intro hno
  have h := hno instEqInt (by simp [overlapEqEnv]) instEqBlanket (by simp [overlapEqEnv])
    [] [.tInt] rfl rfl rfl rfl
  have hne : instEqInt ≠ instEqBlanket := by decide
  exact hne h.1

/-- First elaboration of `eq @Int 1 1` in `overlapEqEnv` (using `instEqInt`). -/
def overlapEqTargetTrue : TargetExpr :=
  .app (.app (dictProj 0 (elabEntails overlapEqInstEnv
    (.byInst (P := []) instEqInt (by simp [overlapEqEnv]) [] rfl .nil))) (.litInt 1)) (.litInt 1)

/-- Second elaboration of `eq @Int 1 1` in `overlapEqEnv` (using blanket `instEqBlanket`). -/
def overlapEqTargetFalse : TargetExpr :=
  .app (.app (dictProj 0 (elabEntails overlapEqInstEnv
    (.byInst (P := []) instEqBlanket (by simp [overlapEqEnv]) [.tInt] rfl .nil))) (.litInt 1)) (.litInt 1)

/-- Kernel-checked `rfl`: first elaboration of `eq @Int 1 1` reduces to `true`. -/
theorem overlapEq_eval_true : evalSteps 20 overlapEqTargetTrue = .litBool true := rfl

/-- Kernel-checked `rfl`: second elaboration of `eq @Int 1 1` reduces to `false`. -/
theorem overlapEq_eval_false : evalSteps 20 overlapEqTargetFalse = .litBool false := rfl

/-- Overlapping blanket instance `instance Show a` (returning constant `2`), conflicting with
`instance Show Int` (returning `1`). -/
def instShowBlanket : InstDecl := ⟨11, showClass, 1, .bvar 0, []⟩

/-- Overlapping `Show` class environment containing both `instance Show Int` and blanket
`instance Show a`. -/
def overlapShowEnv : ClassEnv :=
  ⟨[showClassDecl], [instShowInt, instShowBlanket]⟩

/-- Target dictionary transformer for blanket `instance Show a`: `Λ a. (λ _ : a. 2, ())`. -/
def dictShowBlanket : TargetExpr :=
  .tLam (dictTupleExpr [.lam (.src 0) (.tBVar 0) (.litInt 2)])

/-- Well-typed instance dictionary implementations for `overlapShowEnv`. -/
def overlapShowInstEnv : InstDictEnv overlapShowEnv where
  impl inst := if inst.instId == 5 then dictShowInt else dictShowBlanket

/-- `overlapShowEnv` violates `NonOverlapping`. -/
theorem overlapShowEnv_not_nonOverlapping : ¬ NonOverlapping overlapShowEnv := by
  intro hno
  have h := hno instShowInt (by simp [overlapShowEnv]) instShowBlanket (by simp [overlapShowEnv])
    [] [.tInt] rfl rfl rfl rfl
  have hne : instShowInt ≠ instShowBlanket := by decide
  exact hne h.1

/-- Closed source program `show @Int 0 : Int`. -/
def progShowZero : SrcExpr :=
  .app (.method showClass showMethod .tInt) (.litInt 0)

/-- First elaboration of `show @Int 0` in `overlapShowEnv` (via `instShowInt`, yields `1`). -/
def overlapShowTargetOne : TargetExpr :=
  .app (dictProj 0 (elabEntails overlapShowInstEnv
    (.byInst (P := []) instShowInt (by simp [overlapShowEnv]) [] rfl .nil))) (.litInt 0)

/-- Second elaboration of `show @Int 0` in `overlapShowEnv` (via `instShowBlanket`, yields `2`). -/
def overlapShowTargetTwo : TargetExpr :=
  .app (dictProj 0 (elabEntails overlapShowInstEnv
    (.byInst (P := []) instShowBlanket (by simp [overlapShowEnv]) [.tInt] rfl .nil))) (.litInt 0)

/-- Kernel-checked `rfl`: first elaboration of `show @Int 0` reduces to `1`. -/
theorem overlapShow_eval_one : evalSteps 20 overlapShowTargetOne = .litInt 1 := rfl

/-- Kernel-checked `rfl`: second elaboration of `show @Int 0` reduces to `2`. -/
theorem overlapShow_eval_two : evalSteps 20 overlapShowTargetTwo = .litInt 2 := rfl

/-- **Flagship Theorem 3 (Overlapping-Instance Incoherence Sharpness Counterexample):**
Dropping `NonOverlapping` breaks semantic coherence even when `WellFormedClassEnv`,
`HeadCoversVars`, and `WellTypedInstEnv` all hold:
1. In `overlapEqEnv`, the single closed source program `eq @Int 1 1 : Bool` admits two valid
   dictionary-passing elaborations that evaluate to provably distinct booleans (`true ≠ false`),
   refuting `ExprRel (ValRel emptyRelEnv .tBool)`.
2. In `overlapShowEnv`, the single closed source program `show @Int 0 : Int` admits two valid
   dictionary-passing elaborations that evaluate to provably distinct integers (`1 ≠ 2`),
   refuting `ExprRel (ValRel emptyRelEnv .tInt)`. -/
theorem wb89_overlapping_incoherence_sharpness :
    -- Part 1: Overlapping Eq Int vs Eq a yields true ≠ false
    (WellFormedClassEnv overlapEqEnv ∧
     HeadCoversVars overlapEqEnv ∧
     WellTypedInstEnv overlapEqEnv overlapEqInstEnv ∧
     ¬ NonOverlapping overlapEqEnv ∧
     Elab overlapEqEnv overlapEqInstEnv [] [] 0 (progEqInt 1 1) .tBool overlapEqTargetTrue ∧
     Elab overlapEqEnv overlapEqInstEnv [] [] 0 (progEqInt 1 1) .tBool overlapEqTargetFalse ∧
     TStepStar overlapEqTargetTrue (.litBool true) ∧
     TStepStar overlapEqTargetFalse (.litBool false) ∧
     ¬ ExprRel (ValRel emptyRelEnv .tBool) overlapEqTargetTrue overlapEqTargetFalse) ∧
    -- Part 2: Overlapping Show Int vs Show a yields 1 ≠ 2
    (¬ NonOverlapping overlapShowEnv ∧
     Elab overlapShowEnv overlapShowInstEnv [] [] 0 progShowZero .tInt overlapShowTargetOne ∧
     Elab overlapShowEnv overlapShowInstEnv [] [] 0 progShowZero .tInt overlapShowTargetTwo ∧
     TStepStar overlapShowTargetOne (.litInt 1) ∧
     TStepStar overlapShowTargetTwo (.litInt 2) ∧
     ¬ ExprRel (ValRel emptyRelEnv .tInt) overlapShowTargetOne overlapShowTargetTwo) := by
  have htTrue : TStepStar overlapEqTargetTrue (.litBool true) :=
    evalSteps_sound 20 overlapEqTargetTrue
  have htFalse : TStepStar overlapEqTargetFalse (.litBool false) :=
    evalSteps_sound 20 overlapEqTargetFalse
  have hsOne : TStepStar overlapShowTargetOne (.litInt 1) :=
    evalSteps_sound 20 overlapShowTargetOne
  have hsTwo : TStepStar overlapShowTargetTwo (.litInt 2) :=
    evalSteps_sound 20 overlapShowTargetTwo
  refine ⟨⟨overlapEqEnv_wf, overlapEqEnv_headCovers, overlapEqInstEnv_wellTyped,
           overlapEqEnv_not_nonOverlapping, ?_, ?_, htTrue, htFalse, ?_⟩,
          ⟨overlapShowEnv_not_nonOverlapping, ?_, ?_, hsOne, hsTwo, ?_⟩⟩
  · exact .app (.app (.method (τ := .tInt) (mIdx := 0)
      (mty := .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))
      rfl trivial (.byInst instEqInt (by simp [overlapEqEnv]) [] rfl .nil)) (.litInt 1)) (.litInt 1)
  · exact .app (.app (.method (τ := .tInt) (mIdx := 0)
      (mty := .tArr (.bvar 0) (.tArr (.bvar 0) .tBool))
      rfl trivial (.byInst instEqBlanket (by simp [overlapEqEnv]) [.tInt] rfl .nil)) (.litInt 1)) (.litInt 1)
  · rintro ⟨v₁, v₂, hs₁, hs₂, ⟨b, rfl, rfl⟩⟩
    have h1 := tstepStar_val_unique hs₁ rfl htTrue rfl
    have h2 := tstepStar_val_unique hs₂ rfl htFalse rfl
    cases h1; cases h2
  · exact .app (.method (τ := .tInt) (mIdx := 0) (mty := .tArr (.bvar 0) .tInt)
      rfl trivial (.byInst instShowInt (by simp [overlapShowEnv]) [] rfl .nil)) (.litInt 0)
  · exact .app (.method (τ := .tInt) (mIdx := 0) (mty := .tArr (.bvar 0) .tInt)
      rfl trivial (.byInst instShowBlanket (by simp [overlapShowEnv]) [.tInt] rfl .nil)) (.litInt 0)
  · rintro ⟨v₁, v₂, hs₁, hs₂, ⟨n, rfl, rfl⟩⟩
    have h1 := tstepStar_val_unique hs₁ rfl hsOne rfl
    have h2 := tstepStar_val_unique hs₂ rfl hsTwo rfl
    cases h1; cases h2

end PNP.WB89SoundnessAndCoherenceTheorem
