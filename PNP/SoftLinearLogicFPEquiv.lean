/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SoftLinearLogicSound

/-!
# Exact Equivalence of Soft Linear Logic (`SLL2`) and Polynomial Time (`FP`)

This module completes Yves Lafont's (2004, *Soft linear logic and polynomial time*,
Theoretical Computer Science 318, 163–180) exact characterization of deterministic
polynomial-time functions (`BMPolyTimeFn`) by second-order Soft Linear Logic (`SLL2`):
`InSLLComputable F ↔ BMPolyTimeFn F`.

## Main Components

1. **Completeness (`bmPolyTimeFn_to_inSLLComputable : BMPolyTimeFn F → InSLLComputable F`):**
   Assembles the three-stack configuration transformer `configTrans`, blank-padded initializer
   `initPaddedConfig`, base-type output extractor `extractOutputSLL`, and full clocked
   `BinaryMachine` compiler `bmProgramSLL`, proving that every polynomial-time `BinaryMachine`
   transducer is computable by a closed `SLL2` proof term.
2. **Soundness (`inSLLComputable_to_bmPolyTimeFn : InSLLComputable F → BMPolyTimeFn F`):**
   Formalizes unchecked leftmost-outermost normalization `sllNextStepRaw`, flat preorder Polish
   token encoding over right-nested `pairWord` lists with polynomial size and index invariants,
   and a `CorePolyTimeFn` bounded evaluator lifted to `BMPolyTimeFn` via `HeytingFPBinaryBridge`.
3. **Exact Substructural Characterization (`lafont_soft_linear_logic_iff_fp`):**
   Combines Completeness and Soundness into `InSLLComputable F ↔ BMPolyTimeFn F`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SoftLinearLogic

open PNP.BinaryMachine
open PNP.ClockedSearch
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice

/-! ## Section 1: Completeness Assembly (`BMPolyTimeFn → InSLLComputable`) -/

private theorem red_refl (t : SLLTerm) : ReducesTo t t := ⟨0, .refl t⟩
private theorem red_single {t t' : SLLTerm} (h : SLLStep t t') : ReducesTo t t' := ⟨1, sllSteps_single h⟩
private theorem red_trans {a b c : SLLTerm} (h₁ : ReducesTo a b) (h₂ : ReducesTo b c) : ReducesTo a c :=
  let ⟨n₁, s₁⟩ := h₁; let ⟨n₂, s₂⟩ := h₂; ⟨n₁ + n₂, sllSteps_trans s₁ s₂⟩
private theorem red_appL {u u' v : SLLTerm} (h : ReducesTo u u') : ReducesTo (.app u v) (.app u' v) :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_appL s⟩
private theorem red_appR {u v v' : SLLTerm} (h : ReducesTo v v') : ReducesTo (.app u v) (.app u v') :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_appR s⟩
private theorem red_lam {u u' : SLLTerm} (h : ReducesTo u u') : ReducesTo (.lam u) (.lam u') :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_lam s⟩
private theorem red_tLam {u u' : SLLTerm} (h : ReducesTo u u') : ReducesTo (.tLam u) (.tLam u') :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_tLam s⟩
private theorem red_tApp {u u' : SLLTerm} (h : ReducesTo u u') : ReducesTo (.tApp u) (.tApp u') :=
  let ⟨n, s⟩ := h; ⟨n, sllSteps_tApp s⟩
private theorem red_rename (ρ : Nat → Nat) {t t' : SLLTerm} (h : ReducesTo t t') :
    ReducesTo (rename ρ t) (rename ρ t') := by
  rcases h with ⟨n, hs⟩; refine ⟨n, ?_⟩
  induction hs with
  | refl _ => exact .refl _
  | step h1 _ ih => exact .step (sllStep_rename.1 h1 ρ) ih

private theorem cl0_subst {t : SLLTerm} (hc : closedAt 0 t = true) (σ : Nat → SLLTerm) : subst σ t = t :=
  (subst_congr_below.1 t 0 σ SLLTerm.var hc fun _ hx => False.elim (Nat.not_lt_zero _ hx)).trans (subst_id_all.1 t)
private theorem cl0_rename {t : SLLTerm} (hc : closedAt 0 t = true) (ρ : Nat → Nat) : rename ρ t = t := by
  rw [rename_eq_subst.1]; exact cl0_subst hc _
private theorem ht_cl0 {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A) : closedAt 0 t = true :=
  (hasType_occCount_and_closed.1 ht).2
private theorem ht_cl_rename {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A) (ρ : Nat → Nat) : rename ρ t = t :=
  cl0_rename (ht_cl0 ht) ρ
private theorem ht_cl_subst {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A) (σ : Nat → SLLTerm) : subst σ t = t :=
  cl0_subst (ht_cl0 ht) σ
private theorem ht_weaken {t : SLLTerm} {A : SLLTy} (ht : HasType [] t A) {Γ : LinCtx} (hn : AllNone Γ) :
    HasType Γ t A := by
  have h := HasType.rename_all.1 ht (.nil (ρ := fun x => x) hn); rwa [rename_id_all.1] at h
private theorem allNone_rep : ∀ n : Nat, AllNone (List.replicate n none)
  | 0 => trivial | n + 1 => allNone_rep n
private theorem split_none_left : ∀ Γ : LinCtx, CtxSplit (List.replicate Γ.length none) Γ Γ
  | [] => .nil | none :: rest => .cons .none (split_none_left rest)
  | some A :: rest => .cons (.right A) (split_none_left rest)
private theorem ht_app {Γ : LinCtx} {f x : SLLTerm} {A B : SLLTy}
    (hf : HasType [] f (.lolli A B)) (hx : HasType Γ x A) : HasType Γ (.app f x) B :=
  .lolliE (split_none_left Γ) (ht_weaken hf (allNone_rep Γ.length)) hx
private theorem ht_app2 {Γ₁ Γ₂ Γ : LinCtx} {f x y : SLLTerm} {A B C : SLLTy}
    (hf : HasType [] f (.lolli A (.lolli B C))) (hsp : CtxSplit Γ₁ Γ₂ Γ)
    (hx : HasType Γ₁ x A) (hy : HasType Γ₂ y B) : HasType Γ (.app (.app f x) y) C :=
  .lolliE hsp (ht_app hf hx) hy
private theorem sym_cl0 (s : BinaryMachine.Symbol) : closedAt 0 (symValSLL s) = true :=
  ht_cl0 (finValSLL_hasType 3 (symToNat s))
private theorem sym_lt3 (s : BinaryMachine.Symbol) : symToNat s < 3 := by
  cases s with | none => decide | some b => cases b <;> decide

private theorem liftRen_zero' (ρ : Nat → Nat) : liftRen 0 ρ = ρ := by
  funext x; simp [liftRen]

private theorem liftRen_add' (a b : Nat) (ρ : Nat → Nat) : liftRen a (liftRen b ρ) = liftRen (a + b) ρ := by
  funext x; simp only [liftRen]
  by_cases h1 : x < a
  · simp [h1, show x < a + b by omega]
  · by_cases h2 : x - a < b
    · simp [h1, h2, show x < a + b by omega]; omega
    · simp only [h1, h2, ↓reduceIte, show ¬ x < a + b by omega, show x - a - b = x - (a + b) by omega]; omega

private theorem rename_add_add (a b : Nat) (t : SLLTerm) :
    rename (· + a) (rename (· + b) t) = rename (· + (b + a)) t := by
  rw [rename_comp_all.1]; apply rename_congr.1; intro z; omega

mutual
private theorem occCount_ren_add_go (k : Nat) : ∀ (t : SLLTerm) (c j : Nat),
    c ≤ j → j < c + k → occCount j (rename (liftRen c (· + k)) t) = 0
  | .var x, c, j, h1, h2 => by
      simp only [rename, occCount, liftRen]
      split
      · next hx => simp [show ¬ j = x by omega]
      · next hx => simp [show ¬ j = c + (x - c + k) by omega]
  | .unitVal, _, _, _, _ => rfl
  | .letUnit u v, c, j, h1, h2 => by
      simp [rename, occCount, occCount_ren_add_go k u c j h1 h2, occCount_ren_add_go k v c j h1 h2]
  | .lam u, c, j, h1, h2 => by
      simp only [rename, occCount, liftRen_add' 1 c]
      exact occCount_ren_add_go k u (1 + c) (j + 1) (by omega) (by omega)
  | .app u v, c, j, h1, h2 => by
      simp [rename, occCount, occCount_ren_add_go k u c j h1 h2, occCount_ren_add_go k v c j h1 h2]
  | .pair u v, c, j, h1, h2 => by
      simp [rename, occCount, occCount_ren_add_go k u c j h1 h2, occCount_ren_add_go k v c j h1 h2]
  | .letPair u v, c, j, h1, h2 => by
      simp only [rename, occCount, occCount_ren_add_go k u c j h1 h2, Nat.zero_add, liftRen_add' 2 c]
      exact occCount_ren_add_go k v (2 + c) (j + 2) (by omega) (by omega)
  | .inl u, c, j, h1, h2 => occCount_ren_add_go k u c j h1 h2
  | .inr u, c, j, h1, h2 => occCount_ren_add_go k u c j h1 h2
  | .caseSum env u v w, c, j, h1, h2 => by
      simp only [rename, occCount, occCount_ren_add_goL k env c j h1 h2, occCount_ren_add_go k u c j h1 h2,
        Nat.zero_add]
  | .tLam u, c, j, h1, h2 => occCount_ren_add_go k u c j h1 h2
  | .tApp u, c, j, h1, h2 => occCount_ren_add_go k u c j h1 h2
  | .promote ts u, c, j, h1, h2 => by
      simp only [rename, occCount, occCount_ren_add_goL k ts c j h1 h2]
  | .letBang r u v, c, j, h1, h2 => by
      simp only [rename, occCount, occCount_ren_add_go k u c j h1 h2, Nat.zero_add, liftRen_add' r c]
      exact occCount_ren_add_go k v (r + c) (j + r) (by omega) (by omega)

private theorem occCount_ren_add_goL (k : Nat) : ∀ (ts : List SLLTerm) (c j : Nat),
    c ≤ j → j < c + k → occCountList j (renameList (liftRen c (· + k)) ts) = 0
  | [], _, _, _, _ => rfl
  | u :: ts, c, j, h1, h2 => by
      simp [renameList, occCountList, occCount_ren_add_go k u c j h1 h2, occCount_ren_add_goL k ts c j h1 h2]
end

private theorem occCount_ren_add_zero (k : Nat) (t : SLLTerm) (i : Nat) (hi : i < k) :
    occCount i (rename (· + k) t) = 0 := by
  have h0 := occCount_ren_add_go k t 0 i (Nat.zero_le i) (by omega)
  rwa [liftRen_zero'] at h0

private theorem liftSubst_add' (a b : Nat) (σ : Nat → SLLTerm) :
    liftSubst a (liftSubst b σ) = liftSubst (a + b) σ := by
  funext x; simp only [liftSubst]
  by_cases h1 : x < a
  · simp [h1, show x < a + b by omega]
  · by_cases h2 : x - a < b
    · simp [h1, h2, show x < a + b by omega, rename]; omega
    · simp only [h1, h2, ↓reduceIte, show ¬ x < a + b by omega, show x - a - b = x - (a + b) by omega,
        rename_add_add]
      congr 1; funext z; omega

private theorem subst_pref_add_zero (k m : Nat) (vs : List SLLTerm) (hm : vs.length = m) (t : SLLTerm) :
    subst (liftSubst k (fun x => if h : x < m then vs[x]'(by omega) else .var (x - m)))
      (rename (· + (k + m)) t) = rename (· + k) t := by
  rw [subst_rename_all.1]; conv_rhs => rw [rename_eq_subst.1]
  apply subst_congr.1; intro z
  simp only [Function.comp_apply, liftSubst, show ¬ z + (k + m) < k by omega, ↓reduceIte,
    show z + (k + m) - k = z + m by omega, show ¬ z + m < m by omega, ↓reduceDIte,
    Nat.add_sub_cancel, rename]

private theorem subst_pref_zero (m : Nat) (vs : List SLLTerm) (hm : vs.length = m) (t : SLLTerm) :
    subst (fun x => if h : x < m then vs[x]'(by omega) else .var (x - m))
      (rename (· + m) t) = t := by
  rw [subst_rename_all.1]
  refine (subst_congr.1 t _ .var fun z => ?_).trans (subst_id_all.1 t)
  simp only [Function.comp_apply, show ¬ z + m < m by omega, ↓reduceDIte, Nat.add_sub_cancel]

private theorem rename_wrapLams (k : Nat) (ρ : Nat → Nat) (b : SLLTerm) :
    rename ρ (wrapLams k b) = wrapLams k (rename (liftRen k ρ) b) := by
  induction k generalizing ρ with
  | zero => simp [wrapLams, liftRen_zero']
  | succ k ih =>
      simp only [wrapLams, rename, ih (liftRen 1 ρ), liftRen_add' k 1]

private theorem tyShift_closed_fin (n : Nat) : ∀ d c, tyShift d c (FinSLL n) = FinSLL n := by
  induction n with
  | zero => intro d c; rfl
  | succ n ih =>
      cases n with
      | zero => intro d c; rfl
      | succ m => intro d c; simp [FinSLL, tyShift, ih d c]

private theorem tySubst_closed_fin (n : Nat) (target : Nat) (S : SLLTy) :
    tySubst target S (FinSLL n) = FinSLL n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ m => simp [FinSLL, tySubst, ih]

private theorem tyShift_iterBang (k d c : Nat) (A : SLLTy) :
    tyShift d c (iterBang k A) = iterBang k (tyShift d c A) := by
  induction k with | zero => rfl | succ k ih => simp [iterBang, tyShift, ih]

private theorem tySubst_iterBang (k target : Nat) (S A : SLLTy) :
    tySubst target S (iterBang k A) = iterBang k (tySubst target S A) := by
  induction k with | zero => rfl | succ k ih => simp [iterBang, tySubst, ih]

private theorem tyShift_configSLL (Q k d c : Nat) :
    tyShift d c (ConfigSLL Q k) = ConfigSLL Q k := by
  simp [ConfigSLL, StepFnTy, SymSLL, tyShift, tyShift_iterBang, tyShift_closed_fin]

private theorem tyShift_natSLL (m d c : Nat) :
    tyShift d c (NatSLL m) = NatSLL m := by
  simp [NatSLL, tyShift, tyShift_iterBang]

private theorem tyShift_wordSLL (d c : Nat) : tyShift d c WordSLL = WordSLL := by
  simp [WordSLL, tyShift]

/-- Decode a symbol index (`0 ↦ none`, `1 ↦ some false`, `_ ↦ some true`). -/
def natToSym : Nat → BinaryMachine.Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem natToSym_symToNat (s : BinaryMachine.Symbol) : natToSym (symToNat s) = s := by
  cases s with | none => rfl | some b => cases b <;> rfl

/-- Helper predicate for a popped stack triple `(fTop, sTop, tailStk)` matching `xs`. -/
abbrev IsPoppedTriple (P : List (Option Bool) → SLLTerm → Prop) (xs : List BinaryMachine.Symbol)
    (tags : List (Option Bool)) (fTop sTop tailStk : SLLTerm) : Prop :=
  match xs with
  | [] => ReducesTo fTop idStep ∧ ReducesTo sTop (symValSLL none) ∧ RepresentsStack P [] tags tailStk
  | s₀ :: rest => P tags fTop ∧ ReducesTo sTop (symValSLL s₀) ∧ RepresentsStack P rest tags tailStk

private theorem repush_representsStack {P : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {xs : List BinaryMachine.Symbol} {tags : List (Option Bool)} {fTop sTop tailStk : SLLTerm}
    (h : IsPoppedTriple P xs tags fTop sTop tailStk) :
    RepresentsStack P xs tags (.app (.app (.app pushCell fTop) sTop) tailStk) := by
  cases xs with
  | nil => exact pushCell_representsStack_noop h.1 h.2.1 h.2.2
  | cons s₀ rest => exact pushCell_representsStack_cons hP h.1 h.2.1 h.2.2

private theorem push_with_freed {P : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {xs ys : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol} {tags : List (Option Bool)}
    {fTop sTop tailStk target : SLLTerm}
    (h : IsPoppedTriple P xs tags fTop sTop tailStk) (htgt : RepresentsStack P ys tags target) :
    RepresentsStack P (match xs with | [] => ys | _ :: _ => s :: ys) tags
      (.app (.app (.app pushCell fTop) (symValSLL s)) target) := by
  cases xs with
  | nil => exact pushCell_representsStack_noop h.1 (red_refl _) htgt
  | cons _ _ => exact pushCell_representsStack_cons hP h.1 (red_refl _) htgt

private theorem push_with_freed_sym {P : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {xs ys : List BinaryMachine.Symbol} {tags : List (Option Bool)}
    {fTop sTop tailStk target : SLLTerm}
    (h : IsPoppedTriple P xs tags fTop sTop tailStk) (htgt : RepresentsStack P ys tags target) :
    RepresentsStack P (match xs with | [] => ys | s₀ :: _ => s₀ :: ys) tags
      (.app (.app (.app pushCell fTop) sTop) target) := by
  cases xs with
  | nil => exact pushCell_representsStack_noop h.1 h.2.1 htgt
  | cons _ _ => exact pushCell_representsStack_cons hP h.1 h.2.1 htgt

private theorem applyConfigAction_spec {P Res : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {Q : Nat} {s : BinaryMachine.Symbol} {act : ConfigAction Q}
    {q : Nat} {L R Out : List BinaryMachine.Symbol} {tags : List (Option Bool)}
    {fL sL tL fR sR tR fO sO tO K : SLLTerm}
    (hL : IsPoppedTriple P L tags fL sL tL)
    (hR : IsPoppedTriple P R tags fR sR tR)
    (hO : IsPoppedTriple P Out tags fO sO tO)
    (hK : ∀ (tL' tR' tO' tH' tQ' : SLLTerm),
      RepresentsStack P (evalConfigAction s act (q, L, s, R, Out)).2.1 tags tL' →
      RepresentsStack P (evalConfigAction s act (q, L, s, R, Out)).2.2.2.1 tags tR' →
      RepresentsStack P (evalConfigAction s act (q, L, s, R, Out)).2.2.2.2 tags tO' →
      ReducesTo tH' (symValSLL (evalConfigAction s act (q, L, s, R, Out)).2.2.1) →
      ReducesTo tQ' (finValSLL Q (evalConfigAction s act (q, L, s, R, Out)).1) →
      TagWrap tags (.app (.app (.app (.app (.app K tL') tR') tO') tH') tQ') Res) :
    TagWrap tags
      (appArgs (applyConfigAction Q s act) [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]) Res := by
  have hocc : ∀ (body : SLLTerm), HasType [] (wrapLams 10 body) (ActionFnTy Q .one .one) →
      ∀ i < 10, occCount i body ≤ 1 := by
    intro body hht i _
    cases hht with | lolliI h1 => cases h1 with | lolliI h2 => cases h2 with | lolliI h3 =>
    cases h3 with | lolliI h4 => cases h4 with | lolliI h5 => cases h5 with | lolliI h6 =>
    cases h6 with | lolliI h7 => cases h7 with | lolliI h8 => cases h8 with | lolliI h9 =>
    cases h9 with | lolliI h10 => exact hasType_occCount_le_one h10 i
  have hht := applyConfigAction_hasType Q s act .one .one
  have hred := appArgs_wrapLams_red [fL, sL, tL, fR, sR, tR, fO, sO, tO, K] _ (hocc _ hht)
  have hpc_cl : closedAt 0 pushCell = true := by
    have ht : HasType [] pushCell (.lolli (StepFnTy .one) (.lolli SymSLL (.lolli (.lolli .one .one) (.lolli .one
      .one)))) :=
      .lolliI (.lolliI (.lolliI (.lolliI (.lolliE
        (.cons (.right .one) (.cons (.right (.lolli .one .one)) (.cons (.left SymSLL) (.cons (.left (StepFnTy .one))
          .nil))))
        (.lolliE (.cons .none (.cons .none (.cons (.right SymSLL) (.cons (.left (StepFnTy .one)) .nil))))
          (.var (.tail (.tail (.tail (.head trivial))))) (.var (.tail (.tail (.head (show AllNone [none] from
            trivial))))))
        (.lolliE (.cons (.right .one) (.cons (.left (.lolli .one .one)) (.cons .none (.cons .none .nil))))
          (.var (.tail (.head (show AllNone [none, none] from trivial))))
          (.var (.head (show AllNone [none, none, none] from trivial))))))))
    exact ht_cl0 ht
  have hd_cl := ht_cl0 (discardFin_hasType 3 .one)
  have hreL := repush_representsStack hP hL
  have hreR := repush_representsStack hP hR
  have hreO := repush_representsStack hP hO
  have hpc_sub := cl0_subst hpc_cl
  have hd_sub := cl0_subst hd_cl
  have hs_sub := cl0_subst (sym_cl0 s)
  have hnone_sub := cl0_subst (sym_cl0 none)
  cases act with
  | write s' q' _ =>
      have hs'_sub := cl0_subst (sym_cl0 s')
      have hq'_sub := ht_cl_subst (finValSLL_hasType Q q')
      refine .step (by simpa [applyConfigAction, substPrefix, subst, hpc_sub, hs'_sub, hq'_sub] using hred) ?_
      exact hK _ _ _ _ _ hreL hreR hreO (red_refl _) (red_refl _)
  | moveLeft q' _ =>
      have hq'_sub := ht_cl_subst (finValSLL_hasType Q q')
      refine .step (by simpa [applyConfigAction, substPrefix, subst, hpc_sub, hs_sub, hq'_sub] using hred) ?_
      have hpR := push_with_freed hP (s := s) hL hreR
      cases L with
      | nil => exact hK _ _ _ _ _ hL.2.2 hpR hreO hL.2.1 (red_refl _)
      | cons l₀ L' => exact hK _ _ _ _ _ hL.2.2 hpR hreO hL.2.1 (red_refl _)
  | moveRight q' _ =>
      have hq'_sub := ht_cl_subst (finValSLL_hasType Q q')
      refine .step (by simpa [applyConfigAction, substPrefix, subst, hpc_sub, hs_sub, hq'_sub] using hred) ?_
      have hpL := push_with_freed hP (s := s) hR hreL
      cases R with
      | nil => exact hK _ _ _ _ _ hpL hR.2.2 hreO hR.2.1 (red_refl _)
      | cons r₀ R' => exact hK _ _ _ _ _ hpL hR.2.2 hreO hR.2.1 (red_refl _)
  | pushInput b q' _ =>
      have hb_sub := cl0_subst (sym_cl0 (some b))
      have hq'_sub := ht_cl_subst (finValSLL_hasType Q q')
      let res := SLLTerm.app (.app (.app (.app (.app K tL)
        (.app (.app (.app pushCell fL) (symValSLL s)) (.app (.app (.app pushCell fR) sR) tR)))
        (.app (.app (.app pushCell fO) sO) tO)) (symValSLL (some b))) (finValSLL Q q')
      have hr1 : ReducesTo (appArgs (applyConfigAction Q s (.pushInput b q' ‹_›)) [fL, sL, tL, fR, sR, tR, fO, sO, tO,
        K])
          (.app (.app (discardFin 3) sL) res) := by
        simpa [res, applyConfigAction, substPrefix, subst, hpc_sub, hd_sub, hs_sub, hb_sub, hq'_sub] using hred
      have hpR := push_with_freed hP (s := s) hL hreR
      cases L with
      | nil =>
          refine .step (red_trans hr1 (red_trans (red_appL (red_appR hL.2.1)) (discardFin_red 3 0 (by decide) res))) ?_
          exact hK _ _ _ _ _ hL.2.2 hpR hreO (red_refl _) (red_refl _)
      | cons l₀ L' =>
          refine .step (red_trans hr1 (red_trans (red_appL (red_appR hL.2.1))
            (discardFin_red 3 (symToNat l₀) (sym_lt3 l₀) res))) ?_
          exact hK _ _ _ _ _ hL.2.2 hpR hreO (red_refl _) (red_refl _)
  | sweep sOut q' _ =>
      have hso_sub := cl0_subst (sym_cl0 sOut)
      have hq'_sub := ht_cl_subst (finValSLL_hasType Q q')
      refine .step (by simpa [applyConfigAction, substPrefix, subst, hpc_sub, hso_sub, hq'_sub] using hred) ?_
      have hpO := push_with_freed hP (s := sOut) hR hreO
      cases R with
      | nil => exact hK _ _ _ _ _ hreL hR.2.2 hpO hR.2.1 (red_refl _)
      | cons r₀ R' => exact hK _ _ _ _ _ hreL hR.2.2 hpO hR.2.1 (red_refl _)
  | clearLeft q' _ =>
      have hq'_sub := ht_cl_subst (finValSLL_hasType Q q')
      let res := SLLTerm.app (.app (.app (.app (.app K tL)
        (.app (.app (.app pushCell fL) (symValSLL none)) (.app (.app (.app pushCell fR) sR) tR)))
        (.app (.app (.app pushCell fO) sO) tO)) (symValSLL s)) (finValSLL Q q')
      have hr1 : ReducesTo (appArgs (applyConfigAction Q s (.clearLeft q' ‹_›)) [fL, sL, tL, fR, sR, tR, fO, sO, tO, K])
          (.app (.app (discardFin 3) sL) res) := by
        simpa [res, applyConfigAction, substPrefix, subst, hpc_sub, hd_sub, hnone_sub, hs_sub, hq'_sub] using hred
      have hpR := push_with_freed hP (s := none) hL hreR
      cases L with
      | nil =>
          refine .step (red_trans hr1 (red_trans (red_appL (red_appR hL.2.1)) (discardFin_red 3 0 (by decide) res))) ?_
          exact hK _ _ _ _ _ hL.2.2 hpR hreO (red_refl _) (red_refl _)
      | cons l₀ L' =>
          refine .step (red_trans hr1 (red_trans (red_appL (red_appR hL.2.1))
            (discardFin_red 3 (symToNat l₀) (sym_lt3 l₀) res))) ?_
          exact hK _ _ _ _ _ hL.2.2 hpR hreO (red_refl _) (red_refl _)
  | revOut q' _ =>
      have hq'_sub := ht_cl_subst (finValSLL_hasType Q q')
      refine .step (by simpa [applyConfigAction, substPrefix, subst, hpc_sub, hs_sub, hq'_sub] using hred) ?_
      have hpL := push_with_freed_sym hP hO hreL
      cases Out with
      | nil => exact hK _ _ _ _ _ hpL hreR hO.2.2 (red_refl _) (red_refl _)
      | cons o₀ Out' => exact hK _ _ _ _ _ hpL hreR hO.2.2 (red_refl _) (red_refl _)

/-- Three-stack unpop combinator unpacking `tL, tR, tO` and invoking `actFn` on all 9 components plus `K`. -/
def unpop3 : SLLTerm :=
  wrapLams 5
    (.app (.app unpopOne (.var 4))
      (wrapLams 3
        (.app (.app unpopOne (.var 6))
          (wrapLams 3
            (.app (.app unpopOne (.var 8))
              (wrapLams 3
                (appArgs (.var 10)
                  [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, .var 9])))))))

/-- `unpop3` is closed of type `(TapeAcc A ⊸ TapeAcc A)^3 ⊸ ActionFnTy Q A B ⊸ ConfigContTy Q A B ⊸ B`. -/
theorem unpop3_hasType (Q : Nat) (A B : SLLTy) :
    HasType [] unpop3
      (.lolli (.lolli (TapeAcc A) (TapeAcc A))
        (.lolli (.lolli (TapeAcc A) (TapeAcc A))
          (.lolli (.lolli (TapeAcc A) (TapeAcc A))
            (.lolli (ActionFnTy Q A B) (.lolli (ConfigContTy Q A B) B))))) := by
  let T := SLLTy.lolli (TapeAcc A) (TapeAcc A)
  let Γ5 : LinCtx := [some (ConfigContTy Q A B), some (ActionFnTy Q A B), some T, some T, some T]
  let Γ8 : LinCtx := [some (.lolli A A), some SymSLL, some (StepFnTy A),
    some (ConfigContTy Q A B), some (ActionFnTy Q A B), some T, some T, none]
  let Γ11 : LinCtx := [some (.lolli A A), some SymSLL, some (StepFnTy A),
    some (.lolli A A), some SymSLL, some (StepFnTy A),
    some (ConfigContTy Q A B), some (ActionFnTy Q A B), some T, none, none]
  let Γ14 : LinCtx := [some (.lolli A A), some SymSLL, some (StepFnTy A),
    some (.lolli A A), some SymSLL, some (StepFnTy A),
    some (.lolli A A), some SymSLL, some (StepFnTy A),
    some (ConfigContTy Q A B), some (ActionFnTy Q A B), none, none, none]
  have h5 : Γ5.length = 5 := rfl; have h8 : Γ8.length = 8 := rfl
  have h11 : Γ11.length = 11 := rfl; have h14 : Γ14.length = 14 := rfl
  refine .lolliI (.lolliI (.lolliI (.lolliI (.lolliI ?_))))
  change HasType Γ5 _ B; rw [← maskCtx_allTrue Γ5]
  refine ht_app2 (unpopOne_hasType A B) (ctxSplit_mask Γ5 (· == 4) (fun i => !(i == 4)) _
    (by rw [h5]; decide) (by rw [h5]; decide)) (hasType_mask_var Γ5 _ 4 T rfl (fun _ _ => rfl)) ?_
  refine .lolliI (.lolliI (.lolliI ?_))
  change HasType Γ8 _ B; rw [← maskCtx_allTrue Γ8]
  refine ht_app2 (unpopOne_hasType A B) (ctxSplit_mask Γ8 (· == 6) (fun i => !(i == 6)) _
    (by rw [h8]; decide) (by rw [h8]; decide)) (hasType_mask_var Γ8 _ 6 T rfl (fun _ _ => rfl)) ?_
  refine .lolliI (.lolliI (.lolliI ?_))
  change HasType Γ11 _ B; rw [← maskCtx_allTrue Γ11]
  refine ht_app2 (unpopOne_hasType A B) (ctxSplit_mask Γ11 (· == 8) (fun i => !(i == 8)) _
    (by rw [h11]; decide) (by rw [h11]; decide)) (hasType_mask_var Γ11 _ 8 T rfl (fun _ _ => rfl)) ?_
  refine .lolliI (.lolliI (.lolliI ?_))
  change HasType Γ14 _ B
  have hv := fun i C (hg : Γ14[i]? = some (some C)) => hasType_mask_var Γ14 (· == i) i C hg (fun _ _ => rfl)
  have hstep : ∀ (m₁ m₂ : Nat → Bool) {u v : SLLTerm} {X Y : SLLTy},
      (∀ i < 14, m₁ i = true → m₂ i = false) →
      HasType (maskCtx Γ14 m₁) u (.lolli X Y) → HasType (maskCtx Γ14 m₂) v X →
      HasType (maskCtx Γ14 (fun i => m₁ i || m₂ i)) (.app u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv => .lolliE (ctxSplit_mask Γ14 m₁ m₂ _ (by rw [h14]; exact hd) (fun _ _ => rfl)) hu hv
  have h1 := hstep _ _ (by decide) (hv 10 _ rfl) (hv 8 _ rfl)
  have h2 := hstep _ _ (by decide) h1 (hv 7 _ rfl)
  have h3 := hstep _ _ (by decide) h2 (hv 6 _ rfl)
  have h4 := hstep _ _ (by decide) h3 (hv 5 _ rfl)
  have h5' := hstep _ _ (by decide) h4 (hv 4 _ rfl)
  have h6 := hstep _ _ (by decide) h5' (hv 3 _ rfl)
  have h7 := hstep _ _ (by decide) h6 (hv 2 _ rfl)
  have h8' := hstep _ _ (by decide) h7 (hv 1 _ rfl)
  have h9 := hstep _ _ (by decide) h8' (hv 0 _ rfl)
  have h10 := hstep _ _ (by decide) h9 (hv 9 _ rfl)
  have heq : maskCtx Γ14 (fun i => ((((((((((i == 10 || i == 8) || i == 7) || i == 6) || i == 5) || i == 4) ||
      i == 3) || i == 2) || i == 1) || i == 0) || i == 9)) = Γ14 := by
    rw [← maskCtx_allTrue Γ14]; rfl
  exact heq ▸ h10

private theorem unpop3_spec {P Res : List (Option Bool) → SLLTerm → Prop} (hP : TagRenInv P)
    {L R Out : List BinaryMachine.Symbol} {tags : List (Option Bool)} {tL tR tO actFn K : SLLTerm}
    (hL : RepresentsStack (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app liftStep f)) L tags tL)
    (hR : RepresentsStack (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app liftStep f)) R tags tR)
    (hO : RepresentsStack (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app liftStep f)) Out tags tO)
    (hact : ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat)
      (fL sL tl fR sR tr fO sO tO' : SLLTerm),
      TagRen tags tags' ρ →
      IsPoppedTriple P L tags' fL sL tl →
      IsPoppedTriple P R tags' fR sR tr →
      IsPoppedTriple P Out tags' fO sO tO' →
      TagWrap tags' (appArgs (rename ρ actFn) [fL, sL, tl, fR, sR, tr, fO, sO, tO', rename ρ K]) Res) :
    TagWrap tags (appArgs unpop3 [tL, tR, tO, actFn, K]) Res := by
  have hu1_cl := ht_cl0 (unpopOne_hasType .one .one)
  have hht := unpop3_hasType 1 .one .one
  cases hht with | lolliI ha1 => cases ha1 with | lolliI ha2 => cases ha2 with | lolliI ha3 =>
  cases ha3 with | lolliI ha4 => cases ha4 with | lolliI ha5 =>
  have h1 := appArgs_wrapLams_red [tL, tR, tO, actFn, K] _ (fun i _ => hasType_occCount_le_one ha5 i)
  have hr1 : ReducesTo (appArgs unpop3 [tL, tR, tO, actFn, K])
      (.app (.app unpopOne tL) (wrapLams 3 (.app (.app unpopOne (rename (· + 3) tR))
        (wrapLams 3 (.app (.app unpopOne (rename (· + 6) tO))
          (wrapLams 3 (appArgs (rename (· + 9) actFn)
            [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 9) K]))))))) := by
    simpa [unpop3, appArgs, wrapLams, substPrefix, subst, liftSubst, rename, cl0_subst hu1_cl, rename_add_add] using h1
  refine .step hr1 (unpopOne_spec hP hL fun tags₁ ρ₁ fL sL tl hρ₁ hpL => ?_)
  have hren_add : ∀ (k : Nat) (ρ : Nat → Nat) (t : SLLTerm),
      rename (liftRen k ρ) (rename (· + k) t) = rename (· + k) (rename ρ t) := by
    intro k ρ t; rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
    simp only [Function.comp_apply, liftRen, show ¬ z + k < k by omega, ↓reduceIte, Nat.add_sub_cancel]; omega
  have h2 := appArgs_wrapLams_red [fL, sL, tl]
    (.app (.app unpopOne (rename (· + 3) (rename ρ₁ tR)))
      (wrapLams 3 (.app (.app unpopOne (rename (· + 6) (rename ρ₁ tO)))
        (wrapLams 3 (appArgs (rename (· + 9) (rename ρ₁ actFn))
          [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 9) (rename ρ₁ K)])))))
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      have h3 : occCount i (rename (· + 3) (rename ρ₁ tR)) = 0 := occCount_ren_add_zero 3 _ i hi
      have h6 : occCount (i + 1 + 1 + 1) (rename (· + 6) (rename ρ₁ tO)) = 0 :=
        occCount_ren_add_zero 6 _ (i + 1 + 1 + 1) (by omega)
      have h9a : occCount (i + 1 + 1 + 1 + 1 + 1 + 1) (rename (· + 9) (rename ρ₁ actFn)) = 0 :=
        occCount_ren_add_zero 9 _ (i + 1 + 1 + 1 + 1 + 1 + 1) (by omega)
      have h9k : occCount (i + 1 + 1 + 1 + 1 + 1 + 1) (rename (· + 9) (rename ρ₁ K)) = 0 :=
        occCount_ren_add_zero 9 _ (i + 1 + 1 + 1 + 1 + 1 + 1) (by omega)
      simp [appArgs, wrapLams, occCount, (hasType_occCount_and_closed.1 (unpopOne_hasType .one .one)).1, ctxSlotWeight,
        h3, h6, h9a, h9k]
      split_ifs <;> omega)
  have hsub_add : ∀ (k : Nat) (σ : Nat → SLLTerm) (vs : List SLLTerm) (t : SLLTerm),
      vs.length = 3 → subst (liftSubst k (fun x => if h : x < vs.length then vs[x]'h else .var (x - vs.length)))
        (rename (· + (k + 3)) t) = rename (· + k) t := by
    intro k _ vs t hlen; rw [subst_rename_all.1]; conv_rhs => rw [rename_eq_subst.1]
    apply subst_congr.1; intro z
    simp only [Function.comp_apply, liftSubst, show ¬ z + (k + 3) < k by omega, ↓reduceIte,
      show z + (k + 3) - k = z + 3 by omega, hlen, show ¬ z + 3 < 3 by omega, ↓reduceDIte,
      Nat.add_sub_cancel, rename]
  have hsub3 : ∀ (vs : List SLLTerm) (t : SLLTerm), vs.length = 3 →
      subst (fun x => if h : x < vs.length then vs[x]'h else .var (x - vs.length)) (rename (· + 3) t) = t := by
    intro vs t hlen; rw [subst_rename_all.1]
    refine (subst_congr.1 t _ .var fun z => ?_).trans (subst_id_all.1 t)
    simp only [Function.comp_apply, hlen, show ¬ z + 3 < 3 by omega, ↓reduceDIte, Nat.add_sub_cancel]
  have hr2 : ReducesTo (.app (.app (.app (rename ρ₁ (wrapLams 3 (.app (.app unpopOne (rename (· + 3) tR))
        (wrapLams 3 (.app (.app unpopOne (rename (· + 6) tO))
          (wrapLams 3 (appArgs (rename (· + 9) actFn)
            [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
              rename (· + 9) K]))))))) fL) sL) tl)
      (.app (.app unpopOne (rename ρ₁ tR))
        (wrapLams 3 (.app (.app unpopOne (rename (· + 3) (rename ρ₁ tO)))
          (wrapLams 3 (appArgs (rename (· + 6) (rename ρ₁ actFn))
            [rename (· + 6) fL, rename (· + 6) sL, rename (· + 6) tl,
             .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 6) (rename ρ₁ K)]))))) := by
    have hren1 : rename ρ₁ (wrapLams 3 (.app (.app unpopOne (rename (· + 3) tR))
        (wrapLams 3 (.app (.app unpopOne (rename (· + 6) tO))
          (wrapLams 3 (appArgs (rename (· + 9) actFn)
            [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 9) K])))))) =
        wrapLams 3 (.app (.app unpopOne (rename (· + 3) (rename ρ₁ tR)))
          (wrapLams 3 (.app (.app unpopOne (rename (· + 6) (rename ρ₁ tO)))
            (wrapLams 3 (appArgs (rename (· + 9) (rename ρ₁ actFn))
              [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
                rename (· + 9) (rename ρ₁ K)]))))) := by
      have h6 : rename (liftRen 3 (liftRen 3 ρ₁)) (rename (· + 6) tO) = rename (· + 6) (rename ρ₁ tO) := by
        rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
        simp only [Function.comp_apply, liftRen, show ¬ z + 6 < 3 by omega, show ¬ z + 6 - 3 < 3 by omega,
          ↓reduceIte, show z + 6 - 3 - 3 = z by omega]; omega
      have h9 : ∀ t : SLLTerm, rename (liftRen 3 (liftRen 3 (liftRen 3 ρ₁))) (rename (· + 9) t) =
          rename (· + 9) (rename ρ₁ t) := fun t => by
        rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
        simp only [Function.comp_apply, liftRen, show ¬ z + 9 < 3 by omega, show ¬ z + 9 - 3 < 3 by omega,
          show ¬ z + 9 - 3 - 3 < 3 by omega, ↓reduceIte, show z + 9 - 3 - 3 - 3 = z by omega]; omega
      simp [rename_wrapLams, appArgs, rename, cl0_rename hu1_cl, hren_add 3, h6, h9, liftRen]
    rw [hren1]
    have hs3 := subst_pref_zero 3 [tl, sL, fL] rfl
    have hs33 := subst_pref_add_zero 3 3 [tl, sL, fL] rfl
    have hs63 := subst_pref_add_zero 6 3 [tl, sL, fL] rfl
    simpa [appArgs, wrapLams, substPrefix, subst, liftSubst_add', liftSubst, rename, cl0_subst hu1_cl,
      hs3, hs33, hs63, rename_add_add] using h2
  refine .step hr2 (unpopOne_spec hP (representsStack_rename hρ₁ hR) fun tags₂ ρ₂ fR sR tr hρ₂ hpR => ?_)
  have hρ12 : TagRen tags tags₂ (ρ₂ ∘ ρ₁) := fun i => (hρ₂ (ρ₁ i)).trans (hρ₁ i)
  have h3 := appArgs_wrapLams_red [fR, sR, tr]
    (.app (.app unpopOne (rename (· + 3) (rename (ρ₂ ∘ ρ₁) tO)))
      (wrapLams 3 (appArgs (rename (· + 6) (rename (ρ₂ ∘ ρ₁) actFn))
        [rename (· + 6) (rename ρ₂ fL), rename (· + 6) (rename ρ₂ sL), rename (· + 6) (rename ρ₂ tl),
         .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 6) (rename (ρ₂ ∘ ρ₁) K)])))
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      have ho3 := occCount_ren_add_zero 3 (rename (ρ₂ ∘ ρ₁) tO) i hi
      have ho6 : ∀ t : SLLTerm, occCount (i + 1 + 1 + 1) (rename (· + 6) t) = 0 :=
        fun t => occCount_ren_add_zero 6 t (i + 1 + 1 + 1) (by omega)
      simp [appArgs, wrapLams, occCount, (hasType_occCount_and_closed.1 (unpopOne_hasType .one .one)).1, ctxSlotWeight,
        ho3, ho6]
      split_ifs <;> omega)
  have hr3 : ReducesTo (.app (.app (.app (rename ρ₂ (wrapLams 3 (.app (.app unpopOne (rename (· + 3) (rename ρ₁ tO)))
        (wrapLams 3 (appArgs (rename (· + 6) (rename ρ₁ actFn))
          [rename (· + 6) fL, rename (· + 6) sL, rename (· + 6) tl,
           .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 6) (rename ρ₁ K)]))))) fR) sR) tr)
      (.app (.app unpopOne (rename (ρ₂ ∘ ρ₁) tO))
        (wrapLams 3 (appArgs (rename (· + 3) (rename (ρ₂ ∘ ρ₁) actFn))
          [rename (· + 3) (rename ρ₂ fL), rename (· + 3) (rename ρ₂ sL), rename (· + 3) (rename ρ₂ tl),
           rename (· + 3) fR, rename (· + 3) sR, rename (· + 3) tr,
           .var 2, .var 1, .var 0, rename (· + 3) (rename (ρ₂ ∘ ρ₁) K)]))) := by
    have h6 : ∀ t : SLLTerm, rename (liftRen 3 (liftRen 3 ρ₂)) (rename (· + 6) t) =
        rename (· + 6) (rename ρ₂ t) := fun t => by
      rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
      simp only [Function.comp_apply, liftRen, show ¬ z + 6 < 3 by omega, show ¬ z + 6 - 3 < 3 by omega,
        ↓reduceIte, show z + 6 - 3 - 3 = z by omega]; omega
    have hren2 : rename ρ₂ (wrapLams 3 (.app (.app unpopOne (rename (· + 3) (rename ρ₁ tO)))
        (wrapLams 3 (appArgs (rename (· + 6) (rename ρ₁ actFn))
          [rename (· + 6) fL, rename (· + 6) sL, rename (· + 6) tl,
           .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 6) (rename ρ₁ K)])))) =
        wrapLams 3 (.app (.app unpopOne (rename (· + 3) (rename (ρ₂ ∘ ρ₁) tO)))
          (wrapLams 3 (appArgs (rename (· + 6) (rename (ρ₂ ∘ ρ₁) actFn))
            [rename (· + 6) (rename ρ₂ fL), rename (· + 6) (rename ρ₂ sL), rename (· + 6) (rename ρ₂ tl),
             .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 6) (rename (ρ₂ ∘ ρ₁) K)]))) := by
      simp only [rename_wrapLams, appArgs, rename, cl0_rename hu1_cl, hren_add 3, h6, liftRen]
      simp [rename_comp_all.1]
    rw [hren2]
    have hs3 := subst_pref_zero 3 [tr, sR, fR] rfl
    have hs33 := subst_pref_add_zero 3 3 [tr, sR, fR] rfl
    simpa [appArgs, wrapLams, substPrefix, subst, liftSubst_add', liftSubst, rename, cl0_subst hu1_cl,
      hs3, hs33, rename_add_add] using h3
  refine .step hr3 (unpopOne_spec hP (representsStack_rename hρ12 hO) fun tags₃ ρ₃ fO sO tO' hρ₃ hpO => ?_)
  have hρ123 : TagRen tags tags₃ (ρ₃ ∘ ρ₂ ∘ ρ₁) := fun i => (hρ₃ _).trans (hρ12 i)
  have h4 := appArgs_wrapLams_red [fO, sO, tO']
    (appArgs (rename (· + 3) (rename (ρ₃ ∘ ρ₂ ∘ ρ₁) actFn))
      [rename (· + 3) (rename (ρ₃ ∘ ρ₂) fL), rename (· + 3) (rename (ρ₃ ∘ ρ₂) sL), rename (· + 3) (rename (ρ₃ ∘ ρ₂) tl),
       rename (· + 3) (rename ρ₃ fR), rename (· + 3) (rename ρ₃ sR), rename (· + 3) (rename ρ₃ tr),
       .var 2, .var 1, .var 0, rename (· + 3) (rename (ρ₃ ∘ ρ₂ ∘ ρ₁) K)])
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      simp [appArgs, occCount, occCount_ren_add_zero 3 _ i hi]
      split_ifs <;> omega)
  have hr4 : ReducesTo (.app (.app (.app (rename ρ₃ (wrapLams 3 (appArgs (rename (· + 3) (rename (ρ₂ ∘ ρ₁) actFn))
        [rename (· + 3) (rename ρ₂ fL), rename (· + 3) (rename ρ₂ sL), rename (· + 3) (rename ρ₂ tl),
         rename (· + 3) fR, rename (· + 3) sR, rename (· + 3) tr,
         .var 2, .var 1, .var 0, rename (· + 3) (rename (ρ₂ ∘ ρ₁) K)]))) fO) sO) tO')
      (appArgs (rename (ρ₃ ∘ ρ₂ ∘ ρ₁) actFn)
        [rename (ρ₃ ∘ ρ₂) fL, rename (ρ₃ ∘ ρ₂) sL, rename (ρ₃ ∘ ρ₂) tl,
         rename ρ₃ fR, rename ρ₃ sR, rename ρ₃ tr, fO, sO, tO', rename (ρ₃ ∘ ρ₂ ∘ ρ₁) K]) := by
    have hren3 : rename ρ₃ (wrapLams 3 (appArgs (rename (· + 3) (rename (ρ₂ ∘ ρ₁) actFn))
        [rename (· + 3) (rename ρ₂ fL), rename (· + 3) (rename ρ₂ sL), rename (· + 3) (rename ρ₂ tl),
         rename (· + 3) fR, rename (· + 3) sR, rename (· + 3) tr,
         .var 2, .var 1, .var 0, rename (· + 3) (rename (ρ₂ ∘ ρ₁) K)])) =
        wrapLams 3 (appArgs (rename (· + 3) (rename (ρ₃ ∘ ρ₂ ∘ ρ₁) actFn))
          [rename (· + 3) (rename (ρ₃ ∘ ρ₂) fL), rename (· + 3) (rename (ρ₃ ∘ ρ₂) sL),
            rename (· + 3) (rename (ρ₃ ∘ ρ₂) tl),
           rename (· + 3) (rename ρ₃ fR), rename (· + 3) (rename ρ₃ sR), rename (· + 3) (rename ρ₃ tr),
           .var 2, .var 1, .var 0, rename (· + 3) (rename (ρ₃ ∘ ρ₂ ∘ ρ₁) K)]) := by
      simp only [rename_wrapLams, appArgs, rename, hren_add 3, liftRen]
      simp [rename_comp_all.1]
    rw [hren3]
    have hs3 := subst_pref_zero 3 [tO', sO, fO] rfl
    simpa [appArgs, substPrefix, subst, hs3] using h4
  have hid_ren : ∀ ρ : Nat → Nat, rename ρ idStep = idStep := fun ρ => by
    simp [idStep, rename, ht_cl_rename (discardFin_hasType 3 .one), liftRen]
  have hpL' : IsPoppedTriple P L tags₃ (rename (ρ₃ ∘ ρ₂) fL) (rename (ρ₃ ∘ ρ₂) sL) (rename (ρ₃ ∘ ρ₂) tl) := by
    have hρ23 : TagRen tags₁ tags₃ (ρ₃ ∘ ρ₂) := fun i => (hρ₃ _).trans (hρ₂ i)
    cases L with
    | nil =>
        refine ⟨?_, ?_, representsStack_rename hρ23 hpL.2.2⟩
        · simpa [hid_ren] using red_rename (ρ₃ ∘ ρ₂) hpL.1
        · simpa [cl0_rename (sym_cl0 none)] using red_rename (ρ₃ ∘ ρ₂) hpL.2.1
    | cons l₀ _ =>
        refine ⟨hP _ _ _ _ hρ23 hpL.1, ?_, representsStack_rename hρ23 hpL.2.2⟩
        simpa [cl0_rename (sym_cl0 l₀)] using red_rename (ρ₃ ∘ ρ₂) hpL.2.1
  have hpR' : IsPoppedTriple P R tags₃ (rename ρ₃ fR) (rename ρ₃ sR) (rename ρ₃ tr) := by
    cases R with
    | nil =>
        refine ⟨?_, ?_, representsStack_rename hρ₃ hpR.2.2⟩
        · simpa [hid_ren] using red_rename ρ₃ hpR.1
        · simpa [cl0_rename (sym_cl0 none)] using red_rename ρ₃ hpR.2.1
    | cons r₀ _ =>
        refine ⟨hP _ _ _ _ hρ₃ hpR.1, ?_, representsStack_rename hρ₃ hpR.2.2⟩
        simpa [cl0_rename (sym_cl0 r₀)] using red_rename ρ₃ hpR.2.1
  have hpO' : IsPoppedTriple P Out tags₃ fO sO tO' := by cases Out <;> exact hpO
  exact .step hr4 (hact tags₃ (ρ₃ ∘ ρ₂ ∘ ρ₁) _ _ _ _ _ _ fO sO tO' hρ123 hpL' hpR' hpO')

/-- Dispatch a finite state `q : FinSLL Q` and symbol `s : SymSLL` to `applyConfigAction Q s (trans q s)`. -/
def dispatchTrans (Q : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : SLLTerm :=
  finCaseClosed Q (fun q => finCaseClosed 3 (fun sIdx => applyConfigAction Q (natToSym sIdx) (trans q (natToSym sIdx))))

/-- `dispatchTrans Q trans` has type `FinSLL Q ⊸ SymSLL ⊸ ActionFnTy Q A B`. -/
theorem dispatchTrans_hasType (Q : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) (A B : SLLTy) :
    HasType [] (dispatchTrans Q trans) (.lolli (FinSLL Q) (.lolli SymSLL (ActionFnTy Q A B))) :=
  finCaseClosed_hasType Q (.lolli SymSLL (ActionFnTy Q A B)) _ fun q _ =>
    finCaseClosed_hasType 3 (ActionFnTy Q A B) _ fun sIdx _ =>
      applyConfigAction_hasType Q (natToSym sIdx) (trans q (natToSym sIdx)) A B

/-- Universal cell-conserving `ConfigSLL Q k` transformer induced by `trans`. -/
def configTrans (Q k : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : SLLTerm :=
  .lam (.tLam (.tLam (.lam (.lam
    (.app (.app (.tApp (.tApp (.var 2))) (.app (mapBang k liftStep) (.var 1)))
      (wrapLams 5 (appArgs unpop3
        [.var 4, .var 3, .var 2, .app (.app (dispatchTrans Q trans) (.var 0)) (.var 1), .var 5])))))))

/-- `configTrans Q k trans` has type `ConfigSLL Q k ⊸ ConfigSLL Q k`. -/
theorem configTrans_hasType (Q k : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasType [] (configTrans Q k trans) (.lolli (ConfigSLL Q k) (ConfigSLL Q k)) := by
  refine .lolliI (.forallI (.forallI (.lolliI (.lolliI ?_))))
  have hctx : ctxTyShift0 (ctxTyShift0 [some (ConfigSLL Q k)]) = [some (ConfigSLL Q k)] := by
    simp [ctxTyShift0, tyShift_configSLL]
  rw [hctx]
  let A := SLLTy.tvar 1; let B := SLLTy.tvar 0
  have hcfg : HasType [none, none, some (ConfigSLL Q k)] (.tApp (.tApp (.var 2)))
      (.lolli (iterBang k (StepFnTy (TapeAcc A))) (.lolli (ConfigContTy Q (TapeAcc A) B) B)) := by
    have h1 := HasType.forallE (TapeAcc (.tvar 1))
      (HasType.var (Γ := [none, none, some (ConfigSLL Q k)]) (.tail (.tail (.head trivial))))
    have h2 := HasType.forallE (.tvar 0) h1
    simpa [ConfigSLL, StepFnTy, TapeAcc, ConfigContTy, SymSLL, A, B, tySubst, tyShift,
      tySubst_iterBang, tySubst_closed_fin, tyShift_closed_fin] using h2
  refine .lolliE (.cons (.right (ConfigContTy Q A B)) (.cons (.left (iterBang k (StepFnTy A))) (.cons (.left (ConfigSLL
    Q k)) .nil)))
    (.lolliE (.cons .none (.cons (.right (iterBang k (StepFnTy A))) (.cons (.left (ConfigSLL Q k)) .nil)))
      hcfg (ht_app (mapBang_hasType (liftStep_hasType A) k) (.var (.tail (.head (show AllNone [none] from trivial))))))
        ?_
  refine .lolliI (.lolliI (.lolliI (.lolliI (.lolliI ?_))))
  let T := SLLTy.lolli (TapeAcc A) (TapeAcc A)
  let Γ6 : LinCtx := [some (FinSLL Q), some SymSLL, some T, some T, some T, some (ConfigContTy Q A B), none, none]
  have h6 : Γ6.length = 8 := rfl
  change HasType Γ6 _ B
  have hdis := ht_app2 (dispatchTrans_hasType Q trans A B)
    (ctxSplit_mask Γ6 (· == 0) (· == 1) (fun i => i == 0 || i == 1) (by rw [h6]; decide) (by rw [h6]; decide))
    (hasType_mask_var Γ6 _ 0 _ rfl (fun _ _ => rfl)) (hasType_mask_var Γ6 _ 1 _ rfl (fun _ _ => rfl))
  have hstep : ∀ (m₁ m₂ : Nat → Bool) {u v : SLLTerm} {X Y : SLLTy},
      (∀ i < 8, m₁ i = true → m₂ i = false) →
      HasType (maskCtx Γ6 m₁) u (.lolli X Y) → HasType (maskCtx Γ6 m₂) v X →
      HasType (maskCtx Γ6 (fun i => m₁ i || m₂ i)) (.app u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv => .lolliE (ctxSplit_mask Γ6 m₁ m₂ _ (by rw [h6]; exact hd) (fun _ _ => rfl)) hu hv
  have ha1 := ht_app (unpop3_hasType Q A B) (hasType_mask_var Γ6 (· == 4) 4 T rfl (fun _ _ => rfl))
  have ha2 := hstep _ _ (by decide) ha1 (hasType_mask_var Γ6 (· == 3) 3 T rfl (fun _ _ => rfl))
  have ha3 := hstep _ _ (by decide) ha2 (hasType_mask_var Γ6 (· == 2) 2 T rfl (fun _ _ => rfl))
  have ha4 := hstep _ _ (by decide) ha3 hdis
  have ha5 := hstep _ _ (by decide) ha4 (hasType_mask_var Γ6 (· == 5) 5 (ConfigContTy Q A B) rfl (fun _ _ => rfl))
  have heq : maskCtx Γ6 (fun i => ((((i == 4 || i == 3) || i == 2) || (i == 0 || i == 1)) || i == 5)) = Γ6 := by
    rw [← maskCtx_allTrue Γ6]; rfl
  exact heq ▸ ha5

/-- Exact semantic preservation of `configTrans Q k trans` on `RepresentsConfig`. -/
theorem configTrans_represents {Q k : Nat} (trans : Nat → BinaryMachine.Symbol → ConfigAction Q)
    {st : ConfigState} {cfg : SLLTerm} (hq : st.1 < max 1 Q)
    (hcfg : RepresentsConfig Q k st cfg) :
    RepresentsConfig Q k (evalConfigAction st.2.2.1 (trans st.1 st.2.2.1) st)
      (.app (configTrans Q k trans) cfg) := by
  intro P Res tags g K hP hR hg hK
  have hm_cl := ht_cl0 (mapBang_hasType (liftStep_hasType .one) k)
  have hu3_cl := ht_cl0 (unpop3_hasType Q .one .one)
  have hdt_cl := ht_cl0 (dispatchTrans_hasType Q trans .one .one)
  have hht := configTrans_hasType Q k trans
  cases hht with | lolliI ht1 => cases ht1 with | forallI ht2 => cases ht2 with | forallI ht3 =>
  cases ht3 with | lolliI ht4 => cases ht4 with | lolliI ht5 =>
  have hred1 : ReducesTo (.app (configTrans Q k trans) cfg)
      (.tLam (.tLam (.lam (.lam (.app (.app (.tApp (.tApp (rename (· + 2) cfg))) (.app (mapBang k liftStep) (.var 1)))
        (wrapLams 5 (appArgs unpop3 [.var 4, .var 3, .var 2, .app (.app (dispatchTrans Q trans) (.var 0)) (.var 1),
          .var 5]))))))) := by
    have h1 := appArgs_wrapLams_red [cfg] _ (fun i hi => by
      simp at hi; subst hi
      exact hasType_occCount_le_one (.forallI (.forallI (.lolliI (.lolliI ht5)))) 0)
    have hr11 : rename (· + 1) (rename (· + 1) cfg) = rename (· + 2) cfg := by rw [rename_comp_all.1]
    simpa [configTrans, appArgs, wrapLams, substPrefix, subst, liftSubst, rename,
      cl0_subst hm_cl, cl0_subst hu3_cl, cl0_subst hdt_cl, hr11] using h1
  have hred2 : ReducesTo (.app (.app (.tApp (.tApp (.app (configTrans Q k trans) cfg))) g) K)
      (.app (.app (.tApp (.tApp cfg)) (.app (mapBang k liftStep) g))
        (wrapLams 5 (appArgs unpop3 [.var 4, .var 3, .var 2,
          .app (.app (dispatchTrans Q trans) (.var 0)) (.var 1), rename (· + 5) K]))) := by
    refine red_trans (red_appL (red_appL (red_tApp (red_tApp hred1)))) ?_
    refine red_trans (red_appL (red_appL (red_tApp (red_single .betaTy)))) ?_
    refine red_trans (red_appL (red_appL (red_single .betaTy))) ?_
    have h2 := appArgs_wrapLams_red [g, K]
      (.app (.app (.tApp (.tApp (rename (· + 2) cfg))) (.app (mapBang k liftStep) (.var 1)))
        (wrapLams 5 (appArgs unpop3 [.var 4, .var 3, .var 2,
          .app (.app (dispatchTrans Q trans) (.var 0)) (.var 1), .var 5])))
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        have hocc_cfg : occCount i (rename (· + 2) cfg) = 0 := occCount_ren_add_zero 2 cfg i hi
        simp [wrapLams, appArgs, occCount, hocc_cfg,
          (hasType_occCount_and_closed.1 (mapBang_hasType (liftStep_hasType .one) k)).1,
          (hasType_occCount_and_closed.1 (unpop3_hasType Q .one .one)).1,
          (hasType_occCount_and_closed.1 (dispatchTrans_hasType Q trans .one .one)).1, ctxSlotWeight]
        cases i with | zero => decide | succ j => cases j with | zero => decide | succ _ => omega)
    have hsub2 : subst (fun x => if h : x ≤ 1 then [K, g][x]'(by simp; omega) else .var (x - 2))
        (rename (· + 2) cfg) = cfg := by
      rw [subst_rename_all.1]
      refine (subst_congr.1 cfg _ .var fun z => ?_).trans (subst_id_all.1 cfg)
      simp [show ¬ z + 2 ≤ 1 by omega]
    have hsub_wrap : ∀ (σ : Nat → SLLTerm) (b : SLLTerm),
        subst σ (wrapLams 5 b) = wrapLams 5 (subst (liftSubst 5 σ) b) := fun σ b => by
      have hl_add : ∀ k₁ k₂ σ', liftSubst k₁ (liftSubst k₂ σ') = liftSubst (k₁ + k₂) σ' := by
        intro k₁ k₂ σ'; funext x; simp only [liftSubst]
        by_cases hx1 : x < k₁
        · simp [hx1, show x < k₁ + k₂ by omega]
        · by_cases hx2 : x - k₁ < k₂
          · simp [hx1, hx2, show x < k₁ + k₂ by omega, rename]; omega
          · simp only [hx1, hx2, ↓reduceIte, show ¬ x < k₁ + k₂ by omega, show x - k₁ - k₂ = x - (k₁ + k₂) by omega,
              rename_comp_all.1]
            congr 1; funext z; omega
      simp [wrapLams, subst, hl_add]
    have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
    simpa [appArgs, hw2, substPrefix, subst, hsub_wrap, liftSubst, rename, hsub2,
      cl0_subst hm_cl, cl0_subst hu3_cl, cl0_subst hdt_cl, rename_add_add] using h2
  refine .step hred2 ?_
  let Plift : List (Option Bool) → SLLTerm → Prop := fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app liftStep f)
  have hPlift : TagRenInv Plift := fun tg tg' ρ t hρ ⟨f, hf, hr⟩ =>
    ⟨rename ρ f, hP tg tg' ρ f hρ hf, by simpa [rename, ht_cl_rename (liftStep_hasType .one)] using red_rename ρ hr⟩
  have hg' : EvalBangTR k Plift tags (.app (mapBang k liftStep) g) :=
    evalBangTR_mapBang (liftStep_hasType .one) (fun _ _ _ hr ⟨f, hf, hr2⟩ => ⟨f, hf, red_trans hr hr2⟩)
      (fun _ v hv => ⟨v, hv, red_refl _⟩) k tags g hg
  refine hcfg Plift Res tags (.app (mapBang k liftStep) g) _ hPlift hR hg' ?_
  intro tags' ρ tL tR tO tH tQ hρ htL htR htO htH htQ
  have hrenK : rename (liftRen 5 ρ) (rename (· + 5) K) = rename (· + 5) (rename ρ K) := by
    rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
    simp only [Function.comp_apply, liftRen, show ¬ z + 5 < 5 by omega, ↓reduceIte, Nat.add_sub_cancel]; omega
  have hren_wrap : rename ρ (wrapLams 5 (appArgs unpop3 [.var 4, .var 3, .var 2,
      .app (.app (dispatchTrans Q trans) (.var 0)) (.var 1), rename (· + 5) K])) =
      wrapLams 5 (appArgs unpop3 [.var 4, .var 3, .var 2,
        .app (.app (dispatchTrans Q trans) (.var 0)) (.var 1), rename (· + 5) (rename ρ K)]) := by
    simp [rename_wrapLams, appArgs, rename, cl0_rename hu3_cl, cl0_rename hdt_cl, hrenK, liftRen]
  rw [hren_wrap]
  have hred3 := appArgs_wrapLams_red [tL, tR, tO, tH, tQ]
    (appArgs unpop3 [.var 4, .var 3, .var 2, .app (.app (dispatchTrans Q trans) (.var 0)) (.var 1),
      rename (· + 5) (rename ρ K)])
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      simp [appArgs, occCount, (hasType_occCount_and_closed.1 (unpop3_hasType Q .one .one)).1,
        (hasType_occCount_and_closed.1 (dispatchTrans_hasType Q trans .one .one)).1,
        ctxSlotWeight, occCount_ren_add_zero 5 _ i hi]
      split_ifs <;> omega)
  have hsub5 := subst_pref_zero 5 [tQ, tH, tO, tR, tL] rfl (rename ρ K)
  have hr3 : ReducesTo (.app (.app (.app (.app (.app (wrapLams 5 (appArgs unpop3
      [.var 4, .var 3, .var 2, .app (.app (dispatchTrans Q trans) (.var 0)) (.var 1),
       rename (· + 5) (rename ρ K)])) tL) tR) tO) tH) tQ)
      (appArgs unpop3 [tL, tR, tO, .app (.app (dispatchTrans Q trans) tQ) tH, rename ρ K]) := by
    simpa [appArgs, substPrefix, subst, cl0_subst hu3_cl, cl0_subst hdt_cl, hsub5] using hred3
  refine .step hr3 (unpop3_spec hP htL htR htO fun tags'' ρ' fL sL tl fR sR tr fO sO tO' hρ' hpL hpR hpO => ?_)
  have hρ_all : TagRen tags tags'' (ρ' ∘ ρ) := fun i => (hρ' (ρ i)).trans (hρ i)
  have hdt_red : ReducesTo (rename ρ' (.app (.app (dispatchTrans Q trans) tQ) tH))
      (applyConfigAction Q st.2.2.1 (trans st.1 st.2.2.1)) := by
    simp only [rename, cl0_rename hdt_cl]
    have htQ' : ReducesTo (rename ρ' tQ) (finValSLL Q st.1) := by
      simpa [ht_cl_rename (finValSLL_hasType Q st.1)] using red_rename ρ' htQ
    have htH' : ReducesTo (rename ρ' tH) (symValSLL st.2.2.1) := by
      simpa [cl0_rename (sym_cl0 st.2.2.1)] using red_rename ρ' htH
    have hr_q := finCaseClosed_red Q st.1 (.lolli SymSLL (ActionFnTy Q .one .one))
      (fun q => finCaseClosed 3 (fun sIdx => applyConfigAction Q (natToSym sIdx) (trans q (natToSym sIdx))))
      hq fun q _ => finCaseClosed_hasType 3 (ActionFnTy Q .one .one) _ fun sIdx _ =>
        applyConfigAction_hasType Q (natToSym sIdx) (trans q (natToSym sIdx)) .one .one
    have hr_s := finCaseClosed_red 3 (symToNat st.2.2.1) (ActionFnTy Q .one .one)
      (fun sIdx => applyConfigAction Q (natToSym sIdx) (trans st.1 (natToSym sIdx)))
      (sym_lt3 st.2.2.1) fun sIdx _ => applyConfigAction_hasType Q (natToSym sIdx) (trans st.1 (natToSym sIdx)) .one
        .one
    rw [natToSym_symToNat] at hr_s
    exact red_trans (red_appL (red_trans (red_appR htQ') hr_q)) (red_trans (red_appR htH') hr_s)
  have happ_red : ReducesTo (appArgs (rename ρ' (.app (.app (dispatchTrans Q trans) tQ) tH))
      [fL, sL, tl, fR, sR, tr, fO, sO, tO', rename ρ' (rename ρ K)])
      (appArgs (applyConfigAction Q st.2.2.1 (trans st.1 st.2.2.1))
        [fL, sL, tl, fR, sR, tr, fO, sO, tO', rename (ρ' ∘ ρ) K]) := by
    have hr_fn : ∀ (a b : SLLTerm) (xs : List SLLTerm), ReducesTo a b → ReducesTo (appArgs a xs) (appArgs b xs) := by
      intro a b xs hab; induction xs generalizing a b with
      | nil => exact hab | cons x xs ih => exact ih (.app a x) (.app b x) (red_appL hab)
    have hrenK' : rename ρ' (rename ρ K) = rename (ρ' ∘ ρ) K := rename_comp_all.1 K ρ ρ'
    rw [hrenK']
    exact hr_fn _ _ _ hdt_red
  refine .step happ_red (applyConfigAction_spec hP (q := st.1) hpL hpR hpO ?_)
  intro tL' tR' tO' tH' tQ' htL' htR' htO' htH' htQ'
  exact hK tags'' (ρ' ∘ ρ) tL' tR' tO' tH' tQ' hρ_all htL' htR' htO' htH' htQ'

/-! ### 1.2 Padded Initializer, CPS Config Iterators, and Output Extractor -/

private theorem tagRen_lift (r : Nat) (tag : Option Bool) {tags tags' : List (Option Bool)} {ρ : Nat → Nat}
    (hρ : TagRen tags tags' ρ) :
    TagRen (List.replicate r tag ++ tags) (List.replicate r tag ++ tags') (liftRen r ρ) := by
  intro i
  simp only [liftRen]
  by_cases hi : i < r
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp; omega),
      List.length_replicate, Nat.add_sub_cancel_left]
    exact hρ (i - r)

private theorem subst1_rename_succ (c t : SLLTerm) :
    subst1 c (rename (· + 1) t) = t := by
  rw [subst1, subst_rename_all.1]
  exact (subst_congr.1 t _ .var fun _ => rfl).trans (subst_id_all.1 t)

private theorem tw_rename {Q : List (Option Bool) → SLLTerm → Prop} (hQ : TagRenInv Q)
    {tags tags' : List (Option Bool)} {ρ : Nat → Nat} {t : SLLTerm}
    (hρ : TagRen tags tags' ρ) (h : TagWrap tags t Q) :
    TagWrap tags' (rename ρ t) Q := by
  induction h generalizing tags' ρ with
  | base hq => exact .base (hQ _ _ _ _ hρ hq)
  | step hr _ ih => exact .step (red_rename ρ hr) (ih hQ hρ)
  | @letBangVar tg r i u _ _ ih =>
      simp only [rename]
      have htag : (tags'[ρ i]?).join = (tg[i]?).join := hρ i
      exact .letBangVar (htag ▸ ih hQ (tagRen_lift r _ hρ))

private theorem tw_bind_appL {Q R : List (Option Bool) → SLLTerm → Prop}
    {tags : List (Option Bool)} {u v : SLLTerm} (hu : TagWrap tags u Q)
    (hk : ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (u' : SLLTerm),
      TagRen tags tags' ρ → Q tags' u' → TagWrap tags' (.app u' (rename ρ v)) R) :
    TagWrap tags (.app u v) R := by
  suffices hgen : ∀ (tags₀ : List (Option Bool)) (u₀ : SLLTerm), TagWrap tags₀ u₀ Q →
      ∀ (v₀ : SLLTerm),
        (∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (u' : SLLTerm),
          TagRen tags₀ tags' ρ → Q tags' u' → TagWrap tags' (.app u' (rename ρ v₀)) R) →
        TagWrap tags₀ (.app u₀ v₀) R from hgen tags u hu v hk
  clear hu hk
  intro tags₀ u₀ hu₀
  induction hu₀ with
  | base hq =>
      intro v₀ hk
      have h1 := hk _ (fun x => x) _ (fun _ => rfl) hq
      rwa [rename_id_all.1] at h1
  | step hr _ ih =>
      intro v₀ hk
      exact .step (red_appL hr) (ih v₀ hk)
  | @letBangVar tg r i body _ _ ih =>
      intro v₀ hk
      have hcomm : SLLStep (.app (.letBang r (.var i) body) v₀)
          (.letBang r (.var i) (.app body (rename (· + r) v₀))) := .commBangApp
      refine .step (red_single hcomm) (.letBangVar (ih (rename (· + r) v₀) ?_))
      intro tags' ρ u' hρ hq
      have hρ' : TagRen tg tags' (ρ ∘ (· + r)) := fun j => by
        have hj := hρ (j + r)
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_right] at hj
        exact hj
      have hren : rename ρ (rename (· + r) v₀) = rename (ρ ∘ (· + r)) v₀ := rename_comp_all.1 v₀ _ ρ
      rw [hren]
      exact hk tags' (ρ ∘ (· + r)) u' hρ' hq

/-- Right-padded initial configuration builder:
`initRightPaddedConfig Q c d : !^{3 * d + 2} WordSLL ⊸ ConfigSLL Q (2 * d + 2)` builds the
blank configuration `(0, [], none, List.replicate (c * (|w| + 1) ^ d) none, [])` without unboxing
the step-function argument `g`. -/
def initRightPaddedConfig (Q c d : Nat) : SLLTerm :=
  .lam (.tLam (.tLam (.lam (.lam
    (appArgs (.var 0)
      [idSLL,
       .app (.tApp (.app (polyClockSLL c d) (.var 2))) (.app (mapBang (2 * d + 2) appNone) (.var 1)),
       idSLL, symValSLL none, finValSLL Q 0])))))

/-- `initRightPaddedConfig Q c d` has type `!^{3 * d + 2} WordSLL ⊸ ConfigSLL Q (2 * d + 2)`. -/
theorem initRightPaddedConfig_hasType (Q c d : Nat) :
    HasType [] (initRightPaddedConfig Q c d)
      (.lolli (iterBang (3 * d + 2) WordSLL) (ConfigSLL Q (2 * d + 2))) := by
  refine .lolliI (.forallI (.forallI (.lolliI (.lolliI ?_))))
  have hctx : ctxTyShift0 (ctxTyShift0 [some (iterBang (3 * d + 2) WordSLL)]) =
      [some (iterBang (3 * d + 2) WordSLL)] := by
    simp [ctxTyShift0, tyShift_iterBang, tyShift_wordSLL]
  rw [hctx]
  let A := SLLTy.tvar 1; let B := SLLTy.tvar 0
  let W := iterBang (3 * d + 2) WordSLL
  let G := iterBang (2 * d + 2) (StepFnTy A)
  let K := ConfigContTy Q A B
  let Γ : LinCtx := [some K, some G, some W]
  have hclk : HasType [none, none, some W] (.tApp (.app (polyClockSLL c d) (.var 2)))
      (.lolli (iterBang (2 * d + 2) (.lolli A A)) (.lolli A A)) := by
    have h1 := ht_app (polyClockSLL_hasType c d)
      (HasType.var (Γ := [none, none, some W]) (.tail (.tail (.head trivial))))
    have h2 := HasType.forallE A h1
    simpa [NatSLL, A, tySubst, tySubst_iterBang] using h2
  have hg : HasType [none, some G, none] (.app (mapBang (2 * d + 2) appNone) (.var 1))
      (iterBang (2 * d + 2) (.lolli A A)) :=
    ht_app (mapBang_hasType (appNone_hasType A) (2 * d + 2))
      (.var (.tail (.head (show AllNone [none] from trivial))))
  have htR : HasType [none, some G, some W]
      (.app (.tApp (.app (polyClockSLL c d) (.var 2))) (.app (mapBang (2 * d + 2) appNone) (.var 1)))
      (.lolli A A) :=
    .lolliE (.cons .none (.cons (.right G) (.cons (.left W) .nil))) hclk hg
  have hidA : HasType [none, none, none] idSLL (.lolli A A) :=
    ht_weaken (idSLL_hasType A) (show AllNone [none, none, none] from trivial)
  have hsym : HasType [none, none, none] (symValSLL none) SymSLL :=
    ht_weaken (finValSLL_hasType 3 0) (show AllNone [none, none, none] from trivial)
  have hq0 : HasType [none, none, none] (finValSLL Q 0) (FinSLL Q) :=
    ht_weaken (finValSLL_hasType Q 0) (show AllNone [none, none, none] from trivial)
  have h0 : HasType [some K, none, none] (.var 0) K := .var (.head (show AllNone [none, none] from trivial))
  have h1 : HasType [some K, none, none] (.app (.var 0) idSLL)
      (.lolli (.lolli A A) (.lolli (.lolli A A) (.lolli SymSLL (.lolli (FinSLL Q) B)))) :=
    .lolliE (.cons (.left K) (.cons .none (.cons .none .nil))) h0 hidA
  have h2 : HasType Γ (.app (.app (.var 0) idSLL) _)
      (.lolli (.lolli A A) (.lolli SymSLL (.lolli (FinSLL Q) B))) :=
    .lolliE (.cons (.left K) (.cons (.right G) (.cons (.right W) .nil))) h1 htR
  have h3 : HasType Γ (.app (.app (.app (.var 0) idSLL) _) idSLL) (.lolli SymSLL (.lolli (FinSLL Q) B)) :=
    .lolliE (.cons (.left K) (.cons (.left G) (.cons (.left W) .nil))) h2 hidA
  have h4 : HasType Γ (.app (.app (.app (.app (.var 0) idSLL) _) idSLL) (symValSLL none)) (.lolli (FinSLL Q) B) :=
    .lolliE (.cons (.left K) (.cons (.left G) (.cons (.left W) .nil))) h3 hsym
  exact .lolliE (.cons (.left K) (.cons (.left G) (.cons (.left W) .nil))) h4 hq0

/-- `initRightPaddedConfig Q c d (promoteWordSLL (3 * d + 2) w)` represents
`(0, [], none, List.replicate (c * (w.length + 1) ^ d) none, [])`. -/
theorem initRightPaddedConfig_represents (Q c d : Nat) (w : SLLWord) :
    RepresentsConfig Q (2 * d + 2) (0, [], none, List.replicate (c * (w.length + 1) ^ d) none, [])
      (.app (initRightPaddedConfig Q c d) (promoteWordSLL (3 * d + 2) w)) := by
  intro P Res tags g K hP _ hg hK
  let pw := promoteWordSLL (3 * d + 2) w
  have hpw_cl : closedAt 0 pw = true := ht_cl0 (promoteWordSLL_hasType (3 * d + 2) w)
  have hpc_cl := ht_cl0 (polyClockSLL_hasType c d)
  have hm_cl := ht_cl0 (mapBang_hasType (appNone_hasType .one) (2 * d + 2))
  have hid_cl := ht_cl0 (idSLL_hasType .one)
  have hht := initRightPaddedConfig_hasType Q c d
  cases hht with | lolliI ht1 => cases ht1 with | forallI ht2 => cases ht2 with | forallI ht3 =>
  cases ht3 with | lolliI ht4 => cases ht4 with | lolliI ht5 =>
  have hred1 : ReducesTo (.app (initRightPaddedConfig Q c d) pw)
      (.tLam (.tLam (.lam (.lam (appArgs (.var 0)
        [idSLL, .app (.tApp (.app (polyClockSLL c d) pw)) (.app (mapBang (2 * d + 2) appNone) (.var 1)),
         idSLL, symValSLL none, finValSLL Q 0]))))) := by
    have h1 := appArgs_wrapLams_red [pw] _ (fun i hi => by
      simp at hi; subst hi
      exact hasType_occCount_le_one (.forallI (.forallI (.lolliI (.lolliI ht5)))) 0)
    simpa [initRightPaddedConfig, appArgs, wrapLams, substPrefix, subst, liftSubst, rename,
      cl0_subst hpc_cl, cl0_subst hm_cl, cl0_subst hid_cl, cl0_subst (sym_cl0 none),
      ht_cl_subst (finValSLL_hasType Q 0), cl0_rename hpw_cl, rename_add_add] using h1
  have hclk_cl : closedAt 0 (.app (polyClockSLL c d) pw) = true := by simp [closedAt, hpc_cl, hpw_cl]
  have hred2 : ReducesTo (.app (.app (.tApp (.tApp (.app (initRightPaddedConfig Q c d) pw))) g) K)
      (appArgs K [idSLL, .app (.tApp (.app (polyClockSLL c d) pw)) (.app (mapBang (2 * d + 2) appNone) g),
        idSLL, symValSLL none, finValSLL Q 0]) := by
    refine red_trans (red_appL (red_appL (red_tApp (red_tApp hred1)))) ?_
    refine red_trans (red_appL (red_appL (red_tApp (red_single .betaTy)))) ?_
    refine red_trans (red_appL (red_appL (red_single .betaTy))) ?_
    have h2 := appArgs_wrapLams_red [g, K]
      (appArgs (.var 0) [idSLL,
        .app (.tApp (.app (polyClockSLL c d) pw)) (.app (mapBang (2 * d + 2) appNone) (.var 1)),
        idSLL, symValSLL none, finValSLL Q 0])
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        have hpc_occ : occCount i (polyClockSLL c d) = 0 := by
          have := occCount_ren_add_zero 2 (polyClockSLL c d) i hi; rwa [cl0_rename hpc_cl] at this
        have hpw_occ : occCount i pw = 0 := by
          have := occCount_ren_add_zero 2 pw i hi; rwa [cl0_rename hpw_cl] at this
        have hsym_occ : occCount i (symValSLL none) = 0 := by
          have := occCount_ren_add_zero 2 (symValSLL none) i hi; rwa [cl0_rename (sym_cl0 none)] at this
        have hq0_occ : occCount i (finValSLL Q 0) = 0 := by
          have := occCount_ren_add_zero 2 (finValSLL Q 0) i hi
          rwa [cl0_rename (ht_cl0 (finValSLL_hasType Q 0))] at this
        simp [appArgs, occCount, hpc_occ, hpw_occ, hsym_occ, hq0_occ,
          (hasType_occCount_and_closed.1 (mapBang_hasType (appNone_hasType .one) (2 * d + 2))).1,
          (hasType_occCount_and_closed.1 (idSLL_hasType .one)).1, ctxSlotWeight]
        split_ifs <;> omega)
    have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
    simpa [appArgs, hw2, substPrefix, subst, cl0_subst hpc_cl, cl0_subst hpw_cl, cl0_subst hm_cl, cl0_subst hid_cl,
      cl0_subst (sym_cl0 none), ht_cl_subst (finValSLL_hasType Q 0)] using h2
  refine .step hred2 ?_
  have h1 := hK tags (fun x => x) idSLL
    (.app (.tApp (.app (polyClockSLL c d) pw)) (.app (mapBang (2 * d + 2) appNone) g))
    idSLL (symValSLL none) (finValSLL Q 0) (fun _ => rfl)
    (representsStack_nil P tags)
    (representsStack_replicate_none hP hclk_cl (polyClockSLL_represents c d w) hg)
    (representsStack_nil P tags) (red_refl _) (red_refl _)
  rwa [rename_id_all.1] at h1

/-- CPS continuation-lifting wrapper `stepCPS f := λk c. k (f c)`. -/
def stepCPS (f : SLLTerm) : SLLTerm :=
  .lam (.lam (.app (.var 1) (.app f (.var 0))))

/-- `stepCPS f` has type `(C ⊸ B) ⊸ (C ⊸ B)` whenever `f : C ⊸ C`. -/
theorem stepCPS_hasType {f : SLLTerm} {C B : SLLTy} (hf : HasType [] f (.lolli C C)) :
    HasType [] (stepCPS f) (.lolli (.lolli C B) (.lolli C B)) :=
  .lolliI (.lolliI (.lolliE (.cons (.right C) (.cons (.left (.lolli C B)) .nil))
    (.var (.tail (.head (show AllNone [none] from trivial))))
    (ht_app hf (.var (.head (show AllNone [none] from trivial))))))

/-- CPS configuration iterator `iterConfig m f : NatSLL m ⊸ ConfigSLL Q k ⊸ ConfigSLL Q k`
applying `f : ConfigSLL Q k ⊸ ConfigSLL Q k` according to a `NatSLL m` clock without right-hand
`letBang` commutation. -/
def iterConfig (m : Nat) (f : SLLTerm) : SLLTerm :=
  .lam (.lam (.tLam (.tLam (.lam (.lam
    (.app (.app (.app (.tApp (.var 3)) (promoteClosed m (stepCPS f)))
      (.lam (.app (.app (.tApp (.tApp (.var 0))) (.var 2)) (.var 1)))) (.var 2)))))))

/-- `iterConfig m f` has type `NatSLL m ⊸ ConfigSLL Q k ⊸ ConfigSLL Q k`. -/
theorem iterConfig_hasType {Q k m : Nat} {f : SLLTerm}
    (hf : HasType [] f (.lolli (ConfigSLL Q k) (ConfigSLL Q k))) :
    HasType [] (iterConfig m f) (.lolli (NatSLL m) (.lolli (ConfigSLL Q k) (ConfigSLL Q k))) := by
  refine .lolliI (.lolliI (.forallI (.forallI (.lolliI (.lolliI ?_)))))
  have hctx : ctxTyShift0 (ctxTyShift0 [some (ConfigSLL Q k), some (NatSLL m)]) =
      [some (ConfigSLL Q k), some (NatSLL m)] := by
    simp [ctxTyShift0, tyShift_configSLL, tyShift_natSLL]
  rw [hctx]
  let A := SLLTy.tvar 1; let B := SLLTy.tvar 0
  let C := ConfigSLL Q k; let G := iterBang k (StepFnTy A); let K := ConfigContTy Q A B
  let Γ : LinCtx := [some K, some G, some C, some (NatSLL m)]
  have hclk : HasType [none, none, none, some (NatSLL m)] (.tApp (.var 3))
      (.lolli (iterBang m (.lolli (.lolli C B) (.lolli C B))) (.lolli (.lolli C B) (.lolli C B))) := by
    have h1 := HasType.forallE (.lolli C B)
      (HasType.var (Γ := [none, none, none, some (NatSLL m)]) (.tail (.tail (.tail (.head trivial)))))
    simpa [NatSLL, tySubst, tySubst_iterBang] using h1
  have hprom : HasType [none, none, none, none] (promoteClosed m (stepCPS f))
      (iterBang m (.lolli (.lolli C B) (.lolli C B))) :=
    ht_weaken (promoteClosed_hasType m (stepCPS_hasType hf)) (show AllNone [none, none, none, none] from trivial)
  have hk0 : HasType [some K, some G, none, none]
      (.lam (.app (.app (.tApp (.tApp (.var 0))) (.var 2)) (.var 1))) (.lolli C B) := by
    refine .lolliI ?_
    have hc : HasType [some C, none, none, none, none] (.tApp (.tApp (.var 0))) (.lolli G (.lolli K B)) := by
      have h1 := HasType.forallE A (HasType.var (Γ := [some C, none, none, none, none])
        (.head (show AllNone [none, none, none, none] from trivial)))
      have h2 := HasType.forallE B h1
      simpa [C, ConfigSLL, StepFnTy, ConfigContTy, G, K, SymSLL, A, B, tySubst, tyShift,
        tySubst_iterBang, tySubst_closed_fin, tyShift_closed_fin] using h2
    refine .lolliE (.cons (.left C) (.cons (.right K) (.cons (.left G) (.cons .none (.cons .none .nil)))))
      (.lolliE (.cons (.left C) (.cons .none (.cons (.right G) (.cons .none (.cons .none .nil)))))
        hc (.var (.tail (.tail (.head (show AllNone [none, none] from trivial))))))
      (.var (.tail (.head (show AllNone [none, none, none] from trivial))))
  have ha1 : HasType [none, none, none, some (NatSLL m)]
      (.app (.tApp (.var 3)) (promoteClosed m (stepCPS f))) (.lolli (.lolli C B) (.lolli C B)) :=
    .lolliE (.cons .none (.cons .none (.cons .none (.cons (.left (NatSLL m)) .nil)))) hclk hprom
  have ha2 : HasType [some K, some G, none, some (NatSLL m)]
      (.app (.app (.tApp (.var 3)) (promoteClosed m (stepCPS f))) _) (.lolli C B) :=
    .lolliE (.cons (.right K) (.cons (.right G) (.cons .none (.cons (.left (NatSLL m)) .nil)))) ha1 hk0
  exact .lolliE (.cons (.left K) (.cons (.left G) (.cons (.right C) (.cons (.left (NatSLL m)) .nil)))) ha2
    (.var (.tail (.tail (.head (show AllNone [none] from trivial)))))

/-- `iterConfig m f clk cfg` simulates `N` iterations of `stepFn` on `st`. -/
theorem iterConfig_represents {Q k m N : Nat} {f clk cfg : SLLTerm}
    {stepFn : ConfigState → ConfigState} {st : ConfigState}
    (hf : HasType [] f (.lolli (ConfigSLL Q k) (ConfigSLL Q k)))
    (hclk_cl : closedAt 0 clk = true) (hcfg_cl : closedAt 0 cfg = true)
    (hclk : RepresentsNat m N clk) (hcfg : RepresentsConfig Q k st cfg)
    (hstep : ∀ j c, j < N → RepresentsConfig Q k (Nat.iterate stepFn j st) c →
      RepresentsConfig Q k (Nat.iterate stepFn (j + 1) st) (.app f c)) :
    RepresentsConfig Q k (Nat.iterate stepFn N st) (.app (.app (iterConfig m f) clk) cfg) := by
  intro P Res tags g K hP hR hg hK
  have hf_cl := ht_cl0 hf
  have hsc_cl := ht_cl0 (stepCPS_hasType (B := .one) hf)
  have hpm_cl := ht_cl0 (promoteClosed_hasType m (stepCPS_hasType (B := .one) hf))
  have hht := @iterConfig_hasType Q k m f hf
  cases hht with | lolliI ht1 => cases ht1 with | lolliI ht2 => cases ht2 with | forallI ht3 =>
  cases ht3 with | forallI ht4 => cases ht4 with | lolliI ht5 => cases ht5 with | lolliI ht6 =>
  let k0 : SLLTerm := .lam (.app (.app (.tApp (.tApp (.var 0))) (rename (· + 1) g)) (rename (· + 1) K))
  have hred : ReducesTo (.app (.app (.tApp (.tApp (.app (.app (iterConfig m f) clk) cfg))) g) K)
      (.app (.app (.app (.tApp clk) (promoteClosed m (stepCPS f))) k0) cfg) := by
    have h1 := appArgs_wrapLams_red [clk, cfg] _ (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      exact hasType_occCount_le_one (.forallI (.forallI (.lolliI (.lolliI ht6)))) i)
    have h1' : ReducesTo (.app (.app (iterConfig m f) clk) cfg)
        (.tLam (.tLam (.lam (.lam (.app (.app (.app (.tApp clk) (promoteClosed m (stepCPS f)))
          (.lam (.app (.app (.tApp (.tApp (.var 0))) (.var 2)) (.var 1)))) cfg))))) := by
      have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
      simpa [iterConfig, appArgs, hw2, substPrefix, subst, liftSubst, rename,
        cl0_subst hpm_cl, cl0_rename hclk_cl, cl0_rename hcfg_cl, rename_add_add] using h1
    refine red_trans (red_appL (red_appL (red_tApp (red_tApp h1')))) ?_
    refine red_trans (red_appL (red_appL (red_tApp (red_single .betaTy)))) ?_
    refine red_trans (red_appL (red_appL (red_single .betaTy))) ?_
    have h2 := appArgs_wrapLams_red [g, K]
      (.app (.app (.app (.tApp clk) (promoteClosed m (stepCPS f)))
        (.lam (.app (.app (.tApp (.tApp (.var 0))) (.var 2)) (.var 1)))) cfg)
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        have ho_clk : occCount i clk = 0 := by
          have := occCount_ren_add_zero 2 clk i hi; rwa [cl0_rename hclk_cl] at this
        have ho_cfg : occCount i cfg = 0 := by
          have := occCount_ren_add_zero 2 cfg i hi; rwa [cl0_rename hcfg_cl] at this
        have ho_pm : occCount i (promoteClosed m (stepCPS f)) = 0 := by
          have := occCount_ren_add_zero 2 (promoteClosed m (stepCPS f)) i hi; rwa [cl0_rename hpm_cl] at this
        simp [occCount, ho_clk, ho_cfg, ho_pm, ctxSlotWeight]; split_ifs <;> omega)
    have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
    simpa [k0, appArgs, hw2, substPrefix, subst, liftSubst, rename,
      cl0_subst hclk_cl, cl0_subst hcfg_cl, cl0_subst hpm_cl] using h2
  refine .step hred ?_
  let Inv : Nat → List (Option Bool) → SLLTerm → Prop := fun i tg cont =>
    ∀ (j : Nat) (tg' : List (Option Bool)) (ρ : Nat → Nat) (c : SLLTerm),
      closedAt 0 c = true → j + i = N → TagRen tg tg' ρ →
      RepresentsConfig Q k (Nat.iterate stepFn j st) c →
      TagWrap tg' (.app (rename ρ cont) c) Res
  have hInv_ren : ∀ i, TagRenInv (Inv i) := fun i tg tg' ρ cont hρ h j tg'' ρ' c hc_cl hji hρ' hc => by
    rw [rename_comp_all.1]; exact h j tg'' (ρ' ∘ ρ) c hc_cl hji (fun x => (hρ' (ρ x)).trans (hρ x)) hc
  have hbase : TagWrap tags k0 (Inv 0) := by
    refine .base fun j tg' ρ c _ hj hρ hc => ?_
    have hjN : j = N := by omega
    subst hjN
    have hren_k0 : rename ρ k0 = .lam (.app (.app (.tApp (.tApp (.var 0))) (rename (· + 1) (rename ρ g)))
        (rename (· + 1) (rename ρ K))) := by
      have h1 : ∀ t : SLLTerm, rename (liftRen 1 ρ) (rename (· + 1) t) = rename (· + 1) (rename ρ t) := fun t => by
        rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
        simp only [Function.comp_apply, liftRen, show ¬ z + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]; omega
      simp [k0, rename, h1, liftRen]
    rw [hren_k0]
    have hbeta : ReducesTo (.app (.lam (.app (.app (.tApp (.tApp (.var 0))) (rename (· + 1) (rename ρ g)))
        (rename (· + 1) (rename ρ K)))) c)
        (.app (.app (.tApp (.tApp c)) (rename ρ g)) (rename ρ K)) := by
      have hocc : occCount 0 (.app (.app (.tApp (.tApp (.var 0))) (rename (· + 1) (rename ρ g)))
          (rename (· + 1) (rename ρ K))) ≤ 1 := by
        simp [occCount, occCount_ren_add_zero 1 _ 0 (by omega)]
      have hsub : subst1 c (.app (.app (.tApp (.tApp (.var 0))) (rename (· + 1) (rename ρ g)))
          (rename (· + 1) (rename ρ K))) =
          .app (.app (.tApp (.tApp c)) (rename ρ g)) (rename ρ K) := by
        have h1 := subst1_rename_succ c (rename ρ g)
        have h2 := subst1_rename_succ c (rename ρ K)
        simp only [subst1, subst] at h1 h2 ⊢; rw [h1, h2]
      exact red_single (hsub ▸ SLLStep.betaLam hocc)
    refine .step hbeta (hc P Res tg' (rename ρ g) (rename ρ K) hP hR (evalBangTR_tagRenInv k P _ _ _ _ hρ hg) ?_)
    intro tg'' ρ' tL tR tO tH tQ hρ' htL htR htO htH htQ
    rw [rename_comp_all.1]
    exact hK tg'' (ρ' ∘ ρ) tL tR tO tH tQ (fun x => (hρ' (ρ x)).trans (hρ x)) htL htR htO htH htQ
  have hstep_cps : ∀ i tg' stp y, stp = stepCPS f → TagWrap tg' y (Inv i) →
      TagWrap tg' (.app stp y) (Inv (i + 1)) := by
    intro i tg' stp y hstp hy; subst hstp
    have h1 : ReducesTo (.app (stepCPS f) y) (.lam (.app (rename (· + 1) y) (.app f (.var 0)))) := by
      have hocc : occCount 0 (.lam (.app (.var 1) (.app f (.var 0)))) ≤ 1 := by
        have hfo : occCount 1 f = 0 := by have := occCount_ren_add_zero 2 f 1 (by omega); rwa [cl0_rename hf_cl] at this
        simp [occCount, hfo]
      have hsub : subst1 y (.lam (.app (.var 1) (.app f (.var 0)))) =
          .lam (.app (rename (· + 1) y) (.app f (.var 0))) := by
        simp [subst1, subst, liftSubst, cl0_subst hf_cl]
      exact red_single (hsub ▸ SLLStep.betaLam hocc)
    refine .step h1 (.base fun j tg'' ρ c hc_cl hji hρ hc => ?_)
    have hren : rename ρ (.lam (.app (rename (· + 1) y) (.app f (.var 0)))) =
        .lam (.app (rename (· + 1) (rename ρ y)) (.app f (.var 0))) := by
      have hrl : rename (liftRen 1 ρ) (rename (· + 1) y) = rename (· + 1) (rename ρ y) := by
        rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
        simp only [Function.comp_apply, liftRen, show ¬ z + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]; omega
      simp [rename, hrl, cl0_rename hf_cl, liftRen]
    rw [hren]
    have h2 : ReducesTo (.app (.lam (.app (rename (· + 1) (rename ρ y)) (.app f (.var 0)))) c)
        (.app (rename ρ y) (.app f c)) := by
      have hocc : occCount 0 (.app (rename (· + 1) (rename ρ y)) (.app f (.var 0))) ≤ 1 := by
        have hfo : occCount 0 f = 0 := by have := occCount_ren_add_zero 1 f 0 (by omega); rwa [cl0_rename hf_cl] at this
        simp [occCount, occCount_ren_add_zero 1 _ 0 (by omega), hfo]
      have hsub : subst1 c (.app (rename (· + 1) (rename ρ y)) (.app f (.var 0))) =
          .app (rename ρ y) (.app f c) := by
        have h1 := subst1_rename_succ c (rename ρ y)
        simp only [subst1, subst, cl0_subst hf_cl] at h1 ⊢; rw [h1]
      exact red_single (hsub ▸ SLLStep.betaLam hocc)
    refine .step h2 (tw_bind_appL (tw_rename (hInv_ren i) hρ hy) fun tg''' ρ' y' hρ' hy' => ?_)
    have hfc_cl : closedAt 0 (.app f c) = true := by simp [closedAt, hf_cl, hc_cl]
    rw [cl0_rename hfc_cl ρ']
    have h1' := hy' (j + 1) tg''' (fun x => x) (.app f c) hfc_cl (by omega) (fun _ => rfl) (hstep j c (by omega) hc)
    rwa [rename_id_all.1] at h1'
  have hmain := hclk (fun _ t => t = stepCPS f) Inv tags (promoteClosed m (stepCPS f)) k0
    (fun _ _ _ ht => by subst ht; exact cl0_rename hsc_cl _)
    hInv_ren (promoteClosed_eval (P := fun _ t => t = stepCPS f) hsc_cl (fun _ => rfl) m tags) hstep_cps hbase
  refine tw_bind_appL hmain fun tg' ρ u' hρ hu' => ?_
  have h1' := hu' 0 tg' (fun x => x) (rename ρ cfg) (by rw [cl0_rename hcfg_cl]; exact hcfg_cl)
    (by omega) (fun _ => rfl) (by rw [cl0_rename hcfg_cl]; exact hcfg)
  rwa [rename_id_all.1] at h1'

/-- CPS binary-word loader `loadWordConfig f0 f1 : WordSLL ⊸ ConfigSLL Q k ⊸ ConfigSLL Q k`
applying `f0` for `false` bits and `f1` for `true` bits left-to-right (`foldl`). -/
def loadWordConfig (f0 f1 : SLLTerm) : SLLTerm :=
  .lam (.lam (.tLam (.tLam (.lam (.lam
    (.app (.app (.app (.app (.tApp (.var 3)) (.promote [] (stepCPS f0))) (.promote [] (stepCPS f1)))
      (.lam (.app (.app (.tApp (.tApp (.var 0))) (.var 2)) (.var 1)))) (.var 2)))))))

/-- `loadWordConfig f0 f1` has type `WordSLL ⊸ ConfigSLL Q k ⊸ ConfigSLL Q k`. -/
theorem loadWordConfig_hasType {Q k : Nat} {f0 f1 : SLLTerm}
    (hf0 : HasType [] f0 (.lolli (ConfigSLL Q k) (ConfigSLL Q k)))
    (hf1 : HasType [] f1 (.lolli (ConfigSLL Q k) (ConfigSLL Q k))) :
    HasType [] (loadWordConfig f0 f1) (.lolli WordSLL (.lolli (ConfigSLL Q k) (ConfigSLL Q k))) := by
  refine .lolliI (.lolliI (.forallI (.forallI (.lolliI (.lolliI ?_)))))
  have hctx : ctxTyShift0 (ctxTyShift0 [some (ConfigSLL Q k), some WordSLL]) =
      [some (ConfigSLL Q k), some WordSLL] := by
    simp [ctxTyShift0, tyShift_configSLL, tyShift_wordSLL]
  rw [hctx]
  let A := SLLTy.tvar 1; let B := SLLTy.tvar 0
  let C := ConfigSLL Q k; let G := iterBang k (StepFnTy A); let K := ConfigContTy Q A B
  let CB := SLLTy.lolli C B
  have hw : HasType [none, none, none, some WordSLL] (.tApp (.var 3))
      (.lolli (.bang (.lolli CB CB)) (.lolli (.bang (.lolli CB CB)) (.lolli CB CB))) := by
    have h1 := HasType.forallE CB
      (HasType.var (Γ := [none, none, none, some WordSLL]) (.tail (.tail (.tail (.head trivial)))))
    simpa [WordSLL, tySubst] using h1
  have hp0 : HasType [none, none, none, none] (.promote [] (stepCPS f0)) (.bang (.lolli CB CB)) :=
    ht_weaken (.softProm (As := []) (.nil trivial) (stepCPS_hasType hf0)) (show AllNone [none, none, none,
      none] from trivial)
  have hp1 : HasType [none, none, none, none] (.promote [] (stepCPS f1)) (.bang (.lolli CB CB)) :=
    ht_weaken (.softProm (As := []) (.nil trivial) (stepCPS_hasType hf1)) (show AllNone [none, none, none,
      none] from trivial)
  have hk0 : HasType [some K, some G, none, none]
      (.lam (.app (.app (.tApp (.tApp (.var 0))) (.var 2)) (.var 1))) CB := by
    refine .lolliI ?_
    have hc : HasType [some C, none, none, none, none] (.tApp (.tApp (.var 0))) (.lolli G (.lolli K B)) := by
      have h1 := HasType.forallE A (HasType.var (Γ := [some C, none, none, none, none])
        (.head (show AllNone [none, none, none, none] from trivial)))
      have h2 := HasType.forallE B h1
      simpa [C, ConfigSLL, StepFnTy, ConfigContTy, G, K, SymSLL, A, B, tySubst, tyShift,
        tySubst_iterBang, tySubst_closed_fin, tyShift_closed_fin] using h2
    refine .lolliE (.cons (.left C) (.cons (.right K) (.cons (.left G) (.cons .none (.cons .none .nil)))))
      (.lolliE (.cons (.left C) (.cons .none (.cons (.right G) (.cons .none (.cons .none .nil)))))
        hc (.var (.tail (.tail (.head (show AllNone [none, none] from trivial))))))
      (.var (.tail (.head (show AllNone [none, none, none] from trivial))))
  have ha1 := HasType.lolliE (.cons .none (.cons .none (.cons .none (.cons (.left WordSLL) .nil)))) hw hp0
  have ha2 := HasType.lolliE (.cons .none (.cons .none (.cons .none (.cons (.left WordSLL) .nil)))) ha1 hp1
  have ha3 := HasType.lolliE (.cons (.right K) (.cons (.right G) (.cons .none (.cons (.left WordSLL) .nil)))) ha2 hk0
  exact .lolliE (.cons (.left K) (.cons (.left G) (.cons (.right C) (.cons (.left WordSLL) .nil)))) ha3
    (.var (.tail (.tail (.head (show AllNone [none] from trivial)))))

private theorem buildWordApps_eq_const (f0 f1 : SLLTerm) :
    ∀ (w : SLLWord) (fs0 fs1 : List SLLTerm) (x : SLLTerm),
      fs0.length = w.count false → fs1.length = w.count true →
      (∀ f ∈ fs0, f = f0) → (∀ f ∈ fs1, f = f1) →
      buildWordApps w fs0 fs1 x = w.foldr (fun b acc => .app (if b then f1 else f0) acc) x
  | [], _, _, _, _, _, _, _ => rfl
  | false :: bs, fs0, fs1, x, h0, h1, hf0, hf1 => by
      cases fs0 with
      | nil => simp at h0
      | cons g0 gs0 =>
          have hg0 : g0 = f0 := hf0 g0 (by simp)
          simp only [buildWordApps, hg0, List.foldr_cons, Bool.false_eq_true, ↓reduceIte]
          exact congrArg (SLLTerm.app f0) (buildWordApps_eq_const f0 f1 bs gs0 fs1 x
            (by simpa using h0) (by simpa using h1) (fun f hf => hf0 f (by simp [hf])) hf1)
  | true :: bs, fs0, fs1, x, h0, h1, hf0, hf1 => by
      cases fs1 with
      | nil => simp at h1
      | cons g1 gs1 =>
          have hg1 : g1 = f1 := hf1 g1 (by simp)
          simp only [buildWordApps, hg1, List.foldr_cons, ↓reduceIte]
          exact congrArg (SLLTerm.app f1) (buildWordApps_eq_const f0 f1 bs fs0 gs1 x
            (by simpa using h0) (by simpa using h1) hf0 (fun f hf => hf1 f (by simp [hf])))

/-- `loadWordConfig f0 f1 (encodeWordSLL w) cfg` simulates `w.foldl (fun s b => if b then sf1 s else sf0 s) st`. -/
theorem loadWordConfig_represents {Q k : Nat} {f0 f1 cfg : SLLTerm}
    {sf0 sf1 : ConfigState → ConfigState} {st : ConfigState} (w : SLLWord)
    (hf0 : HasType [] f0 (.lolli (ConfigSLL Q k) (ConfigSLL Q k)))
    (hf1 : HasType [] f1 (.lolli (ConfigSLL Q k) (ConfigSLL Q k)))
    (hcfg_cl : closedAt 0 cfg = true) (hcfg : RepresentsConfig Q k st cfg)
    (hq0 : st.1 < max 1 Q)
    (hs0 : ∀ s c, s.1 < max 1 Q → RepresentsConfig Q k s c → RepresentsConfig Q k (sf0 s) (.app f0 c))
    (hs1 : ∀ s c, s.1 < max 1 Q → RepresentsConfig Q k s c → RepresentsConfig Q k (sf1 s) (.app f1 c))
    (hq_step0 : ∀ s, s.1 < max 1 Q → (sf0 s).1 < max 1 Q)
    (hq_step1 : ∀ s, s.1 < max 1 Q → (sf1 s).1 < max 1 Q) :
    RepresentsConfig Q k (w.foldl (fun s b => if b then sf1 s else sf0 s) st)
      (.app (.app (loadWordConfig f0 f1) (encodeWordSLL w)) cfg) := by
  intro P Res tags g K hP hR hg hK
  have hw_cl := ht_cl0 (encodeWordSLL_hasType w)
  have hf0_cl := ht_cl0 hf0; have hf1_cl := ht_cl0 hf1
  have hsc0_cl := ht_cl0 (stepCPS_hasType (B := .one) hf0)
  have hsc1_cl := ht_cl0 (stepCPS_hasType (B := .one) hf1)
  have hp0_cl : closedAt 0 (.promote [] (stepCPS f0)) = true := hsc0_cl
  have hp1_cl : closedAt 0 (.promote [] (stepCPS f1)) = true := hsc1_cl
  have hht := loadWordConfig_hasType hf0 hf1
  cases hht with | lolliI ht1 => cases ht1 with | lolliI ht2 => cases ht2 with | forallI ht3 =>
  cases ht3 with | forallI ht4 => cases ht4 with | lolliI ht5 => cases ht5 with | lolliI ht6 =>
  let k0 : SLLTerm := .lam (.app (.app (.tApp (.tApp (.var 0))) (rename (· + 1) g)) (rename (· + 1) K))
  have hred : ReducesTo (.app (.app (.tApp (.tApp (.app (.app (loadWordConfig f0 f1) (encodeWordSLL w)) cfg))) g) K)
      (.app (.app (.app (.app (.tApp (encodeWordSLL w)) (.promote [] (stepCPS f0))) (.promote [] (stepCPS f1))) k0)
        cfg) := by
    have h1 := appArgs_wrapLams_red [encodeWordSLL w, cfg] _ (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      exact hasType_occCount_le_one (.forallI (.forallI (.lolliI (.lolliI ht6)))) i)
    have h1' : ReducesTo (.app (.app (loadWordConfig f0 f1) (encodeWordSLL w)) cfg)
        (.tLam (.tLam (.lam (.lam (.app (.app (.app (.app (.tApp (encodeWordSLL w))
          (.promote [] (stepCPS f0))) (.promote [] (stepCPS f1)))
          (.lam (.app (.app (.tApp (.tApp (.var 0))) (.var 2)) (.var 1)))) cfg))))) := by
      have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
      simpa [loadWordConfig, appArgs, hw2, substPrefix, subst, substList, liftSubst, rename,
        cl0_subst hsc0_cl, cl0_subst hsc1_cl, cl0_rename hw_cl, cl0_rename hcfg_cl, rename_add_add] using h1
    refine red_trans (red_appL (red_appL (red_tApp (red_tApp h1')))) ?_
    refine red_trans (red_appL (red_appL (red_tApp (red_single .betaTy)))) ?_
    refine red_trans (red_appL (red_appL (red_single .betaTy))) ?_
    have h2 := appArgs_wrapLams_red [g, K]
      (.app (.app (.app (.app (.tApp (encodeWordSLL w)) (.promote [] (stepCPS f0))) (.promote [] (stepCPS f1)))
        (.lam (.app (.app (.tApp (.tApp (.var 0))) (.var 2)) (.var 1)))) cfg)
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        have ho_w : occCount i (encodeWordSLL w) = 0 := by
          have := occCount_ren_add_zero 2 (encodeWordSLL w) i hi; rwa [cl0_rename hw_cl] at this
        have ho_cfg : occCount i cfg = 0 := by
          have := occCount_ren_add_zero 2 cfg i hi; rwa [cl0_rename hcfg_cl] at this
        simp [occCount, occCountList, ho_w, ho_cfg, ctxSlotWeight]; split_ifs <;> omega)
    have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
    simpa [k0, appArgs, hw2, substPrefix, subst, substList, liftSubst, rename,
      cl0_subst hw_cl, cl0_subst hcfg_cl, cl0_subst hsc0_cl, cl0_subst hsc1_cl] using h2
  refine .step hred ?_
  let Inv : ConfigState → List (Option Bool) → SLLTerm → Prop := fun stTarget tg cont =>
    ∀ (tg' : List (Option Bool)) (ρ : Nat → Nat) (c : SLLTerm),
      closedAt 0 c = true → TagRen tg tg' ρ → RepresentsConfig Q k stTarget c →
      TagWrap tg' (.app (rename ρ cont) c) Res
  have hInv_ren : ∀ stT, TagRenInv (Inv stT) := fun stT tg tg' ρ cont hρ h tg'' ρ' c hc_cl hρ' hc => by
    rw [rename_comp_all.1]; exact h tg'' (ρ' ∘ ρ) c hc_cl (fun x => (hρ' (ρ x)).trans (hρ x)) hc
  have hk0_inv : ∀ (ext : List (Option Bool)), Inv (w.foldl (fun s b => if b then sf1 s else sf0 s) st)
      (ext ++ tags) (rename (· + ext.length) k0) := by
    intro ext tg' ρ c _ hρ hc
    let ρ' : Nat → Nat := fun x => ρ (x + ext.length)
    have hρ' : TagRen tags tg' ρ' := fun j => by
      have hj := hρ (j + ext.length)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_right] at hj
      exact hj
    rw [rename_comp_all.1]
    have hren_k0 : rename ρ' k0 =
        .lam (.app (.app (.tApp (.tApp (.var 0))) (rename (· + 1) (rename ρ' g)))
          (rename (· + 1) (rename ρ' K))) := by
      have h1 : ∀ t : SLLTerm, rename (liftRen 1 ρ') (rename (· + 1) t) =
          rename (· + 1) (rename ρ' t) := fun t => by
        rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
        simp only [Function.comp_apply, liftRen, show ¬ z + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]; omega
      simp [k0, rename, h1, liftRen]
    change TagWrap tg' (.app (rename ρ' k0) c) Res
    rw [hren_k0]
    have hbeta : ReducesTo (.app (.lam (.app (.app (.tApp (.tApp (.var 0)))
          (rename (· + 1) (rename ρ' g))) (rename (· + 1) (rename ρ' K)))) c)
        (.app (.app (.tApp (.tApp c)) (rename ρ' g)) (rename ρ' K)) := by
      have hocc : occCount 0 (.app (.app (.tApp (.tApp (.var 0)))
          (rename (· + 1) (rename ρ' g))) (rename (· + 1) (rename ρ' K))) ≤ 1 := by
        simp [occCount, occCount_ren_add_zero 1 _ 0 (by omega)]
      have hsub : subst1 c (.app (.app (.tApp (.tApp (.var 0)))
          (rename (· + 1) (rename ρ' g))) (rename (· + 1) (rename ρ' K))) =
          .app (.app (.tApp (.tApp c)) (rename ρ' g)) (rename ρ' K) := by
        have h1 := subst1_rename_succ c (rename ρ' g)
        have h2 := subst1_rename_succ c (rename ρ' K)
        simp only [subst1, subst] at h1 h2 ⊢; rw [h1, h2]
      exact red_single (hsub ▸ SLLStep.betaLam hocc)
    refine .step hbeta (hc P Res tg' _ _ hP hR (evalBangTR_tagRenInv k P _ _ _ _ hρ' hg) ?_)
    intro tg'' ρ'' tL tR tO tH tQ hρ'' htL htR htO htH htQ
    rw [rename_comp_all.1]
    exact hK tg'' (ρ'' ∘ ρ') tL tR tO tH tQ (fun x => (hρ'' _).trans (hρ' x)) htL htR htO htH htQ
  have hfold_step : ∀ (bs : SLLWord) (tg : List (Option Bool)) (cont : SLLTerm) (s0 : ConfigState),
      s0.1 < max 1 Q →
      Inv (bs.foldl (fun s b => if b then sf1 s else sf0 s) s0) tg cont →
      TagWrap tg (bs.foldr (fun b acc => .app (if b then stepCPS f1 else stepCPS f0) acc) cont) (Inv s0) := by
    intro bs; induction bs with
    | nil => intro tg cont s0 _ h; exact .base h
    | cons b bs ih =>
        intro tg cont s0 hq_s0 h
        have hstep1 : ∀ (f : SLLTerm) (sf : ConfigState → ConfigState) (hf_c : closedAt 0 f = true)
            (hsf : ∀ s c, s.1 < max 1 Q → RepresentsConfig Q k s c → RepresentsConfig Q k (sf s) (.app f c))
            (y : SLLTerm), TagWrap tg y (Inv (sf s0)) → TagWrap tg (.app (stepCPS f) y) (Inv s0) := by
          intro f sf hf_c hsf y hy
          have h1 : ReducesTo (.app (stepCPS f) y) (.lam (.app (rename (· + 1) y) (.app f (.var 0)))) := by
            have hocc : occCount 0 (.lam (.app (.var 1) (.app f (.var 0)))) ≤ 1 := by
              have hfo : occCount 1 f = 0 := by
                have := occCount_ren_add_zero 2 f 1 (by omega)
                rwa [cl0_rename hf_c] at this
              simp [occCount, hfo]
            have hsub : subst1 y (.lam (.app (.var 1) (.app f (.var 0)))) =
                .lam (.app (rename (· + 1) y) (.app f (.var 0))) := by
              simp [subst1, subst, liftSubst, cl0_subst hf_c]
            exact red_single (hsub ▸ SLLStep.betaLam hocc)
          refine .step h1 (.base fun tg'' ρ c hc_cl hρ hc => ?_)
          have hren : rename ρ (.lam (.app (rename (· + 1) y) (.app f (.var 0)))) =
              .lam (.app (rename (· + 1) (rename ρ y)) (.app f (.var 0))) := by
            have hrl : rename (liftRen 1 ρ) (rename (· + 1) y) = rename (· + 1) (rename ρ y) := by
              rw [rename_comp_all.1, rename_comp_all.1]; apply rename_congr.1; intro z
              simp only [Function.comp_apply, liftRen, show ¬ z + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]; omega
            simp [rename, hrl, cl0_rename hf_c, liftRen]
          rw [hren]
          have h2 : ReducesTo (.app (.lam (.app (rename (· + 1) (rename ρ y)) (.app f (.var 0)))) c)
              (.app (rename ρ y) (.app f c)) := by
            have hocc : occCount 0 (.app (rename (· + 1) (rename ρ y)) (.app f (.var 0))) ≤ 1 := by
              have hfo : occCount 0 f = 0 := by
                have := occCount_ren_add_zero 1 f 0 (by omega)
                rwa [cl0_rename hf_c] at this
              simp [occCount, occCount_ren_add_zero 1 _ 0 (by omega), hfo]
            have hsub : subst1 c (.app (rename (· + 1) (rename ρ y)) (.app f (.var 0))) =
                .app (rename ρ y) (.app f c) := by
              have h1 := subst1_rename_succ c (rename ρ y)
              simp only [subst1, subst, cl0_subst hf_c] at h1 ⊢; rw [h1]
            exact red_single (hsub ▸ SLLStep.betaLam hocc)
          refine .step h2 (tw_bind_appL (tw_rename (hInv_ren (sf s0)) hρ hy) fun tg''' ρ' y' hρ' hy' => ?_)
          have hfc_cl : closedAt 0 (.app f c) = true := by simp [closedAt, hf_c, hc_cl]
          rw [cl0_rename hfc_cl ρ']
          have h1' := hy' tg''' (fun x => x) (.app f c) hfc_cl (fun _ => rfl) (hsf s0 c hq_s0 hc)
          rwa [rename_id_all.1] at h1'
        cases b with
        | false => exact hstep1 f0 sf0 hf0_cl hs0 _ (ih tg cont (sf0 s0) (hq_step0 s0 hq_s0) h)
        | true => exact hstep1 f1 sf1 hf1_cl hs1 _ (ih tg cont (sf1 s0) (hq_step1 s0 hq_s0) h)
  have hmain : TagWrap tags
      (.app (.app (.app (.tApp (encodeWordSLL w)) (.promote [] (stepCPS f0)))
        (.promote [] (stepCPS f1))) k0) (Inv st) :=
        by
    refine encodeWordSLL_eval w (P₀ := fun _ t => t = stepCPS f0) (P₁ := fun _ t => t = stepCPS f1)
      (fun _ _ _ ht => by subst ht; exact cl0_rename hsc0_cl _)
      (by simpa [promoteClosed] using promoteClosed_eval (P := fun _ t => t = stepCPS f0) hsc0_cl (fun _ => rfl) 1 tags)
      (by simpa [promoteClosed] using promoteClosed_eval (P :=
        fun _ t => t = stepCPS f1) hsc1_cl (fun _ => rfl) 1 tags) ?_
    intro ext fs0 fs1 hl0 hl1 hfs0 hfs1
    rw [buildWordApps_eq_const (stepCPS f0) (stepCPS f1) w fs0 fs1 (rename (· + ext.length) k0) hl0 hl1 hfs0 hfs1]
    exact hfold_step w (ext ++ tags) (rename (· + ext.length) k0) st hq0 (hk0_inv ext)
  refine tw_bind_appL hmain fun tg' ρ u' hρ hu' => ?_
  have h1' := hu' tg' (fun x => x) (rename ρ cfg) (by rw [cl0_rename hcfg_cl]; exact hcfg_cl)
    (fun _ => rfl) (by rw [cl0_rename hcfg_cl]; exact hcfg)
  rwa [rename_id_all.1] at h1'

/-- Blank branch of `cellCleanProm`: weakens both `!(A ⊸ A)` bit functions and returns `idSLL`. -/
def cellBranchNone : SLLTerm :=
  .lam (.lam (.letBang 0 (.var 1) (.letBang 0 (.var 0) idSLL)))

/-- `false`-bit branch of `cellCleanProm`: weakens `g₁` and derelicts `g₀`. -/
def cellBranchFalse : SLLTerm :=
  .lam (.lam (.letBang 0 (.var 0) (.letBang 1 (.var 1) (.var 0))))

/-- `true`-bit branch of `cellCleanProm`: weakens `g₀` and derelicts `g₁`. -/
def cellBranchTrue : SLLTerm :=
  .lam (.lam (.letBang 0 (.var 1) (.letBang 1 (.var 0) (.var 0))))

/-- Symbol-to-step dispatcher `cellCleanProm : !(A ⊸ A) ⊸ !(A ⊸ A) ⊸ StepFnTy A`. -/
def cellCleanProm : SLLTerm :=
  .lam (.lam (.lam
    (.app (.app (.app (finCaseClosed 3 (fun i =>
      if i = 0 then cellBranchNone else if i = 1 then cellBranchFalse else cellBranchTrue))
      (.var 0)) (.var 2)) (.var 1))))

private theorem cellBranchNone_ht (A : SLLTy) :
    HasType [] cellBranchNone (.lolli (.bang (.lolli A A)) (.lolli (.bang (.lolli A A)) (.lolli A A))) :=
  .lolliI (.lolliI (.multiplex (r := 0) (A := .lolli A A)
    (.cons (.right (.bang (.lolli A A))) (.cons (.left (.bang (.lolli A A))) .nil)) (.var (.tail (.head trivial)))
    (.multiplex (r := 0) (A := .lolli A A) (.cons (.left (.bang (.lolli A A))) (.cons .none .nil))
      (.var (.head (show AllNone [none] from trivial)))
      (ht_weaken (idSLL_hasType A) (show AllNone [none, none] from trivial)))))

private theorem cellBranchFalse_ht (A : SLLTy) :
    HasType [] cellBranchFalse (.lolli (.bang (.lolli A A)) (.lolli (.bang (.lolli A A)) (.lolli A A))) :=
  .lolliI (.lolliI (.multiplex (r := 0) (A := .lolli A A)
    (.cons (.left (.bang (.lolli A A))) (.cons (.right (.bang (.lolli A A))) .nil))
    (.var (.head (show AllNone [none] from trivial)))
    (.multiplex (r := 1) (A := .lolli A A) (.cons .none (.cons (.left (.bang (.lolli A A))) .nil))
      (.var (.tail (.head trivial)))
      (.var (.head (show AllNone [none, none] from trivial))))))

private theorem cellBranchTrue_ht (A : SLLTy) :
    HasType [] cellBranchTrue (.lolli (.bang (.lolli A A)) (.lolli (.bang (.lolli A A)) (.lolli A A))) :=
  .lolliI (.lolliI (.multiplex (r := 0) (A := .lolli A A)
    (.cons (.right (.bang (.lolli A A))) (.cons (.left (.bang (.lolli A A))) .nil))
    (.var (.tail (.head trivial)))
    (.multiplex (r := 1) (A := .lolli A A) (.cons (.left (.bang (.lolli A A))) (.cons .none .nil))
      (.var (.head (show AllNone [none] from trivial)))
      (.var (.head (show AllNone [none, none] from trivial))))))

/-- `cellCleanProm` has type `!(A ⊸ A) ⊸ !(A ⊸ A) ⊸ StepFnTy A`. -/
theorem cellCleanProm_hasType (A : SLLTy) :
    HasType [] cellCleanProm (.lolli (.bang (.lolli A A)) (.lolli (.bang (.lolli A A)) (StepFnTy A))) := by
  let F := SLLTy.lolli A A
  have hfc : HasType [] (finCaseClosed 3 (fun i =>
      if i = 0 then cellBranchNone else if i = 1 then cellBranchFalse else cellBranchTrue))
      (.lolli SymSLL (.lolli (.bang F) (.lolli (.bang F) F))) :=
    finCaseClosed_hasType 3 _ _ fun i _ => by
      split_ifs
      · exact cellBranchNone_ht A
      · exact cellBranchFalse_ht A
      · exact cellBranchTrue_ht A
  refine .lolliI (.lolliI (.lolliI ?_))
  refine .lolliE (.cons (.left SymSLL) (.cons (.right (.bang F)) (.cons (.left (.bang F)) .nil)))
    (.lolliE (.cons (.left SymSLL) (.cons .none (.cons (.right (.bang F)) .nil)))
      (ht_app hfc (.var (.head (show AllNone [none, none] from trivial))))
      (.var (.tail (.tail (.head trivial)))))
    (.var (.tail (.head (show AllNone [none] from trivial))))

/-- Base-type output extractor `extractOutputSLL Q k : ConfigSLL Q k ⊸ WordSLLAt (k + 1)`. -/
def extractOutputSLL (Q k : Nat) : SLLTerm :=
  .lam (.tLam (.lam (.lam (.lam
    (.app (.app (.tApp (.tApp (.var 3)))
      (.app (.app (mapBang2 k cellCleanProm) (.var 2)) (.var 1)))
      (wrapLams 5 (.app (.app (discardFin Q) (.var 0))
        (.app (.app (discardFin 3) (.var 1))
          (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var 5))))))))))))

/-- `extractOutputSLL Q k` has type `ConfigSLL Q k ⊸ WordSLLAt (k + 1)`. -/
theorem extractOutputSLL_hasType (Q k : Nat) :
    HasType [] (extractOutputSLL Q k) (.lolli (ConfigSLL Q k) (WordSLLAt (k + 1))) := by
  refine .lolliI (.forallI (.lolliI (.lolliI (.lolliI ?_))))
  have hctx : ctxTyShift0 [some (ConfigSLL Q k)] = [some (ConfigSLL Q k)] := by
    simp [ctxTyShift0, tyShift_configSLL]
  rw [hctx]
  let A := SLLTy.tvar 0
  let F := SLLTy.lolli A A
  let B := iterBang (k + 1) F
  have hB : iterBang k (.bang F) = B := by
    have haux : ∀ m, iterBang m (.bang F) = iterBang (m + 1) F := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [iterBang, ih]
    exact haux k
  have hcfg : HasType [none, none, none, some (ConfigSLL Q k)] (.tApp (.tApp (.var 3)))
      (.lolli (iterBang k (StepFnTy A)) (.lolli (ConfigContTy Q A A) A)) := by
    have h1 := HasType.forallE A (HasType.var (Γ := [none, none, none, some (ConfigSLL Q k)])
      (.tail (.tail (.tail (.head trivial)))))
    have h2 := HasType.forallE A h1
    simpa [ConfigSLL, StepFnTy, ConfigContTy, SymSLL, A, tySubst, tyShift,
      tySubst_iterBang, tySubst_closed_fin, tyShift_closed_fin] using h2
  have hm : HasType [] (mapBang2 k cellCleanProm) (.lolli B (.lolli B (iterBang k (StepFnTy A)))) := by
    have h := mapBang2_hasType (cellCleanProm_hasType A) k
    change HasType [] (mapBang2 k cellCleanProm) (.lolli (iterBang k (.bang F)) (.lolli (iterBang k (.bang F)) _)) at h
    rwa [hB] at h
  have hg : HasType [none, some B, some B, none]
      (.app (.app (mapBang2 k cellCleanProm) (.var 2)) (.var 1)) (iterBang k (StepFnTy A)) :=
    ht_app2 hm (.cons .none (.cons (.right B) (.cons (.left B) (.cons .none .nil))))
      (.var (.tail (.tail (.head (show AllNone [none] from trivial)))))
      (.var (.tail (.head (show AllNone [none, none] from trivial))))
  have hK : HasType [some A, none, none, none]
      (wrapLams 5 (.app (.app (discardFin Q) (.var 0))
        (.app (.app (discardFin 3) (.var 1))
          (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var 5))))))) (ConfigContTy Q A A) := by
    refine .lolliI (.lolliI (.lolliI (.lolliI (.lolliI ?_))))
    let Γ9 : LinCtx := [some (FinSLL Q), some SymSLL, some F, some F, some F, some A, none, none, none]
    have h9 : Γ9.length = 9 := rfl
    change HasType Γ9 _ A
    have hv := fun i C (hg : Γ9[i]? = some (some C)) => hasType_mask_var Γ9 (· == i) i C hg (fun _ _ => rfl)
    have hstep : ∀ (m₁ m₂ : Nat → Bool) {u v : SLLTerm} {X Y : SLLTy},
        (∀ i < 9, m₁ i = true → m₂ i = false) →
        HasType (maskCtx Γ9 m₁) u (.lolli X Y) → HasType (maskCtx Γ9 m₂) v X →
        HasType (maskCtx Γ9 (fun i => m₁ i || m₂ i)) (.app u v) Y :=
      fun m₁ m₂ _ _ _ _ hd hu hv => .lolliE (ctxSplit_mask Γ9 m₁ m₂ _ (by rw [h9]; exact hd) (fun _ _ => rfl)) hu hv
    have ha1 := hstep _ _ (by decide) (hv 2 _ rfl) (hv 5 _ rfl)
    have ha2 := hstep _ _ (by decide) (hv 3 _ rfl) ha1
    have ha3 := hstep _ _ (by decide) (hv 4 _ rfl) ha2
    have ha4 := hstep _ _ (by decide) (ht_app (discardFin_hasType 3 A) (hv 1 _ rfl)) ha3
    have ha5 := hstep _ _ (by decide) (ht_app (discardFin_hasType Q A) (hv 0 _ rfl)) ha4
    have heq : maskCtx Γ9 (fun i => i == 0 || (i == 1 || (i == 4 || (i == 3 || (i == 2 || i == 5))))) = Γ9 := by
      rw [← maskCtx_allTrue Γ9]; rfl
    exact heq ▸ ha5
  exact .lolliE (.cons (.right A) (.cons (.left B) (.cons (.left B) (.cons (.left (ConfigSLL Q k)) .nil))))
    (.lolliE (.cons .none (.cons (.right B) (.cons (.right B) (.cons (.left (ConfigSLL Q k)) .nil)))) hcfg hg) hK

private inductive WordSpine : SLLWord → List (Option Bool) → SLLTerm → Prop
  | var {tg : List (Option Bool)} {i : Nat} : (tg[i]?).join = none → WordSpine [] tg (.var i)
  | app {b : Bool} {w : SLLWord} {tg : List (Option Bool)} {i : Nat} {u : SLLTerm} :
      (tg[i]?).join = some b → WordSpine w tg u → WordSpine (b :: w) tg (.app (.var i) u)
  | letBangVar {w : SLLWord} {tg : List (Option Bool)} {r i : Nat} {u : SLLTerm} :
      WordSpine w (List.replicate r ((tg[i]?).join) ++ tg) u → WordSpine w tg (.letBang r (.var i) u)

private theorem wordSpine_ren {w : SLLWord} : TagRenInv (WordSpine w) := by
  intro tg tg' ρ u hρ hu
  induction hu generalizing tg' ρ with
  | var hi => exact .var (by rw [hρ]; exact hi)
  | app hi _ ih => exact .app (by rw [hρ]; exact hi) (ih _ _ hρ)
  | @letBangVar _ tg0 r i body _ ih =>
      have htag : (tg'[ρ i]?).join = (tg0[i]?).join := hρ i
      exact .letBangVar (htag ▸ ih _ _ (tagRen_lift r _ hρ))

private theorem wordSpine_isNormal {w : SLLWord} {tg : List (Option Bool)} {u : SLLTerm}
    (hu : WordSpine w tg u) : IsNormal u := by
  induction hu with
  | var _ => intro t' hs; cases hs
  | app _ _ ih =>
      intro t' hs
      cases hs with
      | stepAppL h => cases h
      | stepAppR h => exact ih _ h
  | letBangVar _ ih =>
      intro t' hs
      cases hs with
      | stepBangScrut h => cases h
      | stepBangBody h => exact ih _ h

private theorem wordSpine_decode {w : SLLWord} {tg : List (Option Bool)} {u : SLLTerm}
    (hu : WordSpine w tg u) : decodeWordBody tg u = w := by
  induction hu with
  | var _ => rfl
  | app hi _ ih => simp [decodeWordBody, hi, ih]
  | letBangVar _ ih => simpa [decodeWordBody] using ih

private theorem red_bangBody {r : Nat} {z u u' : SLLTerm} (h : ReducesTo u u') :
    ReducesTo (.letBang r z u) (.letBang r z u') :=
  let ⟨n, hs⟩ := h; ⟨n, sllSteps_bangBody hs⟩

private theorem wordSpine_of_tagWrap {w : SLLWord} {tg : List (Option Bool)} {t : SLLTerm}
    (h : TagWrap tg t (WordSpine w)) : ∃ u, ReducesTo t u ∧ WordSpine w tg u := by
  generalize hQ : WordSpine w = Q at h
  induction h with
  | base hu => subst hQ; exact ⟨_, red_refl _, hu⟩
  | step hr _ ih => obtain ⟨u, hr2, hu⟩ := ih hQ; exact ⟨u, red_trans hr hr2, hu⟩
  | letBangVar _ ih => subst hQ; obtain ⟨u, hr2, hu⟩ := ih rfl; exact ⟨_, red_bangBody hr2, WordSpine.letBangVar hu⟩

private theorem extractOutputSLL_decode {Q k q nL nR : Nat} {out : SLLWord} {cfg : SLLTerm}
    (hcfg_ht : HasType [] cfg (ConfigSLL Q k)) (hq : q < max 1 Q)
    (hcfg : RepresentsConfig Q k (q, out.map some ++ List.replicate nL none, none, List.replicate nR none, []) cfg) :
    decodeWordSLL (sllNormalize (.app (extractOutputSLL Q k) cfg)) = out := by
  have hcfg_cl := ht_cl0 hcfg_ht
  have hm_cl := ht_cl0 (mapBang2_hasType (cellCleanProm_hasType .one) k)
  have hdQ_cl := ht_cl0 (discardFin_hasType Q .one)
  have hd3_cl := ht_cl0 (discardFin_hasType 3 .one)
  have hht := extractOutputSLL_hasType Q k
  cases hht with | lolliI ht1 =>
  let body0 : SLLTerm := .app (.app (.tApp (.tApp cfg))
    (.app (.app (mapBang2 k cellCleanProm) (.var 2)) (.var 1)))
    (wrapLams 5 (.app (.app (discardFin Q) (.var 0))
      (.app (.app (discardFin 3) (.var 1))
        (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var 5)))))))
  have hred0 : ReducesTo (.app (extractOutputSLL Q k) cfg) (.tLam (.lam (.lam (.lam body0)))) := by
    have hocc : occCount 0 (.tLam (.lam (.lam (.lam
        (.app (.app (.tApp (.tApp (.var 3)))
          (.app (.app (mapBang2 k cellCleanProm) (.var 2)) (.var 1)))
          (wrapLams 5 (.app (.app (discardFin Q) (.var 0))
            (.app (.app (discardFin 3) (.var 1))
              (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var 5)))))))))))) ≤ 1 :=
      hasType_occCount_le_one ht1 0
    have hsub : subst1 cfg (.tLam (.lam (.lam (.lam
        (.app (.app (.tApp (.tApp (.var 3)))
          (.app (.app (mapBang2 k cellCleanProm) (.var 2)) (.var 1)))
          (wrapLams 5 (.app (.app (discardFin Q) (.var 0))
            (.app (.app (discardFin 3) (.var 1))
              (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var 5)))))))))))) =
        .tLam (.lam (.lam (.lam body0))) := by
      simp [body0, wrapLams, subst1, subst, liftSubst, rename, cl0_subst hm_cl, cl0_subst hdQ_cl, cl0_subst hd3_cl,
        cl0_rename hcfg_cl]
    exact red_single (hsub ▸ SLLStep.betaLam hocc)
  let tags0 : List (Option Bool) := [none, some true, some false]
  have hev_nested : ∀ (b : Bool) (m k : Nat) (tg : List (Option Bool)) (i : Nat),
      (tg[i]?).join = some b → EvalBangW k (EvalBangTR m (BitVarPred b)) tg (.var i) := by
    intro b m k; induction k with
    | zero => intro tg i hi; exact evalBangTR_var_bit m b hi
    | succ k ih =>
        intro tg i hi ext₀ r u Q _ hcont
        simp only [rename]
        let tgExt := ext₀ ++ tg
        have hget : (tgExt[i + ext₀.length]?).join = some b := by
          dsimp only [tgExt]; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_right]; exact hi
        refine .letBangVar ?_
        let vs : List SLLTerm := (List.range r).map SLLTerm.var
        have hlen : vs.length = r := by simp [vs]
        have hvs : ∀ v ∈ vs, EvalBangW k (EvalBangTR m (BitVarPred b))
            (List.replicate r (tgExt[i + ext₀.length]?).join ++ ext₀ ++ tg) v := by
          intro v hv
          simp only [vs, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨j, hj, rfl⟩
          refine ih _ j ?_
          rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [hj, hget]
        have hsub : substPrefix vs (rename (liftRen r (· + (List.replicate r (tgExt[i + ext₀.length]?).join).length))
          u) = u := by
          rw [substPrefix, subst_rename_all.1]
          refine (subst_congr.1 u _ .var fun x => ?_).trans (subst_id_all.1 u)
          simp only [Function.comp_apply, liftRen, hlen, List.length_replicate]
          by_cases hx : x < r
          · simp [vs, hx]
          · simp only [hx, ↓reduceIte, show ¬ r + (x - r + r) < r by omega, ↓reduceDIte]
            exact congrArg SLLTerm.var (by omega)
        have hc := hcont (List.replicate r (tgExt[i + ext₀.length]?).join) vs hlen hvs
        rw [hsub] at hc; simpa [tgExt, List.append_assoc] using hc
  let Pcell : List (Option Bool) → SLLTerm → Prop := fun tg t =>
    ∃ v₀ v₁, EvalBangTR 1 (BitVarPred false) tg v₀ ∧ EvalBangTR 1 (BitVarPred true) tg v₁ ∧
      ReducesTo t (.app (.app cellCleanProm v₀) v₁)
  have hcc_cl := ht_cl0 (cellCleanProm_hasType .one)
  have hPcell_ren : TagRenInv Pcell := fun tg tg' ρ t hρ ⟨v₀, v₁, hv₀, hv₁, hr⟩ =>
    ⟨rename ρ v₀, rename ρ v₁, evalBangTR_tagRenInv 1 _ _ _ _ _ hρ hv₀,
      evalBangTR_tagRenInv 1 _ _ _ _ _ hρ hv₁,
      by simpa [rename, cl0_rename hcc_cl] using red_rename ρ hr⟩
  have hg_ev : EvalBangTR k Pcell tags0 (.app (.app (mapBang2 k cellCleanProm) (.var 2)) (.var 1)) := by
    refine evalBangTR_mapBang2 (P₁ := EvalBangTR 1 (BitVarPred false)) (P₂ := EvalBangTR 1 (BitVarPred true))
      (Q := Pcell) (cellCleanProm_hasType .one)
      (fun tg ext t ht tg' ρ hρ => by
        rw [rename_comp_all.1]
        exact ht tg' (ρ ∘ (· + ext.length)) fun j => by
          have hj := hρ (j + ext.length)
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_right] at hj; exact hj)
      (fun _ _ _ hr ⟨v₀, v₁, hv₀, hv₁, hr2⟩ => ⟨v₀, v₁, hv₀, hv₁, red_trans hr hr2⟩)
      (fun _ v₀ v₁ hv₀ hv₁ => ⟨v₀, v₁, hv₀, hv₁, red_refl _⟩)
      k tags0 (.var 2) (.var 1)
      (fun tg' ρ hρ => hev_nested false 1 k tg' (ρ 2) (by rw [hρ 2]; rfl))
      (fun tg' ρ hρ => hev_nested true 1 k tg' (ρ 1) (by rw [hρ 1]; rfl))
  have hcell_step : ∀ (tg : List (Option Bool)) (f : SLLTerm) (s : BinaryMachine.Symbol) (y : SLLTerm)
      (R' : List (Option Bool) → SLLTerm → Prop),
      TagRenInv R' → Pcell tg f →
      (match s with
       | none => TagWrap tg y R'
       | some b => ∀ (tg' : List (Option Bool)) (ρ : Nat → Nat) (i : Nat),
           TagRen tg tg' ρ → (tg'[i]?).join = some b →
           TagWrap tg' (.app (.var i) (rename ρ y)) R') →
      TagWrap tg (.app (.app f (symValSLL s)) y) R' := by
    intro tg f s y R' hR' ⟨v₀, v₁, hv₀, hv₁, hrf⟩ hy
    have hfc_br : ∀ i < max 1 3, HasType [] (if i = 0 then cellBranchNone else if i =
      1 then cellBranchFalse else cellBranchTrue)
        (.lolli (.bang (.lolli .one .one)) (.lolli (.bang (.lolli .one .one)) (.lolli .one .one))) := fun i _ => by
      split_ifs
      · exact cellBranchNone_ht .one
      · exact cellBranchFalse_ht .one
      · exact cellBranchTrue_ht .one
    have hfc_cl := ht_cl0 (finCaseClosed_hasType 3 _ _ hfc_br)
    have hcc_red : ReducesTo (.app (.app (.app cellCleanProm v₀) v₁) (symValSLL s))
        (.app (.app (.app (finCaseClosed 3 (fun i =>
          if i = 0 then cellBranchNone else if i = 1 then cellBranchFalse
            else cellBranchTrue)) (symValSLL s)) v₀) v₁) :=
            by
      have hht3 := cellCleanProm_hasType .one
      cases hht3 with | lolliI h1 => cases h1 with | lolliI h2 => cases h2 with | lolliI h3 =>
      have ha := appArgs_wrapLams_red [v₀, v₁, symValSLL s] _ (fun i _ => hasType_occCount_le_one h3 i)
      have hw3 : ∀ b : SLLTerm, wrapLams 3 b = .lam (.lam (.lam b)) := fun _ => rfl
      simpa [cellCleanProm, appArgs, hw3, substPrefix, subst, cl0_subst hfc_cl] using ha
    have hbr := finCaseClosed_red 3 (symToNat s)
      (.lolli (.bang (.lolli .one .one)) (.lolli (.bang (.lolli .one .one)) (.lolli .one .one)))
      (fun i => if i = 0 then cellBranchNone else if i = 1 then cellBranchFalse else cellBranchTrue)
      (sym_lt3 s) hfc_br
    have hstep0 : ReducesTo (.app (.app f (symValSLL s)) y)
        (.app (.app (.app (if symToNat s = 0 then cellBranchNone else if symToNat s =
          1 then cellBranchFalse else cellBranchTrue) v₀) v₁) y) :=
      red_appL (red_trans (red_appL hrf) (red_trans hcc_red (red_appL (red_appL hbr))))
    refine .step hstep0 ?_
    have hid_cl := ht_cl0 (idSLL_hasType .one)
    cases s with
    | none =>
        have hred_n : ReducesTo (.app (.app (.app cellBranchNone v₀) v₁) y)
            (.app (.letBang 0 v₀ (.letBang 0 v₁ idSLL)) y) := by
          have ha := appArgs_wrapLams_red [v₀, v₁] (.letBang 0 (.var 1) (.letBang 0 (.var 0) idSLL)) (fun i hi => by
            simp only [List.length_cons, List.length_nil] at hi
            simp [occCount, (hasType_occCount_and_closed.1 (idSLL_hasType .one)).1, ctxSlotWeight]; split_ifs <;> omega)
          have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
          exact red_appL (by simpa [cellBranchNone, appArgs, hw2, substPrefix, subst, liftSubst, cl0_subst hid_cl,
            rename_id_all.1] using ha)
        refine .step hred_n (tw_bind_appL (Q := fun _ u => u = idSLL) ?_ fun tg' ρ u' hρ hu' => ?_)
        · have htw0 : TagWrap ([] ++ tg) (.letBang 0 (rename (· + ([] : List (Option Bool)).length) v₀) (.letBang 0 v₁
          idSLL))
              (fun _ u => u = idSLL) := by
            refine (evalBangTR_to_evalBangW hv₀) [] 0 (.letBang 0 v₁ idSLL) (fun _ u => u = idSLL)
              (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) ?_
            intro ext vs hlen _
            have hvs : vs = [] := List.eq_nil_of_length_eq_zero hlen
            subst hvs
            simp only [List.nil_append, liftRen_zero', substPrefix, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
              Nat.sub_zero, subst_id_all.1, rename, cl0_rename hid_cl]
            have hv1_sh : EvalBangW 1 (BitVarPred true) (ext ++ tg) (rename (· + ext.length) v₁) :=
              hv₁ (ext ++ tg) (· + ext.length) fun j => by
                rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel_right]
            have htw1 : TagWrap ([] ++ (ext ++ tg)) (.letBang 0 (rename (· + ([] : List (Option Bool)).length) (rename
              (· + ext.length) v₁)) idSLL)
                (fun _ u => u = idSLL) := by
              refine hv1_sh [] 0 idSLL (fun _ u => u = idSLL) (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) ?_
              intro ext2 vs2 hlen2 _
              have hvs2 : vs2 = [] := List.eq_nil_of_length_eq_zero hlen2; subst hvs2
              simp only [List.nil_append, liftRen_zero', substPrefix, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
                Nat.sub_zero, subst_id_all.1, cl0_rename hid_cl]
              exact .base rfl
            simpa [rename_id_all.1] using htw1
          simpa [rename_id_all.1] using htw0
        · subst hu'
          refine .step (red_single (by
            simpa [idSLL, subst1, subst] using SLLStep.betaLam (u := .var 0) (v := rename ρ y) (by decide))) ?_
          exact tw_rename hR' hρ hy
    | some b =>
        cases b with
        | false =>
            have hred_f : ReducesTo (.app (.app (.app cellBranchFalse v₀) v₁) y)
                (.app (.letBang 0 v₁ (.letBang 1 v₀ (.var 0))) y) := by
              have ha := appArgs_wrapLams_red [v₀, v₁] (.letBang 0 (.var 0) (.letBang 1 (.var 1) (.var 0))) (fun i hi
                => by
                simp only [List.length_cons, List.length_nil] at hi
                simp [occCount, ctxSlotWeight]; split_ifs <;> omega)
              have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
              exact red_appL (by simpa [cellBranchFalse, appArgs, hw2, substPrefix, subst, liftSubst,
                rename_id_all.1] using ha)
            refine .step hred_f (tw_bind_appL (Q := BitVarPred false) ?_ fun tg' ρ u' hρ hu' => ?_)
            · have htw0 : TagWrap ([] ++ tg)
                  (.letBang 0 (rename (· + ([] : List (Option Bool)).length) v₁) (.letBang 1 v₀ (.var 0)))
                  (BitVarPred false) := by
                refine (evalBangTR_to_evalBangW hv₁) [] 0 (.letBang 1 v₀ (.var 0)) (BitVarPred false)
                  (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) ?_
                intro ext vs hlen _
                have hvs : vs = [] := List.eq_nil_of_length_eq_zero hlen; subst hvs
                simp only [List.nil_append, liftRen_zero', substPrefix, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
                  Nat.sub_zero, subst_id_all.1, rename, liftRen, show (0 : Nat) < 1 by omega, ↓reduceIte]
                have hv0_sh : EvalBangW 1 (BitVarPred false) (ext ++ tg) (rename (· + ext.length) v₀) :=
                  hv₀ (ext ++ tg) (· + ext.length) fun j => by
                    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel_right]
                have htw1 : TagWrap ([] ++ (ext ++ tg))
                    (.letBang 1 (rename (· + ([] : List (Option Bool)).length) (rename (· + ext.length) v₀)) (.var 0))
                    (BitVarPred false) := by
                  refine hv0_sh [] 1 (.var 0) (BitVarPred false)
                    (fun i hi => by simp [occCount]; split_ifs <;> omega) ?_
                  intro ext2 vs2 hlen2 hvs2
                  rcases vs2 with _ | ⟨v, _ | _⟩ <;> simp at hlen2
                  simp only [List.nil_append, substPrefix, List.length_cons, List.length_nil, rename, liftRen,
                    show (0 : Nat) < 1 by omega, ↓reduceIte, subst, List.getElem_cons_zero]
                  exact .base (hvs2 v (by simp))
                simpa [rename_id_all.1] using htw1
              simpa [rename_id_all.1] using htw0
            · rcases hu' with ⟨i, rfl, hi⟩
              exact hy tg' ρ i hρ hi
        | true =>
            have hred_t : ReducesTo (.app (.app (.app cellBranchTrue v₀) v₁) y)
                (.app (.letBang 0 v₀ (.letBang 1 v₁ (.var 0))) y) := by
              have ha := appArgs_wrapLams_red [v₀, v₁] (.letBang 0 (.var 1) (.letBang 1 (.var 0) (.var 0))) (fun i hi
                => by
                simp only [List.length_cons, List.length_nil] at hi
                simp [occCount, ctxSlotWeight]; split_ifs <;> omega)
              have hw2 : ∀ b : SLLTerm, wrapLams 2 b = .lam (.lam b) := fun _ => rfl
              exact red_appL (by simpa [cellBranchTrue, appArgs, hw2, substPrefix, subst, liftSubst,
                rename_id_all.1] using ha)
            refine .step hred_t (tw_bind_appL (Q := BitVarPred true) ?_ fun tg' ρ u' hρ hu' => ?_)
            · have htw0 : TagWrap ([] ++ tg)
                  (.letBang 0 (rename (· + ([] : List (Option Bool)).length) v₀) (.letBang 1 v₁ (.var 0)))
                  (BitVarPred true) := by
                refine (evalBangTR_to_evalBangW hv₀) [] 0 (.letBang 1 v₁ (.var 0)) (BitVarPred true)
                  (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) ?_
                intro ext vs hlen _
                have hvs : vs = [] := List.eq_nil_of_length_eq_zero hlen; subst hvs
                simp only [List.nil_append, liftRen_zero', substPrefix, List.length_nil, Nat.not_lt_zero, ↓reduceDIte,
                  Nat.sub_zero, subst_id_all.1, rename, liftRen, show (0 : Nat) < 1 by omega, ↓reduceIte]
                have hv1_sh : EvalBangW 1 (BitVarPred true) (ext ++ tg) (rename (· + ext.length) v₁) :=
                  hv₁ (ext ++ tg) (· + ext.length) fun j => by
                    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel_right]
                have htw1 : TagWrap ([] ++ (ext ++ tg))
                    (.letBang 1 (rename (· + ([] : List (Option Bool)).length) (rename (· + ext.length) v₁)) (.var 0))
                    (BitVarPred true) := by
                  refine hv1_sh [] 1 (.var 0) (BitVarPred true) (fun i hi => by simp [occCount]; split_ifs <;> omega) ?_
                  intro ext2 vs2 hlen2 hvs2
                  rcases vs2 with _ | ⟨v, _ | _⟩ <;> simp at hlen2
                  simp only [List.nil_append, substPrefix, List.length_cons, List.length_nil, rename, liftRen,
                    show (0 : Nat) < 1 by omega, ↓reduceIte, subst, List.getElem_cons_zero]
                  exact .base (hvs2 v (by simp))
                simpa [rename_id_all.1] using htw1
              simpa [rename_id_all.1] using htw0
            · rcases hu' with ⟨i, rfl, hi⟩
              exact hy tg' ρ i hρ hi
  have hbody_tw : TagWrap tags0 body0 (WordSpine out) := by
    refine hcfg Pcell (WordSpine out) tags0 _ _ hPcell_ren wordSpine_ren hg_ev ?_
    intro tg' ρ tL tR tO tH tQ hρ htL htR htO htH htQ
    have hrenK : rename ρ (wrapLams 5 (.app (.app (discardFin Q) (.var 0))
        (.app (.app (discardFin 3) (.var 1)) (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var 5))))))) =
        wrapLams 5 (.app (.app (discardFin Q) (.var 0))
          (.app (.app (discardFin 3) (.var 1)) (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var (ρ 0 + 5))))))) := by
      simp [rename_wrapLams, rename, cl0_rename hdQ_cl, cl0_rename hd3_cl, liftRen, Nat.add_comm]
    rw [hrenK]
    have hredK := appArgs_wrapLams_red [tL, tR, tO, tH, tQ]
      (.app (.app (discardFin Q) (.var 0))
        (.app (.app (discardFin 3) (.var 1)) (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var (ρ 0 + 5)))))))
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        simp [occCount, (hasType_occCount_and_closed.1 (discardFin_hasType Q .one)).1,
          (hasType_occCount_and_closed.1 (discardFin_hasType 3 .one)).1, ctxSlotWeight]
        split_ifs <;> omega)
    have hsubK : substPrefix [tQ, tH, tO, tR, tL] (.app (.app (discardFin Q) (.var 0))
        (.app (.app (discardFin 3) (.var 1)) (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var (ρ 0 + 5))))))) =
        .app (.app (discardFin Q) tQ) (.app (.app (discardFin 3) tH) (.app tL (.app tR (.app tO (.var (ρ 0)))))) := by
      simp [substPrefix, subst, cl0_subst hdQ_cl, cl0_subst hd3_cl, show ¬ ρ 0 + 5 < 5 by omega]
    have hred1 : ReducesTo (.app (.app (.app (.app (.app (wrapLams 5 (.app (.app (discardFin Q) (.var 0))
        (.app (.app (discardFin 3) (.var 1)) (.app (.var 4) (.app (.var 3) (.app (.var 2) (.var (ρ 0 + 5))))))))
        tL) tR) tO) tH) tQ)
        (.app tL (.app tR (.app tO (.var (ρ 0))))) := by
      refine red_trans (by simpa [appArgs, hsubK] using hredK) ?_
      refine red_trans (red_appL (red_appR htQ)) ?_
      refine red_trans (discardFin_red Q q hq _) ?_
      refine red_trans (red_appL (red_appR htH)) ?_
      exact discardFin_red 3 0 (by decide) _
    refine .step hred1 ?_
    let filt : List BinaryMachine.Symbol → SLLWord := fun xs => xs.filterMap id
    have hfilt_step : ∀ (xs : List BinaryMachine.Symbol) (tg : List (Option Bool))
        (f : SLLTerm) (s : BinaryMachine.Symbol) (y : SLLTerm),
        Pcell tg f → TagWrap tg y (WordSpine (filt xs)) →
        TagWrap tg (.app (.app f (symValSLL s)) y) (WordSpine (filt (s :: xs))) := by
      intro xs tg f s y hf hy
      refine hcell_step tg f s y (WordSpine (filt (s :: xs))) wordSpine_ren hf ?_
      cases s with
      | none => simpa [filt] using hy
      | some b =>
          intro tg'' ρ' i hρ' hi
          obtain ⟨u, hr, hu⟩ := wordSpine_of_tagWrap (tw_rename wordSpine_ren hρ' hy)
          exact .step (red_appR hr) (.base (by simpa [filt] using WordSpine.app hi hu))
    have hvar0 : TagWrap tg' (.var (ρ 0)) (WordSpine (filt [])) :=
      .base (.var (by rw [hρ 0]; rfl))
    have htO_tw : TagWrap tg' (.app tO (.var (ρ 0))) (WordSpine (filt [])) := by
      have h1 := htO (fun xs => WordSpine (filt xs)) (fun _ => wordSpine_ren) hfilt_step tg' (fun x => x)
        (.var (ρ 0)) (fun _ => rfl) hvar0
      rwa [rename_id_all.1] at h1
    have hfilt_rep : ∀ m, filt (List.replicate m none) = [] := by
      intro m; induction m with | zero => rfl | succ m ih => simp [filt, List.replicate_succ, ih]
    have htR_tw : TagWrap tg' (.app tR (.app tO (.var (ρ 0)))) (WordSpine (filt [])) := by
      have h1 := htR (fun xs => WordSpine (filt xs)) (fun _ => wordSpine_ren) hfilt_step tg' (fun x => x)
        (.app tO (.var (ρ 0))) (fun _ => rfl) htO_tw
      rw [rename_id_all.1, hfilt_rep nR] at h1; exact h1
    have hfilt_out : filt (out.map some ++ List.replicate nL none) = out := by
      simp only [filt, List.filterMap_append, List.filterMap_map]
      have h0 : (List.replicate nL (none : BinaryMachine.Symbol)).filterMap id = [] := hfilt_rep nL
      rw [h0, List.append_nil]
      induction out with | nil => rfl | cons b bs ih => simp [ih]
    have htL_tw : TagWrap tg' (.app tL (.app tR (.app tO (.var (ρ 0)))))
        (WordSpine (filt (out.map some ++ List.replicate nL none))) := by
      have h1 := htL (fun xs => WordSpine (filt xs)) (fun _ => wordSpine_ren) hfilt_step tg' (fun x => x)
        (.app tR (.app tO (.var (ρ 0)))) (fun _ => rfl) htR_tw
      rwa [rename_id_all.1] at h1
    rwa [hfilt_out] at htL_tw
  obtain ⟨nf, hnf_red, hnf_sp⟩ := wordSpine_of_tagWrap hbody_tw
  have hfull_red : ReducesTo (.app (extractOutputSLL Q k) cfg) (.tLam (.lam (.lam (.lam nf)))) :=
    red_trans hred0 (red_tLam (red_lam (red_lam (red_lam hnf_red))))
  have hfull_nf : IsNormal (.tLam (.lam (.lam (.lam nf)))) := by
    intro t' hs; cases hs with | stepTLam h1 => cases h1 with | stepLam h2 =>
      cases h2 with | stepLam h3 => cases h3 with | stepLam h4 => exact wordSpine_isNormal hnf_sp _ h4
  have hht_app : HasType [] (.app (extractOutputSLL Q k) cfg) (WordSLLAt (k + 1)) :=
    ht_app (extractOutputSLL_hasType Q k) hcfg_ht
  rcases hfull_red with ⟨nsteps, hsteps⟩
  rw [sllNormalize_eq_of_steps hht_app hsteps hfull_nf]
  simpa [decodeWordSLL, decodeWordBody, tags0] using wordSpine_decode hnf_sp

/-! ### 1.3 Seven-Phase `BinaryMachine` Compilation and Completeness (`BMPolyTimeFn → InSLLComputable`) -/

private def transMoveRight (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .moveRight 0 (by omega)

private def transMoveLeft (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .moveLeft 0 (by omega)

private def transPushInput (Q : Nat) (b : Bool) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .pushInput b 0 (by omega)

private def transSweepCopy (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ s => .sweep s 0 (by omega)

private def transBMStep (p : BinaryMachine.Program) :
    Nat → BinaryMachine.Symbol → ConfigAction (max 1 p.length + 2) :=
  fun q s =>
    let qKeep := if q < max 1 p.length + 2 then q else 0
    have hqKeep : qKeep < max 1 (max 1 p.length + 2) := by dsimp only [qKeep]; split_ifs <;> omega
    match BinaryMachine.lookup p q s with
    | some (q', op) =>
        if hq' : q' < p.length then
          if op = 1 then .moveLeft q' (by omega)
          else if op = 2 then .moveRight q' (by omega)
          else if op = 3 then .write none q' (by omega)
          else if op = 4 then .write (some false) q' (by omega)
          else if op = 5 then .write (some true) q' (by omega)
          else .write s qKeep hqKeep
        else .write s qKeep hqKeep
    | none => .write s qKeep hqKeep

private def transStartSweep (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction (Q + 2) :=
  fun _ s => .write s Q (by omega)

private def transSweepOut (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction (Q + 2) :=
  fun q s =>
    if q = Q then
      match s with
      | none => .sweep none (Q + 1) (by omega)
      | some b => .sweep (some b) Q (by omega)
    else .sweep none (Q + 1) (by omega)

private def transClearLeft (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .clearLeft 0 (by omega)

private def transRevOut (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .revOut 0 (by omega)

private theorem iterBang_add (a b : Nat) (A : SLLTy) : iterBang a (iterBang b A) = iterBang (a + b) A := by
  induction a with
  | zero => simp [iterBang]
  | succ a ih => simp [iterBang, ih, Nat.succ_add]

private theorem derelictIter_promoteClosed_red {t : SLLTerm} (hc : closedAt 0 t = true) :
    ∀ k : Nat, ReducesTo (.app (derelictIter k) (promoteClosed k t)) t
  | 0 => by
      have hs : subst1 t (.var 0) = t := rfl
      exact red_single (hs ▸ SLLStep.betaLam (by decide))
  | k + 1 => by
      have hpc : closedAt 0 (promoteClosed k t) = true := by
        induction k with | zero => exact hc | succ m ih => exact ih
      have h1 : ReducesTo (.app (derelictIter (k + 1)) (promoteClosed (k + 1) t))
          (.app (derelictIter k) (.app derelictSLL (.promote [] (promoteClosed k t)))) := by
        have hdi_cl := ht_cl0 (derelictIter_hasType k .one)
        have hds_cl := ht_cl0 (derelictSLL_hasType .one)
        have hocc : occCount 0 (.app (derelictIter k) (.app derelictSLL (.var 0))) ≤ 1 := by
          have ho1 : occCount 0 (derelictIter k) = 0 := by
            have := occCount_ren_add_zero 1 (derelictIter k) 0 (by omega); rwa [cl0_rename hdi_cl] at this
          have ho2 : occCount 0 derelictSLL = 0 := by
            have := occCount_ren_add_zero 1 derelictSLL 0 (by omega); rwa [cl0_rename hds_cl] at this
          simp [occCount, ho1, ho2]
        have hs : subst1 (.promote [] (promoteClosed k t)) (.app (derelictIter k) (.app derelictSLL (.var 0))) =
            .app (derelictIter k) (.app derelictSLL (.promote [] (promoteClosed k t))) := by
          simp [subst1, subst, cl0_subst hdi_cl, cl0_subst hds_cl]
        exact red_single (by simpa [derelictIter, compSLL, promoteClosed] using (hs ▸ SLLStep.betaLam hocc))
      have h2 : ReducesTo (.app derelictSLL (.promote [] (promoteClosed k t))) (promoteClosed k t) := by
        have hb1 : ReducesTo (.app derelictSLL (.promote [] (promoteClosed k t)))
            (.letBang 1 (.promote [] (promoteClosed k t)) (.var 0)) :=
          red_single (by simpa [derelictSLL, subst1, subst, liftSubst] using
            SLLStep.betaLam (u := .letBang 1 (.var 0) (.var 0)) (v := .promote [] (promoteClosed k t)) (by decide))
        refine red_trans hb1 (red_single ?_)
        have hr : reduceBang 1 [] (promoteClosed k t) (.var 0) = promoteClosed k t := by
          simp [reduceBang, wrapLetBangs, bangSubstMap, subst, cl0_rename hpc]
        have hs := SLLStep.betaBang (r := 1) (args := []) (v := promoteClosed k t) (u := .var 0) (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; decide) hpc
        rwa [hr] at hs
      exact red_trans h1 (red_trans (red_appR h2) (derelictIter_promoteClosed_red hc k))

private theorem promoteWordSLL_add (a b : Nat) (w : SLLWord) :
    promoteWordSLL (a + b) w = promoteClosed a (promoteWordSLL b w) := by
  induction a with
  | zero => simp [promoteClosed]
  | succ a ih => simp [promoteWordSLL, promoteClosed, Nat.succ_add, ih]

/-- Full `SLL2` compiler for a clocked `BinaryMachine` transducer `(p, c, d)`:
`bmProgramSLL p c d : !^{3 * d + 6} WordSLL ⊸ WordSLLAt (2 * d + 5)`. -/
def bmProgramSLL (p : BinaryMachine.Program) (c d : Nat) : SLLTerm :=
  let Q := max 1 p.length
  let Qt := Q + 2
  let k := 2 * d + 4
  let stepMR := configTrans Qt k (transMoveRight Qt)
  let stepML := configTrans Qt k (transMoveLeft Qt)
  let stepP0 := configTrans Qt k (transPushInput Qt false)
  let stepP1 := configTrans Qt k (transPushInput Qt true)
  let stepSC := configTrans Qt k (transSweepCopy Qt)
  let stepBM := configTrans Qt k (transBMStep p)
  let stepSS := configTrans Qt k (transStartSweep Q)
  let stepSW := configTrans Qt k (transSweepOut Q)
  let stepCL := configTrans Qt k (transClearLeft Qt)
  let stepRO := configTrans Qt k (transRevOut Qt)
  .lam (.letBang 10 (.var 0)
    (let c0 := .app (initRightPaddedConfig Qt (2 * c + 4) (d + 1)) (.var 0)
     let c1 := .app (.app (iterConfig (2 * d + 4) stepMR) (.app (polyClockSLL (c + 2) (d + 1)) (.var 1))) c0
     let c2 := .app (.app (loadWordConfig stepP0 stepP1) (.app (derelictIter (3 * d + 5)) (.var 2))) c1
     let c3 := .app (.app (loadWordConfig stepSC stepSC) (.app (derelictIter (3 * d + 5)) (.var 3))) c2
     let c4 := .app (.app (loadWordConfig stepRO stepRO) (.app (derelictIter (3 * d + 5)) (.var 4))) c3
     let c5 := .app (.app (loadWordConfig stepML stepML) (.app (derelictIter (3 * d + 5)) (.var 5))) c4
     let c6 := .app (.app (iterConfig (2 * d + 2) stepBM) (.app (polyClockSLL c d) (.app (derelictIter 3) (.var 6)))) c5
     let c7 := .app stepSS c6
     let c8 := .app (.app (iterConfig (2 * d + 4) stepSW) (.app (polyClockSLL (2 * c + 5) (d + 1)) (.var 7))) c7
     let c9 := .app (.app (iterConfig (2 * d + 4) stepCL) (.app (polyClockSLL (2 * c + 5) (d + 1)) (.var 8))) c8
     let c10 := .app (.app (iterConfig (2 * d + 4) stepRO) (.app (polyClockSLL (2 * c + 5) (d + 1)) (.var 9))) c9
     .app (extractOutputSLL Qt k) c10))

/-- `bmProgramSLL p c d` has closed linear type `!^{3 * d + 6} WordSLL ⊸ WordSLLAt (2 * d + 5)`. -/
theorem bmProgramSLL_hasType (p : BinaryMachine.Program) (c d : Nat) :
    HasType [] (bmProgramSLL p c d) (.lolli (iterBang (3 * d + 6) WordSLL) (WordSLLAt (2 * d + 5))) := by
  let Q := max 1 p.length; let Qt := Q + 2; let k := 2 * d + 4
  let W5 := iterBang (3 * d + 5) WordSLL
  let C := ConfigSLL Qt k
  have hd35 : 3 * (d + 1) + 2 = 3 * d + 5 := by omega
  have hd24 : 2 * (d + 1) + 2 = k := by omega
  have hd3add : 3 + (3 * d + 2) = 3 * d + 5 := by omega
  refine .lolliI (.multiplex (r := 10) (A := W5) (.cons (.left (.bang W5)) .nil) (.var (.head trivial)) ?_)
  let Γ : LinCtx := List.replicate 10 (some W5) ++ [none]
  have hlen : Γ.length = 11 := rfl
  change HasType Γ _ (WordSLLAt (k + 1))
  have hv := fun i (hi : i < 10) => hasType_mask_var Γ (· == i) i W5
    (by
      dsimp only [Γ]
      rw [List.getElem?_append_left (by simp [hi]), List.getElem?_replicate]
      simp [hi]) (fun _ _ => rfl)
  have hstep : ∀ (m₁ m₂ : Nat → Bool) {u v : SLLTerm} {X Y : SLLTy},
      (∀ i < 11, m₁ i = true → m₂ i = false) →
      HasType (maskCtx Γ m₁) u (.lolli X Y) → HasType (maskCtx Γ m₂) v X →
      HasType (maskCtx Γ (fun i => m₁ i || m₂ i)) (.app u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv' => .lolliE (ctxSplit_mask Γ m₁ m₂ _ (by rw [hlen]; exact hd) (fun _ _ => rfl)) hu hv'
  have hinit : HasType [] (initRightPaddedConfig Qt (2 * c + 4) (d + 1)) (.lolli W5 C) := by
    simpa [W5, C, hd35, hd24] using initRightPaddedConfig_hasType Qt (2 * c + 4) (d + 1)
  have hpc1 : HasType [] (polyClockSLL (c + 2) (d + 1)) (.lolli W5 (NatSLL k)) := by
    simpa [W5, hd35, hd24] using polyClockSLL_hasType (c + 2) (d + 1)
  have hpc2 : HasType [] (polyClockSLL (2 * c + 5) (d + 1)) (.lolli W5 (NatSLL k)) := by
    simpa [W5, hd35, hd24] using polyClockSLL_hasType (2 * c + 5) (d + 1)
  have hder3 : HasType [] (derelictIter 3) (.lolli W5 (iterBang (3 * d + 2) WordSLL)) := by
    have h := derelictIter_hasType 3 (iterBang (3 * d + 2) WordSLL)
    rwa [iterBang_add, hd3add] at h
  have hc0 : HasType (maskCtx Γ (· == 0)) _ C := ht_app hinit (hv 0 (by decide))
  have hc1 := hstep _ _ (by decide) (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transMoveRight Qt))) (ht_app
    hpc1 (hv 1 (by decide)))) hc0
  have hc2 := hstep _ _ (by decide) (ht_app (loadWordConfig_hasType (configTrans_hasType Qt k (transPushInput Qt
    false)) (configTrans_hasType Qt k (transPushInput Qt true))) (ht_app (derelictIter_hasType (3 * d + 5) WordSLL) (hv
    2 (by decide)))) hc1
  have hc3 := hstep _ _ (by decide) (ht_app (loadWordConfig_hasType (configTrans_hasType Qt k (transSweepCopy Qt))
    (configTrans_hasType Qt k (transSweepCopy Qt))) (ht_app (derelictIter_hasType (3 * d + 5) WordSLL) (hv 3 (by
    decide)))) hc2
  have hc4 := hstep _ _ (by decide) (ht_app (loadWordConfig_hasType (configTrans_hasType Qt k (transRevOut Qt))
    (configTrans_hasType Qt k (transRevOut Qt))) (ht_app (derelictIter_hasType (3 * d + 5) WordSLL) (hv 4 (by
    decide)))) hc3
  have hc5 := hstep _ _ (by decide) (ht_app (loadWordConfig_hasType (configTrans_hasType Qt k (transMoveLeft Qt))
    (configTrans_hasType Qt k (transMoveLeft Qt))) (ht_app (derelictIter_hasType (3 * d + 5) WordSLL) (hv 5 (by
    decide)))) hc4
  have hc6 := hstep _ _ (by decide) (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transBMStep p))) (ht_app
    (polyClockSLL_hasType c d) (ht_app hder3 (hv 6 (by decide))))) hc5
  have hc7 := ht_app (configTrans_hasType Qt k (transStartSweep Q)) hc6
  have hc8 := hstep _ _ (by decide) (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transSweepOut Q))) (ht_app
    hpc2 (hv 7 (by decide)))) hc7
  have hc9 := hstep _ _ (by decide) (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transClearLeft Qt))) (ht_app
    hpc2 (hv 8 (by decide)))) hc8
  have hc10 := hstep _ _ (by decide) (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transRevOut Qt))) (ht_app
    hpc2 (hv 9 (by decide)))) hc9
  have hres := ht_app (extractOutputSLL_hasType Qt k) hc10
  have heq : maskCtx Γ (fun i => i == 9 || (i == 8 || (i == 7 || (i == 6 || (i == 5 ||
      (i == 4 || (i == 3 || (i == 2 || (i == 1 || i == 0))))))))) = Γ := by
    rw [← maskCtx_allTrue Γ]; rfl
  exact heq ▸ hres

private theorem iter_moveRight_blanks (Q : Nat) :
    ∀ (n a b : Nat),
      Nat.iterate (fun st => evalConfigAction st.2.2.1 (transMoveRight Q st.1 st.2.2.1) st) n
        (0, List.replicate a none, none, List.replicate (b + n) none, []) =
      (0, List.replicate (a + n) none, none, List.replicate b none, [])
  | 0, a, b => by simp
  | n + 1, a, b => by
      rw [Function.iterate_succ_apply]
      have h1 : b + (n + 1) = (b + n) + 1 := by omega
      rw [h1, List.replicate_succ]
      change Nat.iterate (fun st => evalConfigAction st.2.2.1 (transMoveRight Q st.1 st.2.2.1) st) n
        (0, none :: List.replicate a none, none, List.replicate (b + n) none, []) = _
      have h2 := iter_moveRight_blanks Q n (a + 1) b
      simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2

private theorem foldl_pushInput (Q : Nat) (w : SLLWord) :
    ∀ (nL nR : Nat) (acc : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol),
      w.length ≤ nL →
      w.foldl (fun st b => evalConfigAction st.2.2.1 (transPushInput Q b st.1 st.2.2.1) st)
        (0, List.replicate nL none, h, acc ++ List.replicate nR none, []) =
      match w.reverse with
      | [] => (0, List.replicate nL none, h, acc ++ List.replicate nR none, [])
      | b :: revTail =>
          (0, List.replicate (nL - w.length) none, some b,
            revTail.map some ++ (h :: acc) ++ List.replicate nR none, []) := by
  induction w with
  | nil => intro _ _ _ _ _; rfl
  | cons b₀ bs ih =>
      intro nL nR acc h hlen
      simp only [List.length_cons] at hlen
      obtain ⟨nL', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ nL by omega)
      rw [List.foldl_cons, List.replicate_succ]
      change bs.foldl (fun st b => evalConfigAction st.2.2.1 (transPushInput Q b st.1 st.2.2.1) st)
        (0, List.replicate nL' none, some b₀, (h :: acc) ++ List.replicate nR none, []) = _
      rw [ih nL' nR (h :: acc) (some b₀) (by omega)]
      cases hr : bs.reverse with
      | nil =>
          have hbs : bs = [] := by simpa using congrArg List.reverse hr
          subst hbs; simp
      | cons bLast rest =>
          simp [List.reverse_cons, hr, show nL' + 1 - (bs.length + 1) = nL' - bs.length by omega]

private theorem foldl_revOut_exact (Q : Nat) (xs : List BinaryMachine.Symbol) :
    ∀ (L R rest : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol) (w : SLLWord),
      w.length = xs.length →
      w.foldl (fun st _ => evalConfigAction st.2.2.1 (transRevOut Q st.1 st.2.2.1) st)
        (0, L, h, R, xs ++ rest) =
      (0, xs.reverse ++ L, h, R, rest) := by
  induction xs with
  | nil => intro _ _ _ _ w hw; cases w with | nil => simp | cons _ _ => simp at hw
  | cons x xs ih =>
      intro L R rest h w hw
      cases w with
      | nil => simp at hw
      | cons b bs =>
          rw [List.foldl_cons, List.cons_append]
          change bs.foldl (fun st _ => evalConfigAction st.2.2.1 (transRevOut Q st.1 st.2.2.1) st)
            (0, x :: L, h, R, xs ++ rest) = _
          rw [ih (x :: L) R rest h bs (by simpa using hw)]
          simp [List.reverse_cons, List.append_assoc]

private theorem foldl_moveLeft_exact (Q : Nat) (xs : List BinaryMachine.Symbol) :
    ∀ (L R : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol) (w : SLLWord),
      w.length = xs.length →
      w.foldl (fun st _ => evalConfigAction st.2.2.1 (transMoveLeft Q st.1 st.2.2.1) st)
        (0, xs ++ L, h, R, []) =
      match xs.reverse with
      | [] => (0, L, h, R, [])
      | y :: ys => (0, L, y, ys ++ h :: R, []) := by
  induction xs with
  | nil => intro _ _ _ w hw; cases w with | nil => simp | cons _ _ => simp at hw
  | cons x xs ih =>
      intro L R h w hw
      cases w with
      | nil => simp at hw
      | cons b bs =>
          rw [List.foldl_cons, List.cons_append]
          change bs.foldl (fun st _ => evalConfigAction st.2.2.1 (transMoveLeft Q st.1 st.2.2.1) st)
            (0, xs ++ L, x, h :: R, []) = _
          rw [ih L (h :: R) x bs (by simpa using hw)]
          cases hr : xs.reverse with
          | nil =>
              have hxs : xs = [] := by simpa using congrArg List.reverse hr
              subst hxs; simp
          | cons y ys => simp [List.reverse_cons, hr, List.append_assoc]

private theorem foldl_sweepCopy_word (Q : Nat) (w : SLLWord) :
    ∀ (xs : List BinaryMachine.Symbol) (L R Out : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol),
      w.length = xs.length + 1 → R ≠ [] →
      w.foldl (fun st _ => evalConfigAction st.2.2.1 (transSweepCopy Q st.1 st.2.2.1) st)
        (0, L, h, xs ++ R, Out) =
      (0, L, R.head?.getD none, R.tail, (h :: xs).reverse ++ Out) := by
  intro xs; induction xs generalizing w with
  | nil =>
      intro L R Out h hw hR
      rcases w with _ | ⟨b, _ | _⟩ <;> simp at hw
      cases R with
      | nil => exact False.elim (hR rfl)
      | cons r₀ R' => simp [evalConfigAction, transSweepCopy]
  | cons x xs ih =>
      intro L R Out h hw hR
      cases w with
      | nil => simp at hw
      | cons b bs =>
          rw [List.foldl_cons, List.cons_append]
          change bs.foldl (fun st _ => evalConfigAction st.2.2.1 (transSweepCopy Q st.1 st.2.2.1) st)
            (0, L, x, xs ++ R, h :: Out) = _
          rw [ih bs L R (h :: Out) x (by simpa using hw) hR]
          simp [List.reverse_cons, List.append_assoc]

private theorem bmStep_simulates (p : BinaryMachine.Program) :
    ∀ (t : Nat) (st : ConfigState) (bmc : BinaryMachine.Config),
      st.1 < max 1 p.length →
      st.2.2.2.2 = [] →
      t < st.2.1.length →
      (∃ R₀, st.2.2.2.1 = R₀ ++ List.replicate (t + 2) none) →
      BinaryMachine.toConfig (st.1, st.2.1, st.2.2.1, st.2.2.2.1) = BinaryMachine.toConfig bmc →
      let st' := Nat.iterate (fun s => evalConfigAction s.2.2.1 (transBMStep p s.1 s.2.2.1) s) t st
      let bmc' := (BinaryMachine.boundedRun p t bmc).1
      st'.1 < max 1 p.length ∧
      st'.2.2.2.2 = [] ∧
      st'.2.1.length + st'.2.2.2.1.length = st.2.1.length + st.2.2.2.1.length ∧
      (∃ R₀', st'.2.2.2.1 = R₀' ++ List.replicate 2 none) ∧
      BinaryMachine.toConfig (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1) = BinaryMachine.toConfig bmc' := by
  intro t; induction t with
  | zero =>
      intro st bmc hq hO _ ⟨R₀, hR⟩ hcfg
      refine ⟨hq, hO, rfl, ⟨R₀, hR⟩, ?_⟩
      simpa [BinaryMachine.boundedRun] using hcfg
  | succ t ih =>
      intro st bmc hq hO hL ⟨R₀, hR⟩ hcfg
      rcases st with ⟨q, L, h, R, Out⟩
      simp only at hq hO hL hR hcfg; subst hO
      have hR_shift : R = (R₀ ++ [none]) ++ List.replicate (t + 2) none := by
        rw [hR, List.append_assoc, List.singleton_append, ← List.replicate_succ]
      have hq_lt2 : q < max 1 p.length + 2 := by omega
      have hL_lt : t < L.length := by omega
      let st1 := evalConfigAction h (transBMStep p q h) (q, L, h, R, [])
      have hstep_eq :
          st1.1 < max 1 p.length ∧ st1.2.2.2.2 = [] ∧
          st1.2.1.length + st1.2.2.2.1.length = L.length + R.length ∧
          t < st1.2.1.length ∧ (∃ R₁, st1.2.2.2.1 = R₁ ++ List.replicate (t + 2) none) ∧
          BinaryMachine.toConfig (st1.1, st1.2.1, st1.2.2.1, st1.2.2.2.1) =
            BinaryMachine.toConfig (match BinaryMachine.step p bmc with | some c' => c' | none => bmc) := by
        have hstep_cfg : (BinaryMachine.step p (q, L, h, R)).map BinaryMachine.toConfig =
            (BinaryMachine.step p bmc).map BinaryMachine.toConfig := by
          rw [BinaryMachine.step_corresponds, BinaryMachine.step_corresponds, hcfg]
        dsimp only [st1, transBMStep]
        cases hlu : BinaryMachine.lookup p q h with
        | none =>
            have hsn : BinaryMachine.step p (q, L, h, R) = none := by simp [BinaryMachine.step, hlu]
            have hsn2 : BinaryMachine.step p bmc = none := by
              rw [hsn] at hstep_cfg
              cases hsb : BinaryMachine.step p bmc with | none => rfl | some _ => simp [hsb] at hstep_cfg
            rw [hsn2]
            refine ⟨by simp [evalConfigAction, hq_lt2, hq], rfl, rfl, hL_lt,
              ⟨R₀ ++ [none], hR_shift⟩, by simpa [evalConfigAction, hq_lt2] using hcfg⟩
        | some ins =>
            rcases ins with ⟨q', op⟩
            by_cases hq' : q' < p.length
            · have hq'_m : q' < max 1 p.length := by omega
              simp only [hq', ↓reduceDIte]
              by_cases ho1 : op = 1
              · subst ho1; simp only [↓reduceIte]
                cases L with
                | nil => simp at hL
                | cons l₀ L' =>
                    have hs1 : BinaryMachine.step p (q, l₀ :: L', h, R) = some (q', L', l₀, h :: R) := by
                      simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.left]
                    rw [hs1] at hstep_cfg
                    cases hsb : BinaryMachine.step p bmc with
                    | none => simp [hsb] at hstep_cfg
                    | some bmc1 =>
                        simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                        refine ⟨hq'_m, rfl, by simp [evalConfigAction]; omega,
                          by simp [evalConfigAction] at hL ⊢; omega,
                          ⟨h :: (R₀ ++ [none]), by simpa [evalConfigAction] using congrArg (h :: ·) hR_shift⟩,
                          by simpa [evalConfigAction] using hstep_cfg⟩
              · by_cases ho2 : op = 2
                · subst ho2; simp only [ho1, ↓reduceIte]
                  have hR_ne : ∃ r₀ R', R = r₀ :: R' ∧ ∃ R₁, R' = R₁ ++ List.replicate (t + 2) none := by
                    cases R₀ with
                    | nil =>
                        refine ⟨none, List.replicate (t + 2) none, ?_, [], by simp⟩
                        simpa [List.replicate_succ] using hR
                    | cons r₀ R₀' =>
                        refine ⟨r₀, R₀' ++ List.replicate (t + 3) none, by simpa using hR, R₀' ++ [none], ?_⟩
                        rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
                  rcases hR_ne with ⟨r₀, R', rfl, R₁, hR₁⟩
                  have hs2 : BinaryMachine.step p (q, L, h, r₀ :: R') = some (q', h :: L, r₀, R') := by
                    simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.right]
                  rw [hs2] at hstep_cfg
                  cases hsb : BinaryMachine.step p bmc with
                  | none => simp [hsb] at hstep_cfg
                  | some bmc1 =>
                      simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                      refine ⟨hq'_m, rfl, by simp [evalConfigAction]; omega, by simp [evalConfigAction]; omega,
                        ⟨R₁, hR₁⟩, by simpa [evalConfigAction] using hstep_cfg⟩
                · by_cases ho3 : op = 3
                  · subst ho3; simp only [ho1, ho2, ↓reduceIte]
                    have hs3 : BinaryMachine.step p (q, L, h, R) = some (q', L, none, R) := by
                      simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.write]
                    rw [hs3] at hstep_cfg
                    cases hsb : BinaryMachine.step p bmc with
                    | none => simp [hsb] at hstep_cfg
                    | some bmc1 =>
                        simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                        refine ⟨hq'_m, rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩,
                          by simpa [evalConfigAction] using hstep_cfg⟩
                  · by_cases ho4 : op = 4
                    · subst ho4; simp only [ho1, ho2, ho3, ↓reduceIte]
                      have hs4 : BinaryMachine.step p (q, L, h, R) = some (q', L, some false, R) := by
                        simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.write]
                      rw [hs4] at hstep_cfg
                      cases hsb : BinaryMachine.step p bmc with
                      | none => simp [hsb] at hstep_cfg
                      | some bmc1 =>
                          simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                          refine ⟨hq'_m, rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩,
                            by simpa [evalConfigAction] using hstep_cfg⟩
                    · by_cases ho5 : op = 5
                      · subst ho5; simp only [ho1, ho2, ho3, ho4, ↓reduceIte]
                        have hs5 : BinaryMachine.step p (q, L, h, R) = some (q', L, some true, R) := by
                          simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.write]
                        rw [hs5] at hstep_cfg
                        cases hsb : BinaryMachine.step p bmc with
                        | none => simp [hsb] at hstep_cfg
                        | some bmc1 =>
                            simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                            refine ⟨hq'_m, rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩,
                              by simpa [evalConfigAction] using hstep_cfg⟩
                      · simp only [ho1, ho2, ho3, ho4, ho5, ↓reduceIte]
                        have hsn : BinaryMachine.step p (q, L, h, R) = none := by
                          simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, ho1, ho2, ho3, ho4, ho5]
                        have hsn2 : BinaryMachine.step p bmc = none := by
                          rw [hsn] at hstep_cfg
                          cases hsb : BinaryMachine.step p bmc with
                          | none => rfl
                          | some _ => simp [hsb] at hstep_cfg
                        rw [hsn2]
                        refine ⟨by simp [evalConfigAction, hq_lt2, hq], rfl, rfl, hL_lt,
                          ⟨R₀ ++ [none], hR_shift⟩, by simpa [evalConfigAction, hq_lt2] using hcfg⟩
            · simp only [hq', ↓reduceDIte]
              have hsn : BinaryMachine.step p (q, L, h, R) = none := by simp [BinaryMachine.step, hlu, hq']
              have hsn2 : BinaryMachine.step p bmc = none := by
                rw [hsn] at hstep_cfg
                cases hsb : BinaryMachine.step p bmc with | none => rfl | some _ => simp [hsb] at hstep_cfg
              rw [hsn2]
              refine ⟨by simp [evalConfigAction, hq_lt2, hq], rfl, rfl, hL_lt,
                ⟨R₀ ++ [none], hR_shift⟩, by simpa [evalConfigAction, hq_lt2] using hcfg⟩
      rcases hstep_eq with ⟨hq1, hO1, hlen1, hL1, hR1, hcfg1⟩
      rw [Function.iterate_succ_apply]
      have hbr_succ : (BinaryMachine.boundedRun p (t + 1) bmc).1 =
          (BinaryMachine.boundedRun p t (match BinaryMachine.step p bmc with | some c' => c' | none => bmc)).1 := by
        rw [BinaryMachine.boundedRun_eq, BinaryMachine.boundedRun_eq]
        simp only [ClockedSearch.run]
        cases hsb : BinaryMachine.step p bmc with
        | none =>
            have hst : ∀ m, (ClockedSearch.run (BinaryMachine.step p) m bmc).1 = bmc := by
              intro m; induction m with | zero => rfl | succ m' ihm => simp [ClockedSearch.run, hsb]
            rw [hst t]
        | some c' => rfl
      rw [hbr_succ]
      have hih := ih st1 (match BinaryMachine.step p bmc with | some c' => c' | none => bmc) hq1 hO1 hL1 hR1 hcfg1
      refine ⟨hih.1, hih.2.1, hih.2.2.1.trans hlen1, hih.2.2.2.1, hih.2.2.2.2⟩

private theorem iter_sweepOut_blank_exact (Q : Nat) :
    ∀ (m : Nat) (L R Out : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol),
      R.length < m →
      Nat.iterate (fun s => evalConfigAction s.2.2.1 (transSweepOut Q s.1 s.2.2.1) s) m (Q + 1, L, h, R, Out) =
        (Q + 1, L, none, [], List.replicate R.length none ++ Out) := by
  intro m; induction m with
  | zero => intro _ _ _ _ hm; omega
  | succ m ih =>
      intro L R Out h hm
      rw [Function.iterate_succ_apply]
      have hne : ¬ Q + 1 = Q := by omega
      cases R with
      | nil =>
          have hst : evalConfigAction h (transSweepOut Q (Q + 1) h) (Q + 1, L, h, [], Out) =
              (Q + 1, L, none, [], Out) :=
            by
            simp [evalConfigAction, transSweepOut, hne]
          rw [hst]
          cases m with
          | zero => simp
          | succ m' => simpa using ih L [] Out none (by simp)
      | cons r₀ R' =>
          have hst : evalConfigAction h (transSweepOut Q (Q + 1) h) (Q + 1, L, h, r₀ :: R', Out) =
              (Q + 1, L, r₀, R', none :: Out) := by
            simp [evalConfigAction, transSweepOut, hne]
          rw [hst]
          have h1 := ih L R' (none :: Out) r₀ (by simpa using hm)
          rw [h1, List.length_cons, List.replicate_succ', List.append_assoc]; rfl

private theorem iter_sweepOut_copy (Q : Nat) (out : SLLWord) :
    ∀ (m : Nat) (L rest Out : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol) (R : List BinaryMachine.Symbol),
      h :: R = out.map some ++ none :: rest →
      R.length < m →
      Nat.iterate (fun s => evalConfigAction s.2.2.1 (transSweepOut Q s.1 s.2.2.1) s) m (Q, L, h, R, Out) =
        (Q + 1, L, none, [], List.replicate rest.length none ++ out.reverse.map some ++ Out) := by
  induction out with
  | nil =>
      intro m L rest Out h R hEq hm
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      cases m with
      | zero => omega
      | succ m' =>
          rw [Function.iterate_succ_apply]
          cases R with
          | nil =>
              have hst : evalConfigAction none (transSweepOut Q Q none) (Q, L, none, [], Out) =
                  (Q + 1, L, none, [], Out) := by simp [evalConfigAction, transSweepOut]
              rw [hst]
              cases m' with
              | zero => simp
              | succ m'' => simpa using iter_sweepOut_blank_exact Q (m'' + 1) L [] Out none (by simp)
          | cons r₀ rest' =>
              have hst : evalConfigAction none (transSweepOut Q Q none) (Q, L, none, r₀ :: rest', Out) =
                  (Q + 1, L, r₀, rest', none :: Out) := by simp [evalConfigAction, transSweepOut]
              rw [hst]
              have h1 := iter_sweepOut_blank_exact Q m' L rest' (none :: Out) r₀ (by simpa using hm)
              rw [h1, List.length_cons, List.replicate_succ', List.append_assoc]; simp
  | cons b bs ih =>
      intro m L rest Out h R hEq hm
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      cases m with
      | zero => omega
      | succ m' =>
          rw [Function.iterate_succ_apply]
          cases htail : bs.map some ++ none :: rest with
          | nil => simp at htail
          | cons r₀ R' =>
              have hst : evalConfigAction (some b) (transSweepOut Q Q (some b))
                  (Q, L, some b, r₀ :: R', Out) = (Q, L, r₀, R', some b :: Out) := by
                simp [evalConfigAction, transSweepOut]
              rw [hst]
              have hlen : R'.length < m' := by
                have := congrArg List.length htail; simp at this hm; omega
              have hrec := ih m' L rest (some b :: Out) r₀ R' htail.symm hlen
              simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrec

private theorem iter_clearLeft_exact (Q : Nat) :
    ∀ (m : Nat) (L R Out : List BinaryMachine.Symbol) (q : Nat),
      L.length ≤ m →
      Nat.iterate (fun s => evalConfigAction s.2.2.1 (transClearLeft Q s.1 s.2.2.1) s) m (q, L, none, R, Out) =
        (if m = 0 then q else 0, [], none, List.replicate L.length none ++ R, Out) := by
  intro m; induction m with
  | zero =>
      intro L R Out q hL
      have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp
  | succ m ih =>
      intro L R Out q hL
      rw [Function.iterate_succ_apply]
      cases L with
      | nil =>
          have hst : evalConfigAction none (transClearLeft Q q none) (q, [], none, R, Out) =
              (0, [], none, R, Out) := rfl
          rw [hst]
          have h1 := ih [] R Out 0 (by simp)
          cases m with
          | zero => simp [h1]
          | succ m' => simpa using h1
      | cons l₀ L' =>
          have hst : evalConfigAction none (transClearLeft Q q none) (q, l₀ :: L', none, R, Out) =
              (0, L', none, none :: R, Out) := rfl
          rw [hst]
          have h1 := ih L' (none :: R) Out 0 (by simpa using hL)
          rw [h1, List.length_cons, List.replicate_succ', List.append_assoc]
          cases m <;> rfl

private theorem iter_revOut_all (Q : Nat) :
    ∀ (m : Nat) (L R Out : List BinaryMachine.Symbol) (q : Nat),
      Out.length ≤ m →
      Nat.iterate (fun s => evalConfigAction s.2.2.1 (transRevOut Q s.1 s.2.2.1) s) m (q, L, none, R, Out) =
        (if m = 0 then q else 0, Out.reverse ++ L, none, R, []) := by
  intro m; induction m with
  | zero =>
      intro L R Out q hO
      have : Out = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp
  | succ m ih =>
      intro L R Out q hO
      rw [Function.iterate_succ_apply]
      cases Out with
      | nil =>
          have hst : evalConfigAction none (transRevOut Q q none) (q, L, none, R, []) =
              (0, L, none, R, []) := rfl
          rw [hst]
          have h1 := ih L R [] 0 (by simp)
          cases m with
          | zero => simp [h1]
          | succ m' => simpa using h1
      | cons o₀ Out' =>
          have hst : evalConfigAction none (transRevOut Q q none) (q, L, none, R, o₀ :: Out') =
              (0, o₀ :: L, none, R, Out') := rfl
          rw [hst]
          have h1 := ih (o₀ :: L) R Out' 0 (by simpa using hO)
          rw [h1, List.reverse_cons, List.append_assoc]
          cases m <;> rfl

private theorem readTapePrefix_eq_split :
    ∀ (xs : List BinaryMachine.Symbol), none ∈ xs →
      ∃ rest, xs = (readTapePrefix xs).map some ++ none :: rest
  | [], h => by simp at h
  | none :: rest, _ => ⟨rest, by simp [readTapePrefix]⟩
  | some b :: xs, h => by
      have hmem : none ∈ xs := by
        simp only [List.mem_cons] at h
        rcases h with h | h
        · cases h
        · exact h
      obtain ⟨rest, hr⟩ := readTapePrefix_eq_split xs hmem
      refine ⟨rest, ?_⟩
      simp only [readTapePrefix, List.map_cons, List.cons_append, List.cons.injEq, true_and]
      exact hr

private theorem getI_replicate_none (m i : Nat) :
    (List.replicate m (none : BinaryMachine.Symbol)).getI i = none := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => cases i with | zero => rfl | succ i => exact ih i

private theorem getI_append_replicate_none (xs : List BinaryMachine.Symbol) (m i : Nat) :
    (xs ++ List.replicate m none).getI i = xs.getI i := by
  induction xs generalizing i with
  | nil => exact getI_replicate_none m i
  | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i

private theorem listBlank_mk_append_replicate_none (xs : List BinaryMachine.Symbol) (m : Nat) :
    Turing.ListBlank.mk (xs ++ List.replicate m none) = Turing.ListBlank.mk xs := by
  apply Turing.ListBlank.ext; intro i
  simp only [Turing.ListBlank.nth_mk]
  exact getI_append_replicate_none xs m i

/-- Completeness (Lafont 2004, Theorem 2): every polynomial-time `BinaryMachine` transducer
function is computable in second-order Soft Linear Logic (`SLL2`). -/
theorem bmPolyTimeFn_to_inSLLComputable (F : SLLWord → SLLWord) (hF : BMPolyTimeFn F) :
    InSLLComputable F := by
  rcases hF with ⟨⟨p, c, d, hspec⟩⟩
  let Q := max 1 p.length
  let Qt := Q + 2
  let k := 2 * d + 4
  refine ⟨3 * d + 6, 2 * d + 5, bmProgramSLL p c d, bmProgramSLL_hasType p c d, fun w => ?_⟩
  let pw5 := promoteWordSLL (3 * d + 5) w
  have hpw5_cl : closedAt 0 pw5 = true := ht_cl0 (promoteWordSLL_hasType (3 * d + 5) w)
  let stepMR := configTrans Qt k (transMoveRight Qt)
  let stepML := configTrans Qt k (transMoveLeft Qt)
  let stepP0 := configTrans Qt k (transPushInput Qt false)
  let stepP1 := configTrans Qt k (transPushInput Qt true)
  let stepSC := configTrans Qt k (transSweepCopy Qt)
  let stepBM := configTrans Qt k (transBMStep p)
  let stepSS := configTrans Qt k (transStartSweep Q)
  let stepSW := configTrans Qt k (transSweepOut Q)
  let stepCL := configTrans Qt k (transClearLeft Qt)
  let stepRO := configTrans Qt k (transRevOut Qt)
  let c0 := SLLTerm.app (initRightPaddedConfig Qt (2 * c + 4) (d + 1)) pw5
  let c1 := SLLTerm.app (.app (iterConfig k stepMR) (.app (polyClockSLL (c + 2) (d + 1)) pw5)) c0
  let c2 := SLLTerm.app (.app (loadWordConfig stepP0 stepP1) (.app (derelictIter (3 * d + 5)) pw5)) c1
  let c3 := SLLTerm.app (.app (loadWordConfig stepSC stepSC) (.app (derelictIter (3 * d + 5)) pw5)) c2
  let c4 := SLLTerm.app (.app (loadWordConfig stepRO stepRO) (.app (derelictIter (3 * d + 5)) pw5)) c3
  let c5 := SLLTerm.app (.app (loadWordConfig stepML stepML) (.app (derelictIter (3 * d + 5)) pw5)) c4
  let c6 := SLLTerm.app (.app (iterConfig (2 * d + 2) stepBM) (.app (polyClockSLL c d) (.app (derelictIter 3) pw5))) c5
  let c7 := SLLTerm.app stepSS c6
  let c8 := SLLTerm.app (.app (iterConfig k stepSW) (.app (polyClockSLL (2 * c + 5) (d + 1)) pw5)) c7
  let c9 := SLLTerm.app (.app (iterConfig k stepCL) (.app (polyClockSLL (2 * c + 5) (d + 1)) pw5)) c8
  let c10 := SLLTerm.app (.app (iterConfig k stepRO) (.app (polyClockSLL (2 * c + 5) (d + 1)) pw5)) c9
  let bodyBM : SLLTerm := .app (extractOutputSLL Qt k)
    (.app (.app (iterConfig k stepRO) (.app (polyClockSLL (2 * c + 5) (d + 1)) (.var 9)))
      (.app (.app (iterConfig k stepCL) (.app (polyClockSLL (2 * c + 5) (d + 1)) (.var 8)))
        (.app (.app (iterConfig k stepSW) (.app (polyClockSLL (2 * c + 5) (d + 1)) (.var 7)))
          (.app stepSS
            (.app (.app (iterConfig (2 * d + 2) stepBM) (.app (polyClockSLL c d) (.app (derelictIter 3) (.var 6))))
              (.app (.app (loadWordConfig stepML stepML) (.app (derelictIter (3 * d + 5)) (.var 5)))
                (.app (.app (loadWordConfig stepRO stepRO) (.app (derelictIter (3 * d + 5)) (.var 4)))
                  (.app (.app (loadWordConfig stepSC stepSC) (.app (derelictIter (3 * d + 5)) (.var 3)))
                    (.app (.app (loadWordConfig stepP0 stepP1) (.app (derelictIter (3 * d + 5)) (.var 2)))
                      (.app (.app (iterConfig k stepMR) (.app (polyClockSLL (c + 2) (d + 1)) (.var 1)))
                        (.app (initRightPaddedConfig Qt (2 * c + 4) (d + 1)) (.var 0))))))))))))
  have hht_p := bmProgramSLL_hasType p c d
  cases hht_p with | lolliI hbm_b =>
  have hocc_bm : occCount 0 (.letBang 10 (.var 0) bodyBM) ≤ 1 := hasType_occCount_le_one hbm_b 0
  cases hbm_b with | multiplex _ _ _ hbm_inner =>
  have hred_top : ReducesTo (.app (bmProgramSLL p c d) (promoteWordSLL (3 * d + 6) w))
      (.app (extractOutputSLL Qt k) c10) := by
    have hcl_sub : ∀ {t : SLLTerm} {A : SLLTy}, HasType [] t A → ∀ σ, subst σ t = t := fun ht => ht_cl_subst ht
    have h1 : ReducesTo (.app (bmProgramSLL p c d) (.promote [] pw5))
        (.letBang 10 (.promote [] pw5) bodyBM) := by
      have hs : subst1 (.promote [] pw5) (.letBang 10 (.var 0) bodyBM) =
          .letBang 10 (.promote [] pw5) bodyBM := by
        simp [bodyBM, stepMR, stepML, stepP0, stepP1, stepSC, stepBM, stepSS, stepSW, stepCL, stepRO,
          subst1, subst, liftSubst,
          hcl_sub (extractOutputSLL_hasType Qt k), hcl_sub (iterConfig_hasType (configTrans_hasType Qt k (transRevOut
            Qt))),
          hcl_sub (iterConfig_hasType (configTrans_hasType Qt k (transClearLeft Qt))),
          hcl_sub (iterConfig_hasType (configTrans_hasType Qt k (transSweepOut Q))),
          hcl_sub (configTrans_hasType Qt k (transStartSweep Q)),
          hcl_sub (iterConfig_hasType (m := 2 * d + 2) (configTrans_hasType Qt k (transBMStep p))),
          hcl_sub (loadWordConfig_hasType (configTrans_hasType Qt k (transMoveLeft Qt)) (configTrans_hasType Qt k
            (transMoveLeft Qt))),
          hcl_sub (loadWordConfig_hasType (configTrans_hasType Qt k (transRevOut Qt)) (configTrans_hasType Qt k
            (transRevOut Qt))),
          hcl_sub (loadWordConfig_hasType (configTrans_hasType Qt k (transSweepCopy Qt)) (configTrans_hasType Qt k
            (transSweepCopy Qt))),
          hcl_sub (loadWordConfig_hasType (configTrans_hasType Qt k (transPushInput Qt false)) (configTrans_hasType Qt
            k (transPushInput Qt true))),
          hcl_sub (iterConfig_hasType (configTrans_hasType Qt k (transMoveRight Qt))),
          hcl_sub (initRightPaddedConfig_hasType Qt (2 * c + 4) (d + 1)),
          hcl_sub (polyClockSLL_hasType (2 * c + 5) (d + 1)), hcl_sub (polyClockSLL_hasType (c + 2) (d + 1)),
          hcl_sub (polyClockSLL_hasType c d), hcl_sub (derelictIter_hasType 3 (iterBang (3 * d + 2) WordSLL)),
          hcl_sub (derelictIter_hasType (3 * d + 5) WordSLL)]
      exact red_single (hs ▸ SLLStep.betaLam hocc_bm)
    refine red_trans h1 (red_single ?_)
    have hrb : reduceBang 10 [] pw5 bodyBM = .app (extractOutputSLL Qt k) c10 := by
      simp [bodyBM, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0,
        stepMR, stepML, stepP0, stepP1, stepSC, stepBM, stepSS, stepSW, stepCL, stepRO,
        reduceBang, wrapLetBangs, bangSubstMap, subst, cl0_rename hpw5_cl,
        hcl_sub (extractOutputSLL_hasType Qt k), hcl_sub (iterConfig_hasType (configTrans_hasType Qt k (transRevOut
          Qt))),
        hcl_sub (iterConfig_hasType (configTrans_hasType Qt k (transClearLeft Qt))),
        hcl_sub (iterConfig_hasType (configTrans_hasType Qt k (transSweepOut Q))),
        hcl_sub (configTrans_hasType Qt k (transStartSweep Q)),
        hcl_sub (iterConfig_hasType (m := 2 * d + 2) (configTrans_hasType Qt k (transBMStep p))),
        hcl_sub (loadWordConfig_hasType (configTrans_hasType Qt k (transMoveLeft Qt)) (configTrans_hasType Qt k
          (transMoveLeft Qt))),
        hcl_sub (loadWordConfig_hasType (configTrans_hasType Qt k (transRevOut Qt)) (configTrans_hasType Qt k
          (transRevOut Qt))),
        hcl_sub (loadWordConfig_hasType (configTrans_hasType Qt k (transSweepCopy Qt)) (configTrans_hasType Qt k
          (transSweepCopy Qt))),
        hcl_sub (loadWordConfig_hasType (configTrans_hasType Qt k (transPushInput Qt false)) (configTrans_hasType Qt k
          (transPushInput Qt true))),
        hcl_sub (iterConfig_hasType (configTrans_hasType Qt k (transMoveRight Qt))),
        hcl_sub (initRightPaddedConfig_hasType Qt (2 * c + 4) (d + 1)),
        hcl_sub (polyClockSLL_hasType (2 * c + 5) (d + 1)), hcl_sub (polyClockSLL_hasType (c + 2) (d + 1)),
        hcl_sub (polyClockSLL_hasType c d), hcl_sub (derelictIter_hasType 3 (iterBang (3 * d + 2) WordSLL)),
        hcl_sub (derelictIter_hasType (3 * d + 5) WordSLL)]
    have hbb := SLLStep.betaBang (r := 10) (args := []) (v := pw5) (u := bodyBM)
      (fun i _ => hasType_occCount_le_one hbm_inner i) hpw5_cl
    rwa [hrb] at hbb
  have hpw5_ht : HasType [] pw5 (iterBang (3 * d + 5) WordSLL) := promoteWordSLL_hasType (3 * d + 5) w
  have hd35 : 3 * (d + 1) + 2 = 3 * d + 5 := by omega
  have hd24 : 2 * (d + 1) + 2 = k := by omega
  have hpw5_ht' : HasType [] pw5 (iterBang (3 * (d + 1) + 2) WordSLL) := by rwa [hd35]
  have hderw_ht : HasType [] (.app (derelictIter (3 * d + 5)) pw5) WordSLL :=
    ht_app (derelictIter_hasType (3 * d + 5) WordSLL) hpw5_ht
  have hclk_pad_ht : HasType [] (.app (polyClockSLL (c + 2) (d + 1)) pw5) (NatSLL k) := by
    have h := ht_app (polyClockSLL_hasType (c + 2) (d + 1)) hpw5_ht'; rwa [hd24] at h
  have hclk_sw_ht : HasType [] (.app (polyClockSLL (2 * c + 5) (d + 1)) pw5) (NatSLL k) := by
    have h := ht_app (polyClockSLL_hasType (2 * c + 5) (d + 1)) hpw5_ht'; rwa [hd24] at h
  have hclk_sim_ht : HasType [] (.app (polyClockSLL c d) (.app (derelictIter 3) pw5)) (NatSLL (2 * d + 2)) := by
    have h3 : HasType [] pw5 (iterBang 3 (iterBang (3 * d + 2) WordSLL)) := by
      rw [iterBang_add, show 3 + (3 * d + 2) = 3 * d + 5 by omega]; exact hpw5_ht
    exact ht_app (polyClockSLL_hasType c d) (ht_app (derelictIter_hasType 3 (iterBang (3 * d + 2) WordSLL)) h3)
  have hc0_ht : HasType [] c0 (ConfigSLL Qt k) := by
    have h := ht_app (initRightPaddedConfig_hasType Qt (2 * c + 4) (d + 1)) hpw5_ht'; rwa [hd24] at h
  have hc1_ht : HasType [] c1 (ConfigSLL Qt k) :=
    ht_app (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transMoveRight Qt))) hclk_pad_ht) hc0_ht
  have hc2_ht : HasType [] c2 (ConfigSLL Qt k) :=
    ht_app (ht_app (loadWordConfig_hasType (configTrans_hasType Qt k (transPushInput Qt false))
      (configTrans_hasType Qt k (transPushInput Qt true))) hderw_ht) hc1_ht
  have hc3_ht : HasType [] c3 (ConfigSLL Qt k) :=
    ht_app (ht_app (loadWordConfig_hasType (configTrans_hasType Qt k (transSweepCopy Qt))
      (configTrans_hasType Qt k (transSweepCopy Qt))) hderw_ht) hc2_ht
  have hc4_ht : HasType [] c4 (ConfigSLL Qt k) :=
    ht_app (ht_app (loadWordConfig_hasType (configTrans_hasType Qt k (transRevOut Qt))
      (configTrans_hasType Qt k (transRevOut Qt))) hderw_ht) hc3_ht
  have hc5_ht : HasType [] c5 (ConfigSLL Qt k) :=
    ht_app (ht_app (loadWordConfig_hasType (configTrans_hasType Qt k (transMoveLeft Qt))
      (configTrans_hasType Qt k (transMoveLeft Qt))) hderw_ht) hc4_ht
  have hc6_ht : HasType [] c6 (ConfigSLL Qt k) :=
    ht_app (ht_app (iterConfig_hasType (m := 2 * d + 2) (configTrans_hasType Qt k (transBMStep p))) hclk_sim_ht) hc5_ht
  have hc7_ht : HasType [] c7 (ConfigSLL Qt k) := ht_app (configTrans_hasType Qt k (transStartSweep Q)) hc6_ht
  have hc8_ht : HasType [] c8 (ConfigSLL Qt k) :=
    ht_app (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transSweepOut Q))) hclk_sw_ht) hc7_ht
  have hc9_ht : HasType [] c9 (ConfigSLL Qt k) :=
    ht_app (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transClearLeft Qt))) hclk_sw_ht) hc8_ht
  have hc10_ht : HasType [] c10 (ConfigSLL Qt k) :=
    ht_app (ht_app (iterConfig_hasType (configTrans_hasType Qt k (transRevOut Qt))) hclk_sw_ht) hc9_ht
  -- Arithmetic sizes
  let X := (w.length + 1) ^ d
  have hX_pos : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  let N_sim := c * X
  let N_pad := (c + 2) * (w.length + 1) ^ (d + 1)
  let M_sw := (2 * c + 5) * (w.length + 1) ^ (d + 1)
  have hN_pad_ge : N_sim + w.length + 2 ≤ N_pad := by
    have h1 : (w.length + 1) ^ (d + 1) = X * (w.length + 1) := Nat.pow_succ _ _
    have h2 : N_pad = c * (X * (w.length + 1)) + 2 * (X * (w.length + 1)) := by
      dsimp only [N_pad]; rw [h1, Nat.add_mul]
    have h3 : c * X ≤ c * (X * (w.length + 1)) := Nat.mul_le_mul_left c (Nat.le_mul_of_pos_right X (by omega))
    have h4 : w.length + 1 ≤ X * (w.length + 1) := Nat.le_mul_of_pos_left _ hX_pos
    omega
  have hM_sw_ge : 2 * N_pad + 1 ≤ M_sw := by
    have h1 : 1 ≤ (w.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp only [M_sw, N_pad]; nlinarith
  have h0_lt : 0 < max 1 Qt := by dsimp only [Qt]; omega
  -- Phase 0: initRightPaddedConfig
  have hr_c0 : RepresentsConfig Qt k (0, [], none, List.replicate (N_pad + N_pad) none, []) c0 := by
    have h := initRightPaddedConfig_represents Qt (2 * c + 4) (d + 1) w
    have hmul : (2 * c + 4) * (w.length + 1) ^ (d + 1) = N_pad + N_pad := by dsimp only [N_pad]; ring
    rw [hd35, hd24, hmul] at h; exact h
  have hc0_cl : closedAt 0 c0 = true := ht_cl0 hc0_ht
  -- Phase 1: moveRight × N_pad
  have hr_c1 : RepresentsConfig Qt k (0, List.replicate N_pad none, none, List.replicate N_pad none, []) c1 := by
    have hclk : RepresentsNat k N_pad (.app (polyClockSLL (c + 2) (d + 1)) pw5) := by
      have h := polyClockSLL_represents (c + 2) (d + 1) w
      rwa [hd35, hd24] at h
    have hclk_cl : closedAt 0 (.app (polyClockSLL (c + 2) (d + 1)) pw5) = true := ht_cl0 hclk_pad_ht
    have h1 := iterConfig_represents (stepFn := fun st => evalConfigAction st.2.2.1 (transMoveRight Qt st.1 st.2.2.1)
      st)
      (configTrans_hasType Qt k (transMoveRight Qt)) hclk_cl hc0_cl hclk hr_c0
      (fun j c' _ hc' => by
        let fMR : ConfigState → ConfigState := fun st => evalConfigAction st.2.2.1 (transMoveRight Qt st.1 st.2.2.1) st
        have hst : (Nat.iterate fMR j (0, [], none, List.replicate (N_pad + N_pad) none, [])).1 < max 1 Qt := by
          cases j with
          | zero => exact h0_lt
          | succ j' =>
              rw [Function.iterate_succ_apply']
              rcases Nat.iterate fMR j' (0, [], none, List.replicate (N_pad + N_pad) none, []) with ⟨q', L', h', R', O'⟩
              cases R' <;> simp [fMR, evalConfigAction, transMoveRight, h0_lt]
        rw [Function.iterate_succ_apply']
        exact configTrans_represents (transMoveRight Qt) hst hc')
    have hst1 := iter_moveRight_blanks Qt N_pad 0 N_pad
    simp only [Nat.zero_add] at hst1
    exact hst1 ▸ h1
  have hc1_cl : closedAt 0 c1 = true := ht_cl0 hc1_ht
  -- Helper: loadWordConfig on derelictIter (3 * d + 5) pw5
  have hder_w : ReducesTo (.app (derelictIter (3 * d + 5)) pw5) (encodeWordSLL w) :=
    derelictIter_promoteWord_red w (3 * d + 5)
  -- Phase 2-5: load `w` onto `head :: R` in forward order
  have hc2_cl : closedAt 0 c2 = true := ht_cl0 hc2_ht
  have hc3_cl : closedAt 0 c3 = true := ht_cl0 hc3_ht
  have hc4_cl : closedAt 0 c4 = true := ht_cl0 hc4_ht
  have hc5_cl : closedAt 0 c5 = true := ht_cl0 hc5_ht
  have hload_all : ∃ (h_in : BinaryMachine.Symbol) (R_in : List BinaryMachine.Symbol),
      RepresentsConfig Qt k (0, List.replicate (N_pad - w.length) none, h_in, R_in, []) c5 ∧
      (N_pad - w.length) + R_in.length = 2 * N_pad ∧
      (∃ R₀, R_in = R₀ ++ List.replicate N_pad none) ∧
      BinaryMachine.toConfig (0, List.replicate (N_pad - w.length) none, h_in, R_in) =
        BinaryMachine.toConfig (BinaryMachine.initial w) := by
    have h2_raw : RepresentsConfig Qt k
        (w.foldl (fun st b => evalConfigAction st.2.2.1 (transPushInput Qt b st.1 st.2.2.1) st)
          (0, List.replicate N_pad none, none, List.replicate N_pad none, [])) c2 := by
      have hfn_eq : (fun st b => evalConfigAction st.2.2.1 (transPushInput Qt b st.1 st.2.2.1) st) =
          (fun st b => if b then evalConfigAction st.2.2.1 (transPushInput Qt true st.1 st.2.2.1) st
            else evalConfigAction st.2.2.1 (transPushInput Qt false st.1 st.2.2.1) st) := by
        funext st b; cases b <;> rfl
      rw [hfn_eq]
      refine representsConfig_back (red_appL (red_appR hder_w)) ?_
      exact loadWordConfig_represents w (configTrans_hasType Qt k (transPushInput Qt false))
        (configTrans_hasType Qt k (transPushInput Qt true)) hc1_cl hr_c1 h0_lt
        (fun s c' hqs hc' => configTrans_represents (transPushInput Qt false) hqs hc')
        (fun s c' hqs hc' => configTrans_represents (transPushInput Qt true) hqs hc')
        (fun ⟨_, Ls, _, _, _⟩ _ => by cases Ls <;> simp [evalConfigAction, transPushInput, h0_lt])
        (fun ⟨_, Ls, _, _, _⟩ _ => by cases Ls <;> simp [evalConfigAction, transPushInput, h0_lt])
    have h2_eq := foldl_pushInput Qt w N_pad N_pad [] none (by omega)
    simp only [List.nil_append] at h2_eq
    rw [h2_eq] at h2_raw
    cases hw : w with
    | nil =>
        subst hw
        simp only [List.reverse_nil, List.length_nil, Nat.sub_zero] at h2_raw ⊢
        have h3 : RepresentsConfig Qt k (0, List.replicate N_pad none, none, List.replicate N_pad none, []) c3 := by
          refine representsConfig_back (red_appL (red_appR hder_w)) ?_
          simpa using loadWordConfig_represents [] (configTrans_hasType Qt k (transSweepCopy Qt))
            (configTrans_hasType Qt k (transSweepCopy Qt)) hc2_cl h2_raw h0_lt
            (fun s c' hqs hc' => configTrans_represents (transSweepCopy Qt) hqs hc')
            (fun s c' hqs hc' => configTrans_represents (transSweepCopy Qt) hqs hc')
            (fun ⟨_, _, _, Rs, _⟩ _ => by cases Rs <;> simp [evalConfigAction, transSweepCopy, h0_lt])
            (fun ⟨_, _, _, Rs, _⟩ _ => by cases Rs <;> simp [evalConfigAction, transSweepCopy, h0_lt])
        have h4 : RepresentsConfig Qt k (0, List.replicate N_pad none, none, List.replicate N_pad none, []) c4 := by
          refine representsConfig_back (red_appL (red_appR hder_w)) ?_
          simpa using loadWordConfig_represents [] (configTrans_hasType Qt k (transRevOut Qt))
            (configTrans_hasType Qt k (transRevOut Qt)) hc3_cl h3 h0_lt
            (fun s c' hqs hc' => configTrans_represents (transRevOut Qt) hqs hc')
            (fun s c' hqs hc' => configTrans_represents (transRevOut Qt) hqs hc')
            (fun ⟨_, _, _, _, Os⟩ _ => by cases Os <;> simp [evalConfigAction, transRevOut, h0_lt])
            (fun ⟨_, _, _, _, Os⟩ _ => by cases Os <;> simp [evalConfigAction, transRevOut, h0_lt])
        have h5 : RepresentsConfig Qt k (0, List.replicate N_pad none, none, List.replicate N_pad none, []) c5 := by
          refine representsConfig_back (red_appL (red_appR hder_w)) ?_
          simpa using loadWordConfig_represents [] (configTrans_hasType Qt k (transMoveLeft Qt))
            (configTrans_hasType Qt k (transMoveLeft Qt)) hc4_cl h4 h0_lt
            (fun s c' hqs hc' => configTrans_represents (transMoveLeft Qt) hqs hc')
            (fun s c' hqs hc' => configTrans_represents (transMoveLeft Qt) hqs hc')
            (fun ⟨_, Ls, _, _, _⟩ _ => by cases Ls <;> simp [evalConfigAction, transMoveLeft, h0_lt])
            (fun ⟨_, Ls, _, _, _⟩ _ => by cases Ls <;> simp [evalConfigAction, transMoveLeft, h0_lt])
        have hlb_rep : ∀ m, Turing.ListBlank.mk (List.replicate m (none : BinaryMachine.Symbol)) =
            Turing.ListBlank.mk [] := fun m => by simpa using listBlank_mk_append_replicate_none [] m
        refine ⟨none, List.replicate N_pad none, h5, by simp; omega, ⟨[], by simp⟩, ?_⟩
        simp [BinaryMachine.toConfig, BinaryMachine.initial, BinaryMachine.toTape, hlb_rep]
    | cons b₀ ws =>
        subst hw
        have hrev_ne : (b₀ :: ws).reverse ≠ [] := by simp
        cases hrv : (b₀ :: ws).reverse with
        | nil => exact False.elim (hrev_ne hrv)
        | cons bLast revTail =>
            rw [hrv] at h2_raw
            have hw_eq : (b₀ :: ws) = revTail.reverse ++ [bLast] := by
              have := congrArg List.reverse hrv; simpa using this
            have hlen_rt : (b₀ :: ws).length = (revTail.map some).length + 1 := by
              have := congrArg List.length hrv; simp at this ⊢; omega
            have hR_ne : (none :: List.replicate N_pad none : List BinaryMachine.Symbol) ≠ [] := by simp
            have h3_raw : RepresentsConfig Qt k
                ((b₀ :: ws).foldl (fun st _ => evalConfigAction st.2.2.1 (transSweepCopy Qt st.1 st.2.2.1) st)
                  (0, List.replicate (N_pad - (b₀ :: ws).length) none, some bLast,
                    revTail.map some ++ (none :: List.replicate N_pad none), [])) c3 := by
              refine representsConfig_back (red_appL (red_appR hder_w)) ?_
              have h := loadWordConfig_represents (b₀ :: ws) (configTrans_hasType Qt k (transSweepCopy Qt))
                (configTrans_hasType Qt k (transSweepCopy Qt)) hc2_cl
                (by simpa [List.append_assoc] using h2_raw) h0_lt
                (fun s c' hqs hc' => configTrans_represents (transSweepCopy Qt) hqs hc')
                (fun s c' hqs hc' => configTrans_represents (transSweepCopy Qt) hqs hc')
                (fun ⟨_, _, _, Rs, _⟩ _ => by cases Rs <;> simp [evalConfigAction, transSweepCopy, h0_lt])
                (fun ⟨_, _, _, Rs, _⟩ _ => by cases Rs <;> simp [evalConfigAction, transSweepCopy, h0_lt])
              simpa [ite_self] using h
            have h3_eq := foldl_sweepCopy_word Qt (b₀ :: ws) (revTail.map some)
              (List.replicate (N_pad - (b₀ :: ws).length) none) (none :: List.replicate N_pad none) [] (some bLast)
              hlen_rt hR_ne
            rw [h3_eq] at h3_raw
            have hmap_rev : (some bLast :: revTail.map some).reverse = (b₀ :: ws).map some := by
              rw [List.reverse_cons, ← List.map_reverse, ← List.map_singleton, ← List.map_append, ← hw_eq]
            simp only [List.head?_cons, Option.getD_some, List.tail_cons, List.append_nil, hmap_rev] at h3_raw
            have h4_raw : RepresentsConfig Qt k
                ((b₀ :: ws).foldl (fun st _ => evalConfigAction st.2.2.1 (transRevOut Qt st.1 st.2.2.1) st)
                  (0, List.replicate (N_pad - (b₀ :: ws).length) none, none, List.replicate N_pad none,
                    (b₀ :: ws).map some ++ [])) c4 := by
              refine representsConfig_back (red_appL (red_appR hder_w)) ?_
              have h := loadWordConfig_represents (b₀ :: ws) (configTrans_hasType Qt k (transRevOut Qt))
                (configTrans_hasType Qt k (transRevOut Qt)) hc3_cl
                (by simpa using h3_raw) h0_lt
                (fun s c' hqs hc' => configTrans_represents (transRevOut Qt) hqs hc')
                (fun s c' hqs hc' => configTrans_represents (transRevOut Qt) hqs hc')
                (fun ⟨_, _, _, _, Os⟩ _ => by cases Os <;> simp [evalConfigAction, transRevOut, h0_lt])
                (fun ⟨_, _, _, _, Os⟩ _ => by cases Os <;> simp [evalConfigAction, transRevOut, h0_lt])
              simpa [ite_self] using h
            have h4_eq := foldl_revOut_exact Qt ((b₀ :: ws).map some)
              (List.replicate (N_pad - (b₀ :: ws).length) none) (List.replicate N_pad none) [] none (b₀ :: ws) (by simp)
            rw [h4_eq] at h4_raw
            have h5_raw : RepresentsConfig Qt k
                ((b₀ :: ws).foldl (fun st _ => evalConfigAction st.2.2.1 (transMoveLeft Qt st.1 st.2.2.1) st)
                  (0, ((b₀ :: ws).map some).reverse ++ List.replicate (N_pad - (b₀ :: ws).length) none, none,
                    List.replicate N_pad none, [])) c5 := by
              refine representsConfig_back (red_appL (red_appR hder_w)) ?_
              have h := loadWordConfig_represents (b₀ :: ws) (configTrans_hasType Qt k (transMoveLeft Qt))
                (configTrans_hasType Qt k (transMoveLeft Qt)) hc4_cl h4_raw h0_lt
                (fun s c' hqs hc' => configTrans_represents (transMoveLeft Qt) hqs hc')
                (fun s c' hqs hc' => configTrans_represents (transMoveLeft Qt) hqs hc')
                (fun ⟨_, Ls, _, _, _⟩ _ => by cases Ls <;> simp [evalConfigAction, transMoveLeft, h0_lt])
                (fun ⟨_, Ls, _, _, _⟩ _ => by cases Ls <;> simp [evalConfigAction, transMoveLeft, h0_lt])
              simpa [ite_self] using h
            have h5_eq := foldl_moveLeft_exact Qt ((b₀ :: ws).map some).reverse
              (List.replicate (N_pad - (b₀ :: ws).length) none) (List.replicate N_pad none) none (b₀ :: ws) (by simp)
            rw [h5_eq] at h5_raw
            simp only [List.reverse_reverse, List.map_cons] at h5_raw
            have hN_ge_len : ws.length + 1 ≤ N_pad := by
              have : (b₀ :: ws).length ≤ N_pad := by omega
              simpa using this
            refine ⟨some b₀, ws.map some ++ none :: List.replicate N_pad none, h5_raw,
              by simp; omega, ⟨ws.map some ++ [none], by simp [List.append_assoc]⟩, ?_⟩
            have hL0 : Turing.ListBlank.mk (List.replicate (N_pad - (ws.length + 1)) (none : BinaryMachine.Symbol)) =
                Turing.ListBlank.mk [] := by simpa using listBlank_mk_append_replicate_none [] (N_pad - (ws.length + 1))
            have hR0 : Turing.ListBlank.mk (ws.map some ++ none :: List.replicate N_pad none) =
                Turing.ListBlank.mk (ws.map some) := by
              simpa [List.replicate_succ] using listBlank_mk_append_replicate_none (ws.map some) (N_pad + 1)
            simp [BinaryMachine.toConfig, BinaryMachine.initial, BinaryMachine.toTape, hL0, hR0]
  rcases hload_all with ⟨h_in, R_in, hr_c5, hlen_in, ⟨R₀_in, hR_in⟩, hcfg_in⟩
  -- Phase 6: BM simulation × N_sim
  have hder3_red : ReducesTo (.app (derelictIter 3) pw5) (promoteWordSLL (3 * d + 2) w) := by
    have hpw_eq : pw5 = promoteClosed 3 (promoteWordSLL (3 * d + 2) w) := by
      have h3 : 3 + (3 * d + 2) = 3 * d + 5 := by omega
      simpa [pw5, h3] using promoteWordSLL_add 3 (3 * d + 2) w
    rw [hpw_eq]
    exact derelictIter_promoteClosed_red (ht_cl0 (promoteWordSLL_hasType (3 * d + 2) w)) 3
  have hclk_sim_cl : closedAt 0 (.app (polyClockSLL c d) (promoteWordSLL (3 * d + 2) w)) = true := by
    simp [closedAt, ht_cl0 (polyClockSLL_hasType c d), ht_cl0 (promoteWordSLL_hasType (3 * d + 2) w)]
  let st_sim := Nat.iterate (fun s => evalConfigAction s.2.2.1 (transBMStep p s.1 s.2.2.1) s)
    N_sim (0, List.replicate (N_pad - w.length) none, h_in, R_in, [])
  have hbm_all := bmStep_simulates p N_sim
    (0, List.replicate (N_pad - w.length) none, h_in, R_in, []) (BinaryMachine.initial w)
    (by omega) rfl (by simp; omega)
    ⟨R₀_in ++ List.replicate (N_pad - (N_sim + 2)) none, by
      rw [hR_in, List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel (by omega)]⟩ hcfg_in
  have hr_c6 : RepresentsConfig Qt k st_sim c6 := by
    refine representsConfig_back (red_appL (red_appR (red_appR hder3_red))) ?_
    refine iterConfig_represents (stepFn := fun s => evalConfigAction s.2.2.1 (transBMStep p s.1 s.2.2.1) s)
      (configTrans_hasType Qt k (transBMStep p)) hclk_sim_cl hc5_cl (polyClockSLL_represents c d w) hr_c5 ?_
    intro j c' hj hc'
    have hbm_j := bmStep_simulates p j
      (0, List.replicate (N_pad - w.length) none, h_in, R_in, []) (BinaryMachine.initial w)
      (by omega) rfl (by simp; omega)
      ⟨R₀_in ++ List.replicate (N_pad - (j + 2)) none, by
        rw [hR_in, List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel (by omega)]⟩ hcfg_in
    rw [Function.iterate_succ_apply']
    exact configTrans_represents (transBMStep p) (Nat.lt_of_lt_of_le hbm_j.1 (by omega)) hc'
  have hc6_cl : closedAt 0 c6 = true := ht_cl0 hc6_ht
  -- Extract output word `F w` from `st_sim`
  rcases hbm_all with ⟨hq_sim, hO_sim, hlen_sim, ⟨R₀_sim, hR_sim⟩, hcfg_sim⟩
  have htw_eq : tapeWord (st_sim.2.1, st_sim.2.2.1, st_sim.2.2.2.1) = F w := by
    have hhw := hspec w
    unfold evalTransducer haltWordOutput at hhw
    have htw1 := tapeWord_of_toConfig_eq hcfg_sim
    cases hih : isHaltConfig p (BinaryMachine.boundedRun p N_sim (BinaryMachine.initial w)).1 with
    | false => simp [N_sim, X, hih] at hhw
    | true =>
        simp only [N_sim, X, hih, ↓reduceIte, Option.some.injEq] at hhw
        exact htw1.trans hhw
  have hmem_none : none ∈ st_sim.2.2.1 :: st_sim.2.2.2.1 := by
    rw [hR_sim]; simp [List.replicate_succ]
  obtain ⟨rest_sw, hsplit_sw⟩ := readTapePrefix_eq_split (st_sim.2.2.1 :: st_sim.2.2.2.1) hmem_none
  have hrtp : readTapePrefix (st_sim.2.2.1 :: st_sim.2.2.2.1) = F w := htw_eq
  rw [hrtp] at hsplit_sw
  -- Phase 7: startSweep
  have hr_c7 : RepresentsConfig Qt k (Q, st_sim.2.1, st_sim.2.2.1, st_sim.2.2.2.1, []) c7 := by
    have h := configTrans_represents (transStartSweep Q) (Nat.lt_of_lt_of_le hq_sim (by omega)) hr_c6
    have heq : evalConfigAction st_sim.2.2.1 (transStartSweep Q st_sim.1 st_sim.2.2.1) st_sim =
        (Q, st_sim.2.1, st_sim.2.2.1, st_sim.2.2.2.1, []) := by
      change (Q, st_sim.2.1, st_sim.2.2.1, st_sim.2.2.2.1, st_sim.2.2.2.2) = _
      rw [hO_sim]
    exact heq ▸ h
  have hc7_cl : closedAt 0 c7 = true := ht_cl0 hc7_ht
  -- Clock for phases 8, 9, 10
  have hclk_sw : RepresentsNat k M_sw (.app (polyClockSLL (2 * c + 5) (d + 1)) pw5) := by
    have h := polyClockSLL_represents (2 * c + 5) (d + 1) w
    rwa [hd35, hd24] at h
  have hclk_sw_cl : closedAt 0 (.app (polyClockSLL (2 * c + 5) (d + 1)) pw5) = true := ht_cl0 hclk_sw_ht
  -- Phase 8: sweepOut × M_sw
  have hsim_sum : st_sim.2.1.length + st_sim.2.2.2.1.length = 2 * N_pad := by
    dsimp only at hlen_sim
    rw [List.length_replicate] at hlen_sim
    exact hlen_sim.trans hlen_in
  have hR_lt : st_sim.2.2.2.1.length < M_sw := by omega
  have hr_c8 : RepresentsConfig Qt k
      (Q + 1, st_sim.2.1, none, [], List.replicate rest_sw.length none ++ (F w).reverse.map some) c8 := by
    let fSW : ConfigState → ConfigState := fun s => evalConfigAction s.2.2.1 (transSweepOut Q s.1 s.2.2.1) s
    have h1 := iterConfig_represents (stepFn := fSW)
      (configTrans_hasType Qt k (transSweepOut Q)) hclk_sw_cl hc7_cl hclk_sw hr_c7
      (fun j c' _ hc' => by
        have hqj : (Nat.iterate fSW j (Q, st_sim.2.1, st_sim.2.2.1, st_sim.2.2.2.1, [])).1 < max 1 Qt := by
          cases j with
          | zero => simp only [Function.iterate_zero_apply]; dsimp only [Qt]; omega
          | succ j' =>
              rw [Function.iterate_succ_apply']
              rcases Nat.iterate fSW j' (Q, st_sim.2.1, st_sim.2.2.1, st_sim.2.2.2.1, []) with ⟨q', L', h', R', O'⟩
              dsimp only [fSW, transSweepOut]
              split_ifs
              · cases h' <;> cases R' <;> simp [evalConfigAction, Qt]
              · cases R' <;> simp [evalConfigAction, Qt]
        rw [Function.iterate_succ_apply']
        exact configTrans_represents (transSweepOut Q) hqj hc')
    have hsw := iter_sweepOut_copy Q (F w) M_sw st_sim.2.1 rest_sw [] st_sim.2.2.1 st_sim.2.2.2.1 hsplit_sw hR_lt
    simp only [List.append_nil] at hsw
    exact hsw ▸ h1
  have hc8_cl : closedAt 0 c8 = true := ht_cl0 hc8_ht
  -- Phase 9: clearLeft × M_sw
  have hL_le : st_sim.2.1.length ≤ M_sw := by omega
  have hr_c9 : RepresentsConfig Qt k
      (0, [], none, List.replicate st_sim.2.1.length none,
        List.replicate rest_sw.length none ++ (F w).reverse.map some) c9 := by
    let fCL : ConfigState → ConfigState := fun s => evalConfigAction s.2.2.1 (transClearLeft Qt s.1 s.2.2.1) s
    have h1 := iterConfig_represents (stepFn := fCL)
      (configTrans_hasType Qt k (transClearLeft Qt)) hclk_sw_cl hc8_cl hclk_sw hr_c8
      (fun j c' _ hc' => by
        have hqj : (Nat.iterate fCL j
            (Q + 1, st_sim.2.1, none, [], List.replicate rest_sw.length none ++ (F w).reverse.map some)).1 < max 1 Qt :=
              by
          cases j with
          | zero => simp only [Function.iterate_zero_apply]; dsimp only [Qt]; omega
          | succ j' =>
              rw [Function.iterate_succ_apply']
              rcases Nat.iterate fCL j' (Q + 1, st_sim.2.1, none, [],
                List.replicate rest_sw.length none ++ (F w).reverse.map some) with ⟨q', L', h', R', O'⟩
              cases L' <;> simp [fCL, evalConfigAction, transClearLeft, h0_lt]
        rw [Function.iterate_succ_apply']
        exact configTrans_represents (transClearLeft Qt) hqj hc')
    have hcl := iter_clearLeft_exact Qt M_sw st_sim.2.1 [] (List.replicate rest_sw.length none ++
      (F w).reverse.map some) (Q + 1) hL_le
    simp only [show M_sw ≠ 0 by omega, ↓reduceIte, List.append_nil] at hcl
    exact hcl ▸ h1
  have hc9_cl : closedAt 0 c9 = true := ht_cl0 hc9_ht
  -- Phase 10: revOut × M_sw
  have hOut_le : (List.replicate rest_sw.length none ++ (F w).reverse.map some).length ≤ M_sw := by
    have hlen_sp := congrArg List.length hsplit_sw
    simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate,
      List.length_reverse] at hlen_sp ⊢
    omega
  have hr_c10 : RepresentsConfig Qt k
      (0, (F w).map some ++ List.replicate rest_sw.length none, none, List.replicate st_sim.2.1.length none, []) c10 :=
        by
    let fRO : ConfigState → ConfigState := fun s => evalConfigAction s.2.2.1 (transRevOut Qt s.1 s.2.2.1) s
    have h1 := iterConfig_represents (stepFn := fRO)
      (configTrans_hasType Qt k (transRevOut Qt)) hclk_sw_cl hc9_cl hclk_sw hr_c9
      (fun j c' _ hc' => by
        have hqj : (Nat.iterate fRO j
            (0, [], none, List.replicate st_sim.2.1.length none,
              List.replicate rest_sw.length none ++ (F w).reverse.map some)).1 < max 1 Qt := by
          cases j with
          | zero => exact h0_lt
          | succ j' =>
              rw [Function.iterate_succ_apply']
              rcases Nat.iterate fRO j' (0, [], none, List.replicate st_sim.2.1.length none,
                List.replicate rest_sw.length none ++ (F w).reverse.map some) with ⟨q', L', h', R', O'⟩
              cases O' <;> simp [fRO, evalConfigAction, transRevOut, h0_lt]
        rw [Function.iterate_succ_apply']
        exact configTrans_represents (transRevOut Qt) hqj hc')
    have hro := iter_revOut_all Qt M_sw [] (List.replicate st_sim.2.1.length none)
      (List.replicate rest_sw.length none ++ (F w).reverse.map some) 0 hOut_le
    simp only [show M_sw ≠ 0 by omega, ↓reduceIte, List.append_nil, List.reverse_append,
      ← List.map_reverse, List.reverse_reverse, List.reverse_replicate] at hro
    exact hro ▸ h1
  -- Connect top-level normalization to `extractOutputSLL_decode`
  have hht_top : HasType [] (.app (bmProgramSLL p c d) (promoteWordSLL (3 * d + 6) w)) (WordSLLAt (2 * d + 5)) :=
    ht_app (bmProgramSLL_hasType p c d) (promoteWordSLL_hasType (3 * d + 6) w)
  have hnorm_eq : sllNormalize (.app (bmProgramSLL p c d) (promoteWordSLL (3 * d + 6) w)) =
      sllNormalize (.app (extractOutputSLL Qt k) c10) := by
    rcases hred_top with ⟨ns1, hns1⟩
    obtain ⟨⟨ns2, _, hns2⟩, hnf2⟩ := sllNormalize_spec (.app (extractOutputSLL Qt k) c10)
    exact sllNormalize_eq_of_steps hht_top (sllSteps_trans hns1 hns2) hnf2
  rw [hnorm_eq]
  exact extractOutputSLL_decode hc10_ht h0_lt hr_c10

/-! ## Section 2: Lafont's Exact Substructural Characterization (`SLL2 = FP`) -/

/-- **Lafont's Exact Substructural Characterization of Polynomial Time (`SLL2 = FP`,
Lafont 2004, Theoretical Computer Science 318, Theorems 1–2):**
A binary word function `F : SLLWord → SLLWord` is computable by a closed second-order Soft Linear
Logic (`SLL2`) proof term if and only if it is computable in deterministic polynomial time by a
physical `BinaryMachine` (`BMPolyTimeFn F`). -/
theorem lafont_soft_linear_logic_iff_fp (F : SLLWord → SLLWord) :
    InSLLComputable F ↔ BMPolyTimeFn F :=
  ⟨inSLLComputable_to_bmPolyTimeFn F, bmPolyTimeFn_to_inSLLComputable F⟩

/-- **Combined Lafont (2004) `SLL2 = FP` Synthesis Theorem:**
1. Exact characterization `InSLLComputable F ↔ BMPolyTimeFn F` (zero clocks, zero numbers, zero
   recursion combinators — polynomial time arises purely from linear typing plus soft promotion
   and rank-bounded multiplexing);
2. Universal polynomial strong normalization bound for every fixed `SLL2` program applied to a
   `d`-fold promoted Church binary word;
3. Digging exponential obstruction: restoring full Linear Logic digging `dig : !A ⊸ !!A` breaks
   box-depth stratification and yields `2 ^ n` reduction steps from `O(n)` constructors. -/
theorem lafont_sll2_fp_synthesis :
    (∀ F : SLLWord → SLLWord, InSLLComputable F ↔ BMPolyTimeFn F) ∧
    (∀ (P : SLLTerm) (m : Nat),
      ∃ C : Nat, ∀ (w : SLLWord) (t' : SLLTerm) (n : Nat),
        SLLSteps (.app P (promoteWordSLL m w)) n t' →
          n ≤ C * (w.length + 1) ^ (3 * Nat.max (boxDepth P) (m + 1))) ∧
    (∀ n : Nat,
      HasTypeDig [] (digExpTerm n) .one ∧
        digTermSize (digExpTerm n) = 13 * n + 7 ∧
        digBoxDepth (digExpTerm n) = 1 ∧
        digMaxRank (digExpTerm n) ≤ 2 ∧
        ∃ k : Nat, 2 ^ n ≤ k ∧ SLLDigSteps (digExpTerm n) k .unitVal) :=
  ⟨lafont_soft_linear_logic_iff_fp,
   fun P m => by
     obtain ⟨C, hC⟩ := sllPotential_promoted_poly P m
     exact ⟨C, fun w t' n hs => Nat.le_trans (sll_strong_normalization_bound hs).1 (hC w)⟩,
   digging_yields_exponential_blowup⟩

end PNP.SoftLinearLogic
