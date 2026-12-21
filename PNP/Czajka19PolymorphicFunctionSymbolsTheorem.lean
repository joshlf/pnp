/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Czajka19SystemFomegaBetaSNCore
import PNP.Czajka19ExtendedIRewritingCore
import PNP.Czajka19GirardCandidatesSNTheorem
import PNP.PolymorphicHOTermSNCzajka19Atlas
import PNP.Czajka19ComparisonCandidatesCore

/-!
# Czajka & Kop (2019) Polymorphic Functional Systems, Reduction Pairs, and Rule Removal

This module formalizes Polymorphic Functional Systems (PFSs), type and symbol interpretations into
extended System F_omega, safety criteria, reduction pairs, rule removal, calculation rules for
interpretation terms, and the complete heterogeneous `foldl` termination proof of Lukasz Czajka and
Cynthia Kop, *"Polymorphic Higher-Order Termination"* (*FSCD 2019*, LIPIcs Vol. 131, Art. 12,
pp. 12:1-12:18, `doi:10.4230/LIPIcs.FSCD.2019.12`; extended version `arXiv:1904.09859`, Sections 3,
5, 6, and Appendix A.3), built strictly over `PNP.Huet80AbstractRewritingCore`, the System F_omega
foundation, and `PNP.Czajka19ComparisonCandidatesCore` with zero Mathlib imports.

## Contents

1. **Section 1 (Polymorphic Functional Systems, Definitions 3.1-3.6 and Lemma 3.2):**
   Multi-binder constructors (`mkForalls`, `mkArrs`, `mkTLams`, `mkLams`, `mkTApps`, `mkApps`),
   `upTySubstN`/`upTmSubstN`, `PFSSig`, `IsPFSPreterm`/`IsPFSTerm` (**Lemma 3.2**), `PFSReplacement`,
   typed contexts `PFSContext`, `PFSRewriteRules`, `PFSStep`, and `PFS`.
2. **Section 2 (Interpretations, Safety, Reduction Pairs, and Rule Removal, Sections 5-6):**
   `TyConMap`/`interpTyCon` (**Lemma 5.3**), `SymMap`/`interpTerm` (**Lemmas 5.5-5.6**),
   `PFSGe`/`PFSGt`, safety (`IsSafeFor`, `IsSafeAt`, `IsSafeSymMap`, **Lemma 5.11**), strict
   monotonicity (**Lemma 5.12**), reduction pair soundness (**Theorem 5.13**), and constructive rule
   removal equivalence (**Theorem 6.1**).
3. **Section 3 (Calculation Rules and Flatten Distribution, Section 6 and Appendix A.3):**
   Canonical flattening spines `exists_flatten_closedElim`, algebraic laws (**Lemma 6.3**),
   `lift`/`flatten` calculation rules (**Lemma 6.4**), monotonicity/increase laws (**Lemma 6.5**),
   and `flatten` distribution over `plus` and `mult`.
4. **Section 4 (Heterogeneous `foldl` Termination Proof, Examples 3.7, 5.14, 6.2, and 6.6):**
   Exact heterogeneous `foldl` PFS signature, two-stage safe interpretations via Lemma 5.11, strict
   orientation across both stages, and full `Huet80.Noetherian` termination via Theorems 5.13 & 6.1.
-/

set_option autoImplicit false

namespace PNP.Czajka19PolymorphicFunctionSymbolsTheorem

open PNP.Huet80AbstractRewritingCore
open PNP.Czajka19SystemFomegaBetaSNCore
open PNP.Czajka19ExtendedIRewritingCore
open PNP.Czajka19GirardCandidatesSNTheorem
open PNP.PolymorphicHOTermSNCzajka19Atlas
open PNP.Czajka19ComparisonCandidatesCore

/-! ## Section 1: Polymorphic Functional Systems (Definitions 3.1-3.6 and Lemma 3.2) -/

/-- Build a curried universal type `forall (k_1) ... forall (k_n). body`. -/
def mkForalls {S : TySig} : List Kind -> TyCon S -> TyCon S
  | [], body => body
  | k :: ks, body => .tforall k (mkForalls ks body)

/-- Build a curried function type `a_1 -> ... -> a_k -> ret`. -/
def mkArrs {S : TySig} : List (TyCon S) -> TyCon S -> TyCon S
  | [], ret => ret
  | a :: rest, ret => .tarr a (mkArrs rest ret)

/-- Build nested type abstractions `Lambda (k_1) ... Lambda (k_n). body`. -/
def mkTLams {S : TySig} {F : TermSig S} : List Kind -> Preterm S F -> Preterm S F
  | [], body => body
  | k :: ks, body => .tlam k (mkTLams ks body)

/-- Build nested term abstractions `lam (a_1) ... lam (a_k). body`. -/
def mkLams {S : TySig} {F : TermSig S} : List (TyCon S) -> Preterm S F -> Preterm S F
  | [], body => body
  | a :: rest, body => .lam a (mkLams rest body)

/-- Apply a list of type arguments left-to-right to a preterm. -/
def mkTApps {S : TySig} {F : TermSig S} : Preterm S F -> List (TyCon S) -> Preterm S F
  | t, [] => t
  | t, ty :: rest => mkTApps (.tapp t ty) rest

/-- Apply a list of term arguments left-to-right to a preterm. -/
def mkApps {S : TySig} {F : TermSig S} : Preterm S F -> List (Preterm S F) -> Preterm S F
  | t, [] => t
  | t, u :: rest => mkApps (.app t u) rest

/-- Apply a list of type arguments left-to-right to a quotient term. -/
def mkFTApps {S : TySig} {F : TermSig S} : FTerm S F -> List (TyCon S) -> FTerm S F
  | t, [] => t
  | t, ty :: rest => mkFTApps (FTerm.tapp t ty) rest

/-- Apply a list of term arguments left-to-right to a quotient term. -/
def mkFApps {S : TySig} {F : TermSig S} : FTerm S F -> List (FTerm S F) -> FTerm S F
  | t, [] => t
  | t, u :: rest => mkFApps (FTerm.app t u) rest

/-- Lift a parallel type substitution under `n` type binders. -/
def upTySubstN {S : TySig} : Nat -> (Nat -> TyCon S) -> (Nat -> TyCon S)
  | 0, sigma => sigma
  | n + 1, sigma => upTySubstN n (upTySubst sigma)

/-- Lift a parallel term substitution under `n` term binders. -/
def upTmSubstN {S : TySig} {F : TermSig S} : Nat -> (Nat -> Preterm S F) -> (Nat -> Preterm S F)
  | 0, gamma => gamma
  | n + 1, gamma => upTmSubstN n (upTmSubst gamma)

/-- Prepend a list of type constructors left-to-right onto `sigma` (matching `mkForalls` order). -/
def consTys {S : TySig} : List (TyCon S) -> (Nat -> TyCon S) -> (Nat -> TyCon S)
  | [], sigma => sigma
  | ty :: rest, sigma => consTys rest (consTy ty sigma)

/-- Prepend a list of term arguments left-to-right onto `gamma` (matching `mkLams` order). -/
def consTms {S : TySig} {F : TermSig S} : List (Preterm S F) -> (Nat -> Preterm S F) -> (Nat -> Preterm S F)
  | [], gamma => gamma
  | u :: rest, gamma => consTms rest (consTm u gamma)

/-- Shift all free term variables in a preterm upward by `n`. -/
def tmShiftN {S : TySig} {F : TermSig S} (n : Nat) (t : Preterm S F) : Preterm S F := tmRename (fun i => i + n) t

/-- Shift all free term variables in a quotient term upward by `n`. -/
def ftermTmShiftN {S : TySig} {F : TermSig S} (n : Nat) (t : FTerm S F) : FTerm S F :=
  Quotient.lift (fun p => FTerm.mk (tmShiftN n p))
    (fun _ _ h => Quotient.sound (pretermEquiv_tmRename (fun i => i + n) h)) t

/-- `upTySubstN n` commutes with a single `upTySubst`. -/
theorem upTySubstN_succ_right {S : TySig} :
    forall (n : Nat) (sigma : Nat -> TyCon S), upTySubstN (n + 1) sigma = upTySubst (upTySubstN n sigma)
  | 0, _ => rfl
  | n + 1, sigma => upTySubstN_succ_right n (upTySubst sigma)

/-- `upTmSubstN n` commutes with a single `upTmSubst`. -/
theorem upTmSubstN_succ_right {S : TySig} {F : TermSig S} :
    forall (n : Nat) (gamma : Nat -> Preterm S F), upTmSubstN (n + 1) gamma = upTmSubst (upTmSubstN n gamma)
  | 0, _ => rfl
  | n + 1, gamma => upTmSubstN_succ_right n (upTmSubst gamma)

/-- Lifting the identity type substitution `TyCon.tvar` any number of times yields `TyCon.tvar`. -/
theorem upTySubstN_var {S : TySig} : forall n : Nat, upTySubstN (S := S) n TyCon.tvar = TyCon.tvar
  | 0 => rfl
  | n + 1 => by simp only [upTySubstN, upTySubst_var, upTySubstN_var n]

/-- Lifting the identity term substitution `Preterm.var` any number of times yields `Preterm.var`. -/
theorem upTmSubstN_var {S : TySig} {F : TermSig S} :
    forall n : Nat, upTmSubstN (S := S) (F := F) n Preterm.var = Preterm.var
  | 0 => rfl
  | n + 1 => by simp only [upTmSubstN, upTmSubst_var, upTmSubstN_var n]

/-- Composing two `upTySubstN n` substitutions distributes inside `upTySubstN n`. -/
theorem upTySubstN_comp {S : TySig} :
    forall (n : Nat) (s1 s2 : Nat -> TyCon S),
      (fun i => tySubst (upTySubstN n s1) (upTySubstN n s2 i)) = upTySubstN n (fun i => tySubst s1 (s2 i))
  | 0, _, _ => rfl
  | n + 1, s1, s2 => by
      simp only [upTySubstN]; rw [upTySubstN_comp n (upTySubst s1) (upTySubst s2)]
      congr 1; funext i; cases i with
      | zero => rfl | succ j => simp only [upTySubst, tyShift, tySubst_tyRename, tyRename_tySubst]

/-- Composing two `upTmSubstN n` substitutions distributes inside `upTmSubstN n`. -/
theorem upTmSubstN_comp {S : TySig} {F : TermSig S} :
    forall (n : Nat) (g1 g2 : Nat -> Preterm S F),
      (fun i => tmSubst (upTmSubstN n g1) (upTmSubstN n g2 i)) = upTmSubstN n (fun i => tmSubst g1 (g2 i))
  | 0, _, _ => rfl
  | n + 1, g1, g2 => by
      simp only [upTmSubstN]; rw [upTmSubstN_comp n (upTmSubst g1) (upTmSubst g2)]
      congr 1; funext i; cases i with
      | zero => rfl | succ j => simp only [upTmSubst, tmShift, tmSubst_tmRename, tmRename_tmSubst]

/-- `tySubst` distributes over `mkArrs`. -/
theorem tySubst_mkArrs {S : TySig} (sigma : Nat -> TyCon S) :
    forall (tys : List (TyCon S)) (ret : TyCon S),
      tySubst sigma (mkArrs tys ret) = mkArrs (tys.map (tySubst sigma)) (tySubst sigma ret)
  | [], _ => rfl
  | _ :: rest, ret => by simp only [mkArrs, List.map, tySubst, tySubst_mkArrs sigma rest ret]

/-- `tySubst` distributes over `mkForalls`. -/
theorem tySubst_mkForalls {S : TySig} :
    forall (ks : List Kind) (sigma : Nat -> TyCon S) (body : TyCon S),
      tySubst sigma (mkForalls ks body) = mkForalls ks (tySubst (upTySubstN ks.length sigma) body)
  | [], _, _ => rfl
  | _ :: ks, sigma, body => by
      simp only [mkForalls, tySubst, List.length_cons]; rw [tySubst_mkForalls ks (upTySubst sigma) body, upTySubstN]

/-- `tmTySubst` distributes over `mkTLams`. -/
theorem tmTySubst_mkTLams {S : TySig} {F : TermSig S} :
    forall (ks : List Kind) (sigma : Nat -> TyCon S) (body : Preterm S F),
      tmTySubst sigma (mkTLams ks body) = mkTLams ks (tmTySubst (upTySubstN ks.length sigma) body)
  | [], _, _ => rfl
  | _ :: ks, sigma, body => by
      simp only [mkTLams, tmTySubst, List.length_cons]; rw [tmTySubst_mkTLams ks (upTySubst sigma) body, upTySubstN]

/-- `tmTySubst` distributes over `mkLams`. -/
theorem tmTySubst_mkLams {S : TySig} {F : TermSig S} (sigma : Nat -> TyCon S) :
    forall (tys : List (TyCon S)) (body : Preterm S F),
      tmTySubst sigma (mkLams tys body) = mkLams (tys.map (tySubst sigma)) (tmTySubst sigma body)
  | [], _ => rfl
  | _ :: rest, body => by simp only [mkLams, List.map, tmTySubst, tmTySubst_mkLams sigma rest body]

/-- `tmSubst` distributes over `mkLams`. -/
theorem tmSubst_mkLams {S : TySig} {F : TermSig S} :
    forall (tys : List (TyCon S)) (gamma : Nat -> Preterm S F) (body : Preterm S F),
      tmSubst gamma (mkLams tys body) = mkLams tys (tmSubst (upTmSubstN tys.length gamma) body)
  | [], _, _ => rfl
  | _ :: rest, gamma, body => by
      simp only [mkLams, tmSubst, List.length_cons]; rw [tmSubst_mkLams rest (upTmSubst gamma) body, upTmSubstN]

/-- `mkFTApps` on `FTerm.mk` agrees with `FTerm.mk` on `mkTApps`. -/
theorem mkFTApps_mk {S : TySig} {F : TermSig S} :
    forall (tys : List (TyCon S)) (t : Preterm S F), mkFTApps (FTerm.mk t) tys = FTerm.mk (mkTApps t tys)
  | [], _ => rfl
  | _ :: rest, t => mkFTApps_mk rest (.tapp t _)

/-- `mkFApps` on `FTerm.mk` agrees with `FTerm.mk` on `mkApps`. -/
theorem mkFApps_mk {S : TySig} {F : TermSig S} :
    forall (args : List (Preterm S F)) (t : Preterm S F),
      mkFApps (FTerm.mk t) (args.map FTerm.mk) = FTerm.mk (mkApps t args)
  | [], _ => rfl
  | _ :: rest, t => mkFApps_mk rest (.app t _)

/-- `IStepStar` commutes with `mkFTApps`. -/
theorem istepStar_mkFTApps {x y : ITerm} (h : IStepStar x y) :
    forall (tys : List ITy), IStepStar (mkFTApps x tys) (mkFTApps y tys)
  | [] => h
  | ty :: rest => istepStar_mkFTApps (istepStar_tappL ty h) rest

/-- `IStepStar` commutes with `mkFApps`. -/
theorem istepStar_mkFApps {x y : ITerm} (h : IStepStar x y) :
    forall (args : List ITerm), IStepStar (mkFApps x args) (mkFApps y args)
  | [] => h
  | u :: rest => istepStar_mkFApps (istepStar_appL u h) rest

/-- Multi-step type beta-reduction of `mkTLams` applied to a list of type arguments `tys`. -/
theorem istepStar_mkTLams_mkTApps :
    forall (ks : List Kind) (tys : List ITy) (sigma : Nat -> ITy) (body : IPreterm),
      tys.length = ks.length ->
      IStepStar (FTerm.mk (mkTApps (mkTLams ks (tmTySubst (upTySubstN ks.length sigma) body)) tys))
        (FTerm.mk (tmTySubst (consTys tys sigma) body))
  | [], [], _, _, _ => RedStar.refl _
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | k :: ks, ty :: tys, sigma, body, hlen => by
      have hsub : tmTySubst1 (mkTLams ks (tmTySubst (upTySubstN ks.length (upTySubst sigma)) body)) ty =
          mkTLams ks (tmTySubst (upTySubstN ks.length (consTy ty sigma)) body) := by
        unfold tmTySubst1; rw [tmTySubst_mkTLams, tmTySubst_comp, upTySubstN_comp]
        congr 3; funext i; cases i with | zero => rfl | succ j => exact tySubst1_tyShift (sigma j) ty
      have hstep : IStep (FTerm.tapp (FTerm.tlam k
            (FTerm.mk (mkTLams ks (tmTySubst (upTySubstN ks.length (upTySubst sigma)) body)))) ty)
          (FTerm.mk (mkTLams ks (tmTySubst (upTySubstN ks.length (consTy ty sigma)) body))) := by
        rw [<- hsub]; exact istep_betaTy k _ ty
      rw [<- mkFTApps_mk]
      exact RedStar.trans (istepStar_mkFTApps (RedStar.single hstep) tys)
        (by rw [mkFTApps_mk]; exact istepStar_mkTLams_mkTApps ks tys (consTy ty sigma) body (Nat.succ.inj hlen))

/-- Multi-step term beta-reduction of `mkLams (preTys ++ postTys)` applied to `args` matching
`preTys`, leaving `postTys` bound around the substituted body. -/
theorem istepStar_mkLams_mkApps :
    forall (preTys postTys : List ITy) (args : List IPreterm)
      (gamma : Nat -> IPreterm) (body : IPreterm),
      args.length = preTys.length ->
      IStepStar (FTerm.mk (mkApps (mkLams (preTys ++ postTys)
          (tmSubst (upTmSubstN (preTys.length + postTys.length) gamma) body)) args))
        (FTerm.mk (mkLams postTys (tmSubst (upTmSubstN postTys.length (consTms args gamma)) body)))
  | [], _, [], _, _, _ => by
      simp only [List.nil_append, List.length_nil, Nat.zero_add, mkApps, consTms]; exact RedStar.refl _
  | [], _, _ :: _, _, _, h => by cases h
  | _ :: _, _, [], _, _, h => by cases h
  | a :: preTys, postTys, u :: args, gamma, body, hlen => by
      have hsub : tmSubst1 (mkLams (preTys ++ postTys)
            (tmSubst (upTmSubstN (preTys.length + postTys.length) (upTmSubst gamma)) body)) u =
          mkLams (preTys ++ postTys)
            (tmSubst (upTmSubstN (preTys.length + postTys.length) (consTm u gamma)) body) := by
        unfold tmSubst1; rw [tmSubst_mkLams, List.length_append, tmSubst_comp, upTmSubstN_comp]
        congr 3; funext i; cases i with | zero => rfl | succ j => exact tmSubst1_tmShift (gamma j) u
      have hlen_eq : (a :: preTys).length + postTys.length = (preTys.length + postTys.length) + 1 := by
        simp only [List.length_cons]; omega
      rw [hlen_eq, upTmSubstN]
      have hstep : IStep (FTerm.app (FTerm.lam a (FTerm.mk (mkLams (preTys ++ postTys)
            (tmSubst (upTmSubstN (preTys.length + postTys.length) (upTmSubst gamma)) body)))) (FTerm.mk u))
          (FTerm.mk (mkLams (preTys ++ postTys)
            (tmSubst (upTmSubstN (preTys.length + postTys.length) (consTm u gamma)) body))) := by
        rw [<- hsub]; exact istep_betaTm a _ (FTerm.mk u)
      have hlift : IStepStar (FTerm.mk (mkApps (.app (.lam a (mkLams (preTys ++ postTys)
            (tmSubst (upTmSubstN (preTys.length + postTys.length) (upTmSubst gamma)) body))) u) args))
          (FTerm.mk (mkApps (mkLams (preTys ++ postTys)
            (tmSubst (upTmSubstN (preTys.length + postTys.length) (consTm u gamma)) body)) args)) := by
        rw [<- mkFApps_mk, <- mkFApps_mk]; exact istepStar_mkFApps (RedStar.single hstep) (args.map FTerm.mk)
      exact RedStar.trans hlift (istepStar_mkLams_mkApps preTys postTys args (consTm u gamma) body (Nat.succ.inj hlen))

/-- Kinding introduction for `mkForalls`. -/
theorem hasKind_mkForalls {S : TySig} :
    forall (ks Delta : List Kind) {body : TyCon S},
      HasKind S (ks.reverse ++ Delta) body .star -> HasKind S Delta (mkForalls ks body) .star
  | [], _, _, h => h
  | k :: ks, Delta, body, h => by
      rw [List.reverse_cons, List.append_assoc] at h
      exact HasKind.tforall (hasKind_mkForalls ks (k :: Delta) h)

/-- Kinding introduction for `mkArrs`. -/
theorem hasKind_mkArrs {S : TySig} {Delta : List Kind} :
    forall (tys : List (TyCon S)) {ret : TyCon S},
      (forall ty, List.Mem ty tys -> HasKind S Delta ty .star) ->
      HasKind S Delta ret .star -> HasKind S Delta (mkArrs tys ret) .star
  | [], _, _, hret => hret
  | a :: rest, _, hall, hret =>
      HasKind.tarr (hall a List.mem_cons_self)
        (hasKind_mkArrs rest (fun ty hm => hall ty (List.mem_cons_of_mem a hm)) hret)

/-- **Definition 3.1 (PFS Function Symbol Signature, Czajka & Kop 2019, Section 3):** Each function
symbol `f` has a closed polymorphic curried type `forall (a_1 : k_1)...(a_n : k_n). s_1 -> ... ->
s_k -> tau` whose return type `tau` is a type atom. -/
structure PFSSig (S : TySig) : Type 1 where
  -- Carrier type of PFS function symbols.
  Sym : Type
  -- List of bound type parameter kinds `[k_1, ..., k_n]` for each symbol.
  tyArgKinds : Sym -> List Kind
  -- List of term argument types `[s_1, ..., s_k]` (under `tyArgKinds.reverse`) for each symbol.
  tmArgTypes : Sym -> List (TyCon S)
  -- Return type `tau` (under `tyArgKinds.reverse`) for each symbol.
  retType : Sym -> TyCon S
  -- Requirement of Definition 3.1 that every symbol's return type is a type atom.
  retType_atom : forall f : Sym, IsTypeAtom (retType f)
  -- Every term argument type has kind `*` under `(tyArgKinds f).reverse`.
  tmArgTypes_kind : forall (f : Sym) (ty : TyCon S),
    List.Mem ty (tmArgTypes f) -> HasKind S (tyArgKinds f).reverse ty .star
  -- The return type has kind `*` under `(tyArgKinds f).reverse`.
  retType_kind : forall f : Sym, HasKind S (tyArgKinds f).reverse (retType f) .star

/-- Convert a `PFSSig S` into an underlying System F_omega `TermSig S`. -/
def PFSSig.toTermSig {S : TySig} (P : PFSSig S) : TermSig S where
  Sym := P.Sym
  typeOf f := mkForalls (P.tyArgKinds f) (mkArrs (P.tmArgTypes f) (P.retType f))
  typeOf_kind f :=
    hasKind_mkForalls (P.tyArgKinds f) [] (by
      rw [List.append_nil]
      exact hasKind_mkArrs (P.tmArgTypes f) (P.tmArgTypes_kind f) (P.retType_kind f))

/-- Convenience builder `f_{tys}(args)` for a function symbol applied to type and term spines. -/
def pfsApp {S : TySig} (P : PFSSig S) (f : P.Sym)
    (tys : List (TyCon S)) (args : List (Preterm S P.toTermSig)) : Preterm S P.toTermSig :=
  mkApps (mkTApps (.const f) tys) args

/-- Strip a pure type-application spine rooted at a function symbol constant. -/
def stripTApps {S : TySig} {F : TermSig S} : Preterm S F -> Option (Prod F.Sym (List (TyCon S)))
  | .const f => some (f, [])
  | .tapp s ty => (stripTApps s).map (fun p => (p.1, p.2 ++ [ty]))
  | _ => none

/-- Strip a function-headed application spine `f rho_1 ... rho_n u_1 ... u_m`. -/
def stripApps {S : TySig} {F : TermSig S} :
    Preterm S F -> Option (Prod F.Sym (Prod (List (TyCon S)) (List (Preterm S F))))
  | .app s u => (stripApps s).map (fun p => (p.1, (p.2.1, p.2.2 ++ [u])))
  | s => (stripTApps s).map (fun p => (p.1, (p.2, [])))

/-- **Definition 3.1 (PFS Preterm Restriction):** Every term application `s . u` has head `s = f rho_1 ... rho_n u_1
... u_m` with `n = (P.tyArgKinds f).length` and `m < (P.tmArgTypes f).length`. -/
def IsPFSPreterm {S : TySig} (P : PFSSig S) : Preterm S P.toTermSig -> Prop
  | .var _ => True
  | .const _ => True
  | .lam _ b => IsPFSPreterm P b
  | .tlam _ b => IsPFSPreterm P b
  | .tapp s _ => IsPFSPreterm P s
  | .app s u =>
      IsPFSPreterm P s /\ IsPFSPreterm P u /\
      exists f tys args, stripApps s = some (f, (tys, args)) /\
        tys.length = (P.tyArgKinds f).length /\ args.length < (P.tmArgTypes f).length

/-- Quotient PFS term predicate (Definition 3.1). -/
def IsPFSTerm {S : TySig} (P : PFSSig S) (t : FTerm S P.toTermSig) : Prop :=
  exists p, t = FTerm.mk p /\ IsPFSPreterm P p

/-- Helper: `stripTApps` is invariant in symbol and type-argument count under term/type ops. -/
theorem stripTApps_tmSubst {S : TySig} {F : TermSig S} (gamma : Nat -> Preterm S F) :
    forall {s : Preterm S F} {f : F.Sym} {tys : List (TyCon S)},
      stripTApps s = some (f, tys) -> stripTApps (tmSubst gamma s) = some (f, tys)
  | .const _, _, _, h => h
  | .tapp s ty, _, _, h => by
      simp only [stripTApps] at h; simp only [tmSubst, stripTApps]
      cases hs : stripTApps s with
      | none => rw [hs] at h; cases h
      | some _ => rw [hs] at h; rw [stripTApps_tmSubst gamma hs]; exact h
  | .var _, _, _, h | .lam _ _, _, _, h | .tlam _ _, _, _, h | .app _ _, _, _, h => by cases h

/-- `stripApps` preserves the head symbol and spine lengths under parallel term substitution. -/
theorem stripApps_tmSubst {S : TySig} {F : TermSig S} (gamma : Nat -> Preterm S F) :
    forall {s : Preterm S F} {f : F.Sym} {tys : List (TyCon S)} {args : List (Preterm S F)},
      stripApps s = some (f, (tys, args)) ->
      stripApps (tmSubst gamma s) = some (f, (tys, args.map (tmSubst gamma)))
  | .app s u, _, _, _, h => by
      simp only [stripApps] at h; simp only [tmSubst, stripApps]
      cases hs : stripApps s with
      | none => rw [hs] at h; cases h
      | some _ =>
          rw [hs] at h; cases Option.some.inj h
          rw [stripApps_tmSubst gamma hs]; simp only [Option.map, List.map_append, List.map]
  | .const _, _, _, _, h => by simp only [stripApps, stripTApps, Option.map] at h; cases Option.some.inj h; rfl
  | .tapp s ty, _, _, _, h => by
      simp only [stripApps] at h; simp only [tmSubst, stripApps]
      cases hs : stripTApps (.tapp s ty) with
      | none => rw [hs] at h; cases h
      | some _ =>
          rw [hs] at h; cases Option.some.inj h
          have hs' := stripTApps_tmSubst gamma hs; simp only [tmSubst] at hs'; rw [hs']; rfl
  | .var _, _, _, _, h | .lam _ _, _, _, _, h | .tlam _ _, _, _, _, h => by cases h

/-- `stripTApps` preserves symbol and type-argument length under parallel type substitution. -/
theorem stripTApps_tmTySubst {S : TySig} {F : TermSig S} (omega : Nat -> TyCon S) :
    forall {s : Preterm S F} {f : F.Sym} {tys : List (TyCon S)},
      stripTApps s = some (f, tys) ->
      stripTApps (tmTySubst omega s) = some (f, tys.map (tySubst omega))
  | .const _, _, _, h => by simp only [stripTApps] at h; cases Option.some.inj h; rfl
  | .tapp s ty, _, _, h => by
      simp only [stripTApps] at h; simp only [tmTySubst, stripTApps]
      cases hs : stripTApps s with
      | none => rw [hs] at h; cases h
      | some _ =>
          rw [hs] at h; cases Option.some.inj h
          rw [stripTApps_tmTySubst omega hs]; simp only [Option.map, List.map_append, List.map]
  | .var _, _, _, h | .lam _ _, _, _, h | .tlam _ _, _, _, h | .app _ _, _, _, h => by cases h

/-- `stripApps` preserves symbol and spine lengths under parallel type substitution. -/
theorem stripApps_tmTySubst {S : TySig} {F : TermSig S} (omega : Nat -> TyCon S) :
    forall {s : Preterm S F} {f : F.Sym} {tys : List (TyCon S)} {args : List (Preterm S F)},
      stripApps s = some (f, (tys, args)) ->
      stripApps (tmTySubst omega s) = some (f, (tys.map (tySubst omega), args.map (tmTySubst omega)))
  | .app s u, _, _, _, h => by
      simp only [stripApps] at h; simp only [tmTySubst, stripApps]
      cases hs : stripApps s with
      | none => rw [hs] at h; cases h
      | some _ =>
          rw [hs] at h; cases Option.some.inj h
          rw [stripApps_tmTySubst omega hs]; simp only [Option.map, List.map_append, List.map]
  | .const _, _, _, _, h => by simp only [stripApps, stripTApps, Option.map] at h; cases Option.some.inj h; rfl
  | .tapp s ty, _, _, _, h => by
      simp only [stripApps] at h; simp only [tmTySubst, stripApps]
      cases hs : stripTApps (.tapp s ty) with
      | none => rw [hs] at h; cases h
      | some _ =>
          rw [hs] at h; cases Option.some.inj h
          have hs' := stripTApps_tmTySubst omega hs; simp only [tmTySubst] at hs'; rw [hs']; rfl
  | .var _, _, _, _, h | .lam _ _, _, _, _, h | .tlam _ _, _, _, _, h => by cases h

/-- Renaming term variables preserves `IsPFSPreterm`. -/
theorem isPFSPreterm_tmRename {S : TySig} {P : PFSSig S} {t : Preterm S P.toTermSig} :
    forall (rho : Nat -> Nat), IsPFSPreterm P t -> IsPFSPreterm P (tmRename rho t) := by
  induction t with
  | var _ | const _ => intro _ _; trivial
  | lam _ _ ih => intro rho h; exact ih (upRen rho) h
  | tlam _ _ ih | tapp _ _ ih => intro rho h; exact ih rho h
  | app s _ ih1 ih2 =>
      intro rho h; refine And.intro (ih1 rho h.1) (And.intro (ih2 rho h.2.1) ?_)
      cases h.2.2 with | intro f hf => cases hf with | intro tys htys => cases htys with | intro args hargs =>
        have hren_eq : tmRename rho s = tmSubst (fun i => .var (rho i)) s := by
          have := tmSubst_tmRename (S := S) (F := P.toTermSig) Preterm.var rho s; rwa [tmSubst_var] at this
        rw [hren_eq]
        exact Exists.intro f (Exists.intro tys (Exists.intro (args.map (tmSubst (fun i => .var (rho i))))
          (And.intro (stripApps_tmSubst _ hargs.1) (And.intro hargs.2.1 (by rw [List.length_map]; exact hargs.2.2)))))

/-- Parallel type substitution preserves `IsPFSPreterm`. -/
theorem isPFSPreterm_tmTySubst {S : TySig} {P : PFSSig S} {t : Preterm S P.toTermSig} :
    forall (omega : Nat -> TyCon S), IsPFSPreterm P t -> IsPFSPreterm P (tmTySubst omega t) := by
  induction t with
  | var _ | const _ => intro _ _; trivial
  | lam _ _ ih | tapp _ _ ih => intro omega h; exact ih omega h
  | tlam _ _ ih => intro omega h; exact ih (upTySubst omega) h
  | app _ _ ih1 ih2 =>
      intro omega h; refine And.intro (ih1 omega h.1) (And.intro (ih2 omega h.2.1) ?_)
      cases h.2.2 with | intro f hf => cases hf with | intro tys htys => cases htys with | intro args hargs =>
        exact Exists.intro f (Exists.intro (tys.map (tySubst omega)) (Exists.intro (args.map (tmTySubst omega))
          (And.intro (stripApps_tmTySubst omega hargs.1)
            (And.intro (by rw [List.length_map]; exact hargs.2.1) (by rw [List.length_map]; exact hargs.2.2)))))

/-- **Lemma 3.2 (Parallel Substitution Form, Czajka & Kop 2019, Section 3):** If `t` and every
`gamma i` are PFS preterms, then `tmSubst gamma t` is a PFS preterm. -/
theorem lemma3_2_isPFSPreterm_tmSubst {S : TySig} {P : PFSSig S} {t : Preterm S P.toTermSig} :
    forall {gamma : Nat -> Preterm S P.toTermSig},
      IsPFSPreterm P t -> (forall i, IsPFSPreterm P (gamma i)) -> IsPFSPreterm P (tmSubst gamma t) := by
  induction t with
  | var i => intro _ _ hg; exact hg i
  | const _ => intro _ _ _; trivial
  | lam _ _ ih =>
      intro gamma h hg; exact ih (gamma := upTmSubst gamma) h (fun i => by
        cases i with | zero => trivial | succ j => exact isPFSPreterm_tmRename (fun x => x + 1) (hg j))
  | tlam _ _ ih =>
      intro gamma h hg; exact ih (gamma := fun i => tmTyShift (gamma i)) h (fun i => by
        have hty : tmTyShift (gamma i) = tmTySubst (fun j => .tvar (j + 1)) (gamma i) := by
          have := tmTySubst_tmTyRename (S := S) (F := P.toTermSig) TyCon.tvar (fun j => j + 1) (gamma i)
          rwa [tmTySubst_var] at this
        rw [hty]; exact isPFSPreterm_tmTySubst _ (hg i))
  | tapp _ _ ih => intro gamma h hg; exact ih h hg
  | app _ _ ih1 ih2 =>
      intro gamma h hg; refine And.intro (ih1 h.1 hg) (And.intro (ih2 h.2.1 hg) ?_)
      cases h.2.2 with | intro f hf => cases hf with | intro tys htys => cases htys with | intro args hargs =>
        exact Exists.intro f (Exists.intro tys (Exists.intro (args.map (tmSubst gamma))
          (And.intro (stripApps_tmSubst gamma hargs.1)
            (And.intro hargs.2.1 (by rw [List.length_map]; exact hargs.2.2)))))

/-- **Lemma 3.2 (Single-Variable Form, Czajka & Kop 2019, Section 3):** If `t` and `s` are PFS
preterms, then `tmSubst1 t s` is a PFS preterm. -/
theorem lemma3_2_isPFSPreterm_tmSubst1 {S : TySig} {P : PFSSig S} {t s : Preterm S P.toTermSig}
    (ht : IsPFSPreterm P t) (hs : IsPFSPreterm P s) : IsPFSPreterm P (tmSubst1 t s) :=
  lemma3_2_isPFSPreterm_tmSubst ht (fun i => by cases i with | zero => exact hs | succ _ => trivial)

/-- List-wise well-kindedness for a sequence of type arguments `tys` matching kind list `ks`. -/
inductive TysHasKind (S : TySig) (Delta : List Kind) : List (TyCon S) -> List Kind -> Prop where
  -- Empty type argument spine.
  | nil : TysHasKind S Delta [] []
  -- Prepend a well-kinded type constructor `ty : k`.
  | cons {ty : TyCon S} {k : Kind} {tys : List (TyCon S)} {ks : List Kind} :
      HasKind S Delta ty k -> TysHasKind S Delta tys ks ->
      TysHasKind S Delta (ty :: tys) (k :: ks)

/-- List-wise well-typedness for a sequence of term arguments `args` matching type list `tys`. -/
inductive TmsHasType (S : TySig) (F : TermSig S) (Delta : List Kind) (Gamma : List (TyCon S)) :
    List (Preterm S F) -> List (TyCon S) -> Prop where
  -- Empty term argument spine.
  | nil : TmsHasType S F Delta Gamma [] []
  -- Prepend a well-typed preterm `u : a`.
  | cons {u : Preterm S F} {a : TyCon S} {us : List (Preterm S F)} {as : List (TyCon S)} :
      HasType S F Delta Gamma u a -> TmsHasType S F Delta Gamma us as ->
      TmsHasType S F Delta Gamma (u :: us) (a :: as)

/-- Length equality from `TysHasKind`. -/
theorem tysHasKind_length {S : TySig} {Delta : List Kind} {tys : List (TyCon S)} {ks : List Kind}
    (h : TysHasKind S Delta tys ks) : tys.length = ks.length := by
  induction h with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih

/-- Length equality from `TmsHasType`. -/
theorem tmsHasType_length {S : TySig} {F : TermSig S} {Delta : List Kind} {Gamma : List (TyCon S)}
    {us : List (Preterm S F)} {as : List (TyCon S)} (h : TmsHasType S F Delta Gamma us as) :
    us.length = as.length := by
  induction h with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih

/-- Typing a `mkTApps` spine against a `mkForalls` polymorphic type. -/
theorem hasType_mkTApps_mkForalls {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {ks : List Kind} {tys : List (TyCon S)}
    (htys : TysHasKind S Delta tys ks) :
    forall {t : Preterm S F} {sigma : Nat -> TyCon S} {body : TyCon S},
      HasType S F Delta Gamma t (mkForalls ks (tySubst (upTySubstN ks.length sigma) body)) ->
      HasType S F Delta Gamma (mkTApps t tys) (tySubst (consTys tys sigma) body) := by
  induction htys with
  | nil => exact fun ht => ht
  | @cons ty k tys' ks' hty _ ih =>
      intro t sigma body ht
      have hsub : tySubst1 (mkForalls ks' (tySubst (upTySubstN ks'.length (upTySubst sigma)) body)) ty =
          mkForalls ks' (tySubst (upTySubstN ks'.length (consTy ty sigma)) body) := by
        unfold tySubst1; rw [tySubst_mkForalls, tySubst_comp, upTySubstN_comp]
        congr 3; funext i; cases i with | zero => rfl | succ j => exact tySubst1_tyShift (sigma j) ty
      exact ih (by rw [<- hsub]; exact HasType.tapp ht hty)

/-- Typing a `mkApps` spine against a `mkArrs` arrow type. -/
theorem hasType_mkApps_mkArrs {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {us : List (Preterm S F)} {as : List (TyCon S)}
    (hus : TmsHasType S F Delta Gamma us as) :
    forall {t : Preterm S F} {ret : TyCon S},
      HasType S F Delta Gamma t (mkArrs as ret) -> HasType S F Delta Gamma (mkApps t us) ret := by
  induction hus with | nil => exact fun ht => ht | cons hu _ ih => exact fun ht => ih (HasType.app ht hu)

/-- `mkArrs` splits over list append. -/
theorem mkArrs_append {S : TySig} :
    forall (a b : List (TyCon S)) (ret : TyCon S),
      mkArrs (a ++ b) ret = mkArrs a (mkArrs b ret)
  | [], _, _ => rfl
  | x :: rest, b, ret => congrArg (TyCon.tarr x) (mkArrs_append rest b ret)

/-- Typing a partially applied PFS function symbol `pfsApp P f tys preArgs`. -/
theorem hasType_pfsApp_prefix {S : TySig} (P : PFSSig S) {Delta : List Kind}
    {Gamma : List (TyCon S)} (f : P.Sym) {tys : List (TyCon S)}
    {preTys postTys : List (TyCon S)} {preArgs : List (Preterm S P.toTermSig)}
    (hsplit : P.tmArgTypes f = preTys ++ postTys)
    (htys : TysHasKind S Delta tys (P.tyArgKinds f))
    (hpre : TmsHasType S P.toTermSig Delta Gamma preArgs
      (preTys.map (tySubst (consTys tys TyCon.tvar)))) :
    HasType S P.toTermSig Delta Gamma (pfsApp P f tys preArgs)
      (mkArrs (postTys.map (tySubst (consTys tys TyCon.tvar)))
        (tySubst (consTys tys TyCon.tvar) (P.retType f))) := by
  have hc : HasType S P.toTermSig Delta Gamma (.const f)
      (mkForalls (P.tyArgKinds f) (tySubst (upTySubstN (P.tyArgKinds f).length TyCon.tvar)
        (mkArrs (P.tmArgTypes f) (P.retType f)))) := by
    rw [upTySubstN_var, tySubst_var]; exact HasType.const (F := P.toTermSig) f
  have ht1 := hasType_mkTApps_mkForalls htys hc
  rw [tySubst_mkArrs, hsplit, List.map_append, mkArrs_append] at ht1
  exact hasType_mkApps_mkArrs hpre ht1

/-- **Definition 3.3 (Replacement, Czajka & Kop 2019, Section 3):** A type-and-term substitution mapping `(Delta,
Gamma)` into `(Delta', Gamma')` while preserving well-kindedness, typing, and the PFS term restriction. -/
structure PFSReplacement {S : TySig} (P : PFSSig S)
    (Delta Delta' : List Kind) (Gamma Gamma' : List (TyCon S)) : Type where
  -- Type constructor substitution mapping `Delta` into `Delta'`.
  omega : Nat -> TyCon S
  -- Well-kindedness of `omega`.
  omega_kind : forall i k, ctxGet Delta i = some k -> HasKind S Delta' (omega i) k
  -- Term substitution mapping `Gamma` into `Gamma'` at `omega`-substituted types.
  gamma : Nat -> Preterm S P.toTermSig
  -- Well-typedness of `gamma`.
  gamma_typed : forall i ty, ctxGet Gamma i = some ty ->
    HasType S P.toTermSig Delta' Gamma' (gamma i) (tySubst omega ty)
  -- PFS restriction preservation for every substituted term.
  gamma_pfs : forall i, IsPFSPreterm P (gamma i)

/-- Apply a `PFSReplacement` to a preterm. -/
def PFSReplacement.applyPreterm {S : TySig} {P : PFSSig S} {Delta Delta' : List Kind}
    {Gamma Gamma' : List (TyCon S)} (d : PFSReplacement P Delta Delta' Gamma Gamma')
    (t : Preterm S P.toTermSig) : Preterm S P.toTermSig :=
  tmSubst d.gamma (tmTySubst d.omega t)

/-- Apply a `PFSReplacement` to a quotient term. -/
def PFSReplacement.apply {S : TySig} {P : PFSSig S} {Delta Delta' : List Kind}
    {Gamma Gamma' : List (TyCon S)} (d : PFSReplacement P Delta Delta' Gamma Gamma')
    (t : FTerm S P.toTermSig) : FTerm S P.toTermSig :=
  FTerm.substP d.gamma (FTerm.tySubst d.omega t)

/-- Applying a `PFSReplacement` preserves typing and the PFS term restriction (Definition 3.3). -/
theorem PFSReplacement.applyPreterm_hasType {S : TySig} {P : PFSSig S} {Delta Delta' : List Kind}
    {Gamma Gamma' : List (TyCon S)} (d : PFSReplacement P Delta Delta' Gamma Gamma')
    {t : Preterm S P.toTermSig} {tau : TyCon S}
    (ht : HasType S P.toTermSig Delta Gamma t tau) :
    HasType S P.toTermSig Delta' Gamma' (d.applyPreterm t) (tySubst d.omega tau) := by
  refine lemma2_6_tmSubst (lemma2_6_tmTySubst ht d.omega_kind) (fun i ty hget => ?_)
  rw [ctxGet_map] at hget
  cases h0 : ctxGet Gamma i with
  | none => rw [h0] at hget; cases hget
  | some ty0 => rw [h0] at hget; cases Option.some.inj hget; exact d.gamma_typed i ty0 h0

/-- Applying a `PFSReplacement` preserves `IsPFSPreterm`. -/
theorem PFSReplacement.applyPreterm_isPFS {S : TySig} {P : PFSSig S} {Delta Delta' : List Kind}
    {Gamma Gamma' : List (TyCon S)} (d : PFSReplacement P Delta Delta' Gamma Gamma')
    {t : Preterm S P.toTermSig} (ht : IsPFSPreterm P t) :
    IsPFSPreterm P (d.applyPreterm t) :=
  lemma3_2_isPFSPreterm_tmSubst (isPFSPreterm_tmTySubst d.omega ht) d.gamma_pfs

/-- **Definition 3.4 (Typed Single-Hole PFS Context, Czajka & Kop 2019, Section 3):** A typed single-hole context
taking a term of type `holeTy` in `(Dh, Gh)` to a term of type `resTy` in `(D, G)`, where any right-hand application
surrounds the hole with a well-typed PFS symbol prefix `f tys preArgs`. -/
inductive PFSContext {S : TySig} (P : PFSSig S) :
    List Kind -> List (TyCon S) -> TyCon S ->
    List Kind -> List (TyCon S) -> TyCon S -> Type where
  -- Empty context (the single hole `[]_tau`).
  | hole {D : List Kind} {G : List (TyCon S)} {tau : TyCon S}
      (hk : HasKind S D tau .star) : PFSContext P D G tau D G tau
  -- Term abstraction context `lam (x : ty). C`.
  | lam {Dh : List Kind} {Gh : List (TyCon S)} {th : TyCon S}
      {D : List Kind} {G : List (TyCon S)} {ty ret : TyCon S}
      (hty : HasKind S D ty .star) :
      PFSContext P Dh Gh th D (ty :: G) ret -> PFSContext P Dh Gh th D G (.tarr ty ret)
  -- Type abstraction context `Lambda (alpha : k). C`.
  | tlam {Dh : List Kind} {Gh : List (TyCon S)} {th : TyCon S}
      {D : List Kind} {G : List (TyCon S)} {k : Kind} {ret : TyCon S} :
      PFSContext P Dh Gh th (k :: D) (G.map tyShift) ret ->
      PFSContext P Dh Gh th D G (.tforall k ret)
  -- Left-application context `C . u`.
  | appL {Dh : List Kind} {Gh : List (TyCon S)} {th : TyCon S}
      {D : List Kind} {G : List (TyCon S)} {a b : TyCon S}
      (u : Preterm S P.toTermSig) (hu : HasType S P.toTermSig D G u a) :
      PFSContext P Dh Gh th D G (.tarr a b) -> PFSContext P Dh Gh th D G b
  -- Left type-application context `C * ty`.
  | tappL {Dh : List Kind} {Gh : List (TyCon S)} {th : TyCon S}
      {D : List Kind} {G : List (TyCon S)} {k : Kind} {body ty : TyCon S}
      (hty : HasKind S D ty k) :
      PFSContext P Dh Gh th D G (.tforall k body) ->
      PFSContext P Dh Gh th D G (tySubst1 body ty)
  -- Function-headed right-application context `(f tys preArgs) . C` (Definition 3.1 / Lemma 5.12).
  | appHead {Dh : List Kind} {Gh : List (TyCon S)} {th : TyCon S}
      {D : List Kind} {G : List (TyCon S)} (f : P.Sym)
      (tys : List (TyCon S)) (preTys : List (TyCon S)) (argTy : TyCon S)
      (postTys : List (TyCon S)) (preArgs : List (Preterm S P.toTermSig))
      (hsplit : P.tmArgTypes f = preTys ++ argTy :: postTys)
      (htys : TysHasKind S D tys (P.tyArgKinds f))
      (hpre : TmsHasType S P.toTermSig D G preArgs
        (preTys.map (tySubst (consTys tys TyCon.tvar)))) :
      PFSContext P Dh Gh th D G (tySubst (consTys tys TyCon.tvar) argTy) ->
      PFSContext P Dh Gh th D G
        (mkArrs (postTys.map (tySubst (consTys tys TyCon.tvar)))
          (tySubst (consTys tys TyCon.tvar) (P.retType f)))
  -- Type-conversion context wrapper preserving well-typedness modulo `TyConv S`.
  | conv {Dh : List Kind} {Gh : List (TyCon S)} {th : TyCon S}
      {D : List Kind} {G : List (TyCon S)} {tau tau' : TyCon S}
      (hc : TyConv S tau' tau) (hk : HasKind S D tau .star) :
      PFSContext P Dh Gh th D G tau' -> PFSContext P Dh Gh th D G tau

/-- Plug a quotient term `t` into a typed `PFSContext`. -/
def PFSContext.plug {S : TySig} {P : PFSSig S} {Dh : List Kind} {Gh : List (TyCon S)}
    {th : TyCon S} :
    forall {D : List Kind} {G : List (TyCon S)} {res : TyCon S},
      PFSContext P Dh Gh th D G res -> FTerm S P.toTermSig -> FTerm S P.toTermSig
  | _, _, _, .hole _, t => t
  | _, _, _, .lam (ty := ty) _ C, t => FTerm.lam ty (C.plug t)
  | _, _, _, .tlam (k := k) C, t => FTerm.tlam k (C.plug t)
  | _, _, _, .appL u _ C, t => FTerm.app (C.plug t) (FTerm.mk u)
  | _, _, _, .tappL (ty := ty) _ C, t => FTerm.tapp (C.plug t) ty
  | _, _, _, .appHead f tys _ _ _ preArgs _ _ _ C, t =>
      FTerm.app (FTerm.mk (pfsApp P f tys preArgs)) (C.plug t)
  | _, _, _, .conv _ _ C, t => C.plug t

/-- Plugging a well-typed quotient term into a `PFSContext` yields a well-typed quotient term. -/
theorem PFSContext.plug_hasType {S : TySig} {P : PFSSig S} {Dh : List Kind} {Gh : List (TyCon S)}
    {th : TyCon S} {t : FTerm S P.toTermSig} (ht : FTerm.HasType S P.toTermSig Dh Gh t th) :
    forall {D : List Kind} {G : List (TyCon S)} {res : TyCon S}
      (C : PFSContext P Dh Gh th D G res), FTerm.HasType S P.toTermSig D G (C.plug t) res
  | _, _, _, .hole _ => ht
  | _, _, _, .lam hty C => by
      cases plug_hasType ht C with | intro p hp =>
        exact Exists.intro (.lam _ p) (And.intro (by simp only [PFSContext.plug, hp.1]; rfl) (HasType.lam hty hp.2))
  | _, _, _, .tlam C => by
      cases plug_hasType ht C with | intro p hp =>
        exact Exists.intro (.tlam _ p) (And.intro (by simp only [PFSContext.plug, hp.1]; rfl) (HasType.tlam hp.2))
  | _, _, _, .appL u hu C => by
      cases plug_hasType ht C with | intro p hp =>
        exact Exists.intro (.app p u) (And.intro (by simp only [PFSContext.plug, hp.1]; rfl) (HasType.app hp.2 hu))
  | _, _, _, .tappL hty C => by
      cases plug_hasType ht C with | intro p hp =>
        exact Exists.intro (.tapp p _) (And.intro (by simp only [PFSContext.plug, hp.1]; rfl) (HasType.tapp hp.2 hty))
  | _, _, _, .appHead f tys _ _ _ preArgs hsplit htys hpre C => by
      cases plug_hasType ht C with | intro p hp =>
        exact Exists.intro (.app (pfsApp P f tys preArgs) p)
          (And.intro (by simp only [PFSContext.plug, hp.1]; rfl)
            (HasType.app (hasType_pfsApp_prefix P f hsplit htys hpre) hp.2))
  | _, _, _, .conv hc hk C => by
      cases plug_hasType ht C with | intro p hp =>
        exact Exists.intro p (And.intro hp.1 (HasType.conv hp.2 hc hk))

/-- **Definition 3.5 (Rewrite Rule Set, Czajka & Kop 2019, Section 3):** A family of typed term pairs `(l, r)` indexed
by contexts `(Delta, Gamma, tau)` that are well-typed at the same type and closed under arbitrary PFS replacements. -/
structure PFSRewriteRules {S : TySig} (P : PFSSig S) : Type 1 where
  -- Relation asserting `(l, r)` is a rewrite rule of type `tau` in `(Delta, Gamma)`.
  mem : (Delta : List Kind) -> (Gamma : List (TyCon S)) -> (tau : TyCon S) ->
    FTerm S P.toTermSig -> FTerm S P.toTermSig -> Prop
  -- Left-hand side well-typedness (Definition 3.5(b)).
  lhs_typed : forall {D G tau l r}, mem D G tau l r -> FTerm.HasType S P.toTermSig D G l tau
  -- Right-hand side well-typedness at the same type (Definition 3.5(a,b)).
  rhs_typed : forall {D G tau l r}, mem D G tau l r -> FTerm.HasType S P.toTermSig D G r tau
  -- Closure under arbitrary PFS replacements (Definition 3.5(c)).
  closed_repl : forall {D D' G G' tau l r}, mem D G tau l r ->
    forall d : PFSReplacement P D D' G G', mem D' G' (tySubst d.omega tau) (d.apply l) (d.apply r)

/-- **Definition 3.5 (One-Step PFS Reduction `->_R`):** `s ->_R t` in `(D, G, tau)` iff there is a
typed context `C` and a rule `(l, r)` in `R` with `s = C[l]` and `t = C[r]`. -/
def PFSStep {S : TySig} {P : PFSSig S} (R : PFSRewriteRules P)
    (D : List Kind) (G : List (TyCon S)) (tau : TyCon S) : ARS (FTerm S P.toTermSig) :=
  fun s t =>
    exists (Dh : List Kind) (Gh : List (TyCon S)) (th : TyCon S)
      (C : PFSContext P Dh Gh th D G tau) (l r : FTerm S P.toTermSig),
      R.mem Dh Gh th l r /\ s = C.plug l /\ t = C.plug r

/-- Union of two PFS rewrite rule sets `R1 U R2`. -/
def PFSRewriteRules.union {S : TySig} {P : PFSSig S}
    (R1 R2 : PFSRewriteRules P) : PFSRewriteRules P where
  mem D G tau l r := R1.mem D G tau l r \/ R2.mem D G tau l r
  lhs_typed h := h.elim R1.lhs_typed R2.lhs_typed
  rhs_typed h := h.elim R1.rhs_typed R2.rhs_typed
  closed_repl h d := h.elim (fun h1 => Or.inl (R1.closed_repl h1 d)) (fun h2 => Or.inr (R2.closed_repl h2 d))

/-- **Definition 3.6 (Polymorphic Functional System):** A triple `(S, P, R)` bundling a type
constructor signature `S`, PFS function symbol signature `P`, and rewrite rule set `R`. -/
structure PFS : Type 2 where
  -- Type constructor signature `Sigma_T`.
  tySig : TySig
  -- Function symbol signature `Sigma`.
  symSig : PFSSig tySig
  -- Rewrite rule set `R`.
  rules : PFSRewriteRules symSig

/-! ## Section 2: Interpretations, Safety, Reduction Pairs, and Rule Removal (Sections 5-6) -/

/-- **Definition 5.2 (Type Constructor Mapping, Czajka & Kop 2019, Section 5):** Assigns to each
type constructor symbol `c : k` in `S` a closed interpretation type constructor `TM(c) : k`. -/
structure TyConMap (S : TySig) : Type where
  -- Closed interpretation type constructor assigned to each signature symbol.
  mapSym : S.Sym -> ITy
  -- Proof that `mapSym c` is closed of kind `S.kindOf c`.
  mapSym_kind : forall c : S.Sym, HasKind interpSig [] (mapSym c) (S.kindOf c)

/-- **Definition 5.2 (Extended Type Interpretation `[[sigma]]_TM`):** Inductively translates any
`TyCon S` into an interpretation type constructor `ITy`. -/
def interpTyCon {S : TySig} (TM : TyConMap S) : TyCon S -> ITy
  | .tvar i => .tvar i
  | .tconst c => TM.mapSym c
  | .tarr a b => .tarr (interpTyCon TM a) (interpTyCon TM b)
  | .tforall k b => .tforall k (interpTyCon TM b)
  | .tapp f a => .tapp (interpTyCon TM f) (interpTyCon TM a)
  | .tlam k b => .tlam k (interpTyCon TM b)

/-- `interpTyCon` commutes with `tyRename`. -/
theorem interpTyCon_tyRename {S : TySig} (TM : TyConMap S) :
    forall (rho : Nat -> Nat) (t : TyCon S),
      interpTyCon TM (tyRename rho t) = tyRename rho (interpTyCon TM t)
  | _, .tvar _ => rfl
  | rho, .tconst c => (tyRename_closed (hasKind_nil_isClosedTy (TM.mapSym_kind c)) rho).symm
  | rho, .tarr a b => by simp only [tyRename, interpTyCon, interpTyCon_tyRename TM rho a, interpTyCon_tyRename TM rho b]
  | rho, .tforall _ b => by simp only [tyRename, interpTyCon, interpTyCon_tyRename TM (upRen rho) b]
  | rho, .tapp f a => by simp only [tyRename, interpTyCon, interpTyCon_tyRename TM rho f, interpTyCon_tyRename TM rho a]
  | rho, .tlam _ b => by simp only [tyRename, interpTyCon, interpTyCon_tyRename TM (upRen rho) b]

/-- `interpTyCon` commutes with `tyShift`. -/
theorem interpTyCon_tyShift {S : TySig} (TM : TyConMap S) (t : TyCon S) :
    interpTyCon TM (tyShift t) = tyShift (interpTyCon TM t) :=
  interpTyCon_tyRename TM (fun i => i + 1) t

/-- **Lemma 5.3 (Parallel Form, Czajka & Kop 2019, Section 5):** Type interpretation commutes with
parallel type constructor substitution: `[[tySubst sigma t]] = tySubst (interpTyCon o sigma) [[t]]`. -/
theorem lemma5_3_interpTyCon_tySubst {S : TySig} (TM : TyConMap S) :
    forall (sigma : Nat -> TyCon S) (t : TyCon S),
      interpTyCon TM (tySubst sigma t) = tySubst (fun i => interpTyCon TM (sigma i)) (interpTyCon TM t)
  | _, .tvar _ => rfl
  | sigma, .tconst c => (tySubst_closed (hasKind_nil_isClosedTy (TM.mapSym_kind c)) _).symm
  | sigma, .tarr a b => by
      simp only [tySubst, interpTyCon, lemma5_3_interpTyCon_tySubst TM sigma a, lemma5_3_interpTyCon_tySubst TM sigma b]
  | sigma, .tforall _ b => by
      have hup : (fun i => interpTyCon TM (upTySubst sigma i)) = upTySubst (fun i => interpTyCon TM (sigma i)) := by
        funext i; cases i with | zero => rfl | succ j => exact interpTyCon_tyShift TM (sigma j)
      simp only [tySubst, interpTyCon, lemma5_3_interpTyCon_tySubst TM (upTySubst sigma) b, hup]
  | sigma, .tapp f a => by
      simp only [tySubst, interpTyCon, lemma5_3_interpTyCon_tySubst TM sigma f, lemma5_3_interpTyCon_tySubst TM sigma a]
  | sigma, .tlam _ b => by
      have hup : (fun i => interpTyCon TM (upTySubst sigma i)) = upTySubst (fun i => interpTyCon TM (sigma i)) := by
        funext i; cases i with | zero => rfl | succ j => exact interpTyCon_tyShift TM (sigma j)
      simp only [tySubst, interpTyCon, lemma5_3_interpTyCon_tySubst TM (upTySubst sigma) b, hup]

/-- **Lemma 5.3 (Single-Variable Form, Czajka & Kop 2019, Section 5):**
`[[sigma[0 := tau]]] = [[sigma]][0 := [[tau]]]`. -/
theorem lemma5_3_interpTyCon_tySubst1 {S : TySig} (TM : TyConMap S) (sigma tau : TyCon S) :
    interpTyCon TM (tySubst1 sigma tau) = tySubst1 (interpTyCon TM sigma) (interpTyCon TM tau) := by
  unfold tySubst1; rw [lemma5_3_interpTyCon_tySubst]; congr 1; funext i; cases i <;> rfl

/-- `interpTyCon` preserves kinding `HasKind`. -/
theorem interpTyCon_hasKind {S : TySig} (TM : TyConMap S) {Delta : List Kind} {t : TyCon S}
    {k : Kind} (hk : HasKind S Delta t k) : HasKind interpSig Delta (interpTyCon TM t) k := by
  induction hk with
  | tvar hg => exact HasKind.tvar hg
  | tconst c => exact hasKind_of_nil (TM.mapSym_kind c)
  | tarr _ _ iha ihb => exact HasKind.tarr iha ihb
  | tforall _ ih => exact HasKind.tforall ih
  | tapp _ _ ihf iha => exact HasKind.tapp ihf iha
  | tlam _ ih => exact HasKind.tlam ih

/-- `interpTyCon` preserves well-formedness of term contexts. -/
theorem interpTyCon_ctxWF {S : TySig} (TM : TyConMap S) {Delta : List Kind}
    {Gamma : List (TyCon S)} (hwf : CtxWF S Delta Gamma) :
    CtxWF interpSig Delta (Gamma.map (interpTyCon TM)) := fun i ty hget => by
  rw [ctxGet_map] at hget; cases h0 : ctxGet Gamma i with
  | none => rw [h0] at hget; cases hget
  | some ty0 => rw [h0] at hget; cases Option.some.inj hget; exact interpTyCon_hasKind TM (hwf i ty0 h0)

/-- `interpTyCon` preserves one-step type beta-reduction `TyBeta`. -/
theorem interpTyCon_tyBeta {S : TySig} (TM : TyConMap S) {a b : TyCon S} (h : TyBeta S a b) :
    TyBeta interpSig (interpTyCon TM a) (interpTyCon TM b) := by
  induction h with
  | beta k _ _ => rw [lemma5_3_interpTyCon_tySubst1]; exact TyBeta.beta k _ _
  | tarrL _ ih => exact TyBeta.tarrL ih | tarrR _ ih => exact TyBeta.tarrR ih
  | tforall _ ih => exact TyBeta.tforall ih | tappL _ ih => exact TyBeta.tappL ih
  | tappR _ ih => exact TyBeta.tappR ih | tlam _ ih => exact TyBeta.tlam ih

/-- `interpTyCon` preserves type beta-conversion `TyConv`. -/
theorem interpTyCon_tyConv {S : TySig} (TM : TyConMap S) {a b : TyCon S} (h : TyConv S a b) :
    TyConv interpSig (interpTyCon TM a) (interpTyCon TM b) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih =>
      exact RedStar.tail ih (hs.elim (fun h1 => Or.inl (interpTyCon_tyBeta TM h1))
        (fun h2 => Or.inr (interpTyCon_tyBeta TM h2)))

/-- `interpTyCon` distributes over `mkArrs` and `mkForalls`. -/
theorem interpTyCon_mkArrs {S : TySig} (TM : TyConMap S) :
    forall (tys : List (TyCon S)) (ret : TyCon S),
      interpTyCon TM (mkArrs tys ret) = mkArrs (tys.map (interpTyCon TM)) (interpTyCon TM ret)
  | [], _ => rfl
  | _ :: rest, ret => by simp only [mkArrs, List.map, interpTyCon, interpTyCon_mkArrs TM rest ret]

/-- `interpTyCon` commutes with `mkForalls`. -/
theorem interpTyCon_mkForalls {S : TySig} (TM : TyConMap S) :
    forall (ks : List Kind) (body : TyCon S), interpTyCon TM (mkForalls ks body) = mkForalls ks (interpTyCon TM body)
  | [], _ => rfl
  | _ :: rest, body => by simp only [mkForalls, interpTyCon, interpTyCon_mkForalls TM rest body]

/-- `interpTyCon` commutes with `consTys`. -/
theorem interpTyCon_consTys {S : TySig} (TM : TyConMap S) :
    forall (tys : List (TyCon S)) (sigma : Nat -> TyCon S),
      (fun i => interpTyCon TM (consTys tys sigma i)) =
      consTys (tys.map (interpTyCon TM)) (fun i => interpTyCon TM (sigma i))
  | [], _ => rfl
  | ty :: rest, sigma => by
      simp only [consTys, List.map]; rw [interpTyCon_consTys TM rest (consTy ty sigma)]
      congr 1; funext i; cases i <;> rfl

/-- **Definition 5.4 (Symbol Mapping, Czajka & Kop 2019, Section 5):** Given `TM`, assigns to each
function symbol `f : rho` a closed interpretation preterm `J(f) : [[rho]]_TM`. -/
structure SymMap {S : TySig} (P : PFSSig S) (TM : TyConMap S) : Type where
  -- Closed interpretation preterm assigned to each function symbol.
  mapSym : P.Sym -> IPreterm
  -- Proof that `mapSym f` is closed of type `interpTyCon TM (P.toTermSig.typeOf f)`.
  mapSym_typed : forall f : P.Sym,
    HasType interpSig interpTermSig [] [] (mapSym f) (interpTyCon TM (P.toTermSig.typeOf f))

/-- **Definition 5.4 (Preterm Interpretation `[[s]]_J`):** Inductively translates any PFS preterm
into an extended System F_omega interpretation preterm. -/
def interpPreterm {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM) :
    Preterm S P.toTermSig -> IPreterm
  | .var i => .var i
  | .const f => J.mapSym f
  | .lam ty body => .lam (interpTyCon TM ty) (interpPreterm TM J body)
  | .tlam k body => .tlam k (interpPreterm TM J body)
  | .app t1 t2 => .app (interpPreterm TM J t1) (interpPreterm TM J t2)
  | .tapp t ty => .tapp (interpPreterm TM J t) (interpTyCon TM ty)

/-- `interpPreterm` preserves `PretermEquiv`. -/
theorem interpPreterm_pretermEquiv {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    {s t : Preterm S P.toTermSig} (h : PretermEquiv S P.toTermSig s t) :
    PretermEquiv interpSig interpTermSig (interpPreterm TM J s) (interpPreterm TM J t) := by
  induction h with
  | var i => exact PretermEquiv.var i
  | const f => exact pretermEquiv_refl (J.mapSym f)
  | lam hty _ ih => exact PretermEquiv.lam (interpTyCon_tyConv TM hty) ih
  | tlam _ ih => exact PretermEquiv.tlam ih
  | app _ _ ih1 ih2 => exact PretermEquiv.app ih1 ih2
  | tapp _ hty ih => exact PretermEquiv.tapp ih (interpTyCon_tyConv TM hty)

/-- **Definition 5.4 (Quotient Term Interpretation `[[s]]_J`):** Choice-free lift of
`interpPreterm` to quotient terms `FTerm S P.toTermSig -> ITerm`. -/
def interpTerm {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM) :
    FTerm S P.toTermSig -> ITerm :=
  Quotient.lift (fun p => FTerm.mk (interpPreterm TM J p))
    (fun _ _ h => Quotient.sound (interpPreterm_pretermEquiv TM J h))

/-- `interpTerm` commutes with `FTerm.lam`. -/
theorem interpTerm_lam {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (ty : TyCon S) (x : FTerm S P.toTermSig) :
    interpTerm TM J (FTerm.lam ty x) = FTerm.lam (interpTyCon TM ty) (interpTerm TM J x) := by
  induction x using Quotient.ind with | _ p => rfl

/-- `interpTerm` commutes with `FTerm.tlam`. -/
theorem interpTerm_tlam {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (k : Kind) (x : FTerm S P.toTermSig) :
    interpTerm TM J (FTerm.tlam k x) = FTerm.tlam k (interpTerm TM J x) := by
  induction x using Quotient.ind with | _ p => rfl

/-- `interpTerm` commutes with `FTerm.app`. -/
theorem interpTerm_app {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (x y : FTerm S P.toTermSig) :
    interpTerm TM J (FTerm.app x y) = FTerm.app (interpTerm TM J x) (interpTerm TM J y) := by
  induction x using Quotient.ind with | _ p => induction y using Quotient.ind with | _ q => rfl

/-- `interpTerm` commutes with `FTerm.tapp`. -/
theorem interpTerm_tapp {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (x : FTerm S P.toTermSig) (ty : TyCon S) :
    interpTerm TM J (FTerm.tapp x ty) = FTerm.tapp (interpTerm TM J x) (interpTyCon TM ty) := by
  induction x using Quotient.ind with | _ p => rfl

/-- Closed preterms are unchanged by arbitrary `tmRename` and `tmTyRename`. -/
theorem tmRename_of_closed {S : TySig} {F : TermSig S} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F [] [] t tau) (rho : Nat -> Nat) : tmRename rho t = t := by
  rw [show tmRename rho t = tmSubst (fun i => .var (rho i)) t by
    have := tmSubst_tmRename (S := S) (F := F) Preterm.var rho t; rwa [tmSubst_var] at this]
  have h2 := tmSubst_tmTySubst_of_closed ht TyCon.tvar (fun i => .var (rho i)); rwa [tmTySubst_var] at h2

/-- Closed preterms are unchanged by arbitrary `tmTyRename`. -/
theorem tmTyRename_of_closed {S : TySig} {F : TermSig S} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F [] [] t tau) (rho : Nat -> Nat) : tmTyRename rho t = t := by
  rw [show tmTyRename rho t = tmTySubst (fun i => .tvar (rho i)) t by
    have := tmTySubst_tmTyRename (S := S) (F := F) TyCon.tvar rho t; rwa [tmTySubst_var] at this]
  have h2 := tmSubst_tmTySubst_of_closed ht (fun i => .tvar (rho i)) Preterm.var; rwa [tmSubst_var] at h2

/-- Weakening a closed preterm typing derivation into any context `(Delta, Gamma)`. -/
theorem hasType_of_nil_ctx {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F [] [] t tau) : HasType S F Delta Gamma t tau := by
  have h2 := hasType_tmRename (hasType_tmTyRename ht (Delta' := Delta) (rho := id) (fun _ _ h => by cases h))
    (Gamma' := Gamma) (rho := id) (fun _ _ h => by cases h)
  rwa [tmTyRename_id, tyRename_id, tmRename_id] at h2

/-- **Lemma 5.5 (Preterm Form, Czajka & Kop 2019, Section 5):** Term interpretation preserves typing. -/
theorem lemma5_5_interpPreterm_hasType {S : TySig} {P : PFSSig S} (TM : TyConMap S)
    (J : SymMap P TM) {Delta : List Kind} {Gamma : List (TyCon S)} {s : Preterm S P.toTermSig}
    {sigma : TyCon S} (hs : HasType S P.toTermSig Delta Gamma s sigma) :
    HasType interpSig interpTermSig Delta (Gamma.map (interpTyCon TM))
      (interpPreterm TM J s) (interpTyCon TM sigma) := by
  induction hs with
  | var hget hk => exact HasType.var (by rw [ctxGet_map, hget]; rfl) (interpTyCon_hasKind TM hk)
  | const f => exact hasType_of_nil_ctx (J.mapSym_typed f)
  | lam hty _ ih => exact HasType.lam (interpTyCon_hasKind TM hty) ih
  | @tlam _ G _ _ _ _ ih =>
      rw [show List.map (interpTyCon TM) (List.map tyShift G) = List.map tyShift (List.map (interpTyCon TM) G) by
        rw [List.map_map, List.map_map]; congr 1; funext x; exact interpTyCon_tyShift TM x] at ih
      exact HasType.tlam ih
  | app _ _ ih1 ih2 => exact HasType.app ih1 ih2
  | tapp _ hty ih => rw [lemma5_3_interpTyCon_tySubst1]; exact HasType.tapp ih (interpTyCon_hasKind TM hty)
  | conv _ hconv hk ih => exact HasType.conv ih (interpTyCon_tyConv TM hconv) (interpTyCon_hasKind TM hk)

/-- **Lemma 5.5 (Quotient Form, Czajka & Kop 2019, Section 5):** Quotient interpretation preserves typing. -/
theorem lemma5_5_interpTerm_hasType {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    {Delta : List Kind} {Gamma : List (TyCon S)} {s : FTerm S P.toTermSig} {sigma : TyCon S}
    (hs : FTerm.HasType S P.toTermSig Delta Gamma s sigma) :
    FTerm.HasType interpSig interpTermSig Delta (Gamma.map (interpTyCon TM))
      (interpTerm TM J s) (interpTyCon TM sigma) := by
  cases hs with | intro p hp =>
    rw [hp.1]; exact Exists.intro (interpPreterm TM J p) (And.intro rfl (lemma5_5_interpPreterm_hasType TM J hp.2))

/-- `interpPreterm` commutes with `tmRename`. -/
theorem interpPreterm_tmRename {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM) :
    forall (rho : Nat -> Nat) (s : Preterm S P.toTermSig),
      interpPreterm TM J (tmRename rho s) = tmRename rho (interpPreterm TM J s)
  | _, .var _ => rfl
  | rho, .const f => (tmRename_of_closed (J.mapSym_typed f) rho).symm
  | rho, .lam _ b => by simp only [tmRename, interpPreterm, interpPreterm_tmRename TM J (upRen rho) b]
  | rho, .tlam _ b => by simp only [tmRename, interpPreterm, interpPreterm_tmRename TM J rho b]
  | rho, .app a b => by
      simp only [tmRename, interpPreterm, interpPreterm_tmRename TM J rho a, interpPreterm_tmRename TM J rho b]
  | rho, .tapp a _ => by simp only [tmRename, interpPreterm, interpPreterm_tmRename TM J rho a]

/-- `interpPreterm` commutes with `tmTyRename`. -/
theorem interpPreterm_tmTyRename {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM) :
    forall (rho : Nat -> Nat) (s : Preterm S P.toTermSig),
      interpPreterm TM J (tmTyRename rho s) = tmTyRename rho (interpPreterm TM J s)
  | _, .var _ => rfl
  | rho, .const f => (tmTyRename_of_closed (J.mapSym_typed f) rho).symm
  | rho, .lam _ b => by simp only [tmTyRename, interpPreterm, interpTyCon_tyRename, interpPreterm_tmTyRename TM J rho b]
  | rho, .tlam _ b => by simp only [tmTyRename, interpPreterm, interpPreterm_tmTyRename TM J (upRen rho) b]
  | rho, .app a b => by
      simp only [tmTyRename, interpPreterm, interpPreterm_tmTyRename TM J rho a, interpPreterm_tmTyRename TM J rho b]
  | rho, .tapp a _ => by
      simp only [tmTyRename, interpPreterm, interpTyCon_tyRename, interpPreterm_tmTyRename TM J rho a]

/-- **Lemma 5.6(1) (Parallel Type Substitution, Czajka & Kop 2019, Section 5):**
`[[tmTySubst omega s]]_J = tmTySubst (interpTyCon o omega) [[s]]_J`. -/
theorem lemma5_6_interpPreterm_tmTySubst {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM) :
    forall (omega : Nat -> TyCon S) (s : Preterm S P.toTermSig),
      interpPreterm TM J (tmTySubst omega s) = tmTySubst (fun i => interpTyCon TM (omega i)) (interpPreterm TM J s)
  | _, .var _ => rfl
  | omega, .const f => by
      have h := tmSubst_tmTySubst_of_closed (J.mapSym_typed f) (fun i => interpTyCon TM (omega i)) Preterm.var
      rw [tmSubst_var] at h; exact h.symm
  | omega, .lam _ b => by
      simp only [tmTySubst, interpPreterm, lemma5_3_interpTyCon_tySubst, lemma5_6_interpPreterm_tmTySubst TM J omega b]
  | omega, .tlam _ b => by
      have hup : (fun i => interpTyCon TM (upTySubst omega i)) = upTySubst (fun i => interpTyCon TM (omega i)) := by
        funext i; cases i with | zero => rfl | succ j => exact interpTyCon_tyShift TM (omega j)
      simp only [tmTySubst, interpPreterm, lemma5_6_interpPreterm_tmTySubst TM J (upTySubst omega) b, hup]
  | omega, .app a b => by
      simp only [tmTySubst, interpPreterm, lemma5_6_interpPreterm_tmTySubst TM J omega a,
        lemma5_6_interpPreterm_tmTySubst TM J omega b]
  | omega, .tapp a _ => by
      simp only [tmTySubst, interpPreterm, lemma5_3_interpTyCon_tySubst, lemma5_6_interpPreterm_tmTySubst TM J omega a]

/-- **Lemma 5.6(2) (Parallel Term Substitution, Czajka & Kop 2019, Section 5):**
`[[tmSubst gamma s]]_J = tmSubst (interpPreterm o gamma) [[s]]_J`. -/
theorem lemma5_6_interpPreterm_tmSubst {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM) :
    forall (gamma : Nat -> Preterm S P.toTermSig) (s : Preterm S P.toTermSig),
      interpPreterm TM J (tmSubst gamma s) = tmSubst (fun i => interpPreterm TM J (gamma i)) (interpPreterm TM J s)
  | _, .var _ => rfl
  | gamma, .const f => by
      have h := tmSubst_tmTySubst_of_closed (J.mapSym_typed f) TyCon.tvar (fun i => interpPreterm TM J (gamma i))
      rw [tmTySubst_var] at h; exact h.symm
  | gamma, .lam _ b => by
      have hup : (fun i => interpPreterm TM J (upTmSubst gamma i)) =
          upTmSubst (fun i => interpPreterm TM J (gamma i)) := by
        funext i; cases i with | zero => rfl | succ j => exact interpPreterm_tmRename TM J _ (gamma j)
      simp only [tmSubst, interpPreterm, lemma5_6_interpPreterm_tmSubst TM J (upTmSubst gamma) b, hup]
  | gamma, .tlam _ b => by
      have hup : (fun i => interpPreterm TM J (tmTyShift (gamma i))) =
          (fun i => tmTyShift (interpPreterm TM J (gamma i))) := by
        funext i; exact interpPreterm_tmTyRename TM J _ (gamma i)
      simp only [tmSubst, interpPreterm, lemma5_6_interpPreterm_tmSubst TM J (fun i => tmTyShift (gamma i)) b, hup]
  | gamma, .app a b => by
      simp only [tmSubst, interpPreterm, lemma5_6_interpPreterm_tmSubst TM J gamma a,
        lemma5_6_interpPreterm_tmSubst TM J gamma b]
  | gamma, .tapp a _ => by simp only [tmSubst, interpPreterm, lemma5_6_interpPreterm_tmSubst TM J gamma a]

/-- **Lemma 5.6 (Single-Variable Type Form):** `[[s[0 := tau]]]_J = [[s]]_J[0 := [[tau]]_TM]`. -/
theorem lemma5_6_interpTerm_tmTySubst1 {S : TySig} {P : PFSSig S} (TM : TyConMap S)
    (J : SymMap P TM) (s : FTerm S P.toTermSig) (tau : TyCon S) :
    interpTerm TM J (FTerm.tmTySubst1 s tau) = FTerm.tmTySubst1 (interpTerm TM J s) (interpTyCon TM tau) := by
  induction s using Quotient.ind with | _ p =>
    show FTerm.mk (interpPreterm TM J (tmTySubst1 p tau)) = FTerm.mk (tmTySubst1 (interpPreterm TM J p) _)
    unfold tmTySubst1; rw [lemma5_6_interpPreterm_tmTySubst]; congr 2; funext i; cases i <;> rfl

/-- **Lemma 5.6 (Single-Variable Term Form):** `[[s[0 := t]]]_J = [[s]]_J[0 := [[t]]_J]`. -/
theorem lemma5_6_interpTerm_tmSubst1 {S : TySig} {P : PFSSig S} (TM : TyConMap S)
    (J : SymMap P TM) (s t : FTerm S P.toTermSig) :
    interpTerm TM J (FTerm.tmSubst1 s t) = FTerm.tmSubst1 (interpTerm TM J s) (interpTerm TM J t) := by
  induction s using Quotient.ind with | _ p => induction t using Quotient.ind with | _ q =>
    show FTerm.mk (interpPreterm TM J (tmSubst1 p q)) = FTerm.mk (tmSubst1 (interpPreterm TM J p) _)
    unfold tmSubst1; rw [lemma5_6_interpPreterm_tmSubst]; congr 2; funext i; cases i <;> rfl

/-- **Definition 5.7 (Weak Interpretation Ordering `>=^J`):** `s >=^J t` iff `[[s]]_J >= [[t]]_J`. -/
def PFSGe {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (Delta : List Kind) (Gamma : List (TyCon S)) (sigma : TyCon S) (s t : FTerm S P.toTermSig) : Prop :=
  IGe Delta (Gamma.map (interpTyCon TM)) (interpTyCon TM sigma) (interpTerm TM J s) (interpTerm TM J t)

/-- **Definition 5.7 (Strict Interpretation Ordering `>^J`):** `s >^J t` iff `[[s]]_J > [[t]]_J`. -/
def PFSGt {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (Delta : List Kind) (Gamma : List (TyCon S)) (sigma : TyCon S) (s t : FTerm S P.toTermSig) : Prop :=
  IGt Delta (Gamma.map (interpTyCon TM)) (interpTyCon TM sigma) (interpTerm TM J s) (interpTerm TM J t)

/-- **Definition 5.10 (Single-Variable Safety, Czajka & Kop 2019, Section 5):** An interpretation
term `t` is safe for index `0` (`x : a`) if `s1 >_a s2` implies `t[0 := s1] >_b t[0 := s2]`. -/
def IsSafeFor (Delta : List Kind) (Gamma : List ITy) (a b : ITy) (t : ITerm) : Prop :=
  forall s1 s2 : ITerm, IGt Delta Gamma a s1 s2 ->
    IGt Delta Gamma b (FTerm.tmSubst1 t s1) (FTerm.tmSubst1 t s2)

/-- Substitution-closed safety predicate `IsSafeAt Delta Gamma j body ret` for parameter index `j`:
under any well-kinded type substitution `omega` and any pair of well-typed term substitutions
`(g1, g2)` with `g1 >= g2` pointwise and `g1 j > g2 j` strictly, `body` decreases strictly. -/
def IsSafeAt (Delta : List Kind) (Gamma : List ITy) (j : Nat) (body : IPreterm) (ret : ITy) : Prop :=
  forall (Delta' : List Kind) (Gamma' : List ITy), CtxWF interpSig Delta' Gamma' ->
    forall (omega : Nat -> ITy),
      (forall i k, ctxGet Delta i = some k -> HasKind interpSig Delta' (omega i) k) ->
      forall (g1 g2 : Nat -> IPreterm),
        (forall i ty, ctxGet Gamma i = some ty ->
          HasType interpSig interpTermSig Delta' Gamma' (g1 i) (tySubst omega ty)) ->
        (forall i ty, ctxGet Gamma i = some ty ->
          HasType interpSig interpTermSig Delta' Gamma' (g2 i) (tySubst omega ty)) ->
        (forall i ty, ctxGet Gamma i = some ty ->
          IGe Delta' Gamma' (tySubst omega ty) (FTerm.mk (g1 i)) (FTerm.mk (g2 i))) ->
        (forall ty, ctxGet Gamma j = some ty ->
          IGt Delta' Gamma' (tySubst omega ty) (FTerm.mk (g1 j)) (FTerm.mk (g2 j))) ->
        IGt Delta' Gamma' (tySubst omega ret)
          (FTerm.mk (tmSubst g1 (tmTySubst omega body)))
          (FTerm.mk (tmSubst g2 (tmTySubst omega body)))

/-- `IsSafeAt` at index `0` directly implies Czajka & Kop's `IsSafeFor` (Definition 5.10). -/
theorem isSafeAt_zero_implies_isSafeFor {Delta : List Kind} {Gamma : List ITy} {a b : ITy}
    {body : IPreterm} (hwf : CtxWF interpSig Delta Gamma)
    (hsafe : IsSafeAt Delta (a :: Gamma) 0 body b) :
    IsSafeFor Delta Gamma a b (FTerm.mk body) := by
  intro s1 s2 hgt
  cases hgt.1 with | intro u1 hu1 => cases hgt.2.1 with | intro u2 hu2 =>
    have hgt' : IGt Delta Gamma a (FTerm.mk u1) (FTerm.mk u2) := by rw [<- hu1.1, <- hu2.1]; exact hgt
    have hcons : forall (u : IPreterm), HasType interpSig interpTermSig Delta Gamma u a ->
        forall i ty, ctxGet (a :: Gamma) i = some ty ->
          HasType interpSig interpTermSig Delta Gamma (consTm u Preterm.var i) (tySubst TyCon.tvar ty) :=
      fun u hu i ty hget => by
        rw [tySubst_var]
        cases i with | zero => cases Option.some.inj hget; exact hu | succ j => exact HasType.var hget (hwf j ty hget)
    have hres := hsafe Delta Gamma hwf TyCon.tvar (fun _ _ h => HasKind.tvar h)
      (consTm u1 Preterm.var) (consTm u2 Preterm.var) (hcons u1 hu1.2) (hcons u2 hu2.2)
      (fun i ty hget => by
        rw [tySubst_var]
        cases i with
        | zero => cases Option.some.inj hget; exact lemma4_16_igt_implies_ige hgt'
        | succ j => exact lemma4_14_ige_refl (Exists.intro (.var j) (And.intro rfl (HasType.var hget (hwf j ty hget)))))
      (fun ty hget => by rw [tySubst_var]; cases Option.some.inj hget; exact hgt')
    rw [tySubst_var, tmTySubst_var] at hres
    rw [hu1.1, hu2.1]; exact hres

/-- `IsSafeAt` is invariant under beta-conversion of the result type. -/
theorem isSafeAt_conv {Delta : List Kind} {Gamma : List ITy} {j : Nat} {body : IPreterm}
    {r1 r2 : ITy} (hc : TyConv interpSig r1 r2)
    (hk1 : HasKind interpSig Delta r1 .star) (hk2 : HasKind interpSig Delta r2 .star)
    (hs : IsSafeAt Delta Gamma j body r1) : IsSafeAt Delta Gamma j body r2 :=
  fun D' G' hwf omega ho g1 g2 hg1 hg2 hge hgt =>
    (openOrd_tyConv (tyConv_tySubst omega hc) (hasKind_tySubst hk1 ho) (hasKind_tySubst hk2 ho)).mp
      (hs D' G' hwf omega ho g1 g2 hg1 hg2 hge hgt)

/-- **Definition 5.10 (Safe Symbol Mapping, Czajka & Kop 2019, Section 5):** Each symbol `f` with
`n` type parameters and `k` term parameters interprets as `Lambda a_1..a_n. lam x_1..x_k. body`
whose body is safe for every term parameter `j < k`. -/
def IsSafeSymMap {S : TySig} (P : PFSSig S) (TM : TyConMap S) (J : SymMap P TM) : Prop :=
  forall f : P.Sym,
    exists body : IPreterm,
      J.mapSym f = mkTLams (P.tyArgKinds f)
        (mkLams ((P.tmArgTypes f).map (interpTyCon TM)) body) /\
      HasType interpSig interpTermSig (P.tyArgKinds f).reverse
        (((P.tmArgTypes f).map (interpTyCon TM)).reverse)
        body (interpTyCon TM (P.retType f)) /\
      forall j : Nat, j < (P.tmArgTypes f).length ->
        IsSafeAt (P.tyArgKinds f).reverse
          (((P.tmArgTypes f).map (interpTyCon TM)).reverse)
          j body (interpTyCon TM (P.retType f))

/-- Helper: pulling back an `IClosure` along a well-kinded/well-typed open substitution `(omega, g)`
preserves `OpenOrd R`. -/
theorem openOrd_subst {R : Nat -> Nat -> Prop} {Delta Delta' : List Kind} {Gamma Gamma' : List ITy}
    {sigma : ITy} {s t : IPreterm}
    (hst : OpenOrd R Delta Gamma sigma (FTerm.mk s) (FTerm.mk t)) {omega : Nat -> ITy}
    (ho : forall i k, ctxGet Delta i = some k -> HasKind interpSig Delta' (omega i) k)
    {g : Nat -> IPreterm}
    (hg : forall i ty, ctxGet Gamma i = some ty ->
      HasType interpSig interpTermSig Delta' Gamma' (g i) (tySubst omega ty)) :
    OpenOrd R Delta' Gamma' (tySubst omega sigma)
      (FTerm.mk (tmSubst g (tmTySubst omega s))) (FTerm.mk (tmSubst g (tmTySubst omega t))) := by
  have hty_of : forall {u : IPreterm}, FTerm.HasType interpSig interpTermSig Delta Gamma (FTerm.mk u) sigma ->
      FTerm.HasType interpSig interpTermSig Delta' Gamma'
        (FTerm.mk (tmSubst g (tmTySubst omega u))) (tySubst omega sigma) := fun hu => by
    cases hu with | intro p hp =>
      have h1 := lemma2_6_tmSubst (lemma2_6_tmTySubst hp.2 ho) (fun i ty hget => by
        rw [ctxGet_map] at hget; cases h0 : ctxGet Gamma i with
        | none => rw [h0] at hget; cases hget
        | some t0 => rw [h0] at hget; cases Option.some.inj hget; exact hg i t0 h0)
      exact Exists.intro (tmSubst g (tmTySubst omega p)) (And.intro (Quotient.sound
        (pretermEquiv_tmSubst (pretermEquiv_tmTySubst (fterm_mk_eq_iff.mp hp.1) (fun _ => Conv.refl _))
          (fun _ => pretermEquiv_refl _))) h1)
  refine And.intro (hty_of hst.1) (And.intro (hty_of hst.2.1) (fun C => ?_))
  let C' : IClosure Delta Gamma :=
    { omega := fun i => tySubst C.omega (omega i)
      omega_closed := fun i k h => hasKind_tySubst (ho i k h) C.omega_closed
      gamma := fun i => tmSubst C.gamma (tmTySubst C.omega (g i))
      gamma_typed := fun i ty h => by
        rw [<- tySubst_comp]
        refine lemma2_6_tmSubst (lemma2_6_tmTySubst (hg i ty h) C.omega_closed) (fun j _ hgj => ?_)
        rw [ctxGet_map] at hgj; cases h0 : ctxGet Gamma' j with
        | none => rw [h0] at hgj; cases hgj
        | some t0 => rw [h0] at hgj; cases Option.some.inj hgj; exact C.gamma_typed j t0 h0 }
  have hres := hst.2.2 C'
  have htm_eq : forall u, C'.apply (FTerm.mk u) = C.apply (FTerm.mk (tmSubst g (tmTySubst omega u))) := fun u => by
    show FTerm.mk (tmSubst C'.gamma (tmTySubst C'.omega u)) =
      FTerm.mk (tmSubst C.gamma (tmTySubst C.omega (tmSubst g (tmTySubst omega u))))
    rw [tmTySubst_tmSubst, tmSubst_comp, tmTySubst_comp]
  rw [(tySubst_comp C.omega omega sigma).symm, htm_eq s, htm_eq t] at hres; exact hres

/-- Helper: shifting an open ordering under `k` newly pushed term binders via `tmShiftN`. -/
theorem openOrd_tmShiftN {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma extra : List ITy}
    {sigma : ITy} {s t : ITerm} (hst : OpenOrd R Delta Gamma sigma s t) :
    OpenOrd R Delta (extra ++ Gamma) sigma
      (ftermTmShiftN extra.length s) (ftermTmShiftN extra.length t) := by
  have hget_shift : forall i ty, ctxGet Gamma i = some ty ->
      ctxGet (extra ++ Gamma) (i + extra.length) = some ty := by
    induction extra with
    | nil => exact fun _ _ h => h
    | cons _ rest ih =>
        intro i ty h
        rw [List.length_cons, show i + (rest.length + 1) = (i + rest.length) + 1 by omega]; exact ih i ty h
  have hty : forall {u : ITerm}, FTerm.HasType interpSig interpTermSig Delta Gamma u sigma ->
      FTerm.HasType interpSig interpTermSig Delta (extra ++ Gamma) (ftermTmShiftN extra.length u) sigma := fun hu => by
    cases hu with | intro p hp =>
      rw [hp.1]; exact Exists.intro (tmShiftN extra.length p) (And.intro rfl (hasType_tmRename hp.2 hget_shift))
  refine And.intro (hty hst.1) (And.intro (hty hst.2.1) (fun C => ?_))
  let C' : IClosure Delta Gamma :=
    { omega := C.omega, omega_closed := C.omega_closed, gamma := fun i => C.gamma (i + extra.length)
      gamma_typed := fun i ty h => C.gamma_typed (i + extra.length) ty (hget_shift i ty h) }
  have hact : forall u, C.apply (ftermTmShiftN extra.length u) = C'.apply u := fun u => by
    induction u using Quotient.ind with | _ p =>
      show FTerm.mk (tmSubst C.gamma (tmTySubst C.omega (tmShiftN extra.length p))) = _
      unfold tmShiftN; rw [tmTySubst_tmRename, tmSubst_tmRename]; rfl
  rw [hact s, hact t]; exact hst.2.2 C'

/-- Helper: monotonicity of `tmSubst g1 (tmTySubst omega u) >= tmSubst g2 (tmTySubst omega u)`
under pointwise `g1 >= g2` (combining Lemma 2.6 and Lemma 4.26). -/
theorem ige_tmSubst_tmTySubst {Delta Delta' : List Kind} {Gamma Gamma' : List ITy}
    {u : IPreterm} {tau : ITy} (hwf : CtxWF interpSig Delta Gamma)
    (hu : HasType interpSig interpTermSig Delta Gamma u tau) {omega : Nat -> ITy}
    (ho : forall i k, ctxGet Delta i = some k -> HasKind interpSig Delta' (omega i) k)
    {g1 g2 : Nat -> IPreterm}
    (hg1 : forall i ty, ctxGet Gamma i = some ty ->
      HasType interpSig interpTermSig Delta' Gamma' (g1 i) (tySubst omega ty))
    (hg2 : forall i ty, ctxGet Gamma i = some ty ->
      HasType interpSig interpTermSig Delta' Gamma' (g2 i) (tySubst omega ty))
    (hge : forall i ty, ctxGet Gamma i = some ty ->
      IGe Delta' Gamma' (tySubst omega ty) (FTerm.mk (g1 i)) (FTerm.mk (g2 i))) :
    IGe Delta' Gamma' (tySubst omega tau)
      (FTerm.mk (tmSubst g1 (tmTySubst omega u))) (FTerm.mk (tmSubst g2 (tmTySubst omega u))) := by
  have liftMap : forall {P : Nat -> ITy -> Prop},
      (forall i ty, ctxGet Gamma i = some ty -> P i (tySubst omega ty)) ->
      forall i ty, ctxGet (Gamma.map (tySubst omega)) i = some ty -> P i ty := fun hp i ty hget => by
    rw [ctxGet_map] at hget; cases h0 : ctxGet Gamma i with
    | none => rw [h0] at hget; cases hget
    | some ty0 => rw [h0] at hget; cases Option.some.inj hget; exact hp i ty0 h0
  exact lemma4_26_tmSubst_mono (liftMap (fun i ty0 h0 => hasKind_tySubst (hwf i ty0 h0) ho))
    (Exists.intro (tmTySubst omega u) (And.intro rfl (lemma2_6_tmTySubst hu ho)))
    (liftMap hg1) (liftMap hg2) (liftMap hge)

/-- **Lemma 5.11(1, Base):** Variable `Preterm.var j` is safe for index `j`. -/
theorem lemma5_11_var {Delta : List Kind} {Gamma : List ITy} {j : Nat} {ty : ITy}
    (hget : ctxGet Gamma j = some ty) : IsSafeAt Delta Gamma j (.var j) ty :=
  fun _ _ _ _ _ _ _ _ _ _ hgt => hgt ty hget

/-- **Lemma 5.11(1, Term Application Step):** If `t` is safe for `j` and `u` is well-typed, then
`t . u` is safe for `j` (inductive step of `x u_1 ... u_m`). -/
theorem lemma5_11_app {Delta : List Kind} {Gamma : List ITy} {j : Nat}
    {t u : IPreterm} {a b : ITy} (hwf : CtxWF interpSig Delta Gamma)
    (ht : IsSafeAt Delta Gamma j t (.tarr a b))
    (hu : HasType interpSig interpTermSig Delta Gamma u a) :
    IsSafeAt Delta Gamma j (.app t u) b := fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt => by
  have h1 := ht D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt
  have h2 := ige_tmSubst_tmTySubst hwf hu ho hg1 hg2 hge
  have hleft := lemma4_21_app_left h1 h2.1
  have hright := corollary4_27_app_right hwf' h1.2.1 h2
  exact lemma4_15_compat_gt_ge hleft hright

/-- **Lemma 5.11(1, Type Application Step):** If `t` is safe for `j` and `Delta |- phi : k`, then
`t * phi` is safe for `j`. -/
theorem lemma5_11_tapp {Delta : List Kind} {Gamma : List ITy} {j : Nat}
    {t : IPreterm} {k : Kind} {body phi : ITy}
    (ht : IsSafeAt Delta Gamma j t (.tforall k body))
    (hphi : HasKind interpSig Delta phi k) :
    IsSafeAt Delta Gamma j (.tapp t phi) (tySubst1 body phi) :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt => by
    rw [tySubst_tySubst1]
    exact lemma4_21_tapp_left (ht D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt) (hasKind_tySubst hphi ho)

/-- **Lemma 5.11(2a, Czajka & Kop 2019, Section 5):** If `t : nat` is safe for `j`, then
`mkLift sigma t` is safe for `j`. -/
theorem lemma5_11_lift {Delta : List Kind} {Gamma : List ITy} {j : Nat} {sigma : ITy}
    {t : IPreterm} (hks : HasKind interpSig Delta sigma .star)
    (ht : IsSafeAt Delta Gamma j t ITy.nat) :
    IsSafeAt Delta Gamma j (mkLift sigma t) sigma :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt =>
    lemma4_22_lift_mono (hasKind_tySubst hks ho) (ht D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt)

/-- **Lemma 5.11(2b, Czajka & Kop 2019, Section 5):** If `t : sigma` is safe for `j`, then
`mkFlatten sigma t` is safe for `j`. -/
theorem lemma5_11_flatten {Delta : List Kind} {Gamma : List ITy} {j : Nat} {sigma : ITy}
    {t : IPreterm} (ht : IsSafeAt Delta Gamma j t sigma) :
    IsSafeAt Delta Gamma j (mkFlatten sigma t) ITy.nat :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt =>
    lemma4_23_flatten_mono (ht D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt)

/-- **Lemma 5.11(3a, Czajka & Kop 2019, Section 5):** If `s1` is safe for `j` and `s2` is
well-typed at `sigma`, then `s1 + s2` is safe for `j`. -/
theorem lemma5_11_plus_left {Delta : List Kind} {Gamma : List ITy} {j : Nat} {sigma : ITy}
    {s1 s2 : IPreterm} (hwf : CtxWF interpSig Delta Gamma)
    (hs1 : IsSafeAt Delta Gamma j s1 sigma)
    (hs2 : HasType interpSig interpTermSig Delta Gamma s2 sigma) :
    IsSafeAt Delta Gamma j (mkBinOp .plus sigma s1 s2) sigma :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt => by
    have h1 := hs1 D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt
    have h2 := ige_tmSubst_tmTySubst hwf hs2 ho hg1 hg2 hge
    exact lemma4_15_compat_gt_ge (lemma4_25_plus_gt h1 h2.1).1 (lemma4_25_binOp_ge .plus h2 h1.2.1).2

/-- **Lemma 5.11(3b, Czajka & Kop 2019, Section 5):** If `s2` is safe for `j` and `s1` is
well-typed at `sigma`, then `s1 + s2` is safe for `j`. -/
theorem lemma5_11_plus_right {Delta : List Kind} {Gamma : List ITy} {j : Nat} {sigma : ITy}
    {s1 s2 : IPreterm} (hwf : CtxWF interpSig Delta Gamma)
    (hs1 : HasType interpSig interpTermSig Delta Gamma s1 sigma)
    (hs2 : IsSafeAt Delta Gamma j s2 sigma) :
    IsSafeAt Delta Gamma j (mkBinOp .plus sigma s1 s2) sigma :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt => by
    have h1 := ige_tmSubst_tmTySubst hwf hs1 ho hg1 hg2 hge
    have h2 := hs2 D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt
    exact lemma4_15_compat_gt_ge (lemma4_25_plus_gt h2 h1.1).2 (lemma4_25_binOp_ge .plus h1 h2.2.1).1

/-- **Lemma 5.11(4a, Czajka & Kop 2019, Section 5):** If `s1` is safe for `j` and
`s2 >= lift_sigma(1)`, then `s1 * s2` is safe for `j`. -/
theorem lemma5_11_mult_left {Delta : List Kind} {Gamma : List ITy} {j : Nat} {sigma : ITy}
    {s1 s2 : IPreterm} (hwf : CtxWF interpSig Delta Gamma)
    (hs1 : IsSafeAt Delta Gamma j s1 sigma)
    (hs2_ty : HasType interpSig interpTermSig Delta Gamma s2 sigma)
    (hs2_ge : IGe Delta Gamma sigma (FTerm.mk s2) (FTerm.mk (mkLift sigma (mkNat 1)))) :
    IsSafeAt Delta Gamma j (mkBinOp .mult sigma s1 s2) sigma :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt => by
    have h1 := hs1 D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt
    have h2 := ige_tmSubst_tmTySubst hwf hs2_ty ho hg1 hg2 hge
    have hpos := openOrd_subst hs2_ge ho hg1
    exact lemma4_15_compat_gt_ge (lemma4_25_mult_gt h1 hpos).1 (lemma4_25_binOp_ge .mult h2 h1.2.1).2

/-- **Lemma 5.11(4b, Czajka & Kop 2019, Section 5):** If `s2` is safe for `j` and
`s1 >= lift_sigma(1)`, then `s1 * s2` is safe for `j`. -/
theorem lemma5_11_mult_right {Delta : List Kind} {Gamma : List ITy} {j : Nat} {sigma : ITy}
    {s1 s2 : IPreterm} (hwf : CtxWF interpSig Delta Gamma)
    (hs1_ty : HasType interpSig interpTermSig Delta Gamma s1 sigma)
    (hs1_ge : IGe Delta Gamma sigma (FTerm.mk s1) (FTerm.mk (mkLift sigma (mkNat 1))))
    (hs2 : IsSafeAt Delta Gamma j s2 sigma) :
    IsSafeAt Delta Gamma j (mkBinOp .mult sigma s1 s2) sigma :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt => by
    have h1 := ige_tmSubst_tmTySubst hwf hs1_ty ho hg1 hg2 hge
    have h2 := hs2 D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt
    have hpos := openOrd_subst hs1_ge ho hg1
    exact lemma4_15_compat_gt_ge (lemma4_25_mult_gt h2 hpos).2 (lemma4_25_binOp_ge .mult h1 h2.2.1).1

/-- **Lemma 5.11(5a, Czajka & Kop 2019, Section 5):** If `body` is safe for `j + 1` under
`a :: Gamma`, then `lam (y : a). body` is safe for `j` under `Gamma`. -/
theorem lemma5_11_lam {Delta : List Kind} {Gamma : List ITy} {j : Nat} {a b : ITy}
    {body : IPreterm} (hka : HasKind interpSig Delta a .star)
    (hbody : IsSafeAt Delta (a :: Gamma) (j + 1) body b) :
    IsSafeAt Delta Gamma j (.lam a body) (.tarr a b) :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt => by
    have hka' := hasKind_tySubst hka ho
    have hup_ty : forall (g : Nat -> IPreterm),
        (forall i ty, ctxGet Gamma i = some ty -> HasType interpSig interpTermSig D' G' (g i) (tySubst omega ty)) ->
        forall i ty, ctxGet (a :: Gamma) i = some ty ->
          HasType interpSig interpTermSig D' (tySubst omega a :: G') (upTmSubst g i) (tySubst omega ty) :=
      fun g hgt_g i ty hget => by
        cases i with
        | zero => cases Option.some.inj hget; exact HasType.var rfl hka'
        | succ m => exact hasType_tmShift (hgt_g m ty hget)
    exact lemma4_24_lam_mono hka' (hbody D' (tySubst omega a :: G') (ctxWF_cons hwf' hka') omega ho
      (upTmSubst g1) (upTmSubst g2) (hup_ty g1 hg1) (hup_ty g2 hg2) (fun i ty hget => by
        cases i with
        | zero => cases Option.some.inj hget
                  exact lemma4_14_ige_refl (Exists.intro (.var 0) (And.intro rfl (HasType.var rfl hka')))
        | succ m => exact openOrd_tmShiftN (extra := [tySubst omega a]) (hge m ty hget))
      (fun ty hget => openOrd_tmShiftN (extra := [tySubst omega a]) (hgt ty hget)))

/-- **Lemma 5.11(5b, Czajka & Kop 2019, Section 5):** If `body` is safe for `j` under
`(k :: Delta, Gamma.map tyShift)`, then `Lambda (alpha : k). body` is safe for `j`. -/
theorem lemma5_11_tlam {Delta : List Kind} {Gamma : List ITy} {j : Nat} {k : Kind} {ret : ITy}
    {body : IPreterm} (hbody : IsSafeAt (k :: Delta) (Gamma.map tyShift) j body ret) :
    IsSafeAt Delta Gamma j (.tlam k body) (.tforall k ret) :=
  fun D' G' hwf' omega ho g1 g2 hg1 hg2 hge hgt => by
    have htm_eq : forall u, tmTyShift u = tmTySubst (fun i => .tvar (i + 1)) u := fun u => by
      have := tmTySubst_tmTyRename (S := interpSig) (F := interpTermSig) TyCon.tvar (fun i => i + 1) u
      rw [tmTySubst_var] at this; exact this
    have hshift_eq : forall ty, tySubst (upTySubst omega) (tyShift ty) = tyShift (tySubst omega ty) := fun ty => by
      unfold tyShift; rw [tySubst_tyRename, tyRename_tySubst]; rfl
    have hty_shift_ord : forall {R : Nat -> Nat -> Prop} {ty : ITy} {x y : ITerm}, OpenOrd R D' G' ty x y ->
        OpenOrd R (k :: D') (G'.map tyShift) (tyShift ty)
          (FTerm.tySubst (fun i => .tvar (i + 1)) x) (FTerm.tySubst (fun i => .tvar (i + 1)) y) :=
      fun {_ ty x y} hxy => by
        have hty1 : forall {u : ITerm}, FTerm.HasType interpSig interpTermSig D' G' u ty ->
            FTerm.HasType interpSig interpTermSig (k :: D') (G'.map tyShift)
              (FTerm.tySubst (fun i => .tvar (i + 1)) u) (tyShift ty) := fun hu => by
          cases hu with | intro p hp =>
            rw [hp.1]; exact Exists.intro (tmTyShift p) (And.intro (by rw [htm_eq]; rfl) (hasType_tmTyShift hp.2))
        refine And.intro (hty1 hxy.1) (And.intro (hty1 hxy.2.1) (fun C => ?_))
        let C' : IClosure D' G' :=
          { omega := fun i => C.omega (i + 1), omega_closed := fun i ki hg => C.omega_closed (i + 1) ki hg
            gamma := C.gamma, gamma_typed := fun i ty0 hg => by
              have h0 := C.gamma_typed i (tyShift ty0) (by rw [ctxGet_map, hg]; rfl)
              unfold tyShift at h0; rwa [tySubst_tyRename] at h0 }
        have hact : forall u, C.apply (FTerm.tySubst (fun i => .tvar (i + 1)) u) = C'.apply u := fun u => by
          induction u using Quotient.ind with | _ p =>
            show FTerm.mk (tmSubst C.gamma (tmTySubst C.omega (tmTySubst (fun i => .tvar (i + 1)) p))) = _
            rw [tmTySubst_comp]; rfl
        rw [show tySubst C.omega (tyShift ty) = tySubst C'.omega ty by unfold tyShift; rw [tySubst_tyRename],
          hact x, hact y]
        exact hxy.2.2 C'
    have liftMap : forall {P : Nat -> ITy -> Prop}, (forall i t0, ctxGet Gamma i = some t0 -> P i (tyShift t0)) ->
        forall i ty, ctxGet (Gamma.map tyShift) i = some ty -> P i ty := fun hp i ty hg => by
      rw [ctxGet_map] at hg; cases h0 : ctxGet Gamma i with
      | none => rw [h0] at hg; cases hg
      | some t0 => rw [h0] at hg; cases Option.some.inj hg; exact hp i t0 h0
    exact lemma4_24_tlam_mono (hbody (k :: D') (G'.map tyShift) (ctxWF_tyShift hwf') (upTySubst omega)
      (fun i ki hg => by cases i with | zero => exact HasKind.tvar hg | succ m => exact hasKind_tyShift (ho m ki hg))
      (fun i => tmTyShift (g1 i)) (fun i => tmTyShift (g2 i))
      (liftMap (fun i t0 h0 => by rw [hshift_eq]; exact hasType_tmTyShift (hg1 i t0 h0)))
      (liftMap (fun i t0 h0 => by rw [hshift_eq]; exact hasType_tmTyShift (hg2 i t0 h0)))
      (liftMap (fun i t0 h0 => by
        rw [hshift_eq, htm_eq, htm_eq]; exact hty_shift_ord (R := fun n m => m <= n) (hge i t0 h0)))
      (fun ty hg => by
        rw [ctxGet_map] at hg; cases h0 : ctxGet Gamma j with
        | none => rw [h0] at hg; cases hg
        | some t0 =>
            rw [h0] at hg; cases Option.some.inj hg; rw [hshift_eq, htm_eq, htm_eq]
            exact hty_shift_ord (R := fun n m => m < n) (hgt t0 h0)))

/-- Helper: `ctxGet` on `a.reverse ++ b` extracts the reversed elements cleanly. -/
theorem ctxGet_reverse_append_left {alpha : Type} :
    forall (xs ys : List alpha) (i : Nat), i < xs.length -> ctxGet (xs.reverse ++ ys) i = ctxGet xs.reverse i
  | [], _, _, hi => by cases hi
  | x :: xs, ys, i, hi => by
      have haux : forall (l1 l2 : List alpha) (n : Nat), n < l1.length -> ctxGet (l1 ++ l2) n = ctxGet l1 n := by
        intro l1 l2; induction l1 with
        | nil => exact fun _ h => by cases h
        | cons _ _ ih => intro n hn; cases n with | zero => rfl | succ m => exact ih m (Nat.lt_of_succ_lt_succ hn)
      exact haux (x :: xs).reverse ys i (by rw [List.length_reverse]; exact hi)

/-- Helper: `consTys` preserves well-kindedness when applied to a `TysHasKind` spine. -/
theorem hasKind_consTys {S : TySig} {Delta : List Kind} :
    forall {tys : List (TyCon S)} {ks : List Kind} {sigma : Nat -> TyCon S} {Delta0 : List Kind},
      TysHasKind S Delta tys ks ->
      (forall i k, ctxGet Delta0 i = some k -> HasKind S Delta (sigma i) k) ->
      forall i k, ctxGet (ks.reverse ++ Delta0) i = some k ->
        HasKind S Delta (consTys tys sigma i) k
  | [], [], _, _, .nil, hs, i, k, hg => hs i k hg
  | ty :: tys, k0 :: ks, sigma, Delta0, .cons hty hrest, hs, i, k, hg => by
      rw [List.reverse_cons, List.append_assoc] at hg
      exact hasKind_consTys hrest (fun j kj hgj => by
        cases j with | zero => cases Option.some.inj hgj; exact hty | succ m => exact hs m kj hgj) i k hg

/-- Helper: `consTms` preserves typing when applied to a `TmsHasType` spine. -/
theorem hasType_consTms {S : TySig} {F : TermSig S} {Delta : List Kind} {Gamma : List (TyCon S)} :
    forall {us : List (Preterm S F)} {as : List (TyCon S)} {gamma : Nat -> Preterm S F}
      {Gamma0 : List (TyCon S)},
      TmsHasType S F Delta Gamma us as ->
      (forall i ty, ctxGet Gamma0 i = some ty -> HasType S F Delta Gamma (gamma i) ty) ->
      forall i ty, ctxGet (as.reverse ++ Gamma0) i = some ty ->
        HasType S F Delta Gamma (consTms us gamma i) ty
  | [], [], _, _, .nil, hg, i, ty, hget => hg i ty hget
  | u :: us, a :: as, gamma, Gamma0, .cons hu hrest, hg, i, ty, hget => by
      rw [List.reverse_cons, List.append_assoc] at hget
      exact hasType_consTms hrest (fun j tj hgj => by
        cases j with | zero => cases Option.some.inj hgj; exact hu | succ m => exact hg m tj hgj) i ty hget

/-- Helper: `upTmSubstN post.length` lookup on `post.reverse ++ Gamma0`. -/
theorem upTmSubstN_eval {S : TySig} {F : TermSig S} :
    forall (n : Nat) (gamma : Nat -> Preterm S F) (i : Nat),
      (i < n -> upTmSubstN n gamma i = .var i) /\ (n <= i -> upTmSubstN n gamma i = tmShiftN n (gamma (i - n)))
  | 0, _, _ => And.intro (fun h => by cases h) (fun _ => by
      simp only [upTmSubstN, Nat.sub_zero, tmShiftN]
      rw [show (fun x => x + 0) = id by funext x; exact Nat.add_zero x, tmRename_id])
  | n + 1, gamma, i => by
      rw [upTmSubstN_succ_right]; cases i with
      | zero => exact And.intro (fun _ => rfl) (fun h => by cases h)
      | succ j =>
          have ih := upTmSubstN_eval n gamma j
          exact And.intro (fun hlt => by simp only [upTmSubst, ih.1 (Nat.lt_of_succ_lt_succ hlt)]; rfl)
            (fun hge => by
              simp only [upTmSubst, ih.2 (Nat.le_of_succ_le_succ hge), tmShift, tmShiftN, tmRename_comp]
              rw [Nat.succ_sub_succ j n]; rfl)

/-- Helper: `TysHasKind` is preserved by `interpTyCon`. -/
theorem tysHasKind_interpTyCon {S : TySig} (TM : TyConMap S) {Delta : List Kind}
    {tys : List (TyCon S)} {ks : List Kind} (h : TysHasKind S Delta tys ks) :
    TysHasKind interpSig Delta (tys.map (interpTyCon TM)) ks := by
  induction h with
  | nil => exact TysHasKind.nil
  | cons hk _ ih => exact TysHasKind.cons (interpTyCon_hasKind TM hk) ih

/-- Helper: `TmsHasType` is preserved by `interpPreterm`. -/
theorem tmsHasType_interpPreterm {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    {Delta : List Kind} {Gamma : List (TyCon S)} {us : List (Preterm S P.toTermSig)}
    {as : List (TyCon S)} (h : TmsHasType S P.toTermSig Delta Gamma us as) :
    TmsHasType interpSig interpTermSig Delta (Gamma.map (interpTyCon TM))
      (us.map (interpPreterm TM J)) (as.map (interpTyCon TM)) := by
  induction h with
  | nil => exact TmsHasType.nil
  | cons hu _ ih => exact TmsHasType.cons (lemma5_5_interpPreterm_hasType TM J hu) ih

/-- Helper: `mkLams` preserves `OpenOrd R` for any list of well-kinded binder types (iterated Lemma 4.24). -/
theorem openOrd_mkLams {R : Nat -> Nat -> Prop} {Delta : List Kind} :
    forall (tys : List ITy) {Gamma : List ITy} {ret : ITy} {t s : IPreterm},
      (forall ty, List.Mem ty tys -> HasKind interpSig Delta ty .star) ->
      OpenOrd R Delta (tys.reverse ++ Gamma) ret (FTerm.mk t) (FTerm.mk s) ->
      OpenOrd R Delta Gamma (mkArrs tys ret) (FTerm.mk (mkLams tys t)) (FTerm.mk (mkLams tys s))
  | [], _, _, _, _, _, h => h
  | a :: rest, _, _, _, _, hall, h => by
      rw [List.reverse_cons, List.append_assoc] at h
      exact lemma4_24_lam_mono (hall a List.mem_cons_self)
        (openOrd_mkLams rest (fun ty hm => hall ty (List.mem_cons_of_mem a hm)) h)

/-- Helper: `interpPreterm` distributes over `pfsApp`. -/
theorem interpPreterm_pfsApp {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (f : P.Sym) (tys : List (TyCon S)) (args : List (Preterm S P.toTermSig)) :
    interpPreterm TM J (pfsApp P f tys args) =
    mkApps (mkTApps (J.mapSym f) (tys.map (interpTyCon TM))) (args.map (interpPreterm TM J)) := by
  have h1 : forall (ts : List (TyCon S)) (u : Preterm S P.toTermSig),
      interpPreterm TM J (mkTApps u ts) = mkTApps (interpPreterm TM J u) (ts.map (interpTyCon TM)) := by
    intro ts; induction ts with | nil => intro _; rfl | cons ty rest ih => intro u; exact ih (.tapp u ty)
  have h2 : forall (us : List (Preterm S P.toTermSig)) (u : Preterm S P.toTermSig),
      interpPreterm TM J (mkApps u us) = mkApps (interpPreterm TM J u) (us.map (interpPreterm TM J)) := by
    intro us; induction us with | nil => intro _; rfl | cons a rest ih => intro u; exact ih (.app u a)
  unfold pfsApp; rw [h2, h1]; rfl

/-- **Lemma 5.12 (Monotonicity of `>^J`, Czajka & Kop 2019, Section 5):** If `J` is safe, then
`PFSGt TM J` is monotonic under every typed `PFSContext` (both full and partial symbol applications). -/
theorem lemma5_12_pfsGt_monotonic {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (hsafe : IsSafeSymMap P TM J) {Dh : List Kind} {Gh : List (TyCon S)} {th : TyCon S}
    {s1 s2 : FTerm S P.toTermSig} (hgt : PFSGt TM J Dh Gh th s1 s2) :
    forall {D : List Kind} {G : List (TyCon S)} {res : TyCon S}
      (C : PFSContext P Dh Gh th D G res), CtxWF S D G ->
      PFSGt TM J D G res (C.plug s1) (C.plug s2) := by
  intro D G res C; induction C with
  | hole _ => exact fun _ => hgt
  | @lam D0 G0 ty ret hty C0 ih =>
      intro hwf; unfold PFSGt; simp only [PFSContext.plug, interpTerm_lam]
      exact lemma4_24_lam_mono (interpTyCon_hasKind TM hty) (ih (ctxWF_cons hwf hty))
  | @tlam D0 G0 k ret C0 ih =>
      intro hwf; have hres := ih (ctxWF_tyShift (k := k) hwf)
      unfold PFSGt at hres; unfold PFSGt; simp only [PFSContext.plug, interpTerm_tlam]
      rw [show List.map (interpTyCon TM) (List.map tyShift G0) = List.map tyShift (List.map (interpTyCon TM) G0) by
        rw [List.map_map, List.map_map]; congr 1; funext x; exact interpTyCon_tyShift TM x] at hres
      exact lemma4_24_tlam_mono hres
  | @appL D0 G0 a b u hu C0 ih =>
      intro hwf; unfold PFSGt; simp only [PFSContext.plug, interpTerm_app]
      exact lemma4_21_app_left (ih hwf)
        (Exists.intro (interpPreterm TM J u) (And.intro rfl (lemma5_5_interpPreterm_hasType TM J hu)))
  | @tappL D0 G0 k body ty hty C0 ih =>
      intro hwf; unfold PFSGt; simp only [PFSContext.plug, interpTerm_tapp]
      rw [lemma5_3_interpTyCon_tySubst1]; exact lemma4_21_tapp_left (ih hwf) (interpTyCon_hasKind TM hty)
  | @conv D0 G0 tau tau' hc hk C0 ih =>
      intro hwf; have hih := ih hwf
      exact (openOrd_tyConv (interpTyCon_tyConv TM hc) (fterm_hasType_kind hih.1) (interpTyCon_hasKind TM hk)).mp hih
  | @appHead D0 G0 f tys preTys argTy postTys preArgs hsplit htys hpre C0 ih =>
      intro hwf; have hih := ih hwf; have hwfI := interpTyCon_ctxWF TM hwf
      cases hsafe f with | intro body hbody =>
        have hsafe_post := hbody.2.2 postTys.length (by rw [hsplit, List.length_append, List.length_cons]; omega)
        cases hih.1 with | intro q1 hq1 => cases hih.2.1 with | intro q2 hq2 =>
          let tysI := tys.map (interpTyCon TM); let preArgsI := preArgs.map (interpPreterm TM J)
          let omegaI : Nat -> ITy := consTys tysI TyCon.tvar
          have hty_sub : forall x, interpTyCon TM (tySubst (consTys tys TyCon.tvar) x) =
              tySubst omegaI (interpTyCon TM x) := fun x => by
            rw [lemma5_3_interpTyCon_tySubst, interpTyCon_consTys]; rfl
          have hpreI : TmsHasType interpSig interpTermSig D0 (G0.map (interpTyCon TM))
              preArgsI ((preTys.map (interpTyCon TM)).map (tySubst omegaI)) := by
            have h0 := tmsHasType_interpPreterm TM J hpre
            rw [show List.map (interpTyCon TM) (List.map (tySubst (consTys tys TyCon.tvar)) preTys) =
                List.map (tySubst omegaI) (List.map (interpTyCon TM) preTys) by
              rw [List.map_map, List.map_map]; congr 1; funext x; exact hty_sub x] at h0; exact h0
          let postTysI := (postTys.map (interpTyCon TM)).map (tySubst omegaI)
          let preTysI := (preTys.map (interpTyCon TM)).map (tySubst omegaI)
          let argTyI := tySubst omegaI (interpTyCon TM argTy)
          have homegaI_k : forall i k, ctxGet (P.tyArgKinds f).reverse i = some k ->
              HasKind interpSig D0 (omegaI i) k := by
            have h0 := hasKind_consTys (tysHasKind_interpTyCon TM htys)
              (Delta0 := []) (sigma := TyCon.tvar) (fun _ _ h => by cases h)
            rwa [List.append_nil] at h0
          have hpost_k : forall ty, List.Mem ty postTysI -> HasKind interpSig D0 ty .star := fun ty hm => by
            cases List.mem_map.mp hm with | intro t1 ht1 => cases List.mem_map.mp ht1.1 with | intro t0 ht0 =>
              rw [<- ht1.2, <- ht0.2]
              exact hasKind_tySubst (interpTyCon_hasKind TM (P.tmArgTypes_kind f t0
                (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht0.1)))) homegaI_k
          have hctx_rev : ((P.tmArgTypes f).map (interpTyCon TM)).reverse =
              (postTys.map (interpTyCon TM)).reverse ++
                interpTyCon TM argTy :: (preTys.map (interpTyCon TM)).reverse := by
            rw [hsplit, List.map_append, List.map_cons, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
          let g1 : Nat -> IPreterm := upTmSubstN postTysI.length (consTm q1 (consTms preArgsI Preterm.var))
          let g2 : Nat -> IPreterm := upTmSubstN postTysI.length (consTm q2 (consTms preArgsI Preterm.var))
          have hG'_wf : CtxWF interpSig D0 (postTysI.reverse ++ G0.map (interpTyCon TM)) := by
            have haux : forall (l : List ITy), (forall ty, List.Mem ty l -> HasKind interpSig D0 ty .star) ->
                CtxWF interpSig D0 (l ++ G0.map (interpTyCon TM)) := by
              intro l; induction l with
              | nil => exact fun _ => hwfI
              | cons a _ ihr =>
                  exact fun hl => ctxWF_cons (ihr (fun ty hm => hl ty (List.mem_cons_of_mem a hm)))
                    (hl a List.mem_cons_self)
            exact haux postTysI.reverse (fun ty hm => hpost_k ty (List.mem_reverse.mp hm))
          have hpost_len : postTysI.length = postTys.length := by simp only [postTysI, List.length_map]
          have hget_post : forall i ty, i < postTys.length ->
              ctxGet ((P.tmArgTypes f).map (interpTyCon TM)).reverse i = some ty ->
              ctxGet (postTysI.reverse ++ G0.map (interpTyCon TM)) i = some (tySubst omegaI ty) :=
            fun i ty hlt hget => by
              rw [hctx_rev, ctxGet_reverse_append_left (postTys.map (interpTyCon TM)) _ i
                (by rw [List.length_map]; exact hlt)] at hget
              rw [ctxGet_reverse_append_left postTysI _ i (by rw [hpost_len]; exact hlt),
                show postTysI.reverse = (postTys.map (interpTyCon TM)).reverse.map (tySubst omegaI) by
                  simp only [postTysI, List.map_reverse], ctxGet_map, hget]; rfl
          have hskip_n : forall (l1 l2 : List ITy) (n : Nat), ctxGet (l1 ++ l2) (l1.length + n) = ctxGet l2 n := by
            intro l1 l2; induction l1 with
            | nil => intro n; simp only [List.nil_append, List.length_nil, Nat.zero_add]
            | cons _ _ ih1 => intro n; rw [List.length_cons, Nat.add_right_comm]; exact ih1 n
          have hlen1 : (postTys.map (interpTyCon TM)).reverse.length = postTys.length := by
            rw [List.length_reverse, List.length_map]
          have hget_pre : forall k ty,
              ctxGet ((P.tmArgTypes f).map (interpTyCon TM)).reverse (postTys.length + 1 + k) = some ty ->
              ctxGet (preTys.map (interpTyCon TM)).reverse k = some ty := fun k ty hget => by
            rw [hctx_rev, <- hlen1, Nat.add_assoc, hskip_n, Nat.add_comm 1 k] at hget; exact hget
          have hget_mid : forall ty, ctxGet ((P.tmArgTypes f).map (interpTyCon TM)).reverse postTys.length = some ty ->
              ty = interpTyCon TM argTy := fun ty hget => by
            rw [hctx_rev, <- hlen1, <- Nat.add_zero (postTys.map (interpTyCon TM)).reverse.length, hskip_n] at hget
            exact (Option.some.inj hget).symm
          have hshift_ty : forall {u : IPreterm} {t0 : ITy},
              HasType interpSig interpTermSig D0 (G0.map (interpTyCon TM)) u t0 ->
              HasType interpSig interpTermSig D0 (postTysI.reverse ++ G0.map (interpTyCon TM))
                (tmShiftN postTysI.length u) t0 := fun hu =>
            hasType_tmRename hu (fun r tr hgr => by
              have h0 := hskip_n postTysI.reverse (G0.map (interpTyCon TM)) r
              rw [List.length_reverse, Nat.add_comm] at h0; rwa [h0])
          have hg_ty : forall (q : IPreterm), HasType interpSig interpTermSig D0 (G0.map (interpTyCon TM)) q argTyI ->
              forall i ty, ctxGet ((P.tmArgTypes f).map (interpTyCon TM)).reverse i = some ty ->
                HasType interpSig interpTermSig D0 (postTysI.reverse ++ G0.map (interpTyCon TM))
                  (upTmSubstN postTysI.length (consTm q (consTms preArgsI Preterm.var)) i) (tySubst omegaI ty) :=
            fun q hq i ty hget => by
              cases Nat.lt_or_ge i postTys.length with
              | inl hlt =>
                  rw [(upTmSubstN_eval postTysI.length _ i).1 (by rw [hpost_len]; exact hlt)]
                  exact HasType.var (hget_post i ty hlt hget) (hG'_wf i _ (hget_post i ty hlt hget))
              | inr hge =>
                  rw [(upTmSubstN_eval postTysI.length _ i).2 (by rw [hpost_len]; exact hge)]
                  cases hdiff : i - postTysI.length with
                  | zero =>
                      have hieq : i = postTys.length := by omega
                      subst hieq; rw [hget_mid ty hget]; exact hshift_ty hq
                  | succ k =>
                      have hieq : i = postTys.length + 1 + k := by omega
                      subst hieq; exact hshift_ty (hasType_consTms hpreI (Gamma0 := []) (gamma := Preterm.var)
                        (fun _ _ h => by cases h) k (tySubst omegaI ty)
                        (by rw [List.append_nil, <- List.map_reverse, ctxGet_map, hget_pre k ty hget]; rfl))
          have hq1_ty : HasType interpSig interpTermSig D0 (G0.map (interpTyCon TM)) q1 argTyI := by
            dsimp only [argTyI]; rw [<- hty_sub]; exact hq1.2
          have hq2_ty : HasType interpSig interpTermSig D0 (G0.map (interpTyCon TM)) q2 argTyI := by
            dsimp only [argTyI]; rw [<- hty_sub]; exact hq2.2
          have hgt_q : IGt D0 (G0.map (interpTyCon TM)) argTyI (FTerm.mk q1) (FTerm.mk q2) := by
            dsimp only [argTyI]; rw [<- hty_sub, <- hq1.1, <- hq2.1]; exact hih
          have hgt_mid : IGt D0 (postTysI.reverse ++ G0.map (interpTyCon TM)) argTyI
              (FTerm.mk (g1 postTys.length)) (FTerm.mk (g2 postTys.length)) := by
            have hle : postTysI.length <= postTys.length := by rw [hpost_len]; exact Nat.le_refl _
            dsimp only [g1, g2]
            rw [(upTmSubstN_eval postTysI.length _ _).2 hle, (upTmSubstN_eval postTysI.length _ _).2 hle,
              show postTys.length - postTysI.length = 0 by rw [hpost_len, Nat.sub_self]]
            have hs := openOrd_tmShiftN (extra := postTysI.reverse) hgt_q; rwa [List.length_reverse] at hs
          have hge_all : forall i ty, ctxGet ((P.tmArgTypes f).map (interpTyCon TM)).reverse i = some ty ->
              IGe D0 (postTysI.reverse ++ G0.map (interpTyCon TM)) (tySubst omegaI ty)
                (FTerm.mk (g1 i)) (FTerm.mk (g2 i)) := fun i ty hget => by
            cases Nat.lt_or_ge i postTys.length with
            | inl hlt =>
                have hlt' : i < postTysI.length := by rw [hpost_len]; exact hlt
                have h1 := (upTmSubstN_eval postTysI.length (consTm q1 (consTms preArgsI Preterm.var)) i).1 hlt'
                dsimp only [g1, g2]; rw [h1, (upTmSubstN_eval postTysI.length _ i).1 hlt']
                exact lemma4_14_ige_refl (Exists.intro (.var i)
                  (And.intro rfl (by rw [<- h1]; exact hg_ty q1 hq1_ty i ty hget)))
            | inr hge => cases hdiff : i - postTysI.length with
              | zero =>
                  have hieq : i = postTys.length := by omega
                  subst hieq; rw [hget_mid ty hget]; exact lemma4_16_igt_implies_ige hgt_mid
              | succ k =>
                  have hge' : postTysI.length <= i := by rw [hpost_len]; exact hge
                  have h1 := (upTmSubstN_eval postTysI.length (consTm q1 (consTms preArgsI Preterm.var)) i).2 hge'
                  dsimp only [g1, g2]; rw [h1, (upTmSubstN_eval postTysI.length _ i).2 hge', hdiff]
                  exact lemma4_14_ige_refl (Exists.intro _
                    (And.intro rfl (by have ht := hg_ty q1 hq1_ty i ty hget; rwa [h1, hdiff] at ht)))
          have hgt_lams := openOrd_mkLams postTysI hpost_k
            (hsafe_post D0 (postTysI.reverse ++ G0.map (interpTyCon TM)) hG'_wf omegaI homegaI_k
              g1 g2 (hg_ty q1 hq1_ty) (hg_ty q2 hq2_ty) hge_all
              (fun ty hget => by rw [hget_mid ty hget]; exact hgt_mid))
          have hred_side : forall (q : IPreterm),
              IStepStar (FTerm.app (FTerm.mk (interpPreterm TM J (pfsApp P f tys preArgs))) (FTerm.mk q))
                (FTerm.mk (mkLams postTysI (tmSubst (upTmSubstN postTysI.length
                  (consTm q (consTms preArgsI Preterm.var))) (tmTySubst omegaI body)))) := fun q => by
            rw [interpPreterm_pfsApp, hbody.1]
            have hstep1 := istepStar_mkTLams_mkTApps (P.tyArgKinds f) tysI TyCon.tvar
              (mkLams ((P.tmArgTypes f).map (interpTyCon TM)) body)
              (by rw [List.length_map]; exact tysHasKind_length htys)
            rw [upTySubstN_var, tmTySubst_var, tmTySubst_mkLams,
              show List.map (tySubst omegaI) (List.map (interpTyCon TM) (P.tmArgTypes f)) =
                preTysI ++ argTyI :: postTysI by
                rw [hsplit, List.map_append, List.map_cons, List.map_append, List.map_cons]] at hstep1
            have happ_eq : forall (l : List IPreterm) (y : IPreterm),
                FTerm.app (FTerm.mk (mkApps y l)) (FTerm.mk q) = FTerm.mk (mkApps y (l ++ [q])) := by
              intro l; induction l with | nil => exact fun _ => rfl | cons a _ ihr => exact fun y => ihr (.app y a)
            have hstep1' : IStepStar (FTerm.app (FTerm.mk (mkApps (mkTApps (mkTLams (P.tyArgKinds f)
                  (mkLams ((P.tmArgTypes f).map (interpTyCon TM)) body)) tysI) preArgsI)) (FTerm.mk q))
                (FTerm.mk (mkApps (mkLams ((preTysI ++ [argTyI]) ++ postTysI) (tmTySubst omegaI body))
                  (preArgsI ++ [q]))) := by
              rw [happ_eq preArgsI, List.append_assoc, List.singleton_append, <- mkFApps_mk, <- mkFApps_mk]
              exact istepStar_mkFApps hstep1 _
            have hstep2 := istepStar_mkLams_mkApps (preTysI ++ [argTyI]) postTysI (preArgsI ++ [q])
              Preterm.var (tmTySubst omegaI body) (by
                simp only [List.length_append, List.length_singleton, preArgsI, preTysI, List.length_map]
                rw [tmsHasType_length hpre, List.length_map])
            rw [upTmSubstN_var, tmSubst_var] at hstep2
            have hcons_eq : forall (l : List IPreterm) (g : Nat -> IPreterm),
                consTms (l ++ [q]) g = consTm q (consTms l g) := by
              intro l; induction l with | nil => exact fun _ => rfl | cons a _ ihr => exact fun g => ihr (consTm a g)
            rw [hcons_eq preArgsI] at hstep2; exact RedStar.trans hstep1' hstep2
          have hpost_map : List.map (interpTyCon TM) (List.map (tySubst (consTys tys TyCon.tvar)) postTys) =
              postTysI := by simp only [postTysI, List.map_map]; congr 1; funext x; exact hty_sub x
          unfold PFSGt; rw [interpTyCon_mkArrs, hpost_map, hty_sub]
          simp only [PFSContext.plug, interpTerm_app]
          change IGt D0 (G0.map (interpTyCon TM)) _
            (FTerm.app (FTerm.mk (interpPreterm TM J (pfsApp P f tys preArgs))) (interpTerm TM J (C0.plug s1)))
            (FTerm.app (FTerm.mk (interpPreterm TM J (pfsApp P f tys preArgs))) (interpTerm TM J (C0.plug s2)))
          rw [hq1.1, hq2.1]
          have hheadI : FTerm.HasType interpSig interpTermSig D0 (G0.map (interpTyCon TM))
              (FTerm.mk (interpPreterm TM J (pfsApp P f tys preArgs)))
              (.tarr argTyI (mkArrs postTysI (tySubst omegaI (interpTyCon TM (P.retType f))))) := by
            have h0 := lemma5_5_interpPreterm_hasType TM J (hasType_pfsApp_prefix P f hsplit htys hpre)
            rw [List.map_cons, interpTyCon_mkArrs, List.map_cons, hty_sub, hty_sub, hpost_map] at h0
            exact Exists.intro _ (And.intro rfl h0)
          have hcompat := lemma4_18_step_compat
            (sigma := mkArrs postTysI (tySubst omegaI (interpTyCon TM (P.retType f)))) hwfI
          exact hcompat.2.2.2
            (hcompat.2.2.1 hgt_lams (Or.inr (And.intro
              (fterm_hasType_app hheadI (Exists.intro q1 (And.intro rfl hq1_ty))) (hred_side q1))))
            (Or.inr (And.intro (fterm_hasType_app hheadI (Exists.intro q2 (And.intro rfl hq2_ty))) (hred_side q2)))

/-- Monotonicity of `PFSGe TM J` under every typed `PFSContext` (via Lemma 4.26 and Corollary 4.27). -/
theorem pfsGe_monotonic {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    {Dh : List Kind} {Gh : List (TyCon S)} {th : TyCon S} {s1 s2 : FTerm S P.toTermSig}
    (hge : PFSGe TM J Dh Gh th s1 s2) :
    forall {D : List Kind} {G : List (TyCon S)} {res : TyCon S}
      (C : PFSContext P Dh Gh th D G res), CtxWF S D G ->
      PFSGe TM J D G res (C.plug s1) (C.plug s2) := by
  intro D G res C; induction C with
  | hole _ => exact fun _ => hge
  | @lam D0 G0 ty ret hty C0 ih =>
      intro hwf; unfold PFSGe; simp only [PFSContext.plug, interpTerm_lam]
      exact lemma4_24_lam_mono (interpTyCon_hasKind TM hty) (ih (ctxWF_cons hwf hty))
  | @tlam D0 G0 k ret C0 ih =>
      intro hwf; have hres := ih (ctxWF_tyShift (k := k) hwf)
      unfold PFSGe at hres; unfold PFSGe; simp only [PFSContext.plug, interpTerm_tlam]
      rw [show List.map (interpTyCon TM) (List.map tyShift G0) = List.map tyShift (List.map (interpTyCon TM) G0) by
        rw [List.map_map, List.map_map]; congr 1; funext x; exact interpTyCon_tyShift TM x] at hres
      exact lemma4_24_tlam_mono hres
  | @appL D0 G0 a b u hu C0 ih =>
      intro hwf; unfold PFSGe; simp only [PFSContext.plug, interpTerm_app]
      exact lemma4_21_app_left (ih hwf)
        (Exists.intro (interpPreterm TM J u) (And.intro rfl (lemma5_5_interpPreterm_hasType TM J hu)))
  | @tappL D0 G0 k body ty hty C0 ih =>
      intro hwf; unfold PFSGe; simp only [PFSContext.plug, interpTerm_tapp]
      rw [lemma5_3_interpTyCon_tySubst1]; exact lemma4_21_tapp_left (ih hwf) (interpTyCon_hasKind TM hty)
  | @conv D0 G0 tau tau' hc hk C0 ih =>
      intro hwf; have hih := ih hwf
      exact (openOrd_tyConv (interpTyCon_tyConv TM hc) (fterm_hasType_kind hih.1) (interpTyCon_hasKind TM hk)).mp hih
  | @appHead D0 G0 f tys preTys argTy postTys preArgs hsplit htys hpre C0 ih =>
      intro hwf; unfold PFSGe; simp only [PFSContext.plug, interpTerm_app]
      exact corollary4_27_app_right (interpTyCon_ctxWF TM hwf)
        (Exists.intro _ (And.intro rfl (lemma5_5_interpPreterm_hasType TM J
          (hasType_pfsApp_prefix P f hsplit htys hpre)))) (ih hwf)

/-- **Definition 5.1 (Abstract Reduction Pair, Czajka & Kop 2019, Section 5):** A pair `(ge, gt)`
consisting of a transitive relation `ge`, a well-founded (`Noetherian`) ordering `gt`, and bilateral
compatibility `ge . gt <= gt` and `gt . ge <= gt`. -/
structure AbstractReductionPair (alpha : Type) : Type where
  -- Weak quasi-ordering component.
  ge : ARS alpha
  -- Strict well-founded ordering component.
  gt : ARS alpha
  -- Transitivity of `ge`.
  ge_trans : forall {x y z}, ge x y -> ge y z -> ge x z
  -- Well-foundedness (`Huet80.Noetherian`) of `gt`.
  gt_noetherian : Noetherian gt
  -- Left compatibility `ge . gt <= gt`.
  compat_ge_gt : forall {x y z}, ge x y -> gt y z -> gt x z
  -- Right compatibility `gt . ge <= gt`.
  compat_gt_ge : forall {x y z}, gt x y -> ge y z -> gt x z

/-- **Theorem 5.13 (Reduction Pair Soundness, Czajka & Kop 2019, Section 5):** Under any
interpretation `(TM, J)`, `(PFSGe TM J, PFSGt TM J)` forms an `AbstractReductionPair` in every
well-formed context `(Delta, Gamma)` and type `tau : *`. -/
def theorem5_13_reduction_pair {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    {Delta : List Kind} {Gamma : List (TyCon S)} {tau : TyCon S}
    (hwf : CtxWF S Delta Gamma) (hkt : HasKind S Delta tau .star) :
    AbstractReductionPair (FTerm S P.toTermSig) where
  ge := PFSGe TM J Delta Gamma tau
  gt := PFSGt TM J Delta Gamma tau
  ge_trans h12 h23 := lemma4_13_ige_trans h12 h23
  gt_noetherian :=
    wf_pullback (interpTerm TM J)
      (lemma4_12_igt_wellFounded (interpTyCon_ctxWF TM hwf) (interpTyCon_hasKind TM hkt))
      (fun _ _ h => h)
  compat_ge_gt h12 h23 := lemma4_15_compat_ge_gt h12 h23
  compat_gt_ge h12 h23 := lemma4_15_compat_gt_ge h12 h23

/-- Full Theorem 5.13 statement bundling the reduction pair together with reflexivity on well-typed
terms and context monotonicity of both `PFSGe` and `PFSGt` when `J` is safe. -/
theorem theorem5_13_reduction_pair_full {S : TySig} {P : PFSSig S} (TM : TyConMap S)
    (J : SymMap P TM) (hsafe : IsSafeSymMap P TM J) {Delta : List Kind} {Gamma : List (TyCon S)}
    {tau : TyCon S} (hwf : CtxWF S Delta Gamma) (hkt : HasKind S Delta tau .star) :
    (forall s, FTerm.HasType S P.toTermSig Delta Gamma s tau -> PFSGe TM J Delta Gamma tau s s) /\
    Noetherian (PFSGt TM J Delta Gamma tau) /\
    (forall {Dh Gh th s1 s2} (C : PFSContext P Dh Gh th Delta Gamma tau),
      PFSGe TM J Dh Gh th s1 s2 -> PFSGe TM J Delta Gamma tau (C.plug s1) (C.plug s2)) /\
    (forall {Dh Gh th s1 s2} (C : PFSContext P Dh Gh th Delta Gamma tau),
      PFSGt TM J Dh Gh th s1 s2 -> PFSGt TM J Delta Gamma tau (C.plug s1) (C.plug s2)) :=
  And.intro (fun _ hs => lemma4_14_ige_refl (lemma5_5_interpTerm_hasType TM J hs))
    (And.intro (theorem5_13_reduction_pair TM J hwf hkt).gt_noetherian
      (And.intro (fun C h => pfsGe_monotonic TM J h C hwf)
        (fun C h => lemma5_12_pfsGt_monotonic TM J hsafe h C hwf)))

/-- **Theorem 6.1 (Constructive Rule Removal Equivalence, Czajka & Kop 2019, Section 6):** Given an
abstract reduction pair `RP` and two ARSs `R1 <= RP.gt` and `R2 <= RP.ge`, the union `R1 U R2` is
`Noetherian` if and only if `R2` is `Noetherian`. -/
theorem theorem6_1_rule_removal {alpha : Type} (RP : AbstractReductionPair alpha)
    {R1 R2 : ARS alpha} (h1 : forall x y, R1 x y -> RP.gt x y) (h2 : forall x y, R2 x y -> RP.ge x y) :
    Noetherian (fun x y => R1 x y \/ R2 x y) <-> Noetherian R2 :=
  Iff.intro (fun hU => wf_pullback id hU (fun _ _ h => Or.inr h)) (fun hR2 => by
    let RU : ARS alpha := fun x y => R1 x y \/ R2 x y
    have hmain : forall x : alpha, Acc (fun b a => RP.gt a b) x ->
        forall y : alpha, (y = x \/ RP.ge x y) -> Acc (fun b a => RU a b) y := fun x hx => by
      induction hx with | intro x0 _ ihgt =>
        intro y hy
        have hinner : forall z : alpha, Acc (fun b a => R2 a b) z ->
            (z = x0 \/ RP.ge x0 z) -> Acc (fun b a => RU a b) z := fun z hz => by
          induction hz with | intro z0 _ ihr2 =>
            intro hz0
            refine Acc.intro z0 (fun w hw => hw.elim
              (fun h1w => ihgt w (hz0.elim (fun e => by rw [<- e]; exact h1 z0 w h1w)
                (fun g => RP.compat_ge_gt g (h1 z0 w h1w))) w (Or.inl rfl))
              (fun h2w => ihr2 w h2w (Or.inr (hz0.elim (fun e => by rw [<- e]; exact h2 z0 w h2w)
                (fun g => RP.ge_trans g (h2 z0 w h2w))))))
        exact hinner y (hR2.apply y) hy
    exact WellFounded.intro (fun x => hmain x (RP.gt_noetherian.apply x) x (Or.inl rfl)))

/-- **Theorem 6.1 (PFS Rule Removal Equivalence, Czajka & Kop 2019, Section 6):** Under a safe
interpretation `(TM, J)` orienting `R1` strictly (`PFSGt`) and `R2` weakly (`PFSGe`), `R1 U R2` is
terminating (`Noetherian`) iff `R2` is terminating. -/
theorem theorem6_1_pfs_rule_removal {S : TySig} {P : PFSSig S} (TM : TyConMap S) (J : SymMap P TM)
    (hsafe : IsSafeSymMap P TM J) (R1 R2 : PFSRewriteRules P)
    (h1 : forall D G tau l r, R1.mem D G tau l r -> PFSGt TM J D G tau l r)
    (h2 : forall D G tau l r, R2.mem D G tau l r -> PFSGe TM J D G tau l r)
    {Delta : List Kind} {Gamma : List (TyCon S)} {tau : TyCon S}
    (hwf : CtxWF S Delta Gamma) (hkt : HasKind S Delta tau .star) :
    Noetherian (PFSStep (R1.union R2) Delta Gamma tau) <-> Noetherian (PFSStep R2 Delta Gamma tau) := by
  have hmap : forall {A B : PFSRewriteRules P},
      (forall D G t l r, A.mem D G t l r -> B.mem D G t l r) ->
      forall x y, PFSStep A Delta Gamma tau x y -> PFSStep B Delta Gamma tau x y := fun f _ _ hs => by
    cases hs with | intro Dh h => cases h with | intro Gh h => cases h with | intro th h =>
      cases h with | intro C h => cases h with | intro l h => cases h with | intro r h =>
        exact Exists.intro Dh (Exists.intro Gh (Exists.intro th
          (Exists.intro C (Exists.intro l (Exists.intro r (And.intro (f Dh Gh th l r h.1) h.2))))))
  have hiff := theorem6_1_rule_removal (theorem5_13_reduction_pair TM J hwf hkt)
    (R1 := PFSStep R1 Delta Gamma tau) (R2 := PFSStep R2 Delta Gamma tau)
    (fun _ _ hs => by
      cases hs with | intro Dh h => cases h with | intro Gh h => cases h with | intro th h =>
        cases h with | intro C h => cases h with | intro l h => cases h with | intro r h =>
          rw [h.2.1, h.2.2]; exact lemma5_12_pfsGt_monotonic TM J hsafe (h1 Dh Gh th l r h.1) C hwf)
    (fun _ _ hs => by
      cases hs with | intro Dh h => cases h with | intro Gh h => cases h with | intro th h =>
        cases h with | intro C h => cases h with | intro l h => cases h with | intro r h =>
          rw [h.2.1, h.2.2]; exact pfsGe_monotonic TM J (h2 Dh Gh th l r h.1) C hwf)
  refine Iff.intro
    (fun hU => hiff.mp (wf_pullback id hU (fun _ _ h => h.elim
      (hmap (fun _ _ _ _ _ m => Or.inl m) _ _) (hmap (fun _ _ _ _ _ m => Or.inr m) _ _))))
    (fun hR2 => wf_pullback id (hiff.mpr hR2) (fun _ _ hs => by
      cases hs with | intro Dh h => cases h with | intro Gh h => cases h with | intro th h =>
        cases h with | intro C h => cases h with | intro l h => cases h with | intro r h =>
          exact h.1.elim
            (fun m => Or.inl (Exists.intro Dh (Exists.intro Gh (Exists.intro th
              (Exists.intro C (Exists.intro l (Exists.intro r (And.intro m h.2))))))))
            (fun m => Or.inr (Exists.intro Dh (Exists.intro Gh (Exists.intro th
              (Exists.intro C (Exists.intro l (Exists.intro r (And.intro m h.2))))))))))

/-- Immediate corollary of Theorem 6.1: if a safe interpretation orients every rule of `R` strictly,
then `PFSStep R Delta Gamma tau` is `Noetherian`. -/
theorem theorem6_1_pfs_terminating_of_strict {S : TySig} {P : PFSSig S} (TM : TyConMap S)
    (J : SymMap P TM) (hsafe : IsSafeSymMap P TM J) (R : PFSRewriteRules P)
    (hstrict : forall D G tau l r, R.mem D G tau l r -> PFSGt TM J D G tau l r)
    {Delta : List Kind} {Gamma : List (TyCon S)} {tau : TyCon S}
    (hwf : CtxWF S Delta Gamma) (hkt : HasKind S Delta tau .star) :
    Noetherian (PFSStep R Delta Gamma tau) :=
  wf_pullback id (theorem5_13_reduction_pair TM J hwf hkt).gt_noetherian (fun _ _ hs => by
    cases hs with | intro Dh h => cases h with | intro Gh h => cases h with | intro th h =>
      cases h with | intro C h => cases h with | intro l h => cases h with | intro r h =>
        rw [h.2.1, h.2.2]
        exact lemma5_12_pfsGt_monotonic TM J hsafe (hstrict Dh Gh th l r h.1) C hwf)

/-! ## Section 3: Calculation Rules and Flatten Distribution (Section 6 and Appendix A.3) -/

/-- Spine reduction law for `ITerm.lift` at any closed well-kinded type `tau : *` (not necessarily beta-normal). -/
theorem istepStar_applyIArgs_lift_any {tau : ITy} (hkt : HasKind interpSig [] tau .star)
    {args : List IArg} (he : ClosedElim (nfBeta tau hkt) args) (n : ITerm) :
    IStepStar (applyIArgs (ITerm.lift tau n) args) n := by
  rw [iterm_lift_tyConv (Conv.of_redStar (nfBeta_redStar tau hkt)) n]; exact istepStar_applyIArgs_lift he n

/-- Spine reduction law for `ITerm.binOp` at any closed well-kinded type `tau : *` (not necessarily beta-normal). -/
theorem istepStar_applyIArgs_binOp_any (op : BinOp) {tau : ITy} (hkt : HasKind interpSig [] tau .star)
    {args : List IArg} (he : ClosedElim (nfBeta tau hkt) args) (s t : ITerm) :
    IStepStar (applyIArgs (ITerm.binOp op tau s t) args)
      (ITerm.binOp op ITy.nat (applyIArgs s args) (applyIArgs t args)) := by
  rw [iterm_binOp_tyConv op (Conv.of_redStar (nfBeta_redStar tau hkt)) s t]; exact istepStar_applyIArgs_binOp op he s t

/-- Helper: prove `ClosedOrd R tau s t` by establishing `natRel R` on every `ClosedElim` spine of `nfBeta tau hk`. -/
theorem closedOrd_of_closedElim {R : Nat -> Nat -> Prop} {tau : ITy} {s t : ITerm}
    (hs : IsClosedITerm s tau) (ht : IsClosedITerm t tau)
    (heval : forall args, ClosedElim (nfBeta tau (fterm_hasType_kind hs)) args ->
      natRel R (applyIArgs s args) (applyIArgs t args)) : ClosedOrd R tau s t := by
  rw [lemma4_10_closed_ground_obs_iff hs ht]; intro args hcl hnat
  exact heval args (closedElim_of_applyIArgs_nat args (fterm_hasType_kind hs) hs hcl hnat)

/-- Helper: prove `ClosedIEq tau s t` by showing both sides evaluate to the same numeral on every `ClosedElim`. -/
theorem closedIEq_of_eq_nat {tau : ITy} {s t : ITerm}
    (hs : IsClosedITerm s tau) (ht : IsClosedITerm t tau)
    (heval : forall args, ClosedElim (nfBeta tau (fterm_hasType_kind hs)) args -> exists n : Nat,
      HasNormalForm IStep (applyIArgs s args) (ITerm.natLit n) /\
      HasNormalForm IStep (applyIArgs t args) (ITerm.natLit n)) : ClosedIEq tau s t := by
  refine And.intro (closedOrd_of_closedElim hs ht (fun args he => by
      cases heval args he with | intro n hn =>
        exact Exists.intro n (Exists.intro n (And.intro hn.1 (And.intro hn.2 (Nat.le_refl n))))))
    (closedOrd_of_closedElim ht hs (fun args he => by
      rw [(tyConv_iff_nfBeta_eq (fterm_hasType_kind ht) (fterm_hasType_kind hs)).mp (Conv.refl _)] at he
      cases heval args he with | intro n hn =>
        exact Exists.intro n (Exists.intro n (And.intro hn.2 (And.intro hn.1 (Nat.le_refl n))))))

/-- Helper: lift a closed-term `ClosedIEq` identity uniformly across all closures `C` to open `IEq`. -/
theorem openIEq_of_closures {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s t : ITerm}
    (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma)
    (hall : forall C : IClosure Delta Gamma, ClosedIEq (tySubst C.omega sigma) (C.apply s) (C.apply t)) :
    IEq Delta Gamma sigma s t :=
  And.intro (And.intro hs (And.intro ht (fun C => (hall C).1)))
    (And.intro ht (And.intro hs (fun C => (hall C).2)))

/-- Helper: extract the unique numeral normal form of `applyIArgs x args` for a closed `x : tau`
and `ClosedElim (nfBeta tau hkt) args`. -/
theorem closedElim_eval_numeral {tau : ITy} (hkt : HasKind interpSig [] tau .star)
    {args : List IArg} (he : ClosedElim (nfBeta tau hkt) args) {x : ITerm} (hx : IsClosedITerm x tau) :
    exists n : Nat, HasNormalForm IStep (applyIArgs x args) (ITerm.natLit n) := by
  have hx' := fterm_hasType_conv hx (Conv.of_redStar (nfBeta_redStar tau hkt)) (nfBeta_hasKind tau hkt)
  cases czajka19_closed_nat_evaluates_to_unique_numeral (closedElim_apply_isClosed he hx') with
  | intro n hn => exact Exists.intro n hn.1

/-- Canonical flattening elimination spine: for every closed type `sigma : *`, there is a `ClosedElim (nfBeta sigma
hk)` spine `sp` such that `ITerm.flatten sigma t ~>* applyIArgs t sp` uniformly for all interpretation terms `t`. -/
theorem exists_flatten_closedElim :
    forall {sigma : ITy} (hks : HasKind interpSig [] sigma .star),
      exists sp : List IArg,
        ClosedElim (nfBeta sigma hks) sp /\
        forall t : ITerm, IStepStar (ITerm.flatten sigma t) (applyIArgs t sp) := by
  have haux : forall (bound : Nat) (tau : ITy),
      HasKind interpSig [] tau .star -> IsNormalForm (TyBeta interpSig) tau -> connSize tau <= bound ->
      exists sp : List IArg, ClosedElim tau sp /\
        forall t : ITerm, IStepStar (ITerm.flatten tau t) (applyIArgs t sp) := fun bound =>
    Nat.strongRecOn (motive := fun b => forall tau, HasKind interpSig [] tau .star ->
      IsNormalForm (TyBeta interpSig) tau -> connSize tau <= b -> exists sp : List IArg,
        ClosedElim tau sp /\ forall t : ITerm, IStepStar (ITerm.flatten tau t) (applyIArgs t sp))
      bound (fun n ih tau hkt hnft hle => by
        cases lemma4_11_closed_nf_interpType hkt hnft with
        | inl hnat =>
            subst hnat; exact Exists.intro [] (And.intro ClosedElim.nat
              (fun t => RedStar.single (istep_flattenNat t (Conv.refl ITy.nat))))
        | inr hrest => cases hrest with
          | inl harr => cases harr with | intro a ha => cases ha with | intro b hb =>
              subst hb; cases hkt with | tarr hka hkb =>
                have hlt : connSize b < n := by simp only [connSize] at hle; omega
                cases ih (connSize b) hlt b hkb (fun w hw => hnft (.tarr a w) (TyBeta.tarrR hw))
                  (Nat.le_refl _) with | intro sp hsp =>
                    exact Exists.intro (.inl (ITerm.lift a (ITerm.natLit 0)) :: sp)
                      (And.intro (ClosedElim.app (isClosedITerm_lift hka (isClosedITerm_natLit 0)) hsp.1)
                        (fun t => RedStar.head (istep_flattenArr t (Conv.refl (TyCon.tarr a b)))
                          (hsp.2 (FTerm.app t (ITerm.lift a (ITerm.natLit 0))))))
          | inr hfa => cases hfa with | intro k hk => cases hk with | intro rho hrho =>
              subst hrho; cases hkt with | tforall hkr =>
                have hnfr : IsNormalForm (TyBeta interpSig) rho := fun w hw => hnft (.tforall k w) (TyBeta.tforall hw)
                have hphi := hasKind_chi (S := interpSig) k []
                have hsubk := hasKind_tySubst1 hkr hphi
                let tau' := nfBeta (tySubst1 rho (chi interpSig k)) hsubk
                have hlt : connSize tau' < n := by
                  have h1 := connSize_nfBeta_tySubst1_chi_le hkr hnfr
                  simp only [connSize] at hle; dsimp only [tau']; omega
                cases ih (connSize tau') hlt tau' (nfBeta_hasKind _ hsubk)
                  (nfBeta_isNormalForm _ hsubk) (Nat.le_refl _) with | intro sp hsp =>
                    refine Exists.intro (.inr (chi interpSig k) :: sp)
                      (And.intro (ClosedElim.tapp hkr hphi hsp.1) (fun t => ?_))
                    have h2 := hsp.2 (FTerm.tapp t (chi interpSig k))
                    rw [<- iterm_flatten_tyConv (Conv.of_redStar (nfBeta_redStar _ hsubk)) _] at h2
                    exact RedStar.head (istep_flattenForall t (Conv.refl (TyCon.tforall k rho))) h2)
  intro sigma hks
  cases haux (connSize (nfBeta sigma hks)) (nfBeta sigma hks)
    (nfBeta_hasKind sigma hks) (nfBeta_isNormalForm sigma hks) (Nat.le_refl _) with
  | intro sp hsp =>
      exact Exists.intro sp (And.intro hsp.1 (fun t => by
        rw [iterm_flatten_tyConv (Conv.of_redStar (nfBeta_redStar sigma hks)) t]; exact hsp.2 t))

/-- Compositional evaluation rule for `ITerm.binOp` under any `ClosedElim` spine. -/
theorem eval_binOp_closedElim (op : BinOp) {tau : ITy} (hkt : HasKind interpSig [] tau .star)
    {args : List IArg} (he : ClosedElim (nfBeta tau hkt) args) {x y : ITerm} {a b : Nat}
    (hx : HasNormalForm IStep (applyIArgs x args) (ITerm.natLit a))
    (hy : HasNormalForm IStep (applyIArgs y args) (ITerm.natLit b)) :
    HasNormalForm IStep (applyIArgs (ITerm.binOp op tau x y) args) (ITerm.natLit (op.evalNat a b)) :=
  hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs_binOp_any op hkt he x y)
    (hasNormalForm_binOp_nat op hx hy)

/-- Compositional evaluation rule for `ITerm.lift` under any `ClosedElim` spine. -/
theorem eval_lift_closedElim {tau : ITy} (hkt : HasKind interpSig [] tau .star)
    {args : List IArg} (he : ClosedElim (nfBeta tau hkt) args) {x : ITerm} {a : Nat}
    (hx : HasNormalForm IStep x (ITerm.natLit a)) :
    HasNormalForm IStep (applyIArgs (ITerm.lift tau x) args) (ITerm.natLit a) :=
  hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs_lift_any hkt he x) hx

/-- Helper: `ITerm.natLit k` is well-typed at `nat` in any context `(Delta, Gamma)`. -/
theorem fterm_hasType_natLit {Delta : List Kind} {Gamma : List ITy} (n : Nat) :
    FTerm.HasType interpSig interpTermSig Delta Gamma (ITerm.natLit n) ITy.nat :=
  Exists.intro (mkNat n) (And.intro rfl (HasType.const (F := interpTermSig) (.natLit n)))

/-- Helper: `IClosure.apply` fixes `ITerm.natLit n`. -/
theorem iclosure_apply_natLit {Delta : List Kind} {Gamma : List ITy} (C : IClosure Delta Gamma) (n : Nat) :
    C.apply (ITerm.natLit n) = ITerm.natLit n := rfl

/-- Helper: `ITerm.natLit n` is its own normal form. -/
theorem hasNormalForm_natLit_self (n : Nat) : HasNormalForm IStep (ITerm.natLit n) (ITerm.natLit n) :=
  And.intro (RedStar.refl _) (fun _ h => istep_natLit_false h)

/-- **Lemma 6.3(1) (Commutativity of `plus` and `mult`, Czajka & Kop 2019, Section 6 / App A.3):**
`s op t approx t op s` for `op in {plus, mult}`. -/
theorem lemma6_3_binOp_comm (op : BinOp) {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t : ITerm} (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma) :
    IEq Delta Gamma sigma (ITerm.binOp op sigma s t) (ITerm.binOp op sigma t s) :=
  openIEq_of_closures (fterm_hasType_binOp (fterm_hasType_kind hs) hs ht)
    (fterm_hasType_binOp (fterm_hasType_kind hs) ht hs) (fun C => by
      have hcs := C.apply_isClosed hs; have hct := C.apply_isClosed ht; have hk := fterm_hasType_kind hcs
      rw [C.apply_binOp, C.apply_binOp]
      refine closedIEq_of_eq_nat (isClosedITerm_binOp hk hcs hct) (isClosedITerm_binOp hk hct hcs) (fun args he => by
        cases closedElim_eval_numeral hk he hcs with | intro a ha =>
          cases closedElim_eval_numeral hk he hct with | intro b hb =>
            have hc : op.evalNat a b = op.evalNat b a := by
              cases op with | plus => exact Nat.add_comm a b | mult => exact Nat.mul_comm a b
            exact Exists.intro (op.evalNat a b) (And.intro (eval_binOp_closedElim op hk he ha hb)
              (by rw [hc]; exact eval_binOp_closedElim op hk he hb ha))))

/-- **Lemma 6.3(2) (Associativity of `plus` and `mult`, Czajka & Kop 2019, Section 6 / App A.3):**
`s op (t op u) approx (s op t) op u` for `op in {plus, mult}`. -/
theorem lemma6_3_binOp_assoc (op : BinOp) {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t u : ITerm} (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma)
    (hu : FTerm.HasType interpSig interpTermSig Delta Gamma u sigma) :
    IEq Delta Gamma sigma (ITerm.binOp op sigma s (ITerm.binOp op sigma t u))
      (ITerm.binOp op sigma (ITerm.binOp op sigma s t) u) := by
  have hks := fterm_hasType_kind hs
  refine openIEq_of_closures (fterm_hasType_binOp hks hs (fterm_hasType_binOp hks ht hu))
    (fterm_hasType_binOp hks (fterm_hasType_binOp hks hs ht) hu) (fun C => by
      have hcs := C.apply_isClosed hs; have hct := C.apply_isClosed ht; have hcu := C.apply_isClosed hu
      have hk := fterm_hasType_kind hcs; rw [C.apply_binOp, C.apply_binOp, C.apply_binOp, C.apply_binOp]
      refine closedIEq_of_eq_nat (isClosedITerm_binOp hk hcs (isClosedITerm_binOp hk hct hcu))
        (isClosedITerm_binOp hk (isClosedITerm_binOp hk hcs hct) hcu) (fun args he => by
          cases closedElim_eval_numeral hk he hcs with | intro a ha =>
            cases closedElim_eval_numeral hk he hct with | intro b hb =>
              cases closedElim_eval_numeral hk he hcu with | intro c hc =>
                have ha' : op.evalNat a (op.evalNat b c) = op.evalNat (op.evalNat a b) c := by
                  cases op with | plus => exact (Nat.add_assoc a b c).symm | mult => exact (Nat.mul_assoc a b c).symm
                exact Exists.intro (op.evalNat a (op.evalNat b c))
                  (And.intro (eval_binOp_closedElim op hk he ha (eval_binOp_closedElim op hk he hb hc))
                    (by rw [ha']; exact eval_binOp_closedElim op hk he (eval_binOp_closedElim op hk he ha hb) hc))))

/-- **Lemma 6.3(3) (Distributivity, Czajka & Kop 2019, Section 6 / App A.3):**
`s * (t + u) approx (s * t) + (s * u)`. -/
theorem lemma6_3_distrib {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t u : ITerm} (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma)
    (hu : FTerm.HasType interpSig interpTermSig Delta Gamma u sigma) :
    IEq Delta Gamma sigma (ITerm.binOp .mult sigma s (ITerm.binOp .plus sigma t u))
      (ITerm.binOp .plus sigma (ITerm.binOp .mult sigma s t) (ITerm.binOp .mult sigma s u)) := by
  have hks := fterm_hasType_kind hs
  refine openIEq_of_closures (fterm_hasType_binOp (op := .mult) hks hs (fterm_hasType_binOp (op := .plus) hks ht hu))
    (fterm_hasType_binOp (op := .plus) hks (fterm_hasType_binOp (op := .mult) hks hs ht)
      (fterm_hasType_binOp (op := .mult) hks hs hu)) (fun C => by
      have hcs := C.apply_isClosed hs; have hct := C.apply_isClosed ht; have hcu := C.apply_isClosed hu
      have hk := fterm_hasType_kind hcs; rw [C.apply_binOp, C.apply_binOp, C.apply_binOp, C.apply_binOp, C.apply_binOp]
      refine closedIEq_of_eq_nat (isClosedITerm_binOp (op := .mult) hk hcs
          (isClosedITerm_binOp (op := .plus) hk hct hcu))
        (isClosedITerm_binOp (op := .plus) hk (isClosedITerm_binOp (op := .mult) hk hcs hct)
          (isClosedITerm_binOp (op := .mult) hk hcs hcu)) (fun args he => by
          cases closedElim_eval_numeral hk he hcs with | intro a ha =>
            cases closedElim_eval_numeral hk he hct with | intro b hb =>
              cases closedElim_eval_numeral hk he hcu with | intro c hc =>
                exact Exists.intro (a * (b + c))
                  (And.intro (eval_binOp_closedElim .mult hk he ha (eval_binOp_closedElim .plus hk he hb hc)) (by
                    rw [Nat.mul_add]; exact eval_binOp_closedElim .plus hk he
                      (eval_binOp_closedElim .mult hk he ha hb) (eval_binOp_closedElim .mult hk he ha hc)))))

/-- **Lemma 6.3(4a) (Additive Identity, Czajka & Kop 2019, Section 6 / App A.3):** `(lift_sigma 0) + s approx s`. -/
theorem lemma6_3_lift0_plus {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s : ITerm}
    (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma) :
    IEq Delta Gamma sigma (ITerm.binOp .plus sigma (ITerm.lift sigma (ITerm.natLit 0)) s) s := by
  have hks := fterm_hasType_kind hs
  refine openIEq_of_closures (fterm_hasType_binOp (op := .plus) hks
    (fterm_hasType_lift hks (fterm_hasType_natLit 0)) hs) hs (fun C => by
      have hcs := C.apply_isClosed hs; have hk := fterm_hasType_kind hcs
      rw [C.apply_binOp, C.apply_lift, iclosure_apply_natLit]
      refine closedIEq_of_eq_nat (isClosedITerm_binOp (op := .plus) hk
        (isClosedITerm_lift hk (isClosedITerm_natLit 0)) hcs) hcs (fun args he => by
          cases closedElim_eval_numeral hk he hcs with | intro a ha =>
            exact Exists.intro a (And.intro (by
              simpa only [BinOp.evalNat, Nat.zero_add] using
                eval_binOp_closedElim .plus hk he (eval_lift_closedElim hk he (hasNormalForm_natLit_self 0)) ha) ha)))

/-- **Lemma 6.3(4b) (Multiplicative Identity, Czajka & Kop 2019, Section 6 / App A.3):**
`(lift_sigma 1) * s approx s`. -/
theorem lemma6_3_lift1_mult {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s : ITerm}
    (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma) :
    IEq Delta Gamma sigma (ITerm.binOp .mult sigma (ITerm.lift sigma (ITerm.natLit 1)) s) s := by
  have hks := fterm_hasType_kind hs
  refine openIEq_of_closures (fterm_hasType_binOp (op := .mult) hks
    (fterm_hasType_lift hks (fterm_hasType_natLit 1)) hs) hs (fun C => by
      have hcs := C.apply_isClosed hs; have hk := fterm_hasType_kind hcs
      rw [C.apply_binOp, C.apply_lift, iclosure_apply_natLit]
      refine closedIEq_of_eq_nat (isClosedITerm_binOp (op := .mult) hk
        (isClosedITerm_lift hk (isClosedITerm_natLit 1)) hcs) hcs (fun args he => by
          cases closedElim_eval_numeral hk he hcs with | intro a ha =>
            exact Exists.intro a (And.intro (by
              simpa only [BinOp.evalNat, Nat.one_mul] using
                eval_binOp_closedElim .mult hk he (eval_lift_closedElim hk he (hasNormalForm_natLit_self 1)) ha) ha)))

/-- **Lemma 6.4(1-2) (Lift Homomorphism for `plus` and `mult`, Czajka & Kop 2019, Section 6 /
App A.3):** `lift_sigma (n op m) approx (lift_sigma n) op_sigma (lift_sigma m)` for any `n, m : nat`. -/
theorem lemma6_4_lift_binOp (op : BinOp) {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {n m : ITerm} (hks : HasKind interpSig Delta sigma .star)
    (hn : FTerm.HasType interpSig interpTermSig Delta Gamma n ITy.nat)
    (hm : FTerm.HasType interpSig interpTermSig Delta Gamma m ITy.nat) :
    IEq Delta Gamma sigma (ITerm.lift sigma (ITerm.binOp op ITy.nat n m))
      (ITerm.binOp op sigma (ITerm.lift sigma n) (ITerm.lift sigma m)) := by
  have hknat : HasKind interpSig Delta ITy.nat .star := HasKind.tconst (S := interpSig) InterpTySym.nat
  refine openIEq_of_closures (fterm_hasType_lift hks (fterm_hasType_binOp (op := op) hknat hn hm))
    (fterm_hasType_binOp (op := op) hks (fterm_hasType_lift hks hn) (fterm_hasType_lift hks hm)) (fun C => ?_)
  have hcn := C.apply_isClosed hn; have hcm := C.apply_isClosed hm
  have hk := hasKind_tySubst hks C.omega_closed
  rw [C.apply_lift, C.apply_binOp, C.apply_binOp, C.apply_lift, C.apply_lift]
  refine closedIEq_of_eq_nat
    (isClosedITerm_lift hk (isClosedITerm_binOp (HasKind.tconst (S := interpSig) InterpTySym.nat) hcn hcm))
    (isClosedITerm_binOp hk (isClosedITerm_lift hk hcn) (isClosedITerm_lift hk hcm)) (fun args he => ?_)
  cases czajka19_closed_nat_evaluates_to_unique_numeral hcn with | intro a ha =>
    cases czajka19_closed_nat_evaluates_to_unique_numeral hcm with | intro b hb =>
      exact Exists.intro (op.evalNat a b)
        (And.intro (eval_lift_closedElim hk he (hasNormalForm_binOp_nat op ha.1 hb.1))
          (eval_binOp_closedElim op hk he (eval_lift_closedElim hk he ha.1) (eval_lift_closedElim hk he hb.1)))

/-- **Lemma 6.4(1-2, Numeral Form):** `lift_sigma (op n m) approx (lift_sigma n) op (lift_sigma m)`. -/
theorem lemma6_4_lift_binOp_natLit (op : BinOp) {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    (hks : HasKind interpSig Delta sigma .star) (n m : Nat) :
    IEq Delta Gamma sigma (ITerm.lift sigma (ITerm.natLit (op.evalNat n m)))
      (ITerm.binOp op sigma (ITerm.lift sigma (ITerm.natLit n)) (ITerm.lift sigma (ITerm.natLit m))) := by
  have h1 := lemma6_4_lift_binOp op hks (Gamma := Gamma) (fterm_hasType_natLit n) (fterm_hasType_natLit m)
  refine openIEq_of_closures (fterm_hasType_lift hks (fterm_hasType_natLit (op.evalNat n m))) h1.2.1 (fun C => by
    have hstep : IStep (C.apply (ITerm.lift sigma (ITerm.binOp op ITy.nat (ITerm.natLit n) (ITerm.natLit m))))
        (C.apply (ITerm.lift sigma (ITerm.natLit (op.evalNat n m)))) := by
      rw [C.apply_lift, C.apply_binOp, C.apply_lift, iclosure_apply_natLit, iclosure_apply_natLit,
        iclosure_apply_natLit]
      exact istep_appR _ (istep_binOpNat op n m (Conv.refl ITy.nat))
    have heq := istepStar_implies_closedIEq (C.apply_isClosed h1.1.1) (RedStar.single hstep)
    have htr : forall {t : ITy} {a b c : ITerm}, ClosedIGe t a b -> ClosedIGe t b c -> ClosedIGe t a c :=
      fun hab hbc => closedOrd_comp (R1 := fun x y => y <= x) (R2 := fun x y => y <= x) (R3 := fun x y => y <= x)
        (fun _ _ _ u v => Nat.le_trans v u) hab hbc
    exact And.intro (htr heq.2 (h1.1.2.2 C)) (htr (h1.2.2.2 C) heq.1))

/-- **Lemma 6.4(1) (Numeral Form):** `lift_sigma (n + m) approx (lift_sigma n) + (lift_sigma m)`. -/
theorem lemma6_4_lift_add_natLit {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    (hks : HasKind interpSig Delta sigma .star) (n m : Nat) :
    IEq Delta Gamma sigma (ITerm.lift sigma (ITerm.natLit (n + m)))
      (ITerm.binOp .plus sigma (ITerm.lift sigma (ITerm.natLit n)) (ITerm.lift sigma (ITerm.natLit m))) :=
  lemma6_4_lift_binOp_natLit .plus hks n m

/-- **Lemma 6.4(2) (Numeral Form):** `lift_sigma (n * m) approx (lift_sigma n) * (lift_sigma m)`. -/
theorem lemma6_4_lift_mul_natLit {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    (hks : HasKind interpSig Delta sigma .star) (n m : Nat) :
    IEq Delta Gamma sigma (ITerm.lift sigma (ITerm.natLit (n * m)))
      (ITerm.binOp .mult sigma (ITerm.lift sigma (ITerm.natLit n)) (ITerm.lift sigma (ITerm.natLit m))) :=
  lemma6_4_lift_binOp_natLit .mult hks n m

/-- **Lemma 6.4(3) (Czajka & Kop 2019, Section 6 / App A.3):** `flatten_sigma (lift_sigma n) approx n`. -/
theorem lemma6_4_flatten_lift {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {n : ITerm}
    (hks : HasKind interpSig Delta sigma .star)
    (hn : FTerm.HasType interpSig interpTermSig Delta Gamma n ITy.nat) :
    IEq Delta Gamma ITy.nat (ITerm.flatten sigma (ITerm.lift sigma n)) n :=
  openIEq_of_closures (fterm_hasType_flatten hks (fterm_hasType_lift hks hn)) hn (fun C => by
    have hcn := C.apply_isClosed hn; have hk := hasKind_tySubst hks C.omega_closed
    rw [C.apply_flatten, C.apply_lift]
    cases exists_flatten_closedElim hk with | intro sp hsp =>
      exact istepStar_implies_closedIEq (isClosedITerm_flatten hk (isClosedITerm_lift hk hcn))
        (RedStar.trans (hsp.2 (ITerm.lift (tySubst C.omega sigma) (C.apply n)))
          (istepStar_applyIArgs_lift_any hk hsp.1 (C.apply n))))

/-- **Flatten Distribution over `plus` and `mult`:**
`flatten_sigma (s op_sigma t) approx (flatten_sigma s) op_nat (flatten_sigma t)`. -/
theorem flatten_binOp_ieq (op : BinOp) {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    {s t : ITerm} (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma) :
    IEq Delta Gamma ITy.nat (ITerm.flatten sigma (ITerm.binOp op sigma s t))
      (ITerm.binOp op ITy.nat (ITerm.flatten sigma s) (ITerm.flatten sigma t)) := by
  have hks := fterm_hasType_kind hs
  have hknat : HasKind interpSig Delta ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  refine openIEq_of_closures (fterm_hasType_flatten hks (fterm_hasType_binOp (op := op) hks hs ht))
    (fterm_hasType_binOp (op := op) hknat (fterm_hasType_flatten hks hs) (fterm_hasType_flatten hks ht)) (fun C => by
      have hcs := C.apply_isClosed hs; have hct := C.apply_isClosed ht; have hk := fterm_hasType_kind hcs
      rw [C.apply_flatten, C.apply_binOp, C.apply_binOp, C.apply_flatten, C.apply_flatten]
      cases exists_flatten_closedElim hk with | intro sp hsp =>
        have heqL := istepStar_implies_closedIEq (isClosedITerm_flatten hk (isClosedITerm_binOp hk hcs hct))
          (RedStar.trans (hsp.2 (ITerm.binOp op (tySubst C.omega sigma) (C.apply s) (C.apply t)))
            (istepStar_applyIArgs_binOp_any op hk hsp.1 (C.apply s) (C.apply t)))
        have heqR := istepStar_implies_closedIEq (isClosedITerm_binOp (HasKind.tconst (S := interpSig) .nat)
          (isClosedITerm_flatten hk hcs) (isClosedITerm_flatten hk hct))
          (istepStar_binOp op ITy.nat (hsp.2 (C.apply s)) (hsp.2 (C.apply t)))
        have htr : forall {t : ITy} {a b c : ITerm}, ClosedIGe t a b -> ClosedIGe t b c -> ClosedIGe t a c :=
          fun hab hbc => closedOrd_comp (R1 := fun x y => y <= x) (R2 := fun x y => y <= x) (R3 := fun x y => y <= x)
            (fun _ _ _ u v => Nat.le_trans v u) hab hbc
        exact And.intro (htr heqL.1 heqR.2) (htr heqR.1 heqL.2))

/-- **Lemma 6.5(1) (Czajka & Kop 2019, Section 6 / App A.3):** `s + t >= s` and `s + t >= t`. -/
theorem lemma6_5_plus_ge {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s t : ITerm}
    (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma)
    (ht : FTerm.HasType interpSig interpTermSig Delta Gamma t sigma) :
    IGe Delta Gamma sigma (ITerm.binOp .plus sigma s t) s /\
    IGe Delta Gamma sigma (ITerm.binOp .plus sigma s t) t := by
  have hks := fterm_hasType_kind hs
  have hleft : forall {u v : ITerm}, FTerm.HasType interpSig interpTermSig Delta Gamma u sigma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma v sigma ->
      IGe Delta Gamma sigma (ITerm.binOp .plus sigma u v) u := fun {u v} hu hv =>
    And.intro (fterm_hasType_binOp (op := .plus) hks hu hv) (And.intro hu (fun C => by
      have hcu := C.apply_isClosed hu; have hcv := C.apply_isClosed hv; have hk := fterm_hasType_kind hcu
      rw [C.apply_binOp]
      refine closedOrd_of_closedElim (isClosedITerm_binOp (op := .plus) hk hcu hcv) hcu (fun args he => ?_)
      cases closedElim_eval_numeral hk he hcu with | intro a ha =>
        cases closedElim_eval_numeral hk he hcv with | intro b hb =>
          exact Exists.intro (a + b) (Exists.intro a
            (And.intro (eval_binOp_closedElim .plus hk he ha hb) (And.intro ha (Nat.le_add_right a b))))))
  exact And.intro (hleft hs ht) (lemma4_13_ige_trans (lemma6_3_binOp_comm .plus hs ht).1 (hleft ht hs))

/-- **Lemma 6.5(2) (Czajka & Kop 2019, Section 6 / App A.3):** For every `n > 0`,
`s + lift_sigma n > s` and `lift_sigma n + t > t`. -/
theorem lemma6_5_plus_lift_gt {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s : ITerm}
    {n : Nat} (hn : 0 < n) (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma) :
    IGt Delta Gamma sigma (ITerm.binOp .plus sigma s (ITerm.lift sigma (ITerm.natLit n))) s /\
    IGt Delta Gamma sigma (ITerm.binOp .plus sigma (ITerm.lift sigma (ITerm.natLit n)) s) s := by
  have hks := fterm_hasType_kind hs
  have hln := fterm_hasType_lift hks (Gamma := Gamma) (fterm_hasType_natLit n)
  have hright : IGt Delta Gamma sigma (ITerm.binOp .plus sigma s (ITerm.lift sigma (ITerm.natLit n))) s :=
    And.intro (fterm_hasType_binOp (op := .plus) hks hs hln) (And.intro hs (fun C => by
      have hcs := C.apply_isClosed hs; have hk := fterm_hasType_kind hcs
      rw [C.apply_binOp, C.apply_lift, iclosure_apply_natLit]
      refine closedOrd_of_closedElim (isClosedITerm_binOp (op := .plus) hk hcs
        (isClosedITerm_lift hk (isClosedITerm_natLit n))) hcs (fun args he => ?_)
      cases closedElim_eval_numeral hk he hcs with | intro a ha =>
        exact Exists.intro (a + n) (Exists.intro a (And.intro
          (eval_binOp_closedElim .plus hk he ha (eval_lift_closedElim hk he (hasNormalForm_natLit_self n)))
          (And.intro ha (by omega))))))
  exact And.intro hright (lemma4_15_compat_ge_gt (lemma6_3_binOp_comm .plus hln hs).1 hright)

/-- Order comparison on lifted numerals for any relation `R` on natural numbers. -/
theorem lemma6_5_lift_ord {R : Nat -> Nat -> Prop} {Delta : List Kind} {Gamma : List ITy}
    {sigma : ITy} (hks : HasKind interpSig Delta sigma .star) {m n : Nat} (hmn : R n m) :
    OpenOrd R Delta Gamma sigma (ITerm.lift sigma (ITerm.natLit n)) (ITerm.lift sigma (ITerm.natLit m)) :=
  lemma4_22_lift_mono hks (And.intro (fterm_hasType_natLit n) (And.intro (fterm_hasType_natLit m) (fun _ =>
    closedOrd_nat_iff.mpr (And.intro (isClosedITerm_natLit n) (And.intro (isClosedITerm_natLit m)
      (Exists.intro n (Exists.intro m (And.intro (hasNormalForm_natLit_self n)
        (And.intro (hasNormalForm_natLit_self m) hmn)))))))))

/-- Order comparison on lifted numerals: `m < n` implies `lift_sigma n > lift_sigma m`. -/
theorem lemma6_5_lift_gt_of_lt {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    (hks : HasKind interpSig Delta sigma .star) {m n : Nat} (hmn : m < n) :
    IGt Delta Gamma sigma (ITerm.lift sigma (ITerm.natLit n)) (ITerm.lift sigma (ITerm.natLit m)) :=
  lemma6_5_lift_ord hks hmn

/-- Order comparison on lifted numerals: `m <= n` implies `lift_sigma n >= lift_sigma m`. -/
theorem lemma6_5_lift_ge_of_le {Delta : List Kind} {Gamma : List ITy} {sigma : ITy}
    (hks : HasKind interpSig Delta sigma .star) {m n : Nat} (hmn : m <= n) :
    IGe Delta Gamma sigma (ITerm.lift sigma (ITerm.natLit n)) (ITerm.lift sigma (ITerm.natLit m)) :=
  lemma6_5_lift_ord hks hmn

/-- Positive scaling helper (used across Appendix B): `1 <= n` implies `(lift_sigma n) * s >= s`. -/
theorem lemma6_5_mult_lift_ge {Delta : List Kind} {Gamma : List ITy} {sigma : ITy} {s : ITerm}
    {n : Nat} (hn : 1 <= n) (hs : FTerm.HasType interpSig interpTermSig Delta Gamma s sigma) :
    IGe Delta Gamma sigma (ITerm.binOp .mult sigma (ITerm.lift sigma (ITerm.natLit n)) s) s :=
  lemma4_13_ige_trans
    (lemma4_25_binOp_ge .mult (lemma6_5_lift_ge_of_le (fterm_hasType_kind hs) hn) hs).1
    (lemma6_3_lift1_mult hs).1

/-! ## Section 4: Heterogeneous `foldl` Termination Proof (Examples 3.7, 5.14, 6.2, and 6.6) -/

/-- Parallel term substitution preserves typing without an external `CtxWF` hypothesis. -/
theorem hasType_tmSubst_exact {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma Gamma' : List (TyCon S)} {gamma : Nat -> Preterm S F} {t : Preterm S F} {tau : TyCon S}
    (ht : HasType S F Delta Gamma t tau)
    (hg : forall i ty, ctxGet Gamma i = some ty -> HasKind S Delta ty .star ->
      HasType S F Delta Gamma' (gamma i) ty) : HasType S F Delta Gamma' (tmSubst gamma t) tau := by
  induction ht generalizing Gamma' gamma with
  | var hget hk => exact hg _ _ hget hk
  | const f => exact HasType.const f
  | lam hty _ ih => exact HasType.lam hty (ih (fun i ty hget hk => by
      cases i with
      | zero => cases Option.some.inj hget; exact HasType.var rfl hty
      | succ j => exact hasType_tmShift (hg j ty hget hk)))
  | @tlam D0 G0 k _ _ _ ih =>
      refine HasType.tlam (ih (fun i ty hget hk => ?_))
      rw [ctxGet_map] at hget
      cases h0 : ctxGet G0 i with
      | none => rw [h0] at hget; cases hget
      | some ty0 =>
          rw [h0] at hget; cases Option.some.inj hget
          have hk0 : HasKind S D0 ty0 .star := by
            rw [<- tySubst1_tyShift ty0 (chi S k)]; exact hasKind_tySubst1 hk (hasKind_chi k D0)
          exact hasType_tmTyShift (hg i ty0 h0 hk0)
  | app _ _ ih1 ih2 => exact HasType.app (ih1 hg) (ih2 hg)
  | tapp _ hty ih => exact HasType.tapp (ih hg) hty
  | conv _ hc hk ih => exact HasType.conv (ih hg) hc hk

/-- Single-variable term substitution preserves typing without an external `CtxWF` hypothesis. -/
theorem hasType_tmSubst1_exact {S : TySig} {F : TermSig S} {Delta : List Kind}
    {Gamma : List (TyCon S)} {t u : Preterm S F} {sigma tau : TyCon S}
    (ht : HasType S F Delta (sigma :: Gamma) t tau) (hu : HasType S F Delta Gamma u sigma) :
    HasType S F Delta Gamma (tmSubst1 t u) tau :=
  hasType_tmSubst_exact ht (fun i ty hget hk => by
    cases i with | zero => cases Option.some.inj hget; exact hu | succ j => exact HasType.var hget hk)

/-- Lift a `PFSReplacement` under a newly bound term variable of type `ty`. -/
def PFSReplacement.liftTm {S : TySig} {P : PFSSig S} {D D' : List Kind} {G G' : List (TyCon S)}
    (d : PFSReplacement P D D' G G') {ty : TyCon S} (hty : HasKind S D ty .star) :
    PFSReplacement P D D' (ty :: G) (tySubst d.omega ty :: G') where
  omega := d.omega; omega_kind := d.omega_kind; gamma := upTmSubst d.gamma
  gamma_typed i a hget := by
    cases i with
    | zero => cases Option.some.inj hget; exact HasType.var rfl (hasKind_tySubst hty d.omega_kind)
    | succ j => exact hasType_tmShift (d.gamma_typed j a hget)
  gamma_pfs i := by
    cases i with | zero => trivial | succ j => exact isPFSPreterm_tmRename (fun x => x + 1) (d.gamma_pfs j)

/-- Lift a `PFSReplacement` under a newly bound type variable of kind `k`. -/
def PFSReplacement.liftTy {S : TySig} {P : PFSSig S} {D D' : List Kind} {G G' : List (TyCon S)}
    (d : PFSReplacement P D D' G G') (k : Kind) :
    PFSReplacement P (k :: D) (k :: D') (G.map tyShift) (G'.map tyShift) where
  omega := upTySubst d.omega
  omega_kind i ki hget := by
    cases i with | zero => exact HasKind.tvar hget | succ j => exact hasKind_tyShift (d.omega_kind j ki hget)
  gamma i := tmTyShift (d.gamma i)
  gamma_typed i a hget := by
    rw [ctxGet_map] at hget
    cases h0 : ctxGet G i with
    | none => rw [h0] at hget; cases hget
    | some t0 =>
        rw [h0] at hget; cases Option.some.inj hget
        have hsh : tySubst (upTySubst d.omega) (tyShift t0) = tyShift (tySubst d.omega t0) := by
          unfold tyShift; rw [tySubst_tyRename, tyRename_tySubst]; rfl
        rw [hsh]; exact hasType_tmTyShift (d.gamma_typed i t0 h0)
  gamma_pfs i := by
    have hty : tmTyShift (d.gamma i) = tmTySubst (fun j => .tvar (j + 1)) (d.gamma i) := by
      have := tmTySubst_tmTyRename (S := S) (F := P.toTermSig) TyCon.tvar (fun j => j + 1) (d.gamma i)
      rw [tmTySubst_var] at this; exact this
    rw [hty]; exact isPFSPreterm_tmTySubst _ (d.gamma_pfs i)

/-- Applying a `PFSReplacement` preserves quotient typing `FTerm.HasType`. -/
theorem PFSReplacement.apply_hasType {S : TySig} {P : PFSSig S} {D D' : List Kind}
    {G G' : List (TyCon S)} (d : PFSReplacement P D D' G G') {t : FTerm S P.toTermSig} {tau : TyCon S}
    (ht : FTerm.HasType S P.toTermSig D G t tau) :
    FTerm.HasType S P.toTermSig D' G' (d.apply t) (tySubst d.omega tau) := by
  cases ht with | intro p hp =>
    rw [hp.1]; exact Exists.intro (d.applyPreterm p) (And.intro rfl (d.applyPreterm_hasType hp.2))

/-- `PFSReplacement.apply` distributes over `FTerm.app`. -/
theorem PFSReplacement.apply_app {S : TySig} {P : PFSSig S} {D D' : List Kind} {G G' : List (TyCon S)}
    (d : PFSReplacement P D D' G G') (x y : FTerm S P.toTermSig) :
    d.apply (FTerm.app x y) = FTerm.app (d.apply x) (d.apply y) := by
  induction x using Quotient.ind with | _ _ => induction y using Quotient.ind with | _ _ => rfl

/-- `PFSReplacement.apply` distributes over `FTerm.tapp`. -/
theorem PFSReplacement.apply_tapp {S : TySig} {P : PFSSig S} {D D' : List Kind} {G G' : List (TyCon S)}
    (d : PFSReplacement P D D' G G') (x : FTerm S P.toTermSig) (ty : TyCon S) :
    d.apply (FTerm.tapp x ty) = FTerm.tapp (d.apply x) (tySubst d.omega ty) := by
  induction x using Quotient.ind with | _ _ => rfl

/-- `PFSReplacement.apply` distributes over `FTerm.lam`. -/
theorem PFSReplacement.apply_lam {S : TySig} {P : PFSSig S} {D D' : List Kind} {G G' : List (TyCon S)}
    (d : PFSReplacement P D D' G G') {ty : TyCon S} (hty : HasKind S D ty .star) (x : FTerm S P.toTermSig) :
    d.apply (FTerm.lam ty x) = FTerm.lam (tySubst d.omega ty) ((d.liftTm hty).apply x) := by
  induction x using Quotient.ind with | _ _ => rfl

/-- `PFSReplacement.apply` distributes over `FTerm.tlam`. -/
theorem PFSReplacement.apply_tlam {S : TySig} {P : PFSSig S} {D D' : List Kind} {G G' : List (TyCon S)}
    (d : PFSReplacement P D D' G G') (k : Kind) (x : FTerm S P.toTermSig) :
    d.apply (FTerm.tlam k x) = FTerm.tlam k ((d.liftTy k).apply x) := by
  induction x using Quotient.ind with | _ _ => rfl

/-- `PFSReplacement.apply` commutes with `FTerm.tmSubst1`. -/
theorem PFSReplacement.apply_tmSubst1 {S : TySig} {P : PFSSig S} {D D' : List Kind}
    {G G' : List (TyCon S)} (d : PFSReplacement P D D' G G') {ty : TyCon S}
    (hty : HasKind S D ty .star) (s t : FTerm S P.toTermSig) :
    d.apply (FTerm.tmSubst1 s t) = FTerm.tmSubst1 ((d.liftTm hty).apply s) (d.apply t) := by
  induction s using Quotient.ind with | _ p => induction t using Quotient.ind with | _ q =>
    show FTerm.mk (tmSubst d.gamma (tmTySubst d.omega (tmSubst1 p q))) =
      FTerm.mk (tmSubst1 (tmSubst (upTmSubst d.gamma) (tmTySubst d.omega p))
        (tmSubst d.gamma (tmTySubst d.omega q)))
    unfold tmSubst1; rw [tmTySubst_tmSubst, tmSubst_comp, tmSubst_comp]
    congr 2; funext i; cases i with
    | zero => rfl
    | succ j => exact (tmSubst1_tmShift (d.gamma j) (tmSubst d.gamma (tmTySubst d.omega q))).symm

/-- `PFSReplacement.apply` commutes with `FTerm.tmTySubst1`. -/
theorem PFSReplacement.apply_tmTySubst1 {S : TySig} {P : PFSSig S} {D D' : List Kind}
    {G G' : List (TyCon S)} (d : PFSReplacement P D D' G G') (k : Kind) (s : FTerm S P.toTermSig)
    (ty : TyCon S) :
    d.apply (FTerm.tmTySubst1 s ty) = FTerm.tmTySubst1 ((d.liftTy k).apply s) (tySubst d.omega ty) := by
  induction s using Quotient.ind with | _ p =>
    show FTerm.mk (tmSubst d.gamma (tmTySubst d.omega (tmTySubst1 p ty))) =
      FTerm.mk (tmTySubst1 (tmSubst (fun i => tmTyShift (d.gamma i)) (tmTySubst (upTySubst d.omega) p))
        (tySubst d.omega ty))
    unfold tmTySubst1; rw [tmTySubst_tmSubst, tmTySubst_comp, tmTySubst_comp]
    have hg : (fun i => tmTySubst (consTy (tySubst d.omega ty) TyCon.tvar) (tmTyShift (d.gamma i))) = d.gamma := by
      funext i; exact tmTySubst1_tmTyShift (d.gamma i) (tySubst d.omega ty)
    have ho : (fun i => tySubst d.omega (consTy ty TyCon.tvar i)) =
        (fun i => tySubst (consTy (tySubst d.omega ty) TyCon.tvar) (upTySubst d.omega i)) := by
      funext i; cases i with | zero => rfl | succ j => exact (tySubst1_tyShift (d.omega j) (tySubst d.omega ty)).symm
    rw [hg, ho]

/-- Helper: `TyConv S sigma (.tapp (tyShift (.tlam k sigma)) (.tvar 0))`. -/
theorem tyConv_tapp_tlam_var0 {S : TySig} (k : Kind) (sigma : TyCon S) :
    TyConv S sigma (.tapp (tyShift (.tlam k sigma)) (.tvar 0)) := by
  have hsub : tySubst1 (tyRename (upRen (fun i => i + 1)) sigma) (.tvar 0) = sigma := by
    unfold tySubst1; rw [tySubst_tyRename]
    have hfun : (fun i => @consTy S (.tvar 0) TyCon.tvar (upRen (fun j => j + 1) i)) = @TyCon.tvar S := by
      funext i; cases i <;> rfl
    rw [hfun, tySubst_var]
  have hbeta := TyBeta.beta (S := S) k (tyRename (upRen (fun i => i + 1)) sigma) (.tvar 0)
  rw [hsub] at hbeta; exact RedStar.single (Or.inr hbeta)

/-- Helper: `FTerm.HasType` conversion rule on any `(S, F)`. -/
theorem fterm_hasType_conv_gen {S : TySig} {F : TermSig S} {D : List Kind} {G : List (TyCon S)}
    {x : FTerm S F} {a b : TyCon S} (hx : FTerm.HasType S F D G x a) (hc : TyConv S a b)
    (hkb : HasKind S D b .star) : FTerm.HasType S F D G x b := by
  cases hx with | intro px hpx => exact Exists.intro px (And.intro hpx.1 (HasType.conv hpx.2 hc hkb))

/-- Type-constructor symbol for heterogeneous lists (Example 3.7). -/
inductive FoldlTySym : Type where
  -- Heterogeneous list type constructor `List : *`.
  | list : FoldlTySym

/-- Type constructor signature for the heterogeneous `foldl` PFS (Example 3.7). -/
def foldlTySig : TySig where
  Sym := FoldlTySym; kindOf | .list => .star; baseSym := .list; baseSym_kind := rfl

/-- Function symbols of the heterogeneous `foldl` PFS (Example 3.7): `@`, `A`, `nil`, `cons`, `foldl`. -/
inductive FoldlSym : Type where
  -- Polymorphic term application symbol `@ : forall a b. (a -> b) -> a -> b`.
  | appSym : FoldlSym
  -- Polymorphic type application symbol `A : forall (a : * => *) b. (forall g. a g) -> a b`.
  | tappSym : FoldlSym
  -- Empty heterogeneous list constructor `nil : List`.
  | nilSym : FoldlSym
  -- Heterogeneous list cons constructor `cons : forall a. a -> List -> List`.
  | consSym : FoldlSym
  -- Heterogeneous left fold `foldl : forall b. (forall a. b -> a -> b) -> b -> List -> b`.
  | foldlSym : FoldlSym

/-- Type of the polymorphic folding step function `forall (alpha : *). sigma -> alpha -> sigma`. -/
def foldlStepTy (sigma : TyCon foldlTySig) : TyCon foldlTySig :=
  .tforall .star (.tarr (tyShift sigma) (.tarr (.tvar 0) (tyShift sigma)))

/-- **Example 3.7 (Heterogeneous `foldl` PFS Signature, Czajka & Kop 2019, Section 3):** The
five-symbol PFS signature with `@`, `A`, `nil`, `cons`, and `foldl`. -/
def foldlPFSSig : PFSSig foldlTySig where
  Sym := FoldlSym
  tyArgKinds
    | .appSym => [.star, .star] | .tappSym => [.arrow .star .star, .star]
    | .nilSym => [] | .consSym => [.star] | .foldlSym => [.star]
  tmArgTypes
    | .appSym => [.tarr (.tvar 1) (.tvar 0), .tvar 1]
    | .tappSym => [.tforall .star (.tapp (.tvar 2) (.tvar 0))]
    | .nilSym => [] | .consSym => [.tvar 0, .tconst .list]
    | .foldlSym => [foldlStepTy (.tvar 0), .tvar 0, .tconst .list]
  retType
    | .appSym => .tvar 0 | .tappSym => .tapp (.tvar 1) (.tvar 0)
    | .nilSym => .tconst .list | .consSym => .tconst .list | .foldlSym => .tvar 0
  retType_atom f := by
    cases f with
    | appSym | foldlSym | nilSym | consSym =>
        exact And.intro (fun _ h => by cases h) (And.intro (fun _ _ h => by cases h) (fun _ _ h => by cases h))
    | tappSym =>
        refine And.intro (fun _ h => ?_) (And.intro (fun _ _ h => by cases h) (fun _ _ h => by cases h))
        cases h with | tappL h1 => cases h1 | tappR h2 => cases h2
  tmArgTypes_kind f ty hm := by
    cases f with
    | appSym => cases hm with
      | head => exact HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)
      | tail _ hm => cases hm with | head => exact HasKind.tvar rfl | tail _ hm => cases hm
    | tappSym => cases hm with
      | head => exact HasKind.tforall (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl))
      | tail _ hm => cases hm
    | nilSym => cases hm
    | consSym => cases hm with
      | head => exact HasKind.tvar rfl
      | tail _ hm => cases hm with | head => exact HasKind.tconst (S := foldlTySig) .list | tail _ hm => cases hm
    | foldlSym => cases hm with
      | head => exact HasKind.tforall (HasKind.tarr (HasKind.tvar rfl)
          (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))
      | tail _ hm => cases hm with
        | head => exact HasKind.tvar rfl
        | tail _ hm => cases hm with | head => exact HasKind.tconst (S := foldlTySig) .list | tail _ hm => cases hm
  retType_kind f := by
    cases f with
    | appSym | foldlSym => exact HasKind.tvar rfl
    | nilSym | consSym => exact HasKind.tconst (S := foldlTySig) .list
    | tappSym => exact HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl)

/-- Helper: `tySubst omega (foldlStepTy sigma) = foldlStepTy (tySubst omega sigma)`. -/
theorem tySubst_foldlStepTy (omega : Nat -> TyCon foldlTySig) (sigma : TyCon foldlTySig) :
    tySubst omega (foldlStepTy sigma) = foldlStepTy (tySubst omega sigma) := by
  have hsh : tySubst (upTySubst omega) (tyShift sigma) = tyShift (tySubst omega sigma) := by
    unfold tyShift; rw [tySubst_tyRename, tyRename_tySubst]; rfl
  simp only [foldlStepTy, tySubst, hsh]; rfl

/-- Helper: lift `hasType_pfsApp_prefix` directly to a fully applied quotient `mkFApps (mkFTApps ...)`. -/
theorem fterm_hasType_pfsApp_full {S : TySig} (P : PFSSig S) {D : List Kind} {G : List (TyCon S)}
    (f : P.Sym) {tys : List (TyCon S)} {args : List (Preterm S P.toTermSig)}
    (htys : TysHasKind S D tys (P.tyArgKinds f))
    (hargs : TmsHasType S P.toTermSig D G args ((P.tmArgTypes f).map (tySubst (consTys tys TyCon.tvar)))) :
    FTerm.HasType S P.toTermSig D G (mkFApps (mkFTApps (FTerm.const f) tys) (args.map FTerm.mk))
      (tySubst (consTys tys TyCon.tvar) (P.retType f)) := by
  have h1 := hasType_pfsApp_prefix P f (postTys := []) (List.append_nil _).symm htys hargs
  simp only [List.map, mkArrs] at h1
  refine Exists.intro (pfsApp P f tys args) (And.intro ?_ h1)
  show mkFApps (mkFTApps (FTerm.mk (.const f)) tys) (args.map FTerm.mk) =
    FTerm.mk (mkApps (mkTApps (.const f) tys) args)
  rw [mkFTApps_mk, mkFApps_mk]

/-- Helper: well-typedness of `@_{sigma, tau}(f, x)` at type `tau`. -/
theorem hasType_foldlApp {D : List Kind} {G : List (TyCon foldlTySig)} {sigma tau : TyCon foldlTySig}
    {f x : FTerm foldlTySig foldlPFSSig.toTermSig} (hks : HasKind foldlTySig D sigma .star)
    (hkt : HasKind foldlTySig D tau .star)
    (hf : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G f (.tarr sigma tau))
    (hx : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G x sigma) :
    FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G
      (mkFApps (mkFTApps (FTerm.const .appSym) [sigma, tau]) [f, x]) tau := by
  cases hf with | intro pf hpf => cases hx with | intro px hpx =>
    rw [hpf.1, hpx.1]
    exact fterm_hasType_pfsApp_full foldlPFSSig .appSym (tys := [sigma, tau]) (args := [pf, px])
      (TysHasKind.cons hks (TysHasKind.cons hkt TysHasKind.nil))
      (TmsHasType.cons hpf.2 (TmsHasType.cons hpx.2 TmsHasType.nil))

/-- Helper: well-typedness of `A_{lam alpha. sigma, tau}(x)` at type `tySubst1 sigma tau`. -/
theorem hasType_foldlTApp {D : List Kind} {G : List (TyCon foldlTySig)} {sigma tau : TyCon foldlTySig}
    {x : FTerm foldlTySig foldlPFSSig.toTermSig} (hks : HasKind foldlTySig (.star :: D) sigma .star)
    (hkt : HasKind foldlTySig D tau .star)
    (hx : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G x (.tforall .star sigma)) :
    FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G
      (mkFApps (mkFTApps (FTerm.const .tappSym) [.tlam .star sigma, tau]) [x]) (tySubst1 sigma tau) := by
  have hx' := fterm_hasType_conv_gen hx (tyConv_tforall (tyConv_tapp_tlam_var0 .star sigma))
    (HasKind.tforall (HasKind.tapp (hasKind_tyShift (HasKind.tlam hks)) (HasKind.tvar rfl)))
  cases hx' with | intro px hpx =>
    rw [hpx.1]
    exact fterm_hasType_conv_gen (fterm_hasType_pfsApp_full foldlPFSSig .tappSym
        (tys := [.tlam .star sigma, tau]) (args := [px])
        (TysHasKind.cons (HasKind.tlam hks) (TysHasKind.cons hkt TysHasKind.nil))
        (TmsHasType.cons hpx.2 TmsHasType.nil))
      (RedStar.single (Or.inl (TyBeta.beta .star sigma tau))) (hasKind_tySubst1 hks hkt)

/-- Helper: well-typedness of `cons_tau(h, t) : List`. -/
theorem hasType_foldlCons {D : List Kind} {G : List (TyCon foldlTySig)} {tau : TyCon foldlTySig}
    {h t : FTerm foldlTySig foldlPFSSig.toTermSig} (hkt : HasKind foldlTySig D tau .star)
    (hh : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G h tau)
    (ht : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G t (.tconst .list)) :
    FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G
      (mkFApps (mkFTApps (FTerm.const .consSym) [tau]) [h, t]) (.tconst .list) := by
  cases hh with | intro ph hph => cases ht with | intro pt hpt =>
    rw [hph.1, hpt.1]
    exact fterm_hasType_pfsApp_full foldlPFSSig .consSym (tys := [tau]) (args := [ph, pt])
      (TysHasKind.cons hkt TysHasKind.nil) (TmsHasType.cons hph.2 (TmsHasType.cons hpt.2 TmsHasType.nil))

/-- Helper: well-typedness of `foldl_sigma(f, s, l) : sigma`. -/
theorem hasType_foldlSym {D : List Kind} {G : List (TyCon foldlTySig)} {sigma : TyCon foldlTySig}
    {f s l : FTerm foldlTySig foldlPFSSig.toTermSig} (hks : HasKind foldlTySig D sigma .star)
    (hf : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G f (foldlStepTy sigma))
    (hs : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G s sigma)
    (hl : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G l (.tconst .list)) :
    FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G
      (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma]) [f, s, l]) sigma := by
  cases hf with | intro pf hpf => cases hs with | intro ps hps => cases hl with | intro pl hpl =>
    rw [hpf.1, hps.1, hpl.1]
    exact fterm_hasType_pfsApp_full foldlPFSSig .foldlSym (tys := [sigma]) (args := [pf, ps, pl])
      (TysHasKind.cons hks TysHasKind.nil)
      (TmsHasType.cons hpf.2 (TmsHasType.cons hps.2 (TmsHasType.cons hpl.2 TmsHasType.nil)))

/-- Rewrite relation for the two polymorphic beta-reduction rules (`@` and `A`) of Example 3.7. -/
inductive FoldlBetaMem : List Kind -> List (TyCon foldlTySig) -> TyCon foldlTySig ->
    FTerm foldlTySig foldlPFSSig.toTermSig -> FTerm foldlTySig foldlPFSSig.toTermSig -> Prop where
  -- Term beta rule: `@_{sigma, tau}(lam (x : sigma). s, t) -> s[0 := t]`.
  | appBeta {D : List Kind} {G : List (TyCon foldlTySig)} {sigma tau : TyCon foldlTySig}
      {s t : FTerm foldlTySig foldlPFSSig.toTermSig}
      (hks : HasKind foldlTySig D sigma .star) (hkt : HasKind foldlTySig D tau .star)
      (hs : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D (sigma :: G) s tau)
      (ht : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G t sigma) :
      FoldlBetaMem D G tau
        (mkFApps (mkFTApps (FTerm.const .appSym) [sigma, tau]) [FTerm.lam sigma s, t]) (FTerm.tmSubst1 s t)
  -- Type beta rule: `A_{lam alpha. sigma, tau}(Lambda alpha. s) -> s[0 := tau]`.
  | tappBeta {D : List Kind} {G : List (TyCon foldlTySig)} {sigma tau : TyCon foldlTySig}
      {s : FTerm foldlTySig foldlPFSSig.toTermSig}
      (hks : HasKind foldlTySig (.star :: D) sigma .star) (hkt : HasKind foldlTySig D tau .star)
      (hs : FTerm.HasType foldlTySig foldlPFSSig.toTermSig (.star :: D) (G.map tyShift) s sigma) :
      FoldlBetaMem D G (tySubst1 sigma tau)
        (mkFApps (mkFTApps (FTerm.const .tappSym) [.tlam .star sigma, tau]) [FTerm.tlam .star s])
        (FTerm.tmTySubst1 s tau)

/-- Step argument `@_{tau, sigma}(@_{sigma, tau -> sigma}(A_{lam a. sigma -> a -> sigma, tau}(f), s), h)`
in the `foldl(cons)` right-hand side (Example 3.7). -/
def foldlConsStepArg (sigma tau : TyCon foldlTySig)
    (f s h : FTerm foldlTySig foldlPFSSig.toTermSig) : FTerm foldlTySig foldlPFSSig.toTermSig :=
  mkFApps (mkFTApps (FTerm.const .appSym) [tau, sigma])
    [mkFApps (mkFTApps (FTerm.const .appSym) [sigma, .tarr tau sigma])
      [mkFApps (mkFTApps (FTerm.const .tappSym)
        [.tlam .star (.tarr (tyShift sigma) (.tarr (.tvar 0) (tyShift sigma))), tau]) [f], s], h]

/-- Rewrite relation for the two `foldl` recursion rules (`nil` and `cons`) of Example 3.7. -/
inductive FoldlFoldMem : List Kind -> List (TyCon foldlTySig) -> TyCon foldlTySig ->
    FTerm foldlTySig foldlPFSSig.toTermSig -> FTerm foldlTySig foldlPFSSig.toTermSig -> Prop where
  -- Base case: `foldl_sigma(f, s, nil) -> s`.
  | foldNil {D : List Kind} {G : List (TyCon foldlTySig)} {sigma : TyCon foldlTySig}
      {f s : FTerm foldlTySig foldlPFSSig.toTermSig} (hks : HasKind foldlTySig D sigma .star)
      (hf : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G f (foldlStepTy sigma))
      (hs : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G s sigma) :
      FoldlFoldMem D G sigma
        (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma]) [f, s, FTerm.const .nilSym]) s
  -- Step case: `foldl_sigma(f, s, cons_tau(h, t)) -> foldl_sigma(f, @(@(A(f), s), h), t)`.
  | foldCons {D : List Kind} {G : List (TyCon foldlTySig)} {sigma tau : TyCon foldlTySig}
      {f s h t : FTerm foldlTySig foldlPFSSig.toTermSig}
      (hks : HasKind foldlTySig D sigma .star) (hkt : HasKind foldlTySig D tau .star)
      (hf : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G f (foldlStepTy sigma))
      (hs : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G s sigma)
      (hh : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G h tau)
      (ht : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G t (.tconst .list)) :
      FoldlFoldMem D G sigma
        (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma])
          [f, s, mkFApps (mkFTApps (FTerm.const .consSym) [tau]) [h, t]])
        (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma]) [f, foldlConsStepArg sigma tau f s h, t])

/-- The two polymorphic beta-reduction rules of Example 3.7 packaged as a `PFSRewriteRules`. -/
def foldlBetaRules : PFSRewriteRules foldlPFSSig where
  mem := FoldlBetaMem
  lhs_typed h := by
    cases h with
    | appBeta hks hkt hs ht => cases hs with | intro ps hps =>
        exact hasType_foldlApp hks hkt
          (Exists.intro (.lam _ ps) (And.intro (by rw [hps.1]; rfl) (HasType.lam hks hps.2))) ht
    | tappBeta hks hkt hs => cases hs with | intro ps hps =>
        exact hasType_foldlTApp hks hkt
          (Exists.intro (.tlam .star ps) (And.intro (by rw [hps.1]; rfl) (HasType.tlam hps.2)))
  rhs_typed h := by
    cases h with
    | appBeta _ _ hs ht => cases hs with | intro ps hps => cases ht with | intro pt hpt =>
        rw [hps.1, hpt.1]; exact Exists.intro (tmSubst1 ps pt) (And.intro rfl (hasType_tmSubst1_exact hps.2 hpt.2))
    | tappBeta _ hkt hs => cases hs with | intro ps hps =>
        rw [hps.1]; exact Exists.intro (tmTySubst1 ps _) (And.intro rfl (lemma2_6_tmTySubst1 hps.2 hkt))
  closed_repl h d := by
    cases h with
    | appBeta hks hkt hs ht =>
        simp only [mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_lam hks, d.apply_tmSubst1 hks]
        exact FoldlBetaMem.appBeta (hasKind_tySubst hks d.omega_kind) (hasKind_tySubst hkt d.omega_kind)
          ((d.liftTm hks).apply_hasType hs) (d.apply_hasType ht)
    | tappBeta hks hkt hs =>
        simp only [mkFApps, mkFTApps, d.apply_app, d.apply_tapp, d.apply_tlam .star,
          d.apply_tmTySubst1 .star, tySubst_tySubst1, tySubst]
        exact FoldlBetaMem.tappBeta (hasKind_tySubst hks (d.liftTy .star).omega_kind)
          (hasKind_tySubst hkt d.omega_kind) ((d.liftTy .star).apply_hasType hs)

/-- The two `foldl` recursion rules of Example 3.7 packaged as a `PFSRewriteRules`. -/
def foldlFoldRules : PFSRewriteRules foldlPFSSig where
  mem := FoldlFoldMem
  lhs_typed h := by
    cases h with
    | foldNil hks hf hs =>
        exact hasType_foldlSym hks hf hs
          (Exists.intro (.const .nilSym) (And.intro rfl (HasType.const (F := foldlPFSSig.toTermSig) .nilSym)))
    | foldCons hks hkt hf hs hh ht => exact hasType_foldlSym hks hf hs (hasType_foldlCons hkt hh ht)
  rhs_typed {D G sigma l r} h := by
    cases h with
    | foldNil _ _ hs => exact hs
    | @foldCons tau _ _ _ _ hks hkt hf hs hh ht =>
        have hbody : HasKind foldlTySig (.star :: D) (.tarr (tyShift sigma) (.tarr (.tvar 0) (tyShift sigma))) .star :=
          HasKind.tarr (hasKind_tyShift hks) (HasKind.tarr (HasKind.tvar rfl) (hasKind_tyShift hks))
        have ha1 := hasType_foldlTApp hbody hkt hf
        have hsub : tySubst1 (.tarr (tyShift sigma) (.tarr (.tvar 0) (tyShift sigma))) tau =
            .tarr sigma (.tarr tau sigma) := by
          simp only [tySubst1, tySubst, consTy, tyShift, tySubst_tyRename, tySubst_var]
        rw [hsub] at ha1
        exact hasType_foldlSym hks hf
          (hasType_foldlApp hkt hks (hasType_foldlApp hks (HasKind.tarr hkt hks) ha1 hs) hh) ht
  closed_repl {D D' G G' sigma l r} h d := by
    cases h with
    | foldNil hks hf hs =>
        simp only [mkFApps, mkFTApps, d.apply_app, d.apply_tapp]
        have hf' := d.apply_hasType hf; rw [tySubst_foldlStepTy] at hf'
        exact FoldlFoldMem.foldNil (hasKind_tySubst hks d.omega_kind) hf' (d.apply_hasType hs)
    | foldCons hks hkt hf hs hh ht =>
        simp only [foldlConsStepArg, mkFApps, mkFTApps, d.apply_app, d.apply_tapp, tySubst]
        have hsh : tySubst (upTySubst d.omega) (tyShift sigma) = tyShift (tySubst d.omega sigma) := by
          unfold tyShift; rw [tySubst_tyRename, tyRename_tySubst]; rfl
        have hf' := d.apply_hasType hf; rw [tySubst_foldlStepTy] at hf'; rw [hsh]
        exact FoldlFoldMem.foldCons (hasKind_tySubst hks d.omega_kind) (hasKind_tySubst hkt d.omega_kind)
          hf' (d.apply_hasType hs) (d.apply_hasType hh) (d.apply_hasType ht)

/-- Combined rewrite rule set `R = foldlFoldRules U foldlBetaRules` (Example 3.7). -/
def foldlAllRules : PFSRewriteRules foldlPFSSig := foldlFoldRules.union foldlBetaRules

/-- Complete heterogeneous `foldl` Polymorphic Functional System (Example 3.7). -/
def foldlPFS : PFS where
  tySig := foldlTySig; symSig := foldlPFSSig; rules := foldlAllRules

/-- Interpretation of the heterogeneous `List` type (Example 5.14):
`TM(List) = forall (beta : *). (forall (alpha : *). beta -> alpha -> beta) -> beta -> beta`. -/
def foldlListITy : ITy :=
  .tforall .star (.tarr (.tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))) (.tarr (.tvar 0) (.tvar 0)))

/-- Closed kinding proof `[] |- foldlListITy : *`. -/
theorem foldlListITy_kind : HasKind interpSig [] foldlListITy .star :=
  HasKind.tforall (HasKind.tarr
    (HasKind.tforall (HasKind.tarr (HasKind.tvar rfl) (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl))))
    (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))

/-- Type constructor mapping `TM` for heterogeneous `foldl` (Example 5.14). -/
def foldlTM : TyConMap foldlTySig where
  mapSym | .list => foldlListITy; mapSym_kind | .list => foldlListITy_kind

/-- Interpretation body of `@` in Stage 1 (`foldlJ1`, Example 5.14): `f . x + lift_beta(flatten_alpha(x))`. -/
def foldlJ1AppBody : IPreterm :=
  mkBinOp .plus (.tvar 0) (.app (.var 1) (.var 0)) (mkLift (.tvar 0) (mkFlatten (.tvar 1) (.var 0)))

/-- Interpretation body of `A` in Stage 1 (`foldlJ1`, Example 5.14): `x * beta`. -/
def foldlJ1TAppBody : IPreterm := .tapp (.var 0) (.tvar 0)

/-- Interpretation body of `nil` (Example 5.14): `Lambda beta. lam f. lam x. x`. -/
def foldlJ1NilBody : IPreterm :=
  .tlam .star (.lam (.tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))) (.lam (.tvar 0) (.var 0)))

/-- Interpretation body of `cons` (Example 5.14). -/
def foldlJ1ConsBody : IPreterm :=
  let f_a_x_h : IPreterm := .app (.app (.tapp (.var 1) (.tvar 1)) (.var 0)) (.var 3)
  let argX : IPreterm := mkBinOp .plus (.tvar 0) f_a_x_h
    (mkLift (.tvar 0) (mkBinOp .plus ITy.nat (mkFlatten (.tvar 0) (.var 0)) (mkFlatten (.tvar 1) (.var 3))))
  .tlam .star (.lam (.tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))) (.lam (.tvar 0)
    (mkBinOp .plus (.tvar 0) (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 1)) argX)
      (mkLift (.tvar 0) (mkBinOp .plus ITy.nat
        (mkBinOp .plus ITy.nat (mkFlatten (.tvar 0) f_a_x_h) (mkFlatten (.tvar 1) (.var 3))) (mkNat 1))))))

/-- Interpretation body of `foldl` (Example 5.14). -/
def foldlJ1FoldlBody : IPreterm :=
  let fTy : ITy := .tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))
  mkBinOp .plus (.tvar 0) (.app (.app (.tapp (.var 0) (.tvar 0)) (.var 2)) (.var 1))
    (mkLift (.tvar 0) (mkBinOp .plus ITy.nat
      (mkBinOp .plus ITy.nat (mkFlatten fTy (.var 2)) (mkFlatten (.tvar 0) (.var 1))) (mkNat 1)))

/-- Helper: typing a closed interpretation symbol `mkTLams ks (mkLams as body)` from its open body. -/
theorem hasType_mkTLams_mkLams {ks : List Kind} {as : List ITy} {body : IPreterm} {ret : ITy}
    (has : forall a, List.Mem a as -> HasKind interpSig ks.reverse a .star)
    (hbody : HasType interpSig interpTermSig ks.reverse as.reverse body ret) :
    HasType interpSig interpTermSig [] [] (mkTLams ks (mkLams as body)) (mkForalls ks (mkArrs as ret)) := by
  have hlams : forall (D : List Kind) (G l : List ITy) (b : IPreterm) (r : ITy),
      (forall a, List.Mem a l -> HasKind interpSig D a .star) ->
      HasType interpSig interpTermSig D (l.reverse ++ G) b r ->
      HasType interpSig interpTermSig D G (mkLams l b) (mkArrs l r) := by
    intro D G l; induction l generalizing G with
    | nil => intro _ _ _ hb; exact hb
    | cons a _ ih =>
        intro b r hall hb; rw [List.reverse_cons, List.append_assoc] at hb
        exact HasType.lam (hall a List.mem_cons_self)
          (ih (a :: G) b r (fun x hx => hall x (List.mem_cons_of_mem a hx)) hb)
  have htlams : forall (D l : List Kind) (b : IPreterm) (r : ITy),
      HasType interpSig interpTermSig (l.reverse ++ D) [] b r ->
      HasType interpSig interpTermSig D [] (mkTLams l b) (mkForalls l r) := by
    intro D l; induction l generalizing D with
    | nil => intro _ _ hb; exact hb
    | cons k _ ih =>
        intro b r hb; rw [List.reverse_cons, List.append_assoc] at hb
        exact HasType.tlam (ih (k :: D) b r hb)
  exact htlams [] ks _ _ (by
    rw [List.append_nil]; exact hlams ks.reverse [] as body ret has (by rw [List.append_nil]; exact hbody))

/-- Joint typing and safety proof for `foldlJ1ConsBody` (Example 5.14). -/
theorem foldlJ1ConsBody_typed_and_safe :
    HasType interpSig interpTermSig [.star] [foldlListITy, .tvar 0] foldlJ1ConsBody foldlListITy /\
    (forall j, j < 2 -> IsSafeAt [.star] [foldlListITy, .tvar 0] j foldlJ1ConsBody foldlListITy) := by
  let fTy : ITy := .tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))
  have hkf : HasKind interpSig [.star, .star] fTy .star :=
    HasKind.tforall (HasKind.tarr (HasKind.tvar rfl) (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))
  have hkb : HasKind interpSig [.star, .star] (.tvar 0) .star := HasKind.tvar rfl
  have hka : HasKind interpSig [.star, .star] (.tvar 1) .star := HasKind.tvar rfl
  have hkn : HasKind interpSig [.star, .star] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  have hkl : HasKind interpSig [.star, .star] foldlListITy .star := hasKind_of_nil foldlListITy_kind
  have hsh : tyShift foldlListITy = foldlListITy := tyRename_closed (hasKind_nil_isClosedTy foldlListITy_kind) _
  let Gc : List ITy := [.tvar 0, fTy, tyShift foldlListITy, tyShift (.tvar 0)]
  have hwf : CtxWF interpSig [.star, .star] Gc := fun i ty hg => by
    cases i with | zero => cases Option.some.inj hg; exact hkb | succ i => cases i with
    | zero => cases Option.some.inj hg; exact hkf | succ i => cases i with
    | zero => cases Option.some.inj hg; rwa [hsh] | succ i => cases i with
    | zero => cases Option.some.inj hg; exact hka | succ _ => cases hg
  have hv0 : HasType interpSig interpTermSig [.star, .star] Gc (.var 0) (.tvar 0) := HasType.var rfl hkb
  have hv1 : HasType interpSig interpTermSig [.star, .star] Gc (.var 1) fTy := HasType.var rfl hkf
  have hv2 : HasType interpSig interpTermSig [.star, .star] Gc (.var 2) foldlListITy :=
    HasType.var (by simp only [Gc, ctxGet, hsh]) hkl
  have hv3 : HasType interpSig interpTermSig [.star, .star] Gc (.var 3) (.tvar 1) := HasType.var rfl hka
  have hfah := HasType.app (HasType.app (HasType.tapp hv1 hka) hv0) hv3
  have hargX := hasType_mkBinOp (op := .plus) hkb hfah
    (hasType_mkLift hkb (hasType_mkBinOp (op := .plus) hkn (hasType_mkFlatten hkb hv0) (hasType_mkFlatten hka hv3)))
  have hleft := HasType.app (HasType.app (HasType.tapp hv2 hkb) hv1) hargX
  have hright := hasType_mkLift hkb (hasType_mkBinOp (op := .plus) hkn
    (hasType_mkBinOp (op := .plus) hkn (hasType_mkFlatten hkb hfah) (hasType_mkFlatten hka hv3))
    (HasType.const (F := interpTermSig) (.natLit 1)))
  refine And.intro (HasType.tlam (HasType.lam hkf (HasType.lam hkb (hasType_mkBinOp (op := .plus) hkb hleft hright))))
    (fun j hj => lemma5_11_tlam (lemma5_11_lam hkf (lemma5_11_lam hkb (by
      cases j with
      | zero =>
          have hs2 : IsSafeAt [.star, .star] Gc 2 (.var 2) foldlListITy :=
            lemma5_11_var (by simp only [Gc, ctxGet, hsh])
          exact lemma5_11_plus_left hwf
            (lemma5_11_app hwf (lemma5_11_app hwf (lemma5_11_tapp hs2 hkb) hv1) hargX) hright
      | succ k => cases k with
        | zero =>
            exact lemma5_11_plus_right hwf hleft (lemma5_11_lift hkb (lemma5_11_plus_left hwf
              (lemma5_11_plus_right hwf (hasType_mkFlatten hkb hfah) (lemma5_11_flatten (lemma5_11_var rfl)))
              (HasType.const (F := interpTermSig) (.natLit 1))))
        | succ _ => omega))))

/-- Joint typing and safety proof for `foldlJ1FoldlBody` (Example 5.14). -/
theorem foldlJ1FoldlBody_typed_and_safe :
    HasType interpSig interpTermSig [.star]
      [foldlListITy, .tvar 0, .tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))]
      foldlJ1FoldlBody (.tvar 0) /\
    (forall j, j < 3 -> IsSafeAt [.star]
      [foldlListITy, .tvar 0, .tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))]
      j foldlJ1FoldlBody (.tvar 0)) := by
  let fTy : ITy := .tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))
  let Gf : List ITy := [foldlListITy, .tvar 0, fTy]
  have hkb : HasKind interpSig [.star] (.tvar 0) .star := HasKind.tvar rfl
  have hkf : HasKind interpSig [.star] fTy .star :=
    HasKind.tforall (HasKind.tarr (HasKind.tvar rfl) (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl)))
  have hkn : HasKind interpSig [.star] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  have hkl : HasKind interpSig [.star] foldlListITy .star := hasKind_of_nil foldlListITy_kind
  have hwf : CtxWF interpSig [.star] Gf := fun i ty hg => by
    cases i with | zero => cases Option.some.inj hg; exact hkl | succ i => cases i with
    | zero => cases Option.some.inj hg; exact hkb | succ i => cases i with
    | zero => cases Option.some.inj hg; exact hkf | succ _ => cases hg
  have hv0 : HasType interpSig interpTermSig [.star] Gf (.var 0) foldlListITy := HasType.var rfl hkl
  have hv1 : HasType interpSig interpTermSig [.star] Gf (.var 1) (.tvar 0) := HasType.var rfl hkb
  have hv2 : HasType interpSig interpTermSig [.star] Gf (.var 2) fTy := HasType.var rfl hkf
  have h1 : HasType interpSig interpTermSig [.star] Gf (mkNat 1) ITy.nat :=
    HasType.const (F := interpTermSig) (.natLit 1)
  have hleft := HasType.app (HasType.app (HasType.tapp hv0 hkb) hv2) hv1
  have hright := hasType_mkLift hkb (hasType_mkBinOp (op := .plus) hkn
    (hasType_mkBinOp (op := .plus) hkn (hasType_mkFlatten hkf hv2) (hasType_mkFlatten hkb hv1)) h1)
  refine And.intro (hasType_mkBinOp (op := .plus) hkb hleft hright) (fun j hj => by
    cases j with
    | zero =>
        have hs0 : IsSafeAt [.star] Gf 0 (.var 0) foldlListITy := lemma5_11_var rfl
        exact lemma5_11_plus_left hwf (lemma5_11_app hwf (lemma5_11_app hwf (lemma5_11_tapp hs0 hkb) hv2) hv1) hright
    | succ k => cases k with
      | zero =>
          exact lemma5_11_plus_right hwf hleft (lemma5_11_lift hkb (lemma5_11_plus_left hwf
            (lemma5_11_plus_right hwf (hasType_mkFlatten hkf hv2) (lemma5_11_flatten (lemma5_11_var rfl))) h1))
      | succ m => cases m with
        | zero =>
            exact lemma5_11_plus_right hwf hleft (lemma5_11_lift hkb (lemma5_11_plus_left hwf
              (lemma5_11_plus_left hwf (lemma5_11_flatten (lemma5_11_var rfl)) (hasType_mkFlatten hkb hv1)) h1))
        | succ _ => omega)

/-- Helper: build a `SymMap` for `foldlPFSSig` with custom `@`/`A` bodies and shared `nil`/`cons`/`foldl`. -/
def mkFoldlSymMap (appB tappB : IPreterm)
    (hApp : HasType interpSig interpTermSig [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] appB (.tvar 0))
    (hTApp : HasType interpSig interpTermSig [.star, .arrow .star .star]
      [.tforall .star (.tapp (.tvar 2) (.tvar 0))] tappB (.tapp (.tvar 1) (.tvar 0))) :
    SymMap foldlPFSSig foldlTM where
  mapSym f := mkTLams (foldlPFSSig.tyArgKinds f) (mkLams ((foldlPFSSig.tmArgTypes f).map (interpTyCon foldlTM))
    (match f with
    | .appSym => appB | .tappSym => tappB | .nilSym => foldlJ1NilBody
    | .consSym => foldlJ1ConsBody | .foldlSym => foldlJ1FoldlBody))
  mapSym_typed f := by
    rw [show interpTyCon foldlTM (foldlPFSSig.toTermSig.typeOf f) =
        mkForalls (foldlPFSSig.tyArgKinds f) (mkArrs ((foldlPFSSig.tmArgTypes f).map (interpTyCon foldlTM))
          (interpTyCon foldlTM (foldlPFSSig.retType f))) by
      simp only [PFSSig.toTermSig, interpTyCon_mkForalls, interpTyCon_mkArrs]]
    refine hasType_mkTLams_mkLams (fun a hm => by
      cases List.mem_map.mp hm with | intro ty hty =>
        rw [<- hty.2]; exact interpTyCon_hasKind foldlTM (foldlPFSSig.tmArgTypes_kind f ty hty.1)) ?_
    cases f with
    | appSym => exact hApp | tappSym => exact hTApp
    | nilSym => exact HasType.tlam (HasType.lam
        (HasKind.tforall (HasKind.tarr (HasKind.tvar rfl) (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl))))
        (HasType.lam (HasKind.tvar rfl) (HasType.var rfl (HasKind.tvar rfl))))
    | consSym => exact foldlJ1ConsBody_typed_and_safe.1 | foldlSym => exact foldlJ1FoldlBody_typed_and_safe.1

/-- Helper: safety of `mkFoldlSymMap` reduces to safety of the `@` and `A` bodies. -/
theorem mkFoldlSymMap_safe (appB tappB : IPreterm)
    (hApp : HasType interpSig interpTermSig [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] appB (.tvar 0))
    (hTApp : HasType interpSig interpTermSig [.star, .arrow .star .star]
      [.tforall .star (.tapp (.tvar 2) (.tvar 0))] tappB (.tapp (.tvar 1) (.tvar 0)))
    (hsApp : forall j, j < 2 -> IsSafeAt [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] j appB (.tvar 0))
    (hsTApp : forall j, j < 1 -> IsSafeAt [.star, .arrow .star .star]
      [.tforall .star (.tapp (.tvar 2) (.tvar 0))] j tappB (.tapp (.tvar 1) (.tvar 0))) :
    IsSafeSymMap foldlPFSSig foldlTM (mkFoldlSymMap appB tappB hApp hTApp) := fun f => by
  cases f with
  | appSym => exact Exists.intro appB (And.intro rfl (And.intro hApp hsApp))
  | tappSym => exact Exists.intro tappB (And.intro rfl (And.intro hTApp hsTApp))
  | nilSym => exact Exists.intro foldlJ1NilBody (And.intro rfl (And.intro (HasType.tlam (HasType.lam
      (HasKind.tforall (HasKind.tarr (HasKind.tvar rfl) (HasKind.tarr (HasKind.tvar rfl) (HasKind.tvar rfl))))
      (HasType.lam (HasKind.tvar rfl) (HasType.var rfl (HasKind.tvar rfl))))) (fun _ hj => by cases hj)))
  | consSym => exact Exists.intro foldlJ1ConsBody (And.intro rfl foldlJ1ConsBody_typed_and_safe)
  | foldlSym => exact Exists.intro foldlJ1FoldlBody (And.intro rfl foldlJ1FoldlBody_typed_and_safe)

/-- Joint typing and safety proof for Stage 1 `@` and `A` bodies (Example 5.14). -/
theorem foldlJ1AppTApp_typed_and_safe :
    (HasType interpSig interpTermSig [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] foldlJ1AppBody (.tvar 0) /\
      forall j, j < 2 -> IsSafeAt [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] j foldlJ1AppBody (.tvar 0)) /\
    (HasType interpSig interpTermSig [.star, .arrow .star .star]
        [.tforall .star (.tapp (.tvar 2) (.tvar 0))] foldlJ1TAppBody (.tapp (.tvar 1) (.tvar 0)) /\
      forall j, j < 1 -> IsSafeAt [.star, .arrow .star .star]
        [.tforall .star (.tapp (.tvar 2) (.tvar 0))] j foldlJ1TAppBody (.tapp (.tvar 1) (.tvar 0))) := by
  have hka : HasKind interpSig [.star, .star] (.tvar 1) .star := HasKind.tvar rfl
  have hkb : HasKind interpSig [.star, .star] (.tvar 0) .star := HasKind.tvar rfl
  have hwf : CtxWF interpSig [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] := fun i ty hg => by
    cases i with | zero => cases Option.some.inj hg; exact hka | succ j => cases j with
    | zero => cases Option.some.inj hg; exact HasKind.tarr hka hkb | succ _ => cases hg
  have hvT : HasType interpSig interpTermSig [.star, .arrow .star .star]
      [.tforall .star (.tapp (.tvar 2) (.tvar 0))] (.var 0) (.tforall .star (.tapp (.tvar 2) (.tvar 0))) :=
    HasType.var rfl (HasKind.tforall (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl)))
  let Ga : List ITy := [.tvar 1, .tarr (.tvar 1) (.tvar 0)]
  have hfx : HasType interpSig interpTermSig [.star, .star] Ga (.app (.var 1) (.var 0)) (.tvar 0) :=
    HasType.app (HasType.var rfl (HasKind.tarr hka hkb)) (HasType.var rfl hka)
  have hfl : HasType interpSig interpTermSig [.star, .star] Ga
      (mkLift (.tvar 0) (mkFlatten (.tvar 1) (.var 0))) (.tvar 0) :=
    hasType_mkLift hkb (hasType_mkFlatten hka (HasType.var rfl hka))
  refine And.intro (And.intro (hasType_mkBinOp (op := .plus) hkb hfx hfl) (fun j hj => by
      cases j with
      | zero => exact lemma5_11_plus_right hwf hfx (lemma5_11_lift hkb (lemma5_11_flatten (lemma5_11_var rfl)))
      | succ k => cases k with
        | zero => exact lemma5_11_plus_left hwf (lemma5_11_app hwf (lemma5_11_var rfl) (HasType.var rfl hka)) hfl
        | succ _ => omega))
    (And.intro (HasType.tapp hvT (HasKind.tvar rfl)) (fun j hj => by
      cases j with
      | zero =>
          have hs0 : IsSafeAt [.star, .arrow .star .star] [.tforall .star (.tapp (.tvar 2) (.tvar 0))] 0 (.var 0)
              (.tforall .star (.tapp (.tvar 2) (.tvar 0))) := lemma5_11_var rfl
          exact lemma5_11_tapp hs0 (HasKind.tvar rfl)
      | succ _ => omega))

/-- **Example 5.14 (Stage 1 Safe Symbol Mapping `foldlJ1`, Czajka & Kop 2019, Section 5):**
Interprets `@`, `A`, `nil`, `cons`, and `foldl` for Stage 1 rule removal. -/
def foldlJ1 : SymMap foldlPFSSig foldlTM :=
  mkFoldlSymMap foldlJ1AppBody foldlJ1TAppBody foldlJ1AppTApp_typed_and_safe.1.1 foldlJ1AppTApp_typed_and_safe.2.1

/-- **Example 5.14 Safety Proof:** `foldlJ1` is safe (`IsSafeSymMap`) via Lemma 5.11. -/
theorem foldlJ1_safe : IsSafeSymMap foldlPFSSig foldlTM foldlJ1 :=
  mkFoldlSymMap_safe foldlJ1AppBody foldlJ1TAppBody _ _
    foldlJ1AppTApp_typed_and_safe.1.2 foldlJ1AppTApp_typed_and_safe.2.2

/-- Helper: `IClosure.apply` fixes every closed term `u : sig`. -/
theorem iclosure_apply_of_closed {D : List Kind} {G : List ITy} (C : IClosure D G)
    {u : ITerm} {sig : ITy} (hu : IsClosedITerm u sig) : C.apply u = u := by
  cases hu with | intro p hp =>
    rw [hp.1]; exact congrArg FTerm.mk (tmSubst_tmTySubst_of_closed hp.2 C.omega C.gamma)

/-- Helper: right-hand application preserves `ClosedIEq` on closed terms (via Corollary 4.27). -/
theorem closedIEq_app_right {a b : ITy} {f x y : ITerm}
    (hf : IsClosedITerm f (.tarr a b)) (hxy : ClosedIEq a x y) :
    ClosedIEq b (FTerm.app f x) (FTerm.app f y) := by
  have hwf0 : CtxWF interpSig [] [] := fun _ _ h => by cases h
  have h0 : IClosure [] [] := defaultClosure [] [] hwf0
  have hcl_open : forall {t : ITy} {u v : ITerm}, ClosedIGe t u v -> IGe [] [] t u v := fun {t u v} huv =>
    And.intro huv.1 (And.intro huv.2.1 (fun C0 => by
      show ClosedIGe (tySubst C0.omega t) (C0.apply u) (C0.apply v)
      rw [tySubst_closed (hasKind_nil_isClosedTy (fterm_hasType_kind huv.1)) _,
        iclosure_apply_of_closed C0 huv.1, iclosure_apply_of_closed C0 huv.2.1]; exact huv))
  have hopen_cl : forall {t : ITy} {u v : ITerm}, IGe [] [] t u v -> ClosedIGe t u v := fun {t u v} huv => by
    have hres := huv.2.2 h0
    rw [tySubst_closed (hasKind_nil_isClosedTy (fterm_hasType_kind huv.1)) _,
      iclosure_apply_of_closed h0 huv.1, iclosure_apply_of_closed h0 huv.2.1] at hres; exact hres
  exact And.intro (hopen_cl (corollary4_27_app_right hwf0 hf (hcl_open hxy.1)))
    (hopen_cl (corollary4_27_app_right hwf0 hf (hcl_open hxy.2)))

/-- Helper: `ClosedIEq` implies equal numeral normal forms on every `ClosedElim` spine. -/
theorem closedIEq_eval_eq {tau : ITy} (hkt : HasKind interpSig [] tau .star) {x y : ITerm}
    (hxy : ClosedIEq tau x y) {args : List IArg} (he : ClosedElim (nfBeta tau hkt) args)
    {nx ny : Nat} (hx : HasNormalForm IStep (applyIArgs x args) (ITerm.natLit nx))
    (hy : HasNormalForm IStep (applyIArgs y args) (ITerm.natLit ny)) : nx = ny := by
  have hcl := closedElim_isClosedIArgs he; have hconv := Conv.of_redStar (nfBeta_redStar tau hkt)
  have hnat1 := closedElim_apply_isClosed he (fterm_hasType_conv hxy.1.1 hconv (nfBeta_hasKind tau hkt))
  have hnat2 := closedElim_apply_isClosed he (fterm_hasType_conv hxy.2.1 hconv (nfBeta_hasKind tau hkt))
  cases (lemma4_10_closed_ground_obs_iff hxy.1.1 hxy.1.2.1).mp hxy.1 args hcl hnat1 with | intro _ ha =>
    cases ha with | intro _ hb =>
      have ea := hasNormalForm_natLit_unique hnat1 hx hb.1; have eb := hasNormalForm_natLit_unique hnat2 hy hb.2.1
      cases (lemma4_10_closed_ground_obs_iff hxy.2.1 hxy.2.2.1).mp hxy.2 args hcl hnat2 with | intro _ hc =>
        cases hc with | intro _ hd =>
          have ec := hasNormalForm_natLit_unique hnat2 hy hd.1
          have ed := hasNormalForm_natLit_unique hnat1 hx hd.2.1; omega

/-- Helper: `IStepStar` implies open `IEq` whenever both endpoints are well-typed (no `CtxWF` needed). -/
theorem ieq_of_istepStar_typed {D : List Kind} {G : List ITy} {sigma : ITy} {s t : ITerm}
    (hs : FTerm.HasType interpSig interpTermSig D G s sigma)
    (ht : FTerm.HasType interpSig interpTermSig D G t sigma) (hred : IStepStar s t) :
    IEq D G sigma s t :=
  openIEq_of_closures hs ht (fun C =>
    istepStar_implies_closedIEq (C.apply_isClosed hs) (istepStar_closure_apply C hred))

/-- Strict increase helper: `s + lift_sigma(w + n) > s` for `n > 0` and well-typed `s : sigma`, `w : nat`. -/
theorem igt_plus_lift_plus_nat {D : List Kind} {G : List ITy} {sigma : ITy} {s w : ITerm} {n : Nat}
    (hn : 0 < n) (hs : FTerm.HasType interpSig interpTermSig D G s sigma)
    (hw : FTerm.HasType interpSig interpTermSig D G w ITy.nat) :
    IGt D G sigma (ITerm.binOp .plus sigma s
      (ITerm.lift sigma (ITerm.binOp .plus ITy.nat w (ITerm.natLit n)))) s := by
  have hks := fterm_hasType_kind hs
  have h1 := lemma4_25_binOp_ge .plus (lemma6_4_lift_binOp .plus hks hw (fterm_hasType_natLit n)).1 hs
  have h2 := lemma6_3_binOp_assoc .plus hs (fterm_hasType_lift hks hw)
    (fterm_hasType_lift hks (fterm_hasType_natLit n))
  have h3 := (lemma6_5_plus_lift_gt hn (fterm_hasType_binOp (op := .plus) hks hs (fterm_hasType_lift hks hw))).1
  have h4 := (lemma6_5_plus_ge hs (fterm_hasType_lift hks hw)).1
  exact lemma4_15_compat_ge_gt (lemma4_13_ige_trans h1.2 h2.1) (lemma4_15_compat_gt_ge h3 h4)

/-- Helper: one-shot beta-unfolding of any `mkTLams ks (mkLams as body)` applied to `tys` and `args`. -/
theorem istepStar_mkTLams_mkLams_app (ks : List Kind) (as : List ITy) (body : IPreterm)
    (tys : List ITy) (args : List IPreterm) (hks : tys.length = ks.length) (has : args.length = as.length) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (mkTLams ks (mkLams as body))) tys) (args.map FTerm.mk))
      (FTerm.mk (tmSubst (consTms args Preterm.var) (tmTySubst (consTys tys TyCon.tvar) body))) := by
  have h1 := istepStar_mkTLams_mkTApps ks tys TyCon.tvar (mkLams as body) hks
  rw [upTySubstN_var, tmTySubst_var, tmTySubst_mkLams] at h1
  have h2 := istepStar_mkLams_mkApps (as.map (tySubst (consTys tys TyCon.tvar))) [] args Preterm.var
    (tmTySubst (consTys tys TyCon.tvar) body) (by rw [List.length_map]; exact has)
  rw [List.append_nil, List.length_nil, upTmSubstN_var, tmSubst_var] at h2
  have hlhs : mkFApps (mkFTApps (FTerm.mk (mkTLams ks (mkLams as body))) tys) (args.map FTerm.mk) =
      mkFApps (FTerm.mk (mkTApps (mkTLams ks (mkLams as body)) tys)) (args.map FTerm.mk) := by
    rw [mkFTApps_mk]
  rw [hlhs]; exact RedStar.trans (istepStar_mkFApps h1 (args.map FTerm.mk)) (by rw [mkFApps_mk]; exact h2)

/-- Helper: `IStepStar` beta-unfolding of `foldlJ1` on `@_{sig, tau}(f, x)`. -/
theorem istepStar_foldlJ1_app (sig tau : ITy) (f x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (foldlJ1.mapSym .appSym)) [sig, tau]) [f, x])
      (ITerm.binOp .plus tau (FTerm.app f x) (ITerm.lift tau (ITerm.flatten sig x))) := by
  induction f using Quotient.ind with | _ pf => induction x using Quotient.ind with | _ px =>
    exact istepStar_mkTLams_mkLams_app [.star, .star] [.tarr (.tvar 1) (.tvar 0), .tvar 1]
      foldlJ1AppBody [sig, tau] [pf, px] rfl rfl

/-- Helper: `IStepStar` beta-unfolding of `foldlJ1` on `A_{phi, tau}(x)`. -/
theorem istepStar_foldlJ1_tapp (phi tau : ITy) (x : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (foldlJ1.mapSym .tappSym)) [phi, tau]) [x])
      (FTerm.tapp x tau) := by
  induction x using Quotient.ind with | _ px =>
    exact istepStar_mkTLams_mkLams_app [.arrow .star .star, .star]
      [.tforall .star (.tapp (.tvar 2) (.tvar 0))] foldlJ1TAppBody [phi, tau] [px] rfl rfl

/-- Helper: `IStepStar` beta-unfolding of `foldlJ1` on `nil * sig . f . s`. -/
theorem istepStar_foldlJ1_nil (sig : ITy) (f s : ITerm) :
    IStepStar (FTerm.app (FTerm.app (FTerm.tapp (FTerm.mk (foldlJ1.mapSym .nilSym)) sig) f) s) s := by
  induction f using Quotient.ind with | _ pf => induction s using Quotient.ind with | _ ps =>
    exact istepStar_mkTLams_mkLams_app [.star]
      [.tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1))), .tvar 0] (.var 0) [sig] [pf, ps] rfl rfl

/-- Helper: `IStepStar` beta-unfolding of `foldlJ1` on `foldl_sig(f, s, l)`. -/
theorem istepStar_foldlJ1_foldl (sig : ITy) (f s l : ITerm) :
    IStepStar (mkFApps (mkFTApps (FTerm.mk (foldlJ1.mapSym .foldlSym)) [sig]) [f, s, l])
      (ITerm.binOp .plus sig (FTerm.app (FTerm.app (FTerm.tapp l sig) f) s)
        (ITerm.lift sig (ITerm.binOp .plus ITy.nat (ITerm.binOp .plus ITy.nat
          (ITerm.flatten (.tforall .star (.tarr (tyShift sig) (.tarr (.tvar 0) (tyShift sig)))) f)
          (ITerm.flatten sig s)) (ITerm.natLit 1)))) := by
  induction f using Quotient.ind with | _ pf =>
    induction s using Quotient.ind with | _ ps =>
      induction l using Quotient.ind with | _ pl =>
        exact istepStar_mkTLams_mkLams_app [.star]
          ((foldlPFSSig.tmArgTypes .foldlSym).map (interpTyCon foldlTM)) foldlJ1FoldlBody [sig] [pf, ps, pl] rfl rfl

/-- Helper: `IStepStar` beta-unfolding of `foldlJ1` on `cons_tau(h, t) * sig . f . x`. -/
theorem istepStar_foldlJ1_cons (tau sig : ITy) (h t f x : ITerm) :
    IStepStar (FTerm.app (FTerm.app (FTerm.tapp
        (mkFApps (mkFTApps (FTerm.mk (foldlJ1.mapSym .consSym)) [tau]) [h, t]) sig) f) x)
      (ITerm.binOp .plus sig (FTerm.app (FTerm.app (FTerm.tapp t sig) f)
          (ITerm.binOp .plus sig (FTerm.app (FTerm.app (FTerm.tapp f tau) x) h)
            (ITerm.lift sig (ITerm.binOp .plus ITy.nat (ITerm.flatten sig x) (ITerm.flatten tau h)))))
        (ITerm.lift sig (ITerm.binOp .plus ITy.nat (ITerm.binOp .plus ITy.nat
          (ITerm.flatten sig (FTerm.app (FTerm.app (FTerm.tapp f tau) x) h))
          (ITerm.flatten tau h)) (ITerm.natLit 1)))) := by
  induction h using Quotient.ind with | _ ph => induction t using Quotient.ind with | _ pt =>
    induction f using Quotient.ind with | _ pf => induction x using Quotient.ind with | _ px =>
      have houter' := istepStar_mkFApps (istepStar_tappL sig
        (istepStar_mkTLams_mkLams_app [.star] [.tvar 0, foldlListITy] foldlJ1ConsBody [tau] [ph, pt] rfl rfl))
        [FTerm.mk pf, FTerm.mk px]
      let f_a_x_h : IPreterm := .app (.app (.tapp (.var 1) (.tvar 1)) (.var 0)) (.var 3)
      let argX : IPreterm := mkBinOp .plus (.tvar 0) f_a_x_h
        (mkLift (.tvar 0) (mkBinOp .plus ITy.nat (mkFlatten (.tvar 0) (.var 0)) (mkFlatten (.tvar 1) (.var 3))))
      let core : IPreterm := mkBinOp .plus (.tvar 0) (.app (.app (.tapp (.var 2) (.tvar 0)) (.var 1)) argX)
        (mkLift (.tvar 0) (mkBinOp .plus ITy.nat
          (mkBinOp .plus ITy.nat (mkFlatten (.tvar 0) f_a_x_h) (mkFlatten (.tvar 1) (.var 3))) (mkNat 1)))
      let innerBody : IPreterm := tmSubst (upTmSubstN 2 (fun i => tmTyShift (consTms [ph, pt] Preterm.var i)))
        (tmTySubst (upTySubst (consTy tau TyCon.tvar)) core)
      have hfull := RedStar.trans houter' (istepStar_mkTLams_mkLams_app [.star]
        [tySubst (upTySubst (consTy tau TyCon.tvar)) (.tforall .star (.tarr (.tvar 1) (.tarr (.tvar 0) (.tvar 1)))),
          .tvar 0] innerBody [sig] [pf, px] rfl rfl)
      have htau : tySubst (consTy sig TyCon.tvar) (tyShift tau) = tau := tySubst1_tyShift tau sig
      have hunsh : forall p : IPreterm, tmSubst (consTm px (consTm pf Preterm.var))
          (tmTySubst (consTy sig TyCon.tvar) (tmShift (tmShift (tmTyShift p)))) = p := fun p => by
        unfold tmShift; rw [tmTySubst_tmRename, tmTySubst_tmRename, tmSubst_tmRename, tmSubst_tmRename]
        rw [show (fun i => consTm px (consTm pf Preterm.var) (i + 1 + 1)) = Preterm.var by funext _; rfl, tmSubst_var]
        exact tmTySubst1_tmTyShift p sig
      have hpf : tmSubst (consTm px (consTm pf Preterm.var))
          (tmTySubst (consTy sig TyCon.tvar) (tmShift (.var 0))) = pf := rfl
      simp only [innerBody, core, argX, f_a_x_h, tmTySubst, tmSubst, mkBinOp, mkLift, mkFlatten, mkNat,
        ITy.nat, consTms, consTm, consTys, consTy, upTySubst, upTmSubstN, upTmSubst, tySubst,
        htau, hunsh pt, hunsh ph, hpf] at hfull
      exact hfull

/-- **Example 6.2 & 6.6 (Stage 1 Weak Orientation of `@` and `A`):** Both polymorphic beta rules
orient weakly (`PFSGe`) under `foldlJ1`. -/
theorem foldlJ1_orient_beta {D : List Kind} {G : List (TyCon foldlTySig)} {tau : TyCon foldlTySig}
    {l r : FTerm foldlTySig foldlPFSSig.toTermSig} (h : foldlBetaRules.mem D G tau l r) :
    PFSGe foldlTM foldlJ1 D G tau l r := by
  have hlhs_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ1 (foldlBetaRules.lhs_typed h)
  have hrhs_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ1 (foldlBetaRules.rhs_typed h)
  match h with
  | .appBeta (sigma := sigma) (s := s) (t := t) _ _ _ ht =>
      have ht_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ1 ht
      have hktI := fterm_hasType_kind hrhs_ty
      have hlift_ty := fterm_hasType_lift hktI (fterm_hasType_flatten (fterm_hasType_kind ht_ty) ht_ty)
      have hred : IStepStar (interpTerm foldlTM foldlJ1
          (mkFApps (mkFTApps (FTerm.const .appSym) [sigma, tau]) [FTerm.lam sigma s, t]))
          (ITerm.binOp .plus (interpTyCon foldlTM tau) (interpTerm foldlTM foldlJ1 (FTerm.tmSubst1 s t))
            (ITerm.lift (interpTyCon foldlTM tau)
              (ITerm.flatten (interpTyCon foldlTM sigma) (interpTerm foldlTM foldlJ1 t)))) := by
        simp only [mkFApps, mkFTApps, interpTerm_app, interpTerm_tapp, interpTerm_lam]
        rw [lemma5_6_interpTerm_tmSubst1]
        exact RedStar.trans (istepStar_foldlJ1_app _ _ _ _)
          (istepStar_binOp .plus _ (RedStar.single (istep_betaTm _ _ _)) (RedStar.refl _))
      exact lemma4_13_ige_trans (ieq_of_istepStar_typed hlhs_ty
          (fterm_hasType_binOp (op := .plus) hktI hrhs_ty hlift_ty) hred).1
        (lemma6_5_plus_ge hrhs_ty hlift_ty).1
  | .tappBeta (sigma := sigma) (tau := tau0) (s := s) _ _ _ =>
      have hred : IStepStar (interpTerm foldlTM foldlJ1
          (mkFApps (mkFTApps (FTerm.const .tappSym) [.tlam .star sigma, tau0]) [FTerm.tlam .star s]))
          (interpTerm foldlTM foldlJ1 (FTerm.tmTySubst1 s tau0)) := by
        simp only [mkFApps, mkFTApps, interpTerm_app, interpTerm_tapp, interpTerm_tlam]
        rw [lemma5_6_interpTerm_tmTySubst1]
        exact RedStar.trans (istepStar_foldlJ1_tapp _ _ _) (RedStar.single (istep_betaTy .star _ _))
      exact (ieq_of_istepStar_typed hlhs_ty hrhs_ty hred).1

/-- **Example 6.6 (Stage 1 Exact `foldl(cons)` Equation):** Under `foldlJ1`, the `foldl(cons)` LHS
is equivalent (`IEq`) to `RHS + lift(1)`. -/
theorem foldlJ1_orient_foldCons_ieq_plus1 {D : List Kind} {G : List (TyCon foldlTySig)}
    {sigma tau : TyCon foldlTySig} {f s h t : FTerm foldlTySig foldlPFSSig.toTermSig}
    (hks : HasKind foldlTySig D sigma .star) (hkt : HasKind foldlTySig D tau .star)
    (hf : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G f (foldlStepTy sigma))
    (hs : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G s sigma)
    (hh : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G h tau)
    (ht : FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G t (.tconst .list)) :
    IEq D (G.map (interpTyCon foldlTM)) (interpTyCon foldlTM sigma)
      (interpTerm foldlTM foldlJ1 (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma])
        [f, s, mkFApps (mkFTApps (FTerm.const .consSym) [tau]) [h, t]]))
      (ITerm.binOp .plus (interpTyCon foldlTM sigma)
        (interpTerm foldlTM foldlJ1 (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma])
          [f, foldlConsStepArg sigma tau f s h, t]))
        (ITerm.lift (interpTyCon foldlTM sigma) (ITerm.natLit 1))) := by
  let lhsP : FTerm foldlTySig foldlPFSSig.toTermSig := mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma])
    [f, s, mkFApps (mkFTApps (FTerm.const .consSym) [tau]) [h, t]]
  let argP := foldlConsStepArg sigma tau f s h
  let rhsP : FTerm foldlTySig foldlPFSSig.toTermSig := mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma]) [f, argP, t]
  have hmem := FoldlFoldMem.foldCons hks hkt hf hs hh ht
  have hlhs_ty : FTerm.HasType interpSig interpTermSig D (G.map (interpTyCon foldlTM))
      (interpTerm foldlTM foldlJ1 lhsP) (interpTyCon foldlTM sigma) :=
    lemma5_5_interpTerm_hasType foldlTM foldlJ1 (foldlFoldRules.lhs_typed hmem)
  have hrhs_ty : FTerm.HasType interpSig interpTermSig D (G.map (interpTyCon foldlTM))
      (interpTerm foldlTM foldlJ1 rhsP) (interpTyCon foldlTM sigma) :=
    lemma5_5_interpTerm_hasType foldlTM foldlJ1 (foldlFoldRules.rhs_typed hmem)
  have hksI := interpTyCon_hasKind foldlTM hks
  have hrhs1_ty := fterm_hasType_binOp (op := .plus) hksI hrhs_ty (fterm_hasType_lift hksI (fterm_hasType_natLit 1))
  let sigI := interpTyCon foldlTM sigma; let tauI := interpTyCon foldlTM tau
  let fI := interpTerm foldlTM foldlJ1 f; let sI := interpTerm foldlTM foldlJ1 s
  let hI := interpTerm foldlTM foldlJ1 h; let tI := interpTerm foldlTM foldlJ1 t
  let argI := ITerm.binOp .plus sigI (ITerm.binOp .plus sigI (FTerm.app (FTerm.app (FTerm.tapp fI tauI) sI) hI)
    (ITerm.lift sigI (ITerm.flatten sigI sI))) (ITerm.lift sigI (ITerm.flatten tauI hI))
  have harg_step : IStepStar (interpTerm foldlTM foldlJ1 argP) argI := by
    simp only [argP, foldlConsStepArg, mkFApps, mkFTApps, interpTerm_app, interpTerm_tapp]
    have ha1 := istepStar_foldlJ1_tapp
      (interpTyCon foldlTM (.tlam .star (.tarr (tyShift sigma) (.tarr (.tvar 0) (tyShift sigma))))) tauI fI
    have ha2 := RedStar.trans (istepStar_appL sI (istepStar_appR _ ha1))
      (istepStar_foldlJ1_app sigI (.tarr tauI sigI) (FTerm.tapp fI tauI) sI)
    have ha3 := RedStar.trans (istepStar_appL hI (istepStar_appR _ ha2))
      (istepStar_foldlJ1_app tauI sigI (ITerm.binOp .plus (.tarr tauI sigI) (FTerm.app (FTerm.tapp fI tauI) sI)
        (ITerm.lift (.tarr tauI sigI) (ITerm.flatten sigI sI))) hI)
    exact RedStar.trans ha3 (istepStar_binOp .plus sigI
      (RedStar.trans (istepStar_binOp_app .plus tauI sigI (FTerm.app (FTerm.tapp fI tauI) sI)
          (ITerm.lift (.tarr tauI sigI) (ITerm.flatten sigI sI)) hI)
        (istepStar_binOp .plus sigI (RedStar.refl _) (istepStar_lift_app tauI sigI (ITerm.flatten sigI sI) hI)))
      (RedStar.refl _))
  have hL0 := RedStar.trans (istepStar_foldlJ1_foldl sigI fI sI
      (mkFApps (mkFTApps (FTerm.mk (foldlJ1.mapSym .consSym)) [tauI]) [hI, tI]))
    (istepStar_binOp .plus sigI (istepStar_foldlJ1_cons tauI sigI hI tI fI sI) (RedStar.refl _))
  have hR0 := RedStar.trans (istepStar_foldlJ1_foldl sigI fI (interpTerm foldlTM foldlJ1 argP) tI)
    (istepStar_binOp .plus sigI (istepStar_appR _ harg_step) (istepStar_appR _ (istepStar_binOp .plus ITy.nat
      (istepStar_binOp .plus ITy.nat (RedStar.refl _) (istepStar_appR _ harg_step)) (RedStar.refl _))))
  refine openIEq_of_closures hlhs_ty hrhs1_ty (fun C => ?_)
  have hcf := C.apply_isClosed (lemma5_5_interpTerm_hasType foldlTM foldlJ1 hf)
  have hcs := C.apply_isClosed (lemma5_5_interpTerm_hasType foldlTM foldlJ1 hs)
  have hch := C.apply_isClosed (lemma5_5_interpTerm_hasType foldlTM foldlJ1 hh)
  have hct := C.apply_isClosed (lemma5_5_interpTerm_hasType foldlTM foldlJ1 ht)
  have hsig_k := hasKind_tySubst hksI C.omega_closed
  have htau_k := hasKind_tySubst (interpTyCon_hasKind foldlTM hkt) C.omega_closed
  have hknat : HasKind interpSig [] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  let sig' := tySubst C.omega sigI; let tau' := tySubst C.omega tauI
  let f' := C.apply fI; let s' := C.apply sI; let h' := C.apply hI; let t' := C.apply tI
  have hsh : tySubst (upTySubst C.omega) (tyShift (interpTyCon foldlTM sigma)) = tyShift sig' := by
    unfold tyShift; rw [tySubst_tyRename, tyRename_tySubst]; rfl
  let fTy' : ITy := .tforall .star (.tarr (tyShift sig') (.tarr (.tvar 0) (tyShift sig')))
  have hcf' : IsClosedITerm f' fTy' := by
    rwa [show tySubst C.omega (interpTyCon foldlTM (foldlStepTy sigma)) = fTy' by
      simp only [foldlStepTy, interpTyCon, interpTyCon_tyShift, tySubst, hsh]; rfl] at hcf
  have hct' : IsClosedITerm t' foldlListITy := by
    change IsClosedITerm t' (tySubst C.omega foldlListITy) at hct
    rwa [tySubst_closed (hasKind_nil_isClosedTy foldlListITy_kind) _] at hct
  let fh := FTerm.app (FTerm.app (FTerm.tapp f' tau') s') h'
  have hfh_ty : IsClosedITerm fh sig' := by
    have h1 := fterm_hasType_tapp hcf' htau_k
    simp only [tySubst1, tySubst, consTy, tyShift, tySubst_tyRename, tySubst_var] at h1
    exact fterm_hasType_app (fterm_hasType_app h1 hcs) hch
  let argL := ITerm.binOp .plus sig' fh
    (ITerm.lift sig' (ITerm.binOp .plus ITy.nat (ITerm.flatten sig' s') (ITerm.flatten tau' h')))
  let argR := ITerm.binOp .plus sig' (ITerm.binOp .plus sig' fh (ITerm.lift sig' (ITerm.flatten sig' s')))
    (ITerm.lift sig' (ITerm.flatten tau' h'))
  have hargL_ty : IsClosedITerm argL sig' := isClosedITerm_binOp hsig_k hfh_ty (isClosedITerm_lift hsig_k
    (isClosedITerm_binOp hknat (isClosedITerm_flatten hsig_k hcs) (isClosedITerm_flatten htau_k hch)))
  have hargR_ty : IsClosedITerm argR sig' := isClosedITerm_binOp hsig_k
    (isClosedITerm_binOp hsig_k hfh_ty (isClosedITerm_lift hsig_k (isClosedITerm_flatten hsig_k hcs)))
    (isClosedITerm_lift hsig_k (isClosedITerm_flatten htau_k hch))
  have htf_ty : IsClosedITerm (FTerm.app (FTerm.tapp t' sig') f') (.tarr sig' sig') := by
    have h1 := fterm_hasType_tapp hct' hsig_k
    change IsClosedITerm (FTerm.tapp t' sig') (.tarr fTy' (.tarr sig' sig')) at h1
    exact fterm_hasType_app h1 hcf'
  have harg_ieq : ClosedIEq sig' argL argR := closedIEq_of_eq_nat hargL_ty hargR_ty (fun args he => by
    cases closedElim_eval_numeral hsig_k he hfh_ty with | intro a ha =>
      cases czajka19_closed_nat_evaluates_to_unique_numeral (isClosedITerm_flatten hsig_k hcs) with | intro ns hns =>
        cases czajka19_closed_nat_evaluates_to_unique_numeral (isClosedITerm_flatten htau_k hch) with | intro nh hnh =>
          refine Exists.intro (a + (ns + nh)) (And.intro (eval_binOp_closedElim .plus hsig_k he ha
            (eval_lift_closedElim hsig_k he (hasNormalForm_binOp_nat .plus hns.1 hnh.1))) ?_)
          rw [<- Nat.add_assoc]; exact eval_binOp_closedElim .plus hsig_k he
            (eval_binOp_closedElim .plus hsig_k he ha (eval_lift_closedElim hsig_k he hns.1))
            (eval_lift_closedElim hsig_k he hnh.1))
  have htcall_ieq := closedIEq_app_right htf_ty harg_ieq
  have hredL := istepStar_closure_apply C hL0
  have hredR := istepStar_closure_apply C
    (istepStar_binOp .plus sigI hR0 (RedStar.refl (ITerm.lift sigI (ITerm.natLit 1))))
  have hlhs_eq : interpTerm foldlTM foldlJ1 lhsP =
      mkFApps (mkFTApps (FTerm.mk (foldlJ1.mapSym .foldlSym)) [sigI])
        [fI, sI, mkFApps (mkFTApps (FTerm.mk (foldlJ1.mapSym .consSym)) [tauI]) [hI, tI]] := by
    simp only [lhsP, mkFApps, mkFTApps, interpTerm_app, interpTerm_tapp]; rfl
  have hrhs_eq : interpTerm foldlTM foldlJ1 rhsP =
      mkFApps (mkFTApps (FTerm.mk (foldlJ1.mapSym .foldlSym)) [sigI]) [fI, interpTerm foldlTM foldlJ1 argP, tI] := by
    simp only [rhsP, mkFApps, mkFTApps, interpTerm_app, interpTerm_tapp]; rfl
  rw [<- hlhs_eq] at hredL; rw [<- hrhs_eq] at hredR
  dsimp only [sigI, tauI, fI, sI, hI, tI, argI] at hredL hredR
  simp only [C.apply_binOp, C.apply_lift, C.apply_flatten, iclosure_apply_natLit,
    C.apply_app, C.apply_tapp, ITy.nat, tySubst, upTySubst, hsh] at hredL hredR
  refine closedIEq_of_eq_nat (C.apply_isClosed hlhs_ty) (C.apply_isClosed hrhs1_ty) (fun args he => ?_)
  simp only [C.apply_binOp, C.apply_lift, iclosure_apply_natLit]
  cases exists_flatten_closedElim hsig_k with | intro sp hsp =>
    cases closedElim_eval_numeral hsig_k hsp.1 hfh_ty with | intro nfh hnfh_sp =>
      have hnfh := hasNormalForm_natLit_of_redStar_right (hsp.2 fh) hnfh_sp
      have hfl_f := isClosedITerm_flatten (fterm_hasType_kind hcf') hcf'
      have hfl_s := isClosedITerm_flatten hsig_k hcs
      cases czajka19_closed_nat_evaluates_to_unique_numeral (isClosedITerm_flatten htau_k hch) with | intro nh hnh =>
        cases czajka19_closed_nat_evaluates_to_unique_numeral hfl_f with | intro nf hnf =>
          cases czajka19_closed_nat_evaluates_to_unique_numeral hfl_s with | intro ns hns =>
            cases closedElim_eval_numeral hsig_k he (fterm_hasType_app htf_ty hargL_ty) with | intro ntL hntL =>
              cases closedElim_eval_numeral hsig_k he (fterm_hasType_app htf_ty hargR_ty) with | intro ntR hntR =>
                have hnt_eq := closedIEq_eval_eq hsig_k htcall_ieq he hntL hntR; subst hnt_eq
                let h1nf := hasNormalForm_natLit_self 1
                have hflat_argR := hasNormalForm_natLit_of_redStar_right (hsp.2 argR)
                  (eval_binOp_closedElim .plus hsig_k hsp.1
                    (eval_binOp_closedElim .plus hsig_k hsp.1 hnfh_sp (eval_lift_closedElim hsig_k hsp.1 hns.1))
                    (eval_lift_closedElim hsig_k hsp.1 hnh.1))
                have hevalL := hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs hredL args)
                  (eval_binOp_closedElim .plus hsig_k he
                    (eval_binOp_closedElim .plus hsig_k he hntL (eval_lift_closedElim hsig_k he
                      (hasNormalForm_binOp_nat .plus (hasNormalForm_binOp_nat .plus hnfh hnh.1) h1nf)))
                    (eval_lift_closedElim hsig_k he
                      (hasNormalForm_binOp_nat .plus (hasNormalForm_binOp_nat .plus hnf.1 hns.1) h1nf)))
                have hevalR := hasNormalForm_natLit_of_redStar_right (istepStar_applyIArgs hredR args)
                  (eval_binOp_closedElim .plus hsig_k he
                    (eval_binOp_closedElim .plus hsig_k he hntR (eval_lift_closedElim hsig_k he
                      (hasNormalForm_binOp_nat .plus (hasNormalForm_binOp_nat .plus hnf.1 hflat_argR) h1nf)))
                    (eval_lift_closedElim hsig_k he h1nf))
                have hnat_eq : (ntL + ((nfh + nh) + 1)) + ((nf + ns) + 1) =
                    (ntL + ((nf + ((nfh + ns) + nh)) + 1)) + 1 := by omega
                exact Exists.intro ((ntL + ((nfh + nh) + 1)) + ((nf + ns) + 1))
                  (And.intro hevalL (by rw [hnat_eq]; exact hevalR))

/-- **Example 6.6 (Stage 1 Strict Orientation of `foldl(nil)` and `foldl(cons)`):** Both `foldl`
recursion rules orient strictly (`PFSGt`) under `foldlJ1`. -/
theorem foldlJ1_orient_fold {D : List Kind} {G : List (TyCon foldlTySig)} {sigma : TyCon foldlTySig}
    {l r : FTerm foldlTySig foldlPFSSig.toTermSig} (h : foldlFoldRules.mem D G sigma l r) :
    PFSGt foldlTM foldlJ1 D G sigma l r := by
  have hlhs_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ1 (foldlFoldRules.lhs_typed h)
  have hrhs_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ1 (foldlFoldRules.rhs_typed h)
  match h with
  | .foldNil (f := f) (s := s) _ hf hs =>
      let sigI := interpTyCon foldlTM sigma
      let fTyI : ITy := .tforall .star (.tarr (tyShift sigI) (.tarr (.tvar 0) (tyShift sigI)))
      have hf_ty : FTerm.HasType interpSig interpTermSig D (G.map (interpTyCon foldlTM))
          (interpTerm foldlTM foldlJ1 f) fTyI := by
        have h0 := lemma5_5_interpTerm_hasType foldlTM foldlJ1 hf
        rwa [show interpTyCon foldlTM (foldlStepTy sigma) = fTyI by
          simp only [foldlStepTy, interpTyCon, interpTyCon_tyShift]; rfl] at h0
      have hs_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ1 hs
      have hksI := fterm_hasType_kind hs_ty
      have hknat : HasKind interpSig D ITy.nat .star := HasKind.tconst (S := interpSig) .nat
      have hw := fterm_hasType_binOp (op := .plus) hknat
        (fterm_hasType_flatten (fterm_hasType_kind hf_ty) hf_ty) (fterm_hasType_flatten hksI hs_ty)
      have hred : IStepStar (interpTerm foldlTM foldlJ1
          (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma]) [f, s, FTerm.const .nilSym]))
          (ITerm.binOp .plus sigI (interpTerm foldlTM foldlJ1 s) (ITerm.lift sigI (ITerm.binOp .plus ITy.nat
            (ITerm.binOp .plus ITy.nat (ITerm.flatten fTyI (interpTerm foldlTM foldlJ1 f))
              (ITerm.flatten sigI (interpTerm foldlTM foldlJ1 s))) (ITerm.natLit 1)))) := by
        simp only [mkFApps, mkFTApps, interpTerm_app, interpTerm_tapp]
        exact RedStar.trans (istepStar_foldlJ1_foldl _ _ _ _)
          (istepStar_binOp .plus _ (istepStar_foldlJ1_nil _ _ _) (RedStar.refl _))
      exact lemma4_15_compat_ge_gt (ieq_of_istepStar_typed hlhs_ty (fterm_hasType_binOp (op := .plus) hksI hs_ty
          (fterm_hasType_lift hksI (fterm_hasType_binOp (op := .plus) hknat hw (fterm_hasType_natLit 1)))) hred).1
        (igt_plus_lift_plus_nat Nat.zero_lt_one hs_ty hw)
  | .foldCons hks hkt hf hs hh ht =>
      exact lemma4_15_compat_ge_gt (foldlJ1_orient_foldCons_ieq_plus1 hks hkt hf hs hh ht).1
        (lemma6_5_plus_lift_gt Nat.zero_lt_one hrhs_ty).1

/-- Stage 2 interpretation body of `@` (Example 6.6): `f . x + lift_beta(flatten_alpha(x) + 1)`. -/
def foldlJ2AppBody : IPreterm :=
  mkBinOp .plus (.tvar 0) (.app (.var 1) (.var 0))
    (mkLift (.tvar 0) (mkBinOp .plus ITy.nat (mkFlatten (.tvar 1) (.var 0)) (mkNat 1)))

/-- Stage 2 interpretation body of `A` (Example 6.6): `x * beta + lift_{alpha beta}(1)`. -/
def foldlJ2TAppBody : IPreterm :=
  mkBinOp .plus (.tapp (.tvar 1) (.tvar 0)) (.tapp (.var 0) (.tvar 0))
    (mkLift (.tapp (.tvar 1) (.tvar 0)) (mkNat 1))

/-- Joint typing and safety proof for `foldlJ2AppBody` and `foldlJ2TAppBody` (Example 6.6). -/
theorem foldlJ2Bodies_typed_and_safe :
    (HasType interpSig interpTermSig [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] foldlJ2AppBody (.tvar 0) /\
      forall j, j < 2 -> IsSafeAt [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] j foldlJ2AppBody (.tvar 0)) /\
    (HasType interpSig interpTermSig [.star, .arrow .star .star]
        [.tforall .star (.tapp (.tvar 2) (.tvar 0))] foldlJ2TAppBody (.tapp (.tvar 1) (.tvar 0)) /\
      forall j, j < 1 -> IsSafeAt [.star, .arrow .star .star]
        [.tforall .star (.tapp (.tvar 2) (.tvar 0))] j foldlJ2TAppBody (.tapp (.tvar 1) (.tvar 0))) := by
  have hka : HasKind interpSig [.star, .star] (.tvar 1) .star := HasKind.tvar rfl
  have hkb : HasKind interpSig [.star, .star] (.tvar 0) .star := HasKind.tvar rfl
  have hkn : HasKind interpSig [.star, .star] ITy.nat .star := HasKind.tconst (S := interpSig) .nat
  have hwfA : CtxWF interpSig [.star, .star] [.tvar 1, .tarr (.tvar 1) (.tvar 0)] := fun i ty hg => by
    cases i with | zero => cases Option.some.inj hg; exact hka | succ j => cases j with
    | zero => cases Option.some.inj hg; exact HasKind.tarr hka hkb | succ _ => cases hg
  let Ga : List ITy := [.tvar 1, .tarr (.tvar 1) (.tvar 0)]
  have hfx : HasType interpSig interpTermSig [.star, .star] Ga (.app (.var 1) (.var 0)) (.tvar 0) :=
    HasType.app (HasType.var rfl (HasKind.tarr hka hkb)) (HasType.var rfl hka)
  have h1A : HasType interpSig interpTermSig [.star, .star] Ga (mkNat 1) ITy.nat :=
    HasType.const (F := interpTermSig) (.natLit 1)
  have hfl : HasType interpSig interpTermSig [.star, .star] Ga
      (mkLift (.tvar 0) (mkBinOp .plus ITy.nat (mkFlatten (.tvar 1) (.var 0)) (mkNat 1))) (.tvar 0) :=
    hasType_mkLift hkb (hasType_mkBinOp (op := .plus) hkn (hasType_mkFlatten hka (HasType.var rfl hka)) h1A)
  have hkab : HasKind interpSig [.star, .arrow .star .star] (.tapp (.tvar 1) (.tvar 0)) .star :=
    HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl)
  let tTy : ITy := .tforall .star (.tapp (.tvar 2) (.tvar 0))
  have hwfT : CtxWF interpSig [.star, .arrow .star .star] [tTy] := fun i ty hg => by
    cases i with
    | zero => cases Option.some.inj hg; exact HasKind.tforall (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl))
    | succ _ => cases hg
  have hvT : HasType interpSig interpTermSig [.star, .arrow .star .star] [tTy] (.var 0) tTy :=
    HasType.var rfl (HasKind.tforall (HasKind.tapp (HasKind.tvar rfl) (HasKind.tvar rfl)))
  have h1T := hasType_mkLift hkab (HasType.const (S := interpSig) (F := interpTermSig)
    (Delta := [.star, .arrow .star .star]) (Gamma := [tTy]) (.natLit 1))
  refine And.intro (And.intro (hasType_mkBinOp (op := .plus) hkb hfx hfl) (fun j hj => by
      cases j with
      | zero =>
          exact lemma5_11_plus_right hwfA hfx
            (lemma5_11_lift hkb (lemma5_11_plus_left hwfA (lemma5_11_flatten (lemma5_11_var rfl)) h1A))
      | succ k => cases k with
        | zero => exact lemma5_11_plus_left hwfA (lemma5_11_app hwfA (lemma5_11_var rfl) (HasType.var rfl hka)) hfl
        | succ _ => omega))
    (And.intro (hasType_mkBinOp (op := .plus) hkab (HasType.tapp hvT (HasKind.tvar rfl)) h1T) (fun j hj => by
      cases j with
      | zero =>
          have hs0 : IsSafeAt [.star, .arrow .star .star] [tTy] 0 (.var 0) tTy := lemma5_11_var rfl
          exact lemma5_11_plus_left hwfT (lemma5_11_tapp hs0 (HasKind.tvar rfl)) h1T
      | succ _ => omega))

/-- **Example 6.6 (Stage 2 Safe Symbol Mapping `foldlJ2`):** Orients both remaining beta rules
(`@` and `A`) strictly after `foldl(nil)` and `foldl(cons)` have been removed. -/
def foldlJ2 : SymMap foldlPFSSig foldlTM :=
  mkFoldlSymMap foldlJ2AppBody foldlJ2TAppBody foldlJ2Bodies_typed_and_safe.1.1 foldlJ2Bodies_typed_and_safe.2.1

/-- **Example 6.6 Stage 2 Safety Proof:** `foldlJ2` is safe (`IsSafeSymMap`) via Lemma 5.11. -/
theorem foldlJ2_safe : IsSafeSymMap foldlPFSSig foldlTM foldlJ2 :=
  mkFoldlSymMap_safe foldlJ2AppBody foldlJ2TAppBody _ _
    foldlJ2Bodies_typed_and_safe.1.2 foldlJ2Bodies_typed_and_safe.2.2

/-- **Example 6.6 (Stage 2 Strict Orientation of `@` and `A`):** Both polymorphic beta rules orient
strictly (`PFSGt`) under `foldlJ2`. -/
theorem foldlJ2_orient_beta {D : List Kind} {G : List (TyCon foldlTySig)} {tau : TyCon foldlTySig}
    {l r : FTerm foldlTySig foldlPFSSig.toTermSig} (h : foldlBetaRules.mem D G tau l r) :
    PFSGt foldlTM foldlJ2 D G tau l r := by
  have hlhs_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ2 (foldlBetaRules.lhs_typed h)
  have hrhs_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ2 (foldlBetaRules.rhs_typed h)
  match h with
  | .appBeta (sigma := sigma) (s := s) (t := t) _ _ _ ht =>
      let sigI := interpTyCon foldlTM sigma; let tauI := interpTyCon foldlTM tau
      have ht_ty := lemma5_5_interpTerm_hasType foldlTM foldlJ2 ht
      have hktI := fterm_hasType_kind hrhs_ty
      have hfl := fterm_hasType_flatten (fterm_hasType_kind ht_ty) ht_ty
      have hred : IStepStar (interpTerm foldlTM foldlJ2
          (mkFApps (mkFTApps (FTerm.const .appSym) [sigma, tau]) [FTerm.lam sigma s, t]))
          (ITerm.binOp .plus tauI (interpTerm foldlTM foldlJ2 (FTerm.tmSubst1 s t))
            (ITerm.lift tauI (ITerm.binOp .plus ITy.nat
              (ITerm.flatten sigI (interpTerm foldlTM foldlJ2 t)) (ITerm.natLit 1)))) := by
        simp only [mkFApps, mkFTApps, interpTerm_app, interpTerm_tapp, interpTerm_lam]
        rw [lemma5_6_interpTerm_tmSubst1]
        induction (interpTerm foldlTM foldlJ2 s) using Quotient.ind with | _ ps =>
          induction (interpTerm foldlTM foldlJ2 t) using Quotient.ind with | _ pt =>
            have h1 : IStepStar _ (ITerm.binOp .plus tauI (FTerm.app (FTerm.lam sigI (FTerm.mk ps)) (FTerm.mk pt))
                (ITerm.lift tauI (ITerm.binOp .plus ITy.nat (ITerm.flatten sigI (FTerm.mk pt)) (ITerm.natLit 1)))) :=
              istepStar_mkTLams_mkLams_app [.star, .star] [.tarr (.tvar 1) (.tvar 0), .tvar 1]
                foldlJ2AppBody [sigI, tauI] [.lam sigI ps, pt] rfl rfl
            exact RedStar.trans h1 (istepStar_binOp .plus _
              (RedStar.single (istep_betaTm _ (FTerm.mk ps) (FTerm.mk pt))) (RedStar.refl _))
      exact lemma4_15_compat_ge_gt (ieq_of_istepStar_typed hlhs_ty (fterm_hasType_binOp (op := .plus) hktI hrhs_ty
          (fterm_hasType_lift hktI (fterm_hasType_binOp (op := .plus)
            (HasKind.tconst (S := interpSig) .nat) hfl (fterm_hasType_natLit 1)))) hred).1
        (igt_plus_lift_plus_nat Nat.zero_lt_one hrhs_ty hfl)
  | .tappBeta (sigma := sigma) (tau := tau0) (s := s) _ _ _ =>
      let sigI := interpTyCon foldlTM sigma; let tau0I := interpTyCon foldlTM tau0
      let resI := interpTyCon foldlTM (tySubst1 sigma tau0)
      have hktI := fterm_hasType_kind hrhs_ty
      have hconv : TyConv interpSig (.tapp (.tlam .star sigI) tau0I) resI := by
        dsimp only [sigI, tau0I, resI]; rw [lemma5_3_interpTyCon_tySubst1]
        exact RedStar.single (Or.inl (TyBeta.beta .star _ _))
      have hred : IStepStar (interpTerm foldlTM foldlJ2
          (mkFApps (mkFTApps (FTerm.const .tappSym) [.tlam .star sigma, tau0]) [FTerm.tlam .star s]))
          (ITerm.binOp .plus resI (interpTerm foldlTM foldlJ2 (FTerm.tmTySubst1 s tau0))
            (ITerm.lift resI (ITerm.natLit 1))) := by
        simp only [mkFApps, mkFTApps, interpTerm_app, interpTerm_tapp, interpTerm_tlam]
        rw [lemma5_6_interpTerm_tmTySubst1]
        induction (interpTerm foldlTM foldlJ2 s) using Quotient.ind with | _ ps =>
          have h1 : IStepStar _ (ITerm.binOp .plus (.tapp (.tlam .star sigI) tau0I)
              (FTerm.tapp (FTerm.tlam .star (FTerm.mk ps)) tau0I)
              (ITerm.lift (.tapp (.tlam .star sigI) tau0I) (ITerm.natLit 1))) :=
            istepStar_mkTLams_mkLams_app [.arrow .star .star, .star]
              [.tforall .star (.tapp (.tvar 2) (.tvar 0))] foldlJ2TAppBody
              [.tlam .star sigI, tau0I] [.tlam .star ps] rfl rfl
          have h3 := RedStar.trans h1 (istepStar_binOp .plus _
            (RedStar.single (istep_betaTy .star (FTerm.mk ps) tau0I)) (RedStar.refl _))
          rw [iterm_binOp_tyConv .plus hconv, iterm_lift_tyConv hconv] at h3; exact h3
      exact lemma4_15_compat_ge_gt (ieq_of_istepStar_typed hlhs_ty
          (fterm_hasType_binOp (op := .plus) hktI hrhs_ty (fterm_hasType_lift hktI (fterm_hasType_natLit 1))) hred).1
        (lemma6_5_plus_lift_gt Nat.zero_lt_one hrhs_ty).1

/-- **Example 6.6 (Termination of Heterogeneous `foldl`, Czajka & Kop 2019, Section 6):** The full
four-rule heterogeneous `foldl` PFS is strongly normalizing (`Noetherian`) in every well-formed
context `(Delta, Gamma)` and well-kinded type `tau : *`. -/
theorem example6_6_foldl_noetherian {Delta : List Kind} {Gamma : List (TyCon foldlTySig)}
    {tau : TyCon foldlTySig} (hwf : CtxWF foldlTySig Delta Gamma)
    (hkt : HasKind foldlTySig Delta tau .star) :
    Noetherian (PFSStep foldlAllRules Delta Gamma tau) :=
  (theorem6_1_pfs_rule_removal foldlTM foldlJ1 foldlJ1_safe foldlFoldRules foldlBetaRules
    (fun _ _ _ _ _ h => foldlJ1_orient_fold h) (fun _ _ _ _ _ h => foldlJ1_orient_beta h) hwf hkt).mpr
    (theorem6_1_pfs_terminating_of_strict foldlTM foldlJ2 foldlJ2_safe foldlBetaRules
      (fun _ _ _ _ _ h => foldlJ2_orient_beta h) hwf hkt)

end PNP.Czajka19PolymorphicFunctionSymbolsTheorem
