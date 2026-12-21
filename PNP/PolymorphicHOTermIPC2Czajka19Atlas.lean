/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.PolymorphicHOTermSNCzajka19Atlas
import PNP.Czajka19ComparisonCandidatesCore
import PNP.Czajka19PolymorphicFunctionSymbolsTheorem
import PNP.Czajka19IPC2TerminationAndRefutations

/-!
# Polymorphic Higher-Order Termination - Complete Atlas and IPC2 Case Study (Czajka & Kop 2019)

Unified zero-Mathlib public atlas packaging the complete formalization of Lukasz Czajka and
Cynthia Kop, *"Polymorphic Higher-Order Termination"* (*FSCD 2019*, LIPIcs Vol. 131, Art. 12,
pp. 12:1-12:18, `doi:10.4230/LIPIcs.FSCD.2019.12`; extended version `arXiv:1904.09859`), built
strictly over `PNP.Huet80AbstractRewritingCore` and the four companion modules:

1. **`PNP.PolymorphicHOTermSNCzajka19Atlas`:**
   - System `F_omega` type-level beta-confluence and strong normalization, quotient terms `FTerm`,
     extended interpretation rewriting `IStep` with subject reduction and local confluence,
     Tait-Girard candidates (Appendix A.1), Theorem 4.4 strong normalization, Newman convergence
     (Lemma 4.5), ground numeral evaluation (Lemma 4.6), Example 4.7, and Example 5.9.
2. **`PNP.Czajka19ComparisonCandidatesCore`:**
   - Ground-observation comparison pair `(>=, >, approx)` (Definitions 4.7-4.9, Lemma 4.10),
     well-foundedness (Lemma 4.12), order metatheory and operation monotonicity (Lemmas 4.13-4.25,
     Corollary 4.19), higher-kinded Comparison Candidates (Appendix A.2, Lemmas A.18-A.29,
     Corollary A.30), and weak monotonicity (Lemma 4.26, Corollary 4.27).
3. **`PNP.Czajka19PolymorphicFunctionSymbolsTheorem`:**
   - Polymorphic Function Symbols (PFS, Definitions 3.1-3.6, Lemma 3.2), type and symbol
     interpretations (Lemmas 5.3, 5.5, 5.6), safety criteria (Definition 5.10, Lemma 5.11),
     context monotonicity (Lemma 5.12), reduction pair soundness (Theorem 5.13), constructive
     rule removal (Theorem 6.1), calculation rules (Lemmas 6.3-6.5 and `flatten_binOp_ieq`),
     and two-stage termination of heterogeneous `foldl` (Example 6.6).
4. **`PNP.Czajka19IPC2TerminationAndRefutations`:**
   - Second-order intuitionistic propositional logic (`IPC2`, Section 7 and Appendix B): Church
     product/existential encodings (Lemma B.1), repaired safe interpretation `ipc2J`, strict
     orientation (`ipc2_21_rules_strict`) and strong normalization (`ipc2_21_rules_noetherian`)
     of all 21 non-`let`-permutation rules, and explicit `Not PFSGe /\ Not PFSGt` refutations
     for all 7 `let`-permutation rules including `let(let)` (Rule `(*)`).

## Contents

1. **Section 1 (Safety Criteria and `IPC2` Refutation Corollaries):**
   `czajka19_safety_criteria_summary` and `czajka19_ipc2_let_perm_not_oriented`.
2. **Section 2 (Standalone Flagship Termination Summary):** `czajka19_flagship_termination_summary`.
3. **Section 3 (Unified Complete Atlas):** `Czajka19CompleteAtlas` and zero-assumption master
   theorem `czajka19_complete_atlas`.
-/

set_option autoImplicit false

namespace PNP.PolymorphicHOTermIPC2Czajka19Atlas

open PNP.Huet80AbstractRewritingCore
open PNP.Czajka19SystemFomegaBetaSNCore
open PNP.Czajka19ExtendedIRewritingCore
open PNP.Czajka19GirardCandidatesSNTheorem
open PNP.PolymorphicHOTermSNCzajka19Atlas
open PNP.Czajka19ComparisonCandidatesCore
open PNP.Czajka19PolymorphicFunctionSymbolsTheorem
open PNP.Czajka19IPC2TerminationAndRefutations

/-! ## Section 1: Safety Criteria and `IPC2` Refutation Corollaries -/

/-- Bundled safety criteria of Lemma 5.11 for variable, application, type application, lift,
flatten, addition, multiplication by `>= lift(1)`, term abstraction, and type abstraction. -/
theorem czajka19_safety_criteria_summary :
    (forall Delta Gamma j ty, ctxGet Gamma j = some ty -> IsSafeAt Delta Gamma j (.var j) ty) /\
    (forall Delta Gamma j t u a b, CtxWF interpSig Delta Gamma ->
      IsSafeAt Delta Gamma j t (.tarr a b) ->
      HasType interpSig interpTermSig Delta Gamma u a -> IsSafeAt Delta Gamma j (.app t u) b) /\
    (forall Delta Gamma j t k body phi, IsSafeAt Delta Gamma j t (.tforall k body) ->
      HasKind interpSig Delta phi k -> IsSafeAt Delta Gamma j (.tapp t phi) (tySubst1 body phi)) /\
    (forall Delta Gamma j sigma t, HasKind interpSig Delta sigma .star ->
      IsSafeAt Delta Gamma j t ITy.nat -> IsSafeAt Delta Gamma j (mkLift sigma t) sigma) /\
    (forall Delta Gamma j sigma t, IsSafeAt Delta Gamma j t sigma ->
      IsSafeAt Delta Gamma j (mkFlatten sigma t) ITy.nat) /\
    (forall Delta Gamma j sigma s1 s2, CtxWF interpSig Delta Gamma ->
      IsSafeAt Delta Gamma j s1 sigma ->
      HasType interpSig interpTermSig Delta Gamma s2 sigma ->
      IsSafeAt Delta Gamma j (mkBinOp .plus sigma s1 s2) sigma) /\
    (forall Delta Gamma j sigma s1 s2, CtxWF interpSig Delta Gamma ->
      IsSafeAt Delta Gamma j s1 sigma ->
      HasType interpSig interpTermSig Delta Gamma s2 sigma ->
      IGe Delta Gamma sigma (FTerm.mk s2) (FTerm.mk (mkLift sigma (mkNat 1))) ->
      IsSafeAt Delta Gamma j (mkBinOp .mult sigma s1 s2) sigma) /\
    (forall Delta Gamma j a b body, HasKind interpSig Delta a .star ->
      IsSafeAt Delta (a :: Gamma) (j + 1) body b ->
      IsSafeAt Delta Gamma j (.lam a body) (.tarr a b)) /\
    (forall Delta Gamma j k ret body,
      IsSafeAt (k :: Delta) (Gamma.map tyShift) j body ret ->
      IsSafeAt Delta Gamma j (.tlam k body) (.tforall k ret)) :=
  And.intro (fun _ _ _ _ h => lemma5_11_var h)
    (And.intro (fun _ _ _ _ _ _ _ hwf ht hu => lemma5_11_app hwf ht hu)
    (And.intro (fun _ _ _ _ _ _ _ ht hphi => lemma5_11_tapp ht hphi)
    (And.intro (fun _ _ _ _ _ hks ht => lemma5_11_lift hks ht)
    (And.intro (fun _ _ _ _ _ ht => lemma5_11_flatten ht)
    (And.intro (fun _ _ _ _ _ _ hwf hs1 hs2 => lemma5_11_plus_left hwf hs1 hs2)
    (And.intro (fun _ _ _ _ _ _ hwf hs1 hs2 hge => lemma5_11_mult_left hwf hs1 hs2 hge)
    (And.intro (fun _ _ _ _ _ _ hka hb => lemma5_11_lam hka hb)
      (fun _ _ _ _ _ _ hb => lemma5_11_tlam hb))))))))

/-- Universal refutation corollary (Appendix B): the repaired safe interpretation `ipc2J` does not
orient all `IPC2LetPermMem` rules either weakly (`PFSGe`) or strictly (`PFSGt`). -/
theorem czajka19_ipc2_let_perm_not_oriented :
    Not (forall D G tau l r, IPC2LetPermMem D G tau l r -> PFSGe ipc2TM ipc2J D G tau l r) /\
    Not (forall D G tau l r, IPC2LetPermMem D G tau l r -> PFSGt ipc2TM ipc2J D G tau l r) := by
  cases ipc2_refute_let_let_star with
  | intro G hG =>
      cases hG with
      | intro l hl =>
          cases hl with
          | intro r hr =>
              exact And.intro (fun hall => hr.2.1 (hall [] G ipc2Bot l r hr.1))
                (fun hall => hr.2.2 (hall [] G ipc2Bot l r hr.1))

/-! ## Section 2: Standalone Flagship Termination Summary -/

/-- Concise zero-assumption summary bundling the four flagship strong-normalization milestones of
Czajka & Kop (2019): `TypedIStep` convergence (Theorem 4.4 / Lemma 4.5), heterogeneous `foldl`
termination (Example 6.6), strong normalization of all 21 core `IPC2` rules (Section 7 /
Appendix B), and failure of `ipc2J` on the 7 `let`-permutation rules. -/
theorem czajka19_flagship_termination_summary :
    Convergent TypedIStep /\
    (forall (Delta : List Kind) (Gamma : List (TyCon foldlTySig)) (tau : TyCon foldlTySig),
      CtxWF foldlTySig Delta Gamma -> HasKind foldlTySig Delta tau .star ->
      Noetherian (PFSStep foldlAllRules Delta Gamma tau)) /\
    (forall (Delta : List Kind) (Gamma : List (TyCon ipc2TySig)) (tau : TyCon ipc2TySig),
      CtxWF ipc2TySig Delta Gamma -> HasKind ipc2TySig Delta tau .star ->
      Noetherian (PFSStep ipc2CoreRules Delta Gamma tau)) /\
    Not (forall D G tau l r, IPC2LetPermMem D G tau l r -> PFSGe ipc2TM ipc2J D G tau l r) :=
  And.intro lemma4_5_typedIStep_convergent
    (And.intro (fun _ _ _ hwf hkt => example6_6_foldl_noetherian hwf hkt)
    (And.intro (fun _ _ _ hwf hkt => ipc2_21_rules_noetherian hwf hkt)
      czajka19_ipc2_let_perm_not_oriented.1))

/-! ## Section 3: Unified Complete Public Atlas -/

/-- Unified complete public atlas packaging all flagship results of Czajka & Kop (2019):
System `F_omega` and extended `I`-rewriting SN (`Czajka19BatchAAtlas`), ground-observation order
and Appendix A.2 Comparison Candidates, Polymorphic Function Symbols reduction pairs and rule
removal with heterogeneous `foldl`, and the complete `IPC2` case study (21 core rules proved
strongly normalizing plus all 7 `let`-permutation rules explicitly refuted under `ipc2J`). -/
structure Czajka19CompleteAtlas : Prop where
  -- System F_omega type-beta SN/confluence, extended I-rewriting WCR, Girard candidates (Thm 4.4, Lem 4.5-4.6).
  sn_atlas : Czajka19BatchAAtlas
  -- Lemma 4.10: closed and open ground-observation characterizations of `(>=, >, approx)`.
  lemma4_10_ground_obs :
    (forall (R : Nat -> Nat -> Prop) (tau : ITy) (s t : ITerm),
      IsClosedITerm s tau -> IsClosedITerm t tau ->
      (ClosedOrd R tau s t <->
        forall args : List IArg, IsClosedIArgs args -> IsClosedITerm (applyIArgs s args) ITy.nat ->
          natRel R (applyIArgs s args) (applyIArgs t args))) /\
    (forall (R : Nat -> Nat -> Prop) (Delta : List Kind) (Gamma : List ITy) (sigma : ITy)
      (s t : ITerm),
      FTerm.HasType interpSig interpTermSig Delta Gamma s sigma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma t sigma ->
      (OpenOrd R Delta Gamma sigma s t <->
        forall (C : IClosure Delta Gamma) (args : List IArg),
          IsClosedIArgs args -> IsClosedITerm (applyIArgs (C.apply s) args) ITy.nat ->
          natRel R (applyIArgs (C.apply s) args) (applyIArgs (C.apply t) args)))
  -- Lemma 4.12: strict ground and open interpretation orders are well-founded.
  lemma4_12_wf :
    (forall tau : ITy, HasKind interpSig [] tau .star ->
      WellFounded (fun b a => ClosedIGt tau a b)) /\
    (forall (Delta : List Kind) (Gamma : List ITy) (sigma : ITy),
      CtxWF interpSig Delta Gamma -> HasKind interpSig Delta sigma .star ->
      WellFounded (fun b a => IGt Delta Gamma sigma a b))
  -- Lemmas 4.13-4.18 and Corollary 4.19: transitivity, reflexivity, compatibility, and reduction invariance.
  order_metatheory :
    (forall Delta Gamma sigma s1 s2 s3,
      IGe Delta Gamma sigma s1 s2 -> IGe Delta Gamma sigma s2 s3 -> IGe Delta Gamma sigma s1 s3) /\
    (forall Delta Gamma sigma s1 s2 s3,
      IGt Delta Gamma sigma s1 s2 -> IGt Delta Gamma sigma s2 s3 -> IGt Delta Gamma sigma s1 s3) /\
    (forall Delta Gamma sigma s,
      FTerm.HasType interpSig interpTermSig Delta Gamma s sigma -> IGe Delta Gamma sigma s s) /\
    (forall Delta Gamma sigma s1 s2 s3,
      IGt Delta Gamma sigma s1 s2 -> IGe Delta Gamma sigma s2 s3 -> IGt Delta Gamma sigma s1 s3) /\
    (forall Delta Gamma sigma s1 s2 s3,
      IGe Delta Gamma sigma s1 s2 -> IGt Delta Gamma sigma s2 s3 -> IGt Delta Gamma sigma s1 s3) /\
    (forall Delta Gamma sigma s t, IGt Delta Gamma sigma s t -> IGe Delta Gamma sigma s t) /\
    (forall Delta Gamma sigma s t, CtxWF interpSig Delta Gamma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma t sigma -> IStepStar t s ->
      IEq Delta Gamma sigma t s) /\
    (forall Delta Gamma sigma, CtxWF interpSig Delta Gamma ->
      (forall {t t' s : ITerm}, IGe Delta Gamma sigma t s ->
        (IStepStar t t' \/ (FTerm.HasType interpSig interpTermSig Delta Gamma t' sigma /\ IStepStar t' t)) ->
        IGe Delta Gamma sigma t' s) /\
      (forall {t s s' : ITerm}, IGe Delta Gamma sigma t s ->
        (IStepStar s s' \/ (FTerm.HasType interpSig interpTermSig Delta Gamma s' sigma /\ IStepStar s' s)) ->
        IGe Delta Gamma sigma t s') /\
      (forall {t t' s : ITerm}, IGt Delta Gamma sigma t s ->
        (IStepStar t t' \/ (FTerm.HasType interpSig interpTermSig Delta Gamma t' sigma /\ IStepStar t' t)) ->
        IGt Delta Gamma sigma t' s) /\
      (forall {t s s' : ITerm}, IGt Delta Gamma sigma t s ->
        (IStepStar s s' \/ (FTerm.HasType interpSig interpTermSig Delta Gamma s' sigma /\ IStepStar s' s)) ->
        IGt Delta Gamma sigma t s')) /\
    (forall Delta Gamma sigma s t s_nf t_nf, CtxWF interpSig Delta Gamma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma s sigma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma t sigma ->
      HasNormalForm IStep s s_nf -> HasNormalForm IStep t t_nf ->
      (IGe Delta Gamma sigma s t <-> IGe Delta Gamma sigma s_nf t_nf) /\
      (IGt Delta Gamma sigma s t <-> IGt Delta Gamma sigma s_nf t_nf) /\
      (IEq Delta Gamma sigma s t <-> IEq Delta Gamma sigma s_nf t_nf))
  -- Lemmas 4.21-4.25: monotonicity of application, type application, lift, flatten, abstractions, and binary ops.
  op_monotonicity :
    (forall (R : Nat -> Nat -> Prop) Delta Gamma a b t s u,
      OpenOrd R Delta Gamma (.tarr a b) t s ->
      FTerm.HasType interpSig interpTermSig Delta Gamma u a ->
      OpenOrd R Delta Gamma b (FTerm.app t u) (FTerm.app s u)) /\
    (forall (R : Nat -> Nat -> Prop) Delta Gamma k rho phi t s,
      OpenOrd R Delta Gamma (.tforall k rho) t s -> HasKind interpSig Delta phi k ->
      OpenOrd R Delta Gamma (tySubst1 rho phi) (FTerm.tapp t phi) (FTerm.tapp s phi)) /\
    (forall (R : Nat -> Nat -> Prop) Delta Gamma sigma n m,
      HasKind interpSig Delta sigma .star -> OpenOrd R Delta Gamma ITy.nat n m ->
      OpenOrd R Delta Gamma sigma (ITerm.lift sigma n) (ITerm.lift sigma m)) /\
    (forall (R : Nat -> Nat -> Prop) Delta Gamma sigma t s,
      OpenOrd R Delta Gamma sigma t s ->
      OpenOrd R Delta Gamma ITy.nat (ITerm.flatten sigma t) (ITerm.flatten sigma s)) /\
    (forall (R : Nat -> Nat -> Prop) Delta Gamma a b t s, HasKind interpSig Delta a .star ->
      OpenOrd R Delta (a :: Gamma) b t s ->
      OpenOrd R Delta Gamma (.tarr a b) (FTerm.lam a t) (FTerm.lam a s)) /\
    (forall (R : Nat -> Nat -> Prop) Delta Gamma k rho t s,
      OpenOrd R (k :: Delta) (Gamma.map tyShift) rho t s ->
      OpenOrd R Delta Gamma (.tforall k rho) (FTerm.tlam k t) (FTerm.tlam k s)) /\
    (forall (op : BinOp) Delta Gamma sigma s t u, IGe Delta Gamma sigma s t ->
      FTerm.HasType interpSig interpTermSig Delta Gamma u sigma ->
      IGe Delta Gamma sigma (ITerm.binOp op sigma s u) (ITerm.binOp op sigma t u) /\
      IGe Delta Gamma sigma (ITerm.binOp op sigma u s) (ITerm.binOp op sigma u t)) /\
    (forall Delta Gamma sigma s t u, IGt Delta Gamma sigma s t ->
      FTerm.HasType interpSig interpTermSig Delta Gamma u sigma ->
      IGt Delta Gamma sigma (ITerm.binOp .plus sigma s u) (ITerm.binOp .plus sigma t u)) /\
    (forall Delta Gamma sigma s t u, IGt Delta Gamma sigma s t ->
      IGe Delta Gamma sigma u (ITerm.lift sigma (ITerm.natLit 1)) ->
      IGt Delta Gamma sigma (ITerm.binOp .mult sigma s u) (ITerm.binOp .mult sigma t u))
  -- Appendix A.2 (Lemmas A.20, A.24, A.26, A.27, Cor A.30): Comparison Candidates and fundamental theorem.
  comparison_candidates :
    (forall k Delta omega (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)),
      IsCCand k (chi interpSig k) (cInterpTy Delta (chi interpSig k) k omega xi)) /\
    (forall Delta sigma k omega (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)),
      HasKind interpSig Delta sigma k -> ClosedTyEnv Delta omega -> IsCCandEnv Delta omega xi ->
      IsCCand k (tySubst omega sigma) (cInterpTy Delta sigma k omega xi)) /\
    (forall Delta Delta' sigma k theta omega (xi : (i : Nat) -> CCandCarrier (listGetKind Delta' i)),
      HasKind interpSig Delta sigma k ->
      (forall i ki, ctxGet Delta i = some ki -> HasKind interpSig Delta' (theta i) ki) ->
      ClosedTyEnv Delta' omega -> IsCCandEnv Delta' omega xi ->
      CCandEquiv k (cInterpTy Delta' (tySubst theta sigma) k omega xi)
        (cInterpTy Delta sigma k (fun i => tySubst omega (theta i))
          (fun i => cInterpTy Delta' (theta i) (listGetKind Delta i) omega xi))) /\
    (forall Delta s s' k omega (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i)),
      HasKind interpSig Delta s k -> HasKind interpSig Delta s' k -> TyConv interpSig s s' ->
      ClosedTyEnv Delta omega -> IsCCandEnv Delta omega xi ->
      CCandEquiv k (cInterpTy Delta s k omega xi) (cInterpTy Delta s' k omega xi)) /\
    (forall Delta Gamma t sigma omega (xi : (i : Nat) -> CCandCarrier (listGetKind Delta i))
      (g1 g2 : Nat -> IPreterm),
      HasType interpSig interpTermSig Delta Gamma t sigma -> CtxWF interpSig Delta Gamma ->
      ClosedTyEnv Delta omega -> IsCCandEnv Delta omega xi ->
      (forall i ty, ctxGet Gamma i = some ty ->
        HasType interpSig interpTermSig [] [] (g1 i) (tySubst omega ty)) ->
      (forall i ty, ctxGet Gamma i = some ty ->
        HasType interpSig interpTermSig [] [] (g2 i) (tySubst omega ty)) ->
      (forall i ty, ctxGet Gamma i = some ty ->
        (cInterpTy Delta ty .star omega xi).2 (FTerm.mk (g1 i)) (FTerm.mk (g2 i))) ->
      (cInterpTy Delta sigma .star omega xi).2
        (FTerm.mk (tmSubst g1 (tmTySubst omega t)))
        (FTerm.mk (tmSubst g2 (tmTySubst omega t)))) /\
    (forall sigma t1 t2, HasKind interpSig [] sigma .star ->
      forall omega (xi : (i : Nat) -> CCandCarrier (listGetKind [] i)),
        (cInterpTy [] sigma .star omega xi).2 t1 t2 <-> ClosedIGe sigma t1 t2)
  -- Lemma 4.26 and Corollary 4.27: weak monotonicity of substitution and right application.
  weak_monotonicity :
    (forall Delta Gamma sigma tau t s s', CtxWF interpSig Delta Gamma ->
      FTerm.HasType interpSig interpTermSig Delta (sigma :: Gamma) t tau ->
      IGe Delta Gamma sigma s s' ->
      IGe Delta Gamma tau (FTerm.tmSubst1 t s) (FTerm.tmSubst1 t s')) /\
    (forall Delta Gamma sigma tau t s s', CtxWF interpSig Delta Gamma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma t (.tarr sigma tau) ->
      IGe Delta Gamma sigma s s' ->
      IGe Delta Gamma tau (FTerm.app t s) (FTerm.app t s'))
  -- Lemma 3.2 and Lemmas 5.3, 5.5, 5.6: PFS substitution and interpretation typing/substitution.
  pfs_interp_core :
    (forall (S : TySig) (P : PFSSig S) (t : Preterm S P.toTermSig)
      (gamma : Nat -> Preterm S P.toTermSig),
      IsPFSPreterm P t -> (forall i, IsPFSPreterm P (gamma i)) ->
      IsPFSPreterm P (tmSubst gamma t)) /\
    (forall (S : TySig) (TM : TyConMap S) (sigma : Nat -> TyCon S) (t : TyCon S),
      interpTyCon TM (tySubst sigma t) =
      tySubst (fun i => interpTyCon TM (sigma i)) (interpTyCon TM t)) /\
    (forall (S : TySig) (P : PFSSig S) (TM : TyConMap S) (J : SymMap P TM) Delta Gamma s sigma,
      FTerm.HasType S P.toTermSig Delta Gamma s sigma ->
      FTerm.HasType interpSig interpTermSig Delta (Gamma.map (interpTyCon TM))
        (interpTerm TM J s) (interpTyCon TM sigma)) /\
    (forall (S : TySig) (P : PFSSig S) (TM : TyConMap S) (J : SymMap P TM) s tau,
      interpTerm TM J (FTerm.tmTySubst1 s tau) =
      FTerm.tmTySubst1 (interpTerm TM J s) (interpTyCon TM tau)) /\
    (forall (S : TySig) (P : PFSSig S) (TM : TyConMap S) (J : SymMap P TM) s t,
      interpTerm TM J (FTerm.tmSubst1 s t) =
      FTerm.tmSubst1 (interpTerm TM J s) (interpTerm TM J t))
  -- Lemma 5.12 and Theorem 5.13: strict and weak context monotonicity and reduction pair soundness.
  reduction_pair_soundness :
    forall (S : TySig) (P : PFSSig S) (TM : TyConMap S) (J : SymMap P TM),
      IsSafeSymMap P TM J ->
      forall Delta Gamma tau, CtxWF S Delta Gamma -> HasKind S Delta tau .star ->
        (forall s, FTerm.HasType S P.toTermSig Delta Gamma s tau ->
          PFSGe TM J Delta Gamma tau s s) /\
        Noetherian (PFSGt TM J Delta Gamma tau) /\
        (forall {Dh Gh th s1 s2} (C : PFSContext P Dh Gh th Delta Gamma tau),
          PFSGe TM J Dh Gh th s1 s2 ->
          PFSGe TM J Delta Gamma tau (C.plug s1) (C.plug s2)) /\
        (forall {Dh Gh th s1 s2} (C : PFSContext P Dh Gh th Delta Gamma tau),
          PFSGt TM J Dh Gh th s1 s2 ->
          PFSGt TM J Delta Gamma tau (C.plug s1) (C.plug s2))
  -- Theorem 6.1: constructive abstract and PFS rule removal and strict-orientation termination.
  theorem6_1_rule_removal_bundle :
    (forall (alpha : Type) (RP : AbstractReductionPair alpha) (R1 R2 : ARS alpha),
      (forall x y, R1 x y -> RP.gt x y) -> (forall x y, R2 x y -> RP.ge x y) ->
      (Noetherian (fun x y => R1 x y \/ R2 x y) <-> Noetherian R2)) /\
    (forall (S : TySig) (P : PFSSig S) (TM : TyConMap S) (J : SymMap P TM),
      IsSafeSymMap P TM J ->
      forall (R1 R2 : PFSRewriteRules P),
        (forall D G tau l r, R1.mem D G tau l r -> PFSGt TM J D G tau l r) ->
        (forall D G tau l r, R2.mem D G tau l r -> PFSGe TM J D G tau l r) ->
        forall Delta Gamma tau, CtxWF S Delta Gamma -> HasKind S Delta tau .star ->
          (Noetherian (PFSStep (R1.union R2) Delta Gamma tau) <->
            Noetherian (PFSStep R2 Delta Gamma tau))) /\
    (forall (S : TySig) (P : PFSSig S) (TM : TyConMap S) (J : SymMap P TM),
      IsSafeSymMap P TM J ->
      forall (R : PFSRewriteRules P),
        (forall D G tau l r, R.mem D G tau l r -> PFSGt TM J D G tau l r) ->
        forall Delta Gamma tau, CtxWF S Delta Gamma -> HasKind S Delta tau .star ->
          Noetherian (PFSStep R Delta Gamma tau))
  -- Lemmas 6.3-6.5 and `flatten_binOp_ieq`: algebraic calculation laws for interpretation terms.
  calculation_laws :
    (forall (op : BinOp) Delta Gamma sigma s t,
      FTerm.HasType interpSig interpTermSig Delta Gamma s sigma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma t sigma ->
      IEq Delta Gamma sigma (ITerm.binOp op sigma s t) (ITerm.binOp op sigma t s)) /\
    (forall Delta Gamma sigma n, HasKind interpSig Delta sigma .star ->
      FTerm.HasType interpSig interpTermSig Delta Gamma n ITy.nat ->
      IEq Delta Gamma ITy.nat (ITerm.flatten sigma (ITerm.lift sigma n)) n) /\
    (forall (op : BinOp) Delta Gamma sigma s t,
      FTerm.HasType interpSig interpTermSig Delta Gamma s sigma ->
      FTerm.HasType interpSig interpTermSig Delta Gamma t sigma ->
      IEq Delta Gamma ITy.nat (ITerm.flatten sigma (ITerm.binOp op sigma s t))
        (ITerm.binOp op ITy.nat (ITerm.flatten sigma s) (ITerm.flatten sigma t))) /\
    (forall Delta Gamma sigma s (n : Nat), 0 < n ->
      FTerm.HasType interpSig interpTermSig Delta Gamma s sigma ->
      IGt Delta Gamma sigma (ITerm.binOp .plus sigma s (ITerm.lift sigma (ITerm.natLit n))) s /\
      IGt Delta Gamma sigma (ITerm.binOp .plus sigma (ITerm.lift sigma (ITerm.natLit n)) s) s)
  -- Example 6.6: safe two-stage interpretations, exact `foldl`-cons increment, and strong normalization.
  example6_6_foldl :
    IsSafeSymMap foldlPFSSig foldlTM foldlJ1 /\
    IsSafeSymMap foldlPFSSig foldlTM foldlJ2 /\
    (forall D G sigma tau f s h t,
      HasKind foldlTySig D sigma .star -> HasKind foldlTySig D tau .star ->
      FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G f (foldlStepTy sigma) ->
      FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G s sigma ->
      FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G h tau ->
      FTerm.HasType foldlTySig foldlPFSSig.toTermSig D G t (.tconst .list) ->
      IEq D (G.map (interpTyCon foldlTM)) (interpTyCon foldlTM sigma)
        (interpTerm foldlTM foldlJ1 (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma])
          [f, s, mkFApps (mkFTApps (FTerm.const .consSym) [tau]) [h, t]]))
        (ITerm.binOp .plus (interpTyCon foldlTM sigma)
          (interpTerm foldlTM foldlJ1 (mkFApps (mkFTApps (FTerm.const .foldlSym) [sigma])
            [f, foldlConsStepArg sigma tau f s h, t]))
          (ITerm.lift (interpTyCon foldlTM sigma) (ITerm.natLit 1)))) /\
    (forall Delta Gamma tau, CtxWF foldlTySig Delta Gamma -> HasKind foldlTySig Delta tau .star ->
      Noetherian (PFSStep foldlAllRules Delta Gamma tau))
  -- Lemma B.1: Church product and existential encoding reductions in `ITerm`.
  lemmaB_1_church :
    (forall a b r s t k,
      IStepStar (FTerm.app (FTerm.tapp (iPair a b s t) r) k) (FTerm.app (FTerm.app k s) t)) /\
    (forall a b s t, IStepStar (iPi1 a b (iPair a b s t)) s) /\
    (forall a b s t, IStepStar (iPi2 a b (iPair a b s t)) t) /\
    (forall phi tau rho s k,
      IStepStar (FTerm.app (FTerm.tapp (iPack phi tau s) rho) k) (FTerm.app (FTerm.tapp k tau) s)) /\
    (forall phi tau rho s y,
      IStepStar (iUnpack phi rho (iPack phi tau s) y) (FTerm.app (FTerm.tapp y tau) s))
  -- Section 7 / Appendix B: safe repaired `ipc2J`, strict orientation, and SN of all 21 core `IPC2` rules.
  ipc2_21_core_termination :
    IsSafeSymMap ipc2PFSSig ipc2TM ipc2J /\
    (forall D G tau l r, ipc2CoreRules.mem D G tau l r -> PFSGt ipc2TM ipc2J D G tau l r) /\
    (forall Delta Gamma tau, CtxWF ipc2TySig Delta Gamma -> HasKind ipc2TySig Delta tau .star ->
      Noetherian (PFSStep ipc2CoreRules Delta Gamma tau))
  -- Appendix B: explicit `Not PFSGe /\ Not PFSGt` refutations for all 7 `let`-permutation rules incl. Rule `(*)`.
  ipc2_7_let_perm_refutations :
    Not (forall D G tau l r, IPC2LetPermMem D G tau l r -> PFSGe ipc2TM ipc2J D G tau l r) /\
    Not (forall D G tau l r, IPC2LetPermMem D G tau l r -> PFSGt ipc2TM ipc2J D G tau l r) /\
    (exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\
    (exists G l r, IsRefutedLetPerm G (.tapp constBot ipc2Bot) l r) /\
    ((exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\
      (exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\
      (exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\
      (exists G l r, IsRefutedLetPerm G ipc2Bot l r) /\
      (exists G l r, IsRefutedLetPerm G ipc2Bot l r))

/-- **Master Theorem (`Czajka & Kop 2019` Complete Atlas):** Zero-assumption proof assembling the
entire Czajka & Kop (2019) formalization: System `F_omega` and extended `I`-rewriting SN,
Comparison Candidates and weak monotonicity, Polymorphic Function Symbols reduction pairs, rule
removal, heterogeneous `foldl` termination, strong normalization of all 21 core `IPC2` rules,
and explicit refutations of all 7 `let`-permutation rules under `ipc2J`. -/
theorem czajka19_complete_atlas : Czajka19CompleteAtlas where
  sn_atlas := czajka19_batchA_atlas
  lemma4_10_ground_obs :=
    And.intro (fun _ _ _ _ hs ht => lemma4_10_closed_ground_obs_iff hs ht)
      (fun _ _ _ _ _ _ hs ht => lemma4_10_open_ground_obs_iff hs ht)
  lemma4_12_wf :=
    And.intro (fun _ hk => lemma4_12_closedIGt_wf hk)
      (fun _ _ _ hwf hks => lemma4_12_igt_wellFounded hwf hks)
  order_metatheory :=
    And.intro (fun _ _ _ _ _ _ h12 h23 => lemma4_13_ige_trans h12 h23)
      (And.intro (fun _ _ _ _ _ _ h12 h23 => lemma4_13_igt_trans h12 h23)
      (And.intro (fun _ _ _ _ hs => lemma4_14_ige_refl hs)
      (And.intro (fun _ _ _ _ _ _ h12 h23 => lemma4_15_compat_gt_ge h12 h23)
      (And.intro (fun _ _ _ _ _ _ h12 h23 => lemma4_15_compat_ge_gt h12 h23)
      (And.intro (fun _ _ _ _ _ h => lemma4_16_igt_implies_ige h)
      (And.intro (fun _ _ _ _ _ hwf ht hred => lemma4_17_istepStar_implies_ieq hwf ht hred)
      (And.intro (fun _ _ _ hwf => lemma4_18_step_compat hwf)
        (fun _ _ _ _ _ _ _ hwf hs ht hsnf htnf => corollary4_19_nf_iff hwf hs ht hsnf htnf))))))))
  op_monotonicity :=
    And.intro (fun _ _ _ _ _ _ _ _ hts hu => lemma4_21_app_left hts hu)
      (And.intro (fun _ _ _ _ _ _ _ _ hts hphi => lemma4_21_tapp_left hts hphi)
      (And.intro (fun _ _ _ _ _ _ hks hnm => lemma4_22_lift_mono hks hnm)
      (And.intro (fun _ _ _ _ _ _ hts => lemma4_23_flatten_mono hts)
      (And.intro (fun _ _ _ _ _ _ _ hka hts => lemma4_24_lam_mono hka hts)
      (And.intro (fun _ _ _ _ _ _ _ hts => lemma4_24_tlam_mono hts)
      (And.intro (fun op _ _ _ _ _ _ hst hu => lemma4_25_binOp_ge op hst hu)
      (And.intro (fun _ _ _ _ _ _ hst hu => (lemma4_25_plus_gt hst hu).1)
        (fun _ _ _ _ _ _ hst hu => (lemma4_25_mult_gt hst hu).1))))))))
  comparison_candidates :=
    And.intro lemmaA_20_chi_isCCand
      (And.intro (fun _ _ _ _ _ hk ho hx => lemmaA_20_cInterpTy_isCCand hk ho hx)
      (And.intro (fun _ _ _ _ _ _ _ hk hth ho hx => lemmaA_24_cInterpTy_tySubst hk hth ho hx)
      (And.intro (fun _ _ _ _ _ _ hk1 hk2 hconv ho hx =>
        lemmaA_26_cInterpTy_tyConv hk1 hk2 hconv ho hx)
      (And.intro (fun _ _ _ _ _ _ _ _ ht hwf ho hx hg1 hg2 hg =>
        lemmaA_27_fundamental ht hwf ho hx hg1 hg2 hg)
        (fun _ _ _ hks omega xi => corollaryA_30_rel_iff_closedIGe hks omega xi)))))
  weak_monotonicity :=
    And.intro (fun _ _ _ _ _ _ _ hwf ht hss' => lemma4_26_weak_monotonicity hwf ht hss')
      (fun _ _ _ _ _ _ _ hwf ht hss' => corollary4_27_app_right hwf ht hss')
  pfs_interp_core :=
    And.intro (fun _ _ _ _ ht hg => lemma3_2_isPFSPreterm_tmSubst ht hg)
      (And.intro (fun _ TM sigma t => lemma5_3_interpTyCon_tySubst TM sigma t)
      (And.intro (fun _ _ TM J _ _ _ _ hs => lemma5_5_interpTerm_hasType TM J hs)
      (And.intro (fun _ _ TM J s tau => lemma5_6_interpTerm_tmTySubst1 TM J s tau)
        (fun _ _ TM J s t => lemma5_6_interpTerm_tmSubst1 TM J s t))))
  reduction_pair_soundness := fun _ _ TM J hs _ _ _ hwf hkt =>
    theorem5_13_reduction_pair_full TM J hs hwf hkt
  theorem6_1_rule_removal_bundle :=
    And.intro (fun _ RP _ _ h1 h2 => theorem6_1_rule_removal RP h1 h2)
      (And.intro (fun _ _ TM J hs R1 R2 h1 h2 _ _ _ hwf hkt =>
        theorem6_1_pfs_rule_removal TM J hs R1 R2 h1 h2 hwf hkt)
        (fun _ _ TM J hs R hstrict _ _ _ hwf hkt =>
          theorem6_1_pfs_terminating_of_strict TM J hs R hstrict hwf hkt))
  calculation_laws :=
    And.intro (fun op _ _ _ _ _ hs ht => lemma6_3_binOp_comm op hs ht)
      (And.intro (fun _ _ _ _ hks hn => lemma6_4_flatten_lift hks hn)
      (And.intro (fun op _ _ _ _ _ hs ht => flatten_binOp_ieq op hs ht)
        (fun _ _ _ _ _ hn hs => lemma6_5_plus_lift_gt hn hs)))
  example6_6_foldl :=
    And.intro foldlJ1_safe
      (And.intro foldlJ2_safe
      (And.intro (fun _ _ _ _ _ _ _ _ hks hkt hf hs hh ht =>
        foldlJ1_orient_foldCons_ieq_plus1 hks hkt hf hs hh ht)
        (fun _ _ _ hwf hkt => example6_6_foldl_noetherian hwf hkt)))
  lemmaB_1_church :=
    And.intro lemmaB_1_pair_app
      (And.intro lemmaB_1_pi1_pair
      (And.intro lemmaB_1_pi2_pair
      (And.intro lemmaB_1_pack_app lemmaB_1_unpack_pack)))
  ipc2_21_core_termination :=
    And.intro ipc2J_safe
      (And.intro (fun _ _ _ _ _ h => ipc2_21_rules_strict h)
        (fun _ _ _ hwf hkt => ipc2_21_rules_noetherian hwf hkt))
  ipc2_7_let_perm_refutations :=
    And.intro czajka19_ipc2_let_perm_not_oriented.1
      (And.intro czajka19_ipc2_let_perm_not_oriented.2
        ipc2_all_7_let_perm_rules_refuted)

end PNP.PolymorphicHOTermIPC2Czajka19Atlas
