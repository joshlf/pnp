/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClementePSW15AHORSCore

/-!
# Alternating Higher-Order Recursion Schemes Equivalence (Clemente et al. 2015, App. E Step 3)

Self-contained pure Lean 4 proof of the Appendix E Step 3 bisimulation between flat positive-order
location-free AOTPS and order-`n` alternating higher-order recursion schemes (`step3_locFree_to_ahors`)
together with the combined Steps 1-3 equivalence (`thm16_aotps_to_ahors_equiv`) from:
- Lorenzo Clemente, Pawel Parys, Sylvain Salvati, and Igor Walukiewicz,
  *"Ordered Tree-Pushdown Systems"*, *FSTTCS 2015* (`doi:10.4230/LIPIcs.FSTTCS.2015.163`,
  full version `arXiv:1510.03278v1`), Appendix E Step 3.

## Contents

1. **Compiled AHORS Rule Inversion and Depth-Indexed `Pre*` (`aotpsHORSRules_mem_inv`, `HORSDepthPreStar`):**
   - Root validity `ext_isValid_of_gtree`, unique nonterminal rule inversion for `aotpsHORSRules`,
     atom-head step inversions for `.nonTerm`/`.disj`/`.conj`, and depth-indexed backward
     reachability `HORSDepthPreStar` eliminating non-constructive choice over branching lists.
2. **Concrete Substitutions and Soundness (`basePhi`, `waitPhi`, `ruleSubst_sound_*`):**
   - Parameter valuation alignment via `tupleParams_listRel_indexed` and `tupleParams_listRel_yVars`,
     and sound ground substitutions reconstructing matching shallow/deep AOTPS rewrites.
3. **Steps 1-3 Bisimulation and Master Theorem (`step3_locFree_to_ahors`, `thm16_aotps_to_ahors_equiv`):**
   - Forward 3-step/5-step simulation, backward depth-indexed simulation, and end-to-end `Pre*`
     equivalence composing `thm16_flattening`, `step2_elimDeepVar_and_locFree`, and `step3_locFree_to_ahors`.
-/

set_option autoImplicit false

namespace PNP.ClementePSW15

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Baudru21

/-! ## Section 1: Compiled AHORS Rule Inversion and Depth-Indexed Reachability -/

/-- Helper: every root symbol and children of a ground `GTree` form a valid `ExtLetter`. -/
private theorem ext_isValid_of_gtree {Sigma : Type} (lf : LocFreeAOTPS Sigma)
    (hpos : LocFreeOrderPositive lf) {t : GTree lf.sym} {a : Sigma}
    {ts : List (Term Sigma OVar)} (ht : t.term = .app a ts) :
    ExtLetter.IsValid lf { sym := a, childOrds := ts.map (termOrder lf.sym) } := by
  have hwa := t.wellArity; have hg := t.ground; rw [ht] at hwa hg
  cases hwa with
  | app hlen _ =>
      refine And.intro (by rw [list_map_length]; exact hlen) (fun o ho => ?_)
      match List.mem_map.mp ho with
      | Exists.intro u (And.intro hu huEq) =>
          subst huEq
          have hgu : u.Ground := by
            unfold Term.Ground at hg; rw [Term.varList_app, List.flatMap_eq_nil_iff] at hg
            exact hg u hu
          cases huC : u with
          | var _ => unfold Term.Ground at hgu; rw [huC] at hgu; simp at hgu
          | app c _ => exact And.intro (hpos.2.1 c) (lf.sym_order_le c)

/-- Helper: ground well-arity subtree `.app` yields valid `ExtLetter`. -/
private theorem ext_isValid_of_subterm {Sigma : Type} (lf : LocFreeAOTPS Sigma)
    (hpos : LocFreeOrderPositive lf) {b : Sigma} {ts : List (Term Sigma OVar)}
    (hw : (Term.app b ts).WellArity lf.sym.rank) (hg : (Term.app b ts).Ground) :
    ExtLetter.IsValid lf { sym := b, childOrds := ts.map (termOrder lf.sym) } := by
  cases hw with
  | app hlen _ =>
      refine And.intro (by rw [list_map_length]; exact hlen) (fun o ho => ?_)
      match List.mem_map.mp ho with
      | Exists.intro u (And.intro hu huEq) =>
          subst huEq; unfold Term.Ground at hg
          rw [Term.varList_app, List.flatMap_eq_nil_iff] at hg
          cases huC : u with
          | var _ => have hgu := hg u hu; unfold Term.Ground at hgu; rw [huC] at hgu; simp at hgu
          | app c _ => exact And.intro (hpos.2.1 c) (lf.sym_order_le c)

/-- Helper: membership of `baseHORSRule lf ext` in `aotpsHORSRules lf`. -/
private theorem baseHORSRule_mem {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) {ext : ExtLetter Sigma} (hext : Membership.mem (allExtLetters lf) ext) :
    Membership.mem (aotpsHORSRules lf) (baseHORSRule lf ext) :=
  List.mem_append_left _ (List.mem_map.mpr (Exists.intro ext (And.intro hext rfl)))

/-- Helper: membership of `waitHORSRule lf ext par` in `aotpsHORSRules lf`. -/
private theorem waitHORSRule_mem {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) {ext : ExtLetter Sigma} (hext : Membership.mem (allExtLetters lf) ext)
    {par : SigmaBar Sigma} (hpar : Membership.mem (sigmaBar lf (lf.sym.ord ext.sym)) par) :
    Membership.mem (aotpsHORSRules lf) (waitHORSRule lf ext par) :=
  List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro ext
    (And.intro hext (List.mem_map.mpr (Exists.intro par (And.intro hpar rfl))))))

/-- Helper: unique rule inversion for `aotpsHORSRules lf`. -/
private theorem aotpsHORSRules_mem_inv {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) {rl : HORSRule Sigma} (hrl : Membership.mem (aotpsHORSRules lf) rl) :
    (forall ext, rl.nt = .base ext -> rl = baseHORSRule lf ext) /\
    (forall ext par, rl.nt = .wait ext par -> rl = waitHORSRule lf ext par) := by
  dsimp only [aotpsHORSRules] at hrl
  cases List.mem_append.mp hrl with
  | inl hB =>
      match List.mem_map.mp hB with
      | Exists.intro e (And.intro _ heq) =>
          subst heq
          refine And.intro (fun ext h => ?_) (fun _ _ h => by cases h)
          have he : e = ext := by cases h; rfl
          subst he; rfl
  | inr hW =>
      match List.mem_flatMap.mp hW with
      | Exists.intro e (And.intro _ hm) =>
          match List.mem_map.mp hm with
          | Exists.intro p (And.intro _ heq) =>
              subst heq
              refine And.intro (fun _ h => by cases h) (fun ext par h => ?_)
              have hep : e = ext /\ p = par := by cases h; exact And.intro rfl rfl
              rw [hep.1, hep.2]

/-- Helper: invert `HORSStep` at an applied nonterminal head `appL (.nonTerm nt) args`. -/
private theorem horsStep_nonTerm_inv {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    {nt : HORSNonTerm Sigma} {args : List (AppTerm Sigma)} {Next : List (HORSConfig Sigma)}
    (hstep : HORSStep G ((), appL (.nonTerm nt) args) Next) :
    Exists (fun rl : HORSRule Sigma =>
      Membership.mem G.rules rl /\ rl.nt = nt /\ args.length = rl.params.length /\
      Next = [((), substApp (bindParams (rl.params.map Prod.fst) args) rl.rhs)]) := by
  cases hstep with
  | inl h =>
      match h with
      | Exists.intro rl (Exists.intro args' (And.intro hrl (And.intro heq (And.intro hlen hnext)))) =>
          have ha := appL_atom_inj rfl rfl heq
          have hnt : rl.nt = nt := by cases ha.1; rfl
          rw [<- ha.2] at hlen hnext
          exact Exists.intro rl (And.intro hrl (And.intro hnt (And.intro hlen hnext)))
  | inr h =>
      cases h with
      | inl hD =>
          match hD with
          | Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro heq _))) =>
              cases (appL_atom_inj rfl rfl heq).1
      | inr hC =>
          match hC with
          | Exists.intro _ (Exists.intro _ (And.intro heq _)) =>
              cases (appL_atom_inj rfl rfl heq).1

/-- Helper: invert `HORSStep` at an applied disjunction `appL (.const (.disj i)) args`. -/
private theorem horsStep_disj_inv {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    {i : Nat} {args : List (AppTerm Sigma)} {Next : List (HORSConfig Sigma)}
    (hstep : HORSStep G ((), appL (.const (.disj i)) args) Next) :
    Exists (fun tgt : AppTerm Sigma => Membership.mem args tgt /\ Next = [((), tgt)]) := by
  cases hstep with
  | inl h =>
      match h with
      | Exists.intro _ (Exists.intro _ (And.intro _ (And.intro heq _))) =>
          cases (appL_atom_inj rfl rfl heq).1
  | inr h =>
      cases h with
      | inl hD =>
          match hD with
          | Exists.intro _ (Exists.intro _ (Exists.intro tgt
              (And.intro heq (And.intro _ (And.intro hmem hnext))))) =>
              rw [<- (appL_atom_inj rfl rfl heq).2] at hmem
              exact Exists.intro tgt (And.intro hmem hnext)
      | inr hC =>
          match hC with
          | Exists.intro _ (Exists.intro _ (And.intro heq _)) =>
              cases (appL_atom_inj rfl rfl heq).1

/-- Helper: invert `HORSStep` at an applied conjunction `appL (.const (.conj i)) args`. -/
private theorem horsStep_conj_inv {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    {i : Nat} {args : List (AppTerm Sigma)} {Next : List (HORSConfig Sigma)}
    (hstep : HORSStep G ((), appL (.const (.conj i)) args) Next) :
    Next = args.map (fun m => ((), m)) := by
  cases hstep with
  | inl h =>
      match h with
      | Exists.intro _ (Exists.intro _ (And.intro _ (And.intro heq _))) =>
          cases (appL_atom_inj rfl rfl heq).1
  | inr h =>
      cases h with
      | inl hD =>
          match hD with
          | Exists.intro _ (Exists.intro _ (Exists.intro _ (And.intro heq _))) =>
              cases (appL_atom_inj rfl rfl heq).1
      | inr hC =>
          match hC with
          | Exists.intro _ (Exists.intro _ (And.intro heq (And.intro _ hnext))) =>
              rw [<- (appL_atom_inj rfl rfl heq).2] at hnext; exact hnext

/-- Helper: construct a `HORSStep` for a substituted disjunction choosing member `m`. -/
private theorem horsStep_disj_subst {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    (ms : List (AppTerm Sigma)) (k : Nat) (hk : ms.length = k)
    (phi : HORSVar Sigma -> AppTerm Sigma) {m : AppTerm Sigma} (hm : Membership.mem ms m) :
    HORSStep G ((), substApp phi (appL (.const (.disj k)) ms)) [((), substApp phi m)] := by
  rw [substApp_appL, substApp, <- hk, <- list_map_length (substApp phi)]
  exact Or.inr (Or.inl (Exists.intro _ (Exists.intro _ (Exists.intro (substApp phi m)
    (And.intro rfl (And.intro rfl (And.intro (List.mem_map.mpr
      (Exists.intro m (And.intro hm rfl))) rfl)))))))

/-- Helper: construct a `HORSStep` for a conjunction with exact arity. -/
private theorem horsStep_conj_of_eq {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    (k : Nat) (args : List (AppTerm Sigma)) (hlen : args.length = k) :
    HORSStep G ((), appL (.const (.conj k)) args) (args.map (fun m => ((), m))) :=
  Or.inr (Or.inr (Exists.intro k (Exists.intro args (And.intro rfl (And.intro hlen rfl)))))

/-- Depth-indexed inductive `Pre*` closure for constructive backward simulation. -/
private inductive HORSDepthPreStar {Sigma : Type} [DecidableEq Sigma] (G : AHORS Sigma)
    (target : HORSConfig Sigma -> Prop) : Nat -> HORSConfig Sigma -> Prop where
  | base {d : Nat} {c : HORSConfig Sigma} : target c -> HORSDepthPreStar G target d c
  | step {d : Nat} {c : HORSConfig Sigma} {Next : List (HORSConfig Sigma)} :
      HORSStep G c Next ->
      (forall u, Membership.mem Next u -> HORSDepthPreStar G target d u) ->
      HORSDepthPreStar G target (d + 1) c

/-- Helper: depth monotonicity for `HORSDepthPreStar`. -/
private theorem horsDepth_mono {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    {target : HORSConfig Sigma -> Prop} :
    forall {d1 d2 : Nat} {c : HORSConfig Sigma},
      d1 <= d2 -> HORSDepthPreStar G target d1 c -> HORSDepthPreStar G target d2 c
  | _, _, _, _, .base ht => .base ht
  | _ + 1, 0, _, hle, .step _ _ => False.elim (Nat.not_succ_le_zero _ hle)
  | _ + 1, _ + 1, _, hle, .step hs hnext =>
      .step hs (fun u hu => horsDepth_mono (Nat.le_of_succ_le_succ hle) (hnext u hu))

/-- Helper: equivalence between `HORSIndPreStar` and `Exists d, HORSDepthPreStar`. -/
private theorem horsIndPreStar_iff_depth {Sigma : Type} [DecidableEq Sigma] {G : AHORS Sigma}
    {target : HORSConfig Sigma -> Prop} {c : HORSConfig Sigma} :
    HORSIndPreStar G target c <-> Exists (fun d : Nat => HORSDepthPreStar G target d c) := by
  constructor
  . intro hind; induction hind with
    | base ht => exact Exists.intro 0 (.base ht)
    | step hs _ ih =>
        have hlist : forall V : List (HORSConfig Sigma),
            (forall u, Membership.mem V u -> Exists (fun d => HORSDepthPreStar G target d u)) ->
            Exists (fun D => forall u, Membership.mem V u -> HORSDepthPreStar G target D u) := by
          intro V hV; induction V with
          | nil => exact Exists.intro 0 (fun _ h => False.elim (List.not_mem_nil h))
          | cons v vs ihv =>
              match hV v (List.mem_cons_self ..),
                  ihv (fun u hu => hV u (List.mem_cons_of_mem v hu)) with
              | Exists.intro d1 h1, Exists.intro d2 h2 =>
                  refine Exists.intro (Nat.max d1 d2) (fun u hu => ?_)
                  cases List.mem_cons.mp hu with
                  | inl heq => subst heq; exact horsDepth_mono (Nat.le_max_left d1 d2) h1
                  | inr htl => exact horsDepth_mono (Nat.le_max_right d1 d2) (h2 u htl)
        match hlist _ ih with
        | Exists.intro D hD => exact Exists.intro (D + 1) (.step hs hD)
  . intro hex; match hex with
    | Exists.intro d hd =>
        have hgen : forall d c, HORSDepthPreStar G target d c -> HORSIndPreStar G target c := by
          intro d; induction d with
          | zero => intro c h; cases h with | base ht => exact .base ht
          | succ d ih =>
              intro c h; cases h with
              | base ht => exact .base ht
              | step hs hnext => exact .step hs (fun u hu => ih u (hnext u hu))
        exact hgen d c hd

/-- Helper: `targetG` membership contradicts any non-`.base` head atom. -/
private theorem horsTarget_ne_head {Sigma : Type} [FinAlpha Sigma] {lf : LocFreeAOTPS Sigma}
    {target : GTree lf.sym -> Prop} {head : AppTerm Sigma} (ha : head.isAtom = true)
    (hne : forall ext, head = .nonTerm (.base ext) -> False) {args : List (AppTerm Sigma)}
    (ht : Exists (fun g : GTree lf.sym =>
      ((), appL head args) = ((), encHORS lf g) /\ target g)) : False := by
  match ht with
  | Exists.intro g (And.intro hcg _) =>
      have hgG := g.ground
      cases hgC : g.term with
      | var _ => unfold Term.Ground at hgG; rw [hgC] at hgG; simp at hgG
      | app ag pgs =>
          have hcEq := congrArg Prod.snd hcg
          dsimp only [encHORS] at hcEq; rw [hgC, encRawBasic_app] at hcEq
          exact hne _ (appL_atom_inj ha rfl hcEq).1

/-! ## Section 2: Concrete Valuations and Rule Substitution Soundness -/

/-- Helper: shallow parameter substitution valuation over child subtrees `ts`. -/
private def basePhi {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (ts : List (Term Sigma OVar)) (v : HORSVar Sigma) : AppTerm Sigma :=
  if v.isY = false then
    match ts[v.argIdx]? with
    | some u => match v.comp with | .basic => encRawBasic lf u | .wait sb => encRawWait lf u sb
    | none => .const (.disj 0)
  else .const (.disj 0)

/-- Helper: deep-lookahead parameter substitution valuation over `(ts, ps)`. -/
private def waitPhi {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (ts ps : List (Term Sigma OVar)) (v : HORSVar Sigma) : AppTerm Sigma :=
  if v.isY then basePhi lf ps { isY := false, argIdx := v.argIdx, comp := v.comp }
  else basePhi lf ts v

/-- Helper: ground substitution matching a flat shallow/deep LHS against `(ts, ps)`. -/
private def ruleSubst {Sigma : Type} (lhs : RuleLHS Sigma) (ts ps : List (Term Sigma OVar))
    (x : OVar) : Term Sigma OVar :=
  match ruleVarEnv lhs x with
  | some (false, idx) => match ts[idx]? with | some u => u | none => .var x
  | some (true, idx) => match ps[idx]? with | some u => u | none => .var x
  | none => .var x

/-- Helper: `ListRel` concatenation. -/
private theorem listRel_append {alpha beta : Type} {R : alpha -> beta -> Prop} :
    forall {xs1 : List alpha} {ys1 : List beta} {xs2 : List alpha} {ys2 : List beta},
      ListRel R xs1 ys1 -> ListRel R xs2 ys2 -> ListRel R (xs1 ++ xs2) (ys1 ++ ys2)
  | [], [], _, _, .nil, h2 => h2
  | _ :: _, _ :: _, _, _, .cons h1 hr1, h2 => .cons h1 (listRel_append hr1 h2)

/-- Helper: single-slot `ListRel` between `tupleParams` names and `encRawTuple`. -/
private theorem tupleParams_listRel_single {Sigma : Type} [FinAlpha Sigma]
    (lf : LocFreeAOTPS Sigma) (isY : Bool) (idx : Nat) (phi : HORSVar Sigma -> AppTerm Sigma)
    (u : Term Sigma OVar)
    (hb : phi { isY := isY, argIdx := idx, comp := .basic } = encRawBasic lf u)
    (hw : forall sb, phi { isY := isY, argIdx := idx, comp := .wait sb } = encRawWait lf u sb) :
    ListRel (fun v a => a = phi v)
      ((tupleParams lf isY idx (termOrder lf.sym u)).map Prod.fst) (encRawTuple lf u) := by
  rw [tupleParams, List.map_cons, List.map_map, encRawTuple]
  refine ListRel.cons hb.symm ?_
  have hgen : forall sbs : List (SigmaBar Sigma),
      ListRel (fun v a => a = phi v)
        (sbs.map (fun sb => { isY := isY, argIdx := idx, comp := .wait sb }))
        (sbs.map (fun sb => encRawWait lf u sb)) := by
    intro sbs; induction sbs with
    | nil => exact .nil
    | cons s ss ih => exact .cons (hw s).symm ih
  exact hgen _

/-- Helper: indexed `ListRel` between flattened `tupleParams` and `encRawTupleList lf ts`. -/
private theorem tupleParams_listRel_indexed {Sigma : Type} [FinAlpha Sigma]
    (lf : LocFreeAOTPS Sigma) (isY : Bool) (phi : HORSVar Sigma -> AppTerm Sigma) :
    forall (off : Nat) (ts : List (Term Sigma OVar)),
      (forall i (hi : i < ts.length),
        phi { isY := isY, argIdx := i + off, comp := .basic } = encRawBasic lf (ts[i]'hi) /\
        forall sb, phi { isY := isY, argIdx := i + off, comp := .wait sb } =
          encRawWait lf (ts[i]'hi) sb) ->
      ListRel (fun v a => a = phi v)
        (((listWithIdx off (ts.map (termOrder lf.sym))).flatMap
          (fun q => tupleParams lf isY q.1 q.2)).map Prod.fst)
        (encRawTupleList lf ts)
  | _, [], _ => by
      rw [List.map_nil, listWithIdx, List.flatMap_nil, List.map_nil, encRawTupleList.eq_def]
      exact .nil
  | off, u :: us, hphi => by
      have h0 := hphi 0 (Nat.zero_lt_succ _)
      rw [Nat.zero_add] at h0
      rw [List.map_cons, listWithIdx, List.flatMap_cons, List.map_append, encRawTupleList_cons]
      refine listRel_append (tupleParams_listRel_single lf isY off phi u h0.1 h0.2)
        (tupleParams_listRel_indexed lf isY phi (off + 1) us (fun i hi => by
          have hs := hphi (i + 1) (Nat.succ_lt_succ hi)
          rw [Nat.add_assoc, Nat.add_comm 1 off] at hs; exact hs))

/-- Helper: `ListRel` between `yParams` and substituted `gtVars`. -/
private theorem tupleParams_listRel_yVars {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (ts ps : List (Term Sigma OVar)) :
    forall prs : List (Prod Nat Nat),
      ListRel (fun v a => a = waitPhi lf ts ps v)
        ((prs.flatMap (fun q => tupleParams lf true q.1 q.2)).map Prod.fst)
        ((prs.flatMap (fun q =>
          (tupleParams lf false q.1 q.2).map (fun p => AppTerm.var p.1))).map
          (substApp (basePhi lf ps)))
  | [] => .nil
  | q :: prs => by
      rw [List.flatMap_cons, List.map_append, List.flatMap_cons, List.map_append, List.map_map]
      refine listRel_append ?_ (tupleParams_listRel_yVars lf ts ps prs)
      rw [tupleParams, tupleParams, List.map_cons, List.map_cons, List.map_map, List.map_map]
      refine ListRel.cons rfl ?_
      have hgen : forall sbs : List (SigmaBar Sigma),
          ListRel (fun v a => a = waitPhi lf ts ps v)
            (sbs.map (fun sb => { isY := true, argIdx := q.1, comp := .wait sb }))
            (sbs.map (fun sb => substApp (basePhi lf ps)
              (.var { isY := false, argIdx := q.1, comp := .wait sb }))) := by
        intro sbs; induction sbs with
        | nil => exact .nil
        | cons s ss ih => exact .cons rfl ih
      exact hgen _

/-- Helper: `basePhi` values match `ts[i]`. -/
private theorem basePhi_at {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (ts : List (Term Sigma OVar)) (i : Nat) (hi : i < ts.length) :
    basePhi lf ts { isY := false, argIdx := i, comp := .basic } = encRawBasic lf (ts[i]'hi) /\
    forall sb, basePhi lf ts { isY := false, argIdx := i, comp := .wait sb } =
      encRawWait lf (ts[i]'hi) sb := by
  refine And.intro ?_ (fun sb => ?_) <;>
    simp only [basePhi, ite_true, List.getElem?_eq_getElem hi]

/-- Helper: `waitPhi` values match `ts[i]` (`isY = false`) and `ps[i]` (`isY = true`). -/
private theorem waitPhi_at {Sigma : Type} [FinAlpha Sigma] (lf : LocFreeAOTPS Sigma)
    (ts ps : List (Term Sigma OVar)) :
    (forall i (hi : i < ts.length),
      waitPhi lf ts ps { isY := false, argIdx := i, comp := .basic } = encRawBasic lf (ts[i]'hi) /\
      forall sb, waitPhi lf ts ps { isY := false, argIdx := i, comp := .wait sb } =
        encRawWait lf (ts[i]'hi) sb) /\
    (forall i (hi : i < ps.length),
      waitPhi lf ts ps { isY := true, argIdx := i, comp := .basic } = encRawBasic lf (ps[i]'hi) /\
      forall sb, waitPhi lf ts ps { isY := true, argIdx := i, comp := .wait sb } =
        encRawWait lf (ps[i]'hi) sb) := by
  refine And.intro (fun i hi => ?_) (fun i hi => ?_)
  . simp only [waitPhi]; exact basePhi_at lf ts i hi
  . simp only [waitPhi]; exact basePhi_at lf ps i hi

/-- Helper: construct `GTree` targets from a well-arity RHS list and ground substitution. -/
private def substGTrees {Sigma : Type} {sym : OrdSym Sigma} (sigma : Subst Sigma OVar) :
    forall (rs : List (Term Sigma OVar)),
      (forall r, Membership.mem rs r -> r.WellArity sym.rank) ->
      (forall r, Membership.mem rs r -> forall x, r.hasVar x ->
        (sigma x).WellArity sym.rank /\ (sigma x).Ground) ->
      List (GTree sym)
  | [], _, _ => []
  | r :: rs, hwa, hgs =>
      { term := r.subst sigma
        wellArity := Term.subst_wellArity (hwa r (List.mem_cons_self ..))
          (fun x hx => (hgs r (List.mem_cons_self ..) x hx).1)
        ground := Term.ground_subst (fun x hx => (hgs r (List.mem_cons_self ..) x hx).2) } ::
      substGTrees sigma rs (fun u hu => hwa u (List.mem_cons_of_mem r hu))
        (fun u hu => hgs u (List.mem_cons_of_mem r hu))

/-- Helper: `substGTrees` satisfies `ListRel (fun r u => u.term = r.subst sigma)`. -/
private theorem substGTrees_rel {Sigma : Type} {sym : OrdSym Sigma} (sigma : Subst Sigma OVar) :
    forall (rs : List (Term Sigma OVar))
      (hwa : forall r, Membership.mem rs r -> r.WellArity sym.rank)
      (hgs : forall r, Membership.mem rs r -> forall x, r.hasVar x ->
        (sigma x).WellArity sym.rank /\ (sigma x).Ground),
      ListRel (fun r u => u.term = r.subst sigma) rs (substGTrees sigma rs hwa hgs)
  | [], _, _ => .nil
  | _ :: rs, _, _ => .cons rfl (substGTrees_rel sigma rs _ _)

/-- Helper: instantiate `encRuleRhs lf rl` against an aligned `ListRel` of target `GTree`s. -/
private theorem encRuleRhs_subst_gtrees_of {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (rl : LocFreeRule lf.sym) (hwf : rl.WellFormed lf.orderBound)
    (params : List (Prod (HORSVar Sigma) STy)) (hnd : (params.map Prod.fst).Nodup)
    (args : List (AppTerm Sigma)) (phi : HORSVar Sigma -> AppTerm Sigma)
    (hrel : ListRel (fun v a => a = phi v) (params.map Prod.fst) args)
    (sigma : Subst Sigma OVar) (hgs : GroundSubstOn lf.sym rl.lhs.toTerm.hasVar sigma)
    (hcov : forall r, Membership.mem rl.dst r -> forall x, r.hasVar x ->
      Exists (fun pr : Prod Bool Nat =>
        ruleVarEnv rl.lhs x = some pr /\
        (forall p, Membership.mem (tupleParams lf pr.1 pr.2 x.order) p ->
          Membership.mem params p) /\
        phi { isY := pr.1, argIdx := pr.2, comp := .basic } = encRawBasic lf (sigma x) /\
        forall sb, Membership.mem (sigmaBar lf x.order) sb ->
          phi { isY := pr.1, argIdx := pr.2, comp := .wait sb } = encRawWait lf (sigma x) sb))
    (us : List (GTree lf.sym)) (hrelU : ListRel (fun r u => u.term = r.subst sigma) rl.dst us) :
    substApp (bindParams (params.map Prod.fst) args) (encRuleRhs lf rl) =
      appL (.const (.conj rl.dst.length)) (us.map (encHORS lf)) := by
  dsimp only [encRuleRhs]; rw [substApp_appL, substApp, List.map_map]; congr 1
  have hgen : forall (rs : List (Term Sigma OVar)) (gs : List (GTree lf.sym)),
      (forall r, Membership.mem rs r -> Membership.mem rl.dst r) ->
      ListRel (fun r u => u.term = r.subst sigma) rs gs ->
      rs.map (fun r => substApp (bindParams (params.map Prod.fst) args)
        (encTermBasic lf (ruleVarEnv rl.lhs) r)) = gs.map (encHORS lf) := by
    intro rs; induction rs with
    | nil => intro gs _ h; cases h; rfl
    | cons r rs' ih =>
        intro gs hrs h; cases h with
        | cons hhd htl =>
            have hr := hrs r (List.mem_cons_self ..)
            have hsub := substApp_encTerm lf (dom := r.hasVar) (env := ruleVarEnv rl.lhs)
              (phi := bindParams (params.map Prod.fst) args)
              (hgs.mono (fun x hx => hwf.2.2.2.1 r hr x hx))
              (fun x hx => by
                match hcov r hr x hx with
                | Exists.intro pr (And.intro henv (And.intro hmem (And.intro hb hw))) =>
                    refine Exists.intro pr (And.intro henv (And.intro ?_ (fun sb hsb => ?_)))
                    . rw [bindParams_of_listRel phi hnd hrel _ (List.mem_map.mpr
                        (Exists.intro ({ isY := pr.1, argIdx := pr.2, comp := .basic }, STy.base)
                          (And.intro (hmem _ (List.mem_cons_self ..)) rfl)))]
                      exact hb
                    . rw [bindParams_of_listRel phi hnd hrel _ (List.mem_map.mpr
                        (Exists.intro ({ isY := pr.1, argIdx := pr.2, comp := .wait sb },
                            alphaGt lf sb.ext x.order)
                          (And.intro (hmem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
                            (Exists.intro sb (And.intro hsb rfl))))) rfl)))]
                      exact hw sb hsb)
            have henc : substApp (bindParams (params.map Prod.fst) args)
                (encTermBasic lf (ruleVarEnv rl.lhs) r) =
                encRawBasic lf (r.subst sigma) := (hsub r (fun _ h => h)).1
            rw [List.map_cons, List.map_cons, henc,
              ih _ (fun u hu => hrs u (List.mem_cons_of_mem r hu)) htl]
            congr 1; dsimp only [encHORS]; rw [hhd]
  exact hgen rl.dst us (fun _ h => h) hrelU

/-- Helper: pointwise equality for `xs.map (Term.subst sigma) = ys`. -/
private theorem list_ext_map_subst {Sigma : Type} (xs ys : List (Term Sigma OVar))
    (sigma : Subst Sigma OVar) (hlen : xs.length = ys.length)
    (hpt : forall i (hiX : i < xs.length) (hiY : i < ys.length),
      (xs[i]'hiX).subst sigma = ys[i]'hiY) : xs.map (Term.subst sigma) = ys :=
  List.ext_getElem (by rw [list_map_length]; exact hlen) (fun i hi1 hi2 => by
    rw [List.getElem_map]; exact hpt i (by rw [<- list_map_length (Term.subst sigma)]; exact hi1) hi2)

/-- Helper: sound substitution from `rlMatchesShallow lf ext rl = true` against children `ts`. -/
private theorem ruleSubst_sound_shallow {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) {rl : LocFreeRule lf.sym}
    (hwf : rl.WellFormed lf.orderBound) (hfl : rl.lhs.isFlat = true)
    {a : Sigma} {ts : List (Term Sigma OVar)}
    (htsW : forall u, Membership.mem ts u -> u.WellArity lf.sym.rank)
    (htsG : forall u, Membership.mem ts u -> u.Ground)
    (hmat : rlMatchesShallow lf { sym := a, childOrds := ts.map (termOrder lf.sym) } rl = true) :
    let sigma := ruleSubst rl.lhs ts []
    GroundSubstOn lf.sym rl.lhs.toTerm.hasVar sigma /\
    Term.app a ts = rl.lhs.toTerm.subst sigma /\
    forall r, Membership.mem rl.dst r -> forall x, r.hasVar x ->
      Exists (fun pr : Prod Bool Nat => ruleVarEnv rl.lhs x = some pr /\
        (forall p, Membership.mem (tupleParams lf pr.1 pr.2 x.order) p ->
          Membership.mem (baseHORSRule lf
            { sym := a, childOrds := ts.map (termOrder lf.sym) }).params p) /\
        basePhi lf ts { isY := pr.1, argIdx := pr.2, comp := .basic } = encRawBasic lf (sigma x) /\
        forall sb, Membership.mem (sigmaBar lf x.order) sb ->
          basePhi lf ts { isY := pr.1, argIdx := pr.2, comp := .wait sb } =
            encRawWait lf (sigma x) sb) := by
  intro sigma
  cases hl : rl.lhs with
  | deep _ _ _ _ _ => rw [rlMatchesShallow, hl] at hmat; cases hmat
  | shallow b args =>
      rw [rlMatchesShallow, hl, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hmat
      rw [hl, RuleLHS.isFlat] at hfl
      have hlin := hwf.2.2.1; rw [hl, RuleLHS.toTerm, IsLinearTerm, Term.varList_app] at hlin
      have hlen : args.length = ts.length := by
        have h := congrArg List.length hmat.2; rw [list_map_length, list_map_length] at h; exact h
      have hidx : forall i (hi : i < args.length) (x : OVar), args[i]'hi = .var x ->
          let hiT : i < ts.length := by rw [<- hlen]; exact hi
          ruleVarEnv (.shallow b args) x = some (false, i) /\ sigma x = ts[i]'hiT /\
          termOrder lf.sym (ts[i]'hiT) = x.order := by
        intro i hi x hget
        have hti : i < ts.length := by rw [<- hlen]; exact hi
        have hfd := find?_var_of_linear 0 args i hi x hlin hget; rw [Nat.zero_add] at hfd
        have henv : ruleVarEnv (.shallow b args) x = some (false, i) := by
          dsimp only [ruleVarEnv]; rw [hfd]
        have hsx : sigma x = ts[i]'hti := by
          have henv' : ruleVarEnv rl.lhs x = some (false, i) := by rw [hl]; exact henv
          dsimp only [sigma, ruleSubst]; rw [henv']; dsimp only
          rw [List.getElem?_eq_getElem hti]
        have hord := congrArg (fun os => os[i]?) hmat.2
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, hget, termOrder,
          List.getElem?_map, List.getElem?_eq_getElem hti, Option.map_some,
          Option.some.injEq] at hord
        exact And.intro henv (And.intro hsx hord.symm)
      refine And.intro (fun x hx => ?_) (And.intro ?_ (fun r hr x hx => ?_))
      . rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hx
        have hmemA := (flat_args_varList_mem args hfl x).mp hx
        match find?_listWithIdx_complete (termIsVar x) 0 args (.var x) hmemA
            ((termIsVar_iff x (.var x)).mpr rfl) with
        | Exists.intro pr hpr =>
            match find?_listWithIdx_some (termIsVar x) 0 args pr hpr with
            | And.intro htv (Exists.intro i (And.intro _ hi2)) =>
                have haeq : args[i.1]'i.isLt = .var x := hi2.trans ((termIsVar_iff x pr.2).mp htv)
                have hi' := hidx i.1 i.isLt x haeq
                have hti : i.1 < ts.length := by rw [<- hlen]; exact i.isLt
                rw [hi'.2.1]
                exact And.intro (htsW _ (List.getElem_mem hti))
                  (And.intro hi'.2.2 (htsG _ (List.getElem_mem hti)))
      . rw [RuleLHS.toTerm, Term.subst_app, hmat.1]; congr 1; symm
        refine list_ext_map_subst args ts sigma hlen (fun i hi1 _ => ?_)
        have hall := List.all_eq_true.mp hfl _ (List.getElem_mem hi1)
        cases hg : args[i]'hi1 with
        | app _ _ => rw [hg, Term.isVar] at hall; cases hall
        | var x => rw [Term.subst_var]; exact (hidx i hi1 x hg).2.1
      . match ruleVarEnv_shallow_spec lf hwf hl hfl hmat.2 hr hx with
        | Exists.intro i (Exists.intro hi (And.intro hget (And.intro henv (And.intro _ hmem)))) =>
            have hi' := hidx i hi x hget
            have hb := basePhi_at lf ts i (by rw [<- hlen]; exact hi)
            refine Exists.intro (false, i)
              (And.intro (by rw [<- hl]; exact henv) (And.intro hmem (And.intro ?_ (fun sb _ => ?_))))
            . rw [hi'.2.1]; exact hb.1
            . rw [hi'.2.1]; exact hb.2 sb

/-- Helper: sound substitution from `rlMatchesDeep lf extA par rl = true` against `(ts, ps)`. -/
private theorem ruleSubst_sound_deep {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) {rl : LocFreeRule lf.sym}
    (hwf : rl.WellFormed lf.orderBound) (hfl : rl.lhs.isFlat = true)
    {b lookRoot : Sigma} {ts ps : List (Term Sigma OVar)} {iHat : Nat} (hiHat : iHat < ps.length)
    (hgetP : ps[iHat]'hiHat = .app lookRoot ts)
    (htsW : forall u, Membership.mem ts u -> u.WellArity lf.sym.rank)
    (htsG : forall u, Membership.mem ts u -> u.Ground)
    (hpsW : forall u, Membership.mem ps u -> u.WellArity lf.sym.rank)
    (hpsG : forall u, Membership.mem ps u -> u.Ground)
    (hmat : rlMatchesDeep lf { sym := lookRoot, childOrds := ts.map (termOrder lf.sym) }
      { ext := { sym := b, childOrds := ps.map (termOrder lf.sym) }, iHat := iHat } rl = true) :
    let sigma := ruleSubst rl.lhs ts ps
    GroundSubstOn lf.sym rl.lhs.toTerm.hasVar sigma /\
    Term.app b ps = rl.lhs.toTerm.subst sigma /\
    forall r, Membership.mem rl.dst r -> forall x, r.hasVar x ->
      Exists (fun pr : Prod Bool Nat => ruleVarEnv rl.lhs x = some pr /\
        (forall p, Membership.mem (tupleParams lf pr.1 pr.2 x.order) p ->
          Membership.mem (waitHORSRule lf { sym := lookRoot, childOrds := ts.map (termOrder lf.sym) }
            { ext := { sym := b, childOrds := ps.map (termOrder lf.sym) }, iHat := iHat }).params p) /\
        waitPhi lf ts ps { isY := pr.1, argIdx := pr.2, comp := .basic } = encRawBasic lf (sigma x) /\
        forall sb, Membership.mem (sigmaBar lf x.order) sb ->
          waitPhi lf ts ps { isY := pr.1, argIdx := pr.2, comp := .wait sb } =
            encRawWait lf (sigma x) sb) := by
  intro sigma
  cases hl : rl.lhs with
  | shallow _ _ => rw [rlMatchesDeep, hl] at hmat; cases hmat
  | deep b' leftArgs lkRoot lookArgs rightArgs =>
      rw [rlMatchesDeep, hl] at hmat; simp only [Bool.and_eq_true, beq_iff_eq] at hmat
      have hbEq : b' = b := hmat.1.1.1.1; have hiEq : leftArgs.length = iHat := hmat.1.1.1.2
      have hrtEq : lkRoot = lookRoot := hmat.1.1.2
      have hParOrd := hmat.1.2; have hExtOrd := hmat.2
      rw [hl, RuleLHS.isFlat, Bool.and_eq_true, Bool.and_eq_true] at hfl
      let parArgs := leftArgs ++ [Term.app lkRoot lookArgs] ++ rightArgs
      have hlin := hwf.2.2.1; rw [hl, RuleLHS.toTerm, IsLinearTerm, Term.varList_app] at hlin
      have hlinA : (leftArgs.flatMap Term.varList ++ [Term.app lkRoot lookArgs].flatMap Term.varList ++
          rightArgs.flatMap Term.varList).Nodup := by
        rw [<- List.flatMap_append, <- List.flatMap_append]; exact hlin
      have hlinMid := (nodup_append_left_right (nodup_append_left_right hlinA).1).2
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.varList_app] at hlinMid
      have hlenLk : lookArgs.length = ts.length := by
        have h := congrArg List.length hExtOrd; rw [list_map_length, list_map_length] at h; exact h
      have hlenPar : parArgs.length = ps.length := by
        have h := congrArg List.length hParOrd; rw [list_map_length, list_map_length] at h; exact h
      have hlkAt : forall j (hj : j < lookArgs.length) (x : OVar), lookArgs[j]'hj = .var x ->
          let htj : j < ts.length := by rw [<- hlenLk]; exact hj
          ruleVarEnv (.deep b' leftArgs lkRoot lookArgs rightArgs) x = some (false, j) /\
          sigma x = ts[j]'htj /\ termOrder lf.sym (ts[j]'htj) = x.order := by
        intro j hj x hget
        have htj : j < ts.length := by rw [<- hlenLk]; exact hj
        have hfd := find?_var_of_linear 0 lookArgs j hj x hlinMid hget; rw [Nat.zero_add] at hfd
        have henv : ruleVarEnv (.deep b' leftArgs lkRoot lookArgs rightArgs) x = some (false, j) := by
          dsimp only [ruleVarEnv]; rw [hfd]
        have hsx : sigma x = ts[j]'htj := by
          have henv' : ruleVarEnv rl.lhs x = some (false, j) := by rw [hl]; exact henv
          dsimp only [sigma, ruleSubst]; rw [henv']; dsimp only
          rw [List.getElem?_eq_getElem htj]
        have hord := congrArg (fun os => os[j]?) hExtOrd
        rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, hget, termOrder,
          List.getElem?_map, List.getElem?_eq_getElem htj, Option.map_some,
          Option.some.injEq] at hord
        exact And.intro henv (And.intro hsx hord.symm)
      have hparAt : forall i (hi : i < parArgs.length) (x : OVar), parArgs[i]'hi = .var x ->
          Not (Membership.mem (lookArgs.flatMap Term.varList) x) ->
          let hpi : i < ps.length := by rw [<- hlenPar]; exact hi
          ruleVarEnv (.deep b' leftArgs lkRoot lookArgs rightArgs) x = some (true, i) /\
          sigma x = ps[i]'hpi /\ termOrder lf.sym (ps[i]'hpi) = x.order := by
        intro i hi x hget hnotLk
        have hpi : i < ps.length := by rw [<- hlenPar]; exact hi
        have hfdLk : (listWithIdx 0 lookArgs).find? (fun q => termIsVar x q.2) = none := by
          cases hf : (listWithIdx 0 lookArgs).find? (fun q => termIsVar x q.2) with
          | none => rfl
          | some pr =>
              match find?_listWithIdx_some (termIsVar x) 0 lookArgs pr hf with
              | And.intro htv (Exists.intro j (And.intro _ hj2)) =>
                  have hxLk : Membership.mem (lookArgs.flatMap Term.varList) x := List.mem_flatMap.mpr
                    (Exists.intro (.var x) (And.intro (by
                      rw [<- (hj2.trans ((termIsVar_iff x pr.2).mp htv))]; exact List.getElem_mem j.isLt)
                      (by simp)))
                  exact False.elim (hnotLk hxLk)
        have hfd := find?_var_of_linear 0 parArgs i hi x hlin hget; rw [Nat.zero_add] at hfd
        have henv : ruleVarEnv (.deep b' leftArgs lkRoot lookArgs rightArgs) x = some (true, i) := by
          dsimp only [ruleVarEnv]; rw [hfdLk]; dsimp only; rw [hfd]
        have hsx : sigma x = ps[i]'hpi := by
          have henv' : ruleVarEnv rl.lhs x = some (true, i) := by rw [hl]; exact henv
          dsimp only [sigma, ruleSubst]; rw [henv']; dsimp only
          rw [List.getElem?_eq_getElem hpi]
        have hord := congrArg (fun os => os[i]?) hParOrd
        rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, hget, termOrder,
          List.getElem?_map, List.getElem?_eq_getElem hpi, Option.map_some,
          Option.some.injEq] at hord
        exact And.intro henv (And.intro hsx hord.symm)
      have hdisjOuterLk : forall (x : OVar),
          Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) x ->
          Not (Membership.mem (lookArgs.flatMap Term.varList) x) := by
        intro x hx hxLk
        have hd1 := List.nodup_append.mp hlinA
        have hxLkM : Membership.mem ([Term.app lkRoot lookArgs].flatMap Term.varList) x := by
          rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, Term.varList_app]; exact hxLk
        rw [List.flatMap_append, List.mem_append] at hx
        cases hx with
        | inl hL =>
            have hd2 := List.nodup_append.mp hd1.1
            exact hd2.2.2 x hL x hxLkM rfl
        | inr hR =>
            exact hd1.2.2 x (List.mem_append_right _ hxLkM) x hR rfl
      refine And.intro (fun x hx => ?_) (And.intro ?_ (fun r hr x hx => ?_))
      . rw [RuleLHS.toTerm, Term.hasVar, Term.varList_app] at hx
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Term.varList_app, List.mem_append] at hx
        cases hx with
        | inl h12 =>
            cases h12 with
            | inl hL =>
                have hmem := (flat_args_varList_mem leftArgs hfl.1.1 x).mp hL
                match find?_listWithIdx_complete (termIsVar x) 0 leftArgs (.var x) hmem
                    ((termIsVar_iff x (.var x)).mpr rfl) with
                | Exists.intro pr hpr =>
                    match find?_listWithIdx_some (termIsVar x) 0 leftArgs pr hpr with
                    | And.intro htv (Exists.intro i (And.intro _ hi2)) =>
                        have hgetL := hi2.trans ((termIsVar_iff x pr.2).mp htv)
                        have hiP : i.1 < parArgs.length := by
                          dsimp only [parArgs]; rw [List.length_append, List.length_append]
                          exact Nat.lt_of_lt_of_le i.isLt (Nat.le_trans
                            (Nat.le_add_right _ _) (Nat.le_add_right _ _))
                        have hgetP' : parArgs[i.1]'hiP = .var x := by
                          dsimp only [parArgs]
                          rw [List.getElem_append_left (by
                            rw [List.length_append]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))]
                          rw [List.getElem_append_left i.isLt]; exact hgetL
                        have hi' := hparAt i.1 hiP x hgetP' (hdisjOuterLk x
                          (by rw [List.flatMap_append]; exact List.mem_append_left _ hL))
                        have hpi : i.1 < ps.length := by rw [<- hlenPar]; exact hiP
                        rw [hi'.2.1]
                        exact And.intro (hpsW _ (List.getElem_mem hpi))
                          (And.intro hi'.2.2 (hpsG _ (List.getElem_mem hpi)))
            | inr hM =>
                have hmem := (flat_args_varList_mem lookArgs hfl.1.2 x).mp hM
                match find?_listWithIdx_complete (termIsVar x) 0 lookArgs (.var x) hmem
                    ((termIsVar_iff x (.var x)).mpr rfl) with
                | Exists.intro pr hpr =>
                    match find?_listWithIdx_some (termIsVar x) 0 lookArgs pr hpr with
                    | And.intro htv (Exists.intro j (And.intro _ hj2)) =>
                        have hi' := hlkAt j.1 j.isLt x (hj2.trans ((termIsVar_iff x pr.2).mp htv))
                        have htj : j.1 < ts.length := by rw [<- hlenLk]; exact j.isLt
                        rw [hi'.2.1]
                        exact And.intro (htsW _ (List.getElem_mem htj))
                          (And.intro hi'.2.2 (htsG _ (List.getElem_mem htj)))
        | inr hR =>
            have hmem := (flat_args_varList_mem rightArgs hfl.2 x).mp hR
            match find?_listWithIdx_complete (termIsVar x) 0 rightArgs (.var x) hmem
                ((termIsVar_iff x (.var x)).mpr rfl) with
            | Exists.intro pr hpr =>
                match find?_listWithIdx_some (termIsVar x) 0 rightArgs pr hpr with
                | And.intro htv (Exists.intro j (And.intro _ hj2)) =>
                    have hgetR := hj2.trans ((termIsVar_iff x pr.2).mp htv)
                    let idx := leftArgs.length + 1 + j.1
                    have hiP : idx < parArgs.length := by
                      dsimp only [parArgs, idx]
                      rw [List.length_append, List.length_append, List.length_singleton]
                      exact Nat.add_lt_add_left j.isLt _
                    have hgetP' : parArgs[idx]'hiP = .var x := by
                      dsimp only [parArgs, idx]; rw [List.getElem_append_right (by
                        rw [List.length_append, List.length_singleton]; exact Nat.le_add_right _ _)]
                      have hsub : idx - (leftArgs ++ [Term.app lkRoot lookArgs]).length = j.1 := by
                        rw [List.length_append, List.length_singleton]; exact Nat.add_sub_cancel_left _ _
                      have hsub' : rightArgs[idx - (leftArgs ++ [Term.app lkRoot lookArgs]).length]'(by
                          rw [hsub]; exact j.isLt) = rightArgs[j.1]'j.isLt := by congr 1
                      exact hsub'.trans hgetR
                    have hi' := hparAt idx hiP x hgetP' (hdisjOuterLk x
                      (by rw [List.flatMap_append]; exact List.mem_append_right _ hR))
                    have hpi : idx < ps.length := by rw [<- hlenPar]; exact hiP
                    rw [hi'.2.1]
                    exact And.intro (hpsW _ (List.getElem_mem hpi))
                      (And.intro hi'.2.2 (hpsG _ (List.getElem_mem hpi)))
      . have hlkMap : lookArgs.map (Term.subst sigma) = ts :=
          list_ext_map_subst lookArgs ts sigma hlenLk (fun j hj1 _ => by
            have hall := List.all_eq_true.mp hfl.1.2 _ (List.getElem_mem hj1)
            cases hg : lookArgs[j]'hj1 with
            | app _ _ => rw [hg, Term.isVar] at hall; cases hall
            | var x => rw [Term.subst_var]; exact (hlkAt j hj1 x hg).2.1)
        rw [RuleLHS.toTerm, Term.subst_app, hbEq]; congr 1; symm
        refine list_ext_map_subst parArgs ps sigma hlenPar (fun i hi1 hi2 => ?_)
        cases Nat.lt_or_ge i leftArgs.length with
        | inl hlt =>
            have hall := List.all_eq_true.mp hfl.1.1 _ (List.getElem_mem hlt)
            have hpL : parArgs[i]'hi1 = leftArgs[i]'hlt := by
              dsimp only [parArgs]
              rw [List.getElem_append_left (by
                rw [List.length_append]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))]
              rw [List.getElem_append_left hlt]
            cases hg : leftArgs[i]'hlt with
            | app _ _ => rw [hg, Term.isVar] at hall; cases hall
            | var x =>
                have hxL : Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) x :=
                  List.mem_flatMap.mpr (Exists.intro (.var x) (And.intro (List.mem_append_left _ (by
                    rw [<- hg]; exact List.getElem_mem hlt)) (by simp)))
                rw [hpL, hg, Term.subst_var]
                exact (hparAt i hi1 x (hpL.trans hg) (hdisjOuterLk x hxL)).2.1
        | inr hge =>
            cases Nat.eq_or_lt_of_le hge with
            | inl heq =>
                have hpM : parArgs[i]'hi1 = Term.app lkRoot lookArgs := by
                  dsimp only [parArgs]; rw [List.getElem_append_left (by
                    rw [List.length_append, List.length_singleton, <- heq]; exact Nat.lt_succ_self _),
                    List.getElem_append_right hge]
                  have hsub : i - leftArgs.length = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_eq heq.symm)
                  have h0 : ([Term.app lkRoot lookArgs])[i - leftArgs.length]'(by
                      rw [hsub]; exact Nat.zero_lt_succ 0) = Term.app lkRoot lookArgs := by
                    simp only [hsub, List.getElem_cons_zero]
                  exact h0
                have hpsM : ps[i]'hi2 = Term.app lookRoot ts := by
                  have h1 : i = iHat := heq.symm.trans hiEq
                  have hsub : ps[i]'hi2 = ps[iHat]'hiHat := by congr 1
                  exact hsub.trans hgetP
                rw [hpM, Term.subst_app, hrtEq, hlkMap, hpsM]
            | inr hgt =>
                have hge1 : leftArgs.length + 1 <= i := hgt
                have hrLt : i - (leftArgs.length + 1) < rightArgs.length := by
                  dsimp only [parArgs] at hi1
                  rw [List.length_append, List.length_append, List.length_singleton] at hi1
                  exact Nat.sub_lt_left_of_lt_add hge1 hi1
                have hpR : parArgs[i]'hi1 = rightArgs[i - (leftArgs.length + 1)]'hrLt := by
                  dsimp only [parArgs]
                  rw [List.getElem_append_right (by
                    rw [List.length_append, List.length_singleton]; exact hge1)]
                  congr 1; rw [List.length_append, List.length_singleton]
                have hall := List.all_eq_true.mp hfl.2 _ (List.getElem_mem hrLt)
                cases hg : rightArgs[i - (leftArgs.length + 1)]'hrLt with
                | app _ _ => rw [hg, Term.isVar] at hall; cases hall
                | var x =>
                    have hxR : Membership.mem ((leftArgs ++ rightArgs).flatMap Term.varList) x :=
                      List.mem_flatMap.mpr (Exists.intro (.var x) (And.intro (List.mem_append_right _
                        (by rw [<- hg]; exact List.getElem_mem hrLt)) (by simp)))
                    rw [hpR, hg, Term.subst_var]
                    exact (hparAt i hi1 x (hpR.trans hg) (hdisjOuterLk x hxR)).2.1
      . match ruleVarEnv_deep_spec lf hwf hl hfl.1.1 hfl.1.2 hfl.2
            (ext := { sym := lookRoot, childOrds := ts.map (termOrder lf.sym) })
            (parent := { ext := { sym := b, childOrds := ps.map (termOrder lf.sym) }, iHat := iHat })
            hrtEq hParOrd hExtOrd hr hx with
        | Exists.intro pr (And.intro henv (And.intro hmem hbranch)) =>
            cases pr with
            | mk bP idxP =>
                have hwp := waitPhi_at lf ts ps
                refine Exists.intro (bP, idxP) (And.intro (by rw [<- hl]; exact henv) (And.intro hmem ?_))
                cases hbranch with
                | inl hF =>
                    match hF with
                    | And.intro hpr1 (Exists.intro hj _) =>
                        dsimp only at hpr1 hj; subst hpr1
                        have htj : idxP < ts.length := by rw [<- hlenLk]; exact hj
                        have hsx : sigma x = ts[idxP]'htj := by
                          dsimp only [sigma, ruleSubst]; rw [henv]; dsimp only
                          rw [List.getElem?_eq_getElem htj]
                        rw [hsx]
                        exact And.intro (hwp.1 idxP htj).1 (fun sb _ => (hwp.1 idxP htj).2 sb)
                | inr hT =>
                    match hT with
                    | And.intro hpr1 (Exists.intro hi _) =>
                        dsimp only at hpr1 hi; subst hpr1
                        have hpi : idxP < ps.length := by rw [<- hlenPar]; exact hi
                        have hsx : sigma x = ps[idxP]'hpi := by
                          dsimp only [sigma, ruleSubst]; rw [henv]; dsimp only
                          rw [List.getElem?_eq_getElem hpi]
                        rw [hsx]
                        exact And.intro (hwp.2 idxP hpi).1 (fun sb _ => (hwp.2 idxP hpi).2 sb)

/-! ## Section 3: Step 3 Bisimulation and End-to-End Theorem 16 Equivalence -/

/-- Helper: forward 3-step simulation for a single shallow `LocFreeStep`. -/
private theorem step3_fwd_shallow {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf)
    (target : GTree lf.sym -> Prop) {t0 : GTree lf.sym} {U' : List (GTree lf.sym)}
    {rl : LocFreeRule lf.sym} (hrl : Membership.mem lf.rules rl)
    {sigma : Subst Sigma OVar} (hgs : GroundSubstOn lf.sym rl.lhs.toTerm.hasVar sigma)
    {a : Sigma} {args : List (Term Sigma OVar)} (hl : rl.lhs = .shallow a args)
    (ht : t0.term = rl.lhs.toTerm.subst sigma)
    (hrelU : ListRel (fun r u => u.term = r.subst sigma) rl.dst U')
    (ih : forall u, Membership.mem U' u -> HORSIndPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
      ((), encHORS lf u)) :
    HORSIndPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
      ((), encHORS lf t0) := by
  let G := aotpsToAHORS lf hflat hpos
  have hwf := lf.rules_wf rl hrl; have hfl := hflat rl hrl
  rw [hl, RuleLHS.toTerm, Term.subst_app] at ht
  let ts := args.map (Term.subst sigma)
  let ext : ExtLetter Sigma := { sym := a, childOrds := ts.map (termOrder lf.sym) }
  have hext : Membership.mem (allExtLetters lf) ext :=
    (mem_allExtLetters_iff lf ext).mpr (ext_isValid_of_gtree lf hpos ht)
  have hndB := (baseHORSRule_wf lf hflat ext hext).1
  have hrelB := tupleParams_listRel_indexed lf false (basePhi lf ts) 0 ts (basePhi_at lf ts)
  have hlenB : (encRawTupleList lf ts).length = (baseHORSRule lf ext).params.length := by
    have h := ListRel.length_eq hrelB; rw [list_map_length] at h; exact h.symm
  have hstep1 : HORSStep G ((), encHORS lf t0)
      [((), substApp (bindParams ((baseHORSRule lf ext).params.map Prod.fst) (encRawTupleList lf ts))
        (baseHORSRule lf ext).rhs)] := by
    refine Or.inl (Exists.intro (baseHORSRule lf ext) (Exists.intro (encRawTupleList lf ts)
      (And.intro (baseHORSRule_mem lf hext) (And.intro ?_ (And.intro hlenB rfl)))))
    dsimp only [encHORS, baseHORSRule, ext, ts]; rw [ht, encRawBasic_app]
  rw [hl, RuleLHS.isFlat] at hfl
  have hordEq : args.map (termOrder lf.sym) = ext.childOrds := by
    dsimp only [ext, ts]; rw [List.map_map]
    exact List.map_congr_left (fun u hu => (termOrder_subst_on lf.sym hgs u (fun x hx => by
      rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app, List.mem_flatMap]
      exact Exists.intro u (And.intro hu hx))).symm)
  have hmatS : rlMatchesShallow lf ext rl = true := by
    rw [rlMatchesShallow, hl, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact And.intro rfl hordEq
  let phiB := bindParams ((baseHORSRule lf ext).params.map Prod.fst) (encRawTupleList lf ts)
  have hstep2 : HORSStep G ((), substApp phiB (baseHORSRule lf ext).rhs)
      [((), substApp phiB (encRuleRhs lf rl))] := by
    dsimp only [baseHORSRule]
    refine horsStep_disj_subst _ _ (List.length_append) phiB
      (List.mem_append_left _ (List.mem_map.mpr (Exists.intro rl
        (And.intro (List.mem_filter.mpr (And.intro hrl hmatS)) rfl))))
  have hcov : forall r, Membership.mem rl.dst r -> forall x, r.hasVar x ->
      Exists (fun pr : Prod Bool Nat => ruleVarEnv rl.lhs x = some pr /\
        (forall p, Membership.mem (tupleParams lf pr.1 pr.2 x.order) p ->
          Membership.mem (baseHORSRule lf ext).params p) /\
        basePhi lf ts { isY := pr.1, argIdx := pr.2, comp := .basic } = encRawBasic lf (sigma x) /\
        forall sb, Membership.mem (sigmaBar lf x.order) sb ->
          basePhi lf ts { isY := pr.1, argIdx := pr.2, comp := .wait sb } =
            encRawWait lf (sigma x) sb) := by
    intro r hr x hx
    match ruleVarEnv_shallow_spec lf hwf hl hfl hordEq hr hx with
    | Exists.intro i (Exists.intro hi (And.intro hget (And.intro henv (And.intro _ hmem)))) =>
        have htsI : ts[i]'(by dsimp only [ts]; rw [list_map_length]; exact hi) = sigma x := by
          dsimp only [ts]; rw [List.getElem_map, hget, Term.subst_var]
        have hb := basePhi_at lf ts i (by dsimp only [ts]; rw [list_map_length]; exact hi)
        refine Exists.intro (false, i)
          (And.intro henv (And.intro hmem (And.intro ?_ (fun sb _ => ?_))))
        . rw [<- htsI]; exact hb.1
        . rw [<- htsI]; exact hb.2 sb
  have hrhsEq := encRuleRhs_subst_gtrees_of lf rl hwf (baseHORSRule lf ext).params hndB
    (encRawTupleList lf ts) (basePhi lf ts) hrelB sigma hgs hcov U' hrelU
  have hstep3 : HORSStep G ((), substApp phiB (encRuleRhs lf rl))
      (U'.map (fun u => ((), encHORS lf u))) := by
    dsimp only [phiB]; rw [hrhsEq]
    have hlenU := horsStep_conj_of_eq (G := G) rl.dst.length (U'.map (encHORS lf))
      (by rw [list_map_length, ListRel.length_eq hrelU])
    rw [List.map_map] at hlenU; exact hlenU
  refine .step hstep1 (fun c1 hc1 => ?_); rw [List.mem_singleton.mp hc1]
  refine .step hstep2 (fun c2 hc2 => ?_); rw [List.mem_singleton.mp hc2]
  refine .step hstep3 (fun c3 hc3 => ?_)
  match List.mem_map.mp hc3 with
  | Exists.intro u (And.intro hu hcu) => subst hcu; exact ih u hu

/-- Helper: forward 5-step simulation for a single deep `LocFreeStep`. -/
private theorem step3_fwd_deep {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf)
    (target : GTree lf.sym -> Prop) {t0 : GTree lf.sym} {U' : List (GTree lf.sym)}
    {rl : LocFreeRule lf.sym} (hrl : Membership.mem lf.rules rl)
    {sigma : Subst Sigma OVar} (hgs : GroundSubstOn lf.sym rl.lhs.toTerm.hasVar sigma)
    {b lookRoot : Sigma} {leftArgs lookArgs rightArgs : List (Term Sigma OVar)}
    (hl : rl.lhs = .deep b leftArgs lookRoot lookArgs rightArgs)
    (ht : t0.term = rl.lhs.toTerm.subst sigma)
    (hrelU : ListRel (fun r u => u.term = r.subst sigma) rl.dst U')
    (ih : forall u, Membership.mem U' u -> HORSIndPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
      ((), encHORS lf u)) :
    HORSIndPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
      ((), encHORS lf t0) := by
  let G := aotpsToAHORS lf hflat hpos
  have hwf := lf.rules_wf rl hrl; have hfl := hflat rl hrl
  have htW := t0.wellArity; have htG := t0.ground
  rw [hl, RuleLHS.toTerm, Term.subst_app, List.map_append, List.map_append,
    List.map_cons, List.map_nil, Term.subst_app] at ht
  let ts := lookArgs.map (Term.subst sigma)
  let ps := leftArgs.map (Term.subst sigma) ++ [Term.app lookRoot ts] ++
    rightArgs.map (Term.subst sigma)
  have htP : t0.term = .app b ps := ht
  rw [htP] at htW htG
  let extB : ExtLetter Sigma := { sym := b, childOrds := ps.map (termOrder lf.sym) }
  let extA : ExtLetter Sigma := { sym := lookRoot, childOrds := ts.map (termOrder lf.sym) }
  let iHat := leftArgs.length
  let par : SigmaBar Sigma := { ext := extB, iHat := iHat }
  have hiHat : iHat < ps.length := by
    dsimp only [ps, iHat]; rw [List.length_append, List.length_append, List.length_singleton,
      list_map_length]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  have hgetP : ps[iHat]'hiHat = .app lookRoot ts := by
    dsimp only [ps, iHat]
    rw [List.getElem_append_left (by
      rw [List.length_append, List.length_singleton, list_map_length]; exact Nat.lt_succ_self _)]
    have hgeL : (leftArgs.map (Term.subst sigma)).length <= leftArgs.length := by
      rw [list_map_length]; exact Nat.le_refl _
    rw [List.getElem_append_right hgeL]
    have hsub : leftArgs.length - (leftArgs.map (Term.subst sigma)).length = 0 := by
      rw [list_map_length, Nat.sub_self]
    simp only [hsub, List.getElem_cons_zero]
  have hextB : Membership.mem (allExtLetters lf) extB :=
    (mem_allExtLetters_iff lf extB).mpr (ext_isValid_of_gtree lf hpos htP)
  have hsubW : (Term.app lookRoot ts).WellArity lf.sym.rank := by
    cases htW with | app _ hsub => rw [<- hgetP]; exact hsub _ (List.getElem_mem hiHat)
  have hsubG : (Term.app lookRoot ts).Ground := by
    unfold Term.Ground at htG; rw [Term.varList_app, List.flatMap_eq_nil_iff] at htG
    rw [<- hgetP]; exact htG _ (List.getElem_mem hiHat)
  have hextA : Membership.mem (allExtLetters lf) extA :=
    (mem_allExtLetters_iff lf extA).mpr (ext_isValid_of_subterm lf hpos hsubW hsubG)
  have hpar : Membership.mem (sigmaBar lf (lf.sym.ord lookRoot)) par := by
    refine (mem_sigmaBar_iff lf (lf.sym.ord lookRoot) par).mpr (And.intro
      ((mem_allExtLetters_iff lf extB).mp hextB) (Exists.intro (by
        dsimp only [par, extB]; rw [list_map_length]; exact hiHat) ?_))
    dsimp only [par, extB]; rw [List.getElem_map, hgetP]; rfl
  have hndB := (baseHORSRule_wf lf hflat extB hextB).1
  have hrelB := tupleParams_listRel_indexed lf false (basePhi lf ps) 0 ps (basePhi_at lf ps)
  have hlenB : (encRawTupleList lf ps).length = (baseHORSRule lf extB).params.length := by
    have h := ListRel.length_eq hrelB; rw [list_map_length] at h; exact h.symm
  let phiB := bindParams ((baseHORSRule lf extB).params.map Prod.fst) (encRawTupleList lf ps)
  have hstep1 : HORSStep G ((), encHORS lf t0) [((), substApp phiB (baseHORSRule lf extB).rhs)] := by
    refine Or.inl (Exists.intro (baseHORSRule lf extB) (Exists.intro (encRawTupleList lf ps)
      (And.intro (baseHORSRule_mem lf hextB) (And.intro ?_ (And.intro hlenB rfl)))))
    dsimp only [encHORS, baseHORSRule, extB]; rw [htP, encRawBasic_app]
  let indexedB := listWithIdx 0 extB.childOrds
  let gtIdxs := indexedB.filter (fun q => decide (lf.sym.ord lookRoot < q.2))
  let gtVars := gtIdxs.flatMap (fun q =>
    (tupleParams lf false q.1 q.2).map (fun p => AppTerm.var p.1))
  let deepTerm := appL (.var { isY := false, argIdx := iHat, comp := .wait par }) gtVars
  have hmemIdx : Membership.mem indexedB (iHat, lf.sym.ord lookRoot) :=
    (mem_listWithIdx_iff 0 extB.childOrds iHat _).mpr (Exists.intro iHat (Exists.intro
      (by dsimp only [extB]; rw [list_map_length]; exact hiHat)
      (And.intro (Nat.zero_add _).symm (by dsimp only [extB]; rw [List.getElem_map, hgetP]; rfl))))
  have hstep2 : HORSStep G ((), substApp phiB (baseHORSRule lf extB).rhs)
      [((), substApp phiB deepTerm)] := by
    dsimp only [baseHORSRule]
    exact horsStep_disj_subst _ _ (List.length_append) phiB
      (List.mem_append_right _ (List.mem_map.mpr (Exists.intro (iHat, lf.sym.ord lookRoot)
        (And.intro hmemIdx rfl))))
  have hwaitMem : Membership.mem ((baseHORSRule lf extB).params.map Prod.fst)
      { isY := false, argIdx := iHat, comp := .wait par } := by
    dsimp only [baseHORSRule]
    exact List.mem_map.mpr (Exists.intro ({ isY := false, argIdx := iHat, comp := .wait par },
        alphaGt lf extB (lf.sym.ord lookRoot))
      (And.intro (List.mem_flatMap.mpr (Exists.intro (iHat, lf.sym.ord lookRoot)
        (And.intro hmemIdx (List.mem_cons_of_mem _ (List.mem_map.mpr
          (Exists.intro par (And.intro hpar rfl))))))) rfl))
  have hgtSub : forall m, Membership.mem gtVars m ->
      substApp phiB m = substApp (basePhi lf ps) m := by
    intro m hm
    match List.mem_flatMap.mp hm with
    | Exists.intro q (And.intro hq hqp) =>
        match List.mem_map.mp hqp with
        | Exists.intro p (And.intro hp hmp) =>
            subst hmp; dsimp only [substApp, phiB]
            exact bindParams_of_listRel (basePhi lf ps) hndB hrelB p.1 (List.mem_map.mpr
              (Exists.intro p (And.intro (List.mem_flatMap.mpr
                (Exists.intro q (And.intro (List.mem_filter.mp hq).1 hp))) rfl)))
  have hdeepEq : substApp phiB deepTerm =
      appL (.nonTerm (.wait extA par)) (encRawTupleList lf ts ++ gtVars.map (substApp (basePhi lf ps))) := by
    dsimp only [deepTerm, phiB]; rw [substApp_appL, substApp,
      bindParams_of_listRel (basePhi lf ps) hndB hrelB _ hwaitMem,
      (basePhi_at lf ps iHat hiHat).2 par, hgetP, encRawWait_app, appL_append,
      List.map_congr_left hgtSub]
  have hndW := (waitHORSRule_wf lf hflat extA par hpar).1
  have hrelW : ListRel (fun v a => a = waitPhi lf ts ps v)
      ((waitHORSRule lf extA par).params.map Prod.fst)
      (encRawTupleList lf ts ++ gtVars.map (substApp (basePhi lf ps))) := by
    dsimp only [waitHORSRule]; rw [List.map_append]
    exact listRel_append
      (tupleParams_listRel_indexed lf false (waitPhi lf ts ps) 0 ts (waitPhi_at lf ts ps).1)
      (tupleParams_listRel_yVars lf ts ps gtIdxs)
  have hlenW : (encRawTupleList lf ts ++ gtVars.map (substApp (basePhi lf ps))).length =
      (waitHORSRule lf extA par).params.length := by
    have h := ListRel.length_eq hrelW; rw [list_map_length] at h; exact h.symm
  let wArgs := encRawTupleList lf ts ++ gtVars.map (substApp (basePhi lf ps))
  let phiW := bindParams ((waitHORSRule lf extA par).params.map Prod.fst) wArgs
  have hstep3 : HORSStep G ((), substApp phiB deepTerm)
      [((), substApp phiW (waitHORSRule lf extA par).rhs)] := by
    rw [hdeepEq]
    exact Or.inl (Exists.intro (waitHORSRule lf extA par) (Exists.intro wArgs
      (And.intro (waitHORSRule_mem lf hextA hpar) (And.intro rfl (And.intro hlenW rfl)))))
  rw [hl, RuleLHS.isFlat, Bool.and_eq_true, Bool.and_eq_true] at hfl
  have hParOrd : (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map (termOrder lf.sym) =
      par.ext.childOrds := by
    dsimp only [par, extB, ps, ts]
    simp only [List.map_append, List.map_cons, List.map_nil, termOrder, List.map_map]
    congr 1; congr 1
    . refine List.map_congr_left (fun u hu => (termOrder_subst_on lf.sym hgs u (fun x hx => by
        rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Term.varList_app, List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inl (Exists.intro u (And.intro hu hx))))).symm)
    . refine List.map_congr_left (fun u hu => (termOrder_subst_on lf.sym hgs u (fun x hx => by
        rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, Term.varList_app, List.mem_append, List.mem_flatMap]
        exact Or.inr (Exists.intro u (And.intro hu hx)))).symm)
  have hExtOrd : lookArgs.map (termOrder lf.sym) = extA.childOrds := by
    dsimp only [extA, ts]; rw [List.map_map]
    exact List.map_congr_left (fun u hu => (termOrder_subst_on lf.sym hgs u (fun x hx => by
      rw [hl, RuleLHS.toTerm, Term.hasVar, Term.varList_app]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Term.varList_app, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr (Exists.intro u (And.intro hu hx))))).symm)
  have hmatD : rlMatchesDeep lf extA par rl = true := by
    rw [rlMatchesDeep, hl]; simp only [Bool.and_eq_true, beq_iff_eq]
    exact And.intro (And.intro (And.intro (And.intro rfl rfl) rfl) hParOrd) hExtOrd
  have hstep4 : HORSStep G ((), substApp phiW (waitHORSRule lf extA par).rhs)
      [((), substApp phiW (encRuleRhs lf rl))] := by
    dsimp only [waitHORSRule]
    exact horsStep_disj_subst _ _ rfl phiW (List.mem_map.mpr (Exists.intro rl
      (And.intro (List.mem_filter.mpr (And.intro hrl hmatD)) rfl)))
  have hcov : forall r, Membership.mem rl.dst r -> forall x, r.hasVar x ->
      Exists (fun pr : Prod Bool Nat => ruleVarEnv rl.lhs x = some pr /\
        (forall p, Membership.mem (tupleParams lf pr.1 pr.2 x.order) p ->
          Membership.mem (waitHORSRule lf extA par).params p) /\
        waitPhi lf ts ps { isY := pr.1, argIdx := pr.2, comp := .basic } = encRawBasic lf (sigma x) /\
        forall sb, Membership.mem (sigmaBar lf x.order) sb ->
          waitPhi lf ts ps { isY := pr.1, argIdx := pr.2, comp := .wait sb } =
            encRawWait lf (sigma x) sb) := by
    intro r hr x hx
    match ruleVarEnv_deep_spec lf hwf hl hfl.1.1 hfl.1.2 hfl.2 rfl hParOrd hExtOrd hr hx with
    | Exists.intro pr (And.intro henv (And.intro hmem hbr)) =>
        have hwp := waitPhi_at lf ts ps
        refine Exists.intro pr (And.intro henv (And.intro hmem ?_))
        cases hbr with
        | inl hF =>
            match hF with
            | And.intro hpr1 (Exists.intro hj hget) =>
                have htsJ : ts[pr.2]'(by dsimp only [ts]; rw [list_map_length]; exact hj) = sigma x := by
                  dsimp only [ts]; rw [List.getElem_map, hget, Term.subst_var]
                rw [hpr1]
                have h0 := hwp.1 pr.2 (by dsimp only [ts]; rw [list_map_length]; exact hj)
                rw [htsJ] at h0; exact And.intro h0.1 (fun sb _ => h0.2 sb)
        | inr hT =>
            match hT with
            | And.intro hpr1 (Exists.intro hi hget) =>
                have hpsLen : ps.length =
                    (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).length := by
                  dsimp only [ps]
                  rw [List.length_append, List.length_append, List.length_append, List.length_append,
                    List.length_singleton, List.length_singleton, list_map_length, list_map_length]
                have hpi : pr.2 < ps.length := by rw [hpsLen]; exact hi
                have hpsI : ps[pr.2]'hpi = sigma x := by
                  have hpsEq : ps = (leftArgs ++ [Term.app lookRoot lookArgs] ++ rightArgs).map
                      (Term.subst sigma) := by
                    dsimp only [ps, ts]
                    rw [List.map_append, List.map_append, List.map_cons, List.map_nil, Term.subst_app]
                  have hg := congrArg (fun l => l[pr.2]?) hpsEq
                  rw [List.getElem?_eq_getElem hpi, List.getElem?_map,
                    List.getElem?_eq_getElem hi, Option.map_some, hget, Term.subst_var,
                    Option.some.injEq] at hg
                  exact hg
                rw [hpr1]
                have h0 := hwp.2 pr.2 hpi
                rw [hpsI] at h0; exact And.intro h0.1 (fun sb _ => h0.2 sb)
  have hrhsEq := encRuleRhs_subst_gtrees_of lf rl hwf (waitHORSRule lf extA par).params hndW wArgs
    (waitPhi lf ts ps) hrelW sigma hgs hcov U' hrelU
  have hstep5 : HORSStep G ((), substApp phiW (encRuleRhs lf rl))
      (U'.map (fun u => ((), encHORS lf u))) := by
    dsimp only [phiW]; rw [hrhsEq]
    have hlenU := horsStep_conj_of_eq (G := G) rl.dst.length (U'.map (encHORS lf))
      (by rw [list_map_length, ListRel.length_eq hrelU])
    rw [List.map_map] at hlenU; exact hlenU
  refine .step hstep1 (fun c1 hc1 => ?_); rw [List.mem_singleton.mp hc1]
  refine .step hstep2 (fun c2 hc2 => ?_); rw [List.mem_singleton.mp hc2]
  refine .step hstep3 (fun c3 hc3 => ?_); rw [List.mem_singleton.mp hc3]
  refine .step hstep4 (fun c4 hc4 => ?_); rw [List.mem_singleton.mp hc4]
  refine .step hstep5 (fun c5 hc5 => ?_)
  match List.mem_map.mp hc5 with
  | Exists.intro u (And.intro hu hcu) => subst hcu; exact ih u hu

/-- Helper: forward inductive transfer from `LocFreeIndPreStar lf` to `HORSIndPreStar`. -/
private theorem step3_forward_ind {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf)
    (target : GTree lf.sym -> Prop) :
    forall {t : GTree lf.sym}, LocFreeIndPreStar lf target t ->
      HORSIndPreStar (aotpsToAHORS lf hflat hpos)
        (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
        ((), encHORS lf t) := by
  intro t hind; induction hind with
  | @base t0 ht0 => exact .base (Exists.intro t0 (And.intro rfl ht0))
  | @step _ U hstep _ ih =>
      match hstep with
      | Exists.intro rl (And.intro hrl (Exists.intro sigma
          (And.intro hgs (And.intro ht (Exists.intro U' (And.intro hUeq hrelU)))))) =>
          subst hUeq
          cases hl : rl.lhs with
          | shallow a args =>
              exact step3_fwd_shallow lf hflat hpos target hrl hgs hl ht hrelU ih
          | deep b leftArgs lookRoot lookArgs rightArgs =>
              exact step3_fwd_deep lf hflat hpos target hrl hgs hl ht hrelU ih

/-- Helper: backward shallow rule branch for `step3_backward_depth`. -/
private theorem step3_bwd_shallow {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf)
    (target : GTree lf.sym -> Prop) {t : GTree lf.sym} {a : Sigma} {ps : List (Term Sigma OVar)}
    (htC : t.term = .app a ps) (hpsW : forall u, Membership.mem ps u -> u.WellArity lf.sym.rank)
    (hpsG : forall u, Membership.mem ps u -> u.Ground)
    (hndB : ((baseHORSRule lf { sym := a, childOrds := ps.map (termOrder lf.sym) }).params.map Prod.fst).Nodup)
    (hrelB : ListRel (fun v x => x = basePhi lf ps v)
      ((baseHORSRule lf { sym := a, childOrds := ps.map (termOrder lf.sym) }).params.map Prod.fst)
      (encRawTupleList lf ps))
    {k2 d : Nat} (hk2 : k2 <= d) {rl : LocFreeRule lf.sym}
    (hrlf : Membership.mem (lf.rules.filter
      (rlMatchesShallow lf { sym := a, childOrds := ps.map (termOrder lf.sym) })) rl)
    (hpre2 : HORSDepthPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
      k2 ((), substApp (bindParams ((baseHORSRule lf
        { sym := a, childOrds := ps.map (termOrder lf.sym) }).params.map Prod.fst)
        (encRawTupleList lf ps)) (encRuleRhs lf rl)))
    (ih : forall k, k <= d -> forall u, HORSDepthPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
      k ((), encHORS lf u) -> LocFreeIndPreStar lf target u) :
    LocFreeIndPreStar lf target t := by
  rw [List.mem_filter] at hrlf
  have hwf := lf.rules_wf rl hrlf.1; have hfl := hflat rl hrlf.1
  have hsnd := ruleSubst_sound_shallow lf hwf hfl hpsW hpsG hrlf.2
  let sigma := ruleSubst rl.lhs ps []
  have hgs : GroundSubstOn lf.sym rl.lhs.toTerm.hasVar sigma := hsnd.1
  let U := substGTrees sigma rl.dst hwf.2.1 (fun r hr x hx => by
    have hxL := hwf.2.2.2.1 r hr x hx; exact And.intro (hgs x hxL).1 (hgs x hxL).2.2)
  have hrelU := substGTrees_rel sigma rl.dst hwf.2.1 (fun r hr x hx => by
    have hxL := hwf.2.2.2.1 r hr x hx; exact And.intro (hgs x hxL).1 (hgs x hxL).2.2)
  have hrhsEq := encRuleRhs_subst_gtrees_of lf rl hwf
    (baseHORSRule lf { sym := a, childOrds := ps.map (termOrder lf.sym) }).params hndB
    (encRawTupleList lf ps) (basePhi lf ps) hrelB sigma hgs hsnd.2.2 U hrelU
  rw [hrhsEq] at hpre2
  cases hpre2 with
  | base ht => exact False.elim (horsTarget_ne_head rfl (fun _ h => by cases h) ht)
  | @step k3 _ Next3 hs3 hnext3 =>
      have hk3 : k3 <= d := Nat.le_trans (Nat.le_succ k3) hk2
      have hN3 := horsStep_conj_inv hs3
      have hstepLF : LocFreeStep lf t U := Exists.intro rl (And.intro hrlf.1
        (Exists.intro sigma (And.intro hgs (And.intro (htC.trans hsnd.2.1)
          (Exists.intro U (And.intro rfl hrelU))))))
      refine .step hstepLF (fun u hu => ih k3 hk3 u (hnext3 _ ?_))
      rw [hN3, List.map_map]; exact List.mem_map.mpr (Exists.intro u (And.intro hu rfl))

/-- Helper: backward deep rule branch for `step3_backward_depth`. -/
private theorem step3_bwd_deep {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf)
    (target : GTree lf.sym -> Prop) {t : GTree lf.sym} {a : Sigma} {ps : List (Term Sigma OVar)}
    (htC : t.term = .app a ps) (hpsW : forall u, Membership.mem ps u -> u.WellArity lf.sym.rank)
    (hpsG : forall u, Membership.mem ps u -> u.Ground)
    (hext : Membership.mem (allExtLetters lf) { sym := a, childOrds := ps.map (termOrder lf.sym) })
    (hndB : ((baseHORSRule lf { sym := a, childOrds := ps.map (termOrder lf.sym) }).params.map Prod.fst).Nodup)
    (hrelB : ListRel (fun v x => x = basePhi lf ps v)
      ((baseHORSRule lf { sym := a, childOrds := ps.map (termOrder lf.sym) }).params.map Prod.fst)
      (encRawTupleList lf ps))
    {k2 d : Nat} (hk2 : k2 <= d) {pr : Prod Nat Nat}
    (hpr : Membership.mem (listWithIdx 0 (ps.map (termOrder lf.sym))) pr)
    (hpre2 : HORSDepthPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g)) k2
      ((), substApp (bindParams ((baseHORSRule lf
        { sym := a, childOrds := ps.map (termOrder lf.sym) }).params.map Prod.fst)
        (encRawTupleList lf ps))
        (appL (.var { isY := false, argIdx := pr.1, comp := (.wait
          { ext := { sym := a, childOrds := ps.map (termOrder lf.sym) }, iHat := pr.1 }) })
          (((listWithIdx 0 (ps.map (termOrder lf.sym))).filter (fun q => decide (pr.2 < q.2))).flatMap
            (fun q => (tupleParams lf false q.1 q.2).map (fun p => AppTerm.var p.1))))))
    (ih : forall k, k <= d -> forall u, HORSDepthPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
      k ((), encHORS lf u) -> LocFreeIndPreStar lf target u) :
    LocFreeIndPreStar lf target t := by
  let ext : ExtLetter Sigma := { sym := a, childOrds := ps.map (termOrder lf.sym) }
  match (mem_listWithIdx_iff 0 ext.childOrds pr.1 pr.2).mp hpr with
  | Exists.intro i (Exists.intro hi (And.intro hpi hget)) =>
      simp only [Nat.zero_add] at hpi
      have hiP : pr.1 < ps.length := by
        dsimp only [ext] at hi; rw [list_map_length] at hi; rw [hpi]; exact hi
      have hpsPrW := hpsW _ (List.getElem_mem hiP)
      have hpsPrG := hpsG _ (List.getElem_mem hiP)
      cases hpsC : ps[pr.1]'hiP with
      | var _ => unfold Term.Ground at hpsPrG; rw [hpsC] at hpsPrG; simp at hpsPrG
      | app b ts =>
          rw [hpsC] at hpsPrW hpsPrG
          have htsW : forall u, Membership.mem ts u -> u.WellArity lf.sym.rank := by
            cases hpsPrW with | app _ hsub => exact hsub
          have htsG : forall u, Membership.mem ts u -> u.Ground := by
            unfold Term.Ground at hpsPrG; rw [Term.varList_app, List.flatMap_eq_nil_iff] at hpsPrG
            exact hpsPrG
          let extB : ExtLetter Sigma := { sym := b, childOrds := ts.map (termOrder lf.sym) }
          let par : SigmaBar Sigma := { ext := ext, iHat := pr.1 }
          have hordPr : pr.2 = lf.sym.ord b := by
            have h0 : ext.childOrds[pr.1]'(by dsimp only [ext]; rw [list_map_length]; exact hiP) =
                ext.childOrds[i]'hi := by congr 1
            have hget' := h0.trans hget
            dsimp only [ext] at hget'; rw [List.getElem_map, hpsC, termOrder] at hget'
            exact hget'.symm
          let gtIdxs := (listWithIdx 0 ext.childOrds).filter (fun q => decide (pr.2 < q.2))
          let gtVars := gtIdxs.flatMap (fun q =>
            (tupleParams lf false q.1 q.2).map (fun p => AppTerm.var p.1))
          have hwaitMem : Membership.mem ((baseHORSRule lf ext).params.map Prod.fst)
              { isY := false, argIdx := pr.1, comp := .wait par } := by
            have hgetP' : par.ext.childOrds[par.iHat]'(by
                dsimp only [par, ext]; rw [list_map_length]; exact hiP) = pr.2 := by
              dsimp only [par, ext]; rw [List.getElem_map, hpsC, termOrder, hordPr]
            have hsb := (mem_sigmaBar_iff lf pr.2 par).mpr (And.intro
              ((mem_allExtLetters_iff lf ext).mp hext) (Exists.intro _ hgetP'))
            dsimp only [baseHORSRule]
            exact List.mem_map.mpr (Exists.intro (_, alphaGt lf ext pr.2)
              (And.intro (List.mem_flatMap.mpr (Exists.intro pr (And.intro hpr
                (List.mem_cons_of_mem _ (List.mem_map.mpr (Exists.intro par (And.intro hsb rfl))))))) rfl))
          have hgtSub : forall m, Membership.mem gtVars m ->
              substApp (bindParams ((baseHORSRule lf ext).params.map Prod.fst)
                (encRawTupleList lf ps)) m = substApp (basePhi lf ps) m := by
            intro m hm
            match List.mem_flatMap.mp hm with
            | Exists.intro q (And.intro hq hqp) =>
                match List.mem_map.mp hqp with
                | Exists.intro p (And.intro hp hmp) =>
                    subst hmp; dsimp only [substApp]
                    exact bindParams_of_listRel (basePhi lf ps) hndB hrelB p.1 (List.mem_map.mpr
                      (Exists.intro p (And.intro (List.mem_flatMap.mpr
                        (Exists.intro q (And.intro (List.mem_filter.mp hq).1 hp))) rfl)))
          have htgtEq : substApp (bindParams ((baseHORSRule lf ext).params.map Prod.fst)
                (encRawTupleList lf ps))
                (appL (.var { isY := false, argIdx := pr.1, comp := .wait par }) gtVars) =
              appL (.nonTerm (.wait extB par))
                (encRawTupleList lf ts ++ gtVars.map (substApp (basePhi lf ps))) := by
            rw [substApp_appL, substApp, bindParams_of_listRel (basePhi lf ps) hndB hrelB _ hwaitMem,
              (basePhi_at lf ps pr.1 hiP).2 par, hpsC, encRawWait_app, appL_append,
              List.map_congr_left hgtSub]
          rw [htgtEq] at hpre2
          cases hpre2 with
          | base ht => exact False.elim (horsTarget_ne_head rfl (fun _ h => by cases h) ht)
          | @step k3 _ Next3 hs3 hnext3 =>
              have hk3 : k3 <= d := Nat.le_trans (Nat.le_succ k3) hk2
              match horsStep_nonTerm_inv hs3 with
              | Exists.intro rl3 (And.intro hrl3 (And.intro hnt3 (And.intro _ hN3))) =>
                  have hrlEq3 : rl3 = waitHORSRule lf extB par :=
                    (aotpsHORSRules_mem_inv lf hrl3).2 extB par hnt3
                  subst hrlEq3
                  have hextB : Membership.mem (allExtLetters lf) extB :=
                    (mem_allExtLetters_iff lf extB).mpr (ext_isValid_of_subterm lf hpos hpsPrW hpsPrG)
                  have hparMem : Membership.mem (sigmaBar lf (lf.sym.ord b)) par := by
                    refine (mem_sigmaBar_iff lf (lf.sym.ord b) par).mpr (And.intro
                      ((mem_allExtLetters_iff lf ext).mp hext) (Exists.intro (by
                        dsimp only [par, ext]; rw [list_map_length]; exact hiP) ?_))
                    dsimp only [par, ext]; rw [List.getElem_map, hpsC]; rfl
                  have hndW := (waitHORSRule_wf lf hflat extB par hparMem).1
                  have hordSub : (fun q : Prod Nat Nat => decide (pr.2 < q.2)) =
                      (fun q : Prod Nat Nat => decide (lf.sym.ord extB.sym < q.2)) := by
                    funext q; rw [hordPr]
                  have hrelW : ListRel (fun v x => x = waitPhi lf ts ps v)
                      ((waitHORSRule lf extB par).params.map Prod.fst)
                      (encRawTupleList lf ts ++ gtVars.map (substApp (basePhi lf ps))) := by
                    dsimp only [waitHORSRule]; rw [List.map_append]
                    refine listRel_append
                      (tupleParams_listRel_indexed lf false (waitPhi lf ts ps) 0 ts
                        (waitPhi_at lf ts ps).1)
                      (by dsimp only [gtVars, gtIdxs]; rw [hordSub]
                          exact tupleParams_listRel_yVars lf ts ps _)
                  have hpre3 := hnext3 _ (by rw [hN3]; exact List.mem_singleton.mpr rfl)
                  cases hpre3 with
                  | base ht => exact False.elim (by
                      dsimp only [waitHORSRule] at ht
                      rw [substApp_appL, substApp] at ht
                      exact horsTarget_ne_head rfl (fun _ h => by cases h) ht)
                  | @step k4 _ Next4 hs4 hnext4 =>
                      have hk4 : k4 <= d := Nat.le_trans (Nat.le_succ k4) hk3
                      dsimp only [waitHORSRule] at hs4; rw [substApp_appL, substApp] at hs4
                      match horsStep_disj_inv hs4 with
                      | Exists.intro tgt2 (And.intro htgt2 hN4) =>
                          have hpre4 := hnext4 _ (by rw [hN4]; exact List.mem_singleton.mpr rfl)
                          rw [List.mem_map] at htgt2
                          match htgt2 with
                          | Exists.intro m2 (And.intro hm2 hm2Eq) =>
                              match List.mem_map.mp hm2 with
                              | Exists.intro rl (And.intro hrlf hme2) =>
                                  subst hme2; rw [List.mem_filter] at hrlf
                                  have hwf := lf.rules_wf rl hrlf.1; have hfl := hflat rl hrlf.1
                                  have hsnd := ruleSubst_sound_deep lf hwf hfl hiP hpsC
                                    htsW htsG hpsW hpsG hrlf.2
                                  let sigma := ruleSubst rl.lhs ts ps
                                  have hgs : GroundSubstOn lf.sym rl.lhs.toTerm.hasVar sigma := hsnd.1
                                  let U := substGTrees sigma rl.dst hwf.2.1 (fun r hr x hx => by
                                    have hxL := hwf.2.2.2.1 r hr x hx
                                    exact And.intro (hgs x hxL).1 (hgs x hxL).2.2)
                                  have hrelU := substGTrees_rel sigma rl.dst hwf.2.1 (fun r hr x hx => by
    have hxL := hwf.2.2.2.1 r hr x hx; exact And.intro (hgs x hxL).1 (hgs x hxL).2.2)
                                  have hrhsEq := encRuleRhs_subst_gtrees_of lf rl hwf
                                    (waitHORSRule lf extB par).params hndW
                                    (encRawTupleList lf ts ++ gtVars.map (substApp (basePhi lf ps)))
                                    (waitPhi lf ts ps) hrelW sigma hgs hsnd.2.2 U hrelU
                                  have htgtEq2 : tgt2 =
                                      appL (.const (.conj rl.dst.length)) (U.map (encHORS lf)) := by
                                    rw [<- hm2Eq]; exact hrhsEq
                                  rw [htgtEq2] at hpre4
                                  cases hpre4 with
                                  | base ht =>
                                      exact False.elim (horsTarget_ne_head rfl (fun _ h => by cases h) ht)
                                  | @step k5 _ Next5 hs5 hnext5 =>
                                      have hk5 : k5 <= d := Nat.le_trans (Nat.le_succ k5) hk4
                                      have hN5 := horsStep_conj_inv hs5
                                      have hstepLF : LocFreeStep lf t U := Exists.intro rl (And.intro hrlf.1
                                        (Exists.intro sigma (And.intro hgs
                                          (And.intro (htC.trans hsnd.2.1) (Exists.intro U (And.intro rfl hrelU))))))
                                      refine .step hstepLF (fun u hu => ih k5 hk5 u (hnext5 _ ?_))
                                      rw [hN5, List.map_map]
                                      exact List.mem_map.mpr (Exists.intro u (And.intro hu rfl))

/-- Helper: backward depth-indexed simulation from `HORSDepthPreStar` to `LocFreeIndPreStar`. -/
private theorem step3_backward_depth {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf)
    (target : GTree lf.sym -> Prop) :
    forall (d k : Nat), k <= d -> forall t : GTree lf.sym,
      HORSDepthPreStar (aotpsToAHORS lf hflat hpos)
        (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
        k ((), encHORS lf t) ->
      LocFreeIndPreStar lf target t := by
  intro d; induction d with
  | zero =>
      intro k hk t hpre
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
      cases hpre with
      | base ht =>
          match ht with
          | Exists.intro g (And.intro hcg hg) =>
              have heq := encHORS_inj lf (congrArg Prod.snd hcg); subst heq; exact .base hg
  | succ d ih =>
      intro k hk t hpre
      cases hpre with
      | base ht =>
          match ht with
          | Exists.intro g (And.intro hcg hg) =>
              have heq := encHORS_inj lf (congrArg Prod.snd hcg); subst heq; exact .base hg
      | @step k1 _ Next1 hs1 hnext1 =>
          have hk1 : k1 <= d := Nat.le_of_succ_le_succ hk
          have htW := t.wellArity; have htG := t.ground
          cases htC : t.term with
          | var _ => unfold Term.Ground at htG; rw [htC] at htG; simp at htG
          | app a ps =>
              rw [htC] at htW htG
              have hpsW : forall u, Membership.mem ps u -> u.WellArity lf.sym.rank := by
                cases htW with | app _ hsub => exact hsub
              have hpsG : forall u, Membership.mem ps u -> u.Ground := by
                unfold Term.Ground at htG; rw [Term.varList_app, List.flatMap_eq_nil_iff] at htG
                exact htG
              let ext : ExtLetter Sigma := { sym := a, childOrds := ps.map (termOrder lf.sym) }
              have hext : Membership.mem (allExtLetters lf) ext :=
                (mem_allExtLetters_iff lf ext).mpr (ext_isValid_of_gtree lf hpos htC)
              have hs1' : HORSStep (aotpsToAHORS lf hflat hpos)
                  ((), appL (.nonTerm (.base ext)) (encRawTupleList lf ps)) Next1 := by
                have he : encHORS lf t = appL (.nonTerm (.base ext)) (encRawTupleList lf ps) := by
                  dsimp only [encHORS]; rw [htC, encRawBasic_app]
                rw [<- he]; exact hs1
              match horsStep_nonTerm_inv hs1' with
              | Exists.intro rl1 (And.intro hrl1 (And.intro hnt1 (And.intro _ hN1))) =>
                  have hrlEq1 : rl1 = baseHORSRule lf ext := (aotpsHORSRules_mem_inv lf hrl1).1 ext hnt1
                  subst hrlEq1
                  have hndB := (baseHORSRule_wf lf hflat ext hext).1
                  have hrelB := tupleParams_listRel_indexed lf false (basePhi lf ps) 0 ps (basePhi_at lf ps)
                  have hpre1 := hnext1 _ (by rw [hN1]; exact List.mem_singleton.mpr rfl)
                  cases hpre1 with
                  | base ht =>
                      exact False.elim (by
                        dsimp only [baseHORSRule] at ht; rw [substApp_appL, substApp] at ht
                        exact horsTarget_ne_head (head := .const (.disj _)) rfl (fun _ h => by cases h) ht)
                  | @step k2 _ Next2 hs2 hnext2 =>
                      have hk2 : k2 <= d := Nat.le_trans (Nat.le_succ k2) hk1
                      dsimp only [baseHORSRule] at hs2; rw [substApp_appL, substApp] at hs2
                      match horsStep_disj_inv hs2 with
                      | Exists.intro tgt1 (And.intro htgt1 hN2) =>
                          have hpre2 := hnext2 _ (by rw [hN2]; exact List.mem_singleton.mpr rfl)
                          rw [List.mem_map] at htgt1
                          match htgt1 with
                          | Exists.intro m0 (And.intro hm0 hm0Eq) =>
                              subst hm0Eq
                              cases List.mem_append.mp hm0 with
                              | inl hmR =>
                                  match List.mem_map.mp hmR with
                                  | Exists.intro rl (And.intro hrlf hme) =>
                                      subst hme
                                      exact step3_bwd_shallow lf hflat hpos target htC hpsW hpsG
                                        hndB hrelB hk2 hrlf hpre2 ih
                              | inr hmD =>
                                  match List.mem_map.mp hmD with
                                  | Exists.intro pr (And.intro hpr hme) =>
                                      subst hme
                                      exact step3_bwd_deep lf hflat hpos target htC hpsW hpsG
                                        hext hndB hrelB hk2 hpr hpre2 ih

/-- Appendix E Step 3 equivalence between a flat positive-order `LocFreeAOTPS` and `aotpsToAHORS`. -/
theorem step3_locFree_to_ahors {Sigma : Type} [FinAlpha Sigma] [DecidableEq Sigma]
    (lf : LocFreeAOTPS Sigma) (hflat : LocFreeIsFlat lf) (hpos : LocFreeOrderPositive lf)
    (target : GTree lf.sym -> Prop) (t : GTree lf.sym) :
    HORSPreStar (aotpsToAHORS lf hflat hpos)
      (fun c => Exists (fun g : GTree lf.sym => c = ((), encHORS lf g) /\ target g))
      ((), encHORS lf t) <->
    LocFreePreStar lf target t := by
  constructor
  . intro hpre
    match horsIndPreStar_iff_depth.mp (horsPreStar_iff_ind.mp hpre) with
    | Exists.intro d hd =>
        exact locFreePreStar_iff_ind.mpr
          (step3_backward_depth lf hflat hpos target d d (Nat.le_refl d) t hd)
  . intro hpre
    exact horsPreStar_iff_ind.mpr
      (step3_forward_ind lf hflat hpos target (locFreePreStar_iff_ind.mp hpre))

/-- End-to-end Appendix E Steps 1-3 equivalence (`Theorem 16`): every positive-order AOTPS
    compiles into a well-typed order-`n` alternating HORS preserving `Pre*` reachability. -/
theorem thm16_aotps_to_ahors_equiv {Sigma P : Type}
    [FinAlpha Sigma] [DecidableEq Sigma] [FinAlpha P] [DecidableEq P]
    (sys : AOTPS Sigma P) (hn : 1 <= sys.orderBound)
    (hpos : forall a : Sigma, 1 <= sys.sym.ord a)
    (hvarPos : forall rl, Membership.mem sys.rules rl ->
      forall x, rl.lhs.toTerm.hasVar x -> 1 <= x.order) :
    let _ := instFinAlphaFlatSym sys
    let fSys := flatSys sys
    let hvarPosF := flatSys_var_minOrd sys 1 hpos hvarPos
    let eSys := elimDeepVarSys fSys 1 hvarPosF
    let hflatE := elimDeepVarSys_isFlat fSys 1 hvarPosF (flatSys_isFlat sys)
    let lf := locFreeSys eSys 1 hflatE
    let G := aotpsToAHORS lf (locFreeSys_isFlat eSys 1 hflatE)
      (locFreeSys_orderPositive eSys hflatE hn
        (elimDeepVarSys_ord_min fSys 1 hvarPosF (fun s => hpos s.root))
        (elimDeepVarSys_var_min fSys 1 hvarPosF))
    G.orderBound = sys.orderBound /\
    1 <= G.orderBound /\
    (forall nt, (G.ntTy nt).level <= sys.orderBound) /\
    (forall (target : AOTPSConfig sys.sym P -> Prop) (p : P) (t : GTree sys.sym),
      HORSPreStar G
        (fun c => Exists (fun d =>
          c = ((), encHORS lf (encLocFreeTree eSys.sym
            (encElimDeepVarCfg fSys 1 hvarPosF (encFlatCfg sys d)))) /\
          target d))
        ((), encHORS lf (encLocFreeTree eSys.sym
          (encElimDeepVarCfg fSys 1 hvarPosF (encFlatCfg sys (p, t))))) <->
      PreStar sys target (p, t)) := by
  intro _ fSys hvarPosF eSys hflatE lf G
  have h1 := thm16_flattening sys
  have h2 := step2_elimDeepVar_and_locFree fSys (flatSys_isFlat sys) hn
    (fun s => hpos s.root) hvarPosF
  refine And.intro rfl (And.intro G.level_pos (And.intro (fun nt => G.nt_level_le nt)
    (fun target p t => ?_)))
  have h3 := step3_locFree_to_ahors lf (locFreeSys_isFlat eSys 1 hflatE)
    (locFreeSys_orderPositive eSys hflatE hn
      (elimDeepVarSys_ord_min fSys 1 hvarPosF (fun s => hpos s.root))
      (elimDeepVarSys_var_min fSys 1 hvarPosF))
    (fun g => Exists (fun c1 => g = encLocFreeTree eSys.sym
      (encElimDeepVarCfg fSys 1 hvarPosF c1) /\
      Exists (fun d => c1 = encFlatCfg sys d /\ target d)))
    (encLocFreeTree eSys.sym (encElimDeepVarCfg fSys 1 hvarPosF (encFlatCfg sys (p, t))))
  have hpred1 : (fun c : HORSConfig (LocFreeSym _ _) => Exists (fun g =>
      c = ((), encHORS lf g) /\ Exists (fun c1 =>
        g = encLocFreeTree eSys.sym (encElimDeepVarCfg fSys 1 hvarPosF c1) /\
        Exists (fun d => c1 = encFlatCfg sys d /\ target d)))) =
      (fun c : HORSConfig (LocFreeSym _ _) => Exists (fun d =>
        c = ((), encHORS lf (encLocFreeTree eSys.sym
          (encElimDeepVarCfg fSys 1 hvarPosF (encFlatCfg sys d)))) /\
        target d)) := by
    funext c; apply propext; constructor
    . intro h; match h with
      | Exists.intro _ (And.intro hc (Exists.intro _ (And.intro hg
          (Exists.intro d (And.intro hd htd))))) =>
          subst hg; subst hd; exact Exists.intro d (And.intro hc htd)
    . intro h; match h with
      | Exists.intro d (And.intro hc htd) =>
          exact Exists.intro _ (And.intro hc (Exists.intro _ (And.intro rfl
            (Exists.intro d (And.intro rfl htd)))))
  rw [hpred1] at h3
  have h2' := h2.2.2.2.2 (fun c1 => Exists (fun d => c1 = encFlatCfg sys d /\ target d))
    p (encFlatTree sys t)
  have h1' := h1.2.2.2.2.2.2 target p t
  exact h3.trans (h2'.trans h1')

end PNP.ClementePSW15
