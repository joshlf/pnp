/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ErkensLaveaux21ANPMAConstructionCore

/-!
# Erkens and Laveaux (2021) Module 4b: ANPMA Correctness, Redundancy, Witnesses, and Master Atlas

Lean-core-only formalization (zero external library dependencies) completing Section 5 (`Lem. 5.2` -
`Cor. 5.6`, `Def. 5.6`, `Fig. 5`, `Fig. 6` / `Ex. 5.9`) and bundling the full paper atlas for Rick
Erkens and Maurice Laveaux, *"Adaptive Non-linear Pattern Matching Automata"* (*Logical Methods in
Computer Science*, Vol. 17, Issue 4, 21:1-21:31, Dec. 2021, `doi:10.46298/lmcs-17(4:21)2021`,
`arXiv:2011.13752`), building directly on `PNP.ErkensLaveaux21ANPMAConstructionCore`.

## Main Results

1. **ANPMA Reachability, Invariants, and Correctness (`Lem. 5.2` - `Cor. 5.6`):**
   - `ANPMAStep`, `ANPMAReachesState`, `ANPMATreeWellFormed`, `lem5_2_anpma_proper_construction`,
     `lem5_3_anpma_invariants`, `lem5_4_anpma_uniquestate`, `thm5_5_correctness_anpma`,
     `validANPMANode_depth_le`, `anpmaMatchFirstSelect`, `ANPMATreeTwoPhase`, and
     `cor5_6_anpma_termination_and_two_phase`.
2. **ANPMA Redundancy Predicates (`Def. 5.6`) and Explicit Scope Boundary (`Conj. 5.10`):**
   - `ANPMAStateDead`, `ANPMAStateFunRedundant`, `ANPMAStateBotRedundant`, `ANPMAStateEqRedundant`,
     and `ANPMAStateNeqRedundant`.
   - **Explicit Non-Inclusion of Conjecture 5.10 (`RemoveRedundancies`):** Section 5.2 of the paper
     leaves the existence of a general optimal `RemoveRedundancies` procedure as an open conjecture
     (`Conj. 5.10`, even noting the problem might be undecidable in general). Accordingly, `Conj. 5.10`
     is intentionally omitted from this formalization rather than postulated.
3. **Worked Witnesses and Master Paper Atlas (`Fig. 5`, `Fig. 6` / `Ex. 5.9`, Ancestor-`bot` Guard):**
   - `fig5_anpma_worked_witness`: constructs the exact 12-state ANPMA of `Fig. 5` for
     `L = {f(x, x), f(a, b)}` (`3` match states, `3` consistency states, `6` final states), verifies
     concrete evaluations, empty-root and non-matching guards, consistency-first selector sensitivity,
     and proves the grey `{1, 2}` state under `f(a, b)` satisfies `ANPMAStateNeqRedundant`.
   - `fig6_interleaving_depth_reduction`: constructs the pruned `Fig. 6` (`Ex. 5.9`) ANPMA for the
     five idempotence/absorption patterns, proves semantic soundness and completeness on all
     well-arity terms via `termSubterm?_ne_strict_descendant`, and certifies strict evaluation-depth
     reduction (`2 < 4`) on `f(a, a)` compared to two-phase match-then-consistency evaluation.
   - `ancestor_bot_pruning_witness`: certifies that an ancestor `bot` edge preserves `BotNoHead` and
     correctly prevents false matches on patterns requiring a forbidden head symbol at or below `p`,
     while retaining valid variable-prefix patterns.
   - `erkensLaveaux21_atlas`: master theorem bundling the main results of Sections 2-5 across the
     full formalization.
-/

set_option autoImplicit false

namespace PNP.ErkensLaveaux21

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 4: ANPMA Reachability, Invariants, and Correctness (`Lem. 5.2` - `Cor. 5.6`) -/

/-- Single deterministic evaluation step `ANPMAStep M t s s'` of `matchANPMAFrom`. -/
def ANPMAStep {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (M : ANPMA F V I) (t : Term F W) (s s' : Nat) : Prop :=
  match M.states[s]? with
  | some (.matchSt pos edges botT) =>
      match termHeadFun? t pos with
      | some f =>
          match assocLookup edges f with
          | some tgt => s' = tgt
          | none => botT = some s'
      | none => botT = some s'
  | some (.consSt pr eqT neqT) =>
      if termSubtermEqB t pr.fst pr.snd then s' = eqT else s' = neqT
  | _ => False

/-- Determinism of `ANPMAStep`. -/
theorem anpmaStep_det {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} {t : Term F W} {s s1 s2 : Nat}
    (h1 : ANPMAStep M t s s1) (h2 : ANPMAStep M t s s2) : s1 = s2 := by
  unfold ANPMAStep at h1 h2
  cases hst : M.states[s]? with
  | none => simp only [hst] at h1
  | some st =>
    simp only [hst] at h1 h2
    cases st with
    | finalSt _ => exact False.elim h1
    | matchSt pos edges botT =>
      cases hhd : termHeadFun? t pos with
      | none => simp only [hhd] at h1 h2; exact Option.some.inj (h1.symm.trans h2)
      | some f =>
        simp only [hhd] at h1 h2
        cases hlu : assocLookup edges f with
        | some tgt => simp only [hlu] at h1 h2; exact h1.trans h2.symm
        | none => simp only [hlu] at h1 h2; exact Option.some.inj (h1.symm.trans h2)
    | consSt pr eqT neqT =>
      cases hb : termSubtermEqB t pr.fst pr.snd with
      | true => simp only [hb, ite_true] at h1 h2; exact h1.trans h2.symm
      | false => simp only [hb, Bool.false_eq_true, ite_false] at h1 h2; exact h1.trans h2.symm

/-- A final state has no outgoing `ANPMAStep`. -/
theorem anpmaStep_of_final {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} {t : Term F W} {s s' : Nat} {pats : List (IndexedPattern F V I)}
    (hs : M.states[s]? = some (.finalSt pats)) (hst : ANPMAStep M t s s') : False := by
  unfold ANPMAStep at hst; simp only [hs] at hst

/-- Deterministic multi-step reachability `ANPMAReachesState M t s tgt` along `ANPMAStep`. -/
inductive ANPMAReachesState {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (M : ANPMA F V I) (t : Term F W) : Nat -> Nat -> Prop where
  -- Zero-step reflexivity.
  | refl (s : Nat) : ANPMAReachesState M t s s
  -- Single deterministic `ANPMAStep` followed by reachability.
  | step {s s' tgt : Nat} (hst : ANPMAStep M t s s') (hrest : ANPMAReachesState M t s' tgt) :
      ANPMAReachesState M t s tgt

/-- Evaluation invariance along `ANPMAReachesState`. -/
theorem matchANPMAFrom_eq_of_anpmaReachesState {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) {t : Term F W} {s tgt : Nat}
    (hr : ANPMAReachesState M t s tgt) :
    matchANPMAFrom M hord t s = matchANPMAFrom M hord t tgt := by
  induction hr with
  | refl _ => rfl
  | @step u u' _ hstep _ ih =>
    unfold matchANPMAFrom at ih |-
    unfold ANPMAStep at hstep
    cases hst : M.states[u]? with
    | none => simp only [hst] at hstep
    | some st =>
      simp only [hst] at hstep
      cases st with
      | finalSt _ => exact False.elim hstep
      | matchSt pos edges botT =>
        cases hhd : termHeadFun? t pos with
        | none =>
          simp only [hhd] at hstep; subst hstep
          rw [evalANPMAWithDepthFrom_match_head_none hord t hst hhd]; exact ih
        | some f =>
          simp only [hhd] at hstep
          cases hlu : assocLookup edges f with
          | some tgt' =>
            simp only [hlu] at hstep; subst hstep
            rw [evalANPMAWithDepthFrom_match_edge_some hord t hst hhd hlu]; exact ih
          | none =>
            simp only [hlu] at hstep; subst hstep
            rw [evalANPMAWithDepthFrom_match_edge_none hord t hst hhd hlu]; exact ih
      | consSt pr eqT neqT =>
        cases hb : termSubtermEqB t pr.fst pr.snd with
        | true =>
          simp only [hb, ite_true] at hstep; subst hstep
          rw [evalANPMAWithDepthFrom_cons_eq hord t hst hb]; exact ih
        | false =>
          simp only [hb, Bool.false_eq_true, ite_false] at hstep; subst hstep
          rw [evalANPMAWithDepthFrom_cons_neq hord t hst hb]; exact ih

/-- Uniqueness of reachable final state in any `ANPMA`. -/
theorem anpmaReachesState_unique_final {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} {t : Term F W} {s s1 s2 : Nat} {p1 p2 : List (IndexedPattern F V I)}
    (hr1 : ANPMAReachesState M t s s1) (hs1 : M.states[s1]? = some (.finalSt p1))
    (hr2 : ANPMAReachesState M t s s2) (hs2 : M.states[s2]? = some (.finalSt p2)) : s1 = s2 := by
  revert hr2
  induction hr1 with
  | refl u =>
    intro hr2
    cases hr2 with
    | refl _ => rfl
    | step hst _ => exact False.elim (anpmaStep_of_final hs1 hst)
  | step hst1 _ ih =>
    intro hr2
    cases hr2 with
    | refl _ => exact False.elim (anpmaStep_of_final hs2 hst1)
    | step hst2 hr2' =>
      have heq := anpmaStep_det hst1 hst2; subst heq; exact ih hs1 hr2'

/-- Helper: if `assocLookup xs k = none`, then `k` does not appear in `xs.map Prod.fst`. -/
theorem not_mem_map_fst_of_assocLookup_none {alpha beta : Type} [DecidableEq alpha]
    {xs : List (Prod alpha beta)} {k : alpha} (h : assocLookup xs k = none) :
    Not (Membership.mem (xs.map Prod.fst) k) := by
  induction xs with
  | nil => intro hm; cases hm
  | cons pr rest ih =>
    cases pr with | mk k0 v0 =>
      simp only [assocLookup] at h
      cases hbeq : (k == k0) with
      | true => simp only [hbeq, ite_true] at h; cases h
      | false =>
        simp only [hbeq, Bool.false_eq_true, ite_false] at h
        intro hm; simp only [List.map_cons, List.mem_cons] at hm
        cases hm with | inl heq => subst heq; simp at hbeq | inr hr => exact ih h hr

/-- Helper: every defined position of `ell` is defined in `pref` when `ell` unifies with `pref`
and no function symbol of `ell` is hidden behind a `.var` or `.bot` in `pref`. -/
theorem prefSubterm?_isSome_of_defined_no_fun_unobs {F : Type} [DecidableEq F]
    {ell : Term F Pos} {pref : PrefTerm F} {p : Pos}
    (hunif : prefUnifiesB ell pref = true)
    (hnoFun : forall q, Membership.mem (prefFringe pref) q -> termHeadFun? ell q = none)
    (hbotNone : forall q bp fs, prefSubterm? pref q = some (.bot bp fs) -> termHeadFun? ell q = none)
    (hdef : (termSubterm? ell p).isSome = true) : (prefSubterm? pref p).isSome = true := by
  induction p generalizing ell pref with
  | nil => cases pref <;> rfl
  | cons i q ih =>
    cases ell with
    | var _ => simp [termSubterm?] at hdef
    | app f ts =>
      cases pref with
      | var _ => have h0 := hnoFun [] (by simp [prefFringe]); simp [termHeadFun?, termSubterm?] at h0
      | bot bp fs => have h0 := hbotNone [] bp fs rfl; simp [termHeadFun?, termSubterm?] at h0
      | app g ps =>
        simp only [termSubterm?] at hdef
        cases hct : getChild1? ts i with
        | none => rw [hct] at hdef; cases hdef
        | some ct =>
          rw [hct] at hdef
          simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif
          have hbd := bounds_of_getChild1?_eq_some hct; rw [hunif.1.2] at hbd
          cases getChild1?_of_bounds hbd.1 hbd.2 with | intro c hc =>
            have hlist := (prefUnifiesListB_iff ts ps).mp hunif.2
            have hi2 : i - 1 < ps.length := by
              cases i with | zero => cases hc | succ m => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hbd.2
            have hi1 : i - 1 < ts.length := by rw [hunif.1.2]; exact hi2
            have hct_eq : ts[i - 1]'hi1 = ct := Option.some.inj
              ((List.getElem?_eq_getElem hi1).symm.trans (by cases i with | zero => cases hct | succ m => exact hct))
            have hc_eq : ps[i - 1]'hi2 = c := Option.some.inj
              ((List.getElem?_eq_getElem hi2).symm.trans (by cases i with | zero => cases hc | succ m => exact hc))
            have hunif_c : prefUnifiesB ct c = true := by rw [<- hct_eq, <- hc_eq]; exact hlist.2 (i - 1) hi1 hi2
            have hnoFun_c : forall r, Membership.mem (prefFringe c) r -> termHeadFun? ct r = none := by
              intro r hr
              cases (mem_prefFringe_iff c r).mp hr with | intro vp hvp =>
                have hfull := hnoFun (i :: r) ((mem_prefFringe_iff (.app g ps) (i :: r)).mpr
                  (Exists.intro vp (by simp only [prefSubterm?, hc]; exact hvp)))
                simp only [termHeadFun?, termSubterm?, hct] at hfull; exact hfull
            have hbot_c : forall r bp fs, prefSubterm? c r = some (.bot bp fs) -> termHeadFun? ct r = none := by
              intro r bp fs hb
              have hfull := hbotNone (i :: r) bp fs (by simp only [prefSubterm?, hc]; exact hb)
              simp only [termHeadFun?, termSubterm?, hct] at hfull; exact hfull
            simp only [prefSubterm?, hc]; exact ih hunif_c hnoFun_c hbot_c hdef

/-- Completeness helper: every pattern in `L` matching `t` stays active under `PrefSat pref t`
and `PairsConsistent E N t`. -/
theorem anpma_active_complete {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W]
    {L : List (IndexedPattern F V I)} {pref : PrefTerm F} {E N : List PosPair} {t : Term F W}
    (hsat : PrefSat pref t) (hEN : PairsConsistent E N t)
    {orig : IndexedPattern F V I} (hmem : Membership.mem L orig) (hmatch : TermMatches orig.1 t) :
    Membership.mem (anpmaActive (renameIndexed L) pref N) (renameTerm orig.1, orig.2) := by
  have hren := ((lem4_3_rename orig.1).2.2.2 t).mp hmatch
  have hunif := prefUnifiesB_complete (renameTerm orig.1).1 pref t hren.1 hsat
  have hcon : partConsistentWithN N (renameTerm orig.1).2 = true :=
    (partConsistentWithN_iff N (renameTerm orig.1).2).mpr (fun pr hpr hN =>
      hEN.2 pr hN ((consistentPartition_iff_forall_pair t (renameTerm orig.1).2).mp hren.2 pr hpr))
  refine List.mem_filter.mpr (And.intro ?_ (by simp only [Bool.and_eq_true]; exact And.intro hunif hcon))
  simp only [renameIndexed, List.mem_map]; exact Exists.intro orig (And.intro hmem rfl)

/-- Final-leaf soundness (`Lem. 5.3(c)`): every pattern in a valid final leaf matches `t`. -/
theorem anpma_final_leaf_sound {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {prune : Bool}
    {pref : PrefTerm F} {E N : List PosPair} {t : Term F W}
    (hroot : ANPMARootPrecond ar L) (hprops : ANPMANodeProps ar L pref N)
    (hstop : anpmaActive (renameIndexed L) pref N = [] \/
      (anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune = [] /\
       anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E = []))
    (hwt : t.WellArity ar) (hsat : PrefSat pref t) (hEN : PairsConsistent E N t)
    {orig : IndexedPattern F V I}
    (hmem : Membership.mem (anpmaFinalPats L (anpmaActive (renameIndexed L) pref N)) orig) :
    Membership.mem L orig /\ TermMatches orig.1 t := by
  have hpair := (mem_anpmaFinalPats_iff hroot.2.2 (fun r hr => (List.mem_filter.mp hr).1) orig).mp hmem
  refine And.intro hpair.1 ?_
  cases hstop with
  | inl hnil =>
    have hact_mem : Membership.mem (anpmaActive (renameIndexed L) pref N) (renameTerm orig.1, orig.2) := hpair.2
    rw [hnil] at hact_mem; cases hact_mem
  | inr hworks =>
    have hact := List.mem_filter.mp hpair.2; simp only [Bool.and_eq_true] at hact
    have hunif : prefUnifiesB (rename1 orig.1 []) pref = true := hact.2.1
    have hnoFun : forall q, Membership.mem (prefFringe pref) q -> termHeadFun? (rename1 orig.1 []) q = none := by
      intro q hq
      cases hhd : termHeadFun? (rename1 orig.1 []) q with
      | none => rfl
      | some f =>
        have hqin : Membership.mem (anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune) q := by
          unfold anpmaWorkF
          cases prune with
          | false => exact hq
          | true =>
            refine List.mem_filter.mpr (And.intro hq (List.any_eq_true.mpr
              (Exists.intro (renameTerm orig.1, orig.2)
                (And.intro hpair.2 (by dsimp only [renameTerm]; rw [hhd]; rfl)))))
        rw [hworks.1] at hqin; cases hqin
    have hbotNone : forall q bp fs, prefSubterm? pref q = some (.bot bp fs) ->
        termHeadFun? (rename1 orig.1 []) q = none :=
      fun q bp fs hb => hprops.2.2 (renameTerm orig.1, orig.2) q bp fs hpair.2 hb
    have hlin_m : TermMatches (rename1 orig.1 []) t :=
      matches_of_prefSat_of_no_fun_unobs (isPosAnnotated_isLinear (rename1_isPosAnnotated orig.1))
        (rename1_wellArity [] (hroot.2.1 orig hpair.1).2) hprops.1 hwt hsat hunif hnoFun hbotNone
    have hcon_m : ConsistentPartition t (renamePartition orig.1) := by
      refine (consistentPartition_iff_forall_pair t (renamePartition orig.1)).mpr (fun pr hpr => ?_)
      by_cases hE : Membership.mem E pr
      . exact hEN.1 pr hE
      . have hdef_ep : forall q : Pos,
            (Exists fun C => Membership.mem (renamePartition orig.1) C /\ Membership.mem C q) ->
            (prefSubterm? pref q).isSome = true := by
          intro q hq
          cases hq with | intro C hC =>
            simp only [renamePartition, List.mem_map, mem_dedupList] at hC
            cases hC.1 with | intro x hx =>
              rw [<- hx.2] at hC
              have hvar_ren := (termSubterm?_rename1_var_iff orig.1 [] q).mp
                (Exists.intro x ((mem_varPositions_iff orig.1 x q).mp hC.2))
              exact prefSubterm?_isSome_of_defined_no_fun_unobs hunif hnoFun hbotNone (by rw [hvar_ren]; rfl)
        cases mem_partitionPairs_iff.mp hpr with | intro C hC =>
          have hpin : Membership.mem (anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E) pr :=
            mem_anpmaWorkC_iff.mpr (And.intro
              (Exists.intro (renameTerm orig.1, orig.2) (And.intro hpair.2 hpr))
              (And.intro (hdef_ep pr.fst (Exists.intro C (And.intro hC.1 hC.2.1)))
                (And.intro (hdef_ep pr.snd (Exists.intro C (And.intro hC.1 hC.2.2))) hE)))
          rw [hworks.2] at hpin; cases hpin
    exact ((lem4_3_rename orig.1).2.2.2 t).mpr (And.intro hlin_m hcon_m)

/-- Invariant preservation along any `ANPMAReachesState` path (`Lem. 5.3` core). -/
theorem anpma_reaches_invariants {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {prune : Bool} {M : ANPMA F V I} {t : Term F W}
    (hroot : ANPMARootPrecond ar L) (hwt : t.WellArity ar)
    {base s : Nat} (hr : ANPMAReachesState M t base s) :
    forall (tree : ANPMATree F V I) (pref : PrefTerm F) (E N : List PosPair),
      ANPMASliceMatchesTree M.states base tree ->
      ValidANPMANode ar L prune pref E N tree -> ANPMANodeProps ar L pref N ->
      PrefSat pref t -> PairsConsistent E N t ->
      Exists fun subPref : PrefTerm F => Exists fun subE : List PosPair =>
        Exists fun subN : List PosPair => Exists fun subTree : ANPMATree F V I =>
          ValidANPMANode ar L prune subPref subE subN subTree /\
          ANPMANodeProps ar L subPref subN /\
          ANPMASliceMatchesTree M.states s subTree /\
          PrefSat subPref t /\ PairsConsistent subE subN t := by
  induction hr with
  | refl _ =>
    intro tree pref E N hsl hv hprops hsat hEN
    exact Exists.intro pref (Exists.intro E (Exists.intro N (Exists.intro tree
      (And.intro hv (And.intro hprops (And.intro hsl (And.intro hsat hEN)))))))
  | @step u u' tgt hstep _ ih =>
    intro tree pref E N hsl hv hprops hsat hEN
    unfold ANPMAStep at hstep
    cases hv with
    | final_leaf _ _ _ _ =>
      have hget := getElem?_of_anpmaSlice hsl (k := 0) (by simp [compileANPMATree])
      rw [Nat.add_zero] at hget; simp only [compileANPMATree, List.getElem_cons_zero] at hget
      simp only [hget] at hstep
    | match_node _ _ _ pos vp fBranches botBranch _ _ hvar hfs hf_valid _ hbot_some hbot_none =>
      have hhead := anpmaSlice_match_head hsl; simp only [hhead] at hstep
      have hbot_go : forall (hbot_eq : anpmaOptBotTarget
            (compileANPMABranches (u + 1) fBranches).2.2 botBranch = some u')
          (hmiss : termHeadFun? t pos = none \/
            Exists fun f => termHeadFun? t pos = some f /\ Not (Membership.mem (fBranches.map Prod.fst) f)),
          Exists fun subPref => Exists fun subE => Exists fun subN => Exists fun subTree =>
            ValidANPMANode ar L prune subPref subE subN subTree /\ ANPMANodeProps ar L subPref subN /\
            ANPMASliceMatchesTree M.states tgt subTree /\ PrefSat subPref t /\ PairsConsistent subE subN t := by
        intro hbot_eq hmiss
        cases botBranch with
        | none => cases hbot_eq
        | some bt =>
          simp only [anpmaOptBotTarget, Option.some.injEq] at hbot_eq; subst hbot_eq
          have hany : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) = true := by
            cases hb : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
            | true => rfl | false => have hn := hbot_none hb; cases hn
          have hprops' := anpmaNodeProps_step_bot hprops hvar; rw [<- hfs] at hprops'
          exact ih bt (prefReplace pref pos (.bot pos (fBranches.map Prod.fst))) E N
            (anpmaSlice_bot_child hsl) (hbot_some hany bt rfl) hprops'
            ((prefSat_replace_bot_iff hsat hvar).mpr hmiss) hEN
      cases hhd : termHeadFun? t pos with
      | none => simp only [hhd] at hstep; exact hbot_go hstep (Or.inl hhd)
      | some f =>
        simp only [hhd] at hstep
        cases hlu : assocLookup (compileANPMABranches (u + 1) fBranches).1 f with
        | none =>
          simp only [hlu] at hstep
          have hnot_f : Not (Membership.mem (fBranches.map Prod.fst) f) := by
            rw [<- (compileANPMABranches_edges_spec fBranches (u + 1)).2]
            exact not_mem_map_fst_of_assocLookup_none hlu
          exact hbot_go hstep (Or.inr (Exists.intro f (And.intro hhd hnot_f)))
        | some tgt =>
          simp only [hlu] at hstep; subst hstep
          cases hsl with | intro pre r => cases r with | intro post hp =>
            let comp := compileANPMABranches (u + 1) fBranches
            have hbr_sl := slice_of_compileANPMABranches (states := M.states)
              (pre := pre ++ [.matchSt pos comp.1 (anpmaOptBotTarget comp.2.2 botBranch)])
              (post := anpmaOptCompiledStates comp.2.2 botBranch ++ post)
              (nid := u + 1) (fBranches := fBranches) (by simp [List.length_append, hp.1])
              (by rw [hp.2, compileANPMATree_match_eq]; simp only [comp, List.append_assoc])
            cases hbr_sl.2 f u' hlu with | intro ch hch =>
              have hmem_ch := mem_of_assocLookup_eq_some hch.1
              have hf_in : Membership.mem (dedupList ((anpmaActive (renameIndexed L) pref N).filterMap
                  (fun r => termHeadFun? r.1.1 pos))) f := by
                rw [<- hfs]; exact List.mem_map.mpr (Exists.intro (f, ch) (And.intro hmem_ch rfl))
              exact ih ch (prefReplace pref pos (.app f (prefVars pos (ar f)))) E N hch.2
                (hf_valid f ch hmem_ch) (anpmaNodeProps_step_app hroot hprops hvar hf_in)
                ((prefSat_replace_app_iff hwt hsat hvar).mpr hhd) hEN
    | cons_node _ _ _ pr eqB neqB _ _ hvEq hvNeq =>
      simp only [anpmaSlice_cons_head hsl] at hstep
      cases hb : termSubtermEqB t pr.fst pr.snd with
      | true =>
        simp only [hb, ite_true] at hstep; subst hstep
        have hEN' : PairsConsistent (pr :: E) N t :=
          And.intro (fun q hq => by
            cases hq with
            | head => exact (termSubtermEqB_iff t pr.fst pr.snd).mp hb
            | tail _ hm => exact hEN.1 q hm) hEN.2
        exact ih eqB pref (pr :: E) N (anpmaSlice_eq_child hsl) hvEq hprops hsat hEN'
      | false =>
        simp only [hb, Bool.false_eq_true, ite_false] at hstep; subst hstep
        have hneq : Not (termSubtermEq t pr.fst pr.snd) := fun he => by
          rw [(termSubtermEqB_iff t pr.fst pr.snd).mpr he] at hb; cases hb
        have hEN' : PairsConsistent E (pr :: N) t :=
          And.intro hEN.1 (fun q hq => by cases hq with | head => exact hneq | tail _ hm => exact hEN.2 q hm)
        exact ih neqB pref E (pr :: N) (anpmaSlice_neq_child hsl) hvNeq (anpmaNodeProps_step_neq pr hprops) hsat hEN'

/-- Bundled witness that evaluation from `base` reaches a valid final state `s_fin` with label `pats`. -/
def ANPMAFinalReached {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (ar : F -> Nat) (L : List (IndexedPattern F V I)) (prune : Bool)
    (M : ANPMA F V I) (base : Nat) (tree : ANPMATree F V I) (t : Term F W) : Prop :=
  Exists fun s_fin : Nat => Exists fun subPref : PrefTerm F => Exists fun subE : List PosPair =>
    Exists fun subN : List PosPair => Exists fun pats : List (IndexedPattern F V I) =>
      M.states[s_fin]? = some (.finalSt pats) /\
      ValidANPMANode ar L prune subPref subE subN (.final pats) /\
      ANPMANodeProps ar L subPref subN /\
      ANPMAReachesState M t base s_fin /\
      PrefSat subPref t /\ PairsConsistent subE subN t /\ evalANPMATree tree t = pats

/-- Evaluation dichotomy (`Lem. 5.4` + explicit ANPMA reachability): every well-arity `t` either
reaches a valid final leaf with `evalANPMATree tree t = pats`, or fails cleanly with zero matches. -/
theorem evalANPMATree_reaches_or_fails {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {prune : Bool} {M : ANPMA F V I}
    (hroot : ANPMARootPrecond ar L) :
    forall {pref : PrefTerm F} {E N : List PosPair} {tree : ANPMATree F V I},
      ValidANPMANode ar L prune pref E N tree ->
      forall (base : Nat) (t : Term F W),
        ANPMASliceMatchesTree M.states base tree -> ANPMANodeProps ar L pref N ->
        t.WellArity ar -> PrefSat pref t -> PairsConsistent E N t ->
        ANPMAFinalReached ar L prune M base tree t \/
        (evalANPMATree tree t = [] /\
          (forall s_fin pats, M.states[s_fin]? = some (.finalSt pats) -> Not (ANPMAReachesState M t base s_fin)) /\
          forall orig, Membership.mem L orig -> Not (TermMatches orig.1 t)) := by
  have hstep_lift : forall {base nxt : Nat} {tr ch : ANPMATree F V I} {t : Term F W},
      ANPMAStep M t base nxt ->
      (forall pats, Not (M.states[base]? = some (.finalSt pats))) ->
      evalANPMATree tr t = evalANPMATree ch t ->
      (ANPMAFinalReached ar L prune M nxt ch t \/
        (evalANPMATree ch t = [] /\
          (forall sf pats, M.states[sf]? = some (.finalSt pats) -> Not (ANPMAReachesState M t nxt sf)) /\
          forall orig, Membership.mem L orig -> Not (TermMatches orig.1 t))) ->
      ANPMAFinalReached ar L prune M base tr t \/
        (evalANPMATree tr t = [] /\
          (forall sf pats, M.states[sf]? = some (.finalSt pats) -> Not (ANPMAReachesState M t base sf)) /\
          forall orig, Membership.mem L orig -> Not (TermMatches orig.1 t)) := by
    intro base nxt tr ch t hst hnf hev hch
    cases hch with
    | inl hok =>
      cases hok with | intro sf r1 => cases r1 with | intro sp r2 => cases r2 with | intro sE r3 =>
        cases r3 with | intro sN r4 => cases r4 with | intro pats hsf =>
          exact Or.inl (Exists.intro sf (Exists.intro sp (Exists.intro sE (Exists.intro sN (Exists.intro pats
            (And.intro hsf.1 (And.intro hsf.2.1 (And.intro hsf.2.2.1
              (And.intro (ANPMAReachesState.step hst hsf.2.2.2.1)
                (And.intro hsf.2.2.2.2.1 (And.intro hsf.2.2.2.2.2.1 (hev.trans hsf.2.2.2.2.2.2))))))))))))
    | inr hfail =>
      refine Or.inr (And.intro (hev.trans hfail.1) (And.intro (fun sf pats hsf hr => ?_) hfail.2.2))
      cases hr with
      | refl _ => exact hnf pats hsf
      | step hst' hr' => rw [anpmaStep_det hst' hst] at hr'; exact hfail.2.1 sf pats hsf hr'
  intro pref E N tree hv
  induction hv with
  | final_leaf pref E N hstop =>
    intro base t hsl hprops _ hsat hEN
    have hget := getElem?_of_anpmaSlice hsl (k := 0) (by simp [compileANPMATree])
    rw [Nat.add_zero] at hget; simp only [compileANPMATree, List.getElem_cons_zero] at hget
    exact Or.inl (Exists.intro base (Exists.intro pref (Exists.intro E (Exists.intro N
      (Exists.intro (anpmaFinalPats L (anpmaActive (renameIndexed L) pref N))
        (And.intro hget (And.intro (ValidANPMANode.final_leaf pref E N hstop)
          (And.intro hprops (And.intro (ANPMAReachesState.refl base)
            (And.intro hsat (And.intro hEN (by unfold evalANPMATree; rw [evalANPMATreeWithDepth_final]))))))))))))
  | match_node pref E N pos vp fBranches botBranch _ _ hvar hfs _ hbot_isSome _ hbot_none ihF ihBot =>
    intro base t hsl hprops hwt hsat hEN
    have hhead := anpmaSlice_match_head hsl
    have hnf : forall pats, Not (M.states[base]? = some (.finalSt pats)) := fun _ h => by rw [hhead] at h; cases h
    have hno_match_of_no_bot : botBranch = none ->
        (termHeadFun? t pos = none \/ Exists fun f => termHeadFun? t pos = some f /\ assocLookup fBranches f = none) ->
        forall orig, Membership.mem L orig -> Not (TermMatches orig.1 t) := by
      intro hbn hmiss orig hmem hm
      have hact := anpma_active_complete hsat hEN hmem hm
      have hany_f : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) = false := by
        cases hb : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
        | false => rfl | true => have his := hbot_isSome hb; rw [hbn] at his; cases his
      have hvp_f : hasVarPrefixB (renameTerm orig.1).1 pos = false := by
        cases hvp : hasVarPrefixB (renameTerm orig.1).1 pos with
        | false => rfl
        | true =>
          have ht : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) = true :=
            List.any_eq_true.mpr (Exists.intro (renameTerm orig.1, orig.2) (And.intro hact hvp))
          rw [ht] at hany_f; cases hany_f
      have hunif : prefUnifiesB (renameTerm orig.1).1 pref = true :=
        (Bool.and_eq_true _ _).mp (List.mem_filter.mp hact).2 |>.1
      cases termHeadFun?_of_unifies_no_varPrefix hvar hunif hvp_f with | intro g hg =>
        have hlin_m := ((lem4_3_rename orig.1).2.2.2 t).mp hm |>.1
        have hgt : termHeadFun? t pos = some g := by
          cases hlin_m with | intro sig hsig =>
            subst hsig; simp only [termHeadFun?] at hg |-
            cases hsub : termSubterm? (renameTerm orig.1).1 pos with
            | none => rw [hsub] at hg; cases hg
            | some sub =>
              rw [hsub] at hg
              cases sub with
              | var _ => cases hg
              | app g0 args => cases hg; rw [termSubterm?_substTo_of_nonvar sig hsub]
        cases hmiss with
        | inl hnone => rw [hgt] at hnone; cases hnone
        | inr hex =>
          cases hex with | intro f hf =>
            rw [hgt] at hf; cases hf.1
            have hg_in : Membership.mem (fBranches.map Prod.fst) g := by
              rw [hfs, mem_dedupList, List.mem_filterMap]
              exact Exists.intro (renameTerm orig.1, orig.2) (And.intro hact hg)
            exact not_mem_map_fst_of_assocLookup_none hf.2 hg_in
    cases hhd : termHeadFun? t pos with
    | none =>
      cases hbot : botBranch with
      | none =>
        refine Or.inr (And.intro
          (by unfold evalANPMATree; rw [evalANPMATreeWithDepth_match_head_none pos fBranches none t hhd])
          (And.intro (fun sf pats hsf hr => ?_) (hno_match_of_no_bot hbot (Or.inl hhd))))
        cases hr with
        | refl _ => exact hnf pats hsf
        | step hst _ => unfold ANPMAStep at hst; simp only [hhead, hhd, hbot, anpmaOptBotTarget] at hst; cases hst
      | some bt =>
        have hany : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) = true := by
          cases hb : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
          | true => rfl | false => rw [hbot_none hb] at hbot; cases hbot
        have hprops' := anpmaNodeProps_step_bot hprops hvar; rw [<- hfs] at hprops'
        subst hbot
        refine hstep_lift (nxt := (compileANPMABranches (base + 1) fBranches).2.2) (ch := bt)
          (by unfold ANPMAStep; simp only [hhead, hhd, anpmaOptBotTarget]) hnf
          (by unfold evalANPMATree; rw [evalANPMATreeWithDepth_match_head_none pos fBranches (some bt) t hhd]) ?_
        exact ihBot hany bt rfl (compileANPMABranches (base + 1) fBranches).2.2 t
          (anpmaSlice_bot_child hsl) hprops' hwt ((prefSat_replace_bot_iff hsat hvar).mpr (Or.inl hhd)) hEN
    | some f =>
      cases hsl with | intro pre r => cases r with | intro post hp =>
        have hsl' : ANPMASliceMatchesTree M.states base (.matchNode pos fBranches botBranch) :=
          Exists.intro pre (Exists.intro post hp)
        let comp := compileANPMABranches (base + 1) fBranches
        have hbr_sl := slice_of_compileANPMABranches (states := M.states)
          (pre := pre ++ [.matchSt pos comp.1 (anpmaOptBotTarget comp.2.2 botBranch)])
          (post := anpmaOptCompiledStates comp.2.2 botBranch ++ post)
          (nid := base + 1) (fBranches := fBranches) (by simp [List.length_append, hp.1])
          (by rw [hp.2, compileANPMATree_match_eq]; simp only [comp, List.append_assoc])
        cases hlu : assocLookup fBranches f with
        | some ch =>
          cases hbr_sl.1 f ch hlu with | intro cid hcid =>
            have hmem_ch := mem_of_assocLookup_eq_some hlu
            have hf_in : Membership.mem (dedupList ((anpmaActive (renameIndexed L) pref N).filterMap
                (fun r => termHeadFun? r.1.1 pos))) f := by
              rw [<- hfs]; exact List.mem_map.mpr (Exists.intro (f, ch) (And.intro hmem_ch rfl))
            refine hstep_lift (nxt := cid) (ch := ch) (by unfold ANPMAStep; simp only [hhead, hhd, hcid.1]) hnf
              (by unfold evalANPMATree; rw [evalANPMATreeWithDepth_match_edge_some hhd hlu]) ?_
            exact ihF f ch hmem_ch cid t hcid.2 (anpmaNodeProps_step_app hroot hprops hvar hf_in)
              hwt ((prefSat_replace_app_iff hwt hsat hvar).mpr hhd) hEN
        | none =>
          have hlu_c : assocLookup (compileANPMABranches (base + 1) fBranches).1 f = none := by
            cases hc : assocLookup comp.1 f with
            | none => rfl
            | some cid => cases hbr_sl.2 f cid hc with | intro ch hch => rw [hlu] at hch; cases hch.1
          cases hbot : botBranch with
          | none =>
            refine Or.inr (And.intro (by unfold evalANPMATree; rw [evalANPMATreeWithDepth_match_edge_none hhd hlu])
              (And.intro (fun sf pats hsf hr => ?_)
                (hno_match_of_no_bot hbot (Or.inr (Exists.intro f (And.intro hhd hlu))))))
            cases hr with
            | refl _ => exact hnf pats hsf
            | step hst _ =>
              unfold ANPMAStep at hst; simp only [hhead, hhd, hlu_c, hbot, anpmaOptBotTarget] at hst; cases hst
          | some bt =>
            have hany : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) = true := by
              cases hb : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
              | true => rfl | false => rw [hbot_none hb] at hbot; cases hbot
            have hprops' := anpmaNodeProps_step_bot hprops hvar; rw [<- hfs] at hprops'
            subst hbot
            refine hstep_lift (nxt := (compileANPMABranches (base + 1) fBranches).2.2) (ch := bt)
              (by unfold ANPMAStep; simp only [hhead, hhd, hlu_c, anpmaOptBotTarget]) hnf
              (by unfold evalANPMATree; rw [evalANPMATreeWithDepth_match_edge_none hhd hlu]) ?_
            exact ihBot hany bt rfl (compileANPMABranches (base + 1) fBranches).2.2 t
              (anpmaSlice_bot_child hsl') hprops' hwt
              ((prefSat_replace_bot_iff hsat hvar).mpr
                (Or.inr (Exists.intro f (And.intro hhd (not_mem_map_fst_of_assocLookup_none hlu))))) hEN
  | cons_node pref E N pr eqB neqB _ _ _ _ ihEq ihNeq =>
    intro base t hsl hprops hwt hsat hEN
    have hhead := anpmaSlice_cons_head hsl
    have hnf : forall pats, Not (M.states[base]? = some (.finalSt pats)) := fun _ h => by rw [hhead] at h; cases h
    cases hb : termSubtermEqB t pr.fst pr.snd with
    | true =>
      have hEN' : PairsConsistent (pr :: E) N t :=
        And.intro (fun q hq => by
          cases hq with
          | head => exact (termSubtermEqB_iff t pr.fst pr.snd).mp hb
          | tail _ hm => exact hEN.1 q hm) hEN.2
      refine hstep_lift (nxt := base + 1) (ch := eqB) (by unfold ANPMAStep; simp only [hhead, hb, ite_true]) hnf
        (by unfold evalANPMATree; rw [evalANPMATreeWithDepth_cons]; simp only [hb, ite_true]) ?_
      exact ihEq (base + 1) t (anpmaSlice_eq_child hsl) hprops hwt hsat hEN'
    | false =>
      have hneq : Not (termSubtermEq t pr.fst pr.snd) := fun he => by
        rw [(termSubtermEqB_iff t pr.fst pr.snd).mpr he] at hb; cases hb
      have hEN' : PairsConsistent E (pr :: N) t :=
        And.intro hEN.1 (fun q hq => by cases hq with | head => exact hneq | tail _ hm => exact hEN.2 q hm)
      refine hstep_lift (nxt := base + 1 + eqB.size) (ch := neqB)
        (by unfold ANPMAStep; simp only [hhead, hb, Bool.false_eq_true, ite_false]) hnf
        (by unfold evalANPMATree; rw [evalANPMATreeWithDepth_cons]; simp only [hb, Bool.false_eq_true, ite_false]) ?_
      exact ihNeq (base + 1 + eqB.size) t (anpmaSlice_neq_child hsl)
        (anpmaNodeProps_step_neq pr hprops) hwt hsat hEN'

/-- Top-down and canonical well-formedness predicate for an `ANPMATree` (`Sec. 5.1` / `Lem. 5.2`). -/
inductive ANPMATreeWellFormed {F V I : Type} :
    PrefTerm F -> List Pos -> List PosPair -> ANPMATree F V I -> Prop where
  -- Final leaves are trivially well-formed.
  | final (pref : PrefTerm F) (seenPos : List Pos) (seenPairs : List PosPair)
      (pats : List (IndexedPattern F V I)) :
      ANPMATreeWellFormed pref seenPos seenPairs (.final pats)
  -- Match node at fresh fringe position `pos`.
  | matchNode (pref : PrefTerm F) (seenPos : List Pos) (seenPairs : List PosPair) (pos vp : Pos)
      (fBranches : List (Prod F (ANPMATree F V I))) (botBranch : Option (ANPMATree F V I)) (ar : F -> Nat)
      (hfst : Not (Membership.mem seenPos pos))
      (hvar : prefSubterm? pref pos = some (.var vp))
      (hch : forall f ch, Membership.mem fBranches (f, ch) ->
        ANPMATreeWellFormed (prefReplace pref pos (.app f (prefVars pos (ar f)))) (pos :: seenPos) seenPairs ch)
      (hbot : forall bt, botBranch = some bt ->
        ANPMATreeWellFormed (prefReplace pref pos (.bot pos (fBranches.map Prod.fst))) (pos :: seenPos) seenPairs bt) :
      ANPMATreeWellFormed pref seenPos seenPairs (.matchNode pos fBranches botBranch)
  -- Consistency node at fresh pair `pr` whose endpoints are both defined in `pref`.
  | consNode (pref : PrefTerm F) (seenPos : List Pos) (seenPairs : List PosPair) (pr : PosPair)
      (eqB neqB : ANPMATree F V I)
      (hfst : Not (Membership.mem seenPairs pr))
      (hd1 : (prefSubterm? pref pr.fst).isSome = true)
      (hd2 : (prefSubterm? pref pr.snd).isSome = true)
      (heq : ANPMATreeWellFormed pref seenPos (pr :: seenPairs) eqB)
      (hneq : ANPMATreeWellFormed pref seenPos (pr :: seenPairs) neqB) :
      ANPMATreeWellFormed pref seenPos seenPairs (.consNode pr eqB neqB)

/-- Every `ValidANPMANode` is top-down and canonical (`ANPMATreeWellFormed`). -/
theorem validANPMANode_wellFormed {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {prune : Bool}
    {pref : PrefTerm F} {E N : List PosPair} {tree : ANPMATree F V I}
    (hv : ValidANPMANode ar L prune pref E N tree) :
    forall (seenPos : List Pos) (seenPairs : List PosPair),
      (forall q, Membership.mem seenPos q -> prefIsNonVarAt pref q = true) ->
      (forall c, Membership.mem seenPairs c -> Membership.mem E c \/ Membership.mem N c) ->
      ANPMATreeWellFormed pref seenPos seenPairs tree := by
  induction hv with
  | final_leaf pref _ _ _ => intro sp sc _ _; exact ANPMATreeWellFormed.final pref sp sc _
  | match_node pref E N pos vp fBranches botBranch _ _ hvar _ _ _ _ hbot_none ihF ihBot =>
    intro sp sc hsp hsc
    have hnot_sp : Not (Membership.mem sp pos) := fun hm => by
      have hnv := hsp pos hm; simp [prefIsNonVarAt, hvar] at hnv
    refine ANPMATreeWellFormed.matchNode pref sp sc pos vp fBranches botBranch ar hnot_sp hvar ?_ ?_
    . intro f ch hmem; refine ihF f ch hmem (pos :: sp) sc (fun q hq => ?_) hsc
      cases hq with
      | head => simp [prefIsNonVarAt, prefSubterm?_replace_self _ hvar]
      | tail _ hm => exact prefIsNonVarAt_replace_of_var hvar q (hsp q hm)
    . intro bt hbt
      cases hany : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
      | false => rw [hbot_none hany] at hbt; cases hbt
      | true =>
        refine ihBot hany bt hbt (pos :: sp) sc (fun q hq => ?_) hsc
        cases hq with
        | head => simp [prefIsNonVarAt, prefSubterm?_replace_self _ hvar]
        | tail _ hm => exact prefIsNonVarAt_replace_of_var hvar q (hsp q hm)
  | cons_node pref E N pr eqB neqB _ hpr _ _ ihEq ihNeq =>
    intro sp sc hsp hsc; have hp := mem_anpmaWorkC_props hpr
    have hnot_sc : Not (Membership.mem sc pr) := fun hm => by
      cases hsc pr hm with | inl hE => exact hp.2.2.2.1 hE | inr hN => exact hp.2.2.2.2 hN
    refine ANPMATreeWellFormed.consNode pref sp sc pr eqB neqB hnot_sc hp.2.1 hp.2.2.1 ?_ ?_
    . refine ihEq sp (pr :: sc) hsp (fun c hc => ?_)
      cases hc with
      | head => exact Or.inl List.mem_cons_self
      | tail _ hm =>
        cases hsc c hm with
        | inl hE => exact Or.inl (List.mem_cons_of_mem pr hE)
        | inr hN => exact Or.inr hN
    . refine ihNeq sp (pr :: sc) hsp (fun c hc => ?_)
      cases hc with
      | head => exact Or.inr List.mem_cons_self
      | tail _ hm =>
        cases hsc c hm with
        | inl hE => exact Or.inl hE
        | inr hN => exact Or.inr (List.mem_cons_of_mem pr hN)

/-- Under `ANPMARootPrecond ar L`, `constructANPMATree` always produces a root `.matchNode []`. -/
theorem constructANPMATree_root_matchNode {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) :
    Exists fun fb => Exists fun bb => constructANPMATree ar L select prune = .matchNode [] fb bb := by
  have hact_eq : anpmaActive (renameIndexed L) (.var []) [] = renameIndexed L := by
    have hgen : forall xs : List (RenamedPattern F I), anpmaActive xs (.var []) [] = xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons r rest ih =>
        have hu : prefUnifiesB r.1.1 (.var []) = true := by cases r.1.1 <;> rfl
        have hc : partConsistentWithN [] r.1.2 = true :=
          (partConsistentWithN_iff [] r.1.2).mpr (fun _ _ h => by cases h)
        simp only [anpmaActive, List.filter_cons, hu, hc, Bool.and_self, ite_true] at ih |-
        exact congrArg (List.cons r) ih
    exact hgen (renameIndexed L)
  have hact_ne : Not (anpmaActive (renameIndexed L) (.var []) [] = []) := by
    rw [hact_eq]; cases L with | nil => exact fun _ => hroot.1 rfl | cons _ _ => simp [renameIndexed]
  have hworkF_ne : Membership.mem (anpmaWorkF (anpmaActive (renameIndexed L) (.var []) []) (.var []) prune) [] := by
    unfold anpmaWorkF
    cases prune with
    | false => exact List.mem_cons_self
    | true =>
      refine List.mem_filter.mpr (And.intro List.mem_cons_self ?_)
      have hex : Exists fun p0 : IndexedPattern F V I => Membership.mem L p0 := by
        cases L with
        | nil => exact False.elim (hroot.1 rfl)
        | cons p0 _ => exact Exists.intro p0 List.mem_cons_self
      cases hex with | intro p0 hp0_mem =>
        simp only [List.any_eq_true]
        have hhd0 : (termHeadFun? (rename1 p0.1 []) []).isSome = true := by
          cases hpat : rename1 p0.1 [] with
          | var _ =>
            have hnp := rename1_isPattern [] (hroot.2.1 p0 hp0_mem).1
            rw [hpat] at hnp; cases hnp
          | app _ _ => rfl
        refine Exists.intro (renameTerm p0.1, p0.2) (And.intro ?_ hhd0)
        rw [hact_eq]; simp only [renameIndexed, List.mem_map]
        exact Exists.intro p0 (And.intro hp0_mem rfl)
  have hworkC_nil : anpmaWorkC (anpmaActive (renameIndexed L) (.var []) []) (.var []) [] = [] := by
    cases hc : anpmaWorkC (anpmaActive (renameIndexed L) (.var []) []) (.var []) [] with
    | nil => rfl
    | cons pr _ =>
      have hp := mem_anpmaWorkC_props (by rw [hc]; exact List.mem_cons_self)
      have hfst : pr.fst = [] := by cases h1 : pr.fst with | nil => rfl | cons _ _ => rw [h1] at hp; cases hp.2.1
      have hsnd : pr.snd = [] := by cases h2 : pr.snd with | nil => rfl | cons _ _ => rw [h2] at hp; cases hp.2.2.1
      exact False.elim (PosPair.fst_ne_snd pr (hfst.trans hsnd.symm))
  have hv := constructANPMATree_valid select prune hroot
  generalize htr : constructANPMATree ar L select prune = tree at hv |-
  cases hv with
  | final_leaf _ _ _ hstop =>
    cases hstop with | inl hnil => exact False.elim (hact_ne hnil) | inr hws => rw [hws.1] at hworkF_ne; cases hworkF_ne
  | cons_node _ _ _ pr _ _ _ hpr _ _ => rw [hworkC_nil] at hpr; cases hpr
  | match_node _ _ _ pos _ fb bb _ hpos _ _ _ _ _ _ =>
    have hfr := mem_prefFringe_of_mem_anpmaWorkF hpos; simp only [prefFringe, List.mem_singleton] at hfr; subst hfr
    exact Exists.intro fb (Exists.intro bb rfl)

/-- Lemma 5.2 (`lem5_2_anpma_proper_construction`): under `ANPMARootPrecond ar L`, `constructANPMA`
terminates and yields a `ForwardOrdered`, tree-structured (`0 in statesM`, `labelM_pos 0 = some []`),
pairwise-disjoint, top-down canonical ANPMA. -/
theorem lem5_2_anpma_proper_construction {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) :
    let tree := constructANPMATree ar L select prune
    let M := constructANPMA ar L select prune
    M.ForwardOrdered /\ M.IsTree /\ M.StatesPartition /\ M.labelM_pos 0 = some [] /\
    ValidANPMANode ar L prune (.var []) [] [] tree /\ ANPMATreeWellFormed (.var []) [] [] tree := by
  dsimp only
  have hv := constructANPMATree_valid select prune hroot
  have hmr := constructANPMATree_root_matchNode select prune hroot
  have hlbl0 : (constructANPMA ar L select prune).labelM_pos 0 = some [] := by
    cases hmr with | intro fb r1 => cases r1 with | intro bb heq =>
      have hhead := anpmaSlice_match_head (anpmaSlice_root (.matchNode [] fb bb))
      unfold constructANPMA compileANPMA ANPMA.labelM_pos; rw [heq]; dsimp only; rw [hhead]
  refine And.intro (compileANPMA_forwardOrdered _)
    (And.intro (compileANPMA_isTree (validANPMANode_nodupBranches hv)
      (by
        cases hmr with | intro fb r1 => cases r1 with | intro bb heq =>
          exact Exists.intro [] (Exists.intro fb (Exists.intro bb heq))))
      (And.intro (anpma_states_partition _) (And.intro hlbl0 (And.intro hv
        (validANPMANode_wellFormed hv [] [] (fun _ h => by cases h) (fun _ h => by cases h))))))

/-- Lemma 5.3 (`lem5_3_anpma_invariants`): for every state `s` reached from `0` on well-arity `t`,
(a) `PrefSat pref(s) t /\ PairsConsistent E(s) N(s) t`, (b) `L_t subseteq L(s)`, and
(c) if `s in S_F`, then `L_F(s) = L_t`. -/
theorem lem5_3_anpma_invariants {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) {t : Term F W} (hwt : t.WellArity ar) {s : Nat}
    (hr : ANPMAReachesState (constructANPMA ar L select prune) t 0 s) :
    let tree := constructANPMATree ar L select prune
    let M := constructANPMA ar L select prune
    let hord := compileANPMA_forwardOrdered tree
    matchANPMAFrom M hord t 0 = matchANPMAFrom M hord t s /\
    Exists fun subPref : PrefTerm F => Exists fun subE : List PosPair =>
      Exists fun subN : List PosPair => Exists fun subTree : ANPMATree F V I =>
        ValidANPMANode ar L prune subPref subE subN subTree /\
        ANPMANodeProps ar L subPref subN /\ ANPMASliceMatchesTree M.states s subTree /\
        PrefSat subPref t /\ PairsConsistent subE subN t /\
        (forall orig, Membership.mem L orig -> TermMatches orig.1 t ->
          Membership.mem (anpmaFinalPats L (anpmaActive (renameIndexed L) subPref subN)) orig) /\
        (forall pats, M.states[s]? = some (.finalSt pats) ->
          forall orig, Membership.mem pats orig <-> Membership.mem L orig /\ TermMatches orig.1 t) := by
  dsimp only
  let tree := constructANPMATree ar L select prune
  let M := constructANPMA ar L select prune
  have hord := compileANPMA_forwardOrdered tree
  have hinv := anpma_reaches_invariants (M := M) hroot hwt hr tree (.var []) [] []
    (anpmaSlice_root tree) (constructANPMATree_valid select prune hroot)
    (anpmaNodeProps_root hroot) (PrefSat.var [] t) (pairsConsistent_nil t)
  cases hinv with | intro sp r1 => cases r1 with | intro sE r2 => cases r2 with | intro sN r3 =>
    cases r3 with | intro stree hs =>
      refine And.intro (matchANPMAFrom_eq_of_anpmaReachesState hord hr)
        (Exists.intro sp (Exists.intro sE (Exists.intro sN (Exists.intro stree
          (And.intro hs.1 (And.intro hs.2.1 (And.intro hs.2.2.1
            (And.intro hs.2.2.2.1 (And.intro hs.2.2.2.2 (And.intro ?_ ?_))))))))))
      . intro orig hmem hm
        exact (mem_anpmaFinalPats_iff hroot.2.2 (fun r hr' => (List.mem_filter.mp hr').1) orig).mpr
          (And.intro hmem (anpma_active_complete hs.2.2.2.1 hs.2.2.2.2 hmem hm))
      . intro pats hsf orig
        cases hs.1 with
        | match_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rw [anpmaSlice_match_head hs.2.2.1] at hsf; cases hsf
        | cons_node _ _ _ _ _ _ _ _ _ _ => rw [anpmaSlice_cons_head hs.2.2.1] at hsf; cases hsf
        | final_leaf _ _ _ hstop =>
          have hget := getElem?_of_anpmaSlice hs.2.2.1 (k := 0) (by simp [compileANPMATree])
          rw [Nat.add_zero] at hget; simp only [compileANPMATree, List.getElem_cons_zero] at hget
          rw [hget] at hsf; cases hsf
          exact Iff.intro (anpma_final_leaf_sound hroot hs.2.1 hstop hwt hs.2.2.2.1 hs.2.2.2.2)
            (fun hpair => (mem_anpmaFinalPats_iff hroot.2.2 (fun r hr' => (List.mem_filter.mp hr').1) orig).mpr
              (And.intro hpair.1 (anpma_active_complete hs.2.2.2.1 hs.2.2.2.2 hpair.1 hpair.2)))

/-- Lemma 5.4 (`lem5_4_anpma_uniquestate`): for every well-arity term `t`,
(a) if `L_t` is empty, `matchANPMA` returns `[]` and no non-empty final state is reached;
(b) if `L_t` is non-empty, `t` reaches a unique final state `s_fin in S_F` whose label equals
`matchANPMA ar L select prune t`. -/
theorem lem5_4_anpma_uniquestate {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) {t : Term F W} (hwt : t.WellArity ar) :
    let tree := constructANPMATree ar L select prune
    let M := constructANPMA ar L select prune
    let hord := compileANPMA_forwardOrdered tree
    ((forall orig, Membership.mem L orig -> Not (TermMatches orig.1 t)) ->
      matchANPMA ar L select prune t = [] /\
      forall s_fin pats, M.states[s_fin]? = some (.finalSt pats) -> Not (pats = []) ->
        Not (ANPMAReachesState M t 0 s_fin)) /\
    ((Exists fun orig => Membership.mem L orig /\ TermMatches orig.1 t) ->
      Exists fun s_fin : Nat => Exists fun pats : List (IndexedPattern F V I) =>
        M.states[s_fin]? = some (.finalSt pats) /\ ANPMAReachesState M t 0 s_fin /\
        matchANPMA ar L select prune t = matchANPMAFrom M hord t s_fin /\
        matchANPMA ar L select prune t = pats /\
        forall s2 p2, M.states[s2]? = some (.finalSt p2) -> ANPMAReachesState M t 0 s2 -> s2 = s_fin) := by
  dsimp only
  let tree := constructANPMATree ar L select prune
  let M := constructANPMA ar L select prune
  have hord := compileANPMA_forwardOrdered tree
  have hdich := evalANPMATree_reaches_or_fails (M := M) hroot (constructANPMATree_valid select prune hroot)
    0 t (anpmaSlice_root tree) (anpmaNodeProps_root hroot) hwt (PrefSat.var [] t) (pairsConsistent_nil t)
  have heq_eval : matchANPMA ar L select prune t = evalANPMATree tree t := (matchANPMA_compile_eq tree t).1
  constructor
  . intro hnone
    refine And.intro ?_ (fun sf pats hsf hne hr => ?_)
    . cases hdich with
      | inr hfail => exact heq_eval.trans hfail.1
      | inl hok =>
        cases hok with | intro sf r1 => cases r1 with | intro sp r2 => cases r2 with | intro sE r3 =>
          cases r3 with | intro sN r4 => cases r4 with | intro pats hsf =>
            rw [heq_eval, hsf.2.2.2.2.2.2]
            cases hsf.2.1 with
            | final_leaf _ _ _ hstop =>
              cases hp : anpmaFinalPats L (anpmaActive (renameIndexed L) sp sN) with
              | nil => rfl
              | cons p0 _ =>
                have hmem_p0 : Membership.mem (anpmaFinalPats L (anpmaActive (renameIndexed L) sp sN)) p0 := by
                  rw [hp]; exact List.mem_cons_self
                have hsm := anpma_final_leaf_sound hroot hsf.2.2.1 hstop hwt
                  hsf.2.2.2.2.1 hsf.2.2.2.2.2.1 hmem_p0
                exact False.elim (hnone p0 hsm.1 hsm.2)
    . cases pats with
      | nil => exact hne rfl
      | cons p0 _ =>
        have hinv := lem5_3_anpma_invariants select prune hroot hwt hr
        cases hinv.2 with | intro sp r1 => cases r1 with | intro sE r2 => cases r2 with | intro sN r3 =>
          cases r3 with | intro stree hs =>
            have hsm := (hs.2.2.2.2.2.2 _ hsf p0).mp List.mem_cons_self; exact hnone p0 hsm.1 hsm.2
  . intro hex
    cases hdich with
    | inr hfail => cases hex with | intro orig ho => exact False.elim (hfail.2.2 orig ho.1 ho.2)
    | inl hok =>
      cases hok with | intro sf r1 => cases r1 with | intro sp r2 => cases r2 with | intro sE r3 =>
        cases r3 with | intro sN r4 => cases r4 with | intro pats hsf =>
          exact Exists.intro sf (Exists.intro pats (And.intro hsf.1 (And.intro hsf.2.2.2.1
            (And.intro (matchANPMAFrom_eq_of_anpmaReachesState hord hsf.2.2.2.1)
              (And.intro (heq_eval.trans hsf.2.2.2.2.2.2) (fun s2 p2 hs2 hr2 =>
                anpmaReachesState_unique_final hr2 hs2 hsf.2.2.2.1 hsf.1))))))

/-- Specification of a sound and complete well-arity indexed non-linear matching function for `L`. -/
def IsWellArityNonLinearMatchingFn {F V W I : Type} (ar : F -> Nat)
    (L : List (IndexedPattern F V I)) (fn : Term F W -> List (IndexedPattern F V I)) : Prop :=
  forall t : Term F W, t.WellArity ar -> forall orig : IndexedPattern F V I,
    Membership.mem (fn t) orig <-> Membership.mem L orig /\ TermMatches orig.1 t

/-- Theorem 5.5 (`thm5_5_correctness_anpma`): for any selection strategy `select` and pruning flag
`prune`, under `ANPMARootPrecond ar L`, `matchANPMA ar L select prune` is a sound and complete
well-arity indexed non-linear matching function for `L`. -/
theorem thm5_5_correctness_anpma {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) :
    IsWellArityNonLinearMatchingFn (W := W) ar L (matchANPMA ar L select prune) := by
  intro t hwt orig
  have hu := lem5_4_anpma_uniquestate (W := W) select prune hroot hwt
  constructor
  . intro hmem
    by_cases hex : Exists fun q : IndexedPattern F V I => Membership.mem L q /\ TermMatches q.1 t
    . cases hu.2 hex with | intro sf r1 => cases r1 with | intro pats hsf =>
        rw [hsf.2.2.2.1] at hmem
        have hinv := lem5_3_anpma_invariants select prune hroot hwt hsf.2.1
        cases hinv.2 with | intro _ r2 => cases r2 with | intro _ r3 => cases r3 with | intro _ r4 =>
          cases r4 with | intro _ hs => exact (hs.2.2.2.2.2.2 pats hsf.1 orig).mp hmem
    . have hnone : forall q, Membership.mem L q -> Not (TermMatches q.1 t) :=
        fun q hq hm => hex (Exists.intro q (And.intro hq hm))
      rw [(hu.1 hnone).1] at hmem; cases hmem
  . intro hpair
    cases hu.2 (Exists.intro orig hpair) with | intro sf r1 => cases r1 with | intro pats hsf =>
      rw [hsf.2.2.2.1]
      have hinv := lem5_3_anpma_invariants select prune hroot hwt hsf.2.1
      cases hinv.2 with | intro _ r2 => cases r2 with | intro _ r3 => cases r3 with | intro _ r4 =>
        cases r4 with | intro _ hs => exact (hs.2.2.2.2.2.2 pats hsf.1 orig).mpr hpair

/-- Evaluation depth of any `ValidANPMANode` is bounded by `pendingPosCount + pendingPairsCount`. -/
theorem validANPMANode_depth_le {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {prune : Bool}
    (hroot : ANPMARootPrecond ar L) :
    forall {pref : PrefTerm F} {E N : List PosPair} {tree : ANPMATree F V I},
      ValidANPMANode ar L prune pref E N tree -> ANPMANodeProps ar L pref N ->
      forall t : Term F W,
        evalDepthANPMATree tree t <=
          pendingPosCount (anpmaAllPositions L) pref + pendingPairsCount (anpmaAllPairs L) E N := by
  intro pref E N tree hv
  induction hv with
  | final_leaf _ _ _ _ => intro _ t; unfold evalDepthANPMATree; rw [evalANPMATreeWithDepth_final]; exact Nat.zero_le _
  | match_node pref E N pos vp fBranches botBranch _ hpos hvar hfs _ _ _ hbot_none ihF ihBot =>
    intro hprops t
    have hpos_all := hprops.2.1 pos (mem_prefFringe_of_mem_anpmaWorkF hpos)
    have h1_le : 1 <= pendingPosCount (anpmaAllPositions L) pref + pendingPairsCount (anpmaAllPairs L) E N :=
      Nat.le_trans (Nat.lt_of_le_of_lt (Nat.zero_le _)
        (pendingPosCount_replace_bot_lt (anpmaAllPositions L) pref hpos_all hvar (fs := [])))
        (Nat.le_add_right _ _)
    have hbot_step : forall bt, botBranch = some bt ->
        1 + evalDepthANPMATree bt t <=
          pendingPosCount (anpmaAllPositions L) pref + pendingPairsCount (anpmaAllPairs L) E N := by
      intro bt hbt
      cases hany : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
      | false => rw [hbot_none hany] at hbt; cases hbt
      | true =>
        have hprops' := anpmaNodeProps_step_bot hprops hvar; rw [<- hfs] at hprops'
        have hch := ihBot hany bt hbt hprops' t
        have hlt := Nat.add_lt_add_right (pendingPosCount_replace_bot_lt (anpmaAllPositions L) pref hpos_all hvar
          (fs := fBranches.map Prod.fst)) (pendingPairsCount (anpmaAllPairs L) E N)
        rw [Nat.add_comm 1]; exact Nat.le_trans (Nat.succ_le_succ hch) hlt
    unfold evalDepthANPMATree
    cases hhd : termHeadFun? t pos with
    | none =>
      rw [evalANPMATreeWithDepth_match_head_none pos fBranches botBranch t hhd]
      cases hbot : botBranch with | none => exact h1_le | some bt => exact hbot_step bt hbot
    | some f =>
      cases hlu : assocLookup fBranches f with
      | some ch =>
        rw [evalANPMATreeWithDepth_match_edge_some hhd hlu]
        have hmem_ch := mem_of_assocLookup_eq_some hlu
        have hf_in : Membership.mem (dedupList ((anpmaActive (renameIndexed L) pref N).filterMap
            (fun r => termHeadFun? r.1.1 pos))) f := by
          rw [<- hfs]; exact List.mem_map.mpr (Exists.intro (f, ch) (And.intro hmem_ch rfl))
        have hch := ihF f ch hmem_ch (anpmaNodeProps_step_app hroot hprops hvar hf_in) t
        have hlt := Nat.add_lt_add_right (pendingPosCount_replace_app_lt (anpmaAllPositions L) pref hpos_all hvar
          (f := f) (args := prefVars pos (ar f))) (pendingPairsCount (anpmaAllPairs L) E N)
        rw [Nat.add_comm 1]; exact Nat.le_trans (Nat.succ_le_succ hch) hlt
      | none =>
        rw [evalANPMATreeWithDepth_match_edge_none hhd hlu]
        cases hbot : botBranch with | none => exact h1_le | some bt => exact hbot_step bt hbot
  | cons_node pref E N pr eqB neqB _ hpr _ _ ihEq ihNeq =>
    intro hprops t; have hp := mem_anpmaWorkC_props hpr
    unfold evalDepthANPMATree; rw [evalANPMATreeWithDepth_cons]
    cases hb : termSubtermEqB t pr.fst pr.snd with
    | true =>
      simp only [ite_true]
      have hlt := Nat.add_lt_add_left (pendingPairsCount_cons_E_lt (anpmaAllPairs L) E N hp.1 hp.2.2.2.1 hp.2.2.2.2)
        (pendingPosCount (anpmaAllPositions L) pref)
      rw [Nat.add_comm 1]; exact Nat.le_trans (Nat.succ_le_succ (ihEq hprops t)) hlt
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hlt := Nat.add_lt_add_left (pendingPairsCount_cons_N_lt (anpmaAllPairs L) E N hp.1 hp.2.2.2.1 hp.2.2.2.2)
        (pendingPosCount (anpmaAllPositions L) pref)
      rw [Nat.add_comm 1]; exact Nat.le_trans (Nat.succ_le_succ (ihNeq (anpmaNodeProps_step_neq pr hprops) t)) hlt

/-- Match-first ANPMA selector (`Sec. 5`): picks from `workF` whenever non-empty, else `workC`. -/
def anpmaMatchFirstSelect (selPos : List Pos -> Pos) (selPair : List PosPair -> PosPair)
    (workF : List Pos) (workC : List PosPair) : Sum Pos PosPair :=
  if workF.isEmpty then .inr (selPair workC) else .inl (selPos workF)

/-- Predicate stating that an `ANPMATree` contains no `.matchNode` (pure consistency phase). -/
inductive ANPMATreeHasNoMatch {F V I : Type} : ANPMATree F V I -> Prop where
  -- Final leaves contain no match nodes.
  | final (pats : List (IndexedPattern F V I)) : ANPMATreeHasNoMatch (.final pats)
  -- Consistency nodes whose children contain no match nodes.
  | consNode (pr : PosPair) (eqB neqB : ANPMATree F V I)
      (heq : ANPMATreeHasNoMatch eqB) (hneq : ANPMATreeHasNoMatch neqB) :
      ANPMATreeHasNoMatch (.consNode pr eqB neqB)

/-- Two-phase structural predicate: once any `.consNode` is entered, no `.matchNode` appears below it. -/
inductive ANPMATreeTwoPhase {F V I : Type} : ANPMATree F V I -> Prop where
  -- Final leaf.
  | final (pats : List (IndexedPattern F V I)) : ANPMATreeTwoPhase (.final pats)
  -- Match node whose children are two-phase.
  | matchNode (pos : Pos) (fb : List (Prod F (ANPMATree F V I))) (bb : Option (ANPMATree F V I))
      (hch : forall f ch, Membership.mem fb (f, ch) -> ANPMATreeTwoPhase ch)
      (hbot : forall bt, bb = some bt -> ANPMATreeTwoPhase bt) :
      ANPMATreeTwoPhase (.matchNode pos fb bb)
  -- Consistency node whose subtrees contain zero match nodes.
  | consNode (pr : PosPair) (eqB neqB : ANPMATree F V I)
      (heq : ANPMATreeHasNoMatch eqB) (hneq : ANPMATreeHasNoMatch neqB) :
      ANPMATreeTwoPhase (.consNode pr eqB neqB)

/-- Helper: under `anpmaMatchFirstSelect`, empty `workF` forces `.inr` and non-empty `workF` forces `.inl`. -/
theorem safeSelectANPMA_matchFirst_cases (selPos : List Pos -> Pos) (selPair : List PosPair -> PosPair)
    {workF : List Pos} {workC : List PosPair} (hne : Not (workF = [] /\ workC = [])) :
    (workF = [] ->
      Exists fun pr => safeSelectANPMA (anpmaMatchFirstSelect selPos selPair) workF workC hne = .inr pr) /\
    (Not (workF = []) ->
      Exists fun pos => safeSelectANPMA (anpmaMatchFirstSelect selPos selPair) workF workC hne = .inl pos) := by
  constructor
  . intro hnil
    have hsm := safeSelectANPMA_mem (anpmaMatchFirstSelect selPos selPair) hne
    cases hq : safeSelectANPMA (anpmaMatchFirstSelect selPos selPair) workF workC hne with
    | inl p => rw [hq, hnil] at hsm; cases hsm
    | inr pr => exact Exists.intro pr rfl
  . intro hneF
    cases workF with
    | nil => exact False.elim (hneF rfl)
    | cons p0 rest =>
      unfold safeSelectANPMA anpmaMatchFirstSelect
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      by_cases hm : Membership.mem (p0 :: rest) (selPos (p0 :: rest))
      . simp only [hm, ite_true]; exact Exists.intro _ rfl
      . simp only [hm, ite_false]; exact Exists.intro p0 rfl

/-- Match-first selection yields a structurally two-phase `ANPMATree`. -/
theorem constructANPMATree_matchFirst_twoPhase {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (selPos : List Pos -> Pos) (selPair : List PosPair -> PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) :
    ANPMATreeTwoPhase (constructANPMATree ar L (anpmaMatchFirstSelect selPos selPair) prune) := by
  have hworkF_mono : forall (pref : PrefTerm F) (N : List PosPair) (pr : PosPair),
      anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune = [] ->
      anpmaWorkF (anpmaActive (renameIndexed L) pref (pr :: N)) pref prune = [] := by
    intro pref N pr hnil
    cases prune with
    | false => exact hnil
    | true =>
      cases hf : anpmaWorkF (anpmaActive (renameIndexed L) pref (pr :: N)) pref true with
      | nil => rfl
      | cons p _ =>
        have hfl := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self :
          Membership.mem (anpmaWorkF (anpmaActive (renameIndexed L) pref (pr :: N)) pref true) p)
        cases List.any_eq_true.mp hfl.2 with | intro r hr =>
          have hrf := List.mem_filter.mp hr.1; simp only [Bool.and_eq_true] at hrf
          have hcon : partConsistentWithN N r.1.2 = true :=
            (partConsistentWithN_iff N r.1.2).mpr (fun q hq hN =>
              (partConsistentWithN_iff (pr :: N) r.1.2).mp hrf.2.2 q hq (List.mem_cons_of_mem pr hN))
          have hpin : Membership.mem (anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref true) p :=
            List.mem_filter.mpr (And.intro hfl.1 (List.any_eq_true.mpr (Exists.intro r
              (And.intro (List.mem_filter.mpr (And.intro hrf.1
                (by simp only [Bool.and_eq_true]; exact And.intro hrf.2.1 hcon))) hr.2))))
          rw [hnil] at hpin; cases hpin
  have hfuel_props : forall (n : Nat) (pref : PrefTerm F) (E N : List PosPair),
      (anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune = [] ->
        ANPMATreeHasNoMatch (constructANPMATreeFuel ar L (renameIndexed L)
          (anpmaMatchFirstSelect selPos selPair) prune pref E N n)) /\
      ANPMATreeTwoPhase (constructANPMATreeFuel ar L (renameIndexed L)
        (anpmaMatchFirstSelect selPos selPair) prune pref E N n) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact And.intro (fun _ => ANPMATreeHasNoMatch.final _) (ANPMATreeTwoPhase.final _)
    | succ k ih =>
      intro pref E N; rw [constructANPMATreeFuel]; dsimp only
      by_cases hlr : anpmaActive (renameIndexed L) pref N = []
      . simp only [hlr, ite_true]; exact And.intro (fun _ => ANPMATreeHasNoMatch.final _) (ANPMATreeTwoPhase.final _)
      . simp only [hlr, ite_false]
        by_cases hwork : anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune = [] /\
            anpmaWorkC (anpmaActive (renameIndexed L) pref N) pref E = []
        . simp only [hwork]; exact And.intro (fun _ => ANPMATreeHasNoMatch.final _) (ANPMATreeTwoPhase.final _)
        . simp only [hwork, dite_false]
          by_cases hwf : anpmaWorkF (anpmaActive (renameIndexed L) pref N) pref prune = []
          . cases (safeSelectANPMA_matchFirst_cases selPos selPair hwork).1 hwf with | intro pr hpr =>
              rw [hpr]
              exact And.intro (fun _ => ANPMATreeHasNoMatch.consNode pr _ _ ((ih pref (pr :: E) N).1 hwf)
                  ((ih pref E (pr :: N)).1 (hworkF_mono pref N pr hwf)))
                (ANPMATreeTwoPhase.consNode pr _ _ ((ih pref (pr :: E) N).1 hwf)
                  ((ih pref E (pr :: N)).1 (hworkF_mono pref N pr hwf)))
          . cases (safeSelectANPMA_matchFirst_cases selPos selPair hwork).2 hwf with | intro pos hpos =>
              rw [hpos]
              refine And.intro (fun hnil => False.elim (hwf hnil))
                (ANPMATreeTwoPhase.matchNode pos _ _ (fun f ch hmem => ?_) (fun bt hbt => ?_))
              . simp only [List.mem_map] at hmem
                cases hmem with | intro f0 hf0 => rw [<- (Prod.mk.inj hf0.2).2]; exact (ih _ E N).2
              . cases hany : (anpmaActive (renameIndexed L) pref N).any (fun r => hasVarPrefixB r.1.1 pos) with
                | false => simp only [hany, Bool.false_eq_true, ite_false] at hbt; cases hbt
                | true => simp only [hany, ite_true, Option.some.injEq] at hbt; subst hbt; exact (ih _ E N).2
  let fuel := pendingPosCount (anpmaAllPositions L) (.var [] : PrefTerm F) + pendingPairsCount (anpmaAllPairs L) [] []
  rw [constructANPMATree_eq_fuel (anpmaMatchFirstSelect selPos selPair) prune hroot fuel (Nat.le_refl _)]
  exact (hfuel_props fuel (.var []) [] []).2

/-- Corollary 5.6 (`cor5_6_anpma_termination_and_two_phase`): every constructed ANPMA has finite
positive state count, evaluation depth bounded by `|allPos| + |allPairs|` on every term `t`, and
under match-first selection is structurally two-phase and agrees identically with `twoPhaseAPMACAMatch`. -/
theorem cor5_6_anpma_termination_and_two_phase {F V W I : Type}
    [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)}
    (select : List Pos -> List PosPair -> Sum Pos PosPair)
    (selPos : List Pos -> Pos) (selPair : List PosPair -> PosPair) (prune : Bool)
    (hroot : ANPMARootPrecond ar L) :
    let tree := constructANPMATree ar L select prune
    let M := constructANPMA ar L select prune
    let hord := compileANPMA_forwardOrdered tree
    0 < M.numStates /\
    (forall t : Term F W,
      evalDepthANPMAFrom M hord t 0 <= (anpmaAllPositions L).length + (anpmaAllPairs L).length) /\
    ANPMATreeTwoPhase (constructANPMATree ar L (anpmaMatchFirstSelect selPos selPair) prune) /\
    (forall t : Term F W, t.WellArity ar -> forall orig : IndexedPattern F V I,
      Membership.mem (matchANPMA ar L (anpmaMatchFirstSelect selPos selPair) prune t) orig <->
        Membership.mem (twoPhaseAPMACAMatch ar L selPos prune selPair t) orig) := by
  dsimp only
  let tree := constructANPMATree ar L select prune
  refine And.intro
    (by change 0 < (compileANPMATree 0 tree).length; rw [length_compileANPMATree]; exact anpmaTree_size_pos tree)
    (And.intro ?_ (And.intro (constructANPMATree_matchFirst_twoPhase selPos selPair prune hroot) ?_))
  . intro t
    dsimp only [constructANPMA]
    rw [(matchANPMA_compile_eq tree t).2]
    exact Nat.le_trans
      (validANPMANode_depth_le hroot (constructANPMATree_valid select prune hroot) (anpmaNodeProps_root hroot) t)
      (Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _))
  . intro t hwt orig
    exact (thm5_5_correctness_anpma (W := W) (anpmaMatchFirstSelect selPos selPair) prune hroot t hwt orig).trans
      (cor4_8_apma_ca_two_phase (W := W) selPos prune selPair hroot.1 hroot.2.1 hroot.2.2 t hwt orig).symm

/-! ## Section 5: ANPMA Redundancy (`Def. 5.6`), Worked Witnesses (`Fig. 5`, `Fig. 6`), and Atlas -/

/-- Forward-ordered `ANPMAStep` strictly increases the state index (`s < s'`). -/
theorem anpmaStep_lt {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) {t : Term F W} {s s' : Nat}
    (hst : ANPMAStep M t s s') : s < s' := by
  have hsp := hord s
  unfold ANPMAStep at hst
  cases hget : M.states[s]? with
  | none => simp only [hget] at hst
  | some st =>
    simp only [hget] at hst hsp
    cases st with
    | finalSt _ => exact False.elim hst
    | matchSt pos edges botT =>
      cases hhd : termHeadFun? t pos with
      | none => simp only [hhd] at hst; exact (hsp.2 s' hst).1
      | some f =>
        simp only [hhd] at hst
        cases hlu : assocLookup edges f with
        | some tgt =>
          simp only [hlu] at hst; subst hst
          exact (hsp.1 f s' (mem_of_assocLookup_eq_some hlu)).1
        | none => simp only [hlu] at hst; exact (hsp.2 s' hst).1
    | consSt pr eqT neqT =>
      cases hb : termSubtermEqB t pr.fst pr.snd with
      | true => simp only [hb, ite_true] at hst; subst hst; exact hsp.1
      | false => simp only [hb, Bool.false_eq_true, ite_false] at hst; subst hst; exact hsp.2.2.1

/-- Forward-ordered `ANPMAReachesState` is monotone in state indices (`s <= tgt`). -/
theorem anpmaReachesState_le {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {M : ANPMA F V I} (hord : M.ForwardOrdered) {t : Term F W} {s tgt : Nat}
    (hr : ANPMAReachesState M t s tgt) : s <= tgt := by
  induction hr with
  | refl u => exact Nat.le_refl u
  | step hst _ ih => exact Nat.le_trans (Nat.le_of_lt (anpmaStep_lt hord hst)) ih

/-- Definition 5.6 (dead state): a state `s` is dead iff every well-arity term reaching `s` returns `[]`. -/
def ANPMAStateDead {F V W I : Type} [DecidableEq F] [DecidableEq W] (ar : F -> Nat)
    (M : ANPMA F V I) (hord : M.ForwardOrdered) (s : Nat) : Prop :=
  forall t : Term F W, t.WellArity ar -> ANPMAReachesState M t 0 s -> matchANPMAFrom M hord t s = []

/-- Definition 5.6 (`f`-redundant match state): `s` with an `f`-edge always evaluates identically to
`delta(s, f)` on every well-arity term reaching `s`. -/
def ANPMAStateFunRedundant {F V W I : Type} [DecidableEq F] [DecidableEq W] (ar : F -> Nat)
    (M : ANPMA F V I) (hord : M.ForwardOrdered) (s : Nat) (f : F) : Prop :=
  Exists fun s_f : Nat =>
    M.deltaM_f s f = some s_f /\
    forall t : Term F W, t.WellArity ar -> ANPMAReachesState M t 0 s ->
      matchANPMAFrom M hord t s = matchANPMAFrom M hord t s_f

/-- Definition 5.6 (`bot`-redundant match state): `s` with a `bot`-edge always evaluates identically
to `delta(s, bot)` on every well-arity term reaching `s`. -/
def ANPMAStateBotRedundant {F V W I : Type} [DecidableEq F] [DecidableEq W] (ar : F -> Nat)
    (M : ANPMA F V I) (hord : M.ForwardOrdered) (s : Nat) : Prop :=
  Exists fun s_bot : Nat =>
    M.deltaM_bot s = some s_bot /\
    forall t : Term F W, t.WellArity ar -> ANPMAReachesState M t 0 s ->
      matchANPMAFrom M hord t s = matchANPMAFrom M hord t s_bot

/-- Definition 5.6 (`check`-redundant consistency state): `s` always evaluates identically to
`delta(s, check)` on every well-arity term reaching `s`. -/
def ANPMAStateEqRedundant {F V W I : Type} [DecidableEq F] [DecidableEq W] (ar : F -> Nat)
    (M : ANPMA F V I) (hord : M.ForwardOrdered) (s : Nat) : Prop :=
  Exists fun eqT : Nat =>
    M.deltaC s true = some eqT /\
    forall t : Term F W, t.WellArity ar -> ANPMAReachesState M t 0 s ->
      matchANPMAFrom M hord t s = matchANPMAFrom M hord t eqT

/-- Definition 5.6 (`cross`-redundant consistency state): `s` always evaluates identically to
`delta(s, cross)` on every well-arity term reaching `s`. -/
def ANPMAStateNeqRedundant {F V W I : Type} [DecidableEq F] [DecidableEq W] (ar : F -> Nat)
    (M : ANPMA F V I) (hord : M.ForwardOrdered) (s : Nat) : Prop :=
  Exists fun neqT : Nat =>
    M.deltaC s false = some neqT /\
    forall t : Term F W, t.WellArity ar -> ANPMAReachesState M t 0 s ->
      matchANPMAFrom M hord t s = matchANPMAFrom M hord t neqT

/-- Helper: a consistency state where every reachable well-arity term satisfies `t[p] = t[q]` is
`check`-redundant (`ANPMAStateEqRedundant`). -/
theorem anpmaStateEqRedundant_of_forced {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {ar : F -> Nat} {M : ANPMA F V I} (hord : M.ForwardOrdered)
    {s : Nat} {pr : PosPair} {eqT neqT : Nat}
    (hs : M.states[s]? = some (.consSt pr eqT neqT))
    (hforced : forall t : Term F W, t.WellArity ar -> ANPMAReachesState M t 0 s ->
      termSubtermEq t pr.fst pr.snd) :
    ANPMAStateEqRedundant (W := W) ar M hord s := by
  refine Exists.intro eqT (And.intro (by simp [ANPMA.deltaC, hs]) (fun t hwt hr => ?_))
  unfold matchANPMAFrom
  rw [evalANPMAWithDepthFrom_cons_eq hord t hs ((termSubtermEqB_iff t pr.fst pr.snd).mpr (hforced t hwt hr))]

/-- Helper: a consistency state where every reachable well-arity term satisfies `t[p] != t[q]` is
`cross`-redundant (`ANPMAStateNeqRedundant`). -/
theorem anpmaStateNeqRedundant_of_forced {F V W I : Type} [DecidableEq F] [DecidableEq W]
    {ar : F -> Nat} {M : ANPMA F V I} (hord : M.ForwardOrdered)
    {s : Nat} {pr : PosPair} {eqT neqT : Nat}
    (hs : M.states[s]? = some (.consSt pr eqT neqT))
    (hforced : forall t : Term F W, t.WellArity ar -> ANPMAReachesState M t 0 s ->
      Not (termSubtermEq t pr.fst pr.snd)) :
    ANPMAStateNeqRedundant (W := W) ar M hord s := by
  refine Exists.intro neqT (And.intro (by simp [ANPMA.deltaC, hs]) (fun t hwt hr => ?_))
  have hbf : termSubtermEqB t pr.fst pr.snd = false := by
    cases hb : termSubtermEqB t pr.fst pr.snd with
    | false => rfl
    | true => exact False.elim (hforced t hwt hr ((termSubtermEqB_iff t pr.fst pr.snd).mp hb))
  unfold matchANPMAFrom
  rw [evalANPMAWithDepthFrom_cons_neq hord t hs hbf]

/-! ### Worked Witness 1: `Fig. 5` (`L = {f(x, x), f(a, b)}`, `Sec. 5.1`) -/

/-- Signature arity for `Fig. 5` and ancestor-`bot` witnesses (`0 = f/2`, `1 = a/0`, `2 = b/0`, `3 = u/1`). -/
def fig5Arity : Nat -> Nat
  | 0 => 2
  | 3 => 1
  | _ => 0

/-- Pattern family of `Fig. 5`: `l1 = f(x, x)` (index `1`) and `l2 = f(a, b)` (index `2`). -/
def fig5Patterns : List (IndexedPattern Nat Nat Nat) :=
  [(.app 0 [.var 0, .var 0], 1), (.app 0 [.app 1 [], .app 2 []], 2)]

/-- Canonical position pair `{1, 2}` used in `Fig. 5` and `Fig. 6`. -/
def fig5PosPair12 : PosPair := { fst := [1], snd := [2], isLt := rfl }

/-- Match-first ANPMA selector: chooses the first pending match position, else the first pending pair. -/
def fig5SelectMatchFirst (workF : List Pos) (workC : List PosPair) : Sum Pos PosPair :=
  match workF with
  | p :: _ => .inl p
  | [] => match workC with
    | pr :: _ => .inr pr
    | [] => .inl []

/-- Consistency-first ANPMA selector: chooses the first pending pair whenever available, else the first
pending match position. -/
def fig5SelectConsFirst (workF : List Pos) (workC : List PosPair) : Sum Pos PosPair :=
  match workC with
  | pr :: _ => .inr pr
  | [] => match workF with
    | p :: _ => .inl p
    | [] => .inl []

/-- Root precondition witness for `fig5Patterns` under `fig5Arity`. -/
theorem fig5RootPrecond : ANPMARootPrecond fig5Arity fig5Patterns := by
  refine And.intro (by intro h; cases h) (And.intro ?_ ?_)
  . intro pr hpr
    simp only [fig5Patterns, List.mem_cons, List.not_mem_nil, or_false] at hpr
    cases hpr with
    | inl heq =>
      subst heq
      refine And.intro rfl (Term.WellArity.app rfl (fun c hc => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases hc with | inl h => subst h; exact Term.WellArity.var _ | inr h => subst h; exact Term.WellArity.var _
    | inr heq =>
      subst heq
      refine And.intro rfl (Term.WellArity.app rfl (fun c hc => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases hc with
      | inl h => subst h; exact Term.WellArity.app rfl (fun _ hm => by cases hm)
      | inr h => subst h; exact Term.WellArity.app rfl (fun _ hm => by cases hm)
  . intro p q hp hq hi
    simp only [fig5Patterns, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    cases hp with
    | inl h1 => subst h1; cases hq with | inl h2 => subst h2; rfl | inr h2 => subst h2; cases hi
    | inr h1 => subst h1; cases hq with | inl h2 => subst h2; cases hi | inr h2 => subst h2; rfl

/-- Helper: `termSubtermEqB t p q = true` whenever `t[p]` and `t[q]` both equal `some u`. -/
theorem termSubtermEqB_eq_true_of_same {F W : Type} [DecidableEq F] [DecidableEq W]
    {t : Term F W} {p q : Pos} {u : Term F W}
    (hp : termSubterm? t p = some u) (hq : termSubterm? t q = some u) :
    termSubtermEqB t p q = true :=
  (termSubtermEqB_iff t p q).mpr (Exists.intro u (And.intro hp hq))

/-- Helper: `termSubtermEqB t p q = false` whenever `t[p]` and `t[q]` have distinct head symbols. -/
theorem termSubtermEqB_eq_false_of_head_ne {F W : Type} [DecidableEq F] [DecidableEq W]
    {t : Term F W} {p q : Pos} {f g : F}
    (hp : termHeadFun? t p = some f) (hq : termHeadFun? t q = some g) (hne : Not (f = g)) :
    termSubtermEqB t p q = false := by
  cases hb : termSubtermEqB t p q with
  | false => rfl
  | true =>
    cases (termSubtermEqB_iff t p q).mp hb with | intro u hu =>
      simp only [termHeadFun?] at hp hq
      rw [hu.1] at hp; rw [hu.2] at hq
      exact False.elim (hne (Option.some.inj (hp.symm.trans hq)))

/-- Helper: single-step unfolding of `constructANPMATreeFuel` at a final leaf (empty active set or
empty match and consistency worklists). -/
theorem constructANPMATreeFuel_final {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {Lr : List (RenamedPattern F I)}
    {select : List Pos -> List PosPair -> Sum Pos PosPair} {prune : Bool}
    {pref : PrefTerm F} {E N : List PosPair} {fuel : Nat}
    (hstop : anpmaActive Lr pref N = [] \/
      (anpmaWorkF (anpmaActive Lr pref N) pref prune = [] /\
       anpmaWorkC (anpmaActive Lr pref N) pref E = [])) :
    constructANPMATreeFuel ar L Lr select prune pref E N (fuel + 1) =
      .final (anpmaFinalPats L (anpmaActive Lr pref N)) := by
  rw [constructANPMATreeFuel]; dsimp only
  cases hstop with
  | inl hnil => simp only [hnil, ite_true]
  | inr hws =>
    by_cases hlr : anpmaActive Lr pref N = []
    . simp only [hlr, ite_true]
    . simp only [hlr, ite_false]; rw [dite_eq_left_of_eq_true (eq_true hws)]

/-- Helper: single-step unfolding of `constructANPMATreeFuel` at a `.matchNode`. -/
theorem constructANPMATreeFuel_match {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {Lr : List (RenamedPattern F I)}
    {select : List Pos -> List PosPair -> Sum Pos PosPair} {prune : Bool}
    {pref : PrefTerm F} {E N : List PosPair} {fuel : Nat} {pos : Pos}
    (hlr : Not (anpmaActive Lr pref N = []))
    (hwork : Not (anpmaWorkF (anpmaActive Lr pref N) pref prune = [] /\
      anpmaWorkC (anpmaActive Lr pref N) pref E = []))
    (hsel : safeSelectANPMA select (anpmaWorkF (anpmaActive Lr pref N) pref prune)
      (anpmaWorkC (anpmaActive Lr pref N) pref E) hwork = .inl pos) :
    let Lr' := anpmaActive Lr pref N
    let fs := dedupList (Lr'.filterMap (fun r => termHeadFun? r.1.1 pos))
    constructANPMATreeFuel ar L Lr select prune pref E N (fuel + 1) =
      .matchNode pos
        (fs.map (fun f =>
          (f, constructANPMATreeFuel ar L Lr select prune
            (prefReplace pref pos (.app f (prefVars pos (ar f)))) E N fuel)))
        (if Lr'.any (fun r => hasVarPrefixB r.1.1 pos) then
          some (constructANPMATreeFuel ar L Lr select prune
            (prefReplace pref pos (.bot pos fs)) E N fuel)
        else none) := by
  rw [constructANPMATreeFuel]; dsimp only
  simp only [hlr, ite_false, hwork, dite_false, hsel]

/-- Helper: single-step unfolding of `constructANPMATreeFuel` at a `.consNode`. -/
theorem constructANPMATreeFuel_cons {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {Lr : List (RenamedPattern F I)}
    {select : List Pos -> List PosPair -> Sum Pos PosPair} {prune : Bool}
    {pref : PrefTerm F} {E N : List PosPair} {fuel : Nat} {pr : PosPair}
    (hlr : Not (anpmaActive Lr pref N = []))
    (hwork : Not (anpmaWorkF (anpmaActive Lr pref N) pref prune = [] /\
      anpmaWorkC (anpmaActive Lr pref N) pref E = []))
    (hsel : safeSelectANPMA select (anpmaWorkF (anpmaActive Lr pref N) pref prune)
      (anpmaWorkC (anpmaActive Lr pref N) pref E) hwork = .inr pr) :
    constructANPMATreeFuel ar L Lr select prune pref E N (fuel + 1) =
      .consNode pr
        (constructANPMATreeFuel ar L Lr select prune pref (pr :: E) N fuel)
        (constructANPMATreeFuel ar L Lr select prune pref E (pr :: N) fuel) := by
  rw [constructANPMATreeFuel]; dsimp only
  simp only [hlr, ite_false, hwork, dite_false, hsel]

/-- Empty partition has zero canonical position pairs. -/
theorem partitionPairs_nil : partitionPairs [] = [] := rfl

/-- Canonical `partitionPairs` computation on the single pair class `[[[1], [2]]]`. -/
theorem partitionPairs_singleton_12 : partitionPairs [[[1], [2]]] = [fig5PosPair12] := by
  have hcm : classPairs [[1], [2]] = [fig5PosPair12] := by
    simp only [classPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, mkPosPair?, posCmp, fig5PosPair12]
    decide
  simp only [partitionPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hcm]
  decide

/-- Explicit expected 12-state `ANPMATree` for `Fig. 5` under `fig5SelectMatchFirst` (`prune = true`). -/
def fig5ExpectedTree : ANPMATree Nat Nat Nat :=
  let l1 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .var 0], 1)
  let l2 : IndexedPattern Nat Nat Nat := (.app 0 [.app 1 [], .app 2 []], 2)
  .matchNode [] [(0,
    .matchNode [1] [(1,
      .matchNode [2] [(2,
        .consNode fig5PosPair12 (.final [l1, l2]) (.final [l2]))]
        (some (.consNode fig5PosPair12 (.final [l1]) (.final []))))]
      (some (.consNode fig5PosPair12 (.final [l1]) (.final []))))] none

/-- Explicit expected 10-state `ANPMATree` for `Fig. 5` under `fig5SelectConsFirst` (`prune = true`). -/
def fig5ConsExpectedTree : ANPMATree Nat Nat Nat :=
  let l1 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .var 0], 1)
  let l2 : IndexedPattern Nat Nat Nat := (.app 0 [.app 1 [], .app 2 []], 2)
  .matchNode [] [(0,
    .consNode fig5PosPair12
      (.matchNode [1] [(1,
        .matchNode [2] [(2, .final [l1, l2])] (some (.final [l1])))]
        (some (.final [l1])))
      (.matchNode [1] [(1,
        .matchNode [2] [(2, .final [l2])] none)] none))] none

/-- Renamed form of `fig5Patterns` computed via `renameIndexed`. -/
theorem renameIndexed_fig5Patterns :
    renameIndexed fig5Patterns =
      [((.app 0 [.var [1], .var [2]], [[[1], [2]]]), 1),
       ((.app 0 [.app 1 [], .app 2 []], []), 2)] := by
  simp [renameIndexed, fig5Patterns, renameTerm, rename1, rename1.rename1List,
    renamePartition, varPositions, termFringe, termFringeList, termSubterm?, getChild1?, dedupList]

/-- Fuel bound for `fig5Patterns`: `pendingPosCount + pendingPairsCount <= 4`. -/
theorem fig5_fuel_le :
    pendingPosCount (anpmaAllPositions fig5Patterns) (.var [] : PrefTerm Nat) +
      pendingPairsCount (anpmaAllPairs fig5Patterns) [] [] <= 4 := by
  have hallP : anpmaAllPositions fig5Patterns = [[], [1], [2]] := by
    simp [anpmaAllPositions, patternsAllPositions, renameIndexed_fig5Patterns,
      termPositions, termPositionsList, dedupList]
  have hallC : anpmaAllPairs fig5Patterns = [fig5PosPair12] := by
    simp only [anpmaAllPairs, allPartitionPairs, renameIndexed_fig5Patterns,
      List.map, List.flatMap, partitionPairs_singleton_12, partitionPairs_nil]
    decide
  rw [hallP, hallC]; decide

/-- Helper `prefVars` evaluations over `Nat` symbols for arity `0` and `2`. -/
theorem prefVars_evals :
    (forall p : Pos, (prefVars p 0 : List (PrefTerm Nat)) = []) /\
    (prefVars [] 2 : List (PrefTerm Nat)) = [.var [1], .var [2]] /\
    (prefVars [1] 2 : List (PrefTerm Nat)) = [.var [1, 1], .var [1, 2]] :=
  And.intro (fun _ => rfl) (And.intro rfl rfl)

/-- `constructANPMATree` on `fig5Patterns` with `fig5SelectMatchFirst` equals `fig5ExpectedTree`. -/
theorem fig5_tree_matchFirst_eq :
    constructANPMATree fig5Arity fig5Patterns fig5SelectMatchFirst true = fig5ExpectedTree := by
  have hpv := prefVars_evals
  rw [constructANPMATree_eq_fuel fig5SelectMatchFirst true fig5RootPrecond 4 fig5_fuel_le,
    renameIndexed_fig5Patterns]
  rw [constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    safeSelectANPMA, prefUnifiesB, prefFringe, prefReplace, hpv.2.1, prefSubterm?, termHeadFun?,
    termSubterm?, hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12,
    partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB, prefFringe, prefFringeList,
    prefReplace, setChild1, hpv.1, prefSubterm?, getChild1?, termHeadFun?, termSubterm?,
    hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12, partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB, prefFringe, prefFringeList,
    prefReplace, setChild1, hpv.1, prefSubterm?, getChild1?, termHeadFun?, termSubterm?,
    hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12, partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel]
  simp [fig5Patterns, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    anpmaFinalPats, safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB, prefFringe,
    prefFringeList, prefSubterm?, getChild1?, termHeadFun?, termSubterm?, partConsistentWithN,
    partitionPairs_singleton_12, partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel]
  simp [anpmaActive, anpmaFinalPats, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
    partConsistentWithN, partitionPairs_singleton_12, partitionPairs_nil, fig5PosPair12]
  rfl

/-- `constructANPMATree` on `fig5Patterns` with `fig5SelectConsFirst` equals `fig5ConsExpectedTree`. -/
theorem fig5_tree_consFirst_eq :
    constructANPMATree fig5Arity fig5Patterns fig5SelectConsFirst true = fig5ConsExpectedTree := by
  have hpv := prefVars_evals
  rw [constructANPMATree_eq_fuel fig5SelectConsFirst true fig5RootPrecond 4 fig5_fuel_le,
    renameIndexed_fig5Patterns]
  rw [constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectConsFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    safeSelectANPMA, prefUnifiesB, prefFringe, prefReplace, hpv.2.1, prefSubterm?, termHeadFun?,
    termSubterm?, hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12,
    partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel]
  simp [fig5SelectConsFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC, safeSelectANPMA,
    prefUnifiesB, prefUnifiesB.prefUnifiesListB, prefFringe, prefFringeList, prefSubterm?,
    getChild1?, termHeadFun?, termSubterm?, partConsistentWithN, partitionPairs_singleton_12,
    partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectConsFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB, prefFringe, prefFringeList,
    prefReplace, setChild1, hpv.1, prefSubterm?, getChild1?, termHeadFun?, termSubterm?,
    hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12, partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel]
  simp [fig5Patterns, fig5Arity, fig5SelectConsFirst, fig5PosPair12, anpmaActive, anpmaWorkF,
    anpmaWorkC, anpmaFinalPats, safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
    prefFringe, prefFringeList, prefReplace, setChild1, hpv.1, prefSubterm?, getChild1?,
    termHeadFun?, termSubterm?, hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12,
    partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel]
  simp [anpmaActive, anpmaFinalPats, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
    partConsistentWithN, partitionPairs_singleton_12, partitionPairs_nil, fig5PosPair12]
  rfl

/-- Worked witness (`Fig. 5`, `Sec. 5.1`):
1. `constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true` recovers the exact 12-state ANPMA
   of `Fig. 5` (`3` match states, `3` consistency states, `6` final states, `0 in statesM`,
   `StatesPartition`, `IsTree`).
2. Certifies exact outputs on `f(a, a) -> [l1]`, `f(a, b) -> [l2]`, `f(b, b) -> [l1]`,
   `f(u(a), u(a)) -> [l1]`, `f(b, a) -> []`, and non-matching root constants `a -> []`, `b -> []`.
3. Certifies why `L != []` is required at root: empty `L` yields `0 in statesF` and `0 not in statesM`.
4. Certifies consistency-first selector sensitivity (`10` states vs. `12` states, identical semantics).
5. Certifies that the grey `{1, 2}` state (state `3`, under `f(a, b)`) is `ANPMAStateNeqRedundant`. -/
theorem fig5_anpma_worked_witness :
    let tMatch := constructANPMATree fig5Arity fig5Patterns fig5SelectMatchFirst true
    let M := constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true
    let hord := compileANPMA_forwardOrdered tMatch
    let Mcons := constructANPMA fig5Arity fig5Patterns fig5SelectConsFirst true
    let Mempty := constructANPMA fig5Arity ([] : List (IndexedPattern Nat Nat Nat)) fig5SelectMatchFirst true
    let l1 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .var 0], 1)
    let l2 : IndexedPattern Nat Nat Nat := (.app 0 [.app 1 [], .app 2 []], 2)
    let tAA : Term Nat Nat := .app 0 [.app 1 [], .app 1 []]
    let tAB : Term Nat Nat := .app 0 [.app 1 [], .app 2 []]
    let tBB : Term Nat Nat := .app 0 [.app 2 [], .app 2 []]
    let tUU : Term Nat Nat := .app 0 [.app 3 [.app 1 []], .app 3 [.app 1 []]]
    let tBA : Term Nat Nat := .app 0 [.app 2 [], .app 1 []]
    (M.numStates = 12 /\ M.statesM.length = 3 /\ M.statesC.length = 3 /\ M.statesF.length = 6 /\
      Membership.mem M.statesM 0 /\ M.StatesPartition /\ M.IsTree) /\
    (matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true tAA = [l1] /\
      matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true tAB = [l2] /\
      matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true tBB = [l1] /\
      matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true tUU = [l1] /\
      matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true tBA = [] /\
      matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true (.app 1 [] : Term Nat Nat) = [] /\
      matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true (.app 2 [] : Term Nat Nat) = []) /\
    (Mempty.states[0]? = some (.finalSt []) /\ Membership.mem Mempty.statesF 0 /\
      Not (Membership.mem Mempty.statesM 0)) /\
    (Mcons.numStates = 10 /\ Not (Mcons.numStates = M.numStates) /\
      forall t : Term Nat Nat, t.WellArity fig5Arity -> forall orig,
        Membership.mem (matchANPMA fig5Arity fig5Patterns fig5SelectConsFirst true t) orig <->
          Membership.mem (matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true t) orig) /\
    (M.states[3]? = some (.consSt fig5PosPair12 4 5) /\
      ANPMAStateNeqRedundant (W := Nat) fig5Arity M hord 3) := by
  dsimp only
  let tMatch := constructANPMATree fig5Arity fig5Patterns fig5SelectMatchFirst true
  have hord := compileANPMA_forwardOrdered tMatch
  have hM_eq : constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true =
      compileANPMA fig5ExpectedTree := by
    dsimp only [constructANPMA]; exact congrArg compileANPMA fig5_tree_matchFirst_eq
  have hMc_eq : constructANPMA fig5Arity fig5Patterns fig5SelectConsFirst true =
      compileANPMA fig5ConsExpectedTree := by
    dsimp only [constructANPMA]; exact congrArg compileANPMA fig5_tree_consFirst_eq
  have hpr := lem5_2_anpma_proper_construction fig5SelectMatchFirst true fig5RootPrecond
  have hst0 : (constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true).states[0]? =
      some (.matchSt [] [(0, 1)] none) := by rw [hM_eq]; rfl
  have hst1 : (constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true).states[1]? =
      some (.matchSt [1] [(1, 2)] (some 9)) := by rw [hM_eq]; rfl
  have hst2 : (constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true).states[2]? =
      some (.matchSt [2] [(2, 3)] (some 6)) := by rw [hM_eq]; rfl
  have hst3 : (constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true).states[3]? =
      some (.consSt fig5PosPair12 4 5) := by rw [hM_eq]; rfl
  have hred3 : ANPMAStateNeqRedundant (W := Nat) fig5Arity
      (constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true) hord 3 := by
    refine anpmaStateNeqRedundant_of_forced hord hst3 (fun t _ hr => ?_)
    have hst0' : (compileANPMA tMatch).states[0]? = some (.matchSt [] [(0, 1)] none) := hst0
    have hst1' : (compileANPMA tMatch).states[1]? = some (.matchSt [1] [(1, 2)] (some 9)) := hst1
    have hst2' : (compileANPMA tMatch).states[2]? = some (.matchSt [2] [(2, 3)] (some 6)) := hst2
    have hstep1 : forall {s pos f0 tgt bT} {s' : Nat},
        (compileANPMA tMatch).states[s]? = some (.matchSt pos [(f0, tgt)] bT) ->
        (forall b, bT = some b -> 3 < b) ->
        ANPMAStep (compileANPMA tMatch) t s s' -> ANPMAReachesState (compileANPMA tMatch) t s' 3 ->
        termHeadFun? t pos = some f0 /\ s' = tgt := by
      intro s pos f0 tgt bT s' hs hbt hst hrem
      unfold ANPMAStep at hst; rw [hs] at hst; dsimp only at hst
      cases hhd : termHeadFun? t pos with
      | none =>
        simp only [hhd] at hst; cases bT with
        | none => cases hst
        | some b => cases hst; exact False.elim (Nat.not_lt_of_ge (anpmaReachesState_le hord hrem) (hbt s' rfl))
      | some f =>
        simp only [hhd] at hst
        cases hlu : assocLookup [(f0, tgt)] f with
        | none =>
          simp only [hlu] at hst; cases bT with
          | none => cases hst
          | some b => cases hst; exact False.elim (Nat.not_lt_of_ge (anpmaReachesState_le hord hrem) (hbt s' rfl))
        | some nxt =>
          have hm := mem_of_assocLookup_eq_some hlu
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          simp only [hlu] at hst; exact And.intro (by rw [hm.1]) (hst.trans hm.2)
    cases hr with | step hs0 hr1 =>
      have h0 := hstep1 hst0' (fun _ h => by cases h) hs0 hr1; rw [h0.2] at hr1
      cases hr1 with | step hs1 hr2 =>
        have h1 := hstep1 hst1' (fun _ h => by cases h; decide) hs1 hr2; rw [h1.2] at hr2
        cases hr2 with | step hs2 hr3 =>
          have h2 := hstep1 hst2' (fun _ h => by cases h; decide) hs2 hr3
          intro heq12; cases heq12 with | intro u hu =>
            have hh1 := h1.1; have hh2 := h2.1
            simp only [termHeadFun?] at hh1 hh2; simp only [fig5PosPair12] at hu
            rw [hu.1] at hh1; rw [hu.2] at hh2; cases hh1.symm.trans hh2
  have heval_m : forall t : Term Nat Nat,
      matchANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true t = evalANPMATree fig5ExpectedTree t :=
    fun t =>
      ((matchANPMA_compile_eq tMatch t).1).trans (congrArg (fun tr => evalANPMATree tr t) fig5_tree_matchFirst_eq)
  have hEmpty_tree : constructANPMATree fig5Arity ([] : List (IndexedPattern Nat Nat Nat))
      fig5SelectMatchFirst true = .final [] := by unfold constructANPMATree; rw [constructANPMATreeAux]; rfl
  have hEmpty_M : constructANPMA fig5Arity ([] : List (IndexedPattern Nat Nat Nat))
      fig5SelectMatchFirst true = compileANPMA (.final []) := by dsimp only [constructANPMA]; rw [hEmpty_tree]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro hst3 hred3))))
  . refine And.intro (by rw [hM_eq]; rfl) (And.intro (by rw [hM_eq]; rfl)
      (And.intro (by rw [hM_eq]; rfl) (And.intro (by rw [hM_eq]; rfl)
        (And.intro hpr.2.1.2.1 (And.intro hpr.2.2.1 hpr.2.1)))))
  . refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
    . rw [heval_m]; unfold evalANPMATree fig5ExpectedTree
      rw [evalANPMATreeWithDepth_match_edge_some rfl rfl, evalANPMATreeWithDepth_match_edge_some rfl rfl,
        evalANPMATreeWithDepth_match_edge_none rfl rfl]; dsimp only
      rw [evalANPMATreeWithDepth_cons, termSubtermEqB_eq_true_of_same (u := .app 1 []) rfl rfl]
      simp only [ite_true, evalANPMATreeWithDepth_final]
    . rw [heval_m]; unfold evalANPMATree fig5ExpectedTree
      rw [evalANPMATreeWithDepth_match_edge_some rfl rfl, evalANPMATreeWithDepth_match_edge_some rfl rfl,
        evalANPMATreeWithDepth_match_edge_some rfl rfl, evalANPMATreeWithDepth_cons,
        termSubtermEqB_eq_false_of_head_ne (f := 1) (g := 2) rfl rfl (by decide)]
      simp only [Bool.false_eq_true, ite_false, evalANPMATreeWithDepth_final]
    . rw [heval_m]; unfold evalANPMATree fig5ExpectedTree
      rw [evalANPMATreeWithDepth_match_edge_some rfl rfl, evalANPMATreeWithDepth_match_edge_none rfl rfl]; dsimp only
      rw [evalANPMATreeWithDepth_cons, termSubtermEqB_eq_true_of_same (u := .app 2 []) rfl rfl]
      simp only [ite_true, evalANPMATreeWithDepth_final]
    . rw [heval_m]; unfold evalANPMATree fig5ExpectedTree
      rw [evalANPMATreeWithDepth_match_edge_some rfl rfl, evalANPMATreeWithDepth_match_edge_none rfl rfl]; dsimp only
      rw [evalANPMATreeWithDepth_cons, termSubtermEqB_eq_true_of_same (u := .app 3 [.app 1 []]) rfl rfl]
      simp only [ite_true, evalANPMATreeWithDepth_final]
    . rw [heval_m]; unfold evalANPMATree fig5ExpectedTree
      rw [evalANPMATreeWithDepth_match_edge_some rfl rfl, evalANPMATreeWithDepth_match_edge_none rfl rfl]; dsimp only
      rw [evalANPMATreeWithDepth_cons, termSubtermEqB_eq_false_of_head_ne (f := 2) (g := 1) rfl rfl (by decide)]
      simp only [Bool.false_eq_true, ite_false, evalANPMATreeWithDepth_final]
    . rw [heval_m]; unfold evalANPMATree fig5ExpectedTree; rw [evalANPMATreeWithDepth_match_edge_none rfl rfl]
    . rw [heval_m]; unfold evalANPMATree fig5ExpectedTree; rw [evalANPMATreeWithDepth_match_edge_none rfl rfl]
  . refine And.intro (by rw [hEmpty_M]; rfl) (And.intro (by rw [hEmpty_M]; decide) (by rw [hEmpty_M]; decide))
  . refine And.intro (by rw [hMc_eq]; rfl) (And.intro (by rw [hMc_eq, hM_eq]; decide) ?_)
    intro t hwt orig
    exact (thm5_5_correctness_anpma (W := Nat) fig5SelectConsFirst true fig5RootPrecond t hwt orig).trans
      (thm5_5_correctness_anpma (W := Nat) fig5SelectMatchFirst true fig5RootPrecond t hwt orig).symm

/-! ### Worked Witness 2: Ancestor-`bot` Pruning Guard and `BotNoHead` (`App. A` / `Sec. 5`) -/

/-- General `BotNoHead` exclusion: at any `.bot bp fs` node satisfied by `t`, no symbol `f in fs`
occurs at `p` in `t` (hence no pattern requiring `f` at `p` matches `t`), and every active pattern
under `ANPMANodeProps` has neither a function head at `p` nor any defined strict descendant below `p`. -/
theorem botNoHead_rejects_head_and_descendant {F V W I : Type}
    [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    {ar : F -> Nat} {L : List (IndexedPattern F V I)} {pref : PrefTerm F} {N : List PosPair}
    {t : Term F W} {p bp : Pos} {fs : List F}
    (hprops : ANPMANodeProps ar L pref N) (hsat : PrefSat pref t)
    (hbot : prefSubterm? pref p = some (.bot bp fs)) :
    (forall f, Membership.mem fs f -> Not (termHeadFun? t p = some f)) /\
    (forall (f : F) (ell : Term F V), Membership.mem fs f -> termHeadFun? ell p = some f ->
      Not (TermMatches ell t)) /\
    (forall r, Membership.mem (anpmaActive (renameIndexed L) pref N) r ->
      termHeadFun? r.1.1 p = none /\
      forall i q, termSubterm? r.1.1 (p ++ i :: q) = none) := by
  have hno_t : forall f, Membership.mem fs f -> Not (termHeadFun? t p = some f) := by
    intro f hf hhd
    cases prefSat_subterm hsat hbot with | intro u hu =>
      cases hu.2 with
      | bot_var _ _ _ => simp only [termHeadFun?, hu.1] at hhd; cases hhd
      | bot_app _ _ g _ hnot =>
        simp only [termHeadFun?, hu.1] at hhd; cases hhd; exact hnot hf
  refine And.intro hno_t (And.intro ?_ ?_)
  . intro f ell hf hell hm
    cases hm with | intro sig hsig =>
      subst hsig
      simp only [termHeadFun?] at hell
      cases hsub : termSubterm? ell p with
      | none => rw [hsub] at hell; cases hell
      | some sub =>
        rw [hsub] at hell
        cases sub with
        | var _ => cases hell
        | app f0 args =>
          cases hell
          have ht_hd : termHeadFun? (termSubstTo sig ell) p = some f := by
            simp only [termHeadFun?, termSubterm?_substTo_of_nonvar sig hsub]
          exact hno_t f hf ht_hd
  . intro r hr
    have hnone := hprops.2.2 r p bp fs hr hbot
    refine And.intro hnone (fun i q => ?_)
    rw [termSubterm?_append]
    simp only [termHeadFun?] at hnone
    cases hsub : termSubterm? r.1.1 p with
    | none => rfl
    | some sub =>
      rw [hsub] at hnone
      cases sub with
      | var _ => rfl
      | app _ _ => cases hnone

/-- Pattern family for the nested-variable ancestor-`bot` witness:
`l1 = f(x, x)` (variable at `[1]`, strict ancestor of `[1, 1]`) and `l2 = f(f(a, b), a)`. -/
def ancBotPatterns : List (IndexedPattern Nat Nat Nat) :=
  [(.app 0 [.var 0, .var 0], 1),
   (.app 0 [.app 0 [.app 1 [], .app 2 []], .app 1 []], 2)]

/-- Root precondition witness for `ancBotPatterns` under `fig5Arity`. -/
theorem ancBotRootPrecond : ANPMARootPrecond fig5Arity ancBotPatterns := by
  refine And.intro (by intro h; cases h) (And.intro ?_ ?_)
  . intro pr hpr
    simp only [ancBotPatterns, List.mem_cons, List.not_mem_nil, or_false] at hpr
    cases hpr with
    | inl heq =>
      subst heq
      refine And.intro rfl (Term.WellArity.app rfl (fun c hc => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases hc with | inl h => subst h; exact Term.WellArity.var _ | inr h => subst h; exact Term.WellArity.var _
    | inr heq =>
      subst heq
      refine And.intro rfl (Term.WellArity.app rfl (fun c hc => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases hc with
      | inl h =>
        subst h
        refine Term.WellArity.app rfl (fun d hd => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        cases hd with
        | inl h1 => subst h1; exact Term.WellArity.app rfl (fun _ hm => by cases hm)
        | inr h2 => subst h2; exact Term.WellArity.app rfl (fun _ hm => by cases hm)
      | inr h => subst h; exact Term.WellArity.app rfl (fun _ hm => by cases hm)
  . intro p q hp hq hi
    simp only [ancBotPatterns, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    cases hp with
    | inl h1 => subst h1; cases hq with | inl h2 => subst h2; rfl | inr h2 => subst h2; cases hi
    | inr h1 => subst h1; cases hq with | inl h2 => subst h2; cases hi | inr h2 => subst h2; rfl

/-- Helper that strips the `bot`-edge at a single target position `targetPos` in an `ANPMATree`
(simulating the defective exact-equality variable guard `= pos` instead of ancestor `<= pos`). -/
def stripBotAtPos {F V I : Type} (targetPos : Pos) : ANPMATree F V I -> ANPMATree F V I
  | .final pats => .final pats
  | .matchNode pos fBranches botBranch =>
      let fBranches' := stripBotBranches targetPos fBranches
      let botBranch' :=
        if pos == targetPos then none
        else match botBranch with | none => none | some bt => some (stripBotAtPos targetPos bt)
      .matchNode pos fBranches' botBranch'
  | .consNode pr eqB neqB => .consNode pr (stripBotAtPos targetPos eqB) (stripBotAtPos targetPos neqB)
where
  -- Branch-list helper for `stripBotAtPos`.
  stripBotBranches (targetPos : Pos) : List (Prod F (ANPMATree F V I)) -> List (Prod F (ANPMATree F V I))
    | [] => []
    | (f, ch) :: rest => (f, stripBotAtPos targetPos ch) :: stripBotBranches targetPos rest

/-- Explicit expected `ANPMATree` for `ancBotPatterns` under `fig5SelectMatchFirst` (`prune = true`). -/
def ancBotExpectedTree : ANPMATree Nat Nat Nat :=
  let l1 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .var 0], 1)
  let l2 : IndexedPattern Nat Nat Nat := (.app 0 [.app 0 [.app 1 [], .app 2 []], .app 1 []], 2)
  let c1 : ANPMATree Nat Nat Nat := .consNode fig5PosPair12 (.final [l1]) (.final [])
  .matchNode [] [(0,
    .matchNode [1] [(0,
      .matchNode [1, 1] [(1,
        .matchNode [1, 2] [(2,
          .matchNode [2] [(1,
            .consNode fig5PosPair12 (.final [l1, l2]) (.final [l2]))]
            (some c1))]
          (some c1))]
        (some c1))]
      (some c1))] none

/-- Renamed form of `ancBotPatterns` computed via `renameIndexed`. -/
theorem renameIndexed_ancBotPatterns :
    renameIndexed ancBotPatterns =
      [((.app 0 [.var [1], .var [2]], [[[1], [2]]]), 1),
       ((.app 0 [.app 0 [.app 1 [], .app 2 []], .app 1 []], []), 2)] := by
  simp [renameIndexed, ancBotPatterns, renameTerm, rename1, rename1.rename1List,
    renamePartition, varPositions, termFringe, termFringeList, termSubterm?, getChild1?, dedupList]

/-- Fuel bound for `ancBotPatterns`: `pendingPosCount + pendingPairsCount <= 6`. -/
theorem ancBot_fuel_le :
    pendingPosCount (anpmaAllPositions ancBotPatterns) (.var [] : PrefTerm Nat) +
      pendingPairsCount (anpmaAllPairs ancBotPatterns) [] [] <= 6 := by
  have hallP : anpmaAllPositions ancBotPatterns = [[], [1], [2], [1, 1], [1, 2]] \/
      (anpmaAllPositions ancBotPatterns).length <= 5 := by
    right
    simp only [anpmaAllPositions, patternsAllPositions, renameIndexed_ancBotPatterns,
      List.map, List.flatMap, List.append_nil, termPositions, termPositionsList]
    decide
  have hallC : anpmaAllPairs ancBotPatterns = [fig5PosPair12] := by
    simp only [anpmaAllPairs, allPartitionPairs, renameIndexed_ancBotPatterns,
      List.map, List.flatMap, partitionPairs_singleton_12, partitionPairs_nil]
    decide
  have h1 : pendingPosCount (anpmaAllPositions ancBotPatterns) (.var [] : PrefTerm Nat) <= 5 := by
    cases hallP with
    | inl heq => rw [heq]; decide
    | inr hle => exact Nat.le_trans (List.length_filter_le _ _) hle
  have h2 : pendingPairsCount (anpmaAllPairs ancBotPatterns) [] [] <= 1 := by
    rw [hallC]; decide
  exact Nat.add_le_add h1 h2

/-- `constructANPMATree` on `ancBotPatterns` with `fig5SelectMatchFirst` equals `ancBotExpectedTree`. -/
theorem ancBot_tree_eq :
    constructANPMATree fig5Arity ancBotPatterns fig5SelectMatchFirst true = ancBotExpectedTree := by
  have hpv := prefVars_evals
  rw [constructANPMATree_eq_fuel fig5SelectMatchFirst true ancBotRootPrecond 6 ancBot_fuel_le,
    renameIndexed_ancBotPatterns]
  rw [constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    safeSelectANPMA, prefUnifiesB, prefFringe, prefReplace, hpv.2.1, prefSubterm?, termHeadFun?,
    termSubterm?, hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12,
    partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB, prefFringe, prefFringeList,
    prefReplace, setChild1, hpv.2.2, prefSubterm?, getChild1?, termHeadFun?, termSubterm?,
    hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12, partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB, prefFringe, prefFringeList,
    prefReplace, setChild1, hpv.1, prefSubterm?, getChild1?, termHeadFun?, termSubterm?,
    hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12, partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel]
  simp [ancBotPatterns, fig5Arity, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF,
    anpmaWorkC, anpmaFinalPats, safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
    prefFringe, prefFringeList, prefReplace, setChild1, hpv.1, prefSubterm?, getChild1?,
    termHeadFun?, termSubterm?, hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12,
    partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel]
  simp [fig5Arity, fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF,
    anpmaWorkC, anpmaFinalPats, safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
    prefFringe, prefFringeList, prefReplace, setChild1, hpv.1, prefSubterm?, getChild1?,
    termHeadFun?, termSubterm?, hasVarPrefixB, partConsistentWithN, partitionPairs_singleton_12,
    partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel]
  simp [fig5SelectMatchFirst, fig5PosPair12, anpmaActive, anpmaWorkF, anpmaWorkC,
    anpmaFinalPats, safeSelectANPMA, prefUnifiesB, prefUnifiesB.prefUnifiesListB, prefFringe,
    prefFringeList, prefSubterm?, getChild1?, termHeadFun?, termSubterm?, partConsistentWithN,
    partitionPairs_singleton_12, partitionPairs_nil, dedupList]
  rw [constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel, constructANPMATreeFuel]
  simp [anpmaActive, anpmaFinalPats, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
    partConsistentWithN, partitionPairs_singleton_12, partitionPairs_nil, fig5PosPair12]
  rfl

/-- Worked witness for the ancestor-`bot` pruning guard:
1. On `l1 = f(x, x)` and `l2 = f(f(a, b), a)`, `l1` has `termSubterm? (rename1 l1 []) [1, 1] = none`
   but `hasVarPrefixB (rename1 l1 []) [1, 1] = true` (variable at ancestor `[1] < [1, 1]`).
2. On `tNested = f(f(b, b), f(b, b))`, `matchANPMA` returns `[l1]` via the `[1, 1]` `bot`-edge,
   while stripping the `[1, 1]` `bot`-edge (`stripBotAtPos [1, 1]`) falsely returns `[]` even though
   `TermMatches l1.1 tNested` holds.
3. On `tNonF = f(a, a)`, the `[1]` `bot`-edge (forbidding `f`) prunes `l2` and returns `[l1]`. -/
theorem ancestor_bot_pruning_witness :
    let l1 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .var 0], 1)
    let tNested : Term Nat Nat := .app 0 [.app 0 [.app 2 [], .app 2 []], .app 0 [.app 2 [], .app 2 []]]
    let tNonF : Term Nat Nat := .app 0 [.app 1 [], .app 1 []]
    let tree := constructANPMATree fig5Arity ancBotPatterns fig5SelectMatchFirst true
    let buggyTree := stripBotAtPos [1, 1] tree
    termSubterm? (rename1 l1.1 []) [1, 1] = none /\
    hasVarPrefixB (rename1 l1.1 []) [1, 1] = true /\
    TermMatches l1.1 tNested /\
    matchANPMA fig5Arity ancBotPatterns fig5SelectMatchFirst true tNested = [l1] /\
    evalANPMATree buggyTree tNested = [] /\
    matchANPMA fig5Arity ancBotPatterns fig5SelectMatchFirst true tNonF = [l1] := by
  dsimp only
  have hren1 : rename1 (.app 0 [.var 0, .var 0] : Term Nat Nat) [] = .app 0 [.var [1], .var [2]] := by
    simp [rename1, rename1.rename1List]
  have hm1 : TermMatches (.app 0 [.var 0, .var 0] : Term Nat Nat)
      (.app 0 [.app 0 [.app 2 [], .app 2 []], .app 0 [.app 2 [], .app 2 []]] : Term Nat Nat) :=
    Exists.intro (fun _ => .app 0 [.app 2 [], .app 2 []]) (by simp [termSubstTo])
  have heval : forall t : Term Nat Nat,
      matchANPMA fig5Arity ancBotPatterns fig5SelectMatchFirst true t =
        evalANPMATree ancBotExpectedTree t := by
    intro t
    exact ((matchANPMA_compile_eq _ t).1).trans
      (congrArg (fun tr => evalANPMATree tr t) ancBot_tree_eq)
  refine And.intro (by rw [hren1]; rfl) (And.intro (by rw [hren1]; rfl) (And.intro hm1
    (And.intro ?_ (And.intro ?_ ?_))))
  . rw [heval]; unfold evalANPMATree ancBotExpectedTree
    rw [evalANPMATreeWithDepth_match_edge_some rfl rfl,
      evalANPMATreeWithDepth_match_edge_some rfl rfl,
      evalANPMATreeWithDepth_match_edge_none rfl rfl]
    dsimp only
    rw [evalANPMATreeWithDepth_cons,
      termSubtermEqB_eq_true_of_same (u := .app 0 [.app 2 [], .app 2 []]) rfl rfl]
    simp only [ite_true, evalANPMATreeWithDepth_final]
  . rw [ancBot_tree_eq]; unfold evalANPMATree ancBotExpectedTree
    simp only [stripBotAtPos, stripBotAtPos.stripBotBranches, beq_iff_eq, ite_true]
    rw [evalANPMATreeWithDepth_match_edge_some rfl rfl,
      evalANPMATreeWithDepth_match_edge_some rfl rfl,
      evalANPMATreeWithDepth_match_edge_none rfl rfl]
  . rw [heval]; unfold evalANPMATree ancBotExpectedTree
    rw [evalANPMATreeWithDepth_match_edge_some rfl rfl,
      evalANPMATreeWithDepth_match_edge_none rfl rfl]
    dsimp only
    rw [evalANPMATreeWithDepth_cons,
      termSubtermEqB_eq_true_of_same (u := .app 1 []) rfl rfl]
    simp only [ite_true, evalANPMATreeWithDepth_final]

/-! ### Worked Witness 3: `Fig. 6` (`Ex. 5.9`, Interleaving Depth Reduction, `Sec. 5.2`) -/

/-- Signature arity for `Fig. 6` (`0 = f/2`, all other symbols constants of arity `0`). -/
def fig6Arity : Nat -> Nat
  | 0 => 2
  | _ => 0

/-- Five non-linear idempotence/absorption patterns of `Fig. 6` (`Ex. 5.9`):
`l1 = f(x, x)`, `l2 = f(x, f(x, y))`, `l3 = f(x, f(y, x))`,
`l4 = f(f(x, y), x)`, and `l5 = f(f(y, x), x)`. -/
def fig6Patterns : List (IndexedPattern Nat Nat Nat) :=
  [(.app 0 [.var 0, .var 0], 1),
   (.app 0 [.var 0, .app 0 [.var 0, .var 1]], 2),
   (.app 0 [.var 0, .app 0 [.var 1, .var 0]], 3),
   (.app 0 [.app 0 [.var 0, .var 1], .var 0], 4),
   (.app 0 [.app 0 [.var 1, .var 0], .var 0], 5)]

/-- Canonical position pair `{1, 2.1}` of `Fig. 6`. -/
def fig6PP1_21 : PosPair := { fst := [1], snd := [2, 1], isLt := rfl }

/-- Canonical position pair `{1, 2.2}` of `Fig. 6`. -/
def fig6PP1_22 : PosPair := { fst := [1], snd := [2, 2], isLt := rfl }

/-- Canonical position pair `{1.1, 2}` of `Fig. 6`. -/
def fig6PP11_2 : PosPair := { fst := [1, 1], snd := [2], isLt := rfl }

/-- Canonical position pair `{1.2, 2}` of `Fig. 6`. -/
def fig6PP12_2 : PosPair := { fst := [1, 2], snd := [2], isLt := rfl }

/-- Exact 26-state pruned interleaved `ANPMATree` of `Fig. 6` (`Ex. 5.9`). -/
def fig6PrunedTree : ANPMATree Nat Nat Nat :=
  let l1 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .var 0], 1)
  let l2 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .app 0 [.var 0, .var 1]], 2)
  let l3 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .app 0 [.var 1, .var 0]], 3)
  let l4 : IndexedPattern Nat Nat Nat := (.app 0 [.app 0 [.var 0, .var 1], .var 0], 4)
  let l5 : IndexedPattern Nat Nat Nat := (.app 0 [.app 0 [.var 1, .var 0], .var 0], 5)
  let sub2 : ANPMATree Nat Nat Nat :=
    .matchNode [2] [(0,
      .consNode fig6PP1_21
        (.consNode fig6PP1_22 (.final [l2, l3]) (.final [l2]))
        (.consNode fig6PP1_22 (.final [l3]) (.final [])))] none
  .matchNode [] [(0,
    .consNode fig5PosPair12
      (.final [l1])
      (.matchNode [1] [(0,
        .consNode fig6PP11_2
          (.consNode fig6PP12_2 (.final [l4, l5]) (.final [l4]))
          (.consNode fig6PP12_2 (.final [l5]) sub2))]
        (some sub2)))] none

/-- Compiled 26-state pruned `ANPMA` of `Fig. 6`. -/
def fig6PrunedANPMA : ANPMA Nat Nat Nat := compileANPMA fig6PrunedTree

/-- Root precondition witness for `fig6Patterns` under `fig6Arity`. -/
theorem fig6RootPrecond : ANPMARootPrecond fig6Arity fig6Patterns := by
  have hwa_fvv : forall a b : Nat, (Term.app 0 [.var a, .var b] : Term Nat Nat).WellArity fig6Arity := by
    intro a b; refine Term.WellArity.app rfl (fun c hc => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    cases hc with | inl h => subst h; exact Term.WellArity.var _ | inr h => subst h; exact Term.WellArity.var _
  refine And.intro (by intro h; cases h) (And.intro ?_ ?_)
  . intro pr hpr
    simp only [fig6Patterns, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl | rfl | rfl
    . exact And.intro rfl (hwa_fvv 0 0)
    . refine And.intro rfl (Term.WellArity.app rfl (fun c hc => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases hc with | inl h => subst h; exact Term.WellArity.var _ | inr h => subst h; exact hwa_fvv 0 1
    . refine And.intro rfl (Term.WellArity.app rfl (fun c hc => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases hc with | inl h => subst h; exact Term.WellArity.var _ | inr h => subst h; exact hwa_fvv 1 0
    . refine And.intro rfl (Term.WellArity.app rfl (fun c hc => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases hc with | inl h => subst h; exact hwa_fvv 0 1 | inr h => subst h; exact Term.WellArity.var _
    . refine And.intro rfl (Term.WellArity.app rfl (fun c hc => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      cases hc with | inl h => subst h; exact hwa_fvv 1 0 | inr h => subst h; exact Term.WellArity.var _
  . intro p q hp hq hi
    simp only [fig6Patterns, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | cases hi

/-- Strict-descendant exclusion 1 (`Sec. 5.2`): `t[1] = t[2]` excludes `t[1] = t[2, i]`. -/
theorem fig6_eq12_not_eq1_2i {W : Type} (t : Term Nat W) (i : Nat)
    (h12 : termSubtermEq t [1] [2]) : Not (termSubtermEq t [1] [2, i]) := by
  intro h2i
  cases h12 with | intro u hu =>
    cases h2i with | intro v hv =>
      have huv : u = v := Option.some.inj (hu.1.symm.trans hv.1)
      subst huv
      exact termSubterm?_ne_strict_descendant t [2] i [] u hu.2 hv.2

/-- Strict-descendant exclusion 2 (`Sec. 5.2`): `t[1] = t[2]` excludes `t[1, i] = t[2]`. -/
theorem fig6_eq12_not_eq1i_2 {W : Type} (t : Term Nat W) (i : Nat)
    (h12 : termSubtermEq t [1] [2]) : Not (termSubtermEq t [1, i] [2]) := by
  intro h1i
  cases h12 with | intro u hu =>
    cases h1i with | intro v hv =>
      have huv : u = v := Option.some.inj (hu.2.symm.trans hv.2)
      subst huv
      exact termSubterm?_ne_strict_descendant t [1] i [] u hu.1 hv.1

/-- Strict-descendant exclusion 3 (`Sec. 5.2`): `t[1, j] = t[2]` excludes `t[1] = t[2, i]`. -/
theorem fig6_eq1j_2_not_eq1_2i {W : Type} (t : Term Nat W) (j i : Nat)
    (h1j : termSubtermEq t [1, j] [2]) : Not (termSubtermEq t [1] [2, i]) := by
  intro h2i
  cases h1j with | intro u hu =>
    cases h2i with | intro v hv =>
      have h2i_app : termSubterm? t ([2] ++ [i]) = some v := hv.2
      rw [termSubterm?_append, hu.2] at h2i_app
      have h1ji : termSubterm? t ([1] ++ j :: [i]) = some v := by
        change termSubterm? t ([1, j] ++ [i]) = some v
        rw [termSubterm?_append, hu.1]; exact h2i_app
      exact termSubterm?_ne_strict_descendant t [1] j [i] v hv.1 h1ji

/-- Helper: any well-arity term with head `0` (`f/2`) decomposes into `.app 0 [t1, t2]`. -/
theorem fig6_app0_children {W : Type} {t : Term Nat W}
    (hwt : t.WellArity fig6Arity) (hhd : termHeadFun? t [] = some 0) :
    Exists fun t1 : Term Nat W => Exists fun t2 : Term Nat W =>
      t = .app 0 [t1, t2] /\ t1.WellArity fig6Arity /\ t2.WellArity fig6Arity := by
  cases t with
  | var _ => cases hhd
  | app f ts =>
    simp only [termHeadFun?, termSubterm?] at hhd; cases hhd
    cases hwt with | app hlen hch =>
      cases ts with
      | nil => cases hlen
      | cons t1 rest =>
        cases rest with
        | nil => cases hlen
        | cons t2 rest2 =>
          cases rest2 with
          | cons _ _ => cases hlen
          | nil =>
            exact Exists.intro t1 (Exists.intro t2 (And.intro rfl
              (And.intro (hch t1 List.mem_cons_self)
                (hch t2 (List.mem_cons_of_mem t1 List.mem_cons_self)))))

/-- Exact matching characterization of all five `Fig. 6` patterns on well-arity terms. -/
theorem fig6_patterns_match_char {W : Type} {t : Term Nat W} (hwt : t.WellArity fig6Arity) :
    (TermMatches (.app 0 [.var 0, .var 0] : Term Nat Nat) t <->
      termHeadFun? t [] = some 0 /\ termSubtermEq t [1] [2]) /\
    (TermMatches (.app 0 [.var 0, .app 0 [.var 0, .var 1]] : Term Nat Nat) t <->
      termHeadFun? t [] = some 0 /\ termHeadFun? t [2] = some 0 /\ termSubtermEq t [1] [2, 1]) /\
    (TermMatches (.app 0 [.var 0, .app 0 [.var 1, .var 0]] : Term Nat Nat) t <->
      termHeadFun? t [] = some 0 /\ termHeadFun? t [2] = some 0 /\ termSubtermEq t [1] [2, 2]) /\
    (TermMatches (.app 0 [.app 0 [.var 0, .var 1], .var 0] : Term Nat Nat) t <->
      termHeadFun? t [] = some 0 /\ termHeadFun? t [1] = some 0 /\ termSubtermEq t [1, 1] [2]) /\
    (TermMatches (.app 0 [.app 0 [.var 1, .var 0], .var 0] : Term Nat Nat) t <->
      termHeadFun? t [] = some 0 /\ termHeadFun? t [1] = some 0 /\ termSubtermEq t [1, 2] [2]) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . refine Iff.intro (fun hm => by cases hm with | intro sig hsig =>
      subst hsig; simp only [termSubstTo, List.map]; exact And.intro rfl (Exists.intro (sig 0) (And.intro rfl rfl)))
      (fun h => by
        cases fig6_app0_children hwt h.1 with | intro t1 r1 => cases r1 with | intro t2 h12 =>
          cases h12 with | intro ht _ => subst ht; cases h.2 with | intro u hu =>
            simp [termSubterm?, getChild1?] at hu; cases hu with | intro h1 h2 =>
              subst h1; subst h2; exact Exists.intro (fun _ => t2) (by simp [termSubstTo]))
  . refine Iff.intro (fun hm => by cases hm with | intro sig hsig =>
      subst hsig; simp only [termSubstTo, List.map]
      exact And.intro rfl (And.intro rfl (Exists.intro (sig 0) (And.intro rfl rfl))))
      (fun h => by
        cases fig6_app0_children hwt h.1 with | intro t1 r1 => cases r1 with | intro t2 h12 =>
          cases h12 with | intro ht hws =>
            subst ht
            cases fig6_app0_children hws.2 h.2.1 with | intro t21 r2 => cases r2 with | intro t22 h2 =>
              cases h2 with | intro ht2 _ => subst ht2; cases h.2.2 with | intro u hu =>
                simp [termSubterm?, getChild1?] at hu; cases hu with | intro h1 h2 =>
                  subst h1; subst h2; exact Exists.intro (fun v => if v == 0 then t21 else t22) (by simp [termSubstTo]))
  . refine Iff.intro (fun hm => by cases hm with | intro sig hsig =>
      subst hsig; simp only [termSubstTo, List.map]
      exact And.intro rfl (And.intro rfl (Exists.intro (sig 0) (And.intro rfl rfl))))
      (fun h => by
        cases fig6_app0_children hwt h.1 with | intro t1 r1 => cases r1 with | intro t2 h12 =>
          cases h12 with | intro ht hws =>
            subst ht
            cases fig6_app0_children hws.2 h.2.1 with | intro t21 r2 => cases r2 with | intro t22 h2 =>
              cases h2 with | intro ht2 _ => subst ht2; cases h.2.2 with | intro u hu =>
                simp [termSubterm?, getChild1?] at hu; cases hu with | intro h1 h2 =>
                  subst h1; subst h2; exact Exists.intro (fun v => if v == 0 then t22 else t21) (by simp [termSubstTo]))
  . refine Iff.intro (fun hm => by cases hm with | intro sig hsig =>
      subst hsig; simp only [termSubstTo, List.map]
      exact And.intro rfl (And.intro rfl (Exists.intro (sig 0) (And.intro rfl rfl))))
      (fun h => by
        cases fig6_app0_children hwt h.1 with | intro t1 r1 => cases r1 with | intro t2 h12 =>
          cases h12 with | intro ht hws =>
            subst ht
            cases fig6_app0_children hws.1 h.2.1 with | intro t11 r2 => cases r2 with | intro t12 h1 =>
              cases h1 with | intro ht1 _ => subst ht1; cases h.2.2 with | intro u hu =>
                simp [termSubterm?, getChild1?] at hu; cases hu with | intro h1 h2 =>
                  subst h1; subst h2; exact Exists.intro (fun v => if v == 0 then t2 else t12) (by simp [termSubstTo]))
  . refine Iff.intro (fun hm => by cases hm with | intro sig hsig =>
      subst hsig; simp only [termSubstTo, List.map]
      exact And.intro rfl (And.intro rfl (Exists.intro (sig 0) (And.intro rfl rfl))))
      (fun h => by
        cases fig6_app0_children hwt h.1 with | intro t1 r1 => cases r1 with | intro t2 h12 =>
          cases h12 with | intro ht hws =>
            subst ht
            cases fig6_app0_children hws.1 h.2.1 with | intro t11 r2 => cases r2 with | intro t12 h1 =>
              cases h1 with | intro ht1 _ => subst ht1; cases h.2.2 with | intro u hu =>
                simp [termSubterm?, getChild1?] at hu; cases hu with | intro h1 h2 =>
                  subst h1; subst h2; exact Exists.intro (fun v => if v == 0 then t2 else t11) (by simp [termSubstTo]))

/-- Helper: `termSubtermEqB t p q = false` implies `Not (termSubtermEq t p q)`. -/
theorem not_termSubtermEq_of_eqB_false {F W : Type} [DecidableEq F] [DecidableEq W]
    {t : Term F W} {p q : Pos} (h : termSubtermEqB t p q = false) : Not (termSubtermEq t p q) :=
  fun he => by rw [(termSubtermEqB_iff t p q).mpr he] at h; cases h

/-- Helper: `evalANPMATree (.matchNode pos [(0, ch)] bot) t` reduces to `evalANPMATree ch t` when
`termHeadFun? t pos = some 0`, else to `bot` (or `[]` when `bot = none`). -/
theorem evalANPMATree_match0 {V W I : Type} [DecidableEq W]
    (pos : Pos) (ch : ANPMATree Nat V I) (bot : Option (ANPMATree Nat V I)) (t : Term Nat W) :
    (termHeadFun? t pos = some 0 ->
      evalANPMATree (.matchNode pos [(0, ch)] bot) t = evalANPMATree ch t) /\
    (Not (termHeadFun? t pos = some 0) ->
      evalANPMATree (.matchNode pos [(0, ch)] bot) t =
        match bot with | some bt => evalANPMATree bt t | none => []) := by
  constructor
  . intro h0; unfold evalANPMATree
    rw [evalANPMATreeWithDepth_match_edge_some h0 rfl]
  . intro hne; unfold evalANPMATree
    cases hhd : termHeadFun? t pos with
    | none =>
      rw [evalANPMATreeWithDepth_match_head_none pos [(0, ch)] bot t hhd]
      cases bot <;> rfl
    | some g =>
      cases g with
      | zero => exact False.elim (hne hhd)
      | succ _ =>
        rw [evalANPMATreeWithDepth_match_edge_none hhd rfl]
        cases bot <;> rfl

/-- Helper: `evalANPMATree (.consNode pr eqB neqB) t` unfolds via `match` on `termSubtermEqB`. -/
theorem evalANPMATree_cons {F V W I : Type} [DecidableEq F] [DecidableEq W]
    (pr : PosPair) (eqB neqB : ANPMATree F V I) (t : Term F W) :
    evalANPMATree (.consNode pr eqB neqB) t =
      match termSubtermEqB t pr.fst pr.snd with
      | true => evalANPMATree eqB t
      | false => evalANPMATree neqB t := by
  unfold evalANPMATree; rw [evalANPMATreeWithDepth_cons]
  cases termSubtermEqB t pr.fst pr.snd <;> rfl

/-- Soundness and completeness of the pruned 26-state `Fig. 6` ANPMA on all well-arity terms. -/
theorem fig6_pruned_sound_complete {W : Type} [DecidableEq W] :
    IsWellArityNonLinearMatchingFn (W := W) fig6Arity fig6Patterns
      (fun t => matchANPMAFrom fig6PrunedANPMA (compileANPMA_forwardOrdered fig6PrunedTree) t 0) := by
  intro t hwt orig
  dsimp only [fig6PrunedANPMA]
  rw [(matchANPMA_compile_eq fig6PrunedTree t).1]
  have hmc := fig6_patterns_match_char hwt
  let l1 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .var 0], 1)
  let l2 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .app 0 [.var 0, .var 1]], 2)
  let l3 : IndexedPattern Nat Nat Nat := (.app 0 [.var 0, .app 0 [.var 1, .var 0]], 3)
  let l4 : IndexedPattern Nat Nat Nat := (.app 0 [.app 0 [.var 0, .var 1], .var 0], 4)
  let l5 : IndexedPattern Nat Nat Nat := (.app 0 [.app 0 [.var 1, .var 0], .var 0], 5)
  let sub2 : ANPMATree Nat Nat Nat :=
    .matchNode [2] [(0,
      .consNode fig6PP1_21
        (.consNode fig6PP1_22 (.final [l2, l3]) (.final [l2]))
        (.consNode fig6PP1_22 (.final [l3]) (.final [])))] none
  have hleaf : forall (out : List (IndexedPattern Nat Nat Nat)),
      (forall p, Membership.mem out p -> Membership.mem fig6Patterns p /\ TermMatches p.1 t) ->
      (TermMatches l1.1 t -> Membership.mem out l1) -> (TermMatches l2.1 t -> Membership.mem out l2) ->
      (TermMatches l3.1 t -> Membership.mem out l3) -> (TermMatches l4.1 t -> Membership.mem out l4) ->
      (TermMatches l5.1 t -> Membership.mem out l5) ->
      (Membership.mem out orig <-> Membership.mem fig6Patterns orig /\ TermMatches orig.1 t) := by
    intro out hs h1 h2 h3 h4 h5
    refine Iff.intro (hs orig) (fun hp => ?_)
    simp only [fig6Patterns, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp.1 with rfl | rfl | rfl | rfl | rfl
    . exact h1 hp.2
    . exact h2 hp.2
    . exact h3 hp.2
    . exact h4 hp.2
    . exact h5 hp.2
  have hsub2 : forall (hhd0 : termHeadFun? t [] = some 0)
      (hno1 : Not (TermMatches l1.1 t)) (hno4 : Not (TermMatches l4.1 t)) (hno5 : Not (TermMatches l5.1 t)),
      Membership.mem (evalANPMATree sub2 t) orig <-> Membership.mem fig6Patterns orig /\ TermMatches orig.1 t := by
    intro hhd0 hno1 hno4 hno5
    by_cases hhd2 : termHeadFun? t [2] = some 0
    . rw [(evalANPMATree_match0 [2] _ none t).1 hhd2, evalANPMATree_cons]; dsimp only [fig6PP1_21]
      cases hb21 : termSubtermEqB t [1] [2, 1] with
      | true =>
        have he21 := (termSubtermEqB_iff t [1] [2, 1]).mp hb21
        dsimp only; rw [evalANPMATree_cons]; dsimp only [fig6PP1_22]
        cases hb22 : termSubtermEqB t [1] [2, 2] with
        | true =>
          have he22 := (termSubtermEqB_iff t [1] [2, 2]).mp hb22
          dsimp only; simp only [evalANPMATree, evalANPMATreeWithDepth_final]
          refine hleaf [l2, l3] (fun p hp => ?_) (fun h => False.elim (hno1 h)) (fun _ => List.mem_cons_self)
            (fun _ => List.mem_cons_of_mem _ List.mem_cons_self)
            (fun h => False.elim (hno4 h)) (fun h => False.elim (hno5 h))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          . exact And.intro (by simp [fig6Patterns, l2]) (hmc.2.1.mpr (And.intro hhd0 (And.intro hhd2 he21)))
          . exact And.intro (by simp [fig6Patterns, l3]) (hmc.2.2.1.mpr (And.intro hhd0 (And.intro hhd2 he22)))
        | false =>
          have hn22 := not_termSubtermEq_of_eqB_false hb22
          dsimp only; simp only [evalANPMATree, evalANPMATreeWithDepth_final]
          refine hleaf [l2] (fun p hp => ?_) (fun h => False.elim (hno1 h)) (fun _ => List.mem_cons_self)
            (fun h => False.elim (hn22 (hmc.2.2.1.mp h).2.2)) (fun h => False.elim (hno4 h))
            (fun h => False.elim (hno5 h))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact And.intro (by simp [fig6Patterns, l2]) (hmc.2.1.mpr (And.intro hhd0 (And.intro hhd2 he21)))
      | false =>
        have hn21 := not_termSubtermEq_of_eqB_false hb21
        dsimp only; rw [evalANPMATree_cons]; dsimp only [fig6PP1_22]
        cases hb22 : termSubtermEqB t [1] [2, 2] with
        | true =>
          have he22 := (termSubtermEqB_iff t [1] [2, 2]).mp hb22
          dsimp only; simp only [evalANPMATree, evalANPMATreeWithDepth_final]
          refine hleaf [l3] (fun p hp => ?_) (fun h => False.elim (hno1 h))
            (fun h => False.elim (hn21 (hmc.2.1.mp h).2.2)) (fun _ => List.mem_cons_self)
            (fun h => False.elim (hno4 h)) (fun h => False.elim (hno5 h))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          exact And.intro (by simp [fig6Patterns, l3]) (hmc.2.2.1.mpr (And.intro hhd0 (And.intro hhd2 he22)))
        | false =>
          have hn22 := not_termSubtermEq_of_eqB_false hb22
          dsimp only; simp only [evalANPMATree, evalANPMATreeWithDepth_final]
          exact hleaf [] (fun _ h => by cases h) (fun h => False.elim (hno1 h))
            (fun h => False.elim (hn21 (hmc.2.1.mp h).2.2)) (fun h => False.elim (hn22 (hmc.2.2.1.mp h).2.2))
            (fun h => False.elim (hno4 h)) (fun h => False.elim (hno5 h))
    . rw [(evalANPMATree_match0 [2] _ none t).2 hhd2]
      exact hleaf [] (fun _ h => by cases h) (fun h => False.elim (hno1 h))
        (fun h => False.elim (hhd2 (hmc.2.1.mp h).2.1)) (fun h => False.elim (hhd2 (hmc.2.2.1.mp h).2.1))
        (fun h => False.elim (hno4 h)) (fun h => False.elim (hno5 h))
  dsimp only [fig6PrunedTree]
  by_cases hhd0 : termHeadFun? t [] = some 0
  . rw [(evalANPMATree_match0 [] _ none t).1 hhd0, evalANPMATree_cons]; dsimp only [fig5PosPair12]
    cases hb12 : termSubtermEqB t [1] [2] with
    | true =>
      have he12 := (termSubtermEqB_iff t [1] [2]).mp hb12
      dsimp only; simp only [evalANPMATree, evalANPMATreeWithDepth_final]
      refine hleaf [l1] (fun p hp => ?_) (fun _ => List.mem_cons_self)
        (fun h => False.elim (fig6_eq12_not_eq1_2i t 1 he12 (hmc.2.1.mp h).2.2))
        (fun h => False.elim (fig6_eq12_not_eq1_2i t 2 he12 (hmc.2.2.1.mp h).2.2))
        (fun h => False.elim (fig6_eq12_not_eq1i_2 t 1 he12 (hmc.2.2.2.1.mp h).2.2))
        (fun h => False.elim (fig6_eq12_not_eq1i_2 t 2 he12 (hmc.2.2.2.2.mp h).2.2))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      exact And.intro (by simp [fig6Patterns, l1]) (hmc.1.mpr (And.intro hhd0 he12))
    | false =>
      have hn12 := not_termSubtermEq_of_eqB_false hb12
      have hno1 : Not (TermMatches l1.1 t) := fun hm => hn12 (hmc.1.mp hm).2
      dsimp only
      by_cases hhd1 : termHeadFun? t [1] = some 0
      . rw [(evalANPMATree_match0 [1] _ (some _) t).1 hhd1, evalANPMATree_cons]; dsimp only [fig6PP11_2]
        cases hb11 : termSubtermEqB t [1, 1] [2] with
        | true =>
          have he11 := (termSubtermEqB_iff t [1, 1] [2]).mp hb11
          dsimp only; rw [evalANPMATree_cons]; dsimp only [fig6PP12_2]
          cases hb12' : termSubtermEqB t [1, 2] [2] with
          | true =>
            have he12' := (termSubtermEqB_iff t [1, 2] [2]).mp hb12'
            dsimp only; simp only [evalANPMATree, evalANPMATreeWithDepth_final]
            refine hleaf [l4, l5] (fun p hp => ?_) (fun h => False.elim (hno1 h))
              (fun h => False.elim (fig6_eq1j_2_not_eq1_2i t 1 1 he11 (hmc.2.1.mp h).2.2))
              (fun h => False.elim (fig6_eq1j_2_not_eq1_2i t 1 2 he11 (hmc.2.2.1.mp h).2.2))
              (fun _ => List.mem_cons_self) (fun _ => List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            . exact And.intro (by simp [fig6Patterns, l4]) (hmc.2.2.2.1.mpr (And.intro hhd0 (And.intro hhd1 he11)))
            . exact And.intro (by simp [fig6Patterns, l5]) (hmc.2.2.2.2.mpr (And.intro hhd0 (And.intro hhd1 he12')))
          | false =>
            have hn12' := not_termSubtermEq_of_eqB_false hb12'
            dsimp only; simp only [evalANPMATree, evalANPMATreeWithDepth_final]
            refine hleaf [l4] (fun p hp => ?_) (fun h => False.elim (hno1 h))
              (fun h => False.elim (fig6_eq1j_2_not_eq1_2i t 1 1 he11 (hmc.2.1.mp h).2.2))
              (fun h => False.elim (fig6_eq1j_2_not_eq1_2i t 1 2 he11 (hmc.2.2.1.mp h).2.2))
              (fun _ => List.mem_cons_self) (fun h => False.elim (hn12' (hmc.2.2.2.2.mp h).2.2))
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            exact And.intro (by simp [fig6Patterns, l4]) (hmc.2.2.2.1.mpr (And.intro hhd0 (And.intro hhd1 he11)))
        | false =>
          have hn11 := not_termSubtermEq_of_eqB_false hb11
          dsimp only; rw [evalANPMATree_cons]; dsimp only [fig6PP12_2]
          cases hb12' : termSubtermEqB t [1, 2] [2] with
          | true =>
            have he12' := (termSubtermEqB_iff t [1, 2] [2]).mp hb12'
            dsimp only; simp only [evalANPMATree, evalANPMATreeWithDepth_final]
            refine hleaf [l5] (fun p hp => ?_) (fun h => False.elim (hno1 h))
              (fun h => False.elim (fig6_eq1j_2_not_eq1_2i t 2 1 he12' (hmc.2.1.mp h).2.2))
              (fun h => False.elim (fig6_eq1j_2_not_eq1_2i t 2 2 he12' (hmc.2.2.1.mp h).2.2))
              (fun h => False.elim (hn11 (hmc.2.2.2.1.mp h).2.2)) (fun _ => List.mem_cons_self)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            exact And.intro (by simp [fig6Patterns, l5]) (hmc.2.2.2.2.mpr (And.intro hhd0 (And.intro hhd1 he12')))
          | false =>
            have hn12' := not_termSubtermEq_of_eqB_false hb12'
            dsimp only
            exact hsub2 hhd0 hno1 (fun hm => hn11 (hmc.2.2.2.1.mp hm).2.2) (fun hm => hn12' (hmc.2.2.2.2.mp hm).2.2)
      . rw [(evalANPMATree_match0 [1] _ (some _) t).2 hhd1]
        exact hsub2 hhd0 hno1 (fun hm => hhd1 (hmc.2.2.2.1.mp hm).2.1) (fun hm => hhd1 (hmc.2.2.2.2.mp hm).2.1)
  . rw [(evalANPMATree_match0 [] _ none t).2 hhd0]
    exact hleaf [] (fun _ h => by cases h) (fun h => False.elim (hhd0 (hmc.1.mp h).1))
      (fun h => False.elim (hhd0 (hmc.2.1.mp h).1)) (fun h => False.elim (hhd0 (hmc.2.2.1.mp h).1))
      (fun h => False.elim (hhd0 (hmc.2.2.2.1.mp h).1)) (fun h => False.elim (hhd0 (hmc.2.2.2.2.mp h).1))

/-- Renamed form of `fig6Patterns` computed via `renameIndexed`. -/
theorem renameIndexed_fig6Patterns :
    renameIndexed fig6Patterns =
      [((.app 0 [.var [1], .var [2]], [[[1], [2]]]), 1),
       ((.app 0 [.var [1], .app 0 [.var [2, 1], .var [2, 2]]], [[[1], [2, 1]], [[2, 2]]]), 2),
       ((.app 0 [.var [1], .app 0 [.var [2, 1], .var [2, 2]]], [[[2, 1]], [[1], [2, 2]]]), 3),
       ((.app 0 [.app 0 [.var [1, 1], .var [1, 2]], .var [2]], [[[1, 2]], [[1, 1], [2]]]), 4),
       ((.app 0 [.app 0 [.var [1, 1], .var [1, 2]], .var [2]], [[[1, 1]], [[1, 2], [2]]]), 5)] := by
  simp [renameIndexed, fig6Patterns, renameTerm, rename1, rename1.rename1List,
    renamePartition, varPositions, termFringe, termFringeList, termSubterm?, getChild1?, dedupList]

/-- Canonical `partitionPairs` computation on the four auxiliary `Fig. 6` partitions. -/
theorem fig6_partitionPairs_vals :
    partitionPairs [[[1], [2, 1]], [[2, 2]]] = [fig6PP1_21] /\
    partitionPairs [[[2, 1]], [[1], [2, 2]]] = [fig6PP1_22] /\
    partitionPairs [[[1, 2]], [[1, 1], [2]]] = [fig6PP11_2] /\
    partitionPairs [[[1, 1]], [[1, 2], [2]]] = [fig6PP12_2] := by
  have h1 : classPairs [[1], [2, 1]] = [fig6PP1_21] := by
    simp only [classPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, mkPosPair?, posCmp, fig6PP1_21]; decide
  have h2 : classPairs [[1], [2, 2]] = [fig6PP1_22] := by
    simp only [classPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, mkPosPair?, posCmp, fig6PP1_22]; decide
  have h3 : classPairs [[1, 1], [2]] = [fig6PP11_2] := by
    simp only [classPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, mkPosPair?, posCmp, fig6PP11_2]; decide
  have h4 : classPairs [[1, 2], [2]] = [fig6PP12_2] := by
    simp only [classPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_cons, List.filterMap_nil, mkPosPair?, posCmp, fig6PP12_2]; decide
  have hs : forall p : Pos, classPairs [p] = [] := fun p => by
    have hneq : posCmp p p = .eq := by induction p with | nil => rfl | cons a r ih => simp [posCmp, ih]
    simp [classPairs, mkPosPair?, hneq, dedupList]
  refine And.intro
    (by simp only [partitionPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, hs]; decide)
    (And.intro
      (by simp only [partitionPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, h2, hs]; decide)
      (And.intro
        (by simp only [partitionPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, h3, hs]; decide)
        (by simp only [partitionPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, h4, hs]; decide)))

/-- Worked witness (`Fig. 6`, `Ex. 5.9`, `Sec. 5.2`):
1. `fig6PrunedANPMA` has exact size `26`, satisfies `ForwardOrdered`, `IsTree`, and `StatesPartition`.
2. `fig6PrunedANPMA` is 100% sound and complete on all well-arity terms `t : Term Nat Nat`.
3. On `tAA = f(a, a)`, the interleaved pruned `Fig. 6` ANPMA has evaluation depth `2`, strictly less
   than the two-phase match-first ANPMA's depth `4` (`2 < 4`). -/
theorem fig6_interleaving_depth_reduction :
    let hord := compileANPMA_forwardOrdered fig6PrunedTree
    let tTwo := constructANPMATree fig6Arity fig6Patterns fig5SelectMatchFirst true
    let Mtwo := constructANPMA fig6Arity fig6Patterns fig5SelectMatchFirst true
    let hord2 := compileANPMA_forwardOrdered tTwo
    let tAA : Term Nat Nat := .app 0 [.app 1 [], .app 1 []]
    fig6PrunedANPMA.numStates = 26 /\
    fig6PrunedANPMA.ForwardOrdered /\ fig6PrunedANPMA.IsTree /\ fig6PrunedANPMA.StatesPartition /\
    IsWellArityNonLinearMatchingFn (W := Nat) fig6Arity fig6Patterns
      (fun t => matchANPMAFrom fig6PrunedANPMA hord t 0) /\
    evalDepthANPMAFrom fig6PrunedANPMA hord tAA 0 = 2 /\
    evalDepthANPMAFrom Mtwo hord2 tAA 0 = 4 /\
    evalDepthANPMAFrom fig6PrunedANPMA hord tAA 0 < evalDepthANPMAFrom Mtwo hord2 tAA 0 := by
  dsimp only
  have hord := compileANPMA_forwardOrdered fig6PrunedTree
  have hnodup : ANPMATreeNodupBranches fig6PrunedTree := by
    have hnd1 : forall {p : Pos} {f : Nat} {c : ANPMATree Nat Nat Nat} {b : Option (ANPMATree Nat Nat Nat)},
        ANPMATreeNodupBranches c -> (forall bt, b = some bt -> ANPMATreeNodupBranches bt) ->
        ANPMATreeNodupBranches (.matchNode p [(f, c)] b) := fun hc hb =>
      ANPMATreeNodupBranches.matchNode _ _ _ (by simp) (fun _ _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rw [hm.2]; exact hc) hb
    have hndc : forall {pr : PosPair} {e n : ANPMATree Nat Nat Nat},
        ANPMATreeNodupBranches e -> ANPMATreeNodupBranches n -> ANPMATreeNodupBranches (.consNode pr e n) :=
      fun he hn => ANPMATreeNodupBranches.consNode _ _ _ he hn
    unfold fig6PrunedTree
    exact hnd1 (hndc (ANPMATreeNodupBranches.final _)
      (hnd1 (hndc
        (hndc (ANPMATreeNodupBranches.final _) (ANPMATreeNodupBranches.final _))
        (hndc (ANPMATreeNodupBranches.final _)
          (hnd1 (hndc (hndc (ANPMATreeNodupBranches.final _) (ANPMATreeNodupBranches.final _))
            (hndc (ANPMATreeNodupBranches.final _) (ANPMATreeNodupBranches.final _))) (fun _ hb => by cases hb))))
        (fun _ hb => by
          cases hb
          exact hnd1 (hndc (hndc (ANPMATreeNodupBranches.final _) (ANPMATreeNodupBranches.final _))
            (hndc (ANPMATreeNodupBranches.final _) (ANPMATreeNodupBranches.final _))) (fun _ hb => by cases hb))))
      (fun _ hb => by cases hb)
  have htree_pruned : fig6PrunedANPMA.IsTree :=
    compileANPMA_isTree hnodup (Exists.intro [] (Exists.intro _ (Exists.intro none rfl)))
  let tAA : Term Nat Nat := .app 0 [.app 1 [], .app 1 []]
  have hd_pruned : evalDepthANPMAFrom fig6PrunedANPMA hord tAA 0 = 2 := by
    dsimp only [fig6PrunedANPMA]
    rw [(matchANPMA_compile_eq fig6PrunedTree tAA).2]
    unfold evalDepthANPMATree fig6PrunedTree
    rw [evalANPMATreeWithDepth_match_edge_some rfl rfl,
      evalANPMATreeWithDepth_cons,
      termSubtermEqB_eq_true_of_same (u := .app 1 []) rfl rfl]
    simp only [ite_true, evalANPMATreeWithDepth_final]
  have hd_two : evalDepthANPMAFrom
      (constructANPMA fig6Arity fig6Patterns fig5SelectMatchFirst true)
      (compileANPMA_forwardOrdered (constructANPMATree fig6Arity fig6Patterns fig5SelectMatchFirst true))
      tAA 0 = 4 := by
    dsimp only [constructANPMA]
    rw [(matchANPMA_compile_eq _ tAA).2]
    have hfuel_le : pendingPosCount (anpmaAllPositions fig6Patterns) (.var [] : PrefTerm Nat) +
        pendingPairsCount (anpmaAllPairs fig6Patterns) [] [] <= 12 := by
      have hp : (anpmaAllPositions fig6Patterns).length <= 7 := by
        simp only [anpmaAllPositions, patternsAllPositions, renameIndexed_fig6Patterns,
          List.map, List.flatMap, List.append_nil, termPositions, termPositionsList]
        decide
      have hc : (anpmaAllPairs fig6Patterns).length <= 5 := by
        have hv := fig6_partitionPairs_vals
        simp only [anpmaAllPairs, allPartitionPairs, renameIndexed_fig6Patterns,
          List.map, List.flatMap, partitionPairs_singleton_12, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
        decide
      exact Nat.add_le_add (Nat.le_trans (List.length_filter_le _ _) hp)
        (Nat.le_trans (List.length_filter_le _ _) hc)
    rw [constructANPMATree_eq_fuel fig5SelectMatchFirst true fig6RootPrecond 12 hfuel_le,
      renameIndexed_fig6Patterns]
    let Lr : List (RenamedPattern Nat Nat) :=
      [((.app 0 [.var [1], .var [2]], [[[1], [2]]]), 1),
       ((.app 0 [.var [1], .app 0 [.var [2, 1], .var [2, 2]]], [[[1], [2, 1]], [[2, 2]]]), 2),
       ((.app 0 [.var [1], .app 0 [.var [2, 1], .var [2, 2]]], [[[2, 1]], [[1], [2, 2]]]), 3),
       ((.app 0 [.app 0 [.var [1, 1], .var [1, 2]], .var [2]], [[[1, 2]], [[1, 1], [2]]]), 4),
       ((.app 0 [.app 0 [.var [1, 1], .var [1, 2]], .var [2]], [[[1, 1]], [[1, 2], [2]]]), 5)]
    change evalDepthANPMATree (constructANPMATreeFuel fig6Arity fig6Patterns Lr fig5SelectMatchFirst true
      (.var []) [] [] 12) tAA = 4
    have hv := fig6_partitionPairs_vals
    have hpv := prefVars_evals
    have hrep1 : prefReplace (.app 0 [.var [1], .var [2]] : PrefTerm Nat) [1] (.bot [1] [0]) =
        .app 0 [.bot [1] [0], .var [2]] := rfl
    have hrep2 : prefReplace (.app 0 [.bot [1] [0], .var [2]] : PrefTerm Nat) [2] (.bot [2] [0]) =
        .app 0 [.bot [1] [0], .bot [2] [0]] := rfl
    unfold evalDepthANPMATree
    -- Step 1: root `[]` matches `f`
    have hact0 : anpmaActive Lr (.var []) [] = Lr := by
      simp [anpmaActive, Lr, prefUnifiesB, partConsistentWithN, partitionPairs_singleton_12,
        hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    have hwf0 : anpmaWorkF Lr (.var []) true = [[]] := by
      simp [anpmaWorkF, Lr, prefFringe, termHeadFun?, termSubterm?]
    rw [constructANPMATreeFuel_match (pos := [])
      (by rw [hact0]; intro h; dsimp only [Lr] at h; cases h)
      (by rw [hact0, hwf0]; intro h; cases h.1)
      (by simp [hact0, hwf0, safeSelectANPMA, fig5SelectMatchFirst])]
    have hfs0 : dedupList (Lr.filterMap (fun r => termHeadFun? r.1.1 [])) = [0] := by
      simp [Lr, termHeadFun?, termSubterm?, dedupList]
    simp only [hact0, hfs0, List.map_cons, List.map_nil]
    rw [evalANPMATreeWithDepth_match_edge_some rfl rfl]
    simp only [prefReplace, fig6Arity, hpv.2.1]
    -- Step 2: position `[1]`, `tAA[1] = a != f`, takes `bot`-edge
    have hact1 : anpmaActive Lr (.app 0 [.var [1], .var [2]]) [] = Lr := by
      simp [anpmaActive, Lr, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
        partConsistentWithN, partitionPairs_singleton_12, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    have hwf1 : anpmaWorkF Lr (.app 0 [.var [1], .var [2]]) true = [[1], [2]] := by
      simp [anpmaWorkF, Lr, prefFringe, prefFringeList, termHeadFun?, termSubterm?, getChild1?]
    rw [constructANPMATreeFuel_match (pos := [1])
      (by rw [hact1]; intro h; dsimp only [Lr] at h; cases h)
      (by rw [hact1, hwf1]; intro h; cases h.1)
      (by simp [hact1, hwf1, safeSelectANPMA, fig5SelectMatchFirst])]
    have hfs1 : dedupList (Lr.filterMap (fun r => termHeadFun? r.1.1 [1])) = [0] := by
      simp [Lr, termHeadFun?, termSubterm?, getChild1?, dedupList]
    have hbot1 : Lr.any (fun r => hasVarPrefixB r.1.1 [1]) = true := by
      simp [Lr, hasVarPrefixB, getChild1?]
    simp only [hact1, hfs1, hbot1, List.map_cons, List.map_nil, ite_true]
    rw [evalANPMATreeWithDepth_match_edge_none rfl rfl]; dsimp only; rw [hrep1]
    -- Step 3: position `[2]` under `f(bot_1{f}, var 2)`, `tAA[2] = a != f`, takes `bot`-edge
    let Lr2 : List (RenamedPattern Nat Nat) :=
      [((.app 0 [.var [1], .var [2]], [[[1], [2]]]), 1),
       ((.app 0 [.var [1], .app 0 [.var [2, 1], .var [2, 2]]], [[[1], [2, 1]], [[2, 2]]]), 2),
       ((.app 0 [.var [1], .app 0 [.var [2, 1], .var [2, 2]]], [[[2, 1]], [[1], [2, 2]]]), 3)]
    have hact2 : anpmaActive Lr (.app 0 [.bot [1] [0], .var [2]]) [] = Lr2 := by
      simp [anpmaActive, Lr, Lr2, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
        partConsistentWithN, partitionPairs_singleton_12, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    have hwf2 : anpmaWorkF Lr2 (.app 0 [.bot [1] [0], .var [2]]) true = [[2]] := by
      simp [anpmaWorkF, Lr2, prefFringe, prefFringeList, termHeadFun?, termSubterm?, getChild1?]
    rw [constructANPMATreeFuel_match (pos := [2])
      (by rw [hact2]; intro h; dsimp only [Lr2] at h; cases h)
      (by rw [hact2, hwf2]; intro h; cases h.1)
      (by simp [hact2, hwf2, safeSelectANPMA, fig5SelectMatchFirst])]
    have hfs2 : dedupList (Lr2.filterMap (fun r => termHeadFun? r.1.1 [2])) = [0] := by
      simp [Lr2, termHeadFun?, termSubterm?, getChild1?, dedupList]
    have hbot2 : Lr2.any (fun r => hasVarPrefixB r.1.1 [2]) = true := by
      simp [Lr2, hasVarPrefixB, getChild1?]
    simp only [hact2, hfs2, hbot2, List.map_cons, List.map_nil, ite_true]
    rw [evalANPMATreeWithDepth_match_edge_none rfl rfl]; dsimp only; rw [hrep2]
    -- Step 4: cons `{1, 2}` under `f(bot_1{f}, bot_2{f})`, `tAA[1] = tAA[2] = a`, takes `eq`-edge
    let Lr3 : List (RenamedPattern Nat Nat) := [((.app 0 [.var [1], .var [2]], [[[1], [2]]]), 1)]
    have hact3 : anpmaActive Lr (.app 0 [.bot [1] [0], .bot [2] [0]]) [] = Lr3 := by
      simp [anpmaActive, Lr, Lr3, prefUnifiesB, prefUnifiesB.prefUnifiesListB,
        partConsistentWithN, partitionPairs_singleton_12, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    have hwf3 : anpmaWorkF Lr3 (.app 0 [.bot [1] [0], .bot [2] [0]]) true = [] := by
      simp [anpmaWorkF, Lr3, prefFringe, prefFringeList]
    have hwc3 : anpmaWorkC Lr3 (.app 0 [.bot [1] [0], .bot [2] [0]]) [] = [fig5PosPair12] := by
      simp [anpmaWorkC, Lr3, partitionPairs_singleton_12, dedupList, prefSubterm?, getChild1?, fig5PosPair12]
    have hwc3E : anpmaWorkC Lr3 (.app 0 [.bot [1] [0], .bot [2] [0]]) [fig5PosPair12] = [] := by
      simp [anpmaWorkC, Lr3, partitionPairs_singleton_12, dedupList, prefSubterm?, getChild1?, fig5PosPair12]
    rw [constructANPMATreeFuel_cons (pr := fig5PosPair12)
      (by rw [hact3]; intro h; dsimp only [Lr3] at h; cases h)
      (by rw [hact3, hwf3, hwc3]; intro h; cases h.2)
      (by simp [hact3, hwf3, hwc3, safeSelectANPMA, fig5SelectMatchFirst])]
    rw [evalANPMATreeWithDepth_cons,
      termSubtermEqB_eq_true_of_same (u := .app 1 []) rfl rfl]
    simp only [ite_true]
    rw [constructANPMATreeFuel_final (Or.inr (by rw [hact3]; exact And.intro hwf3 hwc3E))]
    simp only [evalANPMATreeWithDepth_final]
  refine And.intro rfl (And.intro hord (And.intro htree_pruned
    (And.intro (anpma_states_partition _) (And.intro fig6_pruned_sound_complete
      (And.intro hd_pruned (And.intro hd_two (by rw [hd_pruned, hd_two]; decide)))))))

/-! ### Master Atlas Theorem (`erkensLaveaux21_atlas`) -/

/-- Master Atlas Theorem (`erkensLaveaux21_atlas`): bundles the complete formalization of Erkens and
Laveaux (2021) across Sections 2-5 (`Prop. 3.1`, `Lem. 3.3`, `Thm. 3.8`, `Lem. 3.10`, `Lem. 4.3`,
`Lem. 4.4`, `Thm. 4.8`, `Cor. 4.8`, `Lem. 4.11`, `Lem. 4.12`, `Ex. 4.13`, `Lem. 5.2` - `Cor. 5.6`,
`Fig. 5` + `Def. 5.6` redundancy, `Fig. 6` / `Ex. 5.9` depth reduction, and the ancestor-`bot`
pruning witness). Conjecture 5.10 (`RemoveRedundancies`) is intentionally omitted as an open
conjecture in the paper. -/
theorem erkensLaveaux21_atlas :
    -- (1) Linear pattern matching characterization (`Prop. 3.1`) and renaming (`Lem. 4.3`, `Lem. 4.4`)
    (forall {F V W : Type} [DecidableEq V] {ar : F -> Nat} {ell : Term F V} {t : Term F W},
      TermIsLinear ell -> ell.WellArity ar -> t.WellArity ar ->
      (TermMatches ell t <-> forall p f, termHeadFun? ell p = some f -> termHeadFun? t p = some f)) /\
    (forall {F V W : Type} [DecidableEq V] (t : Term F V),
      let rp := renameTerm t
      TermEqModVar t rp.1 /\ IsPosAnnotated rp.1 /\
      (forall p x, termSubterm? t p = some (.var x) -> termSubterm? rp.1 p = some (.var p)) /\
      (forall u : Term F W, TermMatches t u <-> TermMatches rp.1 u /\ ConsistentPartition u rp.2)) /\
    -- (2) APMA correctness and non-redundancy (`Thm. 3.8`, `Lem. 3.10`)
    (forall {F W I : Type} [DecidableEq F] {ar : F -> Nat} {L : List (IndexedPattern F Pos I)}
      (select : List Pos -> Pos) (prune : Bool), APMARootPrecond ar L ->
      IsWellArityIndexedMatchingFn (W := W) ar L (matchAPMA ar L select prune)) /\
    (forall {F W I : Type} [DecidableEq F] {ar : F -> Nat} {L : List (IndexedPattern F Pos I)}
      (select : List Pos -> Pos) (_hroot : APMARootPrecond ar L) (_w0 : W),
      let tree := constructAPMATree ar L select true
      let M := constructAPMA ar L select true
      let hord := compileAPMA_forwardOrdered tree
      IsWellArityIndexedMatchingFn (W := W) ar L (matchAPMA ar L select true) /\
      (forall s, s < M.states.length -> Not (APMAStateDead (W := W) ar M hord s)) /\
      (forall s, s < M.states.length -> Not (APMAStateBotRedundant (W := W) ar M hord s)) /\
      (forall s f, s < M.states.length -> Not (APMAEdgeDropRedundant (W := W) ar M s f)) /\
      (forall s f, s < M.states.length ->
        (Exists fun g : F => Not (g = f) /\ ar f <= ar g) ->
        Not (APMAStateFunRedundant (W := W) ar M hord s f))) /\
    -- (3) CA correctness, two-phase matching, redundancy removal, complexity, `Ex. 4.13`
    (forall {F W I : Type} [DecidableEq F] [DecidableEq W]
      (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair) (t : Term F W)
      (ip : IndexedPartition I),
      Membership.mem (evalCA Ps select t) ip <-> Membership.mem Ps ip /\ ConsistentPartition t ip.1) /\
    (forall {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
      {ar : F -> Nat} {L : List (IndexedPattern F V I)}
      (selAPMA : List Pos -> Pos) (prune : Bool) (selCA : List PosPair -> PosPair),
      ANPMARootPrecond ar L ->
      forall t : Term F W, t.WellArity ar -> forall pr : IndexedPattern F V I,
        Membership.mem (twoPhaseAPMACAMatch ar L selAPMA prune selCA t) pr <->
          Membership.mem L pr /\ TermMatches pr.1 t) /\
    (forall {F W I : Type} [DecidableEq F] [DecidableEq W]
      {M : CA I} (hord : M.ForwardOrdered) {v : Nat} (_hv_pos : 0 < v)
      {pr : PosPair} {eqT neqT : Nat} (_hv_st : M.states[v]? = some (.consSt pr eqT neqT))
      (keepEq : Bool),
      (forall t : Term F W, CAReachesState M t 0 v ->
        if keepEq then termSubtermEq t pr.fst pr.snd else Not (termSubtermEq t pr.fst pr.snd)) ->
      let tgt := if keepEq then eqT else neqT
      let M' := bypassCAState M v tgt
      Exists fun hord' : M'.ForwardOrdered =>
        (forall t : Term F W, forall s : Nat, CAReachesState M' t 0 s -> CAReachesState M t 0 s) /\
        (forall t : Term F W, evalCAFrom M' hord' t 0 = evalCAFrom M hord t 0) /\
        CALe (F := F) (W := W) M' M hord' hord /\
        (forall t : Term F W, CAReachesState M t 0 v ->
          evalDepthCAFrom M' hord' t 0 + 1 = evalDepthCAFrom M hord t 0)) /\
    (forall {F W I : Type} [DecidableEq F] [DecidableEq W]
      (Ps : List (IndexedPartition I)) (select : List PosPair -> PosPair),
      let tree := constructCATree Ps select
      let M := constructCA Ps select
      let hord := compileCA_forwardOrdered tree
      let m := (allPartitionPairs Ps).length
      (forall t : Term F W, evalDepthCAFrom M hord t 0 <= m) /\
      M.numStates + 1 <= 2 ^ (m + 1) /\ M.numStates <= 2 ^ (m + 1) - 1) /\
    (forall (k : Nat) (select : List PosPair -> PosPair),
      let Ps := ex413Partitions k
      let tree := constructCATree Ps select
      let M := constructCA Ps select
      let hord := compileCA_forwardOrdered tree
      let m := k * (k - 1) / 2
      (allPartitionPairs Ps).length = m /\
      (forall t : Term Nat Nat, evalDepthCAFrom M hord t 0 = m) /\
      M.numStates = 2 ^ (m + 1) - 1 /\
      (2 <= k -> Not (M.numStates = 2 ^ m))) /\
    -- (4) ANPMA construction, invariants, unique final state, correctness, termination (`Lem. 5.2` - `Cor. 5.6`)
    (forall {F V I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq I]
      {ar : F -> Nat} {L : List (IndexedPattern F V I)}
      (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool),
      ANPMARootPrecond ar L ->
      let tree := constructANPMATree ar L select prune
      let M := constructANPMA ar L select prune
      M.ForwardOrdered /\ M.IsTree /\ M.StatesPartition /\ M.labelM_pos 0 = some [] /\
      ValidANPMANode ar L prune (.var []) [] [] tree /\ ANPMATreeWellFormed (.var []) [] [] tree) /\
    (forall {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
      {ar : F -> Nat} {L : List (IndexedPattern F V I)}
      (select : List Pos -> List PosPair -> Sum Pos PosPair) (prune : Bool),
      ANPMARootPrecond ar L ->
      IsWellArityNonLinearMatchingFn (W := W) ar L (matchANPMA ar L select prune)) /\
    (forall {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
      {ar : F -> Nat} {L : List (IndexedPattern F V I)}
      (select : List Pos -> List PosPair -> Sum Pos PosPair)
      (selPos : List Pos -> Pos) (selPair : List PosPair -> PosPair) (prune : Bool),
      ANPMARootPrecond ar L ->
      let tree := constructANPMATree ar L select prune
      let M := constructANPMA ar L select prune
      let hord := compileANPMA_forwardOrdered tree
      0 < M.numStates /\
      (forall t : Term F W,
        evalDepthANPMAFrom M hord t 0 <= (anpmaAllPositions L).length + (anpmaAllPairs L).length) /\
      ANPMATreeTwoPhase (constructANPMATree ar L (anpmaMatchFirstSelect selPos selPair) prune) /\
      (forall t : Term F W, t.WellArity ar -> forall orig : IndexedPattern F V I,
        Membership.mem (matchANPMA ar L (anpmaMatchFirstSelect selPos selPair) prune t) orig <->
          Membership.mem (twoPhaseAPMACAMatch ar L selPos prune selPair t) orig)) /\
    -- (5) Worked witnesses (`Fig. 5`, `Fig. 6` / `Ex. 5.9`, ancestor-`bot` guard)
    ((constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true).numStates = 12 /\
      ANPMAStateNeqRedundant (W := Nat) fig5Arity
        (constructANPMA fig5Arity fig5Patterns fig5SelectMatchFirst true)
        (compileANPMA_forwardOrdered (constructANPMATree fig5Arity fig5Patterns fig5SelectMatchFirst true)) 3) /\
    (fig6PrunedANPMA.numStates = 26 /\
      evalDepthANPMAFrom fig6PrunedANPMA (compileANPMA_forwardOrdered fig6PrunedTree)
        (.app 0 [.app 1 [], .app 1 []] : Term Nat Nat) 0 <
      evalDepthANPMAFrom (constructANPMA fig6Arity fig6Patterns fig5SelectMatchFirst true)
        (compileANPMA_forwardOrdered (constructANPMATree fig6Arity fig6Patterns fig5SelectMatchFirst true))
        (.app 0 [.app 1 [], .app 1 []] : Term Nat Nat) 0) /\
    (matchANPMA fig5Arity ancBotPatterns fig5SelectMatchFirst true
      (.app 0 [.app 0 [.app 2 [], .app 2 []], .app 0 [.app 2 [], .app 2 []]] : Term Nat Nat) =
      [(.app 0 [.var 0, .var 0], 1)] /\
      evalANPMATree (stripBotAtPos [1, 1] (constructANPMATree fig5Arity ancBotPatterns fig5SelectMatchFirst true))
        (.app 0 [.app 0 [.app 2 [], .app 2 []], .app 0 [.app 2 [], .app 2 []]] : Term Nat Nat) = []) := by
  have h5 := fig5_anpma_worked_witness
  have h6 := fig6_interleaving_depth_reduction
  have ha := ancestor_bot_pruning_witness
  refine And.intro (fun h1 h2 h3 => prop3_1_altmatching h1 h2 h3)
    (And.intro (fun t => lem4_3_rename t)
      (And.intro (fun sel pr hr => thm3_8_correctness_apma sel pr hr)
        (And.intro (fun sel hr w0 => lem3_10_apma_nonredundancy sel hr w0)
          (And.intro (fun Ps sel t ip => thm4_8_ca_correct Ps sel t ip)
            (And.intro (fun sA pr sC hr => cor4_8_apma_ca_two_phase sA pr sC hr.1 hr.2.1 hr.2.2)
              (And.intro
                (by intro _ _ _ _ _ _ hord _ hv _ _ _ hst ke hf; exact lem4_11_ca_remove_redundant hord hv hst ke hf)
                (And.intro (fun Ps sel => lem4_12_ca_complexity Ps sel)
                  (And.intro (fun k sel =>
                    let hex := ex4_13_full_binary_ca (F := Nat) (W := Nat) k sel
                    And.intro hex.1 (And.intro hex.2.1 (And.intro hex.2.2.2.1 hex.2.2.2.2.1)))
                    (And.intro (fun sel pr hr => lem5_2_anpma_proper_construction sel pr hr)
                      (And.intro (fun sel pr hr => thm5_5_correctness_anpma sel pr hr)
                        (And.intro (fun sel sP sC pr hr => cor5_6_anpma_termination_and_two_phase sel sP sC pr hr)
                          (And.intro (And.intro h5.1.1 h5.2.2.2.2.2)
                            (And.intro (And.intro h6.1 h6.2.2.2.2.2.2.2)
                              (And.intro ha.2.2.2.1 ha.2.2.2.2.1))))))))))))))

end PNP.ErkensLaveaux21
