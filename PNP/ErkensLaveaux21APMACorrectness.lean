/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ErkensLaveaux21APMACore

/-!
# Erkens and Laveaux (2021) Module 2b: APMA Correctness and Non-Redundancy (`Lem. 3.4` - `Lem. 3.10`)

Lean-core-only formalization (zero external library dependencies) of the APMA soundness,
completeness, and non-redundancy theorems from Section 3 of Rick Erkens and Maurice Laveaux,
*"Adaptive Non-linear Pattern Matching Automata"* (*Logical Methods in Computer Science*, Vol. 17,
Issue 4, 21:1-21:31, Dec. 2021, `doi:10.46298/lmcs-17(4:21)2021`, `arXiv:2011.13752`), building
directly on `PNP.ErkensLaveaux21APMACore`.

## Main Results

1. **Prefix Satisfaction and Branch-Tree Correspondence:**
   - `prefSat_replace_mono`, `prefSat_termReplace`, `prefSat_replace_app_iff`,
     `prefSat_replace_bot_iff`, `slice_state_spec`, `exists_leaf_for_pattern`, and
     `evalAPMATree_reaches_or_fails`.
2. **APMA Correctness (`Lem. 3.4` - `Thm. 3.8`):**
   - `lem3_4_final_states` (`(a)-(d)`), `lem3_5_match_invariant`, `lem3_6_uniquestate`,
     `lem3_7_valid_matches`, and `thm3_8_correctness_apma` (`IsWellArityIndexedMatchingFn ar L`).
3. **Redundancy and Non-Redundancy (`Def. 3.9` and `Lem. 3.10`):**
   - `APMAStateDead`, `APMAStateBotRedundant`, `APMAStateFunRedundant`, `APMAEdgeDropRedundant`,
     and `lem3_10_apma_nonredundancy` (unconditional non-deadness, `bot`-non-redundancy, and
     edge-drop non-redundancy under `prune = true`, plus semantic `f`-non-redundancy under
     `Exists g, Not (g = f) /\ ar f <= ar g` and corollary `g not in F_s`).
-/

set_option autoImplicit false

namespace PNP.ErkensLaveaux21

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Prefix Satisfaction and Branch Correspondence Helpers -/

/-- Child-order preservation under `termSubterm?` for `WellArity`. -/
theorem wellArity_subterm {F V : Type} {ar : F -> Nat} {t u : Term F V} {p : Pos}
    (ht : t.WellArity ar) (hu : termSubterm? t p = some u) : u.WellArity ar := by
  induction p generalizing t with
  | nil => cases hu; exact ht
  | cons i p ih =>
    cases t with
    | var _ => cases hu
    | app f ts =>
      cases ht with | app _ hts =>
        simp only [termSubterm?] at hu
        cases hc : getChild1? ts i with
        | none => rw [hc] at hu; cases hu
        | some c => rw [hc] at hu; exact ih (hts c (mem_of_getChild1?_eq_some hc)) hu

/-- Helper: every `PrefTerm` in `prefVars pos n` is a `.var`. -/
theorem mem_prefVars_isVar {F : Type} {pos : Pos} {n : Nat} {p : PrefTerm F}
    (hmem : Membership.mem (prefVars pos n) p) : Exists fun vp : Pos => p = .var vp := by
  simp only [prefVars, List.mem_map] at hmem
  cases hmem with | intro k hk => exact Exists.intro (pos ++ [k + 1]) hk.2.symm

/-- Helper: `ListRel PrefSat ps ts` holds whenever `ps.length = ts.length` and every `p in ps` is `.var`. -/
theorem listRel_prefSat_of_vars {F W : Type} (ps : List (PrefTerm F)) (ts : List (Term F W))
    (hlen : ps.length = ts.length)
    (hvars : forall p, Membership.mem ps p -> Exists fun vp : Pos => p = .var vp) :
    ListRel PrefSat ps ts := by
  induction ps generalizing ts with
  | nil =>
    cases ts with
    | nil => exact ListRel.nil
    | cons _ _ => cases hlen
  | cons p ps ih =>
    cases ts with
    | nil => cases hlen
    | cons t ts =>
      cases hvars p List.mem_cons_self with | intro vp hvp =>
        subst hvp
        exact ListRel.cons (PrefSat.var vp t)
          (ih ts (Nat.succ.inj hlen) (fun q hq => hvars q (List.mem_cons_of_mem _ hq)))

/-- Helper: restoring one replaced element on the left of `ListRel`. -/
theorem listRel_setChild1_inv {alpha beta : Type} {R : alpha -> beta -> Prop}
    {xs : List alpha} {ys : List beta} {i : Nat} {a a' : alpha}
    (hx : getChild1? xs i = some a)
    (hrel : ListRel R (setChild1 xs i a') ys)
    (hfix : forall b, R a' b -> R a b) : ListRel R xs ys := by
  induction xs generalizing ys i with
  | nil => cases i with | zero => cases hx | succ _ => cases hx
  | cons x xs ih =>
    cases i with
    | zero => cases hx
    | succ k =>
      cases k with
      | zero =>
        simp only [getChild1?, List.getElem?_cons_zero] at hx
        cases hx
        cases hrel with | cons h1 h2 => exact ListRel.cons (hfix _ h1) h2
      | succ m =>
        cases hrel with | cons h1 h2 => exact ListRel.cons h1 (ih (i := m + 1) hx h2)

/-- Replacing `.var vp` at `pos` only strengthens `PrefSat`: `PrefSat (prefReplace pref pos u) t -> PrefSat pref t`. -/
theorem prefSat_replace_mono {F W : Type} {pref u : PrefTerm F} {t : Term F W} {pos vp : Pos}
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hsat : PrefSat (prefReplace pref pos u) t) : PrefSat pref t := by
  induction pos generalizing pref t with
  | nil => cases hvar; exact PrefSat.var vp t
  | cons i p ih =>
    cases pref with
    | var vp' => exact PrefSat.var vp' t
    | bot _ _ => cases hvar
    | app h ps =>
      simp only [prefSubterm?] at hvar
      cases hc : getChild1? ps i with
      | none => rw [hc] at hvar; cases hvar
      | some c =>
        rw [hc] at hvar
        simp only [prefReplace, hc] at hsat
        cases hsat with | app _ _ _ hrel =>
          exact PrefSat.app h ps _ (listRel_setChild1_inv hc hrel (fun _ hb => ih hvar hb))

/-- Replacing one element in the right list of `ListRel` preserves `ListRel`. -/
theorem listRel_setChild1_right {alpha beta : Type} {R : alpha -> beta -> Prop}
    {xs : List alpha} {ys : List beta} (hrel : ListRel R xs ys)
    {i : Nat} {a : alpha} {b b' : beta}
    (ha : getChild1? xs i = some a) (hb : getChild1? ys i = some b) (hr : R a b') :
    ListRel R xs (setChild1 ys i b') := by
  induction hrel generalizing i with
  | nil => cases i with | zero => cases ha | succ _ => cases ha
  | cons hr0 hrest ih =>
    cases i with
    | zero => cases ha
    | succ k =>
      cases k with
      | zero => cases ha; cases hb; exact ListRel.cons hr hrest
      | succ m => exact ListRel.cons hr0 (ih (i := m + 1) ha hb)

/-- Replacing `u[pos]` by any term `sub` preserves `PrefSat pref` whenever `pref[pos] = some (.var vp)`. -/
theorem prefSat_termReplace {F W : Type} {pref : PrefTerm F} {u sub : Term F W} {pos vp : Pos}
    (hsat : PrefSat pref u) (hvar : prefSubterm? pref pos = some (.var vp)) :
    PrefSat pref (termReplace u pos sub) := by
  induction pos generalizing pref u with
  | nil => cases hvar; exact PrefSat.var vp sub
  | cons i p ih =>
    cases pref with
    | var vp' => exact PrefSat.var vp' _
    | bot _ _ => cases hvar
    | app h ps =>
      simp only [prefSubterm?] at hvar
      cases hc : getChild1? ps i with
      | none => rw [hc] at hvar; cases hvar
      | some c =>
        rw [hc] at hvar
        cases hsat with | app _ _ _ hrel =>
          have hbd := bounds_of_getChild1?_eq_some hc
          have hlen := ListRel.length_eq hrel
          rw [hlen] at hbd
          cases getChild1?_of_bounds hbd.1 hbd.2 with | intro ct hct =>
            simp only [termReplace, hct]
            exact PrefSat.app h ps _ (listRel_setChild1_right hrel hc hct
              (ih (ListRel.getChild1? hrel hc hct) hvar))

/-- A unifying pattern with `pref[pos] = some (.var vp)` and `hasVarPrefixB = false` has a head fun at `pos`. -/
theorem termHeadFun?_of_unifies_no_varPrefix {F : Type} [DecidableEq F]
    {ell : Term F Pos} {pref : PrefTerm F} {pos vp : Pos}
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hunif : prefUnifiesB ell pref = true) (hvp : hasVarPrefixB ell pos = false) :
    Exists fun f : F => termHeadFun? ell pos = some f := by
  induction pos generalizing ell pref with
  | nil =>
    cases ell with
    | var _ => simp [hasVarPrefixB] at hvp
    | app f _ => exact Exists.intro f rfl
  | cons i p ih =>
    cases ell with
    | var _ => simp [hasVarPrefixB] at hvp
    | app g ts =>
      cases pref with
      | var _ => cases hvar
      | bot _ _ => cases hvar
      | app h ps =>
        simp only [prefSubterm?] at hvar
        cases hc : getChild1? ps i with
        | none => rw [hc] at hvar; cases hvar
        | some c =>
          rw [hc] at hvar
          simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif
          have hbd := bounds_of_getChild1?_eq_some hc
          rw [<- hunif.1.2] at hbd
          cases getChild1?_of_bounds hbd.1 hbd.2 with | intro ct hct =>
            simp only [hasVarPrefixB, hct] at hvp
            have hlist := (prefUnifiesListB_iff ts ps).mp hunif.2
            have hi1 : i - 1 < ts.length := by
              cases i with | zero => cases hc | succ m => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hbd.2
            have hi2 : i - 1 < ps.length := by rw [<- hunif.1.2]; exact hi1
            have hct_eq : ts[i - 1]'hi1 = ct := Option.some.inj
              ((List.getElem?_eq_getElem hi1).symm.trans (by cases i with | zero => cases hct | succ m => exact hct))
            have hc_eq : ps[i - 1]'hi2 = c := Option.some.inj
              ((List.getElem?_eq_getElem hi2).symm.trans (by cases i with | zero => cases hc | succ m => exact hc))
            have hunif_c : prefUnifiesB ct c = true := by
              rw [<- hct_eq, <- hc_eq]; exact hlist.2 (i - 1) hi1 hi2
            simp only [termHeadFun?, termSubterm?, hct]
            exact ih hvar hunif_c hvp

/-- Characterization of `PrefSat (prefReplace pref pos (.app f (prefVars pos (ar f)))) t`. -/
theorem prefSat_replace_app_iff {F W : Type} {ar : F -> Nat}
    {pref : PrefTerm F} {t : Term F W} {pos vp : Pos} {f : F}
    (hwell : t.WellArity ar) (hsat : PrefSat pref t) (hvar : prefSubterm? pref pos = some (.var vp)) :
    PrefSat (prefReplace pref pos (.app f (prefVars pos (ar f)))) t <-> termHeadFun? t pos = some f := by
  constructor
  . intro hsat'
    have hsub := prefSat_subterm hsat' (prefSubterm?_replace_self (.app f (prefVars pos (ar f))) hvar)
    cases hsub with | intro u hu =>
      cases hu.2 with | app _ _ _ _ => simp only [termHeadFun?, hu.1]
  . intro hhead
    simp only [termHeadFun?] at hhead
    cases hsub : termSubterm? t pos with
    | none => rw [hsub] at hhead; cases hhead
    | some u =>
      rw [hsub] at hhead
      cases u with
      | var _ => cases hhead
      | app g ts =>
        cases hhead
        cases wellArity_subterm hwell hsub with | app hlen _ =>
          refine prefSat_replace hsat hvar hsub (PrefSat.app f (prefVars pos (ar f)) ts
            (listRel_prefSat_of_vars _ _ (by rw [prefVars_length, hlen]) (fun _ hm => mem_prefVars_isVar hm)))

/-- Characterization of `PrefSat (prefReplace pref pos (.bot pos fs)) t`. -/
theorem prefSat_replace_bot_iff {F W : Type} {pref : PrefTerm F} {t : Term F W}
    {pos vp : Pos} {fs : List F} (hsat : PrefSat pref t) (hvar : prefSubterm? pref pos = some (.var vp)) :
    PrefSat (prefReplace pref pos (.bot pos fs)) t <->
      (termHeadFun? t pos = none \/ Exists fun g : F => termHeadFun? t pos = some g /\ Not (Membership.mem fs g)) := by
  constructor
  . intro hsat'
    have hsub := prefSat_subterm hsat' (prefSubterm?_replace_self (.bot pos fs) hvar)
    cases hsub with | intro u hu =>
      cases hu.2 with
      | bot_var _ _ _ => exact Or.inl (by simp [termHeadFun?, hu.1])
      | bot_app _ _ g ts hnot => exact Or.inr (Exists.intro g (And.intro (by simp [termHeadFun?, hu.1]) hnot))
  . intro hmiss
    cases prefSat_subterm hsat hvar with | intro u hu =>
      cases u with
      | var x => exact prefSat_replace hsat hvar hu.1 (PrefSat.bot_var pos fs x)
      | app g ts =>
        have hhd : termHeadFun? t pos = some g := by simp [termHeadFun?, hu.1]
        have hnot : Not (Membership.mem fs g) := by
          cases hmiss with
          | inl hn => rw [hhd] at hn; cases hn
          | inr hex =>
            cases hex with | intro g' hg' => rw [hhd] at hg'; cases hg'.1; exact hg'.2
        exact prefSat_replace hsat hvar hu.1 (PrefSat.bot_app pos fs g ts hnot)

/-- Bound on the compiled slice `[cid, cid + len)` of any branch looked up in `compileAPMABranches`. -/
theorem compileAPMABranches_child_bounds {F I : Type} [DecidableEq F]
    (fBranches : List (Prod F (APMATree F I))) :
    forall (nid : Nat) (f : F) (ch : APMATree F I) (cid : Nat),
      assocLookup fBranches f = some ch ->
      assocLookup (compileAPMABranches nid fBranches).1 f = some cid ->
      nid <= cid /\
      cid + (compileAPMATree cid ch).length <=
        nid + (compileAPMABranches nid fBranches).2.1.length := by
  induction fBranches with
  | nil => intro _ _ _ _ h _; cases h
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      intro nid f ch cid h1 h2
      simp only [compileAPMABranches, assocLookup, List.length_append] at h1 h2 |-
      cases hbeq : (f == f0) with
      | true =>
        simp only [hbeq, ite_true] at h1 h2
        cases h1; cases h2
        exact And.intro (Nat.le_refl nid) (Nat.add_le_add_left (Nat.le_add_right _ _) nid)
      | false =>
        simp only [hbeq, Bool.false_eq_true, ite_false] at h1 h2
        have hih := ih (nid + (compileAPMATree nid ch0).length) f ch cid h1 h2
        refine And.intro (Nat.le_trans (Nat.le_add_right _ _) hih.1) ?_
        rw [Nat.add_assoc] at hih
        exact hih.2

/-- Helper: given `s` inside compiled `bs` starting at `nid`, find the unique branch `(f0, ch0, childId)`
containing `s` and its `SliceMatchesTree` and `assocLookup` properties. -/
theorem find_branch_for_state {F I : Type} [DecidableEq F] {M : APMA F I}
    (bs : List (Prod F (APMATree F I))) :
    forall (pre post : List (APMAState F I)) (nid s : Nat),
      (bs.map Prod.fst).Nodup ->
      pre.length = nid ->
      M.states = pre ++ (compileAPMABranches nid bs).2.1 ++ post ->
      nid <= s -> s < nid + (compileAPMABranches nid bs).2.1.length ->
      Exists fun f0 : F => Exists fun ch0 : APMATree F I => Exists fun childId : Nat =>
        Membership.mem bs (f0, ch0) /\
        SliceMatchesTree M.states childId ch0 /\
        childId <= s /\ s < childId + (compileAPMATree childId ch0).length /\
        assocLookup (compileAPMABranches nid bs).1 f0 = some childId /\
        (forall f' mid, assocLookup (compileAPMABranches nid bs).1 f' = some mid ->
          f' = f0 \/ Exists fun ch' : APMATree F I => Membership.mem bs (f', ch') /\
            ((mid + (compileAPMATree mid ch').length <= childId) \/
             (childId + (compileAPMATree childId ch0).length <= mid))) := by
  induction bs with
  | nil =>
    intro _ _ nid s _ _ _ hs1 hs2
    exact False.elim (Nat.not_lt_of_ge hs1 (by simpa [compileAPMABranches] using hs2))
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      intro pre post nid s hnd hpre hstates hs1 hs2
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [compileAPMABranches, List.length_append] at hstates hs2
      let restNid := nid + (compileAPMATree nid ch0).length
      have hsl0 : SliceMatchesTree M.states nid ch0 :=
        Exists.intro pre (Exists.intro ((compileAPMABranches restNid rest).2.1 ++ post)
          (And.intro hpre (by rw [hstates]; simp only [restNid, List.append_assoc])))
      cases Nat.lt_or_ge s restNid with
      | inl hs_c =>
        refine Exists.intro f0 (Exists.intro ch0 (Exists.intro nid
          (And.intro List.mem_cons_self (And.intro hsl0 (And.intro hs1 (And.intro hs_c
            (And.intro (by simp [compileAPMABranches, assocLookup]) (fun f' mid hlu => ?_))))))))
        simp only [compileAPMABranches, assocLookup] at hlu
        by_cases hff0 : f' = f0
        . exact Or.inl hff0
        . have hbe : (f' == f0) = false := beq_false_of_ne hff0
          simp only [hbe, Bool.false_eq_true, ite_false] at hlu
          have hmem_r := mem_of_assocLookup_eq_some hlu
          have hbd_r := (compileAPMABranches_edges_spec rest restNid).1 f' mid hmem_r
          have hsl_r := (slice_of_compileAPMABranches (states := M.states)
            (pre := pre ++ compileAPMATree nid ch0) (post := post)
            (nid := restNid) (fBranches := rest) (by simp [restNid, List.length_append, hpre])
            (by rw [hstates]; simp only [restNid, List.append_assoc])).2 f' mid hlu
          cases hsl_r with | intro ch' hch' =>
            exact Or.inr (Exists.intro ch' (And.intro
              (List.mem_cons_of_mem (f0, ch0) (mem_of_assocLookup_eq_some hch'.1)) (Or.inr hbd_r.1)))
      | inr hs_r =>
        have hih := ih (pre ++ compileAPMATree nid ch0) post restNid s hnd.2
          (by simp [restNid, List.length_append, hpre])
          (by rw [hstates]; simp only [restNid, List.append_assoc]) hs_r (by rw [Nat.add_assoc]; exact hs2)
        cases hih with | intro f1 r1 =>
          cases r1 with | intro ch1 r2 =>
            cases r2 with | intro cid hc =>
              have hne_f : Not (f1 = f0) := fun heq => by
                subst heq
                exact hnd.1 (List.mem_map.mpr (Exists.intro (f1, ch1) (And.intro hc.1 rfl)))
              have hbe1 : (f1 == f0) = false := beq_false_of_ne hne_f
              refine Exists.intro f1 (Exists.intro ch1 (Exists.intro cid
                (And.intro (List.mem_cons_of_mem (f0, ch0) hc.1)
                  (And.intro hc.2.1 (And.intro hc.2.2.1 (And.intro hc.2.2.2.1 (And.intro ?_
                    (fun f' mid hlu => ?_))))))))
              . simp only [compileAPMABranches, assocLookup, hbe1, Bool.false_eq_true, ite_false]
                exact hc.2.2.2.2.1
              . simp only [compileAPMABranches, assocLookup] at hlu
                by_cases hff0 : f' = f0
                . subst hff0
                  simp only [beq_self_eq_true, ite_true] at hlu
                  have hmid : mid = nid := (Option.some.inj hlu).symm
                  subst hmid
                  have hbd_c := (compileAPMABranches_edges_spec rest restNid).1 f1 cid
                    (mem_of_assocLookup_eq_some hc.2.2.2.2.1)
                  exact Or.inr (Exists.intro ch0 (And.intro List.mem_cons_self (Or.inl hbd_c.1)))
                . have hbe : (f' == f0) = false := beq_false_of_ne hff0
                  simp only [hbe, Bool.false_eq_true, ite_false] at hlu
                  cases hc.2.2.2.2.2 f' mid hlu with
                  | inl heq => exact Or.inl heq
                  | inr hex =>
                    cases hex with | intro ch' hch' =>
                      exact Or.inr (Exists.intro ch' (And.intro
                        (List.mem_cons_of_mem (f0, ch0) hch'.1) hch'.2))

/-- Helper: every state `s` in a compiled `ValidAPMANode` slice corresponds to a `(subPref, subTree)`
preserving `NodeProps` and matching `ReachesState M t base s <-> PrefSat subPref t`. -/
theorem slice_state_spec {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {prune : Bool} {M : APMA F I}
    (hroot : APMARootPrecond ar L) (hord : M.ForwardOrdered) :
    forall (tree : APMATree F I) (base : Nat) (pref : PrefTerm F),
      SliceMatchesTree M.states base tree ->
      ValidAPMANode ar L prune pref tree ->
      NodeProps ar L pref ->
      TreeNodupBranches tree ->
      forall s : Nat, base <= s -> s < base + (compileAPMATree base tree).length ->
        Exists fun subPref : PrefTerm F =>
          Exists fun subTree : APMATree F I =>
            ValidAPMANode ar L prune subPref subTree /\
            NodeProps ar L subPref /\
            SliceMatchesTree M.states s subTree /\
            (forall t : Term F W, PrefSat subPref t -> PrefSat pref t) /\
            (forall t : Term F W, t.WellArity ar -> PrefSat pref t ->
              (ReachesState M t base s <-> PrefSat subPref t)) := by
  refine APMATree.ind (P := fun tr =>
    forall (base : Nat) (pref : PrefTerm F),
      SliceMatchesTree M.states base tr ->
      ValidAPMANode ar L prune pref tr ->
      NodeProps ar L pref ->
      TreeNodupBranches tr ->
      forall s : Nat, base <= s -> s < base + (compileAPMATree base tr).length ->
        Exists fun subPref : PrefTerm F =>
          Exists fun subTree : APMATree F I =>
            ValidAPMANode ar L prune subPref subTree /\
            NodeProps ar L subPref /\
            SliceMatchesTree M.states s subTree /\
            (forall t : Term F W, PrefSat subPref t -> PrefSat pref t) /\
            (forall t : Term F W, t.WellArity ar -> PrefSat pref t ->
              (ReachesState M t base s <-> PrefSat subPref t))) ?_ ?_
  . intro pats base pref hslice hvalid hprops _ s hs1 hs2
    have heq : s = base := Nat.le_antisymm
      (Nat.le_of_lt_succ (by simpa [compileAPMATree] using hs2)) hs1
    subst heq
    exact Exists.intro pref (Exists.intro (.final pats) (And.intro hvalid (And.intro hprops
      (And.intro hslice (And.intro (fun _ h => h) (fun _ _ hp =>
        Iff.intro (fun _ => hp) (fun _ => ReachesState.refl s)))))))
  . intro pos fBranches botBranch ihF ihBot base pref hslice hvalid hprops hnd s hs1 hs2
    cases hvalid with | match_node _ _ vp _ _ hpos_w hvar hfs hf_valid hbot_isSome hbot_some hbot_none =>
      cases hnd with | matchNode _ _ _ hnd_fst hnd_f hnd_bot =>
        cases hslice with | intro pre rest =>
          cases rest with | intro post hpair =>
            have hpre := hpair.1
            have hstates := hpair.2
            have hbr_end := spec_compileAPMABranches fBranches (base + 1)
            have hlen_self := length_compileAPMATree_match base pos fBranches botBranch
            have h_end_eq : (compileAPMABranches (base + 1) fBranches).2.2 =
                base + 1 + (compileAPMABranches (base + 1) fBranches).2.1.length := by
              rw [hbr_end.1, hbr_end.2]
            have htotal_eq : base + (compileAPMATree base (.matchNode pos fBranches botBranch)).length =
                (compileAPMABranches (base + 1) fBranches).2.2 +
                  optCompiledLen (compileAPMABranches (base + 1) fBranches).2.2 botBranch := by
              rw [hlen_self, h_end_eq]; simp only [Nat.add_assoc]
            have hhead : M.states[base]? = some (.matchSt pos (compileAPMABranches (base + 1) fBranches).1
                (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)) := by
              have hget := getElem?_of_sliceMatchesTree
                (Exists.intro pre (Exists.intro post (And.intro hpre hstates))) (k := 0) (by
                  rw [hlen_self, Nat.add_comm 1]
                  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _))
              rw [Nat.add_zero, compileAPMATree_match_head] at hget; exact hget
            let hbr_pre := pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
              (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)]
            let hbr_post := optCompiledStates (compileAPMABranches (base + 1) fBranches).2.2 botBranch ++ post
            have hbr_pre_len : hbr_pre.length = base + 1 := by simp [hbr_pre, List.length_append, hpre]
            have hbr_states : M.states = hbr_pre ++ (compileAPMABranches (base + 1) fBranches).2.1 ++ hbr_post := by
              rw [hstates, compileAPMATree_match_eq]; simp only [hbr_pre, hbr_post, List.append_assoc]
            by_cases hs0 : s = base
            . subst hs0
              exact Exists.intro pref (Exists.intro (.matchNode pos fBranches botBranch)
                (And.intro (ValidAPMANode.match_node pref pos vp fBranches botBranch hpos_w hvar hfs
                  hf_valid hbot_isSome hbot_some hbot_none) (And.intro hprops (And.intro
                  (Exists.intro pre (Exists.intro post (And.intro hpre hstates)))
                  (And.intro (fun _ h => h) (fun _ _ hp =>
                    Iff.intro (fun _ => hp) (fun _ => ReachesState.refl s)))))))
            . have hs_gt : base + 1 <= s := Nat.lt_of_le_of_ne hs1 (fun he => hs0 he.symm)
              cases Nat.lt_or_ge s (compileAPMABranches (base + 1) fBranches).2.2 with
              | inl hs_f =>
                have hfb := find_branch_for_state fBranches hbr_pre hbr_post (base + 1) s
                  hnd_fst hbr_pre_len hbr_states hs_gt (by rw [<- h_end_eq]; exact hs_f)
                cases hfb with | intro f0 r1 => cases r1 with | intro ch0 r2 => cases r2 with | intro cid hc =>
                  have hfs_mem : Membership.mem (dedupList ((L.filter (fun pr =>
                      prefUnifiesB pr.1 pref)).filterMap (fun pr => termHeadFun? pr.1 pos))) f0 := by
                    rw [<- hfs]; exact List.mem_map.mpr (Exists.intro (f0, ch0) (And.intro hc.1 rfl))
                  let prefF := prefReplace pref pos (.app f0 (prefVars pos (ar f0)))
                  have hih := ihF f0 ch0 hc.1 cid prefF hc.2.1 (hf_valid f0 ch0 hc.1)
                    (nodeProps_step_app hroot hprops hvar hfs_mem) (hnd_f f0 ch0 hc.1) s hc.2.2.1 hc.2.2.2.1
                  cases hih with | intro subPref r3 => cases r3 with | intro subTree hs_sub =>
                    refine Exists.intro subPref (Exists.intro subTree (And.intro hs_sub.1
                      (And.intro hs_sub.2.1 (And.intro hs_sub.2.2.1 (And.intro
                        (fun t ht => prefSat_replace_mono hvar (hs_sub.2.2.2.1 t ht))
                        (fun t hwt hpt => Iff.intro (fun hr => ?_) (fun hsub => ?_)))))))
                    . have hf_reach : termHeadFun? t pos = some f0 /\ ReachesState M t cid s := by
                        cases hr with
                        | refl _ =>
                          exact False.elim (Nat.not_lt_of_ge hs_gt (nat_lt_succ base))
                        | @step_app _ mid _ _ _ _ f' hs_st hhd hlu hrest =>
                          rw [hhead] at hs_st; cases hs_st
                          cases hc.2.2.2.2.2 f' mid hlu with
                          | inl heq =>
                            subst heq; rw [hc.2.2.2.2.1] at hlu; cases hlu; exact And.intro hhd hrest
                          | inr hex =>
                            cases hex with | intro ch' hch' =>
                              cases hch'.2 with
                              | inl hle_cid =>
                                have hsl' := (slice_of_compileAPMABranches hbr_pre_len hbr_states).2 f' mid hlu
                                cases hsl' with | intro ch'' hch'' =>
                                  have hch_eq : ch'' = ch' := by
                                    have hl1 := assocLookup_eq_some_of_nodup hnd_fst hch'.1
                                    rw [hch''.1] at hl1; exact Option.some.inj hl1
                                  subst hch_eq
                                  have hmid_lt : mid < mid + (compileAPMATree mid ch'').length := by
                                    rw [length_compileAPMATree]
                                    exact Nat.lt_add_of_pos_right (apmaTree_size_pos _)
                                  have hbd := reachesState_bounds_of_slice hch''.2 (Nat.le_refl mid)
                                    hmid_lt hrest
                                  exact False.elim (Nat.not_lt_of_ge hc.2.2.1 (Nat.lt_of_lt_of_le hbd hle_cid))
                              | inr hge_cid =>
                                have hle_s := reachesState_le hord hrest
                                exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hge_cid hle_s) hc.2.2.2.1)
                        | step_bot hs_st _ hb hrest =>
                          rw [hhead] at hs_st; cases hs_st
                          cases hbot_tr : botBranch with
                          | none => rw [hbot_tr] at hb; simp [optBotTarget] at hb
                          | some _ =>
                            rw [hbot_tr] at hb; simp [optBotTarget] at hb; subst hb
                            exact False.elim (Nat.not_lt_of_ge (reachesState_le hord hrest) hs_f)
                      exact (hs_sub.2.2.2.2 t hwt ((prefSat_replace_app_iff hwt hpt hvar).mpr hf_reach.1)).mp
                        hf_reach.2
                    . have hpf := hs_sub.2.2.2.1 t hsub
                      have hhd := (prefSat_replace_app_iff hwt hpt hvar).mp hpf
                      exact ReachesState.step_app hhead hhd hc.2.2.2.2.1
                        ((hs_sub.2.2.2.2 t hwt hpf).mpr hsub)
              | inr hs_b =>
                cases hbot_tr : botBranch with
                | none =>
                  rw [htotal_eq, hbot_tr, optCompiledLen, Nat.add_zero] at hs2
                  exact False.elim (Nat.not_lt_of_ge hs_b hs2)
                | some bt =>
                  have hany : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
                      (fun pr => hasVarPrefixB pr.1 pos) = true := by
                    cases hb_any : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
                        (fun pr => hasVarPrefixB pr.1 pos) with
                    | true => rfl
                    | false =>
                      have hno := hbot_none hb_any
                      rw [hno] at hbot_tr; cases hbot_tr
                  let botId := (compileAPMABranches (base + 1) fBranches).2.2
                  let prefBot := prefReplace pref pos (.bot pos (fBranches.map Prod.fst))
                  have hst_bt : M.states = pre ++ compileAPMATree base
                      (.matchNode pos fBranches (some bt)) ++ post := by
                    rw [<- hbot_tr]; exact hstates
                  have hbt_sl := sliceMatchesTree_bot_of_match hpre hst_bt
                  have hbt_valid := hbot_some hany bt hbot_tr
                  have hbt_props : NodeProps ar L prefBot := by
                    simpa [prefBot, hfs] using nodeProps_step_bot hprops hvar hany
                  have hih := ihBot bt hbot_tr botId prefBot hbt_sl hbt_valid hbt_props (hnd_bot bt hbot_tr)
                    s hs_b (by rw [htotal_eq, hbot_tr] at hs2; exact hs2)
                  cases hih with | intro subPref r3 => cases r3 with | intro subTree hs_sub =>
                    refine Exists.intro subPref (Exists.intro subTree (And.intro hs_sub.1
                      (And.intro hs_sub.2.1 (And.intro hs_sub.2.2.1 (And.intro
                        (fun t ht => prefSat_replace_mono hvar (hs_sub.2.2.2.1 t ht))
                        (fun t hwt hpt => Iff.intro (fun hr => ?_) (fun hsub => ?_)))))))
                    . have hbot_reach : (termHeadFun? t pos = none \/ Exists fun g =>
                          termHeadFun? t pos = some g /\ Not (Membership.mem (fBranches.map Prod.fst) g)) /\
                          ReachesState M t botId s := by
                        cases hr with
                        | refl _ =>
                          have hlt_b : base < botId := by
                            dsimp only [botId]; rw [h_end_eq]
                            exact Nat.lt_of_lt_of_le (nat_lt_succ base) (Nat.le_add_right _ _)
                          exact False.elim (Nat.not_lt_of_ge hs_b hlt_b)
                        | @step_app _ mid _ _ _ _ f' hs_st hhd hlu hrest =>
                          rw [hhead] at hs_st; cases hs_st
                          have hbd_e := (compileAPMABranches_edges_spec fBranches (base + 1)).1 f' mid
                            (mem_of_assocLookup_eq_some hlu)
                          have hs_lt_end := reachesState_bounds_of_branches fBranches hbr_pre_len hbr_states
                            hbd_e.1 hbd_e.2 hrest
                          rw [<- h_end_eq] at hs_lt_end
                          exact False.elim (Nat.not_lt_of_ge hs_b hs_lt_end)
                        | step_bot hs_st hmiss hb hrest =>
                          rw [hhead] at hs_st; cases hs_st
                          rw [hbot_tr] at hb; simp [optBotTarget] at hb; subst hb
                          have hmiss' : termHeadFun? t pos = none \/ Exists fun g =>
                              termHeadFun? t pos = some g /\ Not (Membership.mem (fBranches.map Prod.fst) g) := by
                            cases hmiss with
                            | inl hn => exact Or.inl hn
                            | inr hex =>
                              cases hex with | intro g hg =>
                                refine Or.inr (Exists.intro g (And.intro hg.1 (fun hm => ?_)))
                                have hex_b : Exists fun ch => Membership.mem fBranches (g, ch) := by
                                  rw [List.mem_map] at hm
                                  cases hm with | intro pr hpr =>
                                    exact Exists.intro pr.2 (by rw [<- hpr.2]; exact hpr.1)
                                cases hex_b with | intro ch hch =>
                                  have hlu := assocLookup_eq_some_of_nodup hnd_fst hch
                                  have hsl := (slice_of_compileAPMABranches hbr_pre_len hbr_states).1 g ch hlu
                                  cases hsl with | intro cid hcid => rw [hcid.1] at hg; cases hg.2
                          exact And.intro hmiss' hrest
                      exact (hs_sub.2.2.2.2 t hwt ((prefSat_replace_bot_iff hpt hvar).mpr hbot_reach.1)).mp
                        hbot_reach.2
                    . have hpb := hs_sub.2.2.2.1 t hsub
                      have hmiss := (prefSat_replace_bot_iff hpt hvar).mp hpb
                      have hmiss' : termHeadFun? t pos = none \/ Exists fun g => termHeadFun? t pos = some g /\
                          assocLookup (compileAPMABranches (base + 1) fBranches).1 g = none := by
                        cases hmiss with
                        | inl hn => exact Or.inl hn
                        | inr hex =>
                          cases hex with | intro g hg =>
                            refine Or.inr (Exists.intro g (And.intro hg.1 ?_))
                            cases hl : assocLookup (compileAPMABranches (base + 1) fBranches).1 g with
                            | none => rfl
                            | some cid =>
                              cases (slice_of_compileAPMABranches hbr_pre_len hbr_states).2 g cid hl with
                              | intro ch hch =>
                                exact False.elim (hg.2 (List.mem_map.mpr (Exists.intro (g, ch)
                                  (And.intro (mem_of_assocLookup_eq_some hch.1) rfl))))
                      exact ReachesState.step_bot hhead hmiss' (by rw [hbot_tr]; rfl)
                        ((hs_sub.2.2.2.2 t hwt hpb).mpr hsub)

/-- Helper (`Lem. 3.4(d)` & `Lem. 3.10` witness): every pattern `pr` unifying with `pref` reaches
some final leaf `(s_fin, subPref, pats)` inside the subtree with `pr in pats`. -/
theorem exists_leaf_for_pattern {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {prune : Bool} {M : APMA F I}
    (hroot : APMARootPrecond ar L) :
    forall (tree : APMATree F I) (base : Nat) (pref : PrefTerm F) (pr : IndexedPattern F Pos I),
      SliceMatchesTree M.states base tree ->
      ValidAPMANode ar L prune pref tree ->
      NodeProps ar L pref ->
      TreeNodupBranches tree ->
      Membership.mem (L.filter (fun p => prefUnifiesB p.1 pref)) pr ->
      Exists fun s_fin : Nat => Exists fun subPref : PrefTerm F =>
        Exists fun pats : List (IndexedPattern F Pos I) =>
          base <= s_fin /\ s_fin < base + (compileAPMATree base tree).length /\
          M.states[s_fin]? = some (.finalSt pats) /\
          ValidAPMANode ar L prune subPref (.final pats) /\
          NodeProps ar L subPref /\
          SliceMatchesTree M.states s_fin (.final pats) /\
          Membership.mem pats pr /\
          (forall t : Term F W, PrefSat subPref t -> PrefSat pref t) := by
  refine APMATree.ind (P := fun tr =>
    forall (base : Nat) (pref : PrefTerm F) (pr : IndexedPattern F Pos I),
      SliceMatchesTree M.states base tr ->
      ValidAPMANode ar L prune pref tr ->
      NodeProps ar L pref ->
      TreeNodupBranches tr ->
      Membership.mem (L.filter (fun p => prefUnifiesB p.1 pref)) pr ->
      Exists fun s_fin : Nat => Exists fun subPref : PrefTerm F =>
        Exists fun pats : List (IndexedPattern F Pos I) =>
          base <= s_fin /\ s_fin < base + (compileAPMATree base tr).length /\
          M.states[s_fin]? = some (.finalSt pats) /\
          ValidAPMANode ar L prune subPref (.final pats) /\
          NodeProps ar L subPref /\
          SliceMatchesTree M.states s_fin (.final pats) /\
          Membership.mem pats pr /\
          (forall t : Term F W, PrefSat subPref t -> PrefSat pref t)) ?_ ?_
  . intro pats base pref pr hslice hvalid hprops _ hmem
    cases hvalid with | final_leaf _ hwork =>
      have hget := getElem?_of_sliceMatchesTree hslice (k := 0) (by simp [compileAPMATree])
      rw [Nat.add_zero] at hget
      exact Exists.intro base (Exists.intro pref (Exists.intro _ (And.intro (Nat.le_refl _)
        (And.intro (by simp [compileAPMATree])
          (And.intro hget (And.intro (ValidAPMANode.final_leaf pref hwork)
            (And.intro hprops (And.intro hslice (And.intro hmem (fun _ h => h))))))))))
  . intro pos fBranches botBranch ihF ihBot base pref pr hslice hvalid hprops hnd hmem
    cases hvalid with | match_node _ _ _ _ _ _ hvar hfs hf_valid hbot_isSome hbot_some _ =>
      cases hnd with | matchNode _ _ _ hnd_fst hnd_f hnd_bot =>
        cases hslice with | intro pre rest => cases rest with | intro post hpair =>
          have hpre := hpair.1
          have hstates := hpair.2
          have hbr_end := spec_compileAPMABranches fBranches (base + 1)
          have hlen_self := length_compileAPMATree_match base pos fBranches botBranch
          have h_end_eq : (compileAPMABranches (base + 1) fBranches).2.2 =
              base + 1 + (compileAPMABranches (base + 1) fBranches).2.1.length := by
            rw [hbr_end.1, hbr_end.2]
          have htotal_eq : base + (compileAPMATree base (.matchNode pos fBranches botBranch)).length =
              (compileAPMABranches (base + 1) fBranches).2.2 +
                optCompiledLen (compileAPMABranches (base + 1) fBranches).2.2 botBranch := by
            rw [hlen_self, h_end_eq]; simp only [Nat.add_assoc]
          have hfilt := List.mem_filter.mp hmem
          cases hvp : hasVarPrefixB pr.1 pos with
          | true =>
            have hany : (L.filter (fun p => prefUnifiesB p.1 pref)).any
                (fun p => hasVarPrefixB p.1 pos) = true :=
              List.any_eq_true.mpr (Exists.intro pr (And.intro hmem hvp))
            have hsome := hbot_isSome hany
            cases hbot_tr : botBranch with
            | none => rw [hbot_tr] at hsome; cases hsome
            | some bt =>
              let botId := (compileAPMABranches (base + 1) fBranches).2.2
              let prefBot := prefReplace pref pos (.bot pos (fBranches.map Prod.fst))
              have hst_bt : M.states = pre ++ compileAPMATree base
                  (.matchNode pos fBranches (some bt)) ++ post := by
                rw [<- hbot_tr]; exact hstates
              have hbt_sl := sliceMatchesTree_bot_of_match hpre hst_bt
              have hbt_props : NodeProps ar L prefBot := by
                simpa [prefBot, hfs] using nodeProps_step_bot hprops hvar hany
              have hmem_b : Membership.mem (L.filter (fun p => prefUnifiesB p.1 prefBot)) pr :=
                List.mem_filter.mpr (And.intro hfilt.1
                  (prefUnifiesB_replace_bot_of_varPrefix hvar hfilt.2 hvp))
              have hih := ihBot bt hbot_tr botId prefBot pr hbt_sl (hbot_some hany bt hbot_tr)
                hbt_props (hnd_bot bt hbot_tr) hmem_b
              cases hih with | intro sf r1 => cases r1 with | intro sp r2 => cases r2 with | intro pats hsf =>
                have hbase_le : base <= botId := by
                  dsimp only [botId]; rw [h_end_eq]
                  exact Nat.le_trans (Nat.le_succ base) (Nat.le_add_right _ _)
                refine Exists.intro sf (Exists.intro sp (Exists.intro pats (And.intro
                  (Nat.le_trans hbase_le hsf.1)
                  (And.intro (by rw [<- hbot_tr, htotal_eq, hbot_tr]; exact hsf.2.1)
                    (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.1 (And.intro hsf.2.2.2.2.1
                      (And.intro hsf.2.2.2.2.2.1 (And.intro hsf.2.2.2.2.2.2.1
                        (fun t ht => prefSat_replace_mono hvar (hsf.2.2.2.2.2.2.2 t ht)))))))))))
          | false =>
            have hhd_ex := termHeadFun?_of_unifies_no_varPrefix hvar hfilt.2 hvp
            cases hhd_ex with | intro f hf =>
              have hf_mem : Membership.mem (fBranches.map Prod.fst) f := by
                rw [hfs, mem_dedupList, List.mem_filterMap]
                exact Exists.intro pr (And.intro hmem hf)
              rw [List.mem_map] at hf_mem
              cases hf_mem with | intro pair hpair_f =>
                cases pair with | mk f0 ch0 =>
                  have hfeq : f0 = f := hpair_f.2
                  subst hfeq
                  let hbr_pre := pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
                    (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)]
                  let hbr_post := optCompiledStates (compileAPMABranches (base + 1) fBranches).2.2 botBranch ++ post
                  have hbr_states : M.states =
                      hbr_pre ++ (compileAPMABranches (base + 1) fBranches).2.1 ++ hbr_post := by
                    rw [hstates, compileAPMATree_match_eq]; simp only [hbr_pre, hbr_post, List.append_assoc]
                  have hlu := assocLookup_eq_some_of_nodup hnd_fst hpair_f.1
                  have hsl := (slice_of_compileAPMABranches (pre := hbr_pre) (post := hbr_post)
                    (nid := base + 1) (fBranches := fBranches) (by simp [hbr_pre, List.length_append, hpre])
                    hbr_states).1 f0 ch0 hlu
                  cases hsl with | intro cid hcid =>
                    have hbd_e := (compileAPMABranches_edges_spec fBranches (base + 1)).1 f0 cid
                      (mem_of_assocLookup_eq_some hcid.1)
                    have hfs_mem : Membership.mem (dedupList ((L.filter (fun p =>
                        prefUnifiesB p.1 pref)).filterMap (fun p => termHeadFun? p.1 pos))) f0 := by
                      rw [<- hfs]; exact List.mem_map.mpr (Exists.intro (f0, ch0) (And.intro hpair_f.1 rfl))
                    let prefF := prefReplace pref pos (.app f0 (prefVars pos (ar f0)))
                    have hmem_f : Membership.mem (L.filter (fun p => prefUnifiesB p.1 prefF)) pr :=
                      List.mem_filter.mpr (And.intro hfilt.1
                        (prefUnifiesB_replace_app_of_head (hroot.2 pr hfilt.1).2.2 hvar hfilt.2 hf))
                    have hih := ihF f0 ch0 hpair_f.1 cid prefF pr hcid.2 (hf_valid f0 ch0 hpair_f.1)
                      (nodeProps_step_app hroot hprops hvar hfs_mem) (hnd_f f0 ch0 hpair_f.1) hmem_f
                    cases hih with | intro sf r1 => cases r1 with | intro sp r2 =>
                      cases r2 with | intro pats hsf =>
                        have hle_cid : base <= cid := Nat.le_trans (Nat.le_of_lt (nat_lt_succ base)) hbd_e.1
                        have hlt_tot : cid + (compileAPMATree cid ch0).length <=
                            base + (compileAPMATree base (.matchNode pos fBranches botBranch)).length := by
                          have hsl_ch := (compileAPMABranches_child_bounds fBranches (base + 1) f0 ch0 cid
                            hlu hcid.1).2
                          rw [htotal_eq, h_end_eq]
                          exact Nat.le_trans hsl_ch (Nat.le_add_right _ _)
                        refine Exists.intro sf (Exists.intro sp (Exists.intro pats (And.intro
                          (Nat.le_trans hle_cid hsf.1) (And.intro (Nat.lt_of_lt_of_le hsf.2.1 hlt_tot)
                            (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.1 (And.intro hsf.2.2.2.2.1
                              (And.intro hsf.2.2.2.2.2.1 (And.intro hsf.2.2.2.2.2.2.1
                                (fun t ht => prefSat_replace_mono hvar (hsf.2.2.2.2.2.2.2 t ht)))))))))))

/-- Evaluation dichotomy (`Lem. 3.6` / `Lem. 3.7` core): every well-arity `t` satisfying `pref` either
reaches a final state matching `evalAPMATree tree t`, or fails cleanly with zero matching patterns in `L`. -/
theorem evalAPMATree_reaches_or_fails {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {prune : Bool} {M : APMA F I}
    (hroot : APMARootPrecond ar L) :
    forall (tree : APMATree F I) (base : Nat) (pref : PrefTerm F) (t : Term F W),
      SliceMatchesTree M.states base tree ->
      ValidAPMANode ar L prune pref tree ->
      NodeProps ar L pref ->
      TreeNodupBranches tree ->
      t.WellArity ar -> PrefSat pref t ->
      (Exists fun s_fin : Nat => Exists fun subPref : PrefTerm F =>
          Exists fun pats : List (IndexedPattern F Pos I) =>
            base <= s_fin /\ s_fin < base + (compileAPMATree base tree).length /\
            M.states[s_fin]? = some (.finalSt pats) /\
            ValidAPMANode ar L prune subPref (.final pats) /\
            NodeProps ar L subPref /\
            ReachesState M t base s_fin /\
            PrefSat subPref t /\
            evalAPMATree tree t = pats) \/
        (evalAPMATree tree t = [] /\
         (forall s_fin pats, M.states[s_fin]? = some (.finalSt pats) -> Not (ReachesState M t base s_fin)) /\
         forall pr, Membership.mem L pr -> Not (TermMatches pr.1 t)) := by
  refine APMATree.ind (P := fun tr =>
    forall (base : Nat) (pref : PrefTerm F) (t : Term F W),
      SliceMatchesTree M.states base tr ->
      ValidAPMANode ar L prune pref tr ->
      NodeProps ar L pref ->
      TreeNodupBranches tr ->
      t.WellArity ar -> PrefSat pref t ->
      (Exists fun s_fin : Nat => Exists fun subPref : PrefTerm F =>
          Exists fun pats : List (IndexedPattern F Pos I) =>
            base <= s_fin /\ s_fin < base + (compileAPMATree base tr).length /\
            M.states[s_fin]? = some (.finalSt pats) /\
            ValidAPMANode ar L prune subPref (.final pats) /\
            NodeProps ar L subPref /\
            ReachesState M t base s_fin /\
            PrefSat subPref t /\
            evalAPMATree tr t = pats) \/
        (evalAPMATree tr t = [] /\
         (forall s_fin pats, M.states[s_fin]? = some (.finalSt pats) -> Not (ReachesState M t base s_fin)) /\
         forall pr, Membership.mem L pr -> Not (TermMatches pr.1 t))) ?_ ?_
  . intro pats base pref t hslice hvalid hprops _ _ hsat
    cases hvalid with | final_leaf _ hwork =>
      have hget := getElem?_of_sliceMatchesTree hslice (k := 0) (by simp [compileAPMATree])
      rw [Nat.add_zero] at hget
      exact Or.inl (Exists.intro base (Exists.intro pref (Exists.intro _ (And.intro (Nat.le_refl _)
        (And.intro (by simp [compileAPMATree])
          (And.intro hget (And.intro (ValidAPMANode.final_leaf pref hwork) (And.intro hprops
            (And.intro (ReachesState.refl base) (And.intro hsat (evalAPMATree_final _ t)))))))))))
  . intro pos fBranches botBranch ihF ihBot base pref t hslice hvalid hprops hnd hwt hsat
    cases hvalid with | match_node _ _ _ _ _ _ hvar hfs hf_valid hbot_isSome hbot_some hbot_none =>
      cases hnd with | matchNode _ _ _ hnd_fst hnd_f hnd_bot =>
        cases hslice with | intro pre rest => cases rest with | intro post hpair =>
          have hpre := hpair.1
          have hstates := hpair.2
          have hbr_end := spec_compileAPMABranches fBranches (base + 1)
          have hlen_self := length_compileAPMATree_match base pos fBranches botBranch
          have h_end_eq : (compileAPMABranches (base + 1) fBranches).2.2 =
              base + 1 + (compileAPMABranches (base + 1) fBranches).2.1.length := by
            rw [hbr_end.1, hbr_end.2]
          have htotal_eq : base + (compileAPMATree base (.matchNode pos fBranches botBranch)).length =
              (compileAPMABranches (base + 1) fBranches).2.2 +
                optCompiledLen (compileAPMABranches (base + 1) fBranches).2.2 botBranch := by
            rw [hlen_self, h_end_eq]; simp only [Nat.add_assoc]
          have hhead : M.states[base]? = some (.matchSt pos (compileAPMABranches (base + 1) fBranches).1
              (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)) := by
            have hget := getElem?_of_sliceMatchesTree
              (Exists.intro pre (Exists.intro post (And.intro hpre hstates))) (k := 0) (by
                rw [hlen_self, Nat.add_comm 1]
                exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _))
            rw [Nat.add_zero, compileAPMATree_match_head] at hget; exact hget
          let hbr_pre := pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
            (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)]
          let hbr_post := optCompiledStates (compileAPMABranches (base + 1) fBranches).2.2 botBranch ++ post
          have hbr_states : M.states = hbr_pre ++ (compileAPMABranches (base + 1) fBranches).2.1 ++ hbr_post := by
            rw [hstates, compileAPMATree_match_eq]; simp only [hbr_pre, hbr_post, List.append_assoc]
          have run_bot : (termHeadFun? t pos = none \/
              Exists fun g => termHeadFun? t pos = some g /\
                assocLookup (compileAPMABranches (base + 1) fBranches).1 g = none) ->
              ((botBranch = none /\ evalAPMATree (.matchNode pos fBranches botBranch) t = []) \/
               Exists fun bt => botBranch = some bt /\
                 evalAPMATree (.matchNode pos fBranches botBranch) t = evalAPMATree bt t) ->
              (Exists fun s_fin : Nat => Exists fun subPref : PrefTerm F =>
                  Exists fun pats : List (IndexedPattern F Pos I) =>
                    base <= s_fin /\
                    s_fin < base + (compileAPMATree base (.matchNode pos fBranches botBranch)).length /\
                    M.states[s_fin]? = some (.finalSt pats) /\
                    ValidAPMANode ar L prune subPref (.final pats) /\
                    NodeProps ar L subPref /\
                    ReachesState M t base s_fin /\
                    PrefSat subPref t /\
                    evalAPMATree (.matchNode pos fBranches botBranch) t = pats) \/
                (evalAPMATree (.matchNode pos fBranches botBranch) t = [] /\
                 (forall s_fin pats, M.states[s_fin]? = some (.finalSt pats) -> Not (ReachesState M t base s_fin)) /\
                 forall pr, Membership.mem L pr -> Not (TermMatches pr.1 t)) := by
            intro hmiss hev_case
            cases hev_case with
            | inl hnone_case =>
              have hbot_tr := hnone_case.1
              have hev := hnone_case.2
              have hno_any : (L.filter (fun p => prefUnifiesB p.1 pref)).any
                  (fun p => hasVarPrefixB p.1 pos) = false := by
                cases hb_any : (L.filter (fun p => prefUnifiesB p.1 pref)).any
                    (fun p => hasVarPrefixB p.1 pos) with
                | false => rfl
                | true =>
                  have hs_is := hbot_isSome hb_any
                  rw [hbot_tr] at hs_is; cases hs_is
              refine Or.inr (And.intro hev (And.intro (fun s_fin pats hsf hr => ?_)
                (fun pr hmem hm => ?_)))
              . cases hr with
                | refl _ => rw [hhead] at hsf; cases hsf
                | @step_app _ mid _ _ _ _ f' hs_st hhd hlu _ =>
                  rw [hhead] at hs_st; cases hs_st
                  cases hmiss with
                  | inl hn => rw [hhd] at hn; cases hn
                  | inr hex =>
                    cases hex with | intro g hg => rw [hhd] at hg; cases hg.1; rw [hg.2] at hlu; cases hlu
                | step_bot hs_st _ hb _ =>
                  rw [hhead] at hs_st; cases hs_st
                  rw [hbot_tr] at hb; simp [optBotTarget] at hb
              . by_cases hu : prefUnifiesB pr.1 pref = true
                . have hmem_f : Membership.mem (L.filter (fun p => prefUnifiesB p.1 pref)) pr :=
                    List.mem_filter.mpr (And.intro hmem hu)
                  have hnv : hasVarPrefixB pr.1 pos = false := by
                    cases hvp : hasVarPrefixB pr.1 pos with
                    | false => rfl
                    | true =>
                      have htr : (L.filter (fun p => prefUnifiesB p.1 pref)).any
                          (fun p => hasVarPrefixB p.1 pos) = true :=
                        List.any_eq_true.mpr (Exists.intro pr (And.intro hmem_f hvp))
                      rw [htr] at hno_any; cases hno_any
                  cases termHeadFun?_of_unifies_no_varPrefix hvar hu hnv with | intro f_pr hfpr =>
                    have hhead_t := (prop3_1_altmatching (isPosAnnotated_isLinear (hroot.2 pr hmem).2.1)
                      (hroot.2 pr hmem).2.2 hwt).mp hm pos f_pr hfpr
                    cases hmiss with
                    | inl hn => rw [hhead_t] at hn; cases hn
                    | inr hex =>
                      cases hex with | intro g hg =>
                        rw [hhead_t] at hg; cases hg.1
                        have hf_mem : Membership.mem (fBranches.map Prod.fst) f_pr := by
                          rw [hfs, mem_dedupList, List.mem_filterMap]
                          exact Exists.intro pr (And.intro hmem_f hfpr)
                        rw [List.mem_map] at hf_mem
                        cases hf_mem with | intro pair hpair_f =>
                          cases pair with | mk f0 ch0 =>
                            have hfeq : f0 = f_pr := hpair_f.2
                            subst hfeq
                            have hlu_f := assocLookup_eq_some_of_nodup hnd_fst hpair_f.1
                            have hsl_f := (slice_of_compileAPMABranches (pre := hbr_pre) (post := hbr_post)
                              (nid := base + 1) (fBranches := fBranches)
                              (by simp [hbr_pre, List.length_append, hpre]) hbr_states).1 f0 ch0 hlu_f
                            cases hsl_f with | intro cid hcid =>
                              rw [hcid.1] at hg; cases hg.2
                . exact hu (prefUnifiesB_complete pr.1 pref t hm hsat)
            | inr hsome_case =>
              cases hsome_case with | intro bt hbt_pair =>
              have hbot_tr := hbt_pair.1
              have hev := hbt_pair.2
              have hany : (L.filter (fun p => prefUnifiesB p.1 pref)).any
                  (fun p => hasVarPrefixB p.1 pos) = true := by
                cases hb_any : (L.filter (fun p => prefUnifiesB p.1 pref)).any
                    (fun p => hasVarPrefixB p.1 pos) with
                | true => rfl
                | false =>
                  have hno := hbot_none hb_any
                  rw [hno] at hbot_tr; cases hbot_tr
              have hmiss_bot : termHeadFun? t pos = none \/ Exists fun g =>
                  termHeadFun? t pos = some g /\ Not (Membership.mem (fBranches.map Prod.fst) g) := by
                cases hmiss with
                | inl hn => exact Or.inl hn
                | inr hex =>
                  cases hex with | intro g hg =>
                    refine Or.inr (Exists.intro g (And.intro hg.1 (fun hm => ?_)))
                    rw [List.mem_map] at hm
                    cases hm with | intro pair hpair_g =>
                      cases pair with | mk g0 ch0 =>
                        have hgeq : g0 = g := hpair_g.2
                        subst hgeq
                        have hlu_g := assocLookup_eq_some_of_nodup hnd_fst hpair_g.1
                        have hsl_g := (slice_of_compileAPMABranches (pre := hbr_pre) (post := hbr_post)
                          (nid := base + 1) (fBranches := fBranches)
                          (by simp [hbr_pre, List.length_append, hpre]) hbr_states).1 g0 ch0 hlu_g
                        cases hsl_g with | intro cid hcid =>
                          rw [hcid.1] at hg; cases hg.2
              let botId := (compileAPMABranches (base + 1) fBranches).2.2
              let prefBot := prefReplace pref pos (.bot pos (fBranches.map Prod.fst))
              have hst_bt : M.states = pre ++ compileAPMATree base
                  (.matchNode pos fBranches (some bt)) ++ post := by
                rw [<- hbot_tr]; exact hstates
              have hbt_sl := sliceMatchesTree_bot_of_match hpre hst_bt
              have hbt_props : NodeProps ar L prefBot := by
                simpa [prefBot, hfs] using nodeProps_step_bot hprops hvar hany
              have hsat_bot := (prefSat_replace_bot_iff hsat hvar).mpr hmiss_bot
              have hih := ihBot bt hbot_tr botId prefBot t hbt_sl (hbot_some hany bt hbot_tr)
                hbt_props (hnd_bot bt hbot_tr) hwt hsat_bot
              cases hih with
              | inl hok =>
                cases hok with | intro sf r1 => cases r1 with | intro sp r2 =>
                  cases r2 with | intro pats hsf =>
                    have hbase_le : base <= botId := by
                      dsimp only [botId]; rw [h_end_eq]
                      exact Nat.le_trans (Nat.le_succ base) (Nat.le_add_right _ _)
                    refine Or.inl (Exists.intro sf (Exists.intro sp (Exists.intro pats (And.intro
                      (Nat.le_trans hbase_le hsf.1)
                      (And.intro (by rw [htotal_eq, hbot_tr]; exact hsf.2.1)
                        (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.1 (And.intro hsf.2.2.2.2.1
                          (And.intro (ReachesState.step_bot hhead hmiss (by rw [hbot_tr]; rfl)
                            hsf.2.2.2.2.2.1) (And.intro hsf.2.2.2.2.2.2.1
                              (by rw [hev]; exact hsf.2.2.2.2.2.2.2)))))))))))
              | inr hfail =>
                refine Or.inr (And.intro (by rw [hev]; exact hfail.1)
                  (And.intro (fun s_fin pats hsf hr => ?_) hfail.2.2))
                cases hr with
                | refl _ => rw [hhead] at hsf; cases hsf
                | @step_app _ mid _ _ _ _ f' hs_st hhd' hlu' _ =>
                  rw [hhead] at hs_st; cases hs_st
                  cases hmiss with
                  | inl hn => rw [hhd'] at hn; cases hn
                  | inr hex =>
                    cases hex with | intro g hg =>
                      rw [hhd'] at hg; cases hg.1; rw [hg.2] at hlu'; cases hlu'
                | step_bot hs_st _ hb hrest =>
                  rw [hhead] at hs_st; cases hs_st
                  rw [hbot_tr] at hb; simp [optBotTarget] at hb; subst hb
                  exact hfail.2.1 s_fin pats hsf hrest
          cases hhd : termHeadFun? t pos with
          | none =>
            have hev_m := evalAPMATree_match_head_none pos fBranches botBranch t hhd
            have hbc : (botBranch = none /\ evalAPMATree (.matchNode pos fBranches botBranch) t = []) \/
                Exists fun bt => botBranch = some bt /\
                  evalAPMATree (.matchNode pos fBranches botBranch) t = evalAPMATree bt t := by
              cases hbt : botBranch with
              | none => rw [hbt] at hev_m; exact Or.inl (And.intro rfl hev_m)
              | some bt => rw [hbt] at hev_m; exact Or.inr (Exists.intro bt (And.intro rfl hev_m))
            exact run_bot (Or.inl hhd) hbc
          | some f =>
            cases hl : assocLookup fBranches f with
            | none =>
              have hl2 : assocLookup (compileAPMABranches (base + 1) fBranches).1 f = none := by
                cases hl_c : assocLookup (compileAPMABranches (base + 1) fBranches).1 f with
                | none => rfl
                | some cid =>
                  cases (slice_of_compileAPMABranches (pre := hbr_pre) (post := hbr_post)
                      (nid := base + 1) (fBranches := fBranches) (by simp [hbr_pre, List.length_append, hpre])
                      hbr_states).2 f cid hl_c with | intro ch' hch' =>
                    rw [hl] at hch'; cases hch'.1
              have hev_m := evalAPMATree_match_edge_none (botBranch := botBranch) hhd hl
              have hbc : (botBranch = none /\ evalAPMATree (.matchNode pos fBranches botBranch) t = []) \/
                  Exists fun bt => botBranch = some bt /\
                    evalAPMATree (.matchNode pos fBranches botBranch) t = evalAPMATree bt t := by
                cases hbt : botBranch with
                | none => rw [hbt] at hev_m; exact Or.inl (And.intro rfl hev_m)
                | some bt => rw [hbt] at hev_m; exact Or.inr (Exists.intro bt (And.intro rfl hev_m))
              exact run_bot (Or.inr (Exists.intro f (And.intro hhd hl2))) hbc
            | some child =>
              have hmem := mem_of_assocLookup_eq_some hl
              have hlu := assocLookup_eq_some_of_nodup hnd_fst hmem
              have hsl := (slice_of_compileAPMABranches (pre := hbr_pre) (post := hbr_post)
                (nid := base + 1) (fBranches := fBranches) (by simp [hbr_pre, List.length_append, hpre])
                hbr_states).1 f child hlu
              cases hsl with | intro cid hcid =>
                have hfs_mem : Membership.mem (dedupList ((L.filter (fun p =>
                    prefUnifiesB p.1 pref)).filterMap (fun p => termHeadFun? p.1 pos))) f := by
                  rw [<- hfs]; exact List.mem_map.mpr (Exists.intro (f, child) (And.intro hmem rfl))
                let prefF := prefReplace pref pos (.app f (prefVars pos (ar f)))
                have hsat_f := (prefSat_replace_app_iff hwt hsat hvar).mpr hhd
                have hih := ihF f child hmem cid prefF t hcid.2 (hf_valid f child hmem)
                  (nodeProps_step_app hroot hprops hvar hfs_mem) (hnd_f f child hmem) hwt hsat_f
                cases hih with
                | inl hok =>
                  cases hok with | intro sf r1 => cases r1 with | intro sp r2 =>
                    cases r2 with | intro pats hsf =>
                      have hcb := compileAPMABranches_child_bounds fBranches (base + 1) f child cid hl hcid.1
                      refine Or.inl (Exists.intro sf (Exists.intro sp (Exists.intro pats (And.intro
                        (Nat.le_trans (Nat.le_trans (Nat.le_succ base) hcb.1) hsf.1)
                        (And.intro (by
                          rw [htotal_eq, h_end_eq]
                          exact Nat.lt_of_lt_of_le hsf.2.1 (Nat.le_trans hcb.2 (Nat.le_add_right _ _)))
                          (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.1 (And.intro hsf.2.2.2.2.1
                            (And.intro (ReachesState.step_app hhead hhd hcid.1 hsf.2.2.2.2.2.1)
                              (And.intro hsf.2.2.2.2.2.2.1
                                (by rw [evalAPMATree_match_edge_some hhd hl]; exact hsf.2.2.2.2.2.2.2)))))))))))
                | inr hfail =>
                  refine Or.inr (And.intro (by rw [evalAPMATree_match_edge_some hhd hl]; exact hfail.1)
                    (And.intro (fun s_fin pats hsf hr => ?_) hfail.2.2))
                  cases hr with
                  | refl _ => rw [hhead] at hsf; cases hsf
                  | @step_app _ mid _ _ _ _ f' hs_st hhd' hlu' hrest =>
                    rw [hhead] at hs_st; cases hs_st
                    rw [hhd] at hhd'; cases hhd'
                    rw [hcid.1] at hlu'; cases hlu'
                    exact hfail.2.1 s_fin pats hsf hrest
                  | step_bot hs_st hmiss' _ _ =>
                    rw [hhead] at hs_st; cases hs_st
                    cases hmiss' with
                    | inl hn => rw [hhd] at hn; cases hn
                    | inr hex =>
                      cases hex with | intro g hg => rw [hhd] at hg; cases hg.1; rw [hcid.1] at hg; cases hg.2

/-! ## Section 2: APMA Correctness Theorems (`Lem. 3.4` - `Thm. 3.8`) -/

/-- Index bound from `xs[i]? = some a`. -/
theorem lt_length_of_getElem?_eq_some {alpha : Type} {xs : List alpha} {i : Nat} {a : alpha}
    (h : xs[i]? = some a) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge => rw [List.getElem?_eq_none hge] at h; cases h

/-- If `M` transitions from `s` to `tgt` on `t`, then `matchAPMAFrom` agrees at `s` and `tgt`. -/
theorem matchAPMAFrom_eq_of_reachesState {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) {t : Term F W} {s tgt : Nat}
    (hr : ReachesState M t s tgt) :
    matchAPMAFrom M hord t s = matchAPMAFrom M hord t tgt := by
  induction hr with
  | refl _ => rfl
  | step_app hs hhd hf _ ih =>
    rw [matchAPMAFrom_match_edge_some hord t hs hhd hf]; exact ih
  | step_bot hs hmiss hb _ ih =>
    subst hb
    cases hmiss with
    | inl hn => rw [matchAPMAFrom_match_head_none hord t hs hn]; exact ih
    | inr hex =>
      cases hex with | intro f hf =>
        rw [matchAPMAFrom_match_edge_none hord t hs hf.1 hf.2]; exact ih

/-- If `apmaWork L' pref prune = []`, no pattern in `L'` has a function symbol at any fringe position. -/
theorem no_fun_unobs_of_apmaWork_nil {F I : Type}
    {L' : List (IndexedPattern F Pos I)} {pref : PrefTerm F} {prune : Bool}
    (hwork : apmaWork L' pref prune = [])
    {pr : IndexedPattern F Pos I} (hmem : Membership.mem L' pr)
    {p : Pos} (hp : Membership.mem (prefFringe pref) p) :
    termHeadFun? pr.1 p = none := by
  cases prune with
  | false =>
    simp only [apmaWork, Bool.false_eq_true, ite_false] at hwork
    rw [hwork] at hp; cases hp
  | true =>
    simp only [apmaWork, ite_true] at hwork
    cases hhd : termHeadFun? pr.1 p with
    | none => rfl
    | some f =>
      have hany : L'.any (fun q => (termHeadFun? q.1 p).isSome) = true :=
        List.any_eq_true.mpr (Exists.intro pr (And.intro hmem (by rw [hhd]; rfl)))
      have hpin : Membership.mem ((prefFringe pref).filter (fun q =>
          L'.any (fun r => (termHeadFun? r.1 q).isSome))) p :=
        List.mem_filter.mpr (And.intro hp hany)
      rw [hwork] at hpin; cases hpin

/-- A `SliceMatchesTree` starting at a `.finalSt pats` state must be a `.final pats` leaf. -/
theorem sliceMatchesTree_eq_final_of_finalSt {F I : Type} {states : List (APMAState F I)}
    {s : Nat} {subTree : APMATree F I} {pats : List (IndexedPattern F Pos I)}
    (hsl : SliceMatchesTree states s subTree)
    (hs : states[s]? = some (.finalSt pats)) :
    subTree = .final pats := by
  cases subTree with
  | final ps =>
    have hget := getElem?_of_sliceMatchesTree hsl (k := 0) (by simp [compileAPMATree])
    rw [Nat.add_zero] at hget
    simp only [compileAPMATree, List.getElem_cons_zero] at hget
    rw [hs] at hget; cases hget; rfl
  | matchNode pos fb bb =>
    have hlen := length_compileAPMATree_match s pos fb bb
    have hget := getElem?_of_sliceMatchesTree hsl (k := 0) (by
      rw [hlen, Nat.add_comm 1]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _))
    rw [Nat.add_zero, compileAPMATree_match_head] at hget
    rw [hs] at hget; cases hget

/-- A `SliceMatchesTree` starting at a `.matchSt` state must be a `.matchNode` with matching compiled edges. -/
theorem sliceMatchesTree_eq_matchNode_of_matchSt {F I : Type} {states : List (APMAState F I)}
    {s : Nat} {subTree : APMATree F I} {pos : Pos} {edges : List (Prod F Nat)}
    {botOpt : Option Nat}
    (hsl : SliceMatchesTree states s subTree)
    (hs : states[s]? = some (.matchSt pos edges botOpt)) :
    Exists fun fBranches => Exists fun botBranch =>
      subTree = .matchNode pos fBranches botBranch /\
      edges = (compileAPMABranches (s + 1) fBranches).1 /\
      botOpt = optBotTarget (compileAPMABranches (s + 1) fBranches).2.2 botBranch := by
  cases subTree with
  | final ps =>
    have hget := getElem?_of_sliceMatchesTree hsl (k := 0) (by simp [compileAPMATree])
    rw [Nat.add_zero] at hget
    simp only [compileAPMATree, List.getElem_cons_zero] at hget
    rw [hs] at hget; cases hget
  | matchNode pos' fb bb =>
    have hlen := length_compileAPMATree_match s pos' fb bb
    have hget := getElem?_of_sliceMatchesTree hsl (k := 0) (by
      rw [hlen, Nat.add_comm 1]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _))
    rw [Nat.add_zero, compileAPMATree_match_head] at hget
    rw [hs] at hget; cases hget
    exact Exists.intro fb (Exists.intro bb (And.intro rfl (And.intro rfl rfl)))

/-- Helper: every state `s < M.states.length` in `constructAPMA` admits a `ValidAPMANode` / `NodeProps`
prefix with `ReachesState M t 0 s <-> PrefSat subPref t`. -/
theorem constructAPMA_state_spec {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) {s : Nat}
    (hs : s < (constructAPMA ar L select prune).states.length) :
    let M := constructAPMA ar L select prune
    Exists fun subPref : PrefTerm F => Exists fun subTree : APMATree F I =>
      ValidAPMANode ar L prune subPref subTree /\
      NodeProps ar L subPref /\
      SliceMatchesTree M.states s subTree /\
      (forall t : Term F W, t.WellArity ar -> (ReachesState M t 0 s <-> PrefSat subPref t)) := by
  let tree := constructAPMATree ar L select prune
  let M := compileAPMA tree
  have hord := compileAPMA_forwardOrdered tree
  have hvalid := constructAPMATree_valid select prune hroot
  have hspec := slice_state_spec (W := W) (M := M) hroot hord tree 0 (.var [])
    (sliceMatchesTree_root tree) hvalid (nodeProps_root hroot) (validAPMANode_nodupBranches hvalid)
    s (Nat.zero_le s) (by simpa [M, constructAPMA, compileAPMA, tree, Nat.zero_add] using hs)
  cases hspec with | intro subPref r1 =>
    cases r1 with | intro subTree h =>
      exact Exists.intro subPref (Exists.intro subTree (And.intro h.1 (And.intro h.2.1
        (And.intro h.2.2.1 (fun t hwt => h.2.2.2.2 t hwt (PrefSat.var [] t))))))

/-- Helper: at any final leaf `ValidAPMANode ar L prune subPref (.final pats)`, every `pr in pats`
matches every well-arity term `t` satisfying `PrefSat subPref t`. -/
theorem final_leaf_matches_of_prefSat {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {prune : Bool} {subPref : PrefTerm F}
    {pats : List (IndexedPattern F Pos I)}
    (hroot : APMARootPrecond ar L)
    (hvalid : ValidAPMANode ar L prune subPref (.final pats))
    (hprops : NodeProps ar L subPref)
    {pr : IndexedPattern F Pos I} (hmem : Membership.mem pats pr)
    {t : Term F W} (hwt : t.WellArity ar) (hsat : PrefSat subPref t) :
    TermMatches pr.1 t := by
  cases hvalid with | final_leaf _ hwork =>
    have hfilt := List.mem_filter.mp hmem
    exact matches_of_prefSat_of_no_fun_unobs
      (isPosAnnotated_isLinear (hroot.2 pr hfilt.1).2.1)
      (hroot.2 pr hfilt.1).2.2 hprops.1 hwt hsat hfilt.2
      (fun p hp => no_fun_unobs_of_apmaWork_nil hwork hmem hp)
      (fun p q fs hbot => hprops.2.2.2 pr p q fs hmem hbot)

/-- Lemma 3.4 (`lem3_4_final_states`): characterization of final states in `constructAPMA`:
(a) every final state has non-empty label,
(b) under `prune = false`, every final state has ground prefix (`prefFringe = []`),
(c) for every `prune`, every `pr` in a final state's label matches every well-arity term satisfying
    its prefix (and in particular `prefFillDefault w0 subPref`),
(d) every pattern `pr in L` appears in the label of at least one final state. -/
theorem lem3_4_final_states {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) (w0 : W) :
    let M := constructAPMA ar L select prune
    (forall (s : Nat) (pats : List (IndexedPattern F Pos I)),
      M.states[s]? = some (APMAState.finalSt pats) -> Not (pats = [])) /\
    (prune = false -> forall (s : Nat) (pats : List (IndexedPattern F Pos I)),
      M.states[s]? = some (APMAState.finalSt pats) ->
      Exists fun subPref : PrefTerm F =>
        ValidAPMANode ar L prune subPref (.final pats) /\ prefFringe subPref = []) /\
    (forall (s : Nat) (pats : List (IndexedPattern F Pos I)),
      M.states[s]? = some (APMAState.finalSt pats) ->
      Exists fun subPref : PrefTerm F =>
        ValidAPMANode ar L prune subPref (.final pats) /\
        NodeProps ar L subPref /\
        (forall pr, Membership.mem pats pr ->
          forall t : Term F W, t.WellArity ar -> PrefSat subPref t -> TermMatches pr.1 t) /\
        (forall pr, Membership.mem pats pr ->
          TermMatches pr.1 (prefFillDefault w0 subPref))) /\
    (forall pr, Membership.mem L pr ->
      Exists fun s : Nat => Exists fun pats : List (IndexedPattern F Pos I) =>
        M.states[s]? = some (APMAState.finalSt pats) /\ Membership.mem pats pr) := by
  dsimp only
  let tree := constructAPMATree ar L select prune
  let M := constructAPMA ar L select prune
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro s pats hs
    have hspec := constructAPMA_state_spec (W := W) select prune hroot
      (lt_length_of_getElem?_eq_some hs)
    cases hspec with | intro subPref r1 => cases r1 with | intro subTree h =>
      have htr := sliceMatchesTree_eq_final_of_finalSt h.2.2.1 hs
      subst htr
      cases h.1 with | final_leaf _ _ => exact h.2.1.2.2.1
  . intro hpr s pats hs
    have hspec := constructAPMA_state_spec (W := W) select prune hroot
      (lt_length_of_getElem?_eq_some hs)
    cases hspec with | intro subPref r1 => cases r1 with | intro subTree h =>
      have htr := sliceMatchesTree_eq_final_of_finalSt h.2.2.1 hs
      subst htr
      cases h.1 with | final_leaf _ hwork =>
        refine Exists.intro subPref (And.intro (ValidAPMANode.final_leaf subPref hwork) ?_)
        rw [hpr] at hwork
        simpa [apmaWork] using hwork
  . intro s pats hs
    have hspec := constructAPMA_state_spec (W := W) select prune hroot
      (lt_length_of_getElem?_eq_some hs)
    cases hspec with | intro subPref r1 => cases r1 with | intro subTree h =>
      have htr := sliceMatchesTree_eq_final_of_finalSt h.2.2.1 hs
      subst htr
      have hdef := prefFillDefault_spec (ar := ar) w0 subPref h.2.1.1
      exact Exists.intro subPref (And.intro h.1 (And.intro h.2.1
        (And.intro (fun pr hmem t hwt hsat => final_leaf_matches_of_prefSat hroot h.1 h.2.1 hmem hwt hsat)
          (fun pr hmem => final_leaf_matches_of_prefSat hroot h.1 h.2.1 hmem hdef.1 hdef.2))))
  . intro pr hmem
    have hvalid := constructAPMATree_valid select prune hroot
    have hmem0 : Membership.mem (L.filter (fun p => prefUnifiesB p.1 (.var []))) pr := by
      refine List.mem_filter.mpr (And.intro hmem ?_)
      cases pr.1 <;> rfl
    have hleaf := exists_leaf_for_pattern (W := W) (M := M) hroot tree 0 (.var []) pr
      (sliceMatchesTree_root tree) hvalid (nodeProps_root hroot)
      (validAPMANode_nodupBranches hvalid) hmem0
    cases hleaf with | intro sf r1 => cases r1 with | intro sp r2 => cases r2 with | intro pats h =>
      exact Exists.intro sf (Exists.intro pats (And.intro h.2.2.1 h.2.2.2.2.2.2.1))

/-- Lemma 3.5 (`lem3_5_match_invariant`): along any reachable state `s` from `0` on a well-arity
term `t`, `matchAPMAFrom` is invariant and every pattern `pr in L` matching `t` unifies with `s`'s prefix. -/
theorem lem3_5_match_invariant {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) {t : Term F W} (hwt : t.WellArity ar) {s : Nat}
    (hr : ReachesState (constructAPMA ar L select prune) t 0 s) :
    let tree := constructAPMATree ar L select prune
    let M := constructAPMA ar L select prune
    let hord := compileAPMA_forwardOrdered tree
    matchAPMAFrom M hord t 0 = matchAPMAFrom M hord t s /\
    Exists fun subPref : PrefTerm F => Exists fun subTree : APMATree F I =>
      ValidAPMANode ar L prune subPref subTree /\
      NodeProps ar L subPref /\
      SliceMatchesTree M.states s subTree /\
      PrefSat subPref t /\
      forall pr, Membership.mem L pr -> TermMatches pr.1 t ->
        Membership.mem (L.filter (fun p => prefUnifiesB p.1 subPref)) pr := by
  dsimp only
  let tree := constructAPMATree ar L select prune
  let M := constructAPMA ar L select prune
  have hord := compileAPMA_forwardOrdered tree
  have hlt : s < M.states.length := by
    have hb := reachesState_bounds_of_slice (M := M) (sliceMatchesTree_root tree)
      (Nat.le_refl 0) (by rw [Nat.zero_add, length_compileAPMATree]; exact apmaTree_size_pos tree) hr
    simpa [M, constructAPMA, compileAPMA, tree, Nat.zero_add] using hb
  have hspec := constructAPMA_state_spec (W := W) select prune hroot hlt
  cases hspec with | intro subPref r1 => cases r1 with | intro subTree h =>
    have hsat : PrefSat subPref t := (h.2.2.2 t hwt).mp hr
    refine And.intro (matchAPMAFrom_eq_of_reachesState hord hr)
      (Exists.intro subPref (Exists.intro subTree (And.intro h.1 (And.intro h.2.1
        (And.intro h.2.2.1 (And.intro hsat (fun pr hmem hm =>
          List.mem_filter.mpr (And.intro hmem (prefUnifiesB_complete pr.1 subPref t hm hsat)))))))))

/-- Lemma 3.7 (`lem3_7_valid_matches`): if well-arity `t` reaches a final state `s_fin` with label `pats`,
then `pats` contains exactly the patterns in `L` matching `t`. -/
theorem lem3_7_valid_matches {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) {t : Term F W} (hwt : t.WellArity ar)
    {s_fin : Nat} {pats : List (IndexedPattern F Pos I)}
    (hsf : (constructAPMA ar L select prune).states[s_fin]? = some (.finalSt pats))
    (hr : ReachesState (constructAPMA ar L select prune) t 0 s_fin) :
    forall pr : IndexedPattern F Pos I,
      Membership.mem pats pr <-> Membership.mem L pr /\ TermMatches pr.1 t := by
  have hinv := lem3_5_match_invariant select prune hroot hwt hr
  cases hinv.2 with | intro subPref r1 => cases r1 with | intro subTree h =>
    have htr := sliceMatchesTree_eq_final_of_finalSt h.2.2.1 hsf
    subst htr
    have hvalid := h.1
    cases hvalid with | final_leaf _ hwork =>
      intro pr
      constructor
      . intro hmem
        have hfilt := List.mem_filter.mp hmem
        exact And.intro hfilt.1 (final_leaf_matches_of_prefSat hroot
          (ValidAPMANode.final_leaf subPref hwork) h.2.1 hmem hwt h.2.2.2.1)
      . intro hpair
        exact h.2.2.2.2 pr hpair.1 hpair.2

/-- Lemma 3.6 (`lem3_6_uniquestate`): for every well-arity term `t`,
(a) if no pattern in `L` matches `t`, `matchAPMA` returns `[]` and no final state is reached;
(b) if at least one pattern in `L` matches `t`, `t` reaches a unique final state `s_fin` whose label
    equals `matchAPMA ar L select prune t`. -/
theorem lem3_6_uniquestate {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) {t : Term F W} (hwt : t.WellArity ar) :
    let tree := constructAPMATree ar L select prune
    let M := constructAPMA ar L select prune
    let hord := compileAPMA_forwardOrdered tree
    ((forall pr, Membership.mem L pr -> Not (TermMatches pr.1 t)) ->
      matchAPMA ar L select prune t = [] /\
      forall s_fin pats, M.states[s_fin]? = some (.finalSt pats) -> Not (ReachesState M t 0 s_fin)) /\
    ((Exists fun pr => Membership.mem L pr /\ TermMatches pr.1 t) ->
      Exists fun s_fin : Nat => Exists fun pats : List (IndexedPattern F Pos I) =>
        M.states[s_fin]? = some (.finalSt pats) /\
        ReachesState M t 0 s_fin /\
        matchAPMA ar L select prune t = matchAPMAFrom M hord t s_fin /\
        matchAPMA ar L select prune t = pats /\
        forall s2 p2, M.states[s2]? = some (.finalSt p2) -> ReachesState M t 0 s2 -> s2 = s_fin) := by
  dsimp only
  let tree := constructAPMATree ar L select prune
  let M := constructAPMA ar L select prune
  have hord := compileAPMA_forwardOrdered tree
  have hvalid := constructAPMATree_valid select prune hroot
  have hdich := evalAPMATree_reaches_or_fails (M := M) hroot tree 0 (.var []) t
    (sliceMatchesTree_root tree) hvalid (nodeProps_root hroot)
    (validAPMANode_nodupBranches hvalid) hwt (PrefSat.var [] t)
  have heq_eval : matchAPMA ar L select prune t = evalAPMATree tree t :=
    (matchAPMA_compile_eq tree t).1
  constructor
  . intro hnone
    cases hdich with
    | inl hok =>
      cases hok with | intro sf r1 => cases r1 with | intro sp r2 => cases r2 with | intro pats hsf =>
        have hne : Not (pats = []) := by
          cases hsf.2.2.2.1 with | final_leaf _ _ => exact hsf.2.2.2.2.1.2.2.1
        cases pats with
        | nil => exact False.elim (hne rfl)
        | cons pr0 rest =>
          have hvm := (lem3_7_valid_matches select prune hroot hwt hsf.2.2.1 hsf.2.2.2.2.2.1 pr0).mp
            List.mem_cons_self
          exact False.elim (hnone pr0 hvm.1 hvm.2)
    | inr hfail =>
      exact And.intro (heq_eval.trans hfail.1) hfail.2.1
  . intro hex
    cases hdich with
    | inr hfail =>
      cases hex with | intro pr hpr => exact False.elim (hfail.2.2 pr hpr.1 hpr.2)
    | inl hok =>
      cases hok with | intro sf r1 => cases r1 with | intro sp r2 => cases r2 with | intro pats hsf =>
        have hmatch_eq : matchAPMA ar L select prune t = pats := heq_eval.trans hsf.2.2.2.2.2.2.2
        have hfrom_eq : matchAPMA ar L select prune t = matchAPMAFrom M hord t sf :=
          matchAPMAFrom_eq_of_reachesState hord hsf.2.2.2.2.2.1
        refine Exists.intro sf (Exists.intro pats (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.2.2.1
          (And.intro hfrom_eq (And.intro hmatch_eq (fun s2 p2 hs2 hr2 =>
            reachesState_unique_final hr2 hs2 hsf.2.2.2.2.2.1 hsf.2.2.1))))))

/-- Theorem 3.8 (`thm3_8_correctness_apma`): for any selection strategy `select` and pruning flag
`prune` (`Alg. 2` or `Lem. 3.10`), `matchAPMA ar L select prune` is a sound and complete
well-arity indexed linear matching function for `L`. -/
theorem thm3_8_correctness_apma {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) :
    IsWellArityIndexedMatchingFn (W := W) ar L (matchAPMA ar L select prune) := by
  intro t hwt pr
  have hu := lem3_6_uniquestate (W := W) select prune hroot hwt
  constructor
  . intro hmem
    by_cases hex : Exists fun q : IndexedPattern F Pos I => Membership.mem L q /\ TermMatches q.1 t
    . cases hu.2 hex with | intro sf r1 => cases r1 with | intro pats hsf =>
        rw [hsf.2.2.2.1] at hmem
        exact (lem3_7_valid_matches select prune hroot hwt hsf.1 hsf.2.1 pr).mp hmem
    . have hnone : forall q, Membership.mem L q -> Not (TermMatches q.1 t) :=
        fun q hq hm => hex (Exists.intro q (And.intro hq hm))
      rw [(hu.1 hnone).1] at hmem
      cases hmem
  . intro hpair
    cases hu.2 (Exists.intro pr hpair) with | intro sf r1 => cases r1 with | intro pats hsf =>
      rw [hsf.2.2.2.1]
      exact (lem3_7_valid_matches select prune hroot hwt hsf.1 hsf.2.1 pr).mpr hpair

/-! ## Section 3: Redundancy and Non-Redundancy (`Def. 3.9` and `Lem. 3.10`) -/

/-- Definition 3.9 (dead state): a state `s` is dead iff every well-arity term reaching `s` evaluates to `[]`. -/
def APMAStateDead {F W I : Type} [DecidableEq F] (ar : F -> Nat)
    (M : APMA F I) (hord : M.ForwardOrdered) (s : Nat) : Prop :=
  forall t : Term F W, t.WellArity ar -> ReachesState M t 0 s -> matchAPMAFrom M hord t s = []

/-- Definition 3.9 (`bot`-redundant state): a state `s` with a `bot`-edge is `bot`-redundant iff
every well-arity term reaching `s` returns the same result from `s` as from `delta(s, bot)`. -/
def APMAStateBotRedundant {F W I : Type} [DecidableEq F] (ar : F -> Nat)
    (M : APMA F I) (hord : M.ForwardOrdered) (s : Nat) : Prop :=
  Exists fun s_bot : Nat =>
    M.deltaM_bot s = some s_bot /\
    forall t : Term F W, t.WellArity ar -> ReachesState M t 0 s ->
      matchAPMAFrom M hord t s = matchAPMAFrom M hord t s_bot

/-- Definition 3.9 (`f`-redundant state): a state `s` with an `f`-edge is semantically `f`-redundant iff
every well-arity term reaching `s` returns the same result from `s` as from `delta(s, f)`. -/
def APMAStateFunRedundant {F W I : Type} [DecidableEq F] (ar : F -> Nat)
    (M : APMA F I) (hord : M.ForwardOrdered) (s : Nat) (f : F) : Prop :=
  Exists fun s_f : Nat =>
    M.deltaM_f s f = some s_f /\
    forall t : Term F W, t.WellArity ar -> ReachesState M t 0 s ->
      matchAPMAFrom M hord t s = matchAPMAFrom M hord t s_f

/-- Control-flow edge-drop redundancy: a state `s` with an `f`-edge is edge-drop redundant iff
every well-arity term reaching `s` necessarily takes the `f`-edge to `delta(s, f)`. -/
def APMAEdgeDropRedundant {F W I : Type} [DecidableEq F] (ar : F -> Nat)
    (M : APMA F I) (s : Nat) (f : F) : Prop :=
  Exists fun s_f : Nat =>
    M.deltaM_f s f = some s_f /\
    forall t : Term F W, t.WellArity ar -> ReachesState M t 0 s ->
      ReachesState M t s s_f

/-- Every pattern returned by `evalAPMATree tree t` on a `ValidAPMANode` belongs to `L` and unifies with `pref`. -/
theorem evalAPMATree_mem_unifies {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {prune : Bool} {pref : PrefTerm F} {tree : APMATree F I}
    (hvalid : ValidAPMANode ar L prune pref tree) (t : Term F W)
    {pr : IndexedPattern F Pos I} (hmem : Membership.mem (evalAPMATree tree t) pr) :
    Membership.mem L pr /\ prefUnifiesB pr.1 pref = true := by
  induction hvalid with
  | final_leaf pref _ =>
    rw [evalAPMATree_final] at hmem
    exact List.mem_filter.mp hmem
  | match_node pref pos vp fBranches botBranch _ hvar _ _ _ _ hbot_none ihF ihBot =>
    cases hhd : termHeadFun? t pos with
    | none =>
      rw [evalAPMATree_match_head_none pos fBranches botBranch t hhd] at hmem
      cases hbot : botBranch with
      | none => rw [hbot] at hmem; cases hmem
      | some bt =>
        rw [hbot] at hmem
        have hany : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
            (fun pr => hasVarPrefixB pr.1 pos) = true := by
          cases hb : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
              (fun pr => hasVarPrefixB pr.1 pos) with
          | true => rfl
          | false => rw [hbot_none hb] at hbot; cases hbot
        have hres := ihBot hany bt hbot hmem
        exact And.intro hres.1 (prefUnifiesB_replace_mono hvar hres.2)
    | some f =>
      cases hlu : assocLookup fBranches f with
      | some ch =>
        rw [evalAPMATree_match_edge_some hhd hlu] at hmem
        have hres := ihF f ch (mem_of_assocLookup_eq_some hlu) hmem
        exact And.intro hres.1 (prefUnifiesB_replace_mono hvar hres.2)
      | none =>
        rw [evalAPMATree_match_edge_none hhd hlu] at hmem
        cases hbot : botBranch with
        | none => rw [hbot] at hmem; cases hmem
        | some bt =>
          rw [hbot] at hmem
          have hany : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
              (fun pr => hasVarPrefixB pr.1 pos) = true := by
            cases hb : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
                (fun pr => hasVarPrefixB pr.1 pos) with
            | true => rfl
            | false => rw [hbot_none hb] at hbot; cases hbot
          have hres := ihBot hany bt hbot hmem
          exact And.intro hres.1 (prefUnifiesB_replace_mono hvar hres.2)

/-- Helper: `prefFillDefault w0 pref` has `.var w0` at any position where `pref` has `.var vp`. -/
theorem termSubterm?_prefFillDefault_var {F W : Type} (w0 : W)
    {pref : PrefTerm F} {pos vp : Pos}
    (hvar : prefSubterm? pref pos = some (.var vp)) :
    termSubterm? (prefFillDefault w0 pref) pos = some (.var w0) := by
  induction pos generalizing pref with
  | nil => cases hvar; simp [prefFillDefault, termSubterm?]
  | cons i p ih =>
    cases pref with
    | var _ => cases hvar
    | bot _ _ => cases hvar
    | app f ps =>
      simp only [prefSubterm?] at hvar
      cases hc : getChild1? ps i with
      | none => rw [hc] at hvar; cases hvar
      | some c =>
        rw [hc] at hvar
        simp only [prefFillDefault, termSubterm?, getChild1?_map, hc, Option.map_some]
        exact ih hvar

/-- Positions either parallel to `pos` or strictly under `pos` within child indices `1..k`. -/
def PosOutsideOrChild (pos : Pos) (k : Nat) (q : Pos) : Prop :=
  Pos.parallel pos q \/ Exists fun i : Nat => Exists fun r : Pos =>
    q = pos ++ (i :: r) /\ 1 <= i /\ i <= k

/-- `PosOutsideOrChild pos k` is downward-closed under appending child indices. -/
theorem posOutsideOrChild_append_child {pos q : Pos} {k j : Nat}
    (hq : PosOutsideOrChild pos k q) : PosOutsideOrChild pos k (q ++ [j]) := by
  cases hq with
  | inl hpar =>
    exact Or.inl (by simpa [List.append_nil] using Pos.parallel_append hpar (r := []) (s := [j]))
  | inr hex =>
    cases hex with | intro i ri => cases ri with | intro r hr =>
      exact Or.inr (Exists.intro i (Exists.intro (r ++ [j])
        (And.intro (by rw [hr.1, List.append_assoc]; rfl) hr.2)))

/-- Helper: every fringe position of `prefReplace pref pos (.app f (prefVars pos (ar f)))`
satisfies `PosOutsideOrChild pos (ar f)`. -/
theorem posOutsideOrChild_of_replace_app {F : Type} {ar : F -> Nat}
    {pref : PrefTerm F} {pos vp : Pos} {f : F}
    (hvar : prefSubterm? pref pos = some (.var vp))
    {q : Pos} (hq : Membership.mem (prefFringe (prefReplace pref pos (.app f (prefVars pos (ar f))))) q) :
    PosOutsideOrChild pos (ar f) q := by
  cases (mem_prefFringe_iff _ q).mp hq with | intro vq hvq =>
    cases pos_trichotomy pos q with
    | inl hpre =>
      cases hpre with | intro rest hrest =>
        subst hrest
        rw [prefSubterm?_append, prefSubterm?_replace_self _ hvar] at hvq
        cases rest with
        | nil => cases hvq
        | cons i r =>
          simp only [prefSubterm?] at hvq
          cases hc : getChild1? (prefVars pos (ar f)) i with
          | none => rw [hc] at hvq; cases hvq
          | some c =>
            have hbd := bounds_of_getChild1?_eq_some hc
            rw [prefVars_length] at hbd
            exact Or.inr (Exists.intro i (Exists.intro r (And.intro rfl hbd)))
    | inr hrest =>
      cases hrest with
      | inl hstr =>
        cases prefSubterm?_replace_of_strictPrefix pref (.app f (prefVars pos (ar f))) hstr hvar with
        | intro g hg => cases hg with | intro ps hps => rw [hps] at hvq; cases hvq
      | inr hpar => exact Or.inl hpar

/-- Helper: `evalAPMATree` depends only on `termHeadFun?` at positions in a downward-closed
invariant covering `prefFringe pref`. -/
theorem evalAPMATree_congr_on_fringe {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {prune : Bool} {pref : PrefTerm F} {tree : APMATree F I}
    (hvalid : ValidAPMANode ar L prune pref tree)
    {P : Pos -> Prop} (hdown : forall q j, P q -> P (q ++ [j]))
    {t1 t2 : Term F W}
    (hcov : forall q, Membership.mem (prefFringe pref) q -> P q)
    (hagree : forall q, P q -> termHeadFun? t1 q = termHeadFun? t2 q) :
    evalAPMATree tree t1 = evalAPMATree tree t2 := by
  induction hvalid with
  | final_leaf _ _ => rw [evalAPMATree_final, evalAPMATree_final]
  | match_node pref pos vp fBranches botBranch hpos hvar _ _ _ _ hbot_none ihF ihBot =>
    have hPpos : P pos := hcov pos (mem_prefFringe_of_mem_apmaWork hpos)
    have hhd_eq : termHeadFun? t1 pos = termHeadFun? t2 pos := hagree pos hPpos
    have hcov_bot : forall fs q,
        Membership.mem (prefFringe (prefReplace pref pos (.bot pos fs))) q -> P q := by
      intro fs q hq
      cases (mem_prefFringe_iff _ q).mp hq with | intro vq hvq =>
        cases prefSubterm?_of_replace_nonapp pref (.bot pos fs) hvar hvq (fun _ _ h => by cases h) with
        | inl hex =>
          cases hex with | intro r hr =>
            cases r with | nil => cases hr.2 | cons _ _ => cases hr.2
        | inr hprev => exact hcov q ((mem_prefFringe_iff pref q).mpr (Exists.intro vq hprev))
    have hcov_app : forall f q,
        Membership.mem (prefFringe (prefReplace pref pos (.app f (prefVars pos (ar f))))) q -> P q := by
      intro f q hq
      cases (mem_prefFringe_iff _ q).mp hq with | intro vq hvq =>
        cases prefSubterm?_of_replace_nonapp pref (.app f (prefVars pos (ar f))) hvar hvq
            (fun _ _ h => by cases h) with
        | inl hex =>
          cases hex with | intro r hr =>
            cases r with
            | nil => cases hr.2
            | cons i r' =>
              have hr2 := hr.2
              simp only [prefSubterm?] at hr2
              cases hc : getChild1? (prefVars pos (ar f)) i with
              | none => rw [hc] at hr2; cases hr2
              | some c =>
                rw [hc] at hr2
                cases mem_prefVars_isVar (mem_of_getChild1?_eq_some hc) with | intro vc hvc =>
                  subst hvc
                  cases r' with
                  | nil => rw [hr.1]; exact hdown pos i hPpos
                  | cons _ _ => cases hr2
        | inr hprev => exact hcov q ((mem_prefFringe_iff pref q).mpr (Exists.intro vq hprev))
    cases hhd1 : termHeadFun? t1 pos with
    | none =>
      have hhd2 : termHeadFun? t2 pos = none := hhd_eq.symm.trans hhd1
      rw [evalAPMATree_match_head_none pos fBranches botBranch t1 hhd1,
        evalAPMATree_match_head_none pos fBranches botBranch t2 hhd2]
      cases hbot : botBranch with
      | none => rfl
      | some bt =>
        have hany : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
            (fun pr => hasVarPrefixB pr.1 pos) = true := by
          cases hb : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
              (fun pr => hasVarPrefixB pr.1 pos) with
          | true => rfl
          | false => rw [hbot_none hb] at hbot; cases hbot
        exact ihBot hany bt hbot (hcov_bot (fBranches.map Prod.fst))
    | some f =>
      have hhd2 : termHeadFun? t2 pos = some f := hhd_eq.symm.trans hhd1
      cases hlu : assocLookup fBranches f with
      | none =>
        rw [evalAPMATree_match_edge_none hhd1 hlu, evalAPMATree_match_edge_none hhd2 hlu]
        cases hbot : botBranch with
        | none => rfl
        | some bt =>
          have hany : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
              (fun pr => hasVarPrefixB pr.1 pos) = true := by
            cases hb : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any
                (fun pr => hasVarPrefixB pr.1 pos) with
            | true => rfl
            | false => rw [hbot_none hb] at hbot; cases hbot
          exact ihBot hany bt hbot (hcov_bot (fBranches.map Prod.fst))
      | some ch =>
        rw [evalAPMATree_match_edge_some hhd1 hlu, evalAPMATree_match_edge_some hhd2 hlu]
        exact ihF f ch (mem_of_assocLookup_eq_some hlu) (hcov_app f)

/-- Helper: `getChild1? (xs ++ ys) i = getChild1? xs i` whenever `1 <= i <= xs.length`. -/
theorem getChild1?_append_left {alpha : Type} (xs ys : List alpha) {i : Nat}
    (h1 : 1 <= i) (h2 : i <= xs.length) :
    getChild1? (xs ++ ys) i = getChild1? xs i := by
  cases i with
  | zero => cases h1
  | succ k =>
    have hk : k < xs.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) h2
    simp only [getChild1?, List.getElem?_append_left hk]

/-- Swapping only the head symbol at `pos` while keeping its `ar f` children preserves `termHeadFun?`
at every position in `PosOutsideOrChild pos (ar f)`. -/
theorem termHeadFun?_replace_head_eq {F W : Type} {t : Term F W} {pos q : Pos}
    {f g : F} {ts extra : List (Term F W)}
    (hsub : termSubterm? t pos = some (.app f ts))
    (hq : PosOutsideOrChild pos ts.length q) :
    termHeadFun? (termReplace t pos (.app g (ts ++ extra))) q = termHeadFun? t q := by
  cases hq with
  | inl hpar =>
    simp only [termHeadFun?, termSubterm?_replace_parallel t (.app g (ts ++ extra)) hpar]
  | inr hex =>
    cases hex with | intro i ri => cases ri with | intro r hr =>
      rw [hr.1]
      simp only [termHeadFun?, termSubterm?_append, termSubterm?_replace_self _ hsub, hsub,
        termSubterm?, getChild1?_append_left ts extra hr.2.1 hr.2.2]

/-- Helper: `List.replicate n x` preserves `WellArity` when `x` is well-arity. -/
theorem mem_replicate_eq {alpha : Type} {n : Nat} {x y : alpha}
    (h : Membership.mem (List.replicate n x) y) : y = x := by
  induction n with
  | zero => cases h
  | succ k ih =>
    cases h with
    | head => rfl
    | tail _ hm => exact ih hm

/-- Lemma 3.10 (`lem3_10_apma_nonredundancy`): replacing `work` by pruned `apmaWork ... true` preserves
full correctness (`Thm. 3.8`) and eliminates:
1. every dead state (unconditionally, given `w0 : W`),
2. every `bot`-redundant state (unconditionally, given `w0 : W`),
3. every control-flow edge-drop `f`-redundant state (unconditionally, given `w0 : W`),
4. every semantically `f`-redundant state whenever there exists `g != f` with `ar f <= ar g`
   (including the special case `g not in F_s`). -/
theorem lem3_10_apma_nonredundancy {F W I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos)
    (hroot : APMARootPrecond ar L) (w0 : W) :
    let tree := constructAPMATree ar L select true
    let M := constructAPMA ar L select true
    let hord := compileAPMA_forwardOrdered tree
    IsWellArityIndexedMatchingFn (W := W) ar L (matchAPMA ar L select true) /\
    (forall s, s < M.states.length -> Not (APMAStateDead (W := W) ar M hord s)) /\
    (forall s, s < M.states.length -> Not (APMAStateBotRedundant (W := W) ar M hord s)) /\
    (forall s f, s < M.states.length -> Not (APMAEdgeDropRedundant (W := W) ar M s f)) /\
    (forall s f, s < M.states.length ->
      (Exists fun g : F => Not (g = f) /\ ar f <= ar g) ->
      Not (APMAStateFunRedundant (W := W) ar M hord s f)) := by
  dsimp only
  dsimp only [constructAPMA]
  let tree := constructAPMATree ar L select true
  let M := compileAPMA tree
  have hord := compileAPMA_forwardOrdered tree
  refine And.intro (thm3_8_correctness_apma select true hroot)
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . -- 1. Non-deadness
    intro s hs hdead
    have hspec := constructAPMA_state_spec (W := W) select true hroot hs
    cases hspec with | intro subPref r1 => cases r1 with | intro subTree h =>
      have hne := h.2.1.2.2.1
      cases hfilt_eq : L.filter (fun pr => prefUnifiesB pr.1 subPref) with
      | nil => exact hne hfilt_eq
      | cons pr0 rest =>
        have hmem_f : Membership.mem (L.filter (fun pr => prefUnifiesB pr.1 subPref)) pr0 := by
          rw [hfilt_eq]; exact List.mem_cons_self
        have hfp := List.mem_filter.mp hmem_f
        cases prefUnifiesB_sound (ar := ar) w0
            (isPosAnnotated_isLinear (hroot.2 pr0 hfp.1).2.1)
            (hroot.2 pr0 hfp.1).2.2 h.2.1.1 hfp.2 with | intro t ht =>
          have hreach : ReachesState M t 0 s := (h.2.2.2 t ht.1).mpr ht.2.2
          have hnil := hdead t ht.1 hreach
          have hmem_m : Membership.mem (matchAPMA ar L select true t) pr0 :=
            (thm3_8_correctness_apma select true hroot t ht.1 pr0).mpr (And.intro hfp.1 ht.2.1)
          have heq0 : matchAPMA ar L select true t = matchAPMAFrom M hord t s :=
            matchAPMAFrom_eq_of_reachesState hord hreach
          rw [heq0, hnil] at hmem_m
          cases hmem_m
  . -- 2. Non-`bot`-redundancy
    intro s hs hbot_red
    cases hbot_red with | intro s_bot hsb =>
      have hspec := constructAPMA_state_spec (W := W) select true hroot hs
      cases hspec with | intro subPref r1 => cases r1 with | intro subTree h =>
        have hdb := hsb.1
        change M.deltaM_bot s = some s_bot at hdb
        cases hst : M.states[s]? with
        | none => simp only [APMA.deltaM_bot, hst] at hdb; cases hdb
        | some st =>
          cases st with
          | finalSt _ => simp only [APMA.deltaM_bot, hst] at hdb; cases hdb
          | matchSt pos edges botOpt =>
            simp only [APMA.deltaM_bot, hst] at hdb
            have hsl_s : SliceMatchesTree M.states s subTree := h.2.2.1
            cases sliceMatchesTree_eq_matchNode_of_matchSt hsl_s hst with
            | intro fBranches r2 => cases r2 with | intro botBranch hmn =>
              have htr_eq := hmn.1
              subst htr_eq
              cases h.1 with
              | match_node _ _ vp _ _ hpos_w hvar hfs _ _ hbot_some hbot_none =>
                have hpos_f := List.mem_filter.mp hpos_w
                cases List.any_eq_true.mp hpos_f.2 with | intro pr0 hpr0 =>
                  cases hhd0 : termHeadFun? pr0.1 pos with
                  | none => rw [hhd0] at hpr0; cases hpr0.2
                  | some f0 =>
                    have hfp := List.mem_filter.mp hpr0.1
                    cases prefUnifiesB_sound (ar := ar) w0
                        (isPosAnnotated_isLinear (hroot.2 pr0 hfp.1).2.1)
                        (hroot.2 pr0 hfp.1).2.2 h.2.1.1 hfp.2 with | intro t ht =>
                      have hreach : ReachesState M t 0 s := (h.2.2.2 t ht.1).mpr ht.2.2
                      have heq_bot : matchAPMAFrom M hord t s = matchAPMAFrom M hord t s_bot :=
                        hsb.2 t ht.1 hreach
                      have hmem_s : Membership.mem (matchAPMAFrom M hord t s) pr0 := by
                        rw [<- matchAPMAFrom_eq_of_reachesState (M := M) hord hreach]
                        exact (thm3_8_correctness_apma select true hroot t ht.1 pr0).mpr
                          (And.intro hfp.1 ht.2.1)
                      rw [heq_bot] at hmem_s
                      cases hbt_tr : botBranch with
                      | none =>
                        rw [hmn.2.2, hbt_tr, optBotTarget] at hdb; cases hdb
                      | some bt =>
                        rw [hmn.2.2, hbt_tr, optBotTarget] at hdb
                        have hsb_eq : (compileAPMABranches (s + 1) fBranches).2.2 = s_bot :=
                          Option.some.inj hdb
                        have hany : (L.filter (fun pr => prefUnifiesB pr.1 subPref)).any
                            (fun pr => hasVarPrefixB pr.1 pos) = true := by
                          cases hb : (L.filter (fun pr => prefUnifiesB pr.1 subPref)).any
                              (fun pr => hasVarPrefixB pr.1 pos) with
                          | true => rfl
                          | false => rw [hbot_none hb] at hbt_tr; cases hbt_tr
                        cases hsl_s with | intro pre rest => cases rest with | intro post hpair =>
                          have hst_bt : M.states = pre ++ compileAPMATree s
                              (.matchNode pos fBranches (some bt)) ++ post := by
                            rw [<- hbt_tr]; exact hpair.2
                          have hbt_sl := sliceMatchesTree_bot_of_match hpair.1 hst_bt
                          rw [hsb_eq] at hbt_sl
                          have heval_b : matchAPMAFrom M hord t s_bot = evalAPMATree bt t :=
                            (matchAPMA_slice_eq (M := M) hord t bt s_bot hbt_sl).1
                          rw [heval_b] at hmem_s
                          have hunif_b := (evalAPMATree_mem_unifies (hbot_some hany bt hbt_tr) t hmem_s).2
                          have hf0_in : Membership.mem (fBranches.map Prod.fst) f0 := by
                            rw [hfs, mem_dedupList, List.mem_filterMap]
                            exact Exists.intro pr0 (And.intro hpr0.1 hhd0)
                          have hfalse := prefUnifiesB_false_of_bot_mem (pref := prefReplace subPref pos
                            (.bot pos (fBranches.map Prod.fst))) (pos := pos) (q := pos)
                            (fs := fBranches.map Prod.fst) (f := f0)
                            (prefSubterm?_replace_self _ hvar) hhd0 hf0_in
                          rw [hfalse] at hunif_b; cases hunif_b
  . -- 3. Control-flow edge-drop non-redundancy
    intro s f hs hedge
    cases hedge with | intro s_f hsf =>
      have hspec := constructAPMA_state_spec (W := W) select true hroot hs
      cases hspec with | intro subPref r1 => cases r1 with | intro subTree h =>
        have hdf := hsf.1
        change M.deltaM_f s f = some s_f at hdf
        cases hst : M.states[s]? with
        | none => simp only [APMA.deltaM_f, hst] at hdf; cases hdf
        | some st =>
          cases st with
          | finalSt _ => simp only [APMA.deltaM_f, hst] at hdf; cases hdf
          | matchSt pos edges botOpt =>
            simp only [APMA.deltaM_f, hst] at hdf
            have hsl_s : SliceMatchesTree M.states s subTree := h.2.2.1
            cases sliceMatchesTree_eq_matchNode_of_matchSt hsl_s hst with
            | intro fBranches r2 => cases r2 with | intro botBranch hmn =>
              have htr_eq := hmn.1
              subst htr_eq
              cases h.1 with
              | match_node _ _ vp _ _ _ hvar _ _ _ _ _ =>
                have hdef := prefFillDefault_spec (ar := ar) w0 subPref h.2.1.1
                have hreach0 : ReachesState M (prefFillDefault w0 subPref) 0 s :=
                  (h.2.2.2 _ hdef.1).mpr hdef.2
                have hreach_sf : ReachesState M (prefFillDefault w0 subPref) s s_f :=
                  hsf.2 _ hdef.1 hreach0
                have hhead_none : termHeadFun? (prefFillDefault w0 subPref) pos = none := by
                  simp only [termHeadFun?, termSubterm?_prefFillDefault_var w0 hvar]
                have hsf_gt : s < s_f := by
                  have hsp : match M.states[s]? with
                      | some (.matchSt _ es bOpt) =>
                          (forall f' s', Membership.mem es (f', s') -> s < s' /\ s' < M.states.length) /\
                          (forall s', bOpt = some s' -> s < s' /\ s' < M.states.length)
                      | _ => True := hord s
                  rw [hst] at hsp
                  exact (hsp.1 f s_f (mem_of_assocLookup_eq_some hdf)).1
                cases hreach_sf with
                | refl _ => exact Nat.lt_irrefl s hsf_gt
                | step_app hst' hhd' _ _ =>
                  rw [hst] at hst'; cases hst'; rw [hhead_none] at hhd'; cases hhd'
                | step_bot hst' _ hb hrest =>
                  rw [hst] at hst'; cases hst'
                  cases hbt_tr : botBranch with
                  | none => rw [hmn.2.2, hbt_tr, optBotTarget] at hb; cases hb
                  | some bt =>
                    rw [hmn.2.2, hbt_tr, optBotTarget] at hb
                    have hmid_eq := Option.some.inj hb
                    subst hmid_eq
                    have hbd_f := (compileAPMABranches_edges_spec fBranches (s + 1)).1 f s_f
                      (mem_of_assocLookup_eq_some (by rw [<- hmn.2.1]; exact hdf))
                    have hspec_b := spec_compileAPMABranches fBranches (s + 1)
                    have hend_eq : (compileAPMABranches (s + 1) fBranches).2.2 =
                        s + 1 + (compileAPMABranches (s + 1) fBranches).2.1.length := by
                      rw [hspec_b.1, hspec_b.2]
                    have hle_sf := reachesState_le hord hrest
                    rw [hend_eq] at hle_sf
                    exact Nat.not_lt_of_ge hle_sf hbd_f.2
  . -- 4. Semantic `f`-non-redundancy under `Exists g, Not (g = f) /\ ar f <= ar g`
    intro s f hs hg_ex hfun_red
    cases hg_ex with | intro g hg_spec =>
      cases hfun_red with | intro s_f hsf =>
        have hspec := constructAPMA_state_spec (W := W) select true hroot hs
        cases hspec with | intro subPref r1 => cases r1 with | intro subTree h =>
          have hdf := hsf.1
          change M.deltaM_f s f = some s_f at hdf
          cases hst : M.states[s]? with
          | none => simp only [APMA.deltaM_f, hst] at hdf; cases hdf
          | some st =>
            cases st with
            | finalSt _ => simp only [APMA.deltaM_f, hst] at hdf; cases hdf
            | matchSt pos edges botOpt =>
              simp only [APMA.deltaM_f, hst] at hdf
              have hsl_s : SliceMatchesTree M.states s subTree := h.2.2.1
              cases sliceMatchesTree_eq_matchNode_of_matchSt hsl_s hst with
              | intro fBranches r2 => cases r2 with | intro botBranch hmn =>
                have htr_eq := hmn.1
                subst htr_eq
                have hvalid_s := h.1
                cases hvalid_s with
                | match_node _ _ vp _ _ _ hvar hfs hf_valid _ _ _ =>
                  cases hsl_s with | intro pre rest => cases rest with | intro post hpair =>
                    let hbr_pre := pre ++ [.matchSt pos (compileAPMABranches (s + 1) fBranches).1
                      (optBotTarget (compileAPMABranches (s + 1) fBranches).2.2 botBranch)]
                    let hbr_post := optCompiledStates (compileAPMABranches (s + 1) fBranches).2.2
                      botBranch ++ post
                    have hbr_states : M.states = hbr_pre ++
                        (compileAPMABranches (s + 1) fBranches).2.1 ++ hbr_post := by
                      rw [hpair.2, compileAPMATree_match_eq]
                      simp only [hbr_pre, hbr_post, List.append_assoc]
                    have hsl_f := (slice_of_compileAPMABranches (states := M.states)
                      (pre := hbr_pre) (post := hbr_post) (nid := s + 1) (fBranches := fBranches)
                      (by simp [hbr_pre, List.length_append, hpair.1]) hbr_states).2 f s_f
                      (by rw [<- hmn.2.1]; exact hdf)
                    cases hsl_f with | intro ch hch =>
                      have hch_mem := mem_of_assocLookup_eq_some hch.1
                      have hf_in_fs : Membership.mem (dedupList ((L.filter (fun pr =>
                          prefUnifiesB pr.1 subPref)).filterMap (fun pr => termHeadFun? pr.1 pos))) f := by
                        rw [<- hfs]; exact List.mem_map.mpr (Exists.intro (f, ch) (And.intro hch_mem rfl))
                      rw [mem_dedupList, List.mem_filterMap] at hf_in_fs
                      cases hf_in_fs with | intro pr0 hpr0 =>
                        have hfp := List.mem_filter.mp hpr0.1
                        cases prefUnifiesB_sound (ar := ar) w0
                            (isPosAnnotated_isLinear (hroot.2 pr0 hfp.1).2.1)
                            (hroot.2 pr0 hfp.1).2.2 h.2.1.1 hfp.2 with | intro tf htf =>
                          have hhd_tf : termHeadFun? tf pos = some f :=
                            (prop3_1_altmatching (isPosAnnotated_isLinear (hroot.2 pr0 hfp.1).2.1)
                              (hroot.2 pr0 hfp.1).2.2 htf.1).mp htf.2.1 pos f hpr0.2
                          cases hsub_tf : termSubterm? tf pos with
                          | none => simp [termHeadFun?, hsub_tf] at hhd_tf
                          | some uf =>
                            cases uf with
                            | var _ => simp [termHeadFun?, hsub_tf] at hhd_tf
                            | app f' ts =>
                              have hhd_tf' := hhd_tf
                              simp only [termHeadFun?, hsub_tf] at hhd_tf'
                              have hff' : f' = f := Option.some.inj hhd_tf'
                              subst f'
                              cases wellArity_subterm htf.1 hsub_tf with | app hts_len hts_wa =>
                                let extra : List (Term F W) := List.replicate (ar g - ar f) (Term.var w0)
                                let ug : Term F W := .app g (ts ++ extra)
                                let tg : Term F W := termReplace tf pos ug
                                have hug_wa : ug.WellArity ar := by
                                  refine Term.WellArity.app ?_ (fun u hu => ?_)
                                  . simp only [List.length_append, hts_len, extra, List.length_replicate]
                                    exact Nat.add_sub_of_le hg_spec.2
                                  . cases List.mem_append.mp hu with
                                    | inl hm1 => exact hts_wa u hm1
                                    | inr hm2 => rw [mem_replicate_eq hm2]; exact Term.WellArity.var w0
                                have htg_wa : tg.WellArity ar :=
                                  termReplace_wellArity htf.1 hug_wa
                                have htg_sat : PrefSat subPref tg :=
                                  prefSat_termReplace htf.2.2 hvar
                                have htg_reach : ReachesState M tg 0 s :=
                                  (h.2.2.2 tg htg_wa).mpr htg_sat
                                have htf_reach : ReachesState M tf 0 s :=
                                  (h.2.2.2 tf htf.1).mpr htf.2.2
                                have htf_in_sf : Membership.mem (matchAPMAFrom M hord tf s_f) pr0 := by
                                  rw [<- matchAPMAFrom_match_edge_some (M := M) hord tf hst hhd_tf hdf,
                                    <- matchAPMAFrom_eq_of_reachesState (M := M) hord htf_reach]
                                  exact (thm3_8_correctness_apma select true hroot tf htf.1 pr0).mpr
                                    (And.intro hfp.1 htf.2.1)
                                have heval_eq : matchAPMAFrom M hord tg s_f = matchAPMAFrom M hord tf s_f := by
                                  rw [(matchAPMA_slice_eq (M := M) hord tg ch s_f hch.2).1,
                                    (matchAPMA_slice_eq (M := M) hord tf ch s_f hch.2).1]
                                  refine evalAPMATree_congr_on_fringe (hf_valid f ch hch_mem)
                                    (P := PosOutsideOrChild pos (ar f))
                                    (fun _ _ hq => posOutsideOrChild_append_child hq)
                                    (fun q hq => posOutsideOrChild_of_replace_app hvar hq)
                                    (fun q hq => ?_)
                                  have hq' : PosOutsideOrChild pos ts.length q := by rw [hts_len]; exact hq
                                  exact termHeadFun?_replace_head_eq hsub_tf hq'
                                have htg_in_s : Membership.mem (matchAPMAFrom M hord tg s) pr0 := by
                                  have hfun_eq : matchAPMAFrom M hord tg s = matchAPMAFrom M hord tg s_f :=
                                    hsf.2 tg htg_wa htg_reach
                                  rw [hfun_eq, heval_eq]
                                  exact htf_in_sf
                                rw [<- matchAPMAFrom_eq_of_reachesState (M := M) hord htg_reach] at htg_in_s
                                have htg_match := ((thm3_8_correctness_apma select true hroot tg htg_wa pr0).mp
                                  htg_in_s).2
                                have hhd_tg_f : termHeadFun? tg pos = some f :=
                                  (prop3_1_altmatching (isPosAnnotated_isLinear (hroot.2 pr0 hfp.1).2.1)
                                    (hroot.2 pr0 hfp.1).2.2 htg_wa).mp htg_match pos f hpr0.2
                                have hhd_tg_g : termHeadFun? tg pos = some g := by
                                  simp only [tg, ug, termHeadFun?, termSubterm?_replace_self _ hsub_tf]
                                rw [hhd_tg_g] at hhd_tg_f
                                exact hg_spec.1 (Option.some.inj hhd_tg_f)

end PNP.ErkensLaveaux21
