/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LomazovaBJ22MultisetOrderCore
import PNP.LomazovaBJ22PetriBisimCore
import PNP.OlkhovskyO21LinConjGrammarCore

/-!
# Finite-Basis Tableau Algorithm `ALG`, Soundness, Completeness, and Constructive Termination

This module formalizes the nondeterministic tableau algorithm `ALG`, its `EXPAND` and `REDUCE`
rules, `Claims 1-3` (`Claims 4.1-4.3`), and `Theorem 2` (`Theorem 4.4`) from Irina A. Lomazova,
Vladimir A. Bashkin, and Petr Jancar, *"Resource Bisimilarity in Petri Nets is Decidable"*
(*Fundamenta Informaticae* **186**(1-4):175-194, 2022, `doi:10.46298/fi.8781`,
`doi:10.3233/FI-222125`, `arXiv:2101.07711v8`):

1. **Contextual Children & `EXPAND` (`Claim 1, 2` / `Claim 4.1, 4.2`, `Section 1`):**
   - `nextChildren` (`nxt_t(r, s)`), `nodup_nextChildren` (via `OlkhovskyO21.dedupList`), and
     `claim4_1_not_stratResBisim1_iff` characterizing `not (r simeq_1 s)`.
   - `ExpandChoice`, empty-transition / empty-place base-case guards (`P = empty \/ T = empty`),
     and `Claim 4.2` (`claim4_2_1_expand_preserves_rbisim`, `claim4_2_2_expand_drops_strat`).
2. **`REDUCE` Rule & Equivalence-Level Preservation (`Claim 3` / `Claim 4.3`, `Section 2`):**
   - `reduceCandidates`, `reducePair`, strict decrease in `msLtCL` (`Claim 4.3(1)`),
     non-all-`REDUCE` path necessity (`Claim 4.3(2)`), and `simeq` / `eqLev` preservation
     (`Claim 4.3(3-4)`).
3. **Nondeterministic `ALG` Tableau Trees, Constructive Termination, and `Theorem 4.4` (`Section 3`):**
   - `ALGState`, `PathInv`, constructive `WellFounded` measure `algMeasure_wf` via `Prod.lex`
     combining `dickson_msPairLe_wf` and `msLtCL_wf` (no classical Koenig's lemma),
     finite computations, soundness, completeness, computable `decideResourceBisim` with explicit
     `d = 0 \/ k = 0` guards, fueled kernel evaluator `algDecideFuel`, and
     `resource_bisimilarity_decidable`.
-/

set_option autoImplicit false

namespace PNP.LomazovaBJ22

open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Contextual Children `nxt_t(r, s)` and the `EXPAND` Rule (`Claims 4.1-4.2`) -/

/-- The deduplicated finite list `nxt_t(r, s)` of all `t`-children `(r', s')` of `(r, s)`. -/
def nextChildren {d k : Nat} {Act : Type} [DecidableEq Act] (N : PetriNet d k Act)
    (t : Fin k) (r s : MS d) : List (Prod (MS d) (MS d)) :=
  dedupList
    (((List.finRange k).filter (fun u =>
      decide (N.label u = N.label t) &&
      msLeB (N.pre u) (msAdd s (msSub (N.pre t) r)))).map
      (fun u => (fireResult N r t, fireResult N (msAdd s (msSub (N.pre t) r)) u)))

/-- Membership characterization for `nextChildren N t r s`. -/
theorem mem_nextChildren_iff {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {t : Fin k} {r s r' s' : MS d} :
    Membership.mem (nextChildren N t r s) (r', s') <->
      Exists fun u : Fin k =>
        N.label u = N.label t /\
        fires N (msAdd r (msSub (N.pre t) r)) t r' /\
        fires N (msAdd s (msSub (N.pre t) r)) u s' := by
  simp only [nextChildren, mem_dedupList, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, Bool.and_eq_true, decide_eq_true_eq, msLeB_eq_true_iff]
  constructor
  . intro h
    match h with
    | Exists.intro u (And.intro (And.intro hlu hpreu) heq) =>
      have hr' : fireResult N r t = r' := congrArg Prod.fst heq
      have hs' : fireResult N (msAdd s (msSub (N.pre t) r)) u = s' := congrArg Prod.snd heq
      rw [<- hr', <- hs']
      exact Exists.intro u (And.intro hlu (And.intro (fires_ctx_self N r t) (And.intro hpreu rfl)))
  . intro h
    match h with
    | Exists.intro u (And.intro hlu (And.intro hfr hfs)) =>
      refine Exists.intro u (And.intro (And.intro hlu hfs.1) ?_)
      have hr' := fires_ctx_self_eq hfr
      have hs' := hfs.2
      exact Prod.ext hr'.symm hs'.symm

/-- `nextChildren N t r s` contains no duplicate pairs. -/
theorem nodup_nextChildren {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (t : Fin k) (r s : MS d) :
    (nextChildren N t r s).Nodup :=
  nodup_dedupList _

/-- Length bound `|(nextChildren N t r s)| <= k`. -/
theorem nextChildren_length_le {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (t : Fin k) (r s : MS d) :
    (nextChildren N t r s).length <= k := by
  have hlen := @nodup_length_le_of_subset _ _ (nextChildren N t r s)
    ((List.finRange k).map
      (fun u => (fireResult N r t, fireResult N (msAdd s (msSub (N.pre t) r)) u)))
    (nodup_nextChildren N t r s) (fun p hp => by
      simp only [nextChildren, mem_dedupList, List.mem_map, List.mem_filter] at hp
      match hp with
      | Exists.intro u (And.intro _ heq) =>
        exact List.mem_map.mpr (Exists.intro u (And.intro (List.mem_finRange u) heq)))
  have hmap : ((List.finRange k).map
      (fun u => (fireResult N r t, fireResult N (msAdd s (msSub (N.pre t) r)) u))).length = k := by
    simp [List.length_map, List.length_finRange]
  omega

/-- `Claim 1` (`Claim 4.1`): `not (r simeq_1 s)` iff some `nxt_t(r, s)` or `nxt_t(s, r)` is empty. -/
theorem claim4_1_not_stratResBisim1_iff {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r s : MS d) :
    Not (StratResBisim N 1 r s) <->
      Exists fun t : Fin k =>
        nextChildren N t r s = [] \/ nextChildren N t s r = [] := by
  have heq : StratResBisim N 1 r s <->
      forall t : Fin k,
        Ne (nextChildren N t r s) [] /\ Ne (nextChildren N t s r) [] := by
    constructor
    . intro hs t
      constructor
      . intro hemp
        match hs.1 t (fireResult N r t) (fires_ctx_self N r t) with
        | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfs _))) =>
          have hmem : Membership.mem (nextChildren N t r s) (fireResult N r t, s') :=
            mem_nextChildren_iff.mpr (Exists.intro u (And.intro hlu (And.intro (fires_ctx_self N r t) hfs)))
          rw [hemp] at hmem
          simp at hmem
      . intro hemp
        match hs.2 t (fireResult N s t) (fires_ctx_self N s t) with
        | Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfr _))) =>
          have hmem : Membership.mem (nextChildren N t s r) (fireResult N s t, r') :=
            mem_nextChildren_iff.mpr (Exists.intro u (And.intro hlu (And.intro (fires_ctx_self N s t) hfr)))
          rw [hemp] at hmem
          simp at hmem
    . intro hne
      constructor
      . intro t r' hf
        cases hcs : nextChildren N t r s with
        | nil => exact False.elim ((hne t).1 hcs)
        | cons p _ =>
          have hmem : Membership.mem (nextChildren N t r s) p := by rw [hcs]; exact List.mem_cons_self
          match mem_nextChildren_iff.mp hmem with
          | Exists.intro u (And.intro hlu (And.intro hfr hfs)) =>
            have hr1 := fires_ctx_self_eq hf
            have hr2 := fires_ctx_self_eq hfr
            rw [hr1, <- hr2]
            exact Exists.intro u (Exists.intro p.2 (And.intro hlu (And.intro hfs trivial)))
      . intro t s' hf
        cases hcs : nextChildren N t s r with
        | nil => exact False.elim ((hne t).2 hcs)
        | cons p _ =>
          have hmem : Membership.mem (nextChildren N t s r) p := by rw [hcs]; exact List.mem_cons_self
          match mem_nextChildren_iff.mp hmem with
          | Exists.intro u (And.intro hlu (And.intro hfs hfr)) =>
            have hs1 := fires_ctx_self_eq hf
            have hs2 := fires_ctx_self_eq hfs
            rw [hs1, <- hs2]
            exact Exists.intro u (Exists.intro p.2 (And.intro hlu (And.intro hfr trivial)))
  constructor
  . intro hnot
    refine Classical.byContradiction fun hnone => hnot (heq.mpr fun t => And.intro ?_ ?_)
    . intro hn; exact hnone (Exists.intro t (Or.inl hn))
    . intro hn; exact hnone (Exists.intro t (Or.inr hn))
  . intro hex hs
    match hex with
    | Exists.intro t (Or.inl hnil) => exact (heq.mp hs t).1 hnil
    | Exists.intro t (Or.inr hnil) => exact (heq.mp hs t).2 hnil

/-- Base-case guard (`T = empty`): when `k = 0`, all resource pairs satisfy `StratResBisim N i`. -/
theorem trans_empty_stratResBisim {d : Nat} {Act : Type} (N : PetriNet d 0 Act) :
    (i : Nat) -> (r s : MS d) -> StratResBisim N i r s
  | 0, _, _ => trivial
  | _ + 1, _, _ => And.intro (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)

/-- Base-case guard (`T = empty`): when `k = 0`, all resource pairs are resource bisimilar. -/
theorem trans_empty_resourceBisimilar {d : Nat} {Act : Type} (N : PetriNet d 0 Act)
    (r s : MS d) : ResourceBisimilar N r s :=
  (prop3_7_resourceBisimilar_iff_forall_strat N r s).mpr fun i =>
    trans_empty_stratResBisim N i r s

/-- Base-case guard (`P = empty`): when `d = 0`, all resource pairs are equal and resource bisimilar. -/
theorem places_empty_resourceBisimilar {k : Nat} {Act : Type} (N : PetriNet 0 k Act)
    (r s : MS 0) : ResourceBisimilar N r s := by
  rw [ms_zero_dim_eq r s]
  exact resourceBisimilar_refl N s

/-- A nondeterministic `EXPAND` choice at `(r, s)`: one pair from `nxt_t(r, s)` and one from
    `nxt_t(s, r)` for every transition `t : Fin k`. -/
structure ExpandChoice {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r s : MS d) : Type where
  -- Forward selected child from `nxt_t(r, s)`.
  fwd : Fin k -> Prod (MS d) (MS d)
  -- Backward selected child from `nxt_t(s, r)`.
  bwd : Fin k -> Prod (MS d) (MS d)
  -- Membership certificate for `fwd`.
  fwd_mem : forall t : Fin k, Membership.mem (nextChildren N t r s) (fwd t)
  -- Membership certificate for `bwd`.
  bwd_mem : forall t : Fin k, Membership.mem (nextChildren N t s r) (bwd t)

/-- The list of children created by an `ExpandChoice` (at most `2 * k` children). -/
def ExpandChoice.children {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {r s : MS d} (c : ExpandChoice N r s) :
    List (Prod (MS d) (MS d)) :=
  (List.finRange k).map c.fwd ++ (List.finRange k).map c.bwd

/-- `ExpandChoice.children` has length at most `2 * k`. -/
theorem expandChoice_children_length {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {r s : MS d} (c : ExpandChoice N r s) :
    c.children.length <= 2 * k := by
  simp only [ExpandChoice.children, List.length_append, List.length_map, List.length_finRange]
  omega

/-- Guard check for `T = empty`: when `k = 0`, `EXPAND` creates `0` children (`[]`). -/
theorem expandChoice_zero_trans {d : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d 0 Act} {r s : MS d} (c : ExpandChoice N r s) :
    c.children = [] := by
  simp [ExpandChoice.children, List.finRange]

/-- When `0 < k`, any `ExpandChoice` creates a non-empty child list. -/
theorem expandChoice_nonempty_of_pos {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} (hk : 0 < k) {r s : MS d} (c : ExpandChoice N r s) :
    Ne c.children [] := by
  intro hemp
  have hlen := congrArg List.length hemp
  simp only [ExpandChoice.children, List.length_append, List.length_map,
    List.length_finRange, List.length_nil] at hlen
  omega

/-- `Claim 2(1)` (`Claim 4.2(1)`): if `r simeq s`, there is an `EXPAND` choice whose every child
    is resource bisimilar. -/
theorem claim4_2_1_expand_preserves_rbisim {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) {r s : MS d} (hrs : ResourceBisimilar N r s) :
    Exists fun c : ExpandChoice N r s =>
      forall p : Prod (MS d) (MS d), Membership.mem c.children p -> ResourceBisimilar N p.1 p.2 := by
  have hrb := resourceBisimilar_isResourceBisim N
  have hfwd : forall t : Fin k, Exists fun p : Prod (MS d) (MS d) =>
      Membership.mem (nextChildren N t r s) p /\ ResourceBisimilar N p.1 p.2 := by
    intro t
    match hrb.1 r s hrs t (fireResult N r t) (fires_ctx_self N r t) with
    | Exists.intro u (Exists.intro s' (And.intro hlu (And.intro hfs hrs'))) =>
      refine Exists.intro (fireResult N r t, s') (And.intro ?_ hrs')
      exact mem_nextChildren_iff.mpr (Exists.intro u (And.intro hlu (And.intro (fires_ctx_self N r t) hfs)))
  have hbwd : forall t : Fin k, Exists fun p : Prod (MS d) (MS d) =>
      Membership.mem (nextChildren N t s r) p /\ ResourceBisimilar N p.1 p.2 := by
    intro t
    match hrb.2 s r hrs t (fireResult N s t) (fires_ctx_self N s t) with
    | Exists.intro u (Exists.intro r' (And.intro hlu (And.intro hfr hrs'))) =>
      refine Exists.intro (fireResult N s t, r') (And.intro ?_ (resourceBisimilar_symm hrs'))
      exact mem_nextChildren_iff.mpr (Exists.intro u (And.intro hlu (And.intro (fires_ctx_self N s t) hfr)))
  let fwdFn : Fin k -> Prod (MS d) (MS d) := fun t => Classical.choose (hfwd t)
  let bwdFn : Fin k -> Prod (MS d) (MS d) := fun t => Classical.choose (hbwd t)
  refine Exists.intro
    { fwd := fwdFn
      bwd := bwdFn
      fwd_mem := fun t => (Classical.choose_spec (hfwd t)).1
      bwd_mem := fun t => (Classical.choose_spec (hbwd t)).1 } ?_
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  . match List.mem_map.mp hp1 with
    | Exists.intro t (And.intro _ heq) =>
      rw [<- heq]
      exact (Classical.choose_spec (hfwd t)).2
  . match List.mem_map.mp hp2 with
    | Exists.intro t (And.intro _ heq) =>
      rw [<- heq]
      exact (Classical.choose_spec (hbwd t)).2

/-- `Claim 2(2)` (`Claim 4.2(2)`, stratified form): if `r simeq_{m+1} s` and `not (r simeq_{m+2} s)`,
    then EVERY `ExpandChoice` produces a child `(r', s')` with `not (r' simeq_{m+1} s')`. -/
theorem claim4_2_2_expand_drops_strat {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) {m : Nat} {r s : MS d}
    (hfail : Not (StratResBisim N (m + 2) r s)) (c : ExpandChoice N r s) :
    Exists fun p : Prod (MS d) (MS d) =>
      Membership.mem c.children p /\ Not (StratResBisim N (m + 1) p.1 p.2) := by
  refine Classical.byContradiction fun hnone => hfail ?_
  have hall : forall p : Prod (MS d) (MS d),
      Membership.mem c.children p -> StratResBisim N (m + 1) p.1 p.2 := fun p hp =>
    Classical.byContradiction fun hf => hnone (Exists.intro p (And.intro hp hf))
  constructor
  . intro t r' hf
    have hmem : Membership.mem (nextChildren N t r s) (c.fwd t) := c.fwd_mem t
    match mem_nextChildren_iff.mp hmem with
    | Exists.intro u (And.intro hlu (And.intro hfr hfs)) =>
      have hr' := fires_ctx_self_eq hf
      have hrt := fires_ctx_self_eq hfr
      rw [hr', <- hrt]
      refine Exists.intro u (Exists.intro (c.fwd t).2 (And.intro hlu (And.intro hfs ?_)))
      exact hall (c.fwd t) (List.mem_append.mpr (Or.inl (List.mem_map.mpr
        (Exists.intro t (And.intro (List.mem_finRange t) rfl)))))
  . intro t s' hf
    have hmem : Membership.mem (nextChildren N t s r) (c.bwd t) := c.bwd_mem t
    match mem_nextChildren_iff.mp hmem with
    | Exists.intro u (And.intro hlu (And.intro hfs hfr)) =>
      have hs' := fires_ctx_self_eq hf
      have hst := fires_ctx_self_eq hfs
      rw [hs', <- hst]
      refine Exists.intro u (Exists.intro (c.bwd t).2 (And.intro hlu (And.intro hfr ?_)))
      exact hall (c.bwd t) (List.mem_append.mpr (Or.inr (List.mem_map.mpr
        (Exists.intro t (And.intro (List.mem_finRange t) rfl)))))

/-- `Claim 2(2)` (`Claim 4.2(2)`, `eqLev` form): when `eqLev(r, s) = m + 1`, every `EXPAND` choice
    yields a child `(r', s')` with strictly smaller `eqLev(r', s') < eqLev(r, s)`. -/
theorem claim4_2_2_expand_drops_eqLev {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) {m : Nat} {r s : MS d}
    (heql : eqLev N r s = EqLevVal.finite (m + 1)) (c : ExpandChoice N r s) :
    Exists fun p : Prod (MS d) (MS d) =>
      Membership.mem c.children p /\ EqLevVal.lt (eqLev N p.1 p.2) (eqLev N r s) := by
  have hspec := eqLev_spec N r s
  rw [heql] at hspec
  match claim4_2_2_expand_drops_strat N hspec.2 c with
  | Exists.intro p (And.intro hp hfail) =>
    refine Exists.intro p (And.intro hp ?_)
    have hp_spec := eqLev_spec N p.1 p.2
    rw [heql]
    cases hpv : eqLev N p.1 p.2 with
    | omega =>
        rw [hpv] at hp_spec
        exact False.elim (hfail (hp_spec (m + 1)))
    | finite j =>
        rw [hpv] at hp_spec
        by_cases hlt : j < m + 1
        . exact hlt
        . have hge : m + 1 <= j := by omega
          exact False.elim (hfail (stratResBisim_antitone hge hp_spec.1))

/-! ## Section 2: The `REDUCE` Rule and Equivalence-Level Preservation (`Claim 4.3`) -/

/-- Ancestor candidates `(r', s') in anc` satisfying `(r', s') <= (r, s)` for `REDUCE`. -/
def reduceCandidates {d : Nat} (anc : List (Prod (MS d) (MS d)))
    (cur : Prod (MS d) (MS d)) : List (Prod (MS d) (MS d)) :=
  anc.filter (fun p => msPairLeB p cur)

/-- Membership characterization for `reduceCandidates`. -/
theorem mem_reduceCandidates_iff {d : Nat} {anc : List (Prod (MS d) (MS d))}
    {cur p : Prod (MS d) (MS d)} :
    Membership.mem (reduceCandidates anc cur) p <->
      Membership.mem anc p /\ msPairLe p cur := by
  simp only [reduceCandidates, List.mem_filter, msPairLeB_eq_true_iff]

/-- The single child `(rbar, sbar)` produced by applying `REDUCE` to `cur = (r, s)` using
    ancestor `anc = (r', s')`. -/
def reducePair {d : Nat} (anc cur : Prod (MS d) (MS d)) : Prod (MS d) (MS d) :=
  if msLtCLB anc.1 anc.2 then
    (cur.1, msAdd (msSub cur.2 anc.2) anc.1)
  else
    (msAdd (msSub cur.1 anc.1) anc.2, cur.2)

/-- `Claim 3(1)` (`Claim 4.3(1)`): `REDUCE` strictly decreases `r + s` in `msLtCL` (`<_{cl}`). -/
theorem claim4_3_1_reduce_lt_cl {d : Nat} {anc cur : Prod (MS d) (MS d)}
    (hne : Ne anc.1 anc.2) (hle : msPairLe anc cur) :
    msLtCL (msAdd (reducePair anc cur).1 (reducePair anc cur).2) (msAdd cur.1 cur.2) := by
  dsimp only [reducePair]
  by_cases hlt : msLtCL anc.1 anc.2
  . have hb : msLtCLB anc.1 anc.2 = true := msLtCLB_eq_true_iff.mpr hlt
    simp only [hb, ite_true]
    exact msLtCL_add_left cur.1 (msLtCL_reduce_step hle.2 hlt)
  . have hb : msLtCLB anc.1 anc.2 = false := by
      cases hbc : msLtCLB anc.1 anc.2
      . rfl
      . exact False.elim (hlt (msLtCLB_eq_true_iff.mp hbc))
    simp only [hb, Bool.false_eq_true, ite_false]
    have hgt : msLtCL anc.2 anc.1 := by
      rcases msLtCL_trichotomy anc.1 anc.2 with h1 | he | h2
      . exact False.elim (hlt h1)
      . exact False.elim (hne he)
      . exact h2
    exact msLtCL_add_right cur.2 (msLtCL_reduce_step hle.1 hgt)

/-- Transitivity of `msLtCL` along a non-empty chain of `REDUCE`-decreasing steps. -/
theorem reduce_chain_lt_cl {d : Nat} :
    (xs : List (Prod (MS d) (MS d))) -> (start cur : Prod (MS d) (MS d)) ->
      (forall i : Nat, (hi : i + 1 < (start :: xs ++ [cur]).length) ->
        msLtCL (msAdd ((start :: xs ++ [cur])[i + 1]).1 ((start :: xs ++ [cur])[i + 1]).2)
               (msAdd ((start :: xs ++ [cur])[i]'(by omega)).1
                      ((start :: xs ++ [cur])[i]'(by omega)).2)) ->
      msLtCL (msAdd cur.1 cur.2) (msAdd start.1 start.2)
  | [], start, cur, h => by
      have h0 := h 0 (by simp)
      simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero] at h0
      exact h0
  | x :: rest, start, cur, h => by
      have hfirst : msLtCL (msAdd x.1 x.2) (msAdd start.1 start.2) := by
        have h0 := h 0 (by simp)
        simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h0
        exact h0
      have htail : msLtCL (msAdd cur.1 cur.2) (msAdd x.1 x.2) := by
        refine reduce_chain_lt_cl rest x cur ?_
        intro i hi
        have hs := h (i + 1) (by simp only [List.cons_append, List.length_cons] at hi |-; omega)
        simp only [List.cons_append, List.getElem_cons_succ] at hs |-
        exact hs
      exact msLtCL_trans htail hfirst

/-- `Claim 3(2)` (`Claim 4.3(2)`): if `start <= cur`, a non-empty chain from `start` to `cur`
    cannot consist solely of strict `msLtCL`-decreasing (`REDUCE`) steps. -/
theorem claim4_3_2_not_all_reduce {d : Nat} (start cur : Prod (MS d) (MS d))
    (hle : msPairLe start cur) (xs : List (Prod (MS d) (MS d))) :
    Not (forall i : Nat, (hi : i + 1 < (start :: xs ++ [cur]).length) ->
      msLtCL (msAdd ((start :: xs ++ [cur])[i + 1]).1 ((start :: xs ++ [cur])[i + 1]).2)
             (msAdd ((start :: xs ++ [cur])[i]'(by omega)).1
                    ((start :: xs ++ [cur])[i]'(by omega)).2)) := by
  intro hall
  have hlt := reduce_chain_lt_cl xs start cur hall
  have hle_sum : msLe (msAdd start.1 start.2) (msAdd cur.1 cur.2) := msAdd_le_add hle.1 hle.2
  rcases msLeCL_of_le hle_sum with heq | hgt
  . rw [heq] at hlt
    exact msLtCL_irrefl _ hlt
  . exact msLtCL_irrefl _ (msLtCL_trans hlt hgt)

/-- `Claim 3(3)` (`Claim 4.3(3)`): `REDUCE` preserves `ResourceBisimilar`. -/
theorem claim4_3_3_reduce_preserves_rbisim {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    {anc cur : Prod (MS d) (MS d)} (hle : msPairLe anc cur)
    (hanc : ResourceBisimilar N anc.1 anc.2) (hcur : ResourceBisimilar N cur.1 cur.2) :
    ResourceBisimilar N (reducePair anc cur).1 (reducePair anc cur).2 := by
  dsimp only [reducePair]
  split
  . have hcong := resourceBisimilar_add_compat (msSub cur.2 anc.2) hanc
    rw [msAdd_comm anc.1 (msSub cur.2 anc.2), msAdd_comm anc.2 (msSub cur.2 anc.2),
        msSub_add_eq_of_le hle.2] at hcong
    exact resourceBisimilar_trans hcur (resourceBisimilar_symm hcong)
  . have hcong := resourceBisimilar_add_compat (msSub cur.1 anc.1) hanc
    rw [msAdd_comm anc.1 (msSub cur.1 anc.1), msAdd_comm anc.2 (msSub cur.1 anc.1),
        msSub_add_eq_of_le hle.1] at hcong
    exact resourceBisimilar_trans (resourceBisimilar_symm hcong) hcur

/-- `Claim 3(4)` (`Claim 4.3(4)`, stratified choice-free form): if `cur` has level `m` (`cur.1 simeq_m cur.2`
    and `not (cur.1 simeq_{m+1} cur.2)`) and `anc.1 simeq_{m+1} anc.2`, then `reducePair anc cur`
    has the exact same level `m`. -/
theorem claim4_3_4_reduce_preserves_strat {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    {m : Nat} {anc cur : Prod (MS d) (MS d)} (hle : msPairLe anc cur)
    (hcur0 : StratResBisim N m cur.1 cur.2) (hcur1 : Not (StratResBisim N (m + 1) cur.1 cur.2))
    (hanc1 : StratResBisim N (m + 1) anc.1 anc.2) :
    StratResBisim N m (reducePair anc cur).1 (reducePair anc cur).2 /\
    Not (StratResBisim N (m + 1) (reducePair anc cur).1 (reducePair anc cur).2) := by
  dsimp only [reducePair]
  split
  . have hcong := stratResBisim_add_compat N (m + 1) (msSub cur.2 anc.2) hanc1
    rw [msAdd_comm anc.1 (msSub cur.2 anc.2), msAdd_comm anc.2 (msSub cur.2 anc.2),
        msSub_add_eq_of_le hle.2] at hcong
    exact stratResBisim_triangle hcur0 hcur1 (stratResBisim_symm (m + 1) hcong)
  . have hcong := stratResBisim_add_compat N (m + 1) (msSub cur.1 anc.1) hanc1
    rw [msAdd_comm anc.1 (msSub cur.1 anc.1), msAdd_comm anc.2 (msSub cur.1 anc.1),
        msSub_add_eq_of_le hle.1] at hcong
    have htri := stratResBisim_triangle (stratResBisim_symm m hcur0)
      (fun h => hcur1 (stratResBisim_symm (m + 1) h)) hcong
    exact And.intro (stratResBisim_symm m htri.1) (fun h => htri.2 (stratResBisim_symm (m + 1) h))

/-- `Claim 3(4)` (`Claim 4.3(4)`, `eqLev` form): `eqLev(cur) < eqLev(anc)` implies
    `eqLev(reducePair anc cur) = eqLev(cur)`. -/
theorem claim4_3_4_reduce_preserves_eqLev {d k : Nat} {Act : Type} (N : PetriNet d k Act)
    {anc cur : Prod (MS d) (MS d)} (hle : msPairLe anc cur)
    (hlt : EqLevVal.lt (eqLev N cur.1 cur.2) (eqLev N anc.1 anc.2)) :
    eqLev N (reducePair anc cur).1 (reducePair anc cur).2 = eqLev N cur.1 cur.2 := by
  cases ha : eqLev N anc.1 anc.2 with
  | omega =>
      have hspec := eqLev_spec N anc.1 anc.2
      rw [ha] at hspec
      cases hc : eqLev N cur.1 cur.2 with
      | omega => rw [ha, hc] at hlt; exact False.elim hlt
      | finite m =>
          have hcur := eqLev_spec N cur.1 cur.2
          rw [hc] at hcur
          have hres := claim4_3_4_reduce_preserves_strat N hle hcur.1 hcur.2 (hspec (m + 1))
          exact isEqLev_unique (v2 := EqLevVal.finite m) (eqLev_spec N _ _) hres
  | finite j =>
      cases hc : eqLev N cur.1 cur.2 with
      | omega => rw [hc] at hlt; exact False.elim hlt
      | finite m =>
          rw [ha, hc] at hlt
          have hanc := eqLev_spec N anc.1 anc.2
          have hcur := eqLev_spec N cur.1 cur.2
          rw [ha] at hanc; rw [hc] at hcur
          have h1 : StratResBisim N (m + 1) anc.1 anc.2 :=
            stratResBisim_antitone hlt hanc.1
          have hres := claim4_3_4_reduce_preserves_strat N hle hcur.1 hcur.2 h1
          exact isEqLev_unique (v2 := EqLevVal.finite m) (eqLev_spec N _ _) hres

/-! ## Section 3: `ALG` Path State, Constructive `WellFounded` Termination, and `Theorem 4.4` -/

/-- State along a branch of an `ALG` proof tree: current pair `cur` and chronological ancestor log
    `(anc_pair, wasExpand)`. -/
structure ALGState (d : Nat) : Type where
  -- Current node label `(r, s)`.
  cur : Prod (MS d) (MS d)
  -- Chronological list of strict ancestors `(label, isExpandStep)`.
  history : List (Prod (Prod (MS d) (MS d)) Bool)

/-- Root state of `ALG` for input pair `(r0, s0)`. -/
def rootALGState {d : Nat} (r0 s0 : MS d) : ALGState d :=
  { cur := (r0, s0), history := [] }

/-- All strict ancestor pairs on the path from the root. -/
def ALGState.allAnc {d : Nat} (st : ALGState d) : List (Prod (MS d) (MS d)) :=
  st.history.map Prod.fst

/-- Chronological list of strict ancestor pairs where `EXPAND` was applied. -/
def ALGState.expAnc {d : Nat} (st : ALGState d) : List (Prod (MS d) (MS d)) :=
  (st.history.filter Prod.snd).map Prod.fst

/-- Branch invariant maintained at every node of every valid `ALG` computation tree. -/
def PathInv {d : Nat} (st : ALGState d) : Prop :=
  (forall e : Prod (Prod (MS d) (MS d)) Bool, Membership.mem st.history e -> Ne e.1.1 e.1.2) /\
  Not (HasGoodPair (msPairLe (d := d)) st.expAnc)

/-- Root state satisfies `PathInv`. -/
theorem rootALGState_pathInv {d : Nat} (r0 s0 : MS d) : PathInv (rootALGState r0 s0) :=
  And.intro (fun _ h => by simp [rootALGState] at h) (fun h => h)

/-- Step state after applying `REDUCE` at `st` using ancestor `anc`. -/
def ALGState.stepReduce {d : Nat} (st : ALGState d) (anc : Prod (MS d) (MS d)) : ALGState d :=
  { cur := reducePair anc st.cur, history := st.history ++ [(st.cur, false)] }

/-- Step state after applying `EXPAND` at `st` descending to child `ch`. -/
def ALGState.stepExpand {d : Nat} (st : ALGState d) (ch : Prod (MS d) (MS d)) : ALGState d :=
  { cur := ch, history := st.history ++ [(st.cur, true)] }


/-- Membership in `st.allAnc` unfolds to existence of a logged step with matching pair. -/
theorem mem_allAnc_iff {d : Nat} {st : ALGState d} {p : Prod (MS d) (MS d)} :
    Membership.mem st.allAnc p <->
      Exists fun b : Bool => Membership.mem st.history (p, b) := by
  simp only [ALGState.allAnc, List.mem_map]
  constructor
  . intro h
    match h with
    | Exists.intro e (And.intro hmem heq) =>
        rw [<- heq]
        exact Exists.intro e.2 hmem
  . intro h
    match h with
    | Exists.intro b hmem =>
        exact Exists.intro (p, b) (And.intro hmem rfl)

/-- Every pair in `st.expAnc` also belongs to `st.allAnc`. -/
theorem expAnc_sub_allAnc {d : Nat} {st : ALGState d} {p : Prod (MS d) (MS d)}
    (hmem : Membership.mem st.expAnc p) : Membership.mem st.allAnc p := by
  simp only [ALGState.expAnc, List.mem_map, List.mem_filter] at hmem
  match hmem with
  | Exists.intro e (And.intro (And.intro hm _) heq) =>
      rw [<- heq]
      exact mem_allAnc_iff.mpr (Exists.intro e.2 hm)

/-- Applying `REDUCE` leaves the `EXPAND`-ancestor list `expAnc` unchanged. -/
theorem stepReduce_expAnc {d : Nat} (st : ALGState d) (anc : Prod (MS d) (MS d)) :
    (st.stepReduce anc).expAnc = st.expAnc := by
  simp [ALGState.stepReduce, ALGState.expAnc, List.filter_append]

/-- Applying `EXPAND` appends `st.cur` to the `EXPAND`-ancestor list `expAnc`. -/
theorem stepExpand_expAnc {d : Nat} (st : ALGState d) (ch : Prod (MS d) (MS d)) :
    (st.stepExpand ch).expAnc = st.expAnc ++ [st.cur] := by
  simp [ALGState.stepExpand, ALGState.expAnc, List.filter_append]

/-- `PathInv` is preserved by `REDUCE` when `st.cur.1 != st.cur.2`. -/
theorem stepReduce_pathInv {d : Nat} {st : ALGState d}
    (hinv : PathInv st) (hne : Ne st.cur.1 st.cur.2) (anc : Prod (MS d) (MS d)) :
    PathInv (st.stepReduce anc) := by
  constructor
  . intro e hmem
    simp only [ALGState.stepReduce, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hold | heq
    . exact hinv.1 e hold
    . rw [heq]; exact hne
  . rw [stepReduce_expAnc]
    exact hinv.2

/-- When `reduceCandidates st.allAnc st.cur = []`, appending `st.cur` to `st.expAnc` keeps no good pair. -/
theorem stepExpand_no_goodPair {d : Nat} {st : ALGState d}
    (hinv : PathInv st) (hnone : reduceCandidates st.allAnc st.cur = []) :
    Not (HasGoodPair (msPairLe (d := d)) (st.expAnc ++ [st.cur])) := by
  refine not_hasGoodPair_append_singleton hinv.2 fun a ha hle => ?_
  have hcand : Membership.mem (reduceCandidates st.allAnc st.cur) a :=
    mem_reduceCandidates_iff.mpr (And.intro (expAnc_sub_allAnc ha) hle)
  rw [hnone] at hcand
  exact List.not_mem_nil hcand

/-- `PathInv` is preserved by `EXPAND` when `st.cur.1 != st.cur.2` and `REDUCE` is inapplicable. -/
theorem stepExpand_pathInv {d : Nat} {st : ALGState d}
    (hinv : PathInv st) (hne : Ne st.cur.1 st.cur.2)
    (hnone : reduceCandidates st.allAnc st.cur = []) (ch : Prod (MS d) (MS d)) :
    PathInv (st.stepExpand ch) := by
  constructor
  . intro e hmem
    simp only [ALGState.stepExpand, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hold | heq
    . exact hinv.1 e hold
    . rw [heq]; exact hne
  . rw [stepExpand_expAnc]
    exact stepExpand_no_goodPair hinv hnone

/-- Termination key `(st.expAnc, st.cur.1 + st.cur.2)` for `ALGState`. -/
def algKey {d : Nat} (st : ALGState d) : Prod (List (Prod (MS d) (MS d))) (MS d) :=
  (st.expAnc, msAdd st.cur.1 st.cur.2)

/-- Strict step relation on `ALGState` ordering `EXPAND` by `BadStep msPairLe` and `REDUCE` by `msLtCL`. -/
def algStepRel (d : Nat) : ALGState d -> ALGState d -> Prop :=
  fun nxt cur =>
    Prod.Lex (BadStep (msPairLe (d := d))) (msLtCL (d := d)) (algKey nxt) (algKey cur)

/-- Restriction of `algStepRel` to states satisfying `PathInv`. -/
def algStateRel (d : Nat) : Subtype (PathInv (d := d)) -> Subtype (PathInv (d := d)) -> Prop :=
  fun nxt cur => algStepRel d nxt.1 cur.1

/-- Constructive well-foundedness of `algStateRel` via `Prod.lex` (`dickson_msPairLe_wf` + `msLtCL_wf`),
    without classical Koenig's lemma (`[LomazovaBJ22-P2-2]`). -/
theorem algStateRel_wf (d : Nat) : WellFounded (algStateRel d) :=
  InvImage.wf (fun s : Subtype (PathInv (d := d)) => algKey s.1)
    (Prod.lex (WellFoundedRelation.mk (BadStep (msPairLe (d := d))) (dickson_msPairLe_wf d))
      (WellFoundedRelation.mk (msLtCL (d := d)) msLtCL_wf)).wf

/-- `REDUCE` strictly decreases `algStepRel`. -/
theorem stepReduce_algMeasure {d : Nat} {st : ALGState d}
    (hinv : PathInv st) {anc : Prod (MS d) (MS d)}
    (hcand : Membership.mem (reduceCandidates st.allAnc st.cur) anc) :
    algStepRel d (st.stepReduce anc) st := by
  have hmem_anc := (mem_reduceCandidates_iff.mp hcand).1
  have hle := (mem_reduceCandidates_iff.mp hcand).2
  match mem_allAnc_iff.mp hmem_anc with
  | Exists.intro b hb =>
      have hne : Ne anc.1 anc.2 := hinv.1 (anc, b) hb
      have hlt : msLtCL (msAdd (reducePair anc st.cur).1 (reducePair anc st.cur).2)
          (msAdd st.cur.1 st.cur.2) := claim4_3_1_reduce_lt_cl hne hle
      dsimp only [algStepRel, algKey]
      rw [stepReduce_expAnc]
      exact Prod.Lex.right st.expAnc hlt

/-- `EXPAND` strictly decreases `algStepRel` when `REDUCE` is inapplicable. -/
theorem stepExpand_algMeasure {d : Nat} {st : ALGState d}
    (hinv : PathInv st) (hnone : reduceCandidates st.allAnc st.cur = [])
    (ch : Prod (MS d) (MS d)) :
    algStepRel d (st.stepExpand ch) st := by
  have hbad : Not (HasGoodPair (msPairLe (d := d)) (st.expAnc ++ [st.cur])) :=
    stepExpand_no_goodPair hinv hnone
  have hstep : BadStep (msPairLe (d := d)) (st.stepExpand ch).expAnc st.expAnc := by
    rw [stepExpand_expAnc]
    exact And.intro hbad (Exists.intro st.cur rfl)
  exact Prod.Lex.left _ _ hstep

/-- One legal `ALG` transition step between `ALGState` nodes. -/
def ValidALGStateStep {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (st nxt : ALGState d) : Prop :=
  Ne st.cur.1 st.cur.2 /\
  StratResBisim N 1 st.cur.1 st.cur.2 /\
  ((Exists fun anc : Prod (MS d) (MS d) =>
      Membership.mem (reduceCandidates st.allAnc st.cur) anc /\ nxt = st.stepReduce anc) \/
   (reduceCandidates st.allAnc st.cur = [] /\
    Exists fun c : ExpandChoice N st.cur.1 st.cur.2 =>
      Exists fun ch : Prod (MS d) (MS d) =>
        Membership.mem c.children ch /\ nxt = st.stepExpand ch))

/-- Every `ValidALGStateStep` preserves `PathInv` and strictly descends in `algStepRel`. -/
theorem validALGStateStep_pathInv_measure {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {st nxt : ALGState d}
    (hinv : PathInv st) (hstep : ValidALGStateStep N st nxt) :
    PathInv nxt /\ algStepRel d nxt st := by
  match hstep with
  | And.intro hne (And.intro _ hmove) =>
    rcases hmove with hred | hexp
    . match hred with
      | Exists.intro anc (And.intro hcand heq) =>
          rw [heq]
          exact And.intro (stepReduce_pathInv hinv hne anc) (stepReduce_algMeasure hinv hcand)
    . match hexp with
      | And.intro hnone (Exists.intro _ (Exists.intro ch (And.intro _ heq))) =>
          rw [heq]
          exact And.intro (stepExpand_pathInv hinv hne hnone ch) (stepExpand_algMeasure hinv hnone ch)

/-- Finite pool of all possible `EXPAND` child pairs across all transitions `t : Fin k`. -/
def algExpandPool {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r s : MS d) : List (Prod (MS d) (MS d)) :=
  (List.finRange k).flatMap (fun t => nextChildren N t r s ++ nextChildren N t s r)

/-- Every child in any `ExpandChoice` belongs to `algExpandPool`. -/
theorem mem_algExpandPool_of_expandChoice {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {r s : MS d} (c : ExpandChoice N r s)
    {ch : Prod (MS d) (MS d)} (hmem : Membership.mem c.children ch) :
    Membership.mem (algExpandPool N r s) ch := by
  simp only [ExpandChoice.children, List.mem_append, List.mem_map, List.mem_finRange] at hmem
  simp only [algExpandPool, List.mem_flatMap, List.mem_finRange, List.mem_append]
  rcases hmem with hfwd | hbwd
  . match hfwd with
    | Exists.intro t (And.intro _ heq) =>
        rw [<- heq]
        exact Exists.intro t (And.intro trivial (Or.inl (c.fwd_mem t)))
  . match hbwd with
    | Exists.intro t (And.intro _ heq) =>
        rw [<- heq]
        exact Exists.intro t (And.intro trivial (Or.inr (c.bwd_mem t)))

/-- Finite list of all successor states `(nxt, hinv_nxt)` reachable in one `ALG` step from `s`. -/
def algSubtypeChildren {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (s : Subtype (PathInv (d := d))) :
    List (Subtype (PathInv (d := d))) :=
  let st := s.1
  if heq : st.cur.1 = st.cur.2 then []
  else if !(stratResBisimB N 1 st.cur.1 st.cur.2) then []
  else match hrc : reduceCandidates st.allAnc st.cur with
  | anc :: rest =>
      (anc :: rest).map fun a => Subtype.mk (st.stepReduce a) (stepReduce_pathInv s.2 heq a)
  | [] =>
      (algExpandPool N st.cur.1 st.cur.2).map fun ch =>
        Subtype.mk (st.stepExpand ch) (stepExpand_pathInv s.2 heq hrc ch)

/-- Every element in `algSubtypeChildren N s` is strictly below `s` in `algStateRel d`. -/
theorem algSubtypeChildren_rel {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) {s c : Subtype (PathInv (d := d))}
    (hmem : Membership.mem (algSubtypeChildren N s) c) :
    algStateRel d c s := by
  dsimp only [algSubtypeChildren] at hmem
  split at hmem
  . exact False.elim (List.not_mem_nil hmem)
  . split at hmem
    . exact False.elim (List.not_mem_nil hmem)
    . split at hmem
      . rename_i anc rest hrc
        rw [List.mem_map] at hmem
        match hmem with
        | Exists.intro a (And.intro ha hce) =>
            rw [<- hce]
            have hcand : Membership.mem (reduceCandidates s.1.allAnc s.1.cur) a := by
              rw [hrc]; exact ha
            exact stepReduce_algMeasure s.2 hcand
      . rename_i hrc
        rw [List.mem_map] at hmem
        match hmem with
        | Exists.intro ch (And.intro _ hce) =>
            rw [<- hce]
            exact stepExpand_algMeasure s.2 hrc ch

/-- Every `ValidALGStateStep` appears in `algSubtypeChildren`. -/
theorem validALGStateStep_mem_algSubtypeChildren {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {s : Subtype (PathInv (d := d))} {nxt : ALGState d}
    (hstep : ValidALGStateStep N s.1 nxt) :
    Exists fun hinv_nxt : PathInv nxt =>
      Membership.mem (algSubtypeChildren N s) (Subtype.mk nxt hinv_nxt) := by
  have hinv_nxt := (validALGStateStep_pathInv_measure s.2 hstep).1
  refine Exists.intro hinv_nxt ?_
  match hstep with
  | And.intro hne (And.intro hsb hmove) =>
    have hsbB : stratResBisimB N 1 s.1.cur.1 s.1.cur.2 = true :=
      (stratResBisimB_eq_true_iff N 1 s.1.cur.1 s.1.cur.2).mpr hsb
    dsimp only [algSubtypeChildren]
    split
    . rename_i heq; exact False.elim (hne heq)
    . split
      . rename_i hneg; rw [hsbB] at hneg; simp at hneg
      . split
        . rename_i anc0 rest hrc
          rcases hmove with hred | hexp
          . match hred with
            | Exists.intro anc (And.intro hcand heq) =>
                rw [hrc] at hcand
                rw [List.mem_map]
                refine Exists.intro anc (And.intro hcand ?_)
                exact Subtype.ext heq.symm
          . rw [hexp.1] at hrc; contradiction
        . rename_i hrc
          rcases hmove with hred | hexp
          . match hred with
            | Exists.intro anc (And.intro hcand _) =>
                rw [hrc] at hcand; exact False.elim (List.not_mem_nil hcand)
          . match hexp with
            | And.intro _ (Exists.intro c (Exists.intro ch (And.intro hch heq))) =>
                rw [List.mem_map]
                refine Exists.intro ch (And.intro (mem_algExpandPool_of_expandChoice c hch) ?_)
                exact Subtype.ext heq.symm

/-- Every `s : Subtype PathInv` is accessible under the finite-branching `algSubtypeChildren` relation. -/
theorem algSubtypeChildren_acc {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (s : Subtype (PathInv (d := d))) :
    Acc (fun c p => Membership.mem (algSubtypeChildren N p) c) s :=
  Subrelation.accessible (fun h => algSubtypeChildren_rel N h) ((algStateRel_wf d).apply s)

/-- `Theorem 2(1)` (`Theorem 4.4(1)`, no infinite branch): no infinite `ALG` computation
    exists from any pair `(r0, s0)`. -/
theorem thm4_4_1_no_infinite_branch {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r0 s0 : MS d) :
    Not (Exists fun f : Nat -> ALGState d =>
      f 0 = rootALGState r0 s0 /\ forall n : Nat, ValidALGStateStep N (f n) (f (n + 1))) := by
  intro hex
  match hex with
  | Exists.intro f (And.intro h0 hstep) =>
      have hno := no_infinite_branch_of_acc (algSubtypeChildren N)
        (algSubtypeChildren_acc N (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0)))
      have hinv : forall n : Nat, PathInv (f n) := by
        intro n
        induction n with
        | zero => rw [h0]; exact rootALGState_pathInv r0 s0
        | succ m ih => exact (validALGStateStep_pathInv_measure ih (hstep m)).1
      refine hno (Exists.intro (fun n => Subtype.mk (f n) (hinv n)) (And.intro (Subtype.ext h0) ?_))
      intro n
      have hexm := validALGStateStep_mem_algSubtypeChildren (s := Subtype.mk (f n) (hinv n)) (hstep n)
      exact hexm.2

/-- `Theorem 2(1)` (`Theorem 4.4(1)`, bounded tree depth): every `ALG` search space from `(r0, s0)`
    has finite uniform depth bound `D : Nat`. -/
theorem thm4_4_1_bounded_depth {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r0 s0 : MS d) :
    Exists fun D : Nat =>
      BoundedDepth (algSubtypeChildren N)
        (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0)) D :=
  acc_implies_boundedDepth (algSubtypeChildren N)
    (algSubtypeChildren_acc N (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0)))

/-- Finite `ALG` computation tree (inductive representation of a completed `ALG` run). -/
inductive ALGTree (d : Nat) : Type where
  -- Successful identity leaf `(r, r)`.
  | leafSuccess : Prod (MS d) (MS d) -> ALGTree d
  -- Failed level-1 leaf `(r, s)` with `not (r simeq_1 s)`.
  | leafFail : Prod (MS d) (MS d) -> ALGTree d
  -- Single-child `REDUCE` node labeled `cur`, reducing via `anc` to `child`.
  | reduceNode : Prod (MS d) (MS d) -> Prod (MS d) (MS d) -> ALGTree d -> ALGTree d
  -- Multi-child `EXPAND` node labeled `cur` branching to `kids`.
  | expandNode : Prod (MS d) (MS d) -> List (ALGTree d) -> ALGTree d

mutual
/-- Computable Boolean check that every leaf of an `ALGTree` is `leafSuccess`. -/
def ALGTree.isSuccessful {d : Nat} : ALGTree d -> Bool
  | ALGTree.leafSuccess _ => true
  | ALGTree.leafFail _ => false
  | ALGTree.reduceNode _ _ child => child.isSuccessful
  | ALGTree.expandNode _ kids => algForestSuccessful kids

/-- Helper checking `isSuccessful` across all trees in a child list. -/
def algForestSuccessful {d : Nat} : List (ALGTree d) -> Bool
  | [] => true
  | hd :: tl => hd.isSuccessful && algForestSuccessful tl
end

/-- `algForestSuccessful` agrees with `List.all ALGTree.isSuccessful`. -/
theorem algForestSuccessful_eq_all {d : Nat} (ks : List (ALGTree d)) :
    algForestSuccessful ks = ks.all ALGTree.isSuccessful := by
  induction ks with
  | nil => rfl
  | cons hd tl ih => simp [algForestSuccessful, ih]

mutual
/-- Validity predicate stating that `T` follows the exact `ALG` rules starting from `st`. -/
inductive ValidALGTree {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) : ALGState d -> ALGTree d -> Prop where
  -- `leafSuccess` requires `st.cur.1 = st.cur.2`.
  | leafSuccess (st : ALGState d) :
      st.cur.1 = st.cur.2 ->
      ValidALGTree N st (ALGTree.leafSuccess st.cur)
  -- `leafFail` requires `st.cur.1 != st.cur.2` and `Not (StratResBisim N 1 st.cur.1 st.cur.2)`.
  | leafFail (st : ALGState d) :
      Ne st.cur.1 st.cur.2 ->
      Not (StratResBisim N 1 st.cur.1 st.cur.2) ->
      ValidALGTree N st (ALGTree.leafFail st.cur)
  -- `reduceNode` requires `st.cur.1 != st.cur.2`, `StratResBisim N 1`, and a valid `anc`.
  | reduceNode (st : ALGState d) (anc : Prod (MS d) (MS d)) (child : ALGTree d) :
      Ne st.cur.1 st.cur.2 ->
      StratResBisim N 1 st.cur.1 st.cur.2 ->
      Membership.mem (reduceCandidates st.allAnc st.cur) anc ->
      ValidALGTree N (st.stepReduce anc) child ->
      ValidALGTree N st (ALGTree.reduceNode st.cur anc child)
  -- `expandNode` requires `REDUCE` inapplicable and children aligned with an `ExpandChoice`.
  | expandNode (st : ALGState d) (c : ExpandChoice N st.cur.1 st.cur.2) (kids : List (ALGTree d)) :
      Ne st.cur.1 st.cur.2 ->
      StratResBisim N 1 st.cur.1 st.cur.2 ->
      reduceCandidates st.allAnc st.cur = [] ->
      ValidALGForest N st c.children kids ->
      ValidALGTree N st (ALGTree.expandNode st.cur kids)

/-- Child-list alignment predicate for `ValidALGTree.expandNode`. -/
inductive ValidALGForest {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) : ALGState d ->
    List (Prod (MS d) (MS d)) -> List (ALGTree d) -> Prop where
  -- Empty child list.
  | nil {st : ALGState d} : ValidALGForest N st [] []
  -- Cons alignment between expanded child pair `ch` and child subtree `kid`.
  | cons {st : ALGState d} {ch : Prod (MS d) (MS d)} {kid : ALGTree d}
      {chs : List (Prod (MS d) (MS d))} {kids : List (ALGTree d)} :
      ValidALGTree N (st.stepExpand ch) kid ->
      ValidALGForest N st chs kids ->
      ValidALGForest N st (ch :: chs) (kid :: kids)
end

/-- Extract validity and success of any matching child from `ValidALGForest` when all kids succeed. -/
theorem validALGForest_all_elim {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {st : ALGState d}
    {chs : List (Prod (MS d) (MS d))} {kids : List (ALGTree d)}
    (hf : ValidALGForest N st chs kids) (hall : algForestSuccessful kids = true) :
    forall ch : Prod (MS d) (MS d), Membership.mem chs ch ->
      Exists fun kid : ALGTree d => ValidALGTree N (st.stepExpand ch) kid /\ kid.isSuccessful = true :=
  match chs, kids, hf with
  | [], [], ValidALGForest.nil => fun _ hc => False.elim (List.not_mem_nil hc)
  | ch0 :: _, kid0 :: _, ValidALGForest.cons hk hf' =>
      fun x hx => by
        simp only [algForestSuccessful, Bool.and_eq_true] at hall
        simp only [List.mem_cons] at hx
        rcases hx with heq | htail
        . rw [heq]; exact Exists.intro kid0 (And.intro hk hall.1)
        . exact validALGForest_all_elim hf' hall.2 x htail

/-- Extract a failing child subtree from `ValidALGForest` when `algForestSuccessful` is `false`. -/
theorem validALGForest_not_all_elim {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {st : ALGState d}
    {chs : List (Prod (MS d) (MS d))} {kids : List (ALGTree d)}
    (hf : ValidALGForest N st chs kids) (hnot : algForestSuccessful kids = false) :
    Exists fun ch : Prod (MS d) (MS d) =>
      Membership.mem chs ch /\
      Exists fun kid : ALGTree d => ValidALGTree N (st.stepExpand ch) kid /\ kid.isSuccessful = false :=
  match chs, kids, hf with
  | [], [], ValidALGForest.nil => by simp [algForestSuccessful] at hnot
  | ch0 :: _, kid0 :: _, ValidALGForest.cons hk hf' => by
      simp only [algForestSuccessful] at hnot
      cases hkb : kid0.isSuccessful with
      | false =>
          exact Exists.intro ch0 (And.intro List.mem_cons_self (Exists.intro kid0 (And.intro hk hkb)))
      | true =>
          rw [hkb, Bool.true_and] at hnot
          match validALGForest_not_all_elim hf' hnot with
          | Exists.intro ch1 (And.intro hmem hrest) =>
              exact Exists.intro ch1 (And.intro (List.mem_cons_of_mem ch0 hmem) hrest)

mutual
/-- Presence of at least one failed leaf (`leafFail`) in an `ALGTree`. -/
def ALGTree.HasFailLeaf {d : Nat} : ALGTree d -> Prop
  | ALGTree.leafSuccess _ => False
  | ALGTree.leafFail _ => True
  | ALGTree.reduceNode _ _ child => child.HasFailLeaf
  | ALGTree.expandNode _ kids => algForestHasFailLeaf kids

/-- Helper checking whether any child tree in a list contains a `leafFail` leaf. -/
def algForestHasFailLeaf {d : Nat} : List (ALGTree d) -> Prop
  | [] => False
  | hd :: tl => hd.HasFailLeaf \/ algForestHasFailLeaf tl
end

/-- `algForestHasFailLeaf` is equivalent to existence of a child in the list with `HasFailLeaf`. -/
theorem algForestHasFailLeaf_iff {d : Nat} (ks : List (ALGTree d)) :
    algForestHasFailLeaf ks <-> Exists fun kid : ALGTree d =>
      Membership.mem ks kid /\ kid.HasFailLeaf := by
  induction ks with
  | nil =>
      constructor
      . intro h; exact False.elim h
      . intro h; match h with | Exists.intro _ (And.intro hm _) => exact False.elim (List.not_mem_nil hm)
  | cons hd tl ih =>
      simp only [algForestHasFailLeaf, ih, List.mem_cons]
      constructor
      . intro h
        match h with
        | Or.inl hhd => exact Exists.intro hd (And.intro (Or.inl rfl) hhd)
        | Or.inr (Exists.intro k (And.intro hk hfk)) =>
            exact Exists.intro k (And.intro (Or.inr hk) hfk)
      . intro h
        match h with
        | Exists.intro k (And.intro hk hfk) =>
            rcases hk with heq | hmem
            . rw [heq] at hfk; exact Or.inl hfk
            . exact Or.inr (Exists.intro k (And.intro hmem hfk))

mutual
/-- `Theorem 2(1)` (`Theorem 4.4(1)`, outcome dichotomy): every `ALGTree` is finite and
    either successful (`isSuccessful = true`) or contains a `leafFail` leaf. -/
theorem thm4_4_1_tree_dichotomy {d : Nat} (T : ALGTree d) :
    T.isSuccessful = true \/ T.HasFailLeaf :=
  match T with
  | ALGTree.leafSuccess _ => Or.inl rfl
  | ALGTree.leafFail _ => Or.inr trivial
  | ALGTree.reduceNode _ _ child => thm4_4_1_tree_dichotomy child
  | ALGTree.expandNode _ kids => thm4_4_1_list_dichotomy kids

/-- Helper for `thm4_4_1_tree_dichotomy` across child lists of `expandNode`. -/
theorem thm4_4_1_list_dichotomy {d : Nat} (ks : List (ALGTree d)) :
    algForestSuccessful ks = true \/ algForestHasFailLeaf ks :=
  match ks with
  | [] => Or.inl rfl
  | hd :: tl =>
      match thm4_4_1_tree_dichotomy hd, thm4_4_1_list_dichotomy tl with
      | Or.inl h1, Or.inl h2 => Or.inl (by simp [algForestSuccessful, h1, h2])
      | Or.inr hf, _ => Or.inr (Or.inl hf)
      | _, Or.inr hft => Or.inr (Or.inr hft)
end


/-- Every ancestor pair in `st.allAnc` is resource-bisimilar. -/
def AllAncRBisim {d k : Nat} {Act : Type} (N : PetriNet d k Act) (st : ALGState d) : Prop :=
  forall p : Prod (MS d) (MS d), Membership.mem st.allAnc p -> ResourceBisimilar N p.1 p.2

/-- Root state satisfies `AllAncRBisim`. -/
theorem rootALGState_allAncRBisim {d k : Nat} {Act : Type}
    (N : PetriNet d k Act) (r0 s0 : MS d) :
    AllAncRBisim N (rootALGState r0 s0) := by
  intro p hp
  simp [rootALGState, ALGState.allAnc] at hp

/-- Extending `st` by `REDUCE` preserves `AllAncRBisim` when `st.cur` is resource-bisimilar. -/
theorem stepReduce_allAncRBisim {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {st : ALGState d} (hanc : AllAncRBisim N st) (hcur : ResourceBisimilar N st.cur.1 st.cur.2)
    (anc : Prod (MS d) (MS d)) : AllAncRBisim N (st.stepReduce anc) := by
  intro p hp
  simp only [ALGState.stepReduce, ALGState.allAnc, List.map_append, List.map_cons, List.map_nil,
    List.mem_append, List.mem_singleton] at hp
  rcases hp with hold | heq
  . exact hanc p hold
  . rw [heq]; exact hcur

/-- Extending `st` by `EXPAND` preserves `AllAncRBisim` when `st.cur` is resource-bisimilar. -/
theorem stepExpand_allAncRBisim {d k : Nat} {Act : Type} {N : PetriNet d k Act}
    {st : ALGState d} (hanc : AllAncRBisim N st) (hcur : ResourceBisimilar N st.cur.1 st.cur.2)
    (ch : Prod (MS d) (MS d)) : AllAncRBisim N (st.stepExpand ch) := by
  intro p hp
  simp only [ALGState.stepExpand, ALGState.allAnc, List.map_append, List.map_cons, List.map_nil,
    List.mem_append, List.mem_singleton] at hp
  rcases hp with hold | heq
  . exact hanc p hold
  . rw [heq]; exact hcur

/-- Internal well-founded construction of a successful `ValidALGTree` from any bisimilar state. -/
theorem thm4_4_2_completeness_aux {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (s : Subtype (PathInv (d := d))) :
    AllAncRBisim N s.1 -> ResourceBisimilar N s.1.cur.1 s.1.cur.2 ->
    Exists fun T : ALGTree d => ValidALGTree N s.1 T /\ T.isSuccessful = true := by
  refine (algStateRel_wf d).induction
    (C := fun x : Subtype (PathInv (d := d)) =>
      AllAncRBisim N x.1 -> ResourceBisimilar N x.1.cur.1 x.1.cur.2 ->
        Exists fun T : ALGTree d => ValidALGTree N x.1 T /\ T.isSuccessful = true) s ?_
  intro u ih hanc hrb
  by_cases heq : u.1.cur.1 = u.1.cur.2
  . exact Exists.intro (ALGTree.leafSuccess u.1.cur) (And.intro (ValidALGTree.leafSuccess u.1 heq) rfl)
  . have hsb : StratResBisim N 1 u.1.cur.1 u.1.cur.2 :=
      (prop3_7_resourceBisimilar_iff_forall_strat N u.1.cur.1 u.1.cur.2).mp hrb 1
    cases hrc : reduceCandidates u.1.allAnc u.1.cur with
    | cons anc rest =>
        have hcand : Membership.mem (reduceCandidates u.1.allAnc u.1.cur) anc := by
          rw [hrc]; exact List.mem_cons_self
        have hm := mem_reduceCandidates_iff.mp hcand
        have hrb_anc : ResourceBisimilar N anc.1 anc.2 := hanc anc hm.1
        have hrb_next : ResourceBisimilar N (reducePair anc u.1.cur).1 (reducePair anc u.1.cur).2 :=
          claim4_3_3_reduce_preserves_rbisim N hm.2 hrb_anc hrb
        let unext : Subtype (PathInv (d := d)) :=
          Subtype.mk (u.1.stepReduce anc) (stepReduce_pathInv u.2 heq anc)
        have hrel : algStateRel d unext u := stepReduce_algMeasure u.2 hcand
        match ih unext hrel (stepReduce_allAncRBisim hanc hrb anc) hrb_next with
        | Exists.intro child (And.intro hval hsuc) =>
            exact Exists.intro (ALGTree.reduceNode u.1.cur anc child)
              (And.intro (ValidALGTree.reduceNode u.1 anc child heq hsb hcand hval) hsuc)
    | nil =>
        match claim4_2_1_expand_preserves_rbisim N hrb with
        | Exists.intro c hc_rb =>
            have hforest : (chs : List (Prod (MS d) (MS d))) ->
                (forall ch : Prod (MS d) (MS d), Membership.mem chs ch ->
                  ResourceBisimilar N ch.1 ch.2) ->
                Exists fun kids : List (ALGTree d) =>
                  ValidALGForest N u.1 chs kids /\ algForestSuccessful kids = true := by
              intro chs
              induction chs with
              | nil =>
                  intro _
                  exact Exists.intro [] (And.intro ValidALGForest.nil rfl)
              | cons ch0 chs0 ih_chs =>
                  intro hch_all
                  let unext0 : Subtype (PathInv (d := d)) :=
                    Subtype.mk (u.1.stepExpand ch0) (stepExpand_pathInv u.2 heq hrc ch0)
                  have hrel0 : algStateRel d unext0 u := stepExpand_algMeasure u.2 hrc ch0
                  have hrb0 : ResourceBisimilar N ch0.1 ch0.2 :=
                    hch_all ch0 List.mem_cons_self
                  match ih unext0 hrel0 (stepExpand_allAncRBisim hanc hrb ch0) hrb0 with
                  | Exists.intro k0 (And.intro hk0_val hk0_suc) =>
                      match ih_chs (fun z hz => hch_all z (List.mem_cons_of_mem ch0 hz)) with
                      | Exists.intro ks0 (And.intro hks0_val hks0_suc) =>
                          refine Exists.intro (k0 :: ks0) (And.intro
                            (ValidALGForest.cons hk0_val hks0_val) ?_)
                          simp [algForestSuccessful, hk0_suc, hks0_suc]
            match hforest c.children hc_rb with
            | Exists.intro kids (And.intro hfor_val hfor_suc) =>
                exact Exists.intro (ALGTree.expandNode u.1.cur kids)
                  (And.intro (ValidALGTree.expandNode u.1 c kids heq hsb hrc hfor_val) hfor_suc)

/-- `Theorem 2(2)` (`Theorem 4.4(2)`, completeness): if `r0 simeq s0`, there exists a valid
    successful `ALG` tree rooted at `(r0, s0)`. -/
theorem thm4_4_2_completeness {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) {r0 s0 : MS d} (hrb : ResourceBisimilar N r0 s0) :
    Exists fun T : ALGTree d => ValidALGTree N (rootALGState r0 s0) T /\ T.isSuccessful = true :=
  thm4_4_2_completeness_aux N
    (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0))
    (rootALGState_allAncRBisim N r0 s0) hrb

/-- Non-strict order `<=` on `EqLevVal`. -/
def EqLevVal.le : EqLevVal -> EqLevVal -> Prop
  | EqLevVal.finite i, EqLevVal.finite j => i <= j
  | EqLevVal.finite _, EqLevVal.omega => True
  | EqLevVal.omega, EqLevVal.finite _ => False
  | EqLevVal.omega, EqLevVal.omega => True

/-- Transitivity combining `v1 < v2` and `v2 <= v3` into `v1 < v3`. -/
theorem eqLevVal_lt_of_lt_of_le {v1 v2 v3 : EqLevVal}
    (hlt : EqLevVal.lt v1 v2) (hle : EqLevVal.le v2 v3) : EqLevVal.lt v1 v3 := by
  cases v1 with
  | omega => exact False.elim hlt
  | finite i =>
      cases v2 with
      | omega =>
          cases v3 with
          | omega => exact trivial
          | finite _ => exact False.elim hle
      | finite j =>
          cases v3 with
          | omega => exact trivial
          | finite m => exact Nat.lt_of_lt_of_le hlt hle

/-- Weakening `EqLevVal.lt` into `EqLevVal.le`. -/
theorem eqLevVal_le_of_lt {v1 v2 : EqLevVal} (hlt : EqLevVal.lt v1 v2) : EqLevVal.le v1 v2 := by
  cases v1 with
  | omega => exact False.elim hlt
  | finite i =>
      cases v2 with
      | omega => exact trivial
      | finite j => exact Nat.le_of_lt hlt

/-- Reflexivity of `EqLevVal.le`. -/
theorem eqLevVal_le_refl (v : EqLevVal) : EqLevVal.le v v := by
  cases v with
  | omega => exact trivial
  | finite _ => exact Nat.le_refl _

/-- Soundness branch invariant along any branch starting from a non-bisimilar pair:
    `eqLev(cur)` is finite, and every ancestor `e` either has strictly larger `eqLev`
    or sits at the start of a pure-`REDUCE` suffix with strictly larger `msAdd`. -/
def AncLevelInv {d k : Nat} {Act : Type} (N : PetriNet d k Act) (st : ALGState d) : Prop :=
  (match eqLev N st.cur.1 st.cur.2 with | EqLevVal.omega => False | EqLevVal.finite _ => True) /\
  forall e : Prod (Prod (MS d) (MS d)) Bool, Membership.mem st.history e ->
    EqLevVal.le (eqLev N st.cur.1 st.cur.2) (eqLev N e.1.1 e.1.2) /\
    (EqLevVal.lt (eqLev N st.cur.1 st.cur.2) (eqLev N e.1.1 e.1.2) \/
     msLtCL (msAdd st.cur.1 st.cur.2) (msAdd e.1.1 e.1.2))

/-- Internal well-founded contradiction showing no valid successful `ALGTree` satisfies `AncLevelInv`. -/
theorem thm4_4_2_soundness_aux {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (s : Subtype (PathInv (d := d))) :
    AncLevelInv N s.1 ->
    forall T : ALGTree d, ValidALGTree N s.1 T -> T.isSuccessful = true -> False := by
  refine (algStateRel_wf d).induction
    (C := fun x : Subtype (PathInv (d := d)) =>
      AncLevelInv N x.1 -> forall T : ALGTree d, ValidALGTree N x.1 T -> T.isSuccessful = true -> False) s ?_
  intro u ih hanc T hval hsuc
  cases hval with
  | leafSuccess _ heq =>
      have hrb : ResourceBisimilar N u.1.cur.1 u.1.cur.2 := by
        rw [heq]; exact resourceBisimilar_refl N u.1.cur.2
      have hom : eqLev N u.1.cur.1 u.1.cur.2 = EqLevVal.omega :=
        (eqLev_eq_omega_iff N u.1.cur.1 u.1.cur.2).mpr hrb
      have hf := hanc.1
      rw [hom] at hf
      exact hf
  | leafFail _ _ _ =>
      simp [ALGTree.isSuccessful] at hsuc
  | reduceNode _ anc child hne hsb hcand hchild =>
      have hm := mem_reduceCandidates_iff.mp hcand
      match mem_allAnc_iff.mp hm.1 with
      | Exists.intro b hmem_e =>
          have he_inv := hanc.2 (anc, b) hmem_e
          have hlt_anc : EqLevVal.lt (eqLev N u.1.cur.1 u.1.cur.2) (eqLev N anc.1 anc.2) := by
            rcases he_inv.2 with hlt | hcl
            . exact hlt
            . refine False.elim (claim4_3_2_not_all_reduce anc u.1.cur hm.2 [] fun i hi => ?_)
              cases i with
              | zero => exact hcl
              | succ _ => simp at hi; omega
          have heq_lev : eqLev N (reducePair anc u.1.cur).1 (reducePair anc u.1.cur).2 =
              eqLev N u.1.cur.1 u.1.cur.2 := claim4_3_4_reduce_preserves_eqLev N hm.2 hlt_anc
          have hcl_drop : msLtCL (msAdd (reducePair anc u.1.cur).1 (reducePair anc u.1.cur).2)
              (msAdd u.1.cur.1 u.1.cur.2) :=
            claim4_3_1_reduce_lt_cl (u.2.1 (anc, b) hmem_e) hm.2
          have hanc_next : AncLevelInv N (u.1.stepReduce anc) := by
            constructor
            . dsimp only [ALGState.stepReduce]; rw [heq_lev]; exact hanc.1
            . intro e hme
              simp only [ALGState.stepReduce, List.mem_append, List.mem_singleton] at hme
              dsimp only [ALGState.stepReduce]
              rw [heq_lev]
              rcases hme with hold | heq_e
              . have ho := hanc.2 e hold
                refine And.intro ho.1 ?_
                rcases ho.2 with hlt_e | hcl_e
                . exact Or.inl hlt_e
                . exact Or.inr (msLtCL_trans hcl_drop hcl_e)
              . rw [heq_e]
                exact And.intro (eqLevVal_le_refl _) (Or.inr hcl_drop)
          let unext : Subtype (PathInv (d := d)) :=
            Subtype.mk (u.1.stepReduce anc) (stepReduce_pathInv u.2 hne anc)
          exact ih unext (stepReduce_algMeasure u.2 hcand) hanc_next child hchild hsuc
  | expandNode _ c kids hne hsb hnone hfor =>
      have hfin_u := hanc.1
      cases heq_u : eqLev N u.1.cur.1 u.1.cur.2 with
      | omega => rw [heq_u] at hfin_u; exact False.elim hfin_u
      | finite lvl =>
          cases lvl with
          | zero =>
              have hspec := eqLev_spec N u.1.cur.1 u.1.cur.2
              rw [heq_u] at hspec
              exact hspec.2 hsb
          | succ m =>
              match claim4_2_2_expand_drops_eqLev N heq_u c with
              | Exists.intro ch (And.intro hch_mem hch_lt) =>
                  dsimp only [ALGTree.isSuccessful] at hsuc
                  match validALGForest_all_elim hfor hsuc ch hch_mem with
                  | Exists.intro kid (And.intro hkid_val hkid_suc) =>
                      have hlt_cur : EqLevVal.lt (eqLev N ch.1 ch.2)
                          (eqLev N u.1.cur.1 u.1.cur.2) := hch_lt
                      have hanc_next : AncLevelInv N (u.1.stepExpand ch) := by
                        constructor
                        . dsimp only [ALGState.stepExpand]
                          cases heq_c : eqLev N ch.1 ch.2 with
                          | omega => rw [heq_c] at hch_lt; exact False.elim hch_lt
                          | finite _ => exact trivial
                        . intro e hme
                          simp only [ALGState.stepExpand, List.mem_append, List.mem_singleton] at hme
                          dsimp only [ALGState.stepExpand]
                          rcases hme with hold | heq_e
                          . have ho := hanc.2 e hold
                            have hlt_e : EqLevVal.lt (eqLev N ch.1 ch.2) (eqLev N e.1.1 e.1.2) :=
                              eqLevVal_lt_of_lt_of_le hlt_cur ho.1
                            exact And.intro (eqLevVal_le_of_lt hlt_e) (Or.inl hlt_e)
                          . rw [heq_e]
                            exact And.intro (eqLevVal_le_of_lt hlt_cur) (Or.inl hlt_cur)
                      let unext : Subtype (PathInv (d := d)) :=
                        Subtype.mk (u.1.stepExpand ch) (stepExpand_pathInv u.2 hne hnone ch)
                      exact ih unext (stepExpand_algMeasure u.2 hnone ch) hanc_next kid hkid_val hkid_suc

/-- `Theorem 2(2)` (`Theorem 4.4(2)`, soundness): if there exists a valid successful `ALG`
    tree rooted at `(r0, s0)`, then `r0 simeq s0`. -/
theorem thm4_4_2_soundness {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) {r0 s0 : MS d} {T : ALGTree d}
    (hval : ValidALGTree N (rootALGState r0 s0) T) (hsuc : T.isSuccessful = true) :
    ResourceBisimilar N r0 s0 := by
  refine Classical.byContradiction fun hnot => ?_
  have hanc_root : AncLevelInv N (rootALGState r0 s0) := by
    constructor
    . dsimp only [rootALGState]
      cases heq : eqLev N r0 s0 with
      | omega => exact hnot ((eqLev_eq_omega_iff N r0 s0).mp heq)
      | finite _ => exact trivial
    . intro _ hm; simp [rootALGState] at hm
  exact thm4_4_2_soundness_aux N
    (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0))
    hanc_root T hval hsuc


/-- Computable extraction of a witnessing element from `xs.any p = true` without `Classical.choice`. -/
def chooseFromList {A : Type} : (xs : List A) -> (p : A -> Bool) -> xs.any p = true ->
    Subtype (fun a : A => Membership.mem xs a /\ p a = true)
  | [], _, h => False.elim (by simp at h)
  | x :: xs, p, h =>
      if hx : p x = true then
        Subtype.mk x (And.intro List.mem_cons_self hx)
      else
        have htail : xs.any p = true := by
          simp only [List.any_cons, Bool.or_eq_true] at h
          rcases h with ht | ht
          . exact False.elim (hx ht)
          . exact ht
        let res := chooseFromList xs p htail
        Subtype.mk res.1 (And.intro (List.mem_cons_of_mem x res.2.1) res.2.2)

/-- Build a successful `ValidALGForest` from any list of child pairs that individually produce trees. -/
theorem validALGForest_build_of_forall {d k : Nat} {Act : Type} [DecidableEq Act]
    {N : PetriNet d k Act} {st : ALGState d}
    (chs : List (Prod (MS d) (MS d)))
    (hall : forall ch : Prod (MS d) (MS d), Membership.mem chs ch ->
      Exists fun kid : ALGTree d => ValidALGTree N (st.stepExpand ch) kid /\ kid.isSuccessful = true) :
    Exists fun kids : List (ALGTree d) =>
      ValidALGForest N st chs kids /\ algForestSuccessful kids = true := by
  induction chs with
  | nil => exact Exists.intro [] (And.intro ValidALGForest.nil rfl)
  | cons ch0 chs0 ih =>
      match hall ch0 List.mem_cons_self, ih (fun z hz => hall z (List.mem_cons_of_mem ch0 hz)) with
      | Exists.intro k0 (And.intro hk0_val hk0_suc), Exists.intro ks0 (And.intro hks0_val hks0_suc) =>
          refine Exists.intro (k0 :: ks0) (And.intro (ValidALGForest.cons hk0_val hks0_val) ?_)
          simp [algForestSuccessful, hk0_suc, hks0_suc]

/-- Step body of the computable `WellFounded.fix` tableau decision procedure `algDecideAux`. -/
def algDecideF {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (s : Subtype (PathInv (d := d)))
    (rec : forall y : Subtype (PathInv (d := d)), algStateRel d y s -> Bool) : Bool :=
  let st := s.1
  if heq : st.cur.1 = st.cur.2 then true
  else if !(stratResBisimB N 1 st.cur.1 st.cur.2) then false
  else match hrc : reduceCandidates st.allAnc st.cur with
  | anc :: _ =>
      have hcand : Membership.mem (reduceCandidates st.allAnc st.cur) anc := by
        rw [hrc]; exact List.mem_cons_self
      rec (Subtype.mk (st.stepReduce anc) (stepReduce_pathInv s.2 heq anc))
        (stepReduce_algMeasure s.2 hcand)
  | [] =>
      (List.finRange k).all (fun t =>
        (nextChildren N t st.cur.1 st.cur.2).any (fun ch =>
          rec (Subtype.mk (st.stepExpand ch) (stepExpand_pathInv s.2 heq hrc ch))
            (stepExpand_algMeasure s.2 hrc ch)) &&
        (nextChildren N t st.cur.2 st.cur.1).any (fun ch =>
          rec (Subtype.mk (st.stepExpand ch) (stepExpand_pathInv s.2 heq hrc ch))
            (stepExpand_algMeasure s.2 hrc ch)))

/-- Constructively terminating computable `ALG` decision procedure via `WellFounded.fix`
    (`algStateRel_wf`, zero fuel bounds and zero classical Koenig's lemma). -/
def algDecideAux {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) : Subtype (PathInv (d := d)) -> Bool :=
  WellFounded.fix (algStateRel_wf d) (algDecideF N)

/-- One-step unfolding equation for `algDecideAux`. -/
theorem algDecideAux_eq {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (s : Subtype (PathInv (d := d))) :
    algDecideAux N s = algDecideF N s (fun y _ => algDecideAux N y) :=
  WellFounded.fix_eq (algStateRel_wf d) (algDecideF N) s

/-- Completeness of `algDecideAux`: if all ancestors and `s.1.cur` are resource-bisimilar,
    `algDecideAux N s = true`. -/
theorem algDecideAux_complete {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (s : Subtype (PathInv (d := d))) :
    AllAncRBisim N s.1 -> ResourceBisimilar N s.1.cur.1 s.1.cur.2 ->
    algDecideAux N s = true := by
  refine (algStateRel_wf d).induction
    (C := fun x : Subtype (PathInv (d := d)) =>
      AllAncRBisim N x.1 -> ResourceBisimilar N x.1.cur.1 x.1.cur.2 ->
        algDecideAux N x = true) s ?_
  intro u ih hanc hrb
  rw [algDecideAux_eq]
  dsimp only [algDecideF]
  split
  . rfl
  . rename_i heq
    have hsbB : stratResBisimB N 1 u.1.cur.1 u.1.cur.2 = true :=
      (stratResBisimB_eq_true_iff N 1 u.1.cur.1 u.1.cur.2).mpr
        ((prop3_7_resourceBisimilar_iff_forall_strat N u.1.cur.1 u.1.cur.2).mp hrb 1)
    split
    . rename_i hneg; rw [hsbB] at hneg; simp at hneg
    . split
      . rename_i anc _ hrc
        have hcand : Membership.mem (reduceCandidates u.1.allAnc u.1.cur) anc := by
          rw [hrc]; exact List.mem_cons_self
        have hm := mem_reduceCandidates_iff.mp hcand
        have hrb_next := claim4_3_3_reduce_preserves_rbisim N hm.2 (hanc anc hm.1) hrb
        let unext : Subtype (PathInv (d := d)) :=
          Subtype.mk (u.1.stepReduce anc) (stepReduce_pathInv u.2 heq anc)
        exact ih unext (stepReduce_algMeasure u.2 hcand)
          (stepReduce_allAncRBisim hanc hrb anc) hrb_next
      . rename_i hrc
        simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
          List.any_eq_true]
        match claim4_2_1_expand_preserves_rbisim N hrb with
        | Exists.intro c hc_rb =>
            intro t
            constructor
            . have hmem : Membership.mem c.children (c.fwd t) := by
                simp [ExpandChoice.children, List.mem_finRange]
              let unext := Subtype.mk (u.1.stepExpand (c.fwd t))
                (stepExpand_pathInv u.2 heq hrc (c.fwd t))
              exact Exists.intro (c.fwd t) (And.intro (c.fwd_mem t)
                (ih unext (stepExpand_algMeasure u.2 hrc (c.fwd t))
                  (stepExpand_allAncRBisim hanc hrb (c.fwd t)) (hc_rb (c.fwd t) hmem)))
            . have hmem : Membership.mem c.children (c.bwd t) := by
                simp [ExpandChoice.children, List.mem_finRange]
              let unext := Subtype.mk (u.1.stepExpand (c.bwd t))
                (stepExpand_pathInv u.2 heq hrc (c.bwd t))
              exact Exists.intro (c.bwd t) (And.intro (c.bwd_mem t)
                (ih unext (stepExpand_algMeasure u.2 hrc (c.bwd t))
                  (stepExpand_allAncRBisim hanc hrb (c.bwd t)) (hc_rb (c.bwd t) hmem)))

/-- Extract a successful `ValidALGTree` from `algDecideAux N s = true`. -/
theorem algDecideAux_to_validTree {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (s : Subtype (PathInv (d := d))) :
    algDecideAux N s = true ->
    Exists fun T : ALGTree d => ValidALGTree N s.1 T /\ T.isSuccessful = true := by
  refine (algStateRel_wf d).induction
    (C := fun x : Subtype (PathInv (d := d)) =>
      algDecideAux N x = true ->
        Exists fun T : ALGTree d => ValidALGTree N x.1 T /\ T.isSuccessful = true) s ?_
  intro u ih hres
  rw [algDecideAux_eq] at hres
  dsimp only [algDecideF] at hres
  split at hres
  . rename_i heq
    exact Exists.intro (ALGTree.leafSuccess u.1.cur) (And.intro (ValidALGTree.leafSuccess u.1 heq) rfl)
  . rename_i heq
    split at hres
    . exact False.elim (Bool.false_ne_true hres)
    . rename_i hneg
      have hsbB : stratResBisimB N 1 u.1.cur.1 u.1.cur.2 = true := by
        cases h : stratResBisimB N 1 u.1.cur.1 u.1.cur.2 with
        | true => rfl
        | false => exfalso; apply hneg; rw [h]; rfl
      have hsb : StratResBisim N 1 u.1.cur.1 u.1.cur.2 :=
        (stratResBisimB_eq_true_iff N 1 u.1.cur.1 u.1.cur.2).mp hsbB
      split at hres
      . rename_i anc rest hrc
        have hcand : Membership.mem (reduceCandidates u.1.allAnc u.1.cur) anc := by
          rw [hrc]; exact List.mem_cons_self
        let unext := Subtype.mk (u.1.stepReduce anc) (stepReduce_pathInv u.2 heq anc)
        have hres' : algDecideAux N unext = true := hres
        match ih unext (stepReduce_algMeasure u.2 hcand) hres' with
        | Exists.intro child (And.intro hval hsuc) =>
            exact Exists.intro (ALGTree.reduceNode u.1.cur anc child)
              (And.intro (ValidALGTree.reduceNode u.1 anc child heq hsb hcand hval) hsuc)
      . rename_i hrc
        have hfor_t : forall t : Fin k,
            ((nextChildren N t u.1.cur.1 u.1.cur.2).any (fun ch =>
              algDecideAux N (Subtype.mk (u.1.stepExpand ch)
                (stepExpand_pathInv u.2 heq hrc ch))) = true) /\
            ((nextChildren N t u.1.cur.2 u.1.cur.1).any (fun ch =>
              algDecideAux N (Subtype.mk (u.1.stepExpand ch)
                (stepExpand_pathInv u.2 heq hrc ch))) = true) := by
          intro t
          have hall := List.all_eq_true.mp hres t (List.mem_finRange t)
          exact Bool.and_eq_true _ _ |>.mp hall
        let fwdPick : (t : Fin k) -> Subtype (fun ch =>
            Membership.mem (nextChildren N t u.1.cur.1 u.1.cur.2) ch /\
            algDecideAux N (Subtype.mk (u.1.stepExpand ch)
              (stepExpand_pathInv u.2 heq hrc ch)) = true) := fun t =>
          chooseFromList (nextChildren N t u.1.cur.1 u.1.cur.2)
            (fun ch => algDecideAux N (Subtype.mk (u.1.stepExpand ch)
              (stepExpand_pathInv u.2 heq hrc ch))) (hfor_t t).1
        let bwdPick : (t : Fin k) -> Subtype (fun ch =>
            Membership.mem (nextChildren N t u.1.cur.2 u.1.cur.1) ch /\
            algDecideAux N (Subtype.mk (u.1.stepExpand ch)
              (stepExpand_pathInv u.2 heq hrc ch)) = true) := fun t =>
          chooseFromList (nextChildren N t u.1.cur.2 u.1.cur.1)
            (fun ch => algDecideAux N (Subtype.mk (u.1.stepExpand ch)
              (stepExpand_pathInv u.2 heq hrc ch))) (hfor_t t).2
        let c : ExpandChoice N u.1.cur.1 u.1.cur.2 :=
          { fwd := fun t => (fwdPick t).1
            bwd := fun t => (bwdPick t).1
            fwd_mem := fun t => (fwdPick t).2.1
            bwd_mem := fun t => (bwdPick t).2.1 }
        have hc_ok : forall ch : Prod (MS d) (MS d), Membership.mem c.children ch ->
            Exists fun kid : ALGTree d =>
              ValidALGTree N (u.1.stepExpand ch) kid /\ kid.isSuccessful = true := by
          intro ch hch
          simp only [ExpandChoice.children, c, List.mem_append, List.mem_map,
            List.mem_finRange] at hch
          rcases hch with hfw | hbw
          . match hfw with
            | Exists.intro t (And.intro _ heq_ch) =>
                rw [<- heq_ch]
                let unext := Subtype.mk (u.1.stepExpand (fwdPick t).1)
                  (stepExpand_pathInv u.2 heq hrc (fwdPick t).1)
                exact ih unext (stepExpand_algMeasure u.2 hrc (fwdPick t).1) (fwdPick t).2.2
          . match hbw with
            | Exists.intro t (And.intro _ heq_ch) =>
                rw [<- heq_ch]
                let unext := Subtype.mk (u.1.stepExpand (bwdPick t).1)
                  (stepExpand_pathInv u.2 heq hrc (bwdPick t).1)
                exact ih unext (stepExpand_algMeasure u.2 hrc (bwdPick t).1) (bwdPick t).2.2
        match validALGForest_build_of_forall c.children hc_ok with
        | Exists.intro kids (And.intro hfor_val hfor_suc) =>
            exact Exists.intro (ALGTree.expandNode u.1.cur kids)
              (And.intro (ValidALGTree.expandNode u.1 c kids heq hsb hrc hfor_val) hfor_suc)

/-- Top-level guarded Boolean decision procedure for resource bisimilarity with explicit
    empty-place (`d = 0`) and empty-transition (`k = 0`) base-case guards (`[LomazovaBJ22-P2-1]`). -/
def decideResourceBisim {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r0 s0 : MS d) : Bool :=
  if d = 0 then true
  else if k = 0 then true
  else algDecideAux N (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0))

/-- Soundness and completeness of `decideResourceBisim`. -/
theorem decideResourceBisim_eq_true_iff {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r0 s0 : MS d) :
    decideResourceBisim N r0 s0 = true <-> ResourceBisimilar N r0 s0 := by
  dsimp only [decideResourceBisim]
  split
  . rename_i hd
    subst hd
    exact iff_of_true rfl (places_empty_resourceBisimilar N r0 s0)
  . split
    . rename_i hk
      subst hk
      exact iff_of_true rfl (trans_empty_resourceBisimilar N r0 s0)
    . constructor
      . intro htrue
        match algDecideAux_to_validTree N
            (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0)) htrue with
        | Exists.intro T (And.intro hval hsuc) =>
            exact thm4_4_2_soundness N hval hsuc
      . intro hrb
        exact algDecideAux_complete N
          (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0))
          (rootALGState_allAncRBisim N r0 s0) hrb

/-- Constructive `Decidable` instance for `ResourceBisimilar N r0 s0` (`Theorem 4.4`). -/
instance instDecidableResourceBisimilar {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r0 s0 : MS d) : Decidable (ResourceBisimilar N r0 s0) :=
  decidable_of_iff (decideResourceBisim N r0 s0 = true) (decideResourceBisim_eq_true_iff N r0 s0)

/-- `Theorem 2` (`Theorem 4.4`): Resource bisimilarity in labeled Petri nets is decidable. -/
def resource_bisimilarity_decidable {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (r0 s0 : MS d) : Decidable (ResourceBisimilar N r0 s0) :=
  instDecidableResourceBisimilar N r0 s0

/-- Three-valued `Option Bool` existential quantifier over a finite list. -/
def optAny {A : Type} (xs : List A) (f : A -> Option Bool) : Option Bool :=
  match xs with
  | [] => some false
  | x :: rest =>
      match f x with
      | some true => some true
      | some false => optAny rest f
      | none =>
          match optAny rest f with
          | some true => some true
          | _ => none

/-- Three-valued `Option Bool` universal quantifier over a finite list. -/
def optAll {A : Type} (xs : List A) (f : A -> Option Bool) : Option Bool :=
  match xs with
  | [] => some true
  | x :: rest =>
      match f x with
      | some false => some false
      | some true => optAll rest f
      | none =>
          match optAll rest f with
          | some false => some false
          | _ => none

/-- Three-valued `Option Bool` conjunction. -/
def optAnd : Option Bool -> Option Bool -> Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Soundness of `optAny` returning `some true`. -/
theorem optAny_eq_some_true {A : Type} {xs : List A} {f : A -> Option Bool}
    (h : optAny xs f = some true) : Exists fun x : A => Membership.mem xs x /\ f x = some true := by
  induction xs with
  | nil => simp [optAny] at h
  | cons x rest ih =>
      simp only [optAny] at h
      cases hx : f x with
      | none =>
          rw [hx] at h
          cases hr : optAny rest f with
          | none => rw [hr] at h; simp at h
          | some b =>
              cases b with
              | false => rw [hr] at h; simp at h
              | true =>
                  match ih hr with
                  | Exists.intro y (And.intro hm hy) =>
                      exact Exists.intro y (And.intro (List.mem_cons_of_mem x hm) hy)
      | some b =>
          cases b with
          | true => exact Exists.intro x (And.intro List.mem_cons_self hx)
          | false =>
              rw [hx] at h
              match ih h with
              | Exists.intro y (And.intro hm hy) =>
                  exact Exists.intro y (And.intro (List.mem_cons_of_mem x hm) hy)

/-- Soundness of `optAny` returning `some false`. -/
theorem optAny_eq_some_false {A : Type} {xs : List A} {f : A -> Option Bool}
    (h : optAny xs f = some false) : forall x : A, Membership.mem xs x -> f x = some false := by
  induction xs with
  | nil => intro _ hm; exact False.elim (List.not_mem_nil hm)
  | cons x rest ih =>
      simp only [optAny] at h
      cases hx : f x with
      | none =>
          rw [hx] at h
          cases hr : optAny rest f with
          | none => rw [hr] at h; simp at h
          | some b => cases b <;> (rw [hr] at h; simp at h)
      | some b =>
          cases b with
          | true => rw [hx] at h; simp at h
          | false =>
              rw [hx] at h
              intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with heq | htail
              . rw [heq]; exact hx
              . exact ih h y htail

/-- Soundness of `optAll` returning `some true`. -/
theorem optAll_eq_some_true {A : Type} {xs : List A} {f : A -> Option Bool}
    (h : optAll xs f = some true) : forall x : A, Membership.mem xs x -> f x = some true := by
  induction xs with
  | nil => intro _ hm; exact False.elim (List.not_mem_nil hm)
  | cons x rest ih =>
      simp only [optAll] at h
      cases hx : f x with
      | none =>
          rw [hx] at h
          cases hr : optAll rest f with
          | none => rw [hr] at h; simp at h
          | some b => cases b <;> (rw [hr] at h; simp at h)
      | some b =>
          cases b with
          | false => rw [hx] at h; simp at h
          | true =>
              rw [hx] at h
              intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with heq | htail
              . rw [heq]; exact hx
              . exact ih h y htail

/-- Soundness of `optAll` returning `some false`. -/
theorem optAll_eq_some_false {A : Type} {xs : List A} {f : A -> Option Bool}
    (h : optAll xs f = some false) : Exists fun x : A => Membership.mem xs x /\ f x = some false := by
  induction xs with
  | nil => simp [optAll] at h
  | cons x rest ih =>
      simp only [optAll] at h
      cases hx : f x with
      | none =>
          rw [hx] at h
          cases hr : optAll rest f with
          | none => rw [hr] at h; simp at h
          | some b =>
              cases b with
              | true => rw [hr] at h; simp at h
              | false =>
                  match ih hr with
                  | Exists.intro y (And.intro hm hy) =>
                      exact Exists.intro y (And.intro (List.mem_cons_of_mem x hm) hy)
      | some b =>
          cases b with
          | false => exact Exists.intro x (And.intro List.mem_cons_self hx)
          | true =>
              rw [hx] at h
              match ih h with
              | Exists.intro y (And.intro hm hy) =>
                  exact Exists.intro y (And.intro (List.mem_cons_of_mem x hm) hy)

/-- Kernel-reducible fueled `ALG` evaluator returning `some true`, `some false`, or `none` (out of fuel).
    Unlike `WellFounded.fix`, this evaluator reduces transparently inside the Lean kernel (`rfl`/`decide`). -/
def algDecideFuel {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) : Nat -> ALGState d -> Option Bool
  | 0, _ => none
  | fuel + 1, st =>
      if d = 0 then some true
      else if k = 0 then some true
      else if st.cur.1 == st.cur.2 then some true
      else if !(stratResBisimB N 1 st.cur.1 st.cur.2) then some false
      else match reduceCandidates st.allAnc st.cur with
      | anc :: _ => algDecideFuel N fuel (st.stepReduce anc)
      | [] =>
          optAll (List.finRange k) fun t =>
            optAnd
              (optAny (nextChildren N t st.cur.1 st.cur.2) fun ch =>
                algDecideFuel N fuel (st.stepExpand ch))
              (optAny (nextChildren N t st.cur.2 st.cur.1) fun ch =>
                algDecideFuel N fuel (st.stepExpand ch))

/-- Every definitive result `algDecideFuel N fuel st = some b` agrees exactly with `algDecideAux`. -/
theorem algDecideFuel_eq_algDecideAux {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (fuel : Nat) (st : ALGState d) (hinv : PathInv st) (b : Bool)
    (hd : 0 < d) (hk : 0 < k) (heval : algDecideFuel N fuel st = some b) :
    b = algDecideAux N (Subtype.mk st hinv) := by
  induction fuel generalizing st b with
  | zero => simp [algDecideFuel] at heval
  | succ f ih =>
      dsimp only [algDecideFuel] at heval
      split at heval
      . rename_i hd0; omega
      . split at heval
        . rename_i hk0; omega
        . rw [algDecideAux_eq]
          dsimp only [algDecideF]
          split at heval
          . rename_i hbeq
            have heq : st.cur.1 = st.cur.2 := beq_iff_eq.mp hbeq
            split
            . cases heval; rfl
            . contradiction
          . rename_i hnb
            have heq : Ne st.cur.1 st.cur.2 := fun h => hnb (beq_iff_eq.mpr h)
            split
            . contradiction
            . split at heval
              . split
                . cases heval; rfl
                . contradiction
              . split
                . contradiction
                . split at heval
                  . rename_i anc rest hrc
                    split
                    . rename_i anc' rest' hrc'
                      rw [hrc] at hrc'
                      have hanc_eq : anc = anc' := by injection hrc'
                      rw [<- hanc_eq]
                      exact ih (st.stepReduce anc) (stepReduce_pathInv hinv heq anc) b heval
                    . rename_i hrc'; rw [hrc] at hrc'; contradiction
                  . rename_i hrc
                    split
                    . rename_i anc' rest' hrc'; rw [hrc] at hrc'; contradiction
                    . rename_i hrc'
                      cases b with
                      | true =>
                          symm
                          simp only [List.all_eq_true, List.mem_finRange, true_implies,
                            Bool.and_eq_true, List.any_eq_true]
                          intro t
                          have hok := optAll_eq_some_true heval t (List.mem_finRange t)
                          cases hf1 : optAny (nextChildren N t st.cur.1 st.cur.2) fun ch =>
                              algDecideFuel N f (st.stepExpand ch) with
                          | none =>
                              rw [hf1] at hok
                              cases hf2 : optAny (nextChildren N t st.cur.2 st.cur.1) fun ch =>
                                  algDecideFuel N f (st.stepExpand ch) with
                              | none => rw [hf2] at hok; simp [optAnd] at hok
                              | some b2 => cases b2 <;> (rw [hf2] at hok; simp [optAnd] at hok)
                          | some b1 =>
                              cases b1 with
                              | false => rw [hf1] at hok; simp [optAnd] at hok
                              | true =>
                                  rw [hf1] at hok
                                  cases hf2 : optAny (nextChildren N t st.cur.2 st.cur.1) fun ch =>
                                      algDecideFuel N f (st.stepExpand ch) with
                                  | none => rw [hf2] at hok; simp [optAnd] at hok
                                  | some b2 =>
                                      cases b2 with
                                      | false => rw [hf2] at hok; simp [optAnd] at hok
                                      | true =>
                                          match optAny_eq_some_true hf1, optAny_eq_some_true hf2 with
                                          | Exists.intro ch1 (And.intro hm1 hc1),
                                            Exists.intro ch2 (And.intro hm2 hc2) =>
                                              constructor
                                              . exact Exists.intro ch1 (And.intro hm1
                                                  (ih _ (stepExpand_pathInv hinv heq hrc' ch1)
                                                    true hc1).symm)
                                              . exact Exists.intro ch2 (And.intro hm2
                                                  (ih _ (stepExpand_pathInv hinv heq hrc' ch2)
                                                    true hc2).symm)
                      | false =>
                          symm
                          cases hall : (List.finRange k).all fun t => _ with
                          | false => rfl
                          | true =>
                              simp only [List.all_eq_true, List.mem_finRange, true_implies,
                                Bool.and_eq_true, List.any_eq_true] at hall
                              match optAll_eq_some_false heval with
                              | Exists.intro t (And.intro _ hbad) =>
                                  have hpair := hall t
                                  have hor : optAny (nextChildren N t st.cur.1 st.cur.2)
                                      (fun ch => algDecideFuel N f (st.stepExpand ch)) =
                                        some false \/
                                      optAny (nextChildren N t st.cur.2 st.cur.1)
                                      (fun ch => algDecideFuel N f (st.stepExpand ch)) =
                                        some false := by
                                    cases h1 : optAny (nextChildren N t st.cur.1 st.cur.2)
                                        (fun ch => algDecideFuel N f (st.stepExpand ch)) with
                                    | none =>
                                        cases h2 : optAny (nextChildren N t st.cur.2 st.cur.1)
                                            (fun ch => algDecideFuel N f (st.stepExpand ch)) with
                                        | none => rw [h1, h2] at hbad; simp [optAnd] at hbad
                                        | some b2 =>
                                            cases b2 with
                                            | false => exact Or.inr rfl
                                            | true => rw [h1, h2] at hbad; simp [optAnd] at hbad
                                    | some b1 =>
                                        cases b1 with
                                        | false => exact Or.inl rfl
                                        | true =>
                                            cases h2 : optAny (nextChildren N t st.cur.2 st.cur.1)
                                                (fun ch => algDecideFuel N f (st.stepExpand ch)) with
                                            | none => rw [h1, h2] at hbad; simp [optAnd] at hbad
                                            | some b2 =>
                                                cases b2 with
                                                | false => exact Or.inr rfl
                                                | true =>
                                                    rw [h1, h2] at hbad; simp [optAnd] at hbad
                                  rcases hor with h1f | h2f
                                  . match hpair.1 with
                                    | Exists.intro ch (And.intro hm htru) =>
                                        have hfl := optAny_eq_some_false h1f ch hm
                                        have heq_f :=
                                          ih _ (stepExpand_pathInv hinv heq hrc' ch) false hfl
                                        rw [htru] at heq_f; simp at heq_f
                                  . match hpair.2 with
                                    | Exists.intro ch (And.intro hm htru) =>
                                        have hfl := optAny_eq_some_false h2f ch hm
                                        have heq_f :=
                                          ih _ (stepExpand_pathInv hinv heq hrc' ch) false hfl
                                        rw [htru] at heq_f; simp at heq_f

/-- Soundness and completeness of any concrete fueled witness `algDecideFuel N fuel (rootALGState r0 s0) = some b`. -/
theorem algDecideFuel_eq_some_iff {d k : Nat} {Act : Type} [DecidableEq Act]
    (N : PetriNet d k Act) (fuel : Nat) (r0 s0 : MS d) (b : Bool)
    (heval : algDecideFuel N fuel (rootALGState r0 s0) = some b) :
    b = true <-> ResourceBisimilar N r0 s0 := by
  cases fuel with
  | zero => simp [algDecideFuel] at heval
  | succ f =>
      by_cases hd : d = 0
      . subst hd
        dsimp only [algDecideFuel] at heval
        split at heval
        . have hb : b = true := by cases heval; rfl
          rw [hb]
          exact iff_of_true rfl (places_empty_resourceBisimilar N r0 s0)
        . contradiction
      . by_cases hk : k = 0
        . subst hk
          dsimp only [algDecideFuel] at heval
          split at heval
          . contradiction
          . split at heval
            . have hb : b = true := by cases heval; rfl
              rw [hb]
              exact iff_of_true rfl (trans_empty_resourceBisimilar N r0 s0)
            . contradiction
        . have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
          have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
          have heq_aux := algDecideFuel_eq_algDecideAux N (f + 1) (rootALGState r0 s0)
            (rootALGState_pathInv r0 s0) b hd_pos hk_pos heval
          have heq_dec : decideResourceBisim N r0 s0 =
              algDecideAux N (Subtype.mk (rootALGState r0 s0) (rootALGState_pathInv r0 s0)) := by
            simp [decideResourceBisim, hd, hk]
          rw [heq_aux, <- heq_dec]
          exact decideResourceBisim_eq_true_iff N r0 s0

end PNP.LomazovaBJ22
