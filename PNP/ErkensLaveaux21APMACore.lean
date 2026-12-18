/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ErkensLaveaux21TermsAndRenameCore

/-!
# Erkens and Laveaux (2021) Module 2: Adaptive Pattern Matching Automata (APMA)

Lean-core-only formalization (zero external library dependencies) of Section 3 and Appendix A of
Rick Erkens and Maurice Laveaux, *"Adaptive Non-linear Pattern Matching Automata"* (*Logical Methods
in Computer Science*, Vol. 17, Issue 4, 21:1-21:31, Dec. 2021, `doi:10.46298/lmcs-17(4:21)2021`,
`arXiv:2011.13752`), building on `PNP.ErkensLaveaux21TermsAndRenameCore`.

## Main Components

1. **APMA Definition, Evaluation, and Tree Compilation (`Def. 3.2`, `Alg. 1`, `Def. 3.11`):**
   - Finite-state `APMA` (`states`, `s0 = 0`, `statesM`, `statesF`, `deltaM_f`, `deltaM_bot`,
     `labelM_pos`, `labelM_fin`) with `matchAPMA` terminating via `M.states.length - s` and exact
     `evalDepthAPMA` step counter.
   - Inductive `APMATree` representation compiled via pre-order DFS (`compileAPMATree`) with
     strict parent-before-child ordering (`s < s'`), injective transitions, and exact simulation
     (`matchAPMA_compile_eq`).
2. **APMA Construction (`Alg. 2`) with Well-Founded Measure and Falsification Repairs:**
   - Single decreasing measure `pendingPosCount` on finite all-position lists.
   - Parameterized by arbitrary valid selection function `Select` (`SelectValid`), pruning flag
     `prune : Bool` (supporting both unpruned `Alg. 2` and pruned `Lem. 3.10`), root non-empty
     non-variable pattern precondition (`APMARootPrecond`), forbidden-head `.bot` transitions, and
     ancestor-prefix variable guard `hasVarPrefixB` (`pos' <= pos`).
3. **Correctness Foundations (`Lem. 3.3` and Reachability):**
   - Proper tree-structured construction (`lem3_3_proper_construction`, `APMA.IsTree`),
     branch edge injectivity (`slice_delta_inj`), and deterministic reachability semantics
     (`ReachesState`, `reachesState_unique_final`). Final-state characterization, soundness,
     completeness, and non-redundancy (`Lem. 3.4` - `Lem. 3.10`) build cleanly on this module
     in `PNP.ErkensLaveaux21APMACorrectness`.
-/

set_option autoImplicit false

namespace PNP.ErkensLaveaux21

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Elementary Nat, List, and Association Helpers -/

/-- Addition of `1` strictly increases a natural number: `n < n + 1`. -/
theorem nat_lt_succ (n : Nat) : n < n + 1 := Nat.lt_succ_self n

/-- Adding a positive offset strictly increases a natural number: `a < a + (b + 1)`. -/
theorem nat_lt_add_succ (a b : Nat) : a < a + (b + 1) := by
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le b)) a)

/-- Adding on the left preserves strict inequality in the right bound. -/
theorem nat_add_lt_of_lt {a b c d : Nat} (h1 : a < b) (h2 : b + c <= d) : a + c < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 c) h2

/-- If `a < b` and `b <= c`, then `c - b < c - a`. -/
theorem nat_sub_lt_sub_left {a b c : Nat} (hab : a < b) (hbc : b <= c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbc) hab

/-- Membership of `Bool` list element `elem` in `xs`. -/
theorem mem_of_elem_eq_true {alpha : Type} [DecidableEq alpha] {xs : List alpha} {x : alpha}
    (h : xs.elem x = true) : Membership.mem xs x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    by_cases hxy : x = y
    . subst hxy; exact List.mem_cons_self
    . have hbe : (x == y) = false := beq_false_of_ne hxy
      have hrest : ys.elem x = true := by simpa [List.elem, hbe] using h
      exact List.mem_cons_of_mem y (ih hrest)

/-- Boolean `xs.elem x = true` from list membership. -/
theorem elem_eq_true_of_mem {alpha : Type} [DecidableEq alpha] {xs : List alpha} {x : alpha}
    (h : Membership.mem xs x) : xs.elem x = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => simp [List.elem]
    | tail _ hm =>
      by_cases hxy : x = y
      . subst hxy; simp [List.elem]
      . simp only [List.elem]
        rw [beq_false_of_ne hxy]
        exact ih hm

/-- Association-list lookup by equality on keys. -/
def assocLookup {K V : Type} [DecidableEq K] (xs : List (Prod K V)) (k : K) : Option V :=
  match xs with
  | [] => none
  | (k', v) :: rest => if k == k' then some v else assocLookup rest k

/-- Mapping values in an association list commutes with `assocLookup`. -/
theorem assocLookup_map_snd {K A B : Type} [DecidableEq K]
    (f : A -> B) (xs : List (Prod K A)) (k : K) :
    assocLookup (xs.map (fun pr => (pr.1, f pr.2))) k = (assocLookup xs k).map f := by
  induction xs with
  | nil => rfl
  | cons pr rest ih =>
    cases pr with | mk k' v =>
      simp only [List.map_cons, assocLookup]
      by_cases hk : (k == k') = true
      . simp [hk]
      . have hk' : (k == k') = false := Bool.eq_false_iff.mpr hk
        simp [hk', ih]

/-- If `assocLookup xs k = some v`, then `(k, v)` is a member of `xs`. -/
theorem mem_of_assocLookup_eq_some {K V : Type} [DecidableEq K]
    {xs : List (Prod K V)} {k : K} {v : V} (h : assocLookup xs k = some v) :
    Membership.mem xs (k, v) := by
  induction xs with
  | nil => cases h
  | cons pr rest ih =>
    cases pr with | mk k' v' =>
      simp only [assocLookup] at h
      by_cases hk : k = k'
      . subst hk; simp only [beq_self_eq_true, ite_true] at h
        cases h; exact List.mem_cons_self
      . have hk' : (k == k') = false := beq_false_of_ne hk
        simp only [hk', Bool.false_eq_true, ite_false] at h
        exact List.mem_cons_of_mem (k', v') (ih h)

/-- If `(k, v)` is in `xs` and the keys of `xs` have no duplicates, then `assocLookup xs k = some v`. -/
theorem assocLookup_eq_some_of_nodup {K V : Type} [DecidableEq K]
    {xs : List (Prod K V)} {k : K} {v : V}
    (hnd : (xs.map Prod.fst).Nodup) (hmem : Membership.mem xs (k, v)) :
    assocLookup xs k = some v := by
  induction xs with
  | nil => cases hmem
  | cons pr rest ih =>
    cases pr with | mk k' v' =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases hmem with
      | head => simp [assocLookup]
      | tail _ hrest =>
        have hne : Not (k = k') := fun he => by
          subst he
          exact hnd.1 (List.mem_map.mpr (Exists.intro (k, v) (And.intro hrest rfl)))
        have hk' : (k == k') = false := beq_false_of_ne hne
        simp only [assocLookup, hk', Bool.false_eq_true, ite_false]
        exact ih hnd.2 hrest

/-- Every element of `xs.filterMap f` arises from some `x` in `xs` with `f x = some y`. -/
theorem mem_filterMap_iff {A B : Type} {f : A -> Option B} {xs : List A} {y : B} :
    Membership.mem (xs.filterMap f) y <-> Exists fun x => Membership.mem xs x /\ f x = some y :=
  List.mem_filterMap

/-- Membership in `xs.filter p` is preserved and reflected by `p`. -/
theorem mem_filter_iff {A : Type} {p : A -> Bool} {xs : List A} {x : A} :
    Membership.mem (xs.filter p) x <-> Membership.mem xs x /\ p x = true :=
  List.mem_filter

/-- Strictly decreasing `List.filter` length when `p` refines `q` and drops at least one element. -/
theorem filter_length_lt_of_imp_witness {A : Type} {p q : A -> Bool} {xs : List A}
    (himp : forall x, p x = true -> q x = true)
    {x0 : A} (hx0 : Membership.mem xs x0) (hq0 : q x0 = true) (hp0 : p x0 = false) :
    (xs.filter p).length < (xs.filter q).length := by
  have hle : forall (ys : List A), (ys.filter p).length <= (ys.filter q).length := by
    intro ys
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons y ys ih =>
      simp only [List.filter_cons]
      cases hp : p y with
      | true =>
        simp only [ite_true, himp y hp, List.length_cons]
        exact Nat.succ_le_succ ih
      | false =>
        cases hq : q y with
        | true =>
          simp only [ite_true, List.length_cons]
          exact Nat.le_trans ih (Nat.le_succ _)
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact ih
  induction xs with
  | nil => cases hx0
  | cons y ys ih =>
    simp only [List.filter_cons]
    cases hx0 with
    | head =>
      simp only [hp0, hq0, Bool.false_eq_true, ite_false, ite_true, List.length_cons]
      exact Nat.lt_succ_of_le (hle ys)
    | tail _ hmem =>
      have hsub := ih hmem
      cases hp : p y with
      | true =>
        simp only [ite_true, himp y hp, List.length_cons]
        exact Nat.succ_lt_succ hsub
      | false =>
        cases hq : q y with
        | true =>
          simp only [ite_true, List.length_cons]
          exact Nat.lt_trans hsub (Nat.lt_succ_self _)
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact hsub

/-- `xs.filter p` length is monotone under pointwise implication `p -> q`. -/
theorem filter_length_le_of_imp {A : Type} {p q : A -> Bool} (xs : List A)
    (himp : forall x, p x = true -> q x = true) :
    (xs.filter p).length <= (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    simp only [List.filter_cons]
    cases hp : p y with
    | true =>
      simp only [ite_true, himp y hp, List.length_cons]
      exact Nat.succ_le_succ ih
    | false =>
      cases hq : q y with
      | true =>
        simp only [ite_true, List.length_cons]
        exact Nat.le_trans ih (Nat.le_succ _)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ih

/-! ## Section 2: APMA Definition (`Def. 3.2`), Evaluation (`Alg. 1`), and Compilation -/

/-- State descriptor in a finite-state APMA (`Def. 3.2`): either a match state `(pos, delta_f, delta_bot)`
or a final state `finalSt patterns`. -/
inductive APMAState (F I : Type) : Type where
  | matchSt : Pos -> List (Prod F Nat) -> Option Nat -> APMAState F I
  | finalSt : List (IndexedPattern F Pos I) -> APMAState F I

/-- Literal `Def. 3.2` adaptive pattern matching automaton `(S, delta, L, s_0)` over ranked signature `F`
and pattern index type `I`. -/
structure APMA (F I : Type) : Type where
  -- Finite array/list of states indexed `0 .. states.length - 1`.
  states : List (APMAState F I)
  -- Initial state index (always `0` for constructed APMAs).
  s0 : Nat

/-- Total number of states `|S|` in `M`. -/
def APMA.numStates {F I : Type} (M : APMA F I) : Nat := M.states.length

/-- List of all state indices `[0, ..., |S| - 1]`. -/
def APMA.statesAll {F I : Type} (M : APMA F I) : List Nat := List.range M.states.length

/-- List of all match state indices `S_M` in `M`. -/
def APMA.statesM {F I : Type} (M : APMA F I) : List Nat :=
  (List.range M.states.length).filter (fun s =>
    match M.states[s]? with
    | some (.matchSt _ _ _) => true
    | _ => false)

/-- List of all final state indices `S_F` in `M`. -/
def APMA.statesF {F I : Type} (M : APMA F I) : List Nat :=
  (List.range M.states.length).filter (fun s =>
    match M.states[s]? with
    | some (.finalSt _) => true
    | _ => false)

/-- Partial transition function `delta_M(s, f)` for function symbols `f : F`. -/
def APMA.deltaM_f {F I : Type} [DecidableEq F] (M : APMA F I) (s : Nat) (f : F) : Option Nat :=
  match M.states[s]? with
  | some (.matchSt _ edges _) => assocLookup edges f
  | _ => none

/-- Partial transition function `delta_M(s, bot)` for fresh symbols. -/
def APMA.deltaM_bot {F I : Type} (M : APMA F I) (s : Nat) : Option Nat :=
  match M.states[s]? with
  | some (.matchSt _ _ botOpt) => botOpt
  | _ => none

/-- Match-state position label `L_M(s)`. -/
def APMA.labelM_pos {F I : Type} (M : APMA F I) (s : Nat) : Option Pos :=
  match M.states[s]? with
  | some (.matchSt pos _ _) => some pos
  | _ => none

/-- Final-state output label `L_F(s) : 2^(T x I)`. -/
def APMA.labelM_fin {F I : Type} (M : APMA F I) (s : Nat) : List (IndexedPattern F Pos I) :=
  match M.states[s]? with
  | some (.finalSt pats) => pats
  | _ => []

/-- Transition label in `F_bot := F uplus {bot}`. -/
inductive APMALabel (F : Type) : Type where
  | sym : F -> APMALabel F
  | bot : APMALabel F

/-- Generalized transition lookup `delta_M(s, a)` for `a : APMALabel F`. -/
def APMA.deltaM {F I : Type} [DecidableEq F] (M : APMA F I) (s : Nat) : APMALabel F -> Option Nat
  | .sym f => M.deltaM_f s f
  | .bot => M.deltaM_bot s

/-- Tree structure condition of `Def. 3.2`: every transition goes strictly forward to a valid state,
`delta` is injective, no transition targets `M.s0`, and `M.s0` is a match state. -/
def APMA.IsTree {F I : Type} [DecidableEq F] (M : APMA F I) : Prop :=
  M.s0 < M.states.length /\
  Membership.mem M.statesM M.s0 /\
  (forall s a s', M.deltaM s a = some s' -> s < s' /\ s' < M.states.length) /\
  (forall s1 a1 s2 a2 t, M.deltaM s1 a1 = some t -> M.deltaM s2 a2 = some t -> s1 = s2 /\ a1 = a2) /\
  (forall s a, Not (M.deltaM s a = some M.s0))

/-- Helper: strict transition monotonicity (`s < s' < M.states.length`) implies decreasing `M.states.length - s`. -/
def APMA.ForwardOrdered {F I : Type} (M : APMA F I) : Prop :=
  forall s, match M.states[s]? with
  | some (APMAState.matchSt _ edges botOpt) =>
      (forall f s', Membership.mem edges (f, s') -> s < s' /\ s' < M.states.length) /\
      (forall s', botOpt = some s' -> s < s' /\ s' < M.states.length)
  | _ => True

/-- Evaluation of `M` on `t` starting at state `s` (`Alg. 1`), terminating by `M.states.length - s`. -/
def matchAPMAFrom {F W I : Type} [DecidableEq F] (M : APMA F I) (hord : M.ForwardOrdered)
    (t : Term F W) (s : Nat) : List (IndexedPattern F Pos I) :=
  match hs : M.states[s]? with
  | none => []
  | some (.finalSt pats) => pats
  | some (.matchSt pos edges botOpt) =>
      match termHeadFun? t pos with
      | some f =>
          match hf : assocLookup edges f with
          | some s' =>
              have hlt : M.states.length - s' < M.states.length - s := by
                have hspec := hord s
                rw [hs] at hspec
                have hbd := hspec.1 f s' (mem_of_assocLookup_eq_some hf)
                exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
              matchAPMAFrom M hord t s'
          | none =>
              match hb : botOpt with
              | some s' =>
                  have hlt : M.states.length - s' < M.states.length - s := by
                    have hspec := hord s
                    rw [hs] at hspec
                    have hbd := hspec.2 s' rfl
                    exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
                  matchAPMAFrom M hord t s'
              | none => []
      | none =>
          match hb : botOpt with
          | some s' =>
              have hlt : M.states.length - s' < M.states.length - s := by
                have hspec := hord s
                rw [hs] at hspec
                have hbd := hspec.2 s' rfl
                exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
              matchAPMAFrom M hord t s'
          | none => []
termination_by M.states.length - s

/-- Evaluation depth (`Def. 3.11`) of `matchAPMAFrom` starting at state `s`: counts visited match states. -/
def evalDepthAPMAFrom {F W I : Type} [DecidableEq F] (M : APMA F I) (hord : M.ForwardOrdered)
    (t : Term F W) (s : Nat) : Nat :=
  match hs : M.states[s]? with
  | none => 0
  | some (.finalSt _) => 0
  | some (.matchSt pos edges botOpt) =>
      match termHeadFun? t pos with
      | some f =>
          match hf : assocLookup edges f with
          | some s' =>
              have hlt : M.states.length - s' < M.states.length - s := by
                have hspec := hord s
                rw [hs] at hspec
                have hbd := hspec.1 f s' (mem_of_assocLookup_eq_some hf)
                exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
              1 + evalDepthAPMAFrom M hord t s'
          | none =>
              match hb : botOpt with
              | some s' =>
                  have hlt : M.states.length - s' < M.states.length - s := by
                    have hspec := hord s
                    rw [hs] at hspec
                    have hbd := hspec.2 s' rfl
                    exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
                  1 + evalDepthAPMAFrom M hord t s'
              | none => 1
      | none =>
          match hb : botOpt with
          | some s' =>
              have hlt : M.states.length - s' < M.states.length - s := by
                have hspec := hord s
                rw [hs] at hspec
                have hbd := hspec.2 s' rfl
                exact nat_sub_lt_sub_left hbd.1 (Nat.le_of_lt hbd.2)
              1 + evalDepthAPMAFrom M hord t s'
          | none => 1
termination_by M.states.length - s

/-- Relative evaluation-depth efficiency `M <=_APMA M'` (`Def. 3.11`). -/
def APMALe {F W I : Type} [DecidableEq F] (M M' : APMA F I)
    (hord : M.ForwardOrdered) (hord' : M'.ForwardOrdered) : Prop :=
  forall t : Term F W, evalDepthAPMAFrom M hord t M.s0 <= evalDepthAPMAFrom M' hord' t M'.s0

/-- Single-step equation of `matchAPMAFrom` at a `.finalSt` state. -/
theorem matchAPMAFrom_final {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pats : List (IndexedPattern F Pos I)}
    (hs : M.states[s]? = some (.finalSt pats)) :
    matchAPMAFrom M hord t s = pats := by
  rw [matchAPMAFrom]
  split
  . next heq => rw [hs] at heq; cases heq
  . next _ heq => rw [hs] at heq; cases heq; rfl
  . next _ _ _ heq => rw [hs] at heq; cases heq

/-- Single-step equation of `evalDepthAPMAFrom` at a `.finalSt` state. -/
theorem evalDepthAPMAFrom_final {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pats : List (IndexedPattern F Pos I)}
    (hs : M.states[s]? = some (.finalSt pats)) :
    evalDepthAPMAFrom M hord t s = 0 := by
  rw [evalDepthAPMAFrom]
  split
  <;> first
    | rfl
    | (rename_i heq; rw [hs] at heq; cases heq)

/-- Single-step equation of `matchAPMAFrom` at a `.matchSt` state when `termHeadFun? t pos = none`. -/
theorem matchAPMAFrom_match_head_none {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botOpt : Option Nat}
    (hs : M.states[s]? = some (.matchSt pos edges botOpt))
    (hhd : termHeadFun? t pos = none) :
    matchAPMAFrom M hord t s =
      match botOpt with
      | some s' => matchAPMAFrom M hord t s'
      | none => [] := by
  rw [matchAPMAFrom]
  split
  . next heq => rw [hs] at heq; cases heq
  . next _ heq => rw [hs] at heq; cases heq
  . next _ _ _ heq =>
    rw [hs] at heq; cases heq
    rw [hhd]; dsimp only
    cases botOpt <;> rfl

/-- Single-step equation of `matchAPMAFrom` at a `.matchSt` state taking an `f`-edge. -/
theorem matchAPMAFrom_match_edge_some {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) {s s' : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botOpt : Option Nat} {f : F}
    (hs : M.states[s]? = some (.matchSt pos edges botOpt))
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup edges f = some s') :
    matchAPMAFrom M hord t s = matchAPMAFrom M hord t s' := by
  rw [matchAPMAFrom]
  split
  . next heq => rw [hs] at heq; cases heq
  . next _ heq => rw [hs] at heq; cases heq
  . next _ _ _ heq =>
    rw [hs] at heq; cases heq
    rw [hhd]; dsimp only
    split
    . next _ he => rw [hf] at he; cases he; rfl
    . next he => rw [hf] at he; cases he

/-- Single-step equation of `matchAPMAFrom` at a `.matchSt` state missing `f`-edge (`.bot` fallback). -/
theorem matchAPMAFrom_match_edge_none {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botOpt : Option Nat} {f : F}
    (hs : M.states[s]? = some (.matchSt pos edges botOpt))
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup edges f = none) :
    matchAPMAFrom M hord t s =
      match botOpt with
      | some s' => matchAPMAFrom M hord t s'
      | none => [] := by
  rw [matchAPMAFrom]
  split
  . next heq => rw [hs] at heq; cases heq
  . next _ heq => rw [hs] at heq; cases heq
  . next _ _ _ heq =>
    rw [hs] at heq; cases heq
    rw [hhd]; dsimp only
    split
    . next _ he => rw [hf] at he; cases he
    . cases botOpt <;> rfl

/-- Single-step equation of `evalDepthAPMAFrom` at a `.matchSt` state when `termHeadFun? t pos = none`. -/
theorem evalDepthAPMAFrom_match_head_none {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botOpt : Option Nat}
    (hs : M.states[s]? = some (.matchSt pos edges botOpt))
    (hhd : termHeadFun? t pos = none) :
    evalDepthAPMAFrom M hord t s =
      match botOpt with
      | some s' => 1 + evalDepthAPMAFrom M hord t s'
      | none => 1 := by
  rw [evalDepthAPMAFrom]
  split
  . next heq => rw [hs] at heq; cases heq
  . next _ heq => rw [hs] at heq; cases heq
  . next _ _ _ heq =>
    rw [hs] at heq; cases heq
    rw [hhd]; dsimp only
    cases botOpt <;> rfl

/-- Single-step equation of `evalDepthAPMAFrom` at a `.matchSt` state taking an `f`-edge. -/
theorem evalDepthAPMAFrom_match_edge_some {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) {s s' : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botOpt : Option Nat} {f : F}
    (hs : M.states[s]? = some (.matchSt pos edges botOpt))
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup edges f = some s') :
    evalDepthAPMAFrom M hord t s = 1 + evalDepthAPMAFrom M hord t s' := by
  rw [evalDepthAPMAFrom]
  split
  . next heq => rw [hs] at heq; cases heq
  . next _ heq => rw [hs] at heq; cases heq
  . next _ _ _ heq =>
    rw [hs] at heq; cases heq
    rw [hhd]; dsimp only
    split
    . next _ he => rw [hf] at he; cases he; rfl
    . next he => rw [hf] at he; cases he

/-- Single-step equation of `evalDepthAPMAFrom` at a `.matchSt` state missing `f`-edge (`.bot` fallback). -/
theorem evalDepthAPMAFrom_match_edge_none {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) {s : Nat}
    {pos : Pos} {edges : List (Prod F Nat)} {botOpt : Option Nat} {f : F}
    (hs : M.states[s]? = some (.matchSt pos edges botOpt))
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup edges f = none) :
    evalDepthAPMAFrom M hord t s =
      match botOpt with
      | some s' => 1 + evalDepthAPMAFrom M hord t s'
      | none => 1 := by
  rw [evalDepthAPMAFrom]
  split
  . next heq => rw [hs] at heq; cases heq
  . next _ heq => rw [hs] at heq; cases heq
  . next _ _ _ heq =>
    rw [hs] at heq; cases heq
    rw [hhd]; dsimp only
    split
    . next _ he => rw [hf] at he; cases he
    . cases botOpt <;> rfl

/-- Inductive intermediate tree for constructing and reasoning about APMAs. -/
inductive APMATree (F I : Type) : Type where
  | final : List (IndexedPattern F Pos I) -> APMATree F I
  | matchNode : Pos -> List (Prod F (APMATree F I)) -> Option (APMATree F I) -> APMATree F I

mutual
  /-- Node count of an `APMATree` (equals compiled state count). -/
  def APMATree.size {F I : Type} : APMATree F I -> Nat
    | .final _ => 1
    | .matchNode _ fBranches botBranch =>
        1 + APMATree.branchesSize fBranches +
          match botBranch with
          | none => 0
          | some bt => APMATree.size bt

  /-- Sum of node counts across a list of `(F, APMATree)` child branches. -/
  def APMATree.branchesSize {F I : Type} : List (Prod F (APMATree F I)) -> Nat
    | [] => 0
    | (_, child) :: rest => APMATree.size child + APMATree.branchesSize rest
end

/-- Helper: `APMATree.size` of any branch child is strictly smaller than the parent node. -/
theorem apmaTree_size_mem_lt {F I : Type} {pos : Pos}
    {fBranches : List (Prod F (APMATree F I))} {botBranch : Option (APMATree F I)}
    {f : F} {child : APMATree F I} (hmem : Membership.mem fBranches (f, child)) :
    child.size < (APMATree.matchNode pos fBranches botBranch).size := by
  have hle : child.size <= APMATree.branchesSize fBranches := by
    induction fBranches with
    | nil => cases hmem
    | cons pr rest ih =>
      cases pr with | mk f0 ch0 =>
        simp only [APMATree.branchesSize]
        cases hmem with
        | head => exact Nat.le_add_right _ _
        | tail _ hrest => exact Nat.le_trans (ih hrest) (Nat.le_add_left _ _)
  have hsz : (APMATree.matchNode pos fBranches botBranch).size =
      1 + APMATree.branchesSize fBranches +
        match botBranch with | none => 0 | some bt => bt.size := by
    cases botBranch <;> rfl
  rw [hsz]
  have h1 : child.size < 1 + APMATree.branchesSize fBranches := by
    rw [Nat.add_comm 1 (APMATree.branchesSize fBranches)]
    exact Nat.lt_succ_of_le hle
  exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)

/-- Helper: `APMATree.size` of a `.bot` child is strictly smaller than the parent node. -/
theorem apmaTree_size_bot_lt {F I : Type} {pos : Pos}
    {fBranches : List (Prod F (APMATree F I))} {botBranch : Option (APMATree F I)}
    {bt : APMATree F I} (hbt : botBranch = some bt) :
    bt.size < (APMATree.matchNode pos fBranches botBranch).size := by
  subst hbt
  simp only [APMATree.size]
  have h1 : bt.size < 1 + APMATree.branchesSize fBranches + bt.size := by
    have hpos : 0 < 1 + APMATree.branchesSize fBranches := by
      rw [Nat.add_comm]; exact Nat.zero_lt_succ _
    exact Nat.lt_add_of_pos_left hpos
  exact h1

/-- Structural induction principle for `APMATree`. -/
theorem APMATree.ind {F I : Type} {P : APMATree F I -> Prop}
    (hfin : forall pats, P (.final pats))
    (hmatch : forall pos fBranches botBranch,
      (forall f child, Membership.mem fBranches (f, child) -> P child) ->
      (forall bt, botBranch = some bt -> P bt) ->
      P (.matchNode pos fBranches botBranch)) :
    forall tree, P tree
  | .final pats => hfin pats
  | .matchNode pos fBranches botBranch =>
      hmatch pos fBranches botBranch
        (fun f child hmem =>
          have : child.size < (APMATree.matchNode pos fBranches botBranch).size :=
            apmaTree_size_mem_lt hmem
          APMATree.ind hfin hmatch child)
        (fun bt hbt =>
          have : bt.size < (APMATree.matchNode pos fBranches botBranch).size :=
            apmaTree_size_bot_lt hbt
          APMATree.ind hfin hmatch bt)
termination_by tree => tree.size

/-- Evaluation of an `APMATree` on `t : Term F W`. -/
def evalAPMATree {F W I : Type} [DecidableEq F] (tree : APMATree F I) (t : Term F W) :
    List (IndexedPattern F Pos I) :=
  match tree with
  | .final pats => pats
  | .matchNode pos fBranches botBranch =>
      let tryBot : List (IndexedPattern F Pos I) :=
        match hbot : botBranch with
        | none => []
        | some bt =>
            have : bt.size < (APMATree.matchNode pos fBranches botBranch).size :=
              apmaTree_size_bot_lt hbot
            evalAPMATree bt t
      match termHeadFun? t pos with
      | some f =>
          match hf : assocLookup fBranches f with
          | some child =>
              have : child.size < (APMATree.matchNode pos fBranches botBranch).size :=
                apmaTree_size_mem_lt (mem_of_assocLookup_eq_some hf)
              evalAPMATree child t
          | none => tryBot
      | none => tryBot
termination_by tree.size

/-- Evaluation depth (`Def. 3.11`) of `evalAPMATree` on `t : Term F W`. -/
def evalDepthAPMATree {F W I : Type} [DecidableEq F] (tree : APMATree F I) (t : Term F W) : Nat :=
  match tree with
  | .final _ => 0
  | .matchNode pos fBranches botBranch =>
      let tryBot : Nat :=
        match hbot : botBranch with
        | none => 0
        | some bt =>
            have : bt.size < (APMATree.matchNode pos fBranches botBranch).size :=
              apmaTree_size_bot_lt hbot
            evalDepthAPMATree bt t
      match termHeadFun? t pos with
      | some f =>
          match hf : assocLookup fBranches f with
          | some child =>
              have : child.size < (APMATree.matchNode pos fBranches botBranch).size :=
                apmaTree_size_mem_lt (mem_of_assocLookup_eq_some hf)
              1 + evalDepthAPMATree child t
          | none => 1 + tryBot
      | none => 1 + tryBot
termination_by tree.size

/-- Single-step equation of `evalAPMATree` at `.final`. -/
theorem evalAPMATree_final {F W I : Type} [DecidableEq F]
    (pats : List (IndexedPattern F Pos I)) (t : Term F W) :
    evalAPMATree (.final pats) t = pats := by
  rw [evalAPMATree.eq_def]

/-- Single-step equation of `evalDepthAPMATree` at `.final`. -/
theorem evalDepthAPMATree_final {F W I : Type} [DecidableEq F]
    (pats : List (IndexedPattern F Pos I)) (t : Term F W) :
    evalDepthAPMATree (.final pats) t = 0 := by
  rw [evalDepthAPMATree.eq_def]

/-- Single-step equation of `evalAPMATree` at `.matchNode` when `termHeadFun? t pos = none`. -/
theorem evalAPMATree_match_head_none {F W I : Type} [DecidableEq F]
    (pos : Pos) (fBranches : List (Prod F (APMATree F I)))
    (botBranch : Option (APMATree F I)) (t : Term F W)
    (hhd : termHeadFun? t pos = none) :
    evalAPMATree (.matchNode pos fBranches botBranch) t =
      match botBranch with
      | none => []
      | some bt => evalAPMATree bt t := by
  rw [evalAPMATree.eq_def]
  dsimp only
  rw [hhd]
  dsimp only
  cases botBranch <;> rfl

/-- Single-step equation of `evalDepthAPMATree` at `.matchNode` when `termHeadFun? t pos = none`. -/
theorem evalDepthAPMATree_match_head_none {F W I : Type} [DecidableEq F]
    (pos : Pos) (fBranches : List (Prod F (APMATree F I)))
    (botBranch : Option (APMATree F I)) (t : Term F W)
    (hhd : termHeadFun? t pos = none) :
    evalDepthAPMATree (.matchNode pos fBranches botBranch) t =
      1 + match botBranch with
        | none => 0
        | some bt => evalDepthAPMATree bt t := by
  rw [evalDepthAPMATree.eq_def]
  dsimp only
  rw [hhd]
  dsimp only
  cases botBranch <;> rfl

/-- Single-step equation of `evalAPMATree` at `.matchNode` on an `f`-edge hit. -/
theorem evalAPMATree_match_edge_some {F W I : Type} [DecidableEq F]
    {pos : Pos} {fBranches : List (Prod F (APMATree F I))}
    {botBranch : Option (APMATree F I)} {t : Term F W} {f : F} {child : APMATree F I}
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup fBranches f = some child) :
    evalAPMATree (.matchNode pos fBranches botBranch) t = evalAPMATree child t := by
  rw [evalAPMATree.eq_def]
  dsimp only
  rw [hhd]
  dsimp only
  split
  . next _ he => rw [hf] at he; cases he; rfl
  . next he => rw [hf] at he; cases he

/-- Single-step equation of `evalDepthAPMATree` at `.matchNode` on an `f`-edge hit. -/
theorem evalDepthAPMATree_match_edge_some {F W I : Type} [DecidableEq F]
    {pos : Pos} {fBranches : List (Prod F (APMATree F I))}
    {botBranch : Option (APMATree F I)} {t : Term F W} {f : F} {child : APMATree F I}
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup fBranches f = some child) :
    evalDepthAPMATree (.matchNode pos fBranches botBranch) t = 1 + evalDepthAPMATree child t := by
  rw [evalDepthAPMATree.eq_def]
  dsimp only
  rw [hhd]
  dsimp only
  split
  . next _ he => rw [hf] at he; cases he; rfl
  . next he => rw [hf] at he; cases he

/-- Single-step equation of `evalAPMATree` at `.matchNode` on an `f`-edge miss. -/
theorem evalAPMATree_match_edge_none {F W I : Type} [DecidableEq F]
    {pos : Pos} {fBranches : List (Prod F (APMATree F I))}
    {botBranch : Option (APMATree F I)} {t : Term F W} {f : F}
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup fBranches f = none) :
    evalAPMATree (.matchNode pos fBranches botBranch) t =
      match botBranch with
      | none => []
      | some bt => evalAPMATree bt t := by
  rw [evalAPMATree.eq_def]
  dsimp only
  rw [hhd]
  dsimp only
  split
  . next _ he => rw [hf] at he; cases he
  . cases botBranch <;> rfl

/-- Single-step equation of `evalDepthAPMATree` at `.matchNode` on an `f`-edge miss. -/
theorem evalDepthAPMATree_match_edge_none {F W I : Type} [DecidableEq F]
    {pos : Pos} {fBranches : List (Prod F (APMATree F I))}
    {botBranch : Option (APMATree F I)} {t : Term F W} {f : F}
    (hhd : termHeadFun? t pos = some f) (hf : assocLookup fBranches f = none) :
    evalDepthAPMATree (.matchNode pos fBranches botBranch) t =
      1 + match botBranch with
        | none => 0
        | some bt => evalDepthAPMATree bt t := by
  rw [evalDepthAPMATree.eq_def]
  dsimp only
  rw [hhd]
  dsimp only
  split
  . next _ he => rw [hf] at he; cases he
  . cases botBranch <;> rfl

mutual
  /-- Pre-order DFS compilation of `APMATree` starting at state ID `base`. -/
  def compileAPMATree {F I : Type} (base : Nat) : APMATree F I -> List (APMAState F I)
    | .final pats => [.finalSt pats]
    | .matchNode pos fBranches botBranch =>
        let compiled := compileAPMABranches (base + 1) fBranches
        let edges := compiled.1
        let childStates := compiled.2.1
        let nextAfterF := compiled.2.2
        let botPair :=
          match botBranch with
          | none => (none, [])
          | some bt => (some nextAfterF, compileAPMATree nextAfterF bt)
        (.matchSt pos edges botPair.1) :: (childStates ++ botPair.2)

  /-- Pre-order DFS compilation of child branches starting at `nextId`. -/
  def compileAPMABranches {F I : Type} (nextId : Nat) :
      List (Prod F (APMATree F I)) ->
        Prod (List (Prod F Nat)) (Prod (List (APMAState F I)) Nat)
    | [] => ([], [], nextId)
    | (f, child) :: rest =>
        let cs := compileAPMATree nextId child
        let restRes := compileAPMABranches (nextId + cs.length) rest
        ((f, nextId) :: restRes.1, cs ++ restRes.2.1, restRes.2.2)
end

/-- Compile an `APMATree` into a rooted `APMA` with `s0 = 0`. -/
def compileAPMA {F I : Type} (tree : APMATree F I) : APMA F I :=
  { states := compileAPMATree 0 tree, s0 := 0 }

/-- Compiled list length equals `APMATree.size` and `compileAPMABranches` end ID advances by `branchesSize`. -/
theorem compileAPMATree_length_and_branches {F I : Type} :
    (forall (tree : APMATree F I) (base : Nat),
      (compileAPMATree base tree).length = APMATree.size tree) /\
    (forall (fBranches : List (Prod F (APMATree F I))) (nextId : Nat),
      let res := compileAPMABranches nextId fBranches
      res.2.1.length = APMATree.branchesSize fBranches /\
      res.2.2 = nextId + APMATree.branchesSize fBranches) := by
  have htree : forall (tree : APMATree F I),
      (forall base, (compileAPMATree base tree).length = APMATree.size tree) := by
    intro tree
    refine APMATree.ind (P := fun tr => forall base, (compileAPMATree base tr).length = APMATree.size tr) ?_ ?_ tree
    . intro pats base; rfl
    . intro pos fBranches botBranch ihF ihBot base
      have hb : forall (bs : List (Prod F (APMATree F I))),
          (forall f ch, Membership.mem bs (f, ch) ->
            forall b, (compileAPMATree b ch).length = APMATree.size ch) ->
          forall nid,
            (compileAPMABranches nid bs).2.1.length = APMATree.branchesSize bs /\
            (compileAPMABranches nid bs).2.2 = nid + APMATree.branchesSize bs := by
        intro bs hbs
        induction bs with
        | nil => intro nid; exact And.intro rfl (Nat.add_zero nid).symm
        | cons pr rest ihr =>
          cases pr with | mk f ch =>
            intro nid
            simp only [compileAPMABranches, APMATree.branchesSize, List.length_append]
            have hch := hbs f ch List.mem_cons_self nid
            have hrest := ihr (fun f' ch' hm => hbs f' ch' (List.mem_cons_of_mem (f, ch) hm))
              (nid + (compileAPMATree nid ch).length)
            rw [hch] at hrest |-
            exact And.intro (congrArg (fun x => APMATree.size ch + x) hrest.1)
              (hrest.2.trans (Nat.add_assoc nid (APMATree.size ch) (APMATree.branchesSize rest)))
      have hbr := hb fBranches ihF (base + 1)
      cases botBranch with
      | none =>
        have hlen1 : (compileAPMATree base (.matchNode pos fBranches none)).length =
            1 + (compileAPMABranches (base + 1) fBranches).2.1.length := by
          simp [compileAPMATree, Nat.add_comm 1]
        have hsz1 : (APMATree.matchNode pos fBranches none).size =
            1 + APMATree.branchesSize fBranches := by rfl
        rw [hlen1, hsz1, hbr.1]
      | some bt =>
        have hbt := ihBot bt rfl (compileAPMABranches (base + 1) fBranches).2.2
        have hlen2 : (compileAPMATree base (.matchNode pos fBranches (some bt))).length =
            1 + ((compileAPMABranches (base + 1) fBranches).2.1.length +
              (compileAPMATree (compileAPMABranches (base + 1) fBranches).2.2 bt).length) := by
          simp [compileAPMATree, Nat.add_comm 1]
        have hsz2 : (APMATree.matchNode pos fBranches (some bt)).size =
            1 + APMATree.branchesSize fBranches + bt.size := by rfl
        rw [hlen2, hsz2, hbr.1, hbt, Nat.add_assoc]
  refine And.intro htree (fun fBranches nextId => ?_)
  induction fBranches generalizing nextId with
  | nil => exact And.intro rfl (Nat.add_zero nextId).symm
  | cons pr rest ihr =>
    cases pr with | mk f ch =>
      simp only [compileAPMABranches, APMATree.branchesSize, List.length_append]
      have hch := htree ch nextId
      have hrest := ihr (nextId + (compileAPMATree nextId ch).length)
      rw [hch] at hrest |-
      exact And.intro (congrArg (fun x => APMATree.size ch + x) hrest.1)
        (hrest.2.trans (Nat.add_assoc nextId (APMATree.size ch) (APMATree.branchesSize rest)))

/-- Length of `compileAPMATree base tree` equals `APMATree.size tree`. -/
theorem length_compileAPMATree {F I : Type} (tree : APMATree F I) (base : Nat) :
    (compileAPMATree base tree).length = APMATree.size tree :=
  compileAPMATree_length_and_branches.1 tree base

/-- Branch compilation preserves length and advances the counter by `APMATree.branchesSize`. -/
theorem spec_compileAPMABranches {F I : Type} (fBranches : List (Prod F (APMATree F I))) (nextId : Nat) :
    (compileAPMABranches nextId fBranches).2.1.length = APMATree.branchesSize fBranches /\
    (compileAPMABranches nextId fBranches).2.2 = nextId + APMATree.branchesSize fBranches :=
  compileAPMATree_length_and_branches.2 fBranches nextId

/-- Slice invariant: `states[base .. base + (compileAPMATree base tree).length)` equals `compileAPMATree base tree`. -/
def SliceMatchesTree {F I : Type} (states : List (APMAState F I)) (base : Nat) (tree : APMATree F I) : Prop :=
  Exists fun pre : List (APMAState F I) =>
    Exists fun post : List (APMAState F I) =>
      pre.length = base /\ states = pre ++ compileAPMATree base tree ++ post

/-- Reading `states[base + k]?` inside a `SliceMatchesTree` returns `(compileAPMATree base tree)[k]?`. -/
theorem getElem?_of_sliceMatchesTree {F I : Type} {states : List (APMAState F I)}
    {base k : Nat} {tree : APMATree F I}
    (hslice : SliceMatchesTree states base tree) (hk : k < (compileAPMATree base tree).length) :
    states[base + k]? = some ((compileAPMATree base tree)[k]'hk) := by
  cases hslice with | intro pre rest =>
    cases rest with | intro post hpair =>
      have hpre := hpair.1
      have hstates := hpair.2
      rw [hstates, List.append_assoc]
      have hge : pre.length <= base + k := by rw [hpre]; exact Nat.le_add_right base k
      rw [List.getElem?_append_right hge]
      have hsub : base + k - pre.length = k := by rw [hpre]; exact Nat.add_sub_cancel_left base k
      rw [hsub, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

/-- Root of `SliceMatchesTree`: `base = 0` on `pre = []`, `post = []`. -/
theorem sliceMatchesTree_root {F I : Type} (tree : APMATree F I) :
    SliceMatchesTree (compileAPMATree 0 tree) 0 tree :=
  Exists.intro [] (Exists.intro [] (And.intro rfl (by simp)))

/-- In `compileAPMABranches`, every compiled branch `(f, childId)` has a matching `SliceMatchesTree`
in the ambient state list and preserves `assocLookup` correspondence. -/
theorem slice_of_compileAPMABranches {F I : Type} [DecidableEq F]
    {states pre post : List (APMAState F I)} {nid : Nat}
    {fBranches : List (Prod F (APMATree F I))}
    (hpre : pre.length = nid)
    (hstates : states = pre ++ (compileAPMABranches nid fBranches).2.1 ++ post) :
    (forall f child, assocLookup fBranches f = some child ->
      Exists fun childId =>
        assocLookup (compileAPMABranches nid fBranches).1 f = some childId /\
        SliceMatchesTree states childId child) /\
    (forall f childId, assocLookup (compileAPMABranches nid fBranches).1 f = some childId ->
      Exists fun child =>
        assocLookup fBranches f = some child /\
        SliceMatchesTree states childId child) := by
  induction fBranches generalizing pre nid with
  | nil =>
    constructor
    . intro f child h; cases h
    . intro f childId h; cases h
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      simp only [compileAPMABranches] at hstates |-
      have hch_slice : SliceMatchesTree states nid ch0 := by
        refine Exists.intro pre (Exists.intro
          ((compileAPMABranches (nid + (compileAPMATree nid ch0).length) rest).2.1 ++ post) ?_)
        refine And.intro hpre ?_
        rw [hstates]
        simp only [List.append_assoc]
      have hrest_pair := ih (pre := pre ++ compileAPMATree nid ch0)
        (nid := nid + (compileAPMATree nid ch0).length)
        (by simp [List.length_append, hpre])
        (by rw [hstates]; simp only [List.append_assoc])
      constructor
      . intro f child hlook
        simp only [assocLookup] at hlook |-
        by_cases hff0 : (f == f0) = true
        . simp only [hff0, ite_true] at hlook |-
          cases hlook
          exact Exists.intro nid (And.intro rfl hch_slice)
        . have hff0' : (f == f0) = false := Bool.eq_false_iff.mpr hff0
          simp only [hff0', Bool.false_eq_true, ite_false] at hlook |-
          exact hrest_pair.1 f child hlook
      . intro f childId hlook
        simp only [assocLookup] at hlook |-
        by_cases hff0 : (f == f0) = true
        . simp only [hff0, ite_true] at hlook |-
          cases hlook
          exact Exists.intro ch0 (And.intro rfl hch_slice)
        . have hff0' : (f == f0) = false := Bool.eq_false_iff.mpr hff0
          simp only [hff0', Bool.false_eq_true, ite_false] at hlook |-
          exact hrest_pair.2 f childId hlook

/-- Helper: compiled length of an optional `.bot` branch starting at `base`. -/
def optCompiledLen {F I : Type} (base : Nat) : Option (APMATree F I) -> Nat
  | none => 0
  | some bt => (compileAPMATree base bt).length

/-- Target state ID for an optional `.bot` branch starting at `base`. -/
def optBotTarget {F I : Type} (base : Nat) : Option (APMATree F I) -> Option Nat
  | none => none
  | some _ => some base

/-- Compiled state list for an optional `.bot` branch starting at `base`. -/
def optCompiledStates {F I : Type} (base : Nat) : Option (APMATree F I) -> List (APMAState F I)
  | none => []
  | some bt => compileAPMATree base bt

/-- Every `APMATree` has strictly positive `size`. -/
theorem apmaTree_size_pos {F I : Type} (t : APMATree F I) : 0 < t.size := by
  cases t with
  | final _ => exact Nat.zero_lt_succ 0
  | matchNode pos fBranches botBranch =>
    cases botBranch with
    | none =>
      have h : (APMATree.matchNode pos fBranches none).size =
          1 + APMATree.branchesSize fBranches := rfl
      rw [h, Nat.add_comm 1]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_left 1 _)
    | some bt =>
      have h : (APMATree.matchNode pos fBranches (some bt)).size =
          1 + APMATree.branchesSize fBranches + bt.size := rfl
      rw [h, Nat.add_assoc, Nat.add_comm 1]
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_left 1 _)

/-- Expansion equation for `compileAPMATree` on `.matchNode`. -/
theorem compileAPMATree_match_eq {F I : Type} (base : Nat) (pos : Pos)
    (fBranches : List (Prod F (APMATree F I))) (botBranch : Option (APMATree F I)) :
    compileAPMATree base (.matchNode pos fBranches botBranch) =
      [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
        (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)] ++
        (compileAPMABranches (base + 1) fBranches).2.1 ++
        optCompiledStates (compileAPMABranches (base + 1) fBranches).2.2 botBranch := by
  cases botBranch <;> rfl

/-- Head state of `compileAPMATree` on `.matchNode`. -/
theorem compileAPMATree_match_head {F I : Type} (base : Nat) (pos : Pos)
    (fBranches : List (Prod F (APMATree F I))) (botBranch : Option (APMATree F I))
    (hk : 0 < (compileAPMATree base (.matchNode pos fBranches botBranch)).length) :
    (compileAPMATree base (.matchNode pos fBranches botBranch))[0]'hk =
      .matchSt pos (compileAPMABranches (base + 1) fBranches).1
        (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch) := by
  cases botBranch <;> rfl

/-- Compiled length equation for `.matchNode`. -/
theorem length_compileAPMATree_match {F I : Type} (base : Nat) (pos : Pos)
    (fBranches : List (Prod F (APMATree F I))) (botBranch : Option (APMATree F I)) :
    (compileAPMATree base (.matchNode pos fBranches botBranch)).length =
      1 + (compileAPMABranches (base + 1) fBranches).2.1.length +
        optCompiledLen (compileAPMABranches (base + 1) fBranches).2.2 botBranch := by
  cases botBranch with
  | none => simp [compileAPMATree, optCompiledLen, Nat.add_comm 1]
  | some bt => simp [compileAPMATree, optCompiledLen, Nat.add_assoc, Nat.add_comm 1]

/-- Every transition in `compileAPMATree base tree` goes strictly forward (`s < s' < total`). -/
theorem forwardOrdered_and_bounds_compileAPMATree {F I : Type} (tree : APMATree F I) :
    forall (states pre post : List (APMAState F I)) (base : Nat),
      pre.length = base ->
      states = pre ++ compileAPMATree base tree ++ post ->
      (forall s, base <= s -> s < base + (compileAPMATree base tree).length ->
        match states[s]? with
        | some (APMAState.matchSt _ edges botOpt) =>
            (forall f s', Membership.mem edges (f, s') ->
              s < s' /\ s' < base + (compileAPMATree base tree).length) /\
            (forall s', botOpt = some s' ->
              s < s' /\ s' < base + (compileAPMATree base tree).length)
        | _ => True) := by
  refine APMATree.ind (P := fun tr =>
    forall (states pre post : List (APMAState F I)) (base : Nat),
      pre.length = base ->
      states = pre ++ compileAPMATree base tr ++ post ->
      (forall s, base <= s -> s < base + (compileAPMATree base tr).length ->
        match states[s]? with
        | some (APMAState.matchSt _ edges botOpt) =>
            (forall f s', Membership.mem edges (f, s') ->
              s < s' /\ s' < base + (compileAPMATree base tr).length) /\
            (forall s', botOpt = some s' ->
              s < s' /\ s' < base + (compileAPMATree base tr).length)
        | _ => True)) ?_ ?_ tree
  . intro pats states pre post base hpre hstates s hs1 hs2
    have heq : s = base := by
      simp only [compileAPMATree, List.length_singleton] at hs2
      exact Nat.le_antisymm (Nat.le_of_lt_succ hs2) hs1
    subst heq
    have hget := getElem?_of_sliceMatchesTree (Exists.intro pre (Exists.intro post (And.intro hpre hstates)))
      (k := 0) (by simp [compileAPMATree])
    rw [Nat.add_zero] at hget
    rw [hget]
    trivial
  . intro pos fBranches botBranch ihF ihBot states pre post base hpre hstates s hs1 hs2
    have hbr_end := (spec_compileAPMABranches fBranches (base + 1))
    have hlen_self := length_compileAPMATree_match base pos fBranches botBranch
    have h_end_eq : (compileAPMABranches (base + 1) fBranches).2.2 =
        base + 1 + (compileAPMABranches (base + 1) fBranches).2.1.length := by
      rw [hbr_end.1, hbr_end.2]
    have htotal_eq : base + (compileAPMATree base (.matchNode pos fBranches botBranch)).length =
        (compileAPMABranches (base + 1) fBranches).2.2 +
          optCompiledLen (compileAPMABranches (base + 1) fBranches).2.2 botBranch := by
      rw [hlen_self, h_end_eq]
      simp only [Nat.add_assoc]
    by_cases hs0 : s = base
    . subst hs0
      have hget := getElem?_of_sliceMatchesTree (Exists.intro pre (Exists.intro post (And.intro hpre hstates)))
        (k := 0) (by
          rw [hlen_self, Nat.add_comm 1]
          exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _))
      rw [Nat.add_zero] at hget
      rw [hget]
      have hhead_st : (compileAPMATree s (.matchNode pos fBranches botBranch))[0]? =
          some (APMAState.matchSt pos (compileAPMABranches (s + 1) fBranches).1
            (optBotTarget (compileAPMABranches (s + 1) fBranches).2.2 botBranch)) := by
        rw [compileAPMATree_match_eq]; rfl
      have hhead_get : (compileAPMATree s (.matchNode pos fBranches botBranch))[0]'(by
          rw [hlen_self, Nat.add_comm 1]; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)) =
          APMAState.matchSt pos (compileAPMABranches (s + 1) fBranches).1
            (optBotTarget (compileAPMABranches (s + 1) fBranches).2.2 botBranch) :=
        Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hhead_st)
      rw [hhead_get]
      constructor
      . intro f s' hmem
        have hbnd : forall (bs : List (Prod F (APMATree F I))) (nid : Nat),
            Membership.mem (compileAPMABranches nid bs).1 (f, s') ->
            nid <= s' /\ s' < nid + (compileAPMABranches nid bs).2.1.length := by
          intro bs
          induction bs with
          | nil => intro nid hm; cases hm
          | cons pr rest ihr =>
            cases pr with | mk f0 ch0 =>
              intro nid hm
              simp only [compileAPMABranches, List.mem_cons, List.length_append] at hm |-
              cases hm with
              | inl heq =>
                have hs' : s' = nid := (Prod.mk.inj heq).2
                subst hs'
                refine And.intro (Nat.le_refl s') ?_
                have hpos : 0 < (compileAPMATree s' ch0).length := by
                  rw [length_compileAPMATree]; exact apmaTree_size_pos ch0
                exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos s')
                  (Nat.add_le_add_left (Nat.le_add_right _ _) s')
              | inr hrest =>
                have hsub := ihr (nid + (compileAPMATree nid ch0).length) hrest
                refine And.intro (Nat.le_trans (Nat.le_add_right _ _) hsub.1) ?_
                rw [<- Nat.add_assoc]
                exact hsub.2
        have hb := hbnd fBranches (s + 1) hmem
        refine And.intro (Nat.lt_of_lt_of_le (nat_lt_succ s) hb.1) ?_
        have hle_tot : s + 1 + (compileAPMABranches (s + 1) fBranches).2.1.length <=
            s + (compileAPMATree s (.matchNode pos fBranches botBranch)).length := by
          rw [htotal_eq, h_end_eq]
          exact Nat.le_add_right _ _
        exact Nat.lt_of_lt_of_le hb.2 hle_tot
      . intro s' hbot
        cases botBranch with
        | none => simp [optBotTarget] at hbot
        | some bt =>
          simp only [optBotTarget] at hbot
          cases hbot
          refine And.intro ?_ ?_
          . rw [h_end_eq]
            exact Nat.lt_of_lt_of_le (nat_lt_succ s) (Nat.le_add_right _ _)
          . rw [htotal_eq]
            have hpos : 0 < (compileAPMATree (compileAPMABranches (s + 1) fBranches).2.2 bt).length := by
              rw [length_compileAPMATree]; exact apmaTree_size_pos bt
            exact Nat.add_lt_add_left hpos _
    . have hs_gt : base + 1 <= s := Nat.lt_of_le_of_ne hs1 (fun he => hs0 he.symm)
      cases Nat.lt_or_ge s (compileAPMABranches (base + 1) fBranches).2.2 with
      | inl hs_in_f =>
        have hb_sub : forall (bs : List (Prod F (APMATree F I)))
            (pPre pPost : List (APMAState F I)) (nid : Nat),
            (forall f ch, Membership.mem bs (f, ch) ->
              forall (st pr po : List (APMAState F I)) (b : Nat),
                pr.length = b -> st = pr ++ compileAPMATree b ch ++ po ->
                forall u, b <= u -> u < b + (compileAPMATree b ch).length ->
                match st[u]? with
                | some (APMAState.matchSt _ edges botOpt) =>
                    (forall f' s', Membership.mem edges (f', s') ->
                      u < s' /\ s' < b + (compileAPMATree b ch).length) /\
                    (forall s', botOpt = some s' ->
                      u < s' /\ s' < b + (compileAPMATree b ch).length)
                | _ => True) ->
            pPre.length = nid ->
            states = pPre ++ (compileAPMABranches nid bs).2.1 ++ pPost ->
            nid <= s -> s < nid + (compileAPMABranches nid bs).2.1.length ->
            match states[s]? with
            | some (APMAState.matchSt _ edges botOpt) =>
                (forall f' s', Membership.mem edges (f', s') ->
                  s < s' /\ s' < nid + (compileAPMABranches nid bs).2.1.length) /\
                (forall s', botOpt = some s' ->
                  s < s' /\ s' < nid + (compileAPMABranches nid bs).2.1.length)
            | _ => True := by
          intro bs
          induction bs with
          | nil =>
            intro pPre pPost nid _ _ _ hs_ge hs_lt
            have hs_lt0 : s < nid := by simpa [compileAPMABranches] using hs_lt
            exact False.elim (Nat.not_lt_of_ge hs_ge hs_lt0)
          | cons pr rest ihr =>
            cases pr with | mk f0 ch0 =>
              intro pPre pPost nid hih hpPre hst hs_ge hs_lt
              simp only [compileAPMABranches, List.length_append] at hst hs_lt
              cases Nat.lt_or_ge s (nid + (compileAPMATree nid ch0).length) with
              | inl hs_c =>
                have hres := hih f0 ch0 List.mem_cons_self states pPre
                  ((compileAPMABranches (nid + (compileAPMATree nid ch0).length) rest).2.1 ++ pPost)
                  nid hpPre (by rw [hst]; simp only [List.append_assoc]) s hs_ge hs_c
                cases hm : states[s]? with
                | none => rw [hm] at hres; exact hres
                | some st =>
                  cases st with
                  | finalSt _ => rw [hm] at hres; exact hres
                  | matchSt pos' edges' botOpt' =>
                    rw [hm] at hres
                    refine And.intro (fun f' s' hmem => ?_) (fun s' hbot => ?_)
                    . have hbd := hres.1 f' s' hmem
                      exact And.intro hbd.1 (Nat.lt_of_lt_of_le hbd.2
                        (by
                          simp only [compileAPMABranches, List.length_append]
                          exact Nat.add_le_add_left (Nat.le_add_right _ _) _))
                    . have hbd := hres.2 s' hbot
                      exact And.intro hbd.1 (Nat.lt_of_lt_of_le hbd.2
                        (by
                          simp only [compileAPMABranches, List.length_append]
                          exact Nat.add_le_add_left (Nat.le_add_right _ _) _))
              | inr hs_r =>
                have hres := ihr (pPre ++ compileAPMATree nid ch0) pPost
                  (nid + (compileAPMATree nid ch0).length)
                  (fun f' ch' hm => hih f' ch' (List.mem_cons_of_mem (f0, ch0) hm))
                  (by simp [List.length_append, hpPre])
                  (by rw [hst]; simp only [List.append_assoc])
                  hs_r (by rw [Nat.add_assoc]; exact hs_lt)
                cases hm : states[s]? with
                | none => rw [hm] at hres; exact hres
                | some st =>
                  cases st with
                  | finalSt _ => rw [hm] at hres; exact hres
                  | matchSt pos' edges' botOpt' =>
                    rw [hm] at hres
                    refine And.intro (fun f' s' hmem => ?_) (fun s' hbot => ?_)
                    . have hbd := hres.1 f' s' hmem
                      exact And.intro hbd.1 (by
                        simp only [compileAPMABranches, List.length_append]
                        rw [<- Nat.add_assoc]; exact hbd.2)
                    . have hbd := hres.2 s' hbot
                      exact And.intro hbd.1 (by
                        simp only [compileAPMABranches, List.length_append]
                        rw [<- Nat.add_assoc]; exact hbd.2)
        have hres := hb_sub fBranches (pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
          (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)])
          (optCompiledStates (compileAPMABranches (base + 1) fBranches).2.2 botBranch ++ post) (base + 1) ihF
          (by simp [List.length_append, hpre])
          (by
            rw [hstates, compileAPMATree_match_eq]
            simp only [List.append_assoc])
          hs_gt (by rw [<- h_end_eq]; exact hs_in_f)
        cases hm : states[s]? with
        | none => rw [hm] at hres; exact hres
        | some st =>
          cases st with
          | finalSt _ => rw [hm] at hres; exact hres
          | matchSt pos' edges' botOpt' =>
            rw [hm] at hres
            refine And.intro (fun f' s' hmem => ?_) (fun s' hbot => ?_)
            . have hbd := hres.1 f' s' hmem
              exact And.intro hbd.1 (Nat.lt_of_lt_of_le hbd.2
                (by rw [htotal_eq, h_end_eq]; exact Nat.le_add_right _ _))
            . have hbd := hres.2 s' hbot
              exact And.intro hbd.1 (Nat.lt_of_lt_of_le hbd.2
                (by rw [htotal_eq, h_end_eq]; exact Nat.le_add_right _ _))
      | inr hs_ge_end =>
        cases botBranch with
        | none =>
          rw [htotal_eq, optCompiledLen, Nat.add_zero] at hs2
          exact False.elim (Nat.not_lt_of_ge hs_ge_end hs2)
        | some bt =>
          have hs_lt_bt : s < (compileAPMABranches (base + 1) fBranches).2.2 +
              (compileAPMATree (compileAPMABranches (base + 1) fBranches).2.2 bt).length := by
            rw [htotal_eq] at hs2
            exact hs2
          have hres := ihBot bt rfl states
            (pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
              (some (compileAPMABranches (base + 1) fBranches).2.2)] ++
              (compileAPMABranches (base + 1) fBranches).2.1)
            post (compileAPMABranches (base + 1) fBranches).2.2
            (by rw [List.length_append, List.length_append, List.length_singleton, hpre, <- h_end_eq])
            (by rw [hstates]; simp only [compileAPMATree, List.append_assoc, List.cons_append, List.nil_append])
            s hs_ge_end hs_lt_bt
          have htot2 : (compileAPMABranches (base + 1) fBranches).2.2 +
              (compileAPMATree (compileAPMABranches (base + 1) fBranches).2.2 bt).length =
              base + (compileAPMATree base (.matchNode pos fBranches (some bt))).length :=
            htotal_eq.symm
          rw [htot2] at hres
          exact hres

/-- Compiled `APMA` is always `ForwardOrdered`. -/
theorem compileAPMA_forwardOrdered {F I : Type} (tree : APMATree F I) :
    (compileAPMA tree).ForwardOrdered := by
  intro s
  cases Nat.lt_or_ge s (compileAPMA tree).states.length with
  | inl hlt =>
    have hlt' : s < 0 + (compileAPMATree 0 tree).length := by
      rw [Nat.zero_add]; exact hlt
    have h := forwardOrdered_and_bounds_compileAPMATree tree (compileAPMATree 0 tree) [] [] 0 rfl
      (by simp) s (Nat.zero_le s) hlt'
    simp only [compileAPMA, Nat.zero_add] at h |-
    exact h
  | inr hge =>
    have hnone : (compileAPMA tree).states[s]? = none := List.getElem?_eq_none hge
    rw [hnone]
    trivial

/-- Key simulation theorem: `matchAPMAFrom` at any `SliceMatchesTree` index equals `evalAPMATree`
(and likewise `evalDepthAPMAFrom` equals `evalDepthAPMATree`). -/
theorem matchAPMA_slice_eq {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) (t : Term F W) :
    forall (tree : APMATree F I) (base : Nat),
      SliceMatchesTree M.states base tree ->
      matchAPMAFrom M hord t base = evalAPMATree tree t /\
      evalDepthAPMAFrom M hord t base = evalDepthAPMATree tree t := by
  intro tree
  refine APMATree.ind (P := fun tr =>
    forall (base : Nat),
      SliceMatchesTree M.states base tr ->
      matchAPMAFrom M hord t base = evalAPMATree tr t /\
      evalDepthAPMAFrom M hord t base = evalDepthAPMATree tr t) ?_ ?_ tree
  . intro pats base hslice
    have hget := getElem?_of_sliceMatchesTree hslice (k := 0) (by simp [compileAPMATree])
    rw [Nat.add_zero] at hget
    have hget' : M.states[base]? = some (.finalSt pats) := hget
    rw [matchAPMAFrom_final hord t hget', evalDepthAPMAFrom_final hord t hget']
    rw [evalAPMATree_final, evalDepthAPMATree_final]
    exact And.intro rfl rfl
  . intro pos fBranches botBranch ihF ihBot base hslice
    have hget := getElem?_of_sliceMatchesTree hslice (k := 0) (by
      rw [length_compileAPMATree]; exact apmaTree_size_pos _)
    rw [Nat.add_zero, compileAPMATree_match_head] at hget
    cases hslice with | intro pre rest =>
      cases rest with | intro post hpair =>
        have hpre := hpair.1
        have hstates := hpair.2
        have hbr_states : M.states = (pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
            (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)]) ++
            (compileAPMABranches (base + 1) fBranches).2.1 ++
            (optCompiledStates (compileAPMABranches (base + 1) fBranches).2.2 botBranch ++ post) := by
          rw [hstates, compileAPMATree_match_eq]
          simp only [List.append_assoc]
        have hbr_slice := slice_of_compileAPMABranches (F := F) (I := I) (nid := base + 1)
          (fBranches := fBranches) (by simp [List.length_append, hpre]) hbr_states
        have hbot_eq : match botBranch with
            | none => True
            | some bt =>
                let botId := (compileAPMABranches (base + 1) fBranches).2.2
                matchAPMAFrom M hord t botId = evalAPMATree bt t /\
                evalDepthAPMAFrom M hord t botId = evalDepthAPMATree bt t := by
          cases botBranch with
          | none => trivial
          | some bt =>
            refine ihBot bt rfl (compileAPMABranches (base + 1) fBranches).2.2 ?_
            have hbr_end := (spec_compileAPMABranches fBranches (base + 1))
            refine Exists.intro (pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
                (some (compileAPMABranches (base + 1) fBranches).2.2)] ++
                (compileAPMABranches (base + 1) fBranches).2.1)
              (Exists.intro post (And.intro ?_ ?_))
            . simp only [List.length_append, List.length_singleton, hpre, hbr_end.1, hbr_end.2]
            . rw [hstates, compileAPMATree_match_eq]
              simp only [optBotTarget, optCompiledStates, List.append_assoc, List.cons_append, List.nil_append]
        cases hhd : termHeadFun? t pos with
        | none =>
          rw [matchAPMAFrom_match_head_none hord t hget hhd]
          rw [evalDepthAPMAFrom_match_head_none hord t hget hhd]
          rw [evalAPMATree_match_head_none pos fBranches botBranch t hhd]
          rw [evalDepthAPMATree_match_head_none pos fBranches botBranch t hhd]
          cases botBranch with
          | none => simp [optBotTarget]
          | some bt =>
            simp only [optBotTarget]
            exact And.intro hbot_eq.1 (congrArg (fun n => 1 + n) hbot_eq.2)
        | some f =>
          cases hl : assocLookup fBranches f with
          | some child =>
            have hmem := mem_of_assocLookup_eq_some hl
            cases hbr_slice.1 f child hl with | intro childId hc =>
              rw [matchAPMAFrom_match_edge_some hord t hget hhd hc.1]
              rw [evalDepthAPMAFrom_match_edge_some hord t hget hhd hc.1]
              rw [evalAPMATree_match_edge_some hhd hl]
              rw [evalDepthAPMATree_match_edge_some hhd hl]
              have hch := ihF f child hmem childId hc.2
              exact And.intro hch.1 (congrArg (fun n => 1 + n) hch.2)
          | none =>
            have hl2 : assocLookup (compileAPMABranches (base + 1) fBranches).1 f = none := by
              cases hl_c : assocLookup (compileAPMABranches (base + 1) fBranches).1 f with
              | none => rfl
              | some cid =>
                cases hbr_slice.2 f cid hl_c with | intro ch' hch' =>
                  rw [hl] at hch'; cases hch'.1
            rw [matchAPMAFrom_match_edge_none hord t hget hhd hl2]
            rw [evalDepthAPMAFrom_match_edge_none hord t hget hhd hl2]
            rw [evalAPMATree_match_edge_none hhd hl]
            rw [evalDepthAPMATree_match_edge_none hhd hl]
            cases botBranch with
            | none => simp [optBotTarget]
            | some bt =>
              simp only [optBotTarget]
              exact And.intro hbot_eq.1 (congrArg (fun n => 1 + n) hbot_eq.2)

/-- Top-level evaluation simulation: `matchAPMAFrom (compileAPMA tree) ... t 0 = evalAPMATree tree t`. -/
theorem matchAPMA_compile_eq {F W I : Type} [DecidableEq F]
    (tree : APMATree F I) (t : Term F W) :
    matchAPMAFrom (compileAPMA tree) (compileAPMA_forwardOrdered tree) t 0 = evalAPMATree tree t /\
    evalDepthAPMAFrom (compileAPMA tree) (compileAPMA_forwardOrdered tree) t 0 = evalDepthAPMATree tree t :=
  matchAPMA_slice_eq (compileAPMA_forwardOrdered tree) t tree 0 (sliceMatchesTree_root tree)

/-! ## Section 3: APMA Construction (`Alg. 2`) and `pendingPosCount` Termination -/

/-- Boolean prefix variable check (`[ErkensLaveaux21-P2-4]`): `true` iff `ell` has a variable
at some ancestor `pos'` with `Pos.prefix pos' pos`. -/
def hasVarPrefixB {F V : Type} (ell : Term F V) (pos : Pos) : Bool :=
  match ell, pos with
  | .var _, _ => true
  | .app _ _, [] => false
  | .app _ ts, i :: p =>
      match getChild1? ts i with
      | none => false
      | some c => hasVarPrefixB c p

/-- `hasVarPrefixB ell pos = true` holds if and only if `ell` has a variable at some `pos' <= pos`. -/
theorem hasVarPrefixB_iff {F V : Type} (ell : Term F V) (pos : Pos) :
    hasVarPrefixB ell pos = true <->
      Exists fun pos' : Pos => Pos.prefix pos' pos /\ Exists fun x : V => termSubterm? ell pos' = some (.var x) := by
  induction pos generalizing ell with
  | nil =>
    cases ell with
    | var x =>
      simp only [hasVarPrefixB, true_iff]
      exact Exists.intro [] (And.intro (Pos.prefix_refl []) (Exists.intro x rfl))
    | app f ts =>
      simp only [hasVarPrefixB, Bool.false_eq_true, false_iff]
      intro h
      cases h with | intro pos' hp =>
        cases hp.1 with | intro r hr =>
          have hnil : pos' = [] := by
            cases pos' with
            | nil => rfl
            | cons _ _ => cases hr
          subst hnil
          cases hp.2 with | intro x hx => cases hx
  | cons i p ih =>
    cases ell with
    | var x =>
      simp only [hasVarPrefixB, true_iff]
      exact Exists.intro [] (And.intro (Exists.intro (i :: p) rfl) (Exists.intro x rfl))
    | app f ts =>
      simp only [hasVarPrefixB]
      cases hc : getChild1? ts i with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        intro h
        cases h with | intro pos' hp =>
          cases hp.1 with | intro r hr =>
            cases pos' with
            | nil => cases hp.2 with | intro x hx => cases hx
            | cons j q =>
              simp only [List.cons_append, List.cons.injEq] at hr
              have hij : j = i := hr.1
              subst hij
              cases hp.2 with | intro x hx =>
                simp only [termSubterm?, hc] at hx
                cases hx
      | some c =>
        simp only [ih c]
        constructor
        . intro h
          cases h with | intro q hq =>
            cases hq.1 with | intro r hr =>
              exact Exists.intro (i :: q) (And.intro (Exists.intro r (by simp [hr]))
                (by simp only [termSubterm?, hc]; exact hq.2))
        . intro h
          cases h with | intro pos' hp =>
            cases hp.1 with | intro r hr =>
              cases pos' with
              | nil => cases hp.2 with | intro x hx => cases hx
              | cons j q =>
                simp only [List.cons_append, List.cons.injEq] at hr
                have hij : j = i := hr.1
                subst hij
                cases hp.2 with | intro x hx =>
                  simp only [termSubterm?, hc] at hx
                  exact Exists.intro q (And.intro (Exists.intro r hr.2) (Exists.intro x hx))

/-- Strictly decreasing termination measure for `constructAPMA`: count of positions in `allPos`
that are still variable or unexpanded in `pref`. -/
def pendingPosCount {F : Type} (allPos : List Pos) (pref : PrefTerm F) : Nat :=
  (allPos.filter (fun p => !(prefIsNonVarAt pref p))).length

/-- Replacing a `.var vp` at `pos in allPos` by an `.app` strictly decreases `pendingPosCount`. -/
theorem pendingPosCount_replace_app_lt {F : Type} (allPos : List Pos) (pref : PrefTerm F)
    {pos vp : Pos} {f : F} {args : List (PrefTerm F)}
    (hmem : Membership.mem allPos pos) (hvar : prefSubterm? pref pos = some (.var vp)) :
    pendingPosCount allPos (prefReplace pref pos (.app f args)) < pendingPosCount allPos pref := by
  refine filter_length_lt_of_imp_witness ?_ hmem ?_ ?_
  . intro q hq
    simp only [Bool.not_eq_true'] at hq |-
    cases hpre : prefIsNonVarAt pref q with
    | false => rfl
    | true =>
      have hrep := prefIsNonVarAt_replace_of_var (u := .app f args) hvar q hpre
      rw [hrep] at hq
      cases hq
  . simp only [prefIsNonVarAt, hvar, Bool.not_false]
  . simp only [prefIsNonVarAt, prefSubterm?_replace_self (.app f args) hvar, Bool.not_true]

/-- Replacing a `.var vp` at `pos in allPos` by a `.bot` strictly decreases `pendingPosCount`. -/
theorem pendingPosCount_replace_bot_lt {F : Type} (allPos : List Pos) (pref : PrefTerm F)
    {pos vp : Pos} {fs : List F}
    (hmem : Membership.mem allPos pos) (hvar : prefSubterm? pref pos = some (.var vp)) :
    pendingPosCount allPos (prefReplace pref pos (.bot pos fs)) < pendingPosCount allPos pref := by
  refine filter_length_lt_of_imp_witness ?_ hmem ?_ ?_
  . intro q hq
    simp only [Bool.not_eq_true'] at hq |-
    cases hpre : prefIsNonVarAt pref q with
    | false => rfl
    | true =>
      have hrep := prefIsNonVarAt_replace_of_var (u := .bot pos fs) hvar q hpre
      rw [hrep] at hq
      cases hq
  . simp only [prefIsNonVarAt, hvar, Bool.not_false]
  . simp only [prefIsNonVarAt, prefSubterm?_replace_self (.bot pos fs) hvar, Bool.not_true]

/-- Validity predicate for an APMA position selection oracle: always returns an element of `work` when non-empty. -/
def SelectValid (select : List Pos -> Pos) : Prop :=
  forall work : List Pos, Not (work = []) -> Membership.mem work (select work)

/-- Safe wrapper around an arbitrary `select` oracle guaranteeing in-range selection while agreeing
with `select` whenever `SelectValid select` holds. -/
def safeSelectPos (select : List Pos -> Pos) (work : List Pos) (hne : Not (work = [])) : Pos :=
  let cand := select work
  if Membership.mem work cand then cand
  else
    match work with
    | p :: _ => p
    | [] => False.elim (hne rfl)

/-- Under `SelectValid select`, `safeSelectPos` returns `select work`. -/
theorem safeSelectPos_eq_of_valid {select : List Pos -> Pos} (hsel : SelectValid select)
    {work : List Pos} (hne : Not (work = [])) :
    safeSelectPos select work hne = select work := by
  unfold safeSelectPos
  have hm : Membership.mem work (select work) := hsel work hne
  simp [hm]

/-- `safeSelectPos` always returns a member of `work`. -/
theorem safeSelectPos_mem (select : List Pos -> Pos) {work : List Pos} (hne : Not (work = [])) :
    Membership.mem work (safeSelectPos select work hne) := by
  unfold safeSelectPos
  by_cases hm : Membership.mem work (select work)
  . simp [hm]
  . simp only [hm, ite_false]
    cases work with
    | nil => exact False.elim (hne rfl)
    | cons p ps => exact List.mem_cons_self

/-- Active worklist `work(pref, L', prune)` (`Alg. 2` vs `Lem. 3.10`): if `prune = true`, removes
frontier positions where no pattern in `L'` has a function symbol. -/
def apmaWork {F I : Type} (L' : List (IndexedPattern F Pos I)) (pref : PrefTerm F)
    (prune : Bool) : List Pos :=
  let fr := prefFringe pref
  if prune then fr.filter (fun p => L'.any (fun pr => (termHeadFun? pr.1 p).isSome)) else fr

/-- Every position in `apmaWork L' pref prune` belongs to `prefFringe pref`. -/
theorem mem_prefFringe_of_mem_apmaWork {F I : Type} {L' : List (IndexedPattern F Pos I)}
    {pref : PrefTerm F} {prune : Bool} {p : Pos}
    (hp : Membership.mem (apmaWork L' pref prune) p) :
    Membership.mem (prefFringe pref) p := by
  unfold apmaWork at hp
  cases prune with
  | false => exact hp
  | true => exact (List.mem_filter.mp hp).1

/-- All defined positions across all patterns in `L`. -/
def patternsAllPositions {F I : Type} (L : List (IndexedPattern F Pos I)) : List Pos :=
  dedupList (L.flatMap (fun pr => termPositions pr.1))

/-- Recursive `APMATree` builder (`Alg. 2`) parameterized by arity `ar`, patterns `L`, selection
function `select`, and pruning flag `prune`, terminating via `pendingPosCount allPos pref`. -/
def constructAPMATreeAux {F I : Type} [DecidableEq F] (ar : F -> Nat)
    (L : List (IndexedPattern F Pos I)) (allPos : List Pos)
    (select : List Pos -> Pos) (prune : Bool) (pref : PrefTerm F) : APMATree F I :=
  let L' := L.filter (fun pr => prefUnifiesB pr.1 pref)
  let work := apmaWork L' pref prune
  if hwork : work = [] then
    .final L'
  else
    let pos := safeSelectPos select work hwork
    if hpos : Membership.mem allPos pos then
      match hsub : prefSubterm? pref pos with
      | some (.var _) =>
          let fs := dedupList (L'.filterMap (fun pr => termHeadFun? pr.1 pos))
          let fBranches := fs.attach.map (fun x =>
            let f := x.1
            let prefF := prefReplace pref pos (.app f (prefVars pos (ar f)))
            have : pendingPosCount allPos prefF < pendingPosCount allPos pref :=
              pendingPosCount_replace_app_lt allPos pref hpos hsub
            (f, constructAPMATreeAux ar L allPos select prune prefF))
          let botBranch :=
            if L'.any (fun pr => hasVarPrefixB pr.1 pos) then
              let prefBot := prefReplace pref pos (.bot pos fs)
              have : pendingPosCount allPos prefBot < pendingPosCount allPos pref :=
                pendingPosCount_replace_bot_lt allPos pref hpos hsub
              some (constructAPMATreeAux ar L allPos select prune prefBot)
            else
              none
          .matchNode pos fBranches botBranch
      | _ => .final L'
    else
      .final L'
termination_by pendingPosCount allPos pref

/-- Construct an `APMATree` from patterns `L` starting at root prefix `.var []`. -/
def constructAPMATree {F I : Type} [DecidableEq F] (ar : F -> Nat)
    (L : List (IndexedPattern F Pos I)) (select : List Pos -> Pos) (prune : Bool) : APMATree F I :=
  constructAPMATreeAux ar L (patternsAllPositions L) select prune (.var [])

/-- Construct a literal `Def. 3.2` finite-state `APMA` (`Alg. 2`) from patterns `L`. -/
def constructAPMA {F I : Type} [DecidableEq F] (ar : F -> Nat)
    (L : List (IndexedPattern F Pos I)) (select : List Pos -> Pos) (prune : Bool) : APMA F I :=
  compileAPMA (constructAPMATree ar L select prune)

/-- Root precondition on input pattern family `L` (`[ErkensLaveaux21-P2-2]`): non-empty list of
non-variable position-annotated well-arity patterns. -/
def APMARootPrecond {F I : Type} (ar : F -> Nat) (L : List (IndexedPattern F Pos I)) : Prop :=
  Not (L = []) /\
  forall pr, Membership.mem L pr ->
    TermIsPattern pr.1 /\ IsPosAnnotated pr.1 /\ pr.1.WellArity ar

/-- Evaluation of constructed `APMA` starting at `s0 = 0` (`matchAPMA`). -/
def matchAPMA {F W I : Type} [DecidableEq F] (ar : F -> Nat)
    (L : List (IndexedPattern F Pos I)) (select : List Pos -> Pos) (prune : Bool)
    (t : Term F W) : List (IndexedPattern F Pos I) :=
  let tree := constructAPMATree ar L select prune
  matchAPMAFrom (compileAPMA tree) (compileAPMA_forwardOrdered tree) t 0

/-! ## Section 4: Correctness Proofs (`Lem. 3.3` - `Lem. 3.7` and `Thm. 3.8`) -/

/-- Reading `setChild1 xs i v` at index `k` when `k + 1 = i` yields `v`. -/
theorem getElem_setChild1_eq {alpha : Type} (xs : List alpha) (k i : Nat) (v : alpha)
    (hk : k < (setChild1 xs i v).length) (hki : k + 1 = i) :
    (setChild1 xs i v)[k]'hk = v := by
  cases i with
  | zero => cases hki
  | succ m =>
    have hkm : m = k := Nat.succ.inj hki.symm
    subst hkm
    simp [setChild1]

/-- Pointwise implication `(fun e => prefUnifiesB e u1) -> (fun e => prefUnifiesB e u2)` lifts through `prefReplace`. -/
theorem prefUnifiesB_replace_congr {F : Type} [DecidableEq F] {u1 u2 : PrefTerm F}
    (hu : forall e : Term F Pos, prefUnifiesB e u1 = true -> prefUnifiesB e u2 = true) :
    forall (q : Pos) (e : Term F Pos) (pr : PrefTerm F),
      prefUnifiesB e (prefReplace pr q u1) = true ->
      prefUnifiesB e (prefReplace pr q u2) = true := by
  intro q
  induction q with
  | nil => intro e _ he; exact hu e he
  | cons u qs ihq =>
    intro e pr he
    cases e with
    | var _ => simp [prefUnifiesB]
    | app g' es =>
      cases pr with
      | var _ => exact he
      | bot _ _ => exact he
      | app h' ps' =>
        simp only [prefReplace] at he |-
        cases hc' : getChild1? ps' u with
        | none => rw [hc'] at he; dsimp only at he |-; exact he
        | some c' =>
          rw [hc'] at he
          dsimp only at he |-
          simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at he |-
          have hlen_he : es.length = ps'.length := by
            have h0 := he.1.2
            rw [length_setChild1] at h0
            exact h0
          refine And.intro (And.intro he.1.1 (by rw [length_setChild1]; exact hlen_he)) ?_
          have hl := (prefUnifiesListB_iff es (setChild1 ps' u (prefReplace c' qs u1))).mp he.2
          refine (prefUnifiesListB_iff es (setChild1 ps' u (prefReplace c' qs u2))).mpr
            (And.intro (by rw [length_setChild1]; exact hlen_he) (fun j hj1 hj2 => ?_))
          have hj2' : j < (setChild1 ps' u (prefReplace c' qs u1)).length := by
            rw [length_setChild1] at hj2 |-; exact hj2
          have hj_mem := hl.2 j hj1 hj2'
          by_cases hju : j + 1 = u
          . rw [getElem_setChild1_eq ps' j u _ hj2' hju] at hj_mem
            rw [getElem_setChild1_eq ps' j u _ hj2 hju]
            exact ihq es[j] c' hj_mem
          . cases u with
            | zero => cases hc'
            | succ m =>
              have hmk : Not (m = j) := fun heq => hju (congrArg Nat.succ heq.symm)
              have hj_ps : j < ps'.length := by rw [<- length_setChild1 ps' (m + 1) _]; exact hj2
              have h1 : (setChild1 ps' (m + 1) (prefReplace c' qs u1))[j]'hj2' =
                  ps'[j]'hj_ps := by simp [setChild1, List.getElem_set_ne hmk]
              have h2 : (setChild1 ps' (m + 1) (prefReplace c' qs u2))[j]'hj2 =
                  ps'[j]'hj_ps := by simp [setChild1, List.getElem_set_ne hmk]
              rw [h1] at hj_mem
              rw [h2]
              exact hj_mem

/-- Replacing `.var vp` at `pos` with `.app f (prefVars pos (ar f))` preserves unification
whenever `ell` is well-arity and has head `f` at `pos`. -/
theorem prefUnifiesB_replace_app_of_head {F : Type} [DecidableEq F] {ar : F -> Nat}
    {ell : Term F Pos} {pref : PrefTerm F} {pos vp : Pos} {f : F}
    (hwell : ell.WellArity ar)
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hunif : prefUnifiesB ell pref = true)
    (hhead : termHeadFun? ell pos = some f) :
    prefUnifiesB ell (prefReplace pref pos (.app f (prefVars pos (ar f)))) = true := by
  induction pos generalizing ell pref with
  | nil =>
    cases hvar
    cases ell with
    | var _ => cases hhead
    | app g ts =>
      simp only [termHeadFun?, termSubterm?] at hhead
      cases hhead
      cases hwell with | app hlen _ =>
        simp only [prefReplace, prefUnifiesB, beq_self_eq_true, Bool.true_and, prefVars_length, hlen]
        refine (prefUnifiesListB_iff ts (prefVars [] (ar f))).mpr
          (And.intro (by rw [prefVars_length]; exact hlen) (fun i _ hi2 => ?_))
        have hk_eq : (prefVars [] (ar f))[i]'hi2 = .var ([] ++ [i + 1]) := by
          simp [prefVars]
        rw [hk_eq]
        cases ts[i] <;> simp [prefUnifiesB]
  | cons i p ih =>
    cases ell with
    | var _ => cases hhead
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
          simp only [termHeadFun?, termSubterm?] at hhead
          cases hct : getChild1? ts i with
          | none => rw [hct] at hhead; cases hhead
          | some ct =>
            rw [hct] at hhead
            cases hwell with | app _ hts =>
              simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif
              have hgh : g = h := hunif.1.1
              have hlen : ts.length = ps.length := hunif.1.2
              have hlist := (prefUnifiesListB_iff ts ps).mp hunif.2
              simp only [prefReplace, hc]
              simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq]
              refine And.intro (And.intro hgh (by rw [length_setChild1]; exact hlen)) ?_
              refine (prefUnifiesListB_iff ts
                (setChild1 ps i (prefReplace c p (.app f (prefVars (i :: p) (ar f)))))).mpr
                (And.intro (by rw [length_setChild1]; exact hlen) (fun k hk1 hk2 => ?_))
              have hk_ps : k < ps.length := by rw [<- length_setChild1 ps i _]; exact hk2
              by_cases hki : k + 1 = i
              . have hki' : k + 1 = i := hki
                rw [<- hki'] at hc hct
                have hset := getElem_setChild1_eq ps k i
                  (prefReplace c p (.app f (prefVars (i :: p) (ar f)))) hk2 hki'
                have hc_eq : ps[k]'hk_ps = c := by
                  simp only [getChild1?, List.getElem?_eq_getElem hk_ps] at hc
                  exact Option.some.inj hc
                have hct_eq : ts[k]'hk1 = ct := by
                  simp only [getChild1?, List.getElem?_eq_getElem hk1] at hct
                  exact Option.some.inj hct
                rw [hset]
                have hunif_c : prefUnifiesB ct c = true := by
                  rw [<- hct_eq, <- hc_eq]; exact hlist.2 k hk1 hk_ps
                have hwell_ct : ct.WellArity ar := by
                  rw [<- hct_eq]; exact hts ts[k] (List.getElem_mem hk1)
                have hrep := ih hwell_ct hvar hunif_c hhead
                rw [hct_eq]
                refine prefUnifiesB_replace_congr (fun e he => ?_) p ct c hrep
                cases e with
                | var _ => simp [prefUnifiesB]
                | app f' ts' =>
                  simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq, prefVars_length] at he |-
                  refine And.intro he.1 ?_
                  have hl := (prefUnifiesListB_iff ts' (prefVars p (ar f))).mp he.2
                  refine (prefUnifiesListB_iff ts' (prefVars (i :: p) (ar f))).mpr
                    (And.intro (by rw [prefVars_length, <- prefVars_length p (ar f)]; exact hl.1)
                      (fun j _ hj2 => ?_))
                  have hj_eq : (prefVars (i :: p) (ar f))[j]'hj2 = .var ((i :: p) ++ [j + 1]) := by
                    simp [prefVars]
                  rw [hj_eq]
                  cases ts'[j] <;> simp [prefUnifiesB]
              . have hset : (setChild1 ps i
                  (prefReplace c p (.app f (prefVars (i :: p) (ar f)))))[k]'hk2 = ps[k]'hk_ps := by
                  cases i with
                  | zero => cases hc
                  | succ m =>
                    have hkm : Not (m = k) := fun heq => hki (congrArg Nat.succ heq.symm)
                    simp [setChild1, List.getElem_set_ne hkm]
                rw [hset]
                exact hlist.2 k hk1 hk_ps

/-- Replacing `.var vp` at `pos` with `.bot pos fs` preserves unification whenever `ell` has a
variable at some `pos' <= pos`. -/
theorem prefUnifiesB_replace_bot_of_varPrefix {F : Type} [DecidableEq F]
    {ell : Term F Pos} {pref : PrefTerm F} {pos vp : Pos} {fs : List F}
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hunif : prefUnifiesB ell pref = true)
    (hvp : hasVarPrefixB ell pos = true) :
    prefUnifiesB ell (prefReplace pref pos (.bot pos fs)) = true := by
  induction pos generalizing ell pref with
  | nil =>
    cases hvar
    cases ell with
    | var _ => simp [prefUnifiesB]
    | app _ _ => cases hvp
  | cons i p ih =>
    cases ell with
    | var _ => simp [prefUnifiesB]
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
          simp only [hasVarPrefixB] at hvp
          cases hct : getChild1? ts i with
          | none => rw [hct] at hvp; cases hvp
          | some ct =>
            rw [hct] at hvp
            simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif
            have hgh : g = h := hunif.1.1
            have hlen : ts.length = ps.length := hunif.1.2
            have hlist := (prefUnifiesListB_iff ts ps).mp hunif.2
            simp only [prefReplace, hc]
            simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq]
            refine And.intro (And.intro hgh (by rw [length_setChild1]; exact hlen)) ?_
            refine (prefUnifiesListB_iff ts (setChild1 ps i (prefReplace c p (.bot (i :: p) fs)))).mpr
              (And.intro (by rw [length_setChild1]; exact hlen) (fun k hk1 hk2 => ?_))
            have hk_ps : k < ps.length := by rw [<- length_setChild1 ps i _]; exact hk2
            by_cases hki : k + 1 = i
            . rw [<- hki] at hc hct
              have hset := getElem_setChild1_eq ps k i (prefReplace c p (.bot (i :: p) fs)) hk2 hki
              have hc_eq : ps[k]'hk_ps = c := by
                simp only [getChild1?, List.getElem?_eq_getElem hk_ps] at hc
                exact Option.some.inj hc
              have hct_eq : ts[k]'hk1 = ct := by
                simp only [getChild1?, List.getElem?_eq_getElem hk1] at hct
                exact Option.some.inj hct
              rw [hset]
              have hunif_c : prefUnifiesB ct c = true := by
                rw [<- hct_eq, <- hc_eq]; exact hlist.2 k hk1 hk_ps
              have hrep := ih hvar hunif_c hvp
              rw [hct_eq]
              refine prefUnifiesB_replace_congr (fun e he => ?_) p ct c hrep
              cases e with
              | var _ => simp [prefUnifiesB]
              | app f' ts' => simp [prefUnifiesB] at he |-; exact he
            . have hset : (setChild1 ps i (prefReplace c p (.bot (i :: p) fs)))[k]'hk2 = ps[k]'hk_ps := by
                cases i with
                | zero => cases hc
                | succ m =>
                  have hkm : Not (m = k) := fun heq => hki (congrArg Nat.succ heq.symm)
                  simp [setChild1, List.getElem_set_ne hkm]
              rw [hset]
              exact hlist.2 k hk1 hk_ps

/-- If `pref[pos] = .bot q fs` and `ell` has head `f in fs` at `pos`, then `prefUnifiesB ell pref = false`. -/
theorem prefUnifiesB_false_of_bot_mem {F : Type} [DecidableEq F]
    {ell : Term F Pos} {pref : PrefTerm F} {pos q : Pos} {fs : List F} {f : F}
    (hbot : prefSubterm? pref pos = some (.bot q fs))
    (hhead : termHeadFun? ell pos = some f)
    (hmem : Membership.mem fs f) :
    prefUnifiesB ell pref = false := by
  refine Bool.eq_false_iff.mpr (fun hunif => ?_)
  induction pos generalizing ell pref with
  | nil =>
    cases hbot; cases ell with
    | var _ => cases hhead
    | app g ts =>
      simp only [termHeadFun?, termSubterm?] at hhead; cases hhead
      simp only [prefUnifiesB, Bool.not_eq_true'] at hunif
      rw [elem_eq_true_of_mem hmem] at hunif; cases hunif
  | cons i p ih =>
    cases pref with
    | var _ => cases hbot
    | bot _ _ => cases hbot
    | app h ps =>
      simp only [prefSubterm?] at hbot
      cases hc : getChild1? ps i with
      | none => rw [hc] at hbot; cases hbot
      | some c =>
        rw [hc] at hbot
        cases ell with
        | var _ => cases hhead
        | app g ts =>
          simp only [termHeadFun?, termSubterm?] at hhead
          cases hct : getChild1? ts i with
          | none => rw [hct] at hhead; cases hhead
          | some ct =>
            rw [hct] at hhead
            simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif
            have hlist := (prefUnifiesListB_iff ts ps).mp hunif.2
            have hbd := bounds_of_getChild1?_eq_some hc
            have hi2 : i - 1 < ps.length := by
              cases i with | zero => cases hc | succ m => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hbd.2
            have hi1 : i - 1 < ts.length := by rw [hunif.1.2]; exact hi2
            have hc_eq : ps[i - 1]'hi2 = c := Option.some.inj
              ((List.getElem?_eq_getElem hi2).symm.trans (by cases i with | zero => cases hc | succ m => exact hc))
            have hct_eq : ts[i - 1]'hi1 = ct := Option.some.inj
              ((List.getElem?_eq_getElem hi1).symm.trans (by cases i with | zero => cases hct | succ m => exact hct))
            exact ih hbot hhead (by rw [<- hct_eq, <- hc_eq]; exact hlist.2 (i - 1) hi1 hi2)

/-- Structural invariant characterizing every reachable state/subtree `(pref, tree)` produced by
`constructAPMATreeAux`, decoupling construction reasoning from the termination measure. -/
inductive ValidAPMANode {F I : Type} [DecidableEq F] (ar : F -> Nat)
    (L : List (IndexedPattern F Pos I)) (prune : Bool) : PrefTerm F -> APMATree F I -> Prop where
  | final_leaf (pref : PrefTerm F)
      (hwork : apmaWork (L.filter (fun pr => prefUnifiesB pr.1 pref)) pref prune = []) :
      ValidAPMANode ar L prune pref (.final (L.filter (fun pr => prefUnifiesB pr.1 pref)))
  | match_node (pref : PrefTerm F) (pos vp : Pos)
      (fBranches : List (Prod F (APMATree F I))) (botBranch : Option (APMATree F I))
      (hpos : Membership.mem (apmaWork (L.filter (fun pr => prefUnifiesB pr.1 pref)) pref prune) pos)
      (hvar : prefSubterm? pref pos = some (.var vp))
      (hfs : fBranches.map Prod.fst =
        dedupList ((L.filter (fun pr => prefUnifiesB pr.1 pref)).filterMap (fun pr => termHeadFun? pr.1 pos)))
      (hf_valid : forall f child, Membership.mem fBranches (f, child) ->
        ValidAPMANode ar L prune (prefReplace pref pos (.app f (prefVars pos (ar f)))) child)
      (hbot_isSome : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any (fun pr => hasVarPrefixB pr.1 pos) = true ->
        botBranch.isSome = true)
      (hbot_some : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any (fun pr => hasVarPrefixB pr.1 pos) = true ->
        forall bt, botBranch = some bt ->
          ValidAPMANode ar L prune
            (prefReplace pref pos (.bot pos (fBranches.map Prod.fst))) bt)
      (hbot_none : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any (fun pr => hasVarPrefixB pr.1 pos) = false ->
        botBranch = none) :
      ValidAPMANode ar L prune pref (.matchNode pos fBranches botBranch)

/-- Every variable node `.var vp` at `pos` in `pref` generated from `APMARootPrecond` lies in
`patternsAllPositions L`, has `PrefTerm.WellArity ar pref`, keeps `L' != []`, and preserves `BotNoHead`. -/
def NodeProps {F I : Type} [DecidableEq F] (ar : F -> Nat)
    (L : List (IndexedPattern F Pos I)) (pref : PrefTerm F) : Prop :=
  PrefTerm.WellArity ar pref /\
  (forall p, Membership.mem (prefFringe pref) p -> Membership.mem (patternsAllPositions L) p) /\
  Not (L.filter (fun pr => prefUnifiesB pr.1 pref) = []) /\
  (forall pr p q fs, Membership.mem (L.filter (fun pr => prefUnifiesB pr.1 pref)) pr ->
    prefSubterm? pref p = some (.bot q fs) -> termHeadFun? pr.1 p = none)

/-- Root `.var []` satisfies `NodeProps` under `APMARootPrecond ar L`. -/
theorem nodeProps_root {F I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (hroot : APMARootPrecond ar L) :
    NodeProps ar L (.var []) := by
  refine And.intro (PrefTerm.WellArity.var []) (And.intro ?_ (And.intro ?_ ?_))
  . intro p hp
    simp only [prefFringe, List.mem_singleton] at hp
    subst hp
    cases L with
    | nil => exact False.elim (hroot.1 rfl)
    | cons pr rest =>
      simp only [patternsAllPositions, mem_dedupList, List.mem_flatMap]
      refine Exists.intro pr (And.intro List.mem_cons_self ?_)
      exact (mem_termPositions_iff pr.1 []).mpr rfl
  . have hfilt : forall (xs : List (IndexedPattern F Pos I)),
        xs.filter (fun pr => prefUnifiesB pr.1 (.var [])) = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons pr rest ih =>
        have htrue : prefUnifiesB pr.1 (.var []) = true := by cases pr.1 <;> rfl
        simp only [List.filter_cons, htrue, ite_true, ih]
    rw [hfilt L]
    exact hroot.1
  . intro pr p q fs _ hbot
    cases p <;> cases hbot

/-- Any two positions satisfy `p <= q`, `q < p`, or `p || q`. -/
theorem pos_trichotomy (p q : Pos) : Pos.prefix p q \/ Pos.strictPrefix q p \/ Pos.parallel p q := by
  induction p generalizing q with
  | nil => exact Or.inl (Exists.intro q rfl)
  | cons i p ih =>
    cases q with
    | nil =>
      exact Or.inr (Or.inl (And.intro (Exists.intro (i :: p) rfl) (fun h => by cases h)))
    | cons j q =>
      by_cases hij : i = j
      . subst hij
        cases ih q with
        | inl hpq =>
          cases hpq with | intro r hr =>
            exact Or.inl (Exists.intro r (by simp [hr]))
        | inr hrest =>
          cases hrest with
          | inl hqp =>
            cases hqp.1 with | intro r hr =>
              exact Or.inr (Or.inl (And.intro (Exists.intro r (by simp [hr]))
                (fun he => hqp.2 (List.cons.inj he).2)))
          | inr hpar =>
            exact Or.inr (Or.inr (And.intro
              (fun h => hpar.1 (by cases h with | intro r hr => exact Exists.intro r (List.cons.inj hr).2))
              (fun h => hpar.2 (by cases h with | intro r hr => exact Exists.intro r (List.cons.inj hr).2))))
      . exact Or.inr (Or.inr (Pos.parallel_cons_of_ne hij p q))

/-- Replacing a `.var` position `pos` leaves every strict ancestor `p < pos` as an `.app` node. -/
theorem prefSubterm?_replace_of_strictPrefix {F : Type} (pref u : PrefTerm F)
    {p pos vp : Pos} (hstr : Pos.strictPrefix p pos)
    (hvar : prefSubterm? pref pos = some (.var vp)) :
    Exists fun f : F => Exists fun ps : List (PrefTerm F) =>
      prefSubterm? (prefReplace pref pos u) p = some (.app f ps) := by
  induction p generalizing pref pos with
  | nil =>
    cases pos with
    | nil => exact False.elim (hstr.2 rfl)
    | cons i pos' =>
      cases pref with
      | var _ => cases hvar
      | bot _ _ => cases hvar
      | app f ps =>
        simp only [prefSubterm?] at hvar
        cases hc : getChild1? ps i with
        | none => rw [hc] at hvar; cases hvar
        | some c =>
          simp only [prefReplace, hc, prefSubterm?]
          exact Exists.intro f (Exists.intro _ rfl)
  | cons j p' ih =>
    cases pos with
    | nil => cases hstr.1 with | intro r hr => cases hr
    | cons i pos' =>
      cases hstr.1 with | intro r hr =>
        simp only [List.cons_append, List.cons.injEq] at hr
        have hji : j = i := hr.1
        subst hji
        have hstr' : Pos.strictPrefix p' pos' :=
          And.intro (Exists.intro r hr.2) (fun he => hstr.2 (congrArg (List.cons j) he))
        cases pref with
        | var _ => cases hvar
        | bot _ _ => cases hvar
        | app f ps =>
          simp only [prefSubterm?] at hvar
          cases hc : getChild1? ps j with
          | none => rw [hc] at hvar; cases hvar
          | some c =>
            rw [hc] at hvar
            simp only [prefReplace, hc, prefSubterm?, getChild1?_setChild1_self hc]
            exact ih c hstr' hvar

/-- Replacing a `.var vp` at `pos` with `u` leaves non-`.app` subterms either inside `u` or unchanged. -/
theorem prefSubterm?_of_replace_nonapp {F : Type} (pref u : PrefTerm F)
    {pos p vp : Pos} {sub : PrefTerm F}
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hsub : prefSubterm? (prefReplace pref pos u) p = some sub)
    (hnonapp : forall f ps, Not (sub = .app f ps)) :
    (Exists fun r : Pos => p = pos ++ r /\ prefSubterm? u r = some sub) \/
      prefSubterm? pref p = some sub := by
  cases pos_trichotomy pos p with
  | inl hpq =>
    cases hpq with | intro r hr =>
      subst hr
      rw [prefSubterm?_append, prefSubterm?_replace_self u hvar] at hsub
      exact Or.inl (Exists.intro r (And.intro rfl hsub))
  | inr hrest =>
    cases hrest with
    | inl hstr =>
      cases prefSubterm?_replace_of_strictPrefix pref u hstr hvar with | intro g hgp =>
        cases hgp with | intro ps hps =>
          rw [hps] at hsub
          exact False.elim (hnonapp g ps (Option.some.inj hsub).symm)
    | inr hpar =>
      rw [prefSubterm?_replace_parallel pref u hpar] at hsub
      exact Or.inr hsub

/-- Stepping via an `f`-branch preserves `NodeProps`. -/
theorem nodeProps_step_app {F I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {pref : PrefTerm F} {pos vp : Pos} {f : F}
    (hroot : APMARootPrecond ar L) (hprops : NodeProps ar L pref)
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hf : Membership.mem (dedupList ((L.filter (fun pr => prefUnifiesB pr.1 pref)).filterMap
      (fun pr => termHeadFun? pr.1 pos))) f) :
    NodeProps ar L (prefReplace pref pos (.app f (prefVars pos (ar f)))) := by
  let pref' := prefReplace pref pos (.app f (prefVars pos (ar f)))
  have hwell' : PrefTerm.WellArity ar pref' :=
    prefReplace_wellArity hprops.1 (PrefTerm.WellArity.app (prefVars_length pos (ar f))
      (prefVars_wellArity ar pos (ar f)))
  rw [mem_dedupList, List.mem_filterMap] at hf
  cases hf with | intro pr0 hpr0 =>
    have hpr0_mem : Membership.mem L pr0 := (List.mem_filter.mp hpr0.1).1
    have hpr0_unif : prefUnifiesB pr0.1 pref = true := (List.mem_filter.mp hpr0.1).2
    have hpr0_head : termHeadFun? pr0.1 pos = some f := hpr0.2
    have hpr0_well : pr0.1.WellArity ar := (hroot.2 pr0 hpr0_mem).2.2
    refine And.intro hwell' (And.intro ?_ (And.intro ?_ ?_))
    . intro p hp
      have hp_var := (mem_prefFringe_iff pref' p).mp hp
      cases hp_var with | intro q hq =>
        cases prefSubterm?_of_replace_nonapp pref (.app f (prefVars pos (ar f))) hvar hq
            (fun _ _ h => by cases h) with
        | inr hsub_q => exact hprops.2.1 p ((mem_prefFringe_iff pref p).mpr (Exists.intro q hsub_q))
        | inl hex =>
          cases hex with | intro r hr =>
            have hp_eq := hr.1
            have hsub_r := hr.2
            subst hp_eq
            cases r with
            | nil => cases hsub_r
            | cons k r' =>
              simp only [prefSubterm?] at hsub_r
              cases hck : getChild1? (prefVars pos (ar f)) k with
              | none => rw [hck] at hsub_r; cases hsub_r
              | some c =>
                rw [hck] at hsub_r
                have hmem_c := mem_of_getChild1?_eq_some hck
                simp only [prefVars, List.mem_map] at hmem_c
                cases hmem_c with | intro idx hidx =>
                  rw [<- hidx.2] at hsub_r
                  have hr_nil : r' = [] := by
                    cases r' with | nil => rfl | cons _ _ => cases hsub_r
                  subst hr_nil
                  have hbd := bounds_of_getChild1?_eq_some hck
                  have hk_le : k <= ar f := by rw [prefVars_length] at hbd; exact hbd.2
                  have hpr0_sub : (termSubterm? pr0.1 (pos ++ [k])).isSome = true := by
                    simp only [termHeadFun?] at hpr0_head
                    cases hts : termSubterm? pr0.1 pos with
                    | none => rw [hts] at hpr0_head; cases hpr0_head
                    | some sub =>
                      rw [hts] at hpr0_head
                      cases sub with
                      | var _ => cases hpr0_head
                      | app g args =>
                        cases hpr0_head
                        have hsub_w := termSubterm?_wellArity hpr0_well hts
                        cases hsub_w with | app hlen_a _ =>
                          rw [<- hlen_a] at hk_le
                          cases getChild1?_of_bounds hbd.1 hk_le with | intro ch hch =>
                            have hsub_app := termSubterm?_append pr0.1 pos [k]
                            rw [hts] at hsub_app
                            simp only [termSubterm?, hch] at hsub_app
                            rw [hsub_app]; rfl
                  simp only [patternsAllPositions, mem_dedupList, List.mem_flatMap]
                  exact Exists.intro pr0 (And.intro hpr0_mem ((mem_termPositions_iff pr0.1 _).mpr hpr0_sub))
    . have hunif_pr0 : prefUnifiesB pr0.1 pref' = true :=
        prefUnifiesB_replace_app_of_head hpr0_well hvar hpr0_unif hpr0_head
      intro hnil
      have hm : Membership.mem (L.filter (fun pr => prefUnifiesB pr.1 pref')) pr0 :=
        List.mem_filter.mpr (And.intro hpr0_mem hunif_pr0)
      rw [hnil] at hm
      cases hm
    . intro pr p q' fs hmem hbot
      have hmem_filt := List.mem_filter.mp hmem
      have hunif_old : prefUnifiesB pr.1 pref = true :=
        prefUnifiesB_replace_mono hvar hmem_filt.2
      have hmem_old : Membership.mem (L.filter (fun pr => prefUnifiesB pr.1 pref)) pr :=
        List.mem_filter.mpr (And.intro hmem_filt.1 hunif_old)
      have hbot_old : prefSubterm? pref p = some (.bot q' fs) := by
        cases prefSubterm?_of_replace_nonapp pref (.app f (prefVars pos (ar f))) hvar hbot
            (fun _ _ h => by cases h) with
        | inr hsub => exact hsub
        | inl hex =>
          exfalso
          cases hex with | intro r hr =>
            have hsub_r := hr.2
            cases r with
            | nil => cases hsub_r
            | cons k r' =>
              simp only [prefSubterm?] at hsub_r
              cases hck : getChild1? (prefVars pos (ar f)) k with
              | none => rw [hck] at hsub_r; cases hsub_r
              | some _ =>
                rw [hck] at hsub_r
                have hmem_c := mem_of_getChild1?_eq_some hck
                simp only [prefVars, List.mem_map] at hmem_c
                cases hmem_c with | intro idx hidx =>
                  rw [<- hidx.2] at hsub_r
                  cases r' <;> cases hsub_r
      exact hprops.2.2.2 pr p q' fs hmem_old hbot_old

/-- Stepping via a `.bot` branch preserves `NodeProps`. -/
theorem nodeProps_step_bot {F I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {pref : PrefTerm F} {pos vp : Pos}
    (hprops : NodeProps ar L pref)
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hbot_any : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any (fun pr => hasVarPrefixB pr.1 pos) = true) :
    let fs := dedupList ((L.filter (fun pr => prefUnifiesB pr.1 pref)).filterMap (fun pr => termHeadFun? pr.1 pos))
    NodeProps ar L (prefReplace pref pos (.bot pos fs)) := by
  intro fs
  let pref' := prefReplace pref pos (.bot pos fs)
  have hwell' : PrefTerm.WellArity ar pref' :=
    prefReplace_wellArity hprops.1 (PrefTerm.WellArity.bot pos fs)
  refine And.intro hwell' (And.intro ?_ (And.intro ?_ ?_))
  . intro p hp
    have hp_var := (mem_prefFringe_iff pref' p).mp hp
    cases hp_var with | intro q hq =>
      cases prefSubterm?_of_replace_nonapp pref (.bot pos fs) hvar hq (fun _ _ h => by cases h) with
      | inr hsub_old => exact hprops.2.1 p ((mem_prefFringe_iff pref p).mpr (Exists.intro q hsub_old))
      | inl hex =>
        exfalso
        cases hex with | intro r hr =>
          cases r <;> cases hr.2
  . rw [List.any_eq_true] at hbot_any
    cases hbot_any with | intro pr0 hpr0 =>
      have hpr0_filt := List.mem_filter.mp hpr0.1
      have hunif' := prefUnifiesB_replace_bot_of_varPrefix (fs := fs) hvar hpr0_filt.2 hpr0.2
      intro hnil
      have hm : Membership.mem (L.filter (fun pr => prefUnifiesB pr.1 pref')) pr0 :=
        List.mem_filter.mpr (And.intro hpr0_filt.1 hunif')
      rw [hnil] at hm
      cases hm
  . intro pr p q' fs' hmem hbot
    have hmem_filt := List.mem_filter.mp hmem
    have hunif_old : prefUnifiesB pr.1 pref = true :=
      prefUnifiesB_replace_mono hvar hmem_filt.2
    have hmem_old : Membership.mem (L.filter (fun pr => prefUnifiesB pr.1 pref)) pr :=
      List.mem_filter.mpr (And.intro hmem_filt.1 hunif_old)
    by_cases heq_p : p = pos
    . subst heq_p
      rw [prefSubterm?_replace_self (.bot p fs) hvar] at hbot
      cases hhead : termHeadFun? pr.1 p with
      | none => rfl
      | some f =>
        have hmem_fs : Membership.mem fs f := by
          simp only [fs, mem_dedupList, List.mem_filterMap]
          exact Exists.intro pr (And.intro hmem_old hhead)
        have hfalse := prefUnifiesB_false_of_bot_mem (prefSubterm?_replace_self (.bot p fs) hvar) hhead hmem_fs
        rw [hfalse] at hmem_filt
        cases hmem_filt.2
    . cases prefSubterm?_of_replace_nonapp pref (.bot pos fs) hvar hbot (fun _ _ h => by cases h) with
      | inr hbot_old => exact hprops.2.2.2 pr p q' fs' hmem_old hbot_old
      | inl hex =>
        exfalso
        cases hex with | intro r hr =>
          cases r with
          | nil => exact heq_p (hr.1.trans (List.append_nil pos))
          | cons _ _ => cases hr.2

/-- Helper: `constructAPMATreeAux` satisfies `ValidAPMANode` whenever `NodeProps` holds. -/
theorem constructAPMATreeAux_valid {F I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) :
    forall (n : Nat) (pref : PrefTerm F),
      pendingPosCount (patternsAllPositions L) pref <= n ->
      NodeProps ar L pref ->
      ValidAPMANode ar L prune pref
        (constructAPMATreeAux ar L (patternsAllPositions L) select prune pref) := by
  intro n
  induction n with
  | zero =>
    intro pref hle hprops
    unfold constructAPMATreeAux
    simp only
    by_cases hwork : apmaWork (L.filter (fun pr => prefUnifiesB pr.1 pref)) pref prune = []
    . simp only [hwork, dite_true]
      exact ValidAPMANode.final_leaf pref hwork
    . simp only [hwork, dite_false]
      let pos := safeSelectPos select (apmaWork (L.filter (fun pr => prefUnifiesB pr.1 pref)) pref prune) hwork
      have hmem_fr := mem_prefFringe_of_mem_apmaWork (safeSelectPos_mem select hwork)
      have hmem_all := hprops.2.1 pos hmem_fr
      have hvar_ex := (mem_prefFringe_iff pref pos).mp hmem_fr
      cases hvar_ex with | intro vp hvar =>
        have hpos_nonz : 0 < pendingPosCount (patternsAllPositions L) pref := by
          have hpos_lt := pendingPosCount_replace_bot_lt (patternsAllPositions L) pref (fs := []) hmem_all hvar
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) hpos_lt
        exact False.elim (Nat.not_lt_of_ge hle hpos_nonz)
  | succ k ih =>
    intro pref hle hprops
    unfold constructAPMATreeAux
    simp only
    by_cases hwork : apmaWork (L.filter (fun pr => prefUnifiesB pr.1 pref)) pref prune = []
    . simp only [hwork, dite_true]
      exact ValidAPMANode.final_leaf pref hwork
    . simp only [hwork, dite_false]
      let work := apmaWork (L.filter (fun pr => prefUnifiesB pr.1 pref)) pref prune
      let pos := safeSelectPos select work hwork
      have hmem_fr := mem_prefFringe_of_mem_apmaWork (safeSelectPos_mem select hwork)
      have hmem_all := hprops.2.1 pos hmem_fr
      have hvar_ex := (mem_prefFringe_iff pref pos).mp hmem_fr
      cases hvar_ex with | intro vp hvar =>
        have hmem_all' : Membership.mem (patternsAllPositions L)
            (safeSelectPos select (apmaWork (L.filter (fun pr => prefUnifiesB pr.1 pref)) pref prune) hwork) :=
          hmem_all
        simp only [hmem_all', dite_true]
        rw [hvar]
        dsimp only
        let L' := L.filter (fun pr => prefUnifiesB pr.1 pref)
        let fs := dedupList (L'.filterMap (fun pr => termHeadFun? pr.1 pos))
        let fBranches := fs.attach.map (fun x =>
          (x.1, constructAPMATreeAux ar L (patternsAllPositions L) select prune
            (prefReplace pref pos (.app x.1 (prefVars pos (ar x.1))))))
        let botBranch :=
          if L'.any (fun pr => hasVarPrefixB pr.1 pos) then
            some (constructAPMATreeAux ar L (patternsAllPositions L) select prune (prefReplace pref pos (.bot pos fs)))
          else
            none
        have hf_fst : fBranches.map Prod.fst = fs := by
          have hcomp : fBranches.map Prod.fst = fs.attach.map (fun p => p.1) := by
            simp only [fBranches, List.map_map]; rfl
          rw [hcomp]
          simp
        refine ValidAPMANode.match_node pref pos vp fBranches botBranch (safeSelectPos_mem select hwork)
          hvar hf_fst ?_ ?_ ?_ ?_
        . intro f child hmem
          simp only [fBranches, List.mem_map] at hmem
          cases hmem with | intro x hx =>
            cases x with | mk f0 hf0 =>
              have heq := Prod.mk.inj hx.2
              have hf_eq : f0 = f := heq.1
              have hch_eq : constructAPMATreeAux ar L (patternsAllPositions L) select prune
                  (prefReplace pref pos (.app f0 (prefVars pos (ar f0)))) = child := heq.2
              subst hf_eq
              rw [<- hch_eq]
              have hlt := pendingPosCount_replace_app_lt (patternsAllPositions L) pref (f := f0)
                (args := prefVars pos (ar f0)) hmem_all hvar
              have hle' : pendingPosCount (patternsAllPositions L)
                  (prefReplace pref pos (.app f0 (prefVars pos (ar f0)))) <= k :=
                Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)
              exact ih _ hle' (nodeProps_step_app hroot hprops hvar hf0)
        . intro hany
          have hany' : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any (fun pr => hasVarPrefixB pr.1 pos) = true :=
            hany
          dsimp only [botBranch]
          rw [hany']
          rfl
        . intro hany bt hbt
          have hany' : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any (fun pr => hasVarPrefixB pr.1 pos) = true :=
            hany
          dsimp only [botBranch] at hbt
          rw [hany'] at hbt
          cases hbt
          rw [hf_fst]
          have hlt := pendingPosCount_replace_bot_lt (patternsAllPositions L) pref (fs := fs)
            hmem_all hvar
          have hle' : pendingPosCount (patternsAllPositions L)
              (prefReplace pref pos (.bot pos fs)) <= k :=
            Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)
          exact ih _ hle' (nodeProps_step_bot hprops hvar hany)
        . intro hno
          have hno' : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any (fun pr => hasVarPrefixB pr.1 pos) = false :=
            hno
          dsimp only [botBranch]
          rw [hno']
          rfl

/-- The constructed `APMATree` at root `.var []` satisfies `ValidAPMANode`. -/
theorem constructAPMATree_valid {F I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) :
    ValidAPMANode ar L prune (.var []) (constructAPMATree ar L select prune) :=
  constructAPMATreeAux_valid select prune hroot
    (pendingPosCount (patternsAllPositions L) (.var [])) (.var []) (Nat.le_refl _)
    (nodeProps_root hroot)

/-- Well-arity restricted indexed matching-function specification (`[ErkensLaveaux21-P2-1]`). -/
def IsWellArityIndexedMatchingFn {F W I : Type} (ar : F -> Nat)
    (L : List (IndexedPattern F Pos I)) (fn : Term F W -> List (IndexedPattern F Pos I)) : Prop :=
  forall t : Term F W, t.WellArity ar -> forall pr : IndexedPattern F Pos I,
    Membership.mem (fn t) pr <-> Membership.mem L pr /\ TermMatches pr.1 t

/-- Inductive predicate asserting every `.matchNode` in an `APMATree` has duplicate-free `F` edge labels. -/
inductive TreeNodupBranches {F I : Type} : APMATree F I -> Prop where
  | final (pats : List (IndexedPattern F Pos I)) : TreeNodupBranches (.final pats)
  | matchNode (pos : Pos) (fBranches : List (Prod F (APMATree F I))) (botBranch : Option (APMATree F I)) :
      (fBranches.map Prod.fst).Nodup ->
      (forall f child, Membership.mem fBranches (f, child) -> TreeNodupBranches child) ->
      (forall bt, botBranch = some bt -> TreeNodupBranches bt) ->
      TreeNodupBranches (.matchNode pos fBranches botBranch)

/-- Every `ValidAPMANode` satisfies `TreeNodupBranches`. -/
theorem validAPMANode_nodupBranches {F I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} {prune : Bool} {pref : PrefTerm F} {tree : APMATree F I}
    (hv : ValidAPMANode ar L prune pref tree) : TreeNodupBranches tree := by
  induction hv with
  | final_leaf _ _ => exact TreeNodupBranches.final _
  | match_node pref pos _ fBranches botBranch _ _ hfs _ _ _ hbot_none ihF ihBot =>
    refine TreeNodupBranches.matchNode pos fBranches botBranch ?_ ihF (fun bt hbt => ?_)
    . rw [hfs]; exact nodup_dedupList _
    . cases hbot : (L.filter (fun pr => prefUnifiesB pr.1 pref)).any (fun pr => hasVarPrefixB pr.1 pos) with
      | true => exact ihBot hbot bt hbt
      | false =>
        have hnone := hbot_none hbot
        rw [hnone] at hbt
        cases hbt

/-- Helper: transition bounds for `M.deltaM` inside a `SliceMatchesTree` block. -/
theorem deltaM_bounds_of_slice {F I : Type} [DecidableEq F] {M : APMA F I}
    {tree : APMATree F I} {base s tgt : Nat} {a : APMALabel F}
    (hslice : SliceMatchesTree M.states base tree)
    (hs1 : base <= s) (hs2 : s < base + (compileAPMATree base tree).length)
    (hdel : M.deltaM s a = some tgt) :
    s < tgt /\ tgt < base + (compileAPMATree base tree).length := by
  cases hslice with | intro pre rest =>
    cases rest with | intro post hpair =>
      have hbd := forwardOrdered_and_bounds_compileAPMATree tree M.states pre post base hpair.1 hpair.2 s hs1 hs2
      cases hm : M.states[s]? with
      | none =>
        cases a with
        | sym f => simp only [APMA.deltaM, APMA.deltaM_f, hm] at hdel; cases hdel
        | bot => simp only [APMA.deltaM, APMA.deltaM_bot, hm] at hdel; cases hdel
      | some st =>
        cases st with
        | finalSt _ =>
          cases a with
          | sym f => simp only [APMA.deltaM, APMA.deltaM_f, hm] at hdel; cases hdel
          | bot => simp only [APMA.deltaM, APMA.deltaM_bot, hm] at hdel; cases hdel
        | matchSt _ edges botOpt =>
          rw [hm] at hbd
          cases a with
          | sym f =>
            simp only [APMA.deltaM, APMA.deltaM_f, hm] at hdel
            exact hbd.1 f tgt (mem_of_assocLookup_eq_some hdel)
          | bot =>
            simp only [APMA.deltaM, APMA.deltaM_bot, hm] at hdel
            exact hbd.2 tgt hdel

/-- Helper: transition bounds for `M.deltaM` inside a `compileAPMABranches` block. -/
theorem deltaM_bounds_of_branches {F I : Type} [DecidableEq F] {M : APMA F I}
    (bs : List (Prod F (APMATree F I))) :
    forall (pre post : List (APMAState F I)) (nid s tgt : Nat) (a : APMALabel F),
      pre.length = nid ->
      M.states = pre ++ (compileAPMABranches nid bs).2.1 ++ post ->
      nid <= s -> s < nid + (compileAPMABranches nid bs).2.1.length ->
      M.deltaM s a = some tgt ->
      s < tgt /\ tgt < nid + (compileAPMABranches nid bs).2.1.length := by
  induction bs with
  | nil =>
    intro pre post nid s tgt a _ _ hs1 hs2 _
    have hs_lt : s < nid := by simpa [compileAPMABranches] using hs2
    exact False.elim (Nat.not_lt_of_ge hs1 hs_lt)
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      intro pre post nid s tgt a hpre hstates hs1 hs2 hdel
      simp only [compileAPMABranches, List.length_append] at hstates hs2
      cases Nat.lt_or_ge s (nid + (compileAPMATree nid ch0).length) with
      | inl hs_c =>
        have hslice_c : SliceMatchesTree M.states nid ch0 :=
          Exists.intro pre (Exists.intro
            ((compileAPMABranches (nid + (compileAPMATree nid ch0).length) rest).2.1 ++ post)
            (And.intro hpre (by rw [hstates]; simp only [List.append_assoc])))
        have hb := deltaM_bounds_of_slice hslice_c hs1 hs_c hdel
        refine And.intro hb.1 (Nat.lt_of_lt_of_le hb.2 ?_)
        simp only [compileAPMABranches, List.length_append]
        exact Nat.add_le_add_left (Nat.le_add_right _ _) _
      | inr hs_r =>
        have hb := ih (pre ++ compileAPMATree nid ch0) post
          (nid + (compileAPMATree nid ch0).length) s tgt a
          (by simp [List.length_append, hpre])
          (by rw [hstates]; simp only [List.append_assoc])
          hs_r (by rw [Nat.add_assoc]; exact hs2) hdel
        refine And.intro hb.1 ?_
        simp only [compileAPMABranches, List.length_append]
        rw [<- Nat.add_assoc]
        exact hb.2

/-- Properties of compiled branch edge pairs: bounds and key-to-target injectivity under `Nodup`. -/
theorem compileAPMABranches_edges_spec {F I : Type} [DecidableEq F]
    (bs : List (Prod F (APMATree F I))) :
    forall (nid : Nat),
      (forall f' s', Membership.mem (compileAPMABranches nid bs).1 (f', s') ->
        nid <= s' /\ s' < nid + (compileAPMABranches nid bs).2.1.length) /\
      ((bs.map Prod.fst).Nodup ->
        forall f1 f2 tgt,
          assocLookup (compileAPMABranches nid bs).1 f1 = some tgt ->
          assocLookup (compileAPMABranches nid bs).1 f2 = some tgt ->
          f1 = f2) := by
  induction bs with
  | nil =>
    intro nid
    refine And.intro (fun _ _ hm => by cases hm) (fun _ _ _ _ h1 _ => by cases h1)
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      intro nid
      have hlen_pos : 0 < (compileAPMATree nid ch0).length := by
        rw [length_compileAPMATree]; exact apmaTree_size_pos ch0
      have hrest := ih (nid + (compileAPMATree nid ch0).length)
      constructor
      . intro f' s' hm
        simp only [compileAPMABranches, List.mem_cons, List.length_append] at hm |-
        cases hm with
        | inl heq =>
          have hs' : s' = nid := (Prod.mk.inj heq).2
          subst hs'
          exact And.intro (Nat.le_refl s') (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlen_pos s')
            (Nat.add_le_add_left (Nat.le_add_right _ _) s'))
        | inr hr =>
          have hb := hrest.1 f' s' hr
          refine And.intro (Nat.le_trans (Nat.le_add_right _ _) hb.1) ?_
          rw [<- Nat.add_assoc]; exact hb.2
      . intro hnd f1 f2 tgt h1 h2
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [compileAPMABranches, assocLookup] at h1 h2
        by_cases hf1 : f1 = f0
        . have hbe1 : (f1 == f0) = true := by rw [hf1]; exact beq_self_eq_true f0
          simp only [hbe1, ite_true] at h1
          have ht : nid = tgt := Option.some.inj h1
          by_cases hf2 : f2 = f0
          . exact hf1.trans hf2.symm
          . have hbe2 : (f2 == f0) = false := beq_false_of_ne hf2
            simp only [hbe2, Bool.false_eq_true, ite_false] at h2
            have hb2 := hrest.1 f2 tgt (mem_of_assocLookup_eq_some h2)
            rw [<- ht] at hb2
            exact False.elim (Nat.not_lt_of_ge hb2.1 (Nat.add_lt_add_left hlen_pos nid))
        . have hbe1 : (f1 == f0) = false := beq_false_of_ne hf1
          simp only [hbe1, Bool.false_eq_true, ite_false] at h1
          by_cases hf2 : f2 = f0
          . have hbe2 : (f2 == f0) = true := by rw [hf2]; exact beq_self_eq_true f0
            simp only [hbe2, ite_true] at h2
            have ht : nid = tgt := Option.some.inj h2
            have hb1 := hrest.1 f1 tgt (mem_of_assocLookup_eq_some h1)
            rw [<- ht] at hb1
            exact False.elim (Nat.not_lt_of_ge hb1.1 (Nat.add_lt_add_left hlen_pos nid))
          . have hbe2 : (f2 == f0) = false := beq_false_of_ne hf2
            simp only [hbe2, Bool.false_eq_true, ite_false] at h2
            exact hrest.2 hnd.2 f1 f2 tgt h1 h2

/-- No transition inside `compileAPMABranches nid bs` can target any branch head ID in `bs`. -/
theorem branches_no_incoming_to_heads {F I : Type} [DecidableEq F] {M : APMA F I}
    (bs : List (Prod F (APMATree F I))) :
    forall (pre post : List (APMAState F I)) (nid s tgt : Nat) (a : APMALabel F)
        (f' : F) (edgeTgt : Nat),
      pre.length = nid ->
      M.states = pre ++ (compileAPMABranches nid bs).2.1 ++ post ->
      nid <= s -> s < nid + (compileAPMABranches nid bs).2.1.length ->
      M.deltaM s a = some tgt ->
      Membership.mem (compileAPMABranches nid bs).1 (f', edgeTgt) ->
      Not (tgt = edgeTgt) := by
  induction bs with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    cases hm
  | cons pr rest ih =>
    cases pr with | mk f0 ch0 =>
      intro pre post nid s tgt a f' edgeTgt hpre hstates hs1 hs2 hdel hm hteq
      simp only [compileAPMABranches, List.mem_cons] at hm
      simp only [compileAPMABranches, List.length_append] at hstates hs2
      cases hm with
      | inl heq =>
        have hed : edgeTgt = nid := (Prod.mk.inj heq).2
        rw [hed] at hteq
        have hb := deltaM_bounds_of_branches ((f0, ch0) :: rest) pre post nid s tgt a
          hpre (by simp only [compileAPMABranches]; exact hstates) hs1
          (by simp only [compileAPMABranches, List.length_append]; exact hs2) hdel
        exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hs1 hb.1) hteq
      | inr hrest =>
        cases Nat.lt_or_ge s (nid + (compileAPMATree nid ch0).length) with
        | inl hs_c =>
          have hslice_c : SliceMatchesTree M.states nid ch0 :=
            Exists.intro pre (Exists.intro
              ((compileAPMABranches (nid + (compileAPMATree nid ch0).length) rest).2.1 ++ post)
              (And.intro hpre (by rw [hstates]; simp only [List.append_assoc])))
          have hb_c := deltaM_bounds_of_slice hslice_c hs1 hs_c hdel
          have hb_e := (compileAPMABranches_edges_spec rest (nid + (compileAPMATree nid ch0).length)).1
            f' edgeTgt hrest
          subst hteq
          exact Nat.not_lt_of_ge hb_e.1 hb_c.2
        | inr hs_r =>
          exact ih (pre ++ compileAPMATree nid ch0) post
            (nid + (compileAPMATree nid ch0).length) s tgt a f' edgeTgt
            (by simp [List.length_append, hpre])
            (by rw [hstates]; simp only [List.append_assoc])
            hs_r (by rw [Nat.add_assoc]; exact hs2) hdel hrest hteq

/-- Helper: `SliceMatchesTree` for the `.bot` child of a compiled `.matchNode`. -/
theorem sliceMatchesTree_bot_of_match {F I : Type} {states pre post : List (APMAState F I)}
    {base : Nat} {pos : Pos} {fBranches : List (Prod F (APMATree F I))} {bt : APMATree F I}
    (hpre : pre.length = base)
    (hstates : states = pre ++ compileAPMATree base (.matchNode pos fBranches (some bt)) ++ post) :
    SliceMatchesTree states (compileAPMABranches (base + 1) fBranches).2.2 bt := by
  have hbr_end := spec_compileAPMABranches fBranches (base + 1)
  refine Exists.intro (pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
      (some (compileAPMABranches (base + 1) fBranches).2.2)] ++
      (compileAPMABranches (base + 1) fBranches).2.1)
    (Exists.intro post (And.intro ?_ ?_))
  . rw [List.length_append, List.length_append, List.length_singleton, hpre, hbr_end.1, hbr_end.2]
  . rw [hstates]; simp only [compileAPMATree, List.append_assoc, List.cons_append, List.nil_append]

/-- Helper: injectivity of `M.deltaM` within a single compiled `APMATree` slice. -/
theorem slice_delta_inj {F I : Type} [DecidableEq F] {M : APMA F I} (tree : APMATree F I) :
    forall (base s1 s2 tgt : Nat) (a1 a2 : APMALabel F),
      SliceMatchesTree M.states base tree ->
      TreeNodupBranches tree ->
      base <= s1 -> s1 < base + (compileAPMATree base tree).length ->
      base <= s2 -> s2 < base + (compileAPMATree base tree).length ->
      M.deltaM s1 a1 = some tgt -> M.deltaM s2 a2 = some tgt ->
      s1 = s2 /\ a1 = a2 := by
  refine APMATree.ind (P := fun tr =>
    forall (base s1 s2 tgt : Nat) (a1 a2 : APMALabel F),
      SliceMatchesTree M.states base tr ->
      TreeNodupBranches tr ->
      base <= s1 -> s1 < base + (compileAPMATree base tr).length ->
      base <= s2 -> s2 < base + (compileAPMATree base tr).length ->
      M.deltaM s1 a1 = some tgt -> M.deltaM s2 a2 = some tgt ->
      s1 = s2 /\ a1 = a2) ?_ ?_ tree
  . intro pats base s1 _ tgt a1 _ hslice _ hs1_ge hs1_lt _ _ hd1 _
    have heq : s1 = base := Nat.le_antisymm
      (Nat.le_of_lt_succ (by simpa [compileAPMATree] using hs1_lt)) hs1_ge
    subst heq
    have hget := getElem?_of_sliceMatchesTree hslice (k := 0) (by simp [compileAPMATree])
    rw [Nat.add_zero] at hget
    have hget' : M.states[s1]? = some (.finalSt pats) := hget
    cases a1 with
    | sym f => simp only [APMA.deltaM, APMA.deltaM_f, hget'] at hd1; cases hd1
    | bot => simp only [APMA.deltaM, APMA.deltaM_bot, hget'] at hd1; cases hd1
  . intro pos fBranches botBranch ihF ihBot base s1 s2 tgt a1 a2 hslice hnd hs1_ge hs1_lt hs2_ge hs2_lt hd1 hd2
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
              (Exists.intro pre (Exists.intro post (And.intro hpre hstates)))
              (k := 0) (by
                rw [hlen_self, Nat.add_comm 1]
                exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _))
            rw [Nat.add_zero, compileAPMATree_match_head] at hget
            exact hget
          let hbr_pre := pre ++ [.matchSt pos (compileAPMABranches (base + 1) fBranches).1
            (optBotTarget (compileAPMABranches (base + 1) fBranches).2.2 botBranch)]
          let hbr_post := optCompiledStates (compileAPMABranches (base + 1) fBranches).2.2 botBranch ++ post
          have hbr_pre_len : hbr_pre.length = base + 1 := by
            simp [hbr_pre, List.length_append, hpre]
          have hbr_states : M.states = hbr_pre ++ (compileAPMABranches (base + 1) fBranches).2.1 ++ hbr_post := by
            rw [hstates, compileAPMATree_match_eq]; simp only [hbr_pre, hbr_post, List.append_assoc]
          have branches_inj : forall (bs : List (Prod F (APMATree F I)))
              (bPre bPost : List (APMAState F I)) (nid : Nat) (u1 u2 : Nat) (l1 l2 : APMALabel F),
              (forall f ch, Membership.mem bs (f, ch) ->
                forall (b0 u1' u2' tg : Nat) (la1 la2 : APMALabel F),
                  SliceMatchesTree M.states b0 ch -> TreeNodupBranches ch ->
                  b0 <= u1' -> u1' < b0 + (compileAPMATree b0 ch).length ->
                  b0 <= u2' -> u2' < b0 + (compileAPMATree b0 ch).length ->
                  M.deltaM u1' la1 = some tg -> M.deltaM u2' la2 = some tg -> u1' = u2' /\ la1 = la2) ->
              (forall f ch, Membership.mem bs (f, ch) -> TreeNodupBranches ch) ->
              bPre.length = nid ->
              M.states = bPre ++ (compileAPMABranches nid bs).2.1 ++ bPost ->
              nid <= u1 -> u1 < nid + (compileAPMABranches nid bs).2.1.length ->
              nid <= u2 -> u2 < nid + (compileAPMABranches nid bs).2.1.length ->
              M.deltaM u1 l1 = some tgt -> M.deltaM u2 l2 = some tgt ->
              u1 = u2 /\ l1 = l2 := by
            intro bs
            induction bs with
            | nil =>
              intro _ _ nid u1 _ _ _ _ _ _ _ hu1_ge hu1_lt _ _ _ _
              exact False.elim (Nat.not_lt_of_ge hu1_ge (by simpa [compileAPMABranches] using hu1_lt))
            | cons pr rest ihr =>
              cases pr with | mk f0 ch0 =>
                intro bPre bPost nid u1 u2 l1 l2 hih hndb hbPre hst hu1_ge hu1_lt hu2_ge hu2_lt hdu1 hdu2
                simp only [compileAPMABranches, List.length_append] at hst hu1_lt hu2_lt
                let restNid := nid + (compileAPMATree nid ch0).length
                let restPost := (compileAPMABranches restNid rest).2.1 ++ bPost
                have hsl0 : SliceMatchesTree M.states nid ch0 :=
                  Exists.intro bPre (Exists.intro restPost
                    (And.intro hbPre (by rw [hst]; simp only [restPost, restNid, List.append_assoc])))
                cases Nat.lt_or_ge u1 restNid with
                | inl hu1_c =>
                  have hb1 := deltaM_bounds_of_slice hsl0 hu1_ge hu1_c hdu1
                  cases Nat.lt_or_ge u2 restNid with
                  | inl hu2_c =>
                    exact hih f0 ch0 List.mem_cons_self nid u1 u2 tgt l1 l2 hsl0
                      (hndb f0 ch0 List.mem_cons_self) hu1_ge hu1_c hu2_ge hu2_c hdu1 hdu2
                  | inr hu2_r =>
                    have hb2 := deltaM_bounds_of_branches rest (bPre ++ compileAPMATree nid ch0) bPost
                      restNid u2 tgt l2 (by simp [restNid, List.length_append, hbPre])
                      (by rw [hst]; simp only [restNid, List.append_assoc]) hu2_r
                      (by rw [Nat.add_assoc]; exact hu2_lt) hdu2
                    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hu2_r (Nat.le_of_lt hb2.1)) hb1.2)
                | inr hu1_r =>
                  have hb1 := deltaM_bounds_of_branches rest (bPre ++ compileAPMATree nid ch0) bPost
                    restNid u1 tgt l1 (by simp [restNid, List.length_append, hbPre])
                    (by rw [hst]; simp only [restNid, List.append_assoc]) hu1_r
                    (by rw [Nat.add_assoc]; exact hu1_lt) hdu1
                  cases Nat.lt_or_ge u2 restNid with
                  | inl hu2_c =>
                    have hb2 := deltaM_bounds_of_slice hsl0 hu2_ge hu2_c hdu2
                    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hu1_r (Nat.le_of_lt hb1.1)) hb2.2)
                  | inr hu2_r =>
                    exact ihr (bPre ++ compileAPMATree nid ch0) bPost restNid u1 u2 l1 l2
                      (fun f' ch' hm => hih f' ch' (List.mem_cons_of_mem (f0, ch0) hm))
                      (fun f' ch' hm => hndb f' ch' (List.mem_cons_of_mem (f0, ch0) hm))
                      (by simp [restNid, List.length_append, hbPre])
                      (by rw [hst]; simp only [restNid, List.append_assoc])
                      hu1_r (by rw [Nat.add_assoc]; exact hu1_lt)
                      hu2_r (by rw [Nat.add_assoc]; exact hu2_lt) hdu1 hdu2
          have head_vs_tail : forall (u : Nat) (au ahead : APMALabel F),
              base + 1 <= u -> u < base + (compileAPMATree base (.matchNode pos fBranches botBranch)).length ->
              M.deltaM base ahead = some tgt -> M.deltaM u au = some tgt -> False := by
            intro u au ahead hu_ge hu_lt hda hdu
            cases ahead with
            | sym f =>
              simp only [APMA.deltaM, APMA.deltaM_f, hhead] at hda
              have hmem_e := mem_of_assocLookup_eq_some hda
              have hbd_e := (compileAPMABranches_edges_spec fBranches (base + 1)).1 f tgt hmem_e
              cases Nat.lt_or_ge u (compileAPMABranches (base + 1) fBranches).2.2 with
              | inl hu_f =>
                exact branches_no_incoming_to_heads fBranches hbr_pre hbr_post
                  (base + 1) u tgt au f tgt hbr_pre_len hbr_states hu_ge
                  (by rw [<- h_end_eq]; exact hu_f) hdu hmem_e rfl
              | inr hu_b =>
                cases botBranch with
                | none =>
                  rw [htotal_eq, optCompiledLen, Nat.add_zero] at hu_lt
                  exact Nat.not_lt_of_ge hu_b hu_lt
                | some bt =>
                  have hbt_sl := sliceMatchesTree_bot_of_match hpre hstates
                  have hbt_lt : u < (compileAPMABranches (base + 1) fBranches).2.2 +
                      (compileAPMATree (compileAPMABranches (base + 1) fBranches).2.2 bt).length := by
                    rw [htotal_eq] at hu_lt; exact hu_lt
                  have hbd_u := deltaM_bounds_of_slice hbt_sl hu_b hbt_lt hdu
                  have htg_lt : tgt < (compileAPMABranches (base + 1) fBranches).2.2 := by
                    rw [h_end_eq]; exact hbd_e.2
                  exact Nat.not_lt_of_ge (Nat.le_trans hu_b (Nat.le_of_lt hbd_u.1)) htg_lt
            | bot =>
              simp only [APMA.deltaM, APMA.deltaM_bot, hhead] at hda
              cases botBranch with
              | none => simp [optBotTarget] at hda
              | some bt =>
                simp only [optBotTarget] at hda
                have htg : (compileAPMABranches (base + 1) fBranches).2.2 = tgt := Option.some.inj hda
                cases Nat.lt_or_ge u tgt with
                | inl hu_f =>
                  have hbd_u := deltaM_bounds_of_branches fBranches hbr_pre hbr_post
                    (base + 1) u tgt au hbr_pre_len hbr_states hu_ge (by rw [<- h_end_eq, htg]; exact hu_f) hdu
                  rw [<- h_end_eq, htg] at hbd_u
                  exact Nat.lt_irrefl _ hbd_u.2
                | inr hu_b =>
                  have hbt_sl := sliceMatchesTree_bot_of_match hpre hstates
                  rw [htg] at hbt_sl
                  have hbt_lt : u < tgt + (compileAPMATree tgt bt).length := by
                    rw [htotal_eq, htg] at hu_lt; exact hu_lt
                  have hbd_u := deltaM_bounds_of_slice hbt_sl hu_b hbt_lt hdu
                  exact Nat.not_lt_of_ge hu_b hbd_u.1
          have head_sym_bot_disjoint : forall (f : F) (bt : APMATree F I),
              botBranch = some bt ->
              M.deltaM base (.sym f) = some tgt -> M.deltaM base .bot = some tgt -> False := by
            intro f bt hbt hds hdb
            simp only [APMA.deltaM, APMA.deltaM_f, APMA.deltaM_bot, hhead, hbt, optBotTarget] at hds hdb
            have htg : (compileAPMABranches (base + 1) fBranches).2.2 = tgt := Option.some.inj hdb
            have hbd := (compileAPMABranches_edges_spec fBranches (base + 1)).1 f tgt
              (mem_of_assocLookup_eq_some hds)
            rw [<- h_end_eq, htg] at hbd
            exact Nat.lt_irrefl _ hbd.2
          have f_bot_disjoint : forall (sf sb : Nat) (af ab : APMALabel F) (bt : APMATree F I),
              base + 1 <= sf -> sf < (compileAPMABranches (base + 1) fBranches).2.2 ->
              (compileAPMABranches (base + 1) fBranches).2.2 <= sb ->
              sb < base + (compileAPMATree base (.matchNode pos fBranches (some bt))).length ->
              botBranch = some bt ->
              M.deltaM sf af = some tgt -> M.deltaM sb ab = some tgt -> False := by
            intro sf sb af ab bt hsf1 hsf2 hsb1 hsb2 hbt hdf hdb
            subst hbt
            have hbd1 := deltaM_bounds_of_branches fBranches hbr_pre hbr_post
              (base + 1) sf tgt af hbr_pre_len hbr_states hsf1 (by rw [<- h_end_eq]; exact hsf2) hdf
            have hbt_sl := sliceMatchesTree_bot_of_match hpre hstates
            have hbd2 := deltaM_bounds_of_slice hbt_sl hsb1 (by rw [htotal_eq] at hsb2; exact hsb2) hdb
            rw [<- h_end_eq] at hbd1
            exact Nat.not_lt_of_ge (Nat.le_trans hsb1 (Nat.le_of_lt hbd2.1)) hbd1.2
          by_cases hs1_0 : s1 = base
          . rw [hs1_0] at hd1 hs1_lt
            by_cases hs2_0 : s2 = base
            . rw [hs2_0] at hd2 hs2_lt
              refine And.intro (hs1_0.trans hs2_0.symm) ?_
              cases a1 with
              | sym f1 =>
                cases a2 with
                | sym f2 =>
                  simp only [APMA.deltaM, APMA.deltaM_f, hhead] at hd1 hd2
                  exact congrArg APMALabel.sym
                    ((compileAPMABranches_edges_spec fBranches (base + 1)).2 hnd_fst f1 f2 tgt hd1 hd2)
                | bot =>
                  cases hbt : botBranch with
                  | none => simp [APMA.deltaM, APMA.deltaM_bot, hhead, hbt, optBotTarget] at hd2
                  | some bt => exact False.elim (head_sym_bot_disjoint f1 bt hbt hd1 hd2)
              | bot =>
                cases a2 with
                | sym f2 =>
                  cases hbt : botBranch with
                  | none => simp [APMA.deltaM, APMA.deltaM_bot, hhead, hbt, optBotTarget] at hd1
                  | some bt => exact False.elim (head_sym_bot_disjoint f2 bt hbt hd2 hd1)
                | bot => rfl
            . have hs2_gt : base + 1 <= s2 := Nat.lt_of_le_of_ne hs2_ge (fun he => hs2_0 he.symm)
              exact False.elim (head_vs_tail s2 a2 a1 hs2_gt hs2_lt hd1 hd2)
          . have hs1_gt : base + 1 <= s1 := Nat.lt_of_le_of_ne hs1_ge (fun he => hs1_0 he.symm)
            by_cases hs2_0 : s2 = base
            . rw [hs2_0] at hd2 hs2_lt
              exact False.elim (head_vs_tail s1 a1 a2 hs1_gt hs1_lt hd2 hd1)
            . have hs2_gt : base + 1 <= s2 := Nat.lt_of_le_of_ne hs2_ge (fun he => hs2_0 he.symm)
              cases Nat.lt_or_ge s1 (compileAPMABranches (base + 1) fBranches).2.2 with
              | inl hs1_f =>
                cases Nat.lt_or_ge s2 (compileAPMABranches (base + 1) fBranches).2.2 with
                | inl hs2_f =>
                  exact branches_inj fBranches hbr_pre hbr_post
                    (base + 1) s1 s2 a1 a2 ihF hnd_f hbr_pre_len hbr_states hs1_gt
                    (by rw [<- h_end_eq]; exact hs1_f) hs2_gt (by rw [<- h_end_eq]; exact hs2_f) hd1 hd2
                | inr hs2_b =>
                  cases hbt : botBranch with
                  | none =>
                    rw [htotal_eq, hbt, optCompiledLen, Nat.add_zero] at hs2_lt
                    exact False.elim (Nat.not_lt_of_ge hs2_b hs2_lt)
                  | some bt =>
                    exact False.elim (f_bot_disjoint s1 s2 a1 a2 bt hs1_gt hs1_f hs2_b
                      (by rw [<- hbt]; exact hs2_lt) hbt hd1 hd2)
              | inr hs1_b =>
                cases hbt : botBranch with
                | none =>
                  rw [htotal_eq, hbt, optCompiledLen, Nat.add_zero] at hs1_lt
                  exact False.elim (Nat.not_lt_of_ge hs1_b hs1_lt)
                | some bt =>
                  cases Nat.lt_or_ge s2 (compileAPMABranches (base + 1) fBranches).2.2 with
                  | inl hs2_f =>
                    exact False.elim (f_bot_disjoint s2 s1 a2 a1 bt hs2_gt hs2_f hs1_b
                      (by rw [<- hbt]; exact hs1_lt) hbt hd2 hd1)
                  | inr hs2_b =>
                    have hstates_bt :
                        M.states = pre ++ compileAPMATree base (.matchNode pos fBranches (some bt)) ++ post := by
                      rw [<- hbt]
                      exact hstates
                    have hbt_sl := sliceMatchesTree_bot_of_match hpre hstates_bt
                    exact ihBot bt hbt (compileAPMABranches (base + 1) fBranches).2.2 s1 s2 tgt a1 a2
                      hbt_sl (hnd_bot bt hbt) hs1_b
                      (by rw [htotal_eq, hbt] at hs1_lt; exact hs1_lt) hs2_b
                      (by rw [htotal_eq, hbt] at hs2_lt; exact hs2_lt) hd1 hd2

/-- Under `APMARootPrecond`, `constructAPMATree` is always a `.matchNode` (root is a match state). -/
theorem constructAPMATree_root_matchNode {F I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) :
    Exists fun pos : Pos =>
      Exists fun fBranches : List (Prod F (APMATree F I)) =>
        Exists fun botBranch : Option (APMATree F I) =>
          constructAPMATree ar L select prune = .matchNode pos fBranches botBranch := by
  have hv := constructAPMATree_valid select prune hroot
  cases htr : constructAPMATree ar L select prune with
  | final pats =>
    rw [htr] at hv
    cases hv with | final_leaf _ hwork =>
      exfalso
      cases hL : L with
      | nil => exact hroot.1 hL
      | cons pr0 rest =>
        have hpr0_mem : Membership.mem L pr0 := by rw [hL]; exact List.mem_cons_self
        have hpat := (hroot.2 pr0 hpr0_mem).1
        have hunif : prefUnifiesB pr0.1 (.var []) = true := by
          cases pr0.1 <;> simp [prefUnifiesB]
        have hmem_filt : Membership.mem (L.filter (fun pr => prefUnifiesB pr.1 (.var []))) pr0 :=
          List.mem_filter.mpr (And.intro hpr0_mem hunif)
        have hhd_some : (termHeadFun? pr0.1 []).isSome = true := by
          cases hpt : pr0.1 with
          | var _ => rw [hpt] at hpat; cases hpat
          | app _ _ => simp [termHeadFun?, termSubterm?]
        have hmem_work : Membership.mem
            (apmaWork (L.filter (fun pr => prefUnifiesB pr.1 (.var []))) (.var []) prune) [] := by
          unfold apmaWork
          cases prune with
          | false => simp [prefFringe]
          | true =>
            simp only [ite_true, prefFringe, List.mem_filter, List.mem_singleton, true_and]
            rw [List.any_eq_true]
            exact Exists.intro pr0 (And.intro hmem_filt hhd_some)
        rw [hwork] at hmem_work
        cases hmem_work
  | matchNode pos fBranches botBranch =>
    exact Exists.intro pos (Exists.intro fBranches (Exists.intro botBranch rfl))

/-- Lemma 3.3 (Proper construction): under `APMARootPrecond`, `constructAPMA` is an `APMA.IsTree`
and is `ForwardOrdered`. -/
theorem lem3_3_proper_construction {F I : Type} [DecidableEq F] {ar : F -> Nat}
    {L : List (IndexedPattern F Pos I)} (select : List Pos -> Pos) (prune : Bool)
    (hroot : APMARootPrecond ar L) :
    let M := constructAPMA ar L select prune
    M.IsTree /\ M.ForwardOrdered := by
  let tree := constructAPMATree ar L select prune
  let M := compileAPMA tree
  have hord := compileAPMA_forwardOrdered tree
  have hroot_nd : Exists fun pos : Pos => Exists fun fBranches : List (Prod F (APMATree F I)) =>
      Exists fun botBranch : Option (APMATree F I) => tree = .matchNode pos fBranches botBranch :=
    constructAPMATree_root_matchNode select prune hroot
  have hlen_pos : 0 < M.states.length := by
    simp only [M, compileAPMA, length_compileAPMATree]
    exact apmaTree_size_pos tree
  have hm0 : Membership.mem M.statesM 0 := by
    cases hroot_nd with | intro pos r1 =>
      cases r1 with | intro fBranches r2 =>
        cases r2 with | intro botBranch htr =>
          have hst0 : M.states[0]? = some (APMAState.matchSt pos (compileAPMABranches 1 fBranches).1
              (optBotTarget (compileAPMABranches 1 fBranches).2.2 botBranch)) := by
            simp only [M, compileAPMA, htr]
            rw [List.getElem?_eq_getElem (by
              rw [<- htr, length_compileAPMATree]; exact apmaTree_size_pos tree)]
            rw [compileAPMATree_match_head]
          simp only [APMA.statesM, List.mem_filter, List.mem_range]
          exact And.intro hlen_pos (by simp [hst0])
  have hbd : forall s a s', M.deltaM s a = some s' -> s < s' /\ s' < M.states.length := by
    intro s a s' hd
    have hlt : s < M.states.length := by
      cases Nat.lt_or_ge s M.states.length with
      | inl h => exact h
      | inr hge =>
        have hn := List.getElem?_eq_none hge
        cases a with
        | sym f => simp only [APMA.deltaM, APMA.deltaM_f, hn] at hd; cases hd
        | bot => simp only [APMA.deltaM, APMA.deltaM_bot, hn] at hd; cases hd
    have hlt' : s < 0 + (compileAPMATree 0 tree).length := by
      rw [Nat.zero_add]; exact hlt
    have hdb := deltaM_bounds_of_slice (sliceMatchesTree_root tree) (Nat.zero_le s) hlt' hd
    rw [Nat.zero_add] at hdb
    exact hdb
  have hinj : forall s1 a1 s2 a2 tgt, M.deltaM s1 a1 = some tgt -> M.deltaM s2 a2 = some tgt ->
      s1 = s2 /\ a1 = a2 := by
    intro s1 a1 s2 a2 tgt hd1 hd2
    have hs1 : s1 < M.states.length := by
      cases Nat.lt_or_ge s1 M.states.length with
      | inl h => exact h
      | inr hge =>
        have hn := List.getElem?_eq_none hge
        cases a1 <;> simp only [APMA.deltaM, APMA.deltaM_f, APMA.deltaM_bot, hn] at hd1 <;> cases hd1
    have hs2 : s2 < M.states.length := by
      cases Nat.lt_or_ge s2 M.states.length with
      | inl h => exact h
      | inr hge =>
        have hn := List.getElem?_eq_none hge
        cases a2 <;> simp only [APMA.deltaM, APMA.deltaM_f, APMA.deltaM_bot, hn] at hd2 <;> cases hd2
    have hs1' : s1 < 0 + (compileAPMATree 0 tree).length := by rw [Nat.zero_add]; exact hs1
    have hs2' : s2 < 0 + (compileAPMATree 0 tree).length := by rw [Nat.zero_add]; exact hs2
    exact slice_delta_inj tree 0 s1 s2 tgt a1 a2 (sliceMatchesTree_root tree)
      (validAPMANode_nodupBranches (constructAPMATree_valid select prune hroot))
      (Nat.zero_le s1) hs1' (Nat.zero_le s2) hs2' hd1 hd2
  have hno0 : forall s a, Not (M.deltaM s a = some 0) := by
    intro s a hd
    exact Nat.not_lt_zero _ (Nat.lt_of_le_of_lt (Nat.zero_le s) (hbd s a 0 hd).1)
  exact And.intro (And.intro hlen_pos (And.intro hm0 (And.intro hbd (And.intro hinj hno0)))) hord

/-- Reachability relation `ReachesState M t s tgt`: `M` moves from `s` to `tgt` on term `t`. -/
inductive ReachesState {F W I : Type} [DecidableEq F] (M : APMA F I) (t : Term F W) :
    Nat -> Nat -> Prop where
  | refl (s : Nat) : ReachesState M t s s
  | step_app {s mid tgt : Nat} {pos : Pos} {edges : List (Prod F Nat)} {botOpt : Option Nat} {f : F} :
      M.states[s]? = some (.matchSt pos edges botOpt) ->
      termHeadFun? t pos = some f ->
      assocLookup edges f = some mid ->
      ReachesState M t mid tgt ->
      ReachesState M t s tgt
  | step_bot {s mid tgt : Nat} {pos : Pos} {edges : List (Prod F Nat)} {botOpt : Option Nat} :
      M.states[s]? = some (.matchSt pos edges botOpt) ->
      (termHeadFun? t pos = none \/
        Exists fun f : F => termHeadFun? t pos = some f /\ assocLookup edges f = none) ->
      botOpt = some mid ->
      ReachesState M t mid tgt ->
      ReachesState M t s tgt

/-- Transitivity of `ReachesState`. -/
theorem reachesState_trans {F W I : Type} [DecidableEq F] {M : APMA F I} {t : Term F W}
    {a b c : Nat} (h1 : ReachesState M t a b) (h2 : ReachesState M t b c) :
    ReachesState M t a c := by
  induction h1 with
  | refl _ => exact h2
  | step_app hs hhd hf _ ih => exact ReachesState.step_app hs hhd hf (ih h2)
  | step_bot hs hmiss hb _ ih => exact ReachesState.step_bot hs hmiss hb (ih h2)

/-- Forward ordering gives monotonicity `s <= tgt` along `ReachesState`. -/
theorem reachesState_le {F W I : Type} [DecidableEq F] {M : APMA F I} (hord : M.ForwardOrdered)
    {t : Term F W} {s tgt : Nat} (h : ReachesState M t s tgt) : s <= tgt := by
  induction h with
  | refl u => exact Nat.le_refl u
  | @step_app u mid _ _ edges _ f hs _ hf _ ih =>
    have hsp := hord u
    rw [hs] at hsp
    exact Nat.le_trans (Nat.le_of_lt (hsp.1 f mid (mem_of_assocLookup_eq_some hf)).1) ih
  | @step_bot u mid _ _ _ _ hs _ hb _ ih =>
    have hsp := hord u
    rw [hs] at hsp
    exact Nat.le_trans (Nat.le_of_lt (hsp.2 mid hb).1) ih

/-- Any `ReachesState` starting in a `SliceMatchesTree` block remains within that block's index bound. -/
theorem reachesState_bounds_of_slice {F W I : Type} [DecidableEq F] {M : APMA F I}
    {tree : APMATree F I} {base s tgt : Nat} {t : Term F W}
    (hslice : SliceMatchesTree M.states base tree)
    (hs1 : base <= s) (hs2 : s < base + (compileAPMATree base tree).length)
    (hreach : ReachesState M t s tgt) :
    tgt < base + (compileAPMATree base tree).length := by
  induction hreach with
  | refl _ => exact hs2
  | @step_app u mid _ _ _ _ f _ _ _ _ ih =>
    have hd : M.deltaM u (.sym f) = some mid := by
      simp only [APMA.deltaM, APMA.deltaM_f, *]
    have hb := deltaM_bounds_of_slice hslice hs1 hs2 hd
    exact ih (Nat.le_trans hs1 (Nat.le_of_lt hb.1)) hb.2
  | @step_bot u mid _ _ _ _ _ _ _ _ ih =>
    have hd : M.deltaM u .bot = some mid := by
      simp only [APMA.deltaM, APMA.deltaM_bot, *]
    have hb := deltaM_bounds_of_slice hslice hs1 hs2 hd
    exact ih (Nat.le_trans hs1 (Nat.le_of_lt hb.1)) hb.2

/-- A final state has no outgoing transitions in `ReachesState`. -/
theorem reachesState_of_final {F W I : Type} [DecidableEq F] {M : APMA F I} {t : Term F W}
    {s1 s2 : Nat} {pats : List (IndexedPattern F Pos I)}
    (hs : M.states[s1]? = some (.finalSt pats)) (hr : ReachesState M t s1 s2) : s1 = s2 := by
  cases hr with
  | refl _ => rfl
  | step_app h _ _ _ => rw [hs] at h; cases h
  | step_bot h _ _ _ => rw [hs] at h; cases h

/-- If `ReachesState M t s s_fin` reaches a final state, `matchAPMAFrom M hord t s` equals its label. -/
theorem matchAPMAFrom_eq_of_reachesState_final {F W I : Type} [DecidableEq F]
    {M : APMA F I} (hord : M.ForwardOrdered) {t : Term F W} {s s_fin : Nat}
    {pats : List (IndexedPattern F Pos I)}
    (hr : ReachesState M t s s_fin) (hsf : M.states[s_fin]? = some (.finalSt pats)) :
    matchAPMAFrom M hord t s = pats := by
  induction hr with
  | refl _ => exact matchAPMAFrom_final hord t hsf
  | step_app hs hhd hf _ ih =>
    rw [matchAPMAFrom_match_edge_some hord t hs hhd hf]
    exact ih hsf
  | step_bot hs hmiss hb _ ih =>
    subst hb
    cases hmiss with
    | inl hnone =>
      rw [matchAPMAFrom_match_head_none hord t hs hnone]
      exact ih hsf
    | inr hex =>
      cases hex with | intro f hf =>
        rw [matchAPMAFrom_match_edge_none hord t hs hf.1 hf.2]
        exact ih hsf

/-- Reachable final state is unique along deterministic transitions (`Lem. 3.6(b)`). -/
theorem reachesState_unique_final {F W I : Type} [DecidableEq F] {M : APMA F I} {t : Term F W}
    {s s1 s2 : Nat} {p1 p2 : List (IndexedPattern F Pos I)}
    (hr1 : ReachesState M t s s1) (hs1 : M.states[s1]? = some (.finalSt p1))
    (hr2 : ReachesState M t s s2) (hs2 : M.states[s2]? = some (.finalSt p2)) :
    s1 = s2 := by
  revert hr2
  induction hr1 with
  | refl u => intro hr2; exact reachesState_of_final hs1 hr2
  | @step_app u mid _ pos edges botOpt f hs hhd hf _ ih =>
    intro hr2
    cases hr2 with
    | refl _ => rw [hs] at hs2; cases hs2
    | @step_app _ mid2 _ pos2 edges2 botOpt2 f2 hs' hhd' hf' hr2' =>
      rw [hs] at hs'; cases hs'
      rw [hhd] at hhd'; cases hhd'
      rw [hf] at hf'; cases hf'
      exact ih hs1 hr2'
    | @step_bot _ _ _ _ _ _ hs' hmiss' _ _ =>
      rw [hs] at hs'; cases hs'
      cases hmiss' with
      | inl hn => rw [hhd] at hn; cases hn
      | inr hex =>
        cases hex with | intro f' hf' =>
          rw [hhd] at hf'; cases hf'.1
          rw [hf] at hf'; cases hf'.2
  | @step_bot u mid _ pos edges botOpt hs hmiss hb _ ih =>
    intro hr2
    cases hr2 with
    | refl _ => rw [hs] at hs2; cases hs2
    | @step_app _ _ _ _ _ _ f hs' hhd' hf' _ =>
      rw [hs] at hs'; cases hs'
      cases hmiss with
      | inl hn => rw [hhd'] at hn; cases hn
      | inr hex =>
        cases hex with | intro f' hf'' =>
          rw [hhd'] at hf''; cases hf''.1
          rw [hf'] at hf''; cases hf''.2
    | @step_bot _ mid2 _ _ _ _ hs' _ hb' hr2' =>
      rw [hs] at hs'; cases hs'
      rw [hb] at hb'; cases hb'
      exact ih hs1 hr2'

/-- Any `ReachesState` starting in a `compileAPMABranches` block stays within that block's index bound. -/
theorem reachesState_bounds_of_branches {F W I : Type} [DecidableEq F] {M : APMA F I}
    (bs : List (Prod F (APMATree F I))) {pre post : List (APMAState F I)}
    {nid s tgt : Nat} {t : Term F W}
    (hpre : pre.length = nid) (hstates : M.states = pre ++ (compileAPMABranches nid bs).2.1 ++ post)
    (hs1 : nid <= s) (hs2 : s < nid + (compileAPMABranches nid bs).2.1.length)
    (hreach : ReachesState M t s tgt) :
    tgt < nid + (compileAPMABranches nid bs).2.1.length := by
  induction hreach with
  | refl _ => exact hs2
  | @step_app u mid _ _ _ _ f hsu _ hlu _ ih =>
    have hd : M.deltaM u (.sym f) = some mid := by simp only [APMA.deltaM, APMA.deltaM_f, hsu, hlu]
    have hb := deltaM_bounds_of_branches bs pre post nid u mid (.sym f) hpre hstates hs1 hs2 hd
    exact ih (Nat.le_trans hs1 (Nat.le_of_lt hb.1)) hb.2
  | @step_bot u mid _ _ _ _ hsu _ hbu _ ih =>
    have hd : M.deltaM u .bot = some mid := by simp only [APMA.deltaM, APMA.deltaM_bot, hsu, hbu]
    have hb := deltaM_bounds_of_branches bs pre post nid u mid .bot hpre hstates hs1 hs2 hd
    exact ih (Nat.le_trans hs1 (Nat.le_of_lt hb.1)) hb.2

end PNP.ErkensLaveaux21
