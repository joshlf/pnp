/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CKSAlternatingTMCore
import PNP.ChistikovM14UnaryPDASLPCore
import PNP.ChistikovM14DPNormalizationCore
import PNP.ChistikovM14TranslationTheorem

/-!
# Chistikov and Majumdar (2014) Module 3a: ATM, Compressed Membership, and Equivalence Reductions

This module establishes the first half of the `UDPDA` decision-problem landscape (Sections 2 and 5.1)
of Dmitry Chistikov and Rupak Majumdar, *"Unary Pushdown Automata and Straight-Line Programs"*
(*ICALP 2014*, Part II, LNCS 8573, pp. 146-157, `doi:10.1007/978-3-662-43951-7_13`; full 24-page
proof version `arXiv:1403.0509v1`, 2014). Theorems 4-6, Proposition 2, Lemma 5, and Corollary 1 are
proved in `PNP.ChistikovM14UniversalityAndBoundsTheorem`.

## Main Components

1. **Proposition 1 (`ATM` to `UDPDA` Emptiness and Universality):**
   - Compiles bounded-depth finite alternating Turing machines (`CKSAlternatingTMCore.ATM` and
     `TapeATM`) into an explicit finite binary evaluation tree over `(c, rem, idx)` and simulates
     depth-first search on a deterministic unary PDA (`prop1UDPDA`), repairing both the omitted
     existential-accept stack pop and the existential-reject infinite-loop replacement.
2. **Theorem 2 (Compressed Membership and `SLP-Query`):**
   - Upper bound via `theorem1_part1_udpda_to_ip` and `GJL21` heavy-path random access
     (`blrssw15_heavyPathAccess_correct`), and lower bound from `SLP-Query` via `lemma2_ip_to_udpda`.
3. **Theorem 3 (`UDPDA-Equivalence` via `Nat.gcd` and 3 `SLP` Equations):**
   - Reduces `A1.LangEq A2` in linear SLP size to 3 equalities of `RootedSLP Bool`s using
     prefix alignment, `optRepeat`, `optPrefix`, `optSuffix`, `optCycShift`, and `Nat.gcd`,
     plus `IsEmpty` and `IsUniversal` reductions.
-/

set_option autoImplicit false

namespace PNP.ChistikovM14DecisionReductionsTheorem

open PNP.CKSAlternatingTMCore
open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
open PNP.ChistikovM14UnaryPDASLPCore
open PNP.ChistikovM14DPNormalizationCore
open PNP.ChistikovM14TranslationTheorem
open PNP.RS59FiniteAutomataCore
open PNP.CS63DyckAndCFGCore

/-! ## Section 1: Proposition 1 (`ATM` to `UDPDA` Emptiness and Universality) -/

-- Generic stack-step transformation helper for `stepFunUDPDA` (reusing `stackTop` from M1).
private def applyStepFunPush {Gamma : Type} (bot : Gamma) (stk ps : List Gamma) : List Gamma :=
  match ps with
  | [] => (stackTop bot stk).2
  | _ :: _ => ps ++ stk.tail

private theorem applyStepFunPush_single {Gamma : Type} (bot : Gamma) {stk : List Gamma}
    (hv : ValidStack bot stk) :
    applyStepFunPush bot stk [(stackTop bot stk).1] = stk := by
  rcases (stackTop_valid bot hv).2 with ⟨h1, h2⟩ | ⟨g, rest, _, h1, h2, _⟩ <;>
    (rw [h2]; simp [h1, applyStepFunPush])

private theorem applyStepFunPush_pair {Gamma : Type} (bot : Gamma) {stk : List Gamma}
    (hv : ValidStack bot stk) (s : Gamma) :
    applyStepFunPush bot stk [s, (stackTop bot stk).1] = s :: stk := by
  rcases (stackTop_valid bot hv).2 with ⟨h1, h2⟩ | ⟨g, rest, _, h1, h2, _⟩ <;>
    (rw [h2]; simp [h1, applyStepFunPush])

private theorem applyStepFunPush_replace {Gamma : Type} (bot : Gamma) {stk : List Gamma}
    (hv : ValidStack bot stk) (s : Gamma) :
    applyStepFunPush bot stk [s] = s :: stk.tail := by
  cases hstk : stk with
  | nil => exact False.elim (hv.ne_nil hstk)
  | cons x xs => simp [applyStepFunPush]

private theorem applyStepFunPush_pop {Gamma : Type} (bot : Gamma) {stk : List Gamma}
    (hv : ValidStack bot stk) (g : Gamma) :
    applyStepFunPush bot (g :: stk) [] = stk := by
  cases hstk : stk with
  | nil => exact False.elim (hv.ne_nil hstk)
  | cons g' rs => simp [applyStepFunPush, stackTop]

private theorem stepFun_wf_push_check {Gamma : Type} (bot : Gamma) (ps : List Gamma)
    (g : Gamma) :
    ps.length <= 2 /\ (g ≠ bot -> bot ∉ ps) /\
    (g = bot -> ps = [] \/ Exists (fun r => ps = r ++ [bot] /\ bot ∉ r)) ->
    ps.length <= 2 /\ (Ne g bot -> Not (Membership.mem ps bot)) /\
    (g = bot -> ps = [] \/ Exists (fun r => ps = r ++ [bot] /\ Not (Membership.mem r bot))) :=
  id

-- Builds a deterministic `UnaryPDA` directly from a total transition map `step?`.
private def stepFunUDPDA {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (bot : Gamma) (start : Q) (accept : Q -> Bool)
    (allQ : List Q) (allG : List Gamma)
    (step? : Q -> Gamma -> Option (Bool × Q × List Gamma))
    (hwf : forall q g b dst ps, step? q g = some (b, dst, ps) ->
      ps.length <= 2 /\ (Ne g bot -> Not (Membership.mem ps bot)) /\
      (g = bot -> ps = [] \/ Exists (fun r => ps = r ++ [bot] /\ Not (Membership.mem r bot)))) :
    UnaryPDA Q Gamma where
  bot := bot
  start := start
  accept := accept
  transitions :=
    allQ.flatMap fun q =>
      allG.filterMap fun g =>
        (step? q g).map fun res =>
          { src := q, readA := res.1, topSym := g, dst := res.2.1, pushSyms := res.2.2 }
  wf := by
    intro t ht
    simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    rcases ht with ⟨q, _, g, _, res, hstep, rfl⟩
    exact hwf q g res.1 res.2.1 res.2.2 hstep

private theorem stepFunUDPDA_step_iff {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (bot : Gamma) (start : Q) (accept : Q -> Bool)
    (allQ : List Q) (allG : List Gamma)
    (hAllQ : forall q, Membership.mem allQ q) (hAllG : forall g, Membership.mem allG g)
    (step? : Q -> Gamma -> Option (Bool × Q × List Gamma))
    (hwf : forall q g b dst ps, step? q g = some (b, dst, ps) ->
      ps.length <= 2 /\ (Ne g bot -> Not (Membership.mem ps bot)) /\
      (g = bot -> ps = [] \/ Exists (fun r => ps = r ++ [bot] /\ Not (Membership.mem r bot))))
    {q : Q} {stk : List Gamma} (hv : ValidStack bot stk)
    {b : Bool} {c2 : Prod Q (List Gamma)} :
    (stepFunUDPDA bot start accept allQ allG step? hwf).Step (q, stk) b c2 <->
      Exists (fun res => step? q (stackTop bot stk).1 = some res /\
        b = res.1 /\ c2 = (res.2.1, applyStepFunPush bot stk res.2.2)) := by
  constructor
  · rintro ⟨t, ht, hq, hb, hdst, hcond⟩
    simp only [stepFunUDPDA, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    rcases ht with ⟨q0, _, g0, _, ⟨b0, dst0, ps0⟩, hstep, rfl⟩
    dsimp only [stepFunUDPDA] at hq hb hdst hcond
    subst hq
    rcases (stackTop_valid bot hv).2 with ⟨hbotStk, htop⟩ | ⟨g, rest, hne, hstk, htop, _⟩
    · have hg0 : g0 = bot := by
        rcases hcond with ⟨_, r, hs1, _⟩ | ⟨rfl, _⟩
        · rw [hbotStk] at hs1; simp at hs1; exact hs1.1.symm
        · rfl
      subst hg0
      refine ⟨(b0, dst0, ps0), htop ▸ hstep, hb, Prod.ext hdst ?_⟩
      rcases hcond with ⟨hcond1, r, hs1, hs2⟩ | ⟨_, hps, _, hs2⟩
      · have hne_ps : Ne ps0 [] := hcond1.elim (fun hn => False.elim (hn rfl)) id
        rw [hbotStk] at hs1; simp at hs1; subst hs1
        cases ps0 with
        | nil => exact False.elim (hne_ps rfl)
        | cons _ _ => simp [hs2, hbotStk, applyStepFunPush]
      · rw [hps, applyStepFunPush, htop]; simp [hs2]
    · rcases hcond with ⟨_, r, hs1, hs2⟩ | ⟨rfl, _, hs1, _⟩
      · rw [hstk] at hs1; simp at hs1; obtain ⟨rfl, rfl⟩ := hs1
        refine ⟨(b0, dst0, ps0), htop ▸ hstep, hb, Prod.ext hdst ?_⟩
        cases ps0 with
        | nil => rw [applyStepFunPush, htop]; exact hs2
        | cons _ _ => simp [applyStepFunPush, hstk, hs2]
      · rw [hstk] at hs1; simp at hs1; exact False.elim (hne hs1.1)
  · rintro ⟨⟨b0, dst0, ps0⟩, hstep, rfl, rfl⟩
    refine ⟨{ src := q, readA := b, topSym := (stackTop bot stk).1, dst := dst0, pushSyms := ps0 },
      by simp only [stepFunUDPDA, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
         exact ⟨q, hAllQ q, (stackTop bot stk).1, hAllG _, ⟨(b, dst0, ps0), hstep, rfl⟩⟩,
      rfl, rfl, rfl, ?_⟩
    rcases (stackTop_valid bot hv).2 with ⟨hbotStk, htop⟩ | ⟨g, rest, hne, hstk, htop, _⟩
    · have htop1 : (stackTop bot stk).1 = bot := by rw [htop]
      cases ps0 with
      | nil => exact Or.inr ⟨htop1, rfl, hbotStk, by rw [applyStepFunPush, htop]; simp [stepFunUDPDA]⟩
      | cons p ps' =>
        exact Or.inl ⟨Or.inr (List.cons_ne_nil p ps'), [], by rw [htop1, hbotStk],
          by rw [htop1]; simp [applyStepFunPush, hbotStk]⟩
    · have htop1 : (stackTop bot stk).1 = g := by rw [htop]
      refine Or.inl ⟨Or.inl (htop1 ▸ hne), rest, by rw [htop1, hstk], ?_⟩
      cases ps0 with
      | nil => simp [applyStepFunPush, htop]
      | cons _ _ => rw [htop1]; simp [applyStepFunPush, hstk]

private theorem stepFunUDPDA_isUDPDA {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (bot : Gamma) (start : Q) (accept : Q -> Bool)
    (allQ : List Q) (allG : List Gamma)
    (hAllQ : forall q, Membership.mem allQ q) (hAllG : forall g, Membership.mem allG g)
    (step? : Q -> Gamma -> Option (Bool × Q × List Gamma))
    (hwf : forall q g b dst ps, step? q g = some (b, dst, ps) ->
      ps.length <= 2 /\ (Ne g bot -> Not (Membership.mem ps bot)) /\
      (g = bot -> ps = [] \/ Exists (fun r => ps = r ++ [bot] /\ Not (Membership.mem r bot)))) :
    IsUDPDA (stepFunUDPDA bot start accept allQ allG step? hwf) := by
  intro c1 b1 c2 b2 c2' hv h1 h2
  obtain ⟨r1, hs1, hb1, hc1⟩ :=
    (stepFunUDPDA_step_iff bot start accept allQ allG hAllQ hAllG step? hwf hv).mp h1
  obtain ⟨r2, hs2, hb2, hc2⟩ :=
    (stepFunUDPDA_step_iff bot start accept allQ allG hAllQ hAllG step? hwf hv).mp h2
  rw [hs1] at hs2; injection hs2 with hr
  exact ⟨hb1.trans (congrArg Prod.fst hr |>.trans hb2.symm),
    hc1.trans (by rw [hr]; exact hc2.symm)⟩

/-- Maximum branching list length `(M.next c).length` over all configurations `c : C`. -/
def maxNextLen {C : Type} [Fintype C] (M : ATM C) : Nat :=
  (Finset.univ : Finset C).sup (fun c => (M.next c).length)

/-- Every configuration `c` has `(M.next c).length <= maxNextLen M`. -/
theorem length_next_le_maxNextLen {C : Type} [Fintype C] (M : ATM C) (c : C) :
    (M.next c).length <= maxNextLen M :=
  Finset.le_sup (f := fun c => (M.next c).length) (Finset.mem_univ c)

/-- Node in the finite binary evaluation tree of an `ATM C` up to depth `T`:
configuration `c`, remaining depth `rem <= T`, and child-list cursor `idx <= maxNextLen M`. -/
abbrev Prop1Node (C : Type) (T maxLen : Nat) : Type :=
  Prod C (Prod (Fin (T + 1)) (Fin (maxLen + 1)))

/-- Local binary branching classification of a `Prop1Node`. -/
inductive Prop1NodeKind (Node : Type) where
  | leafAcc
  | leafRej
  | existNode (left right : Node)
  | univNode (left right : Node)
  deriving DecidableEq, Repr

/-- Classifies a `Prop1Node` as an accepting/rejecting leaf or a binary existential/universal node
whose left child steps down one depth level and whose right child advances the successor index. -/
def prop1NodeKind {C : Type} [Fintype C] (M : ATM C) (T : Nat)
    (nd : Prop1Node C T (maxNextLen M)) : Prop1NodeKind (Prop1Node C T (maxNextLen M)) :=
  if _h0 : nd.2.1.1 = 0 then
    if M.mode nd.1 = .acc then .leafAcc else .leafRej
  else
    match M.mode nd.1 with
    | .acc => .leafAcc
    | .rej => .leafRej
    | .exist =>
      if hlt : nd.2.2.1 < (M.next nd.1).length then
        let left : Prop1Node C T (maxNextLen M) :=
          ((M.next nd.1)[nd.2.2.1]'hlt, ⟨nd.2.1.1 - 1, by have := nd.2.1.2; omega⟩,
            ⟨0, Nat.zero_lt_succ _⟩)
        let right : Prop1Node C T (maxNextLen M) :=
          (nd.1, nd.2.1, ⟨nd.2.2.1 + 1, by have := length_next_le_maxNextLen M nd.1; omega⟩)
        .existNode left right
      else .leafRej
    | .univ =>
      if hlt : nd.2.2.1 < (M.next nd.1).length then
        let left : Prop1Node C T (maxNextLen M) :=
          ((M.next nd.1)[nd.2.2.1]'hlt, ⟨nd.2.1.1 - 1, by have := nd.2.1.2; omega⟩,
            ⟨0, Nat.zero_lt_succ _⟩)
        let right : Prop1Node C T (maxNextLen M) :=
          (nd.1, nd.2.1, ⟨nd.2.2.1 + 1, by have := length_next_le_maxNextLen M nd.1; omega⟩)
        .univNode left right
      else .leafAcc

/-- Acyclic decreasing measure on `Prop1Node` proving termination of `treeEval` and DFS. -/
def prop1NodeMeasure {C : Type} [Fintype C] (M : ATM C) (T : Nat)
    (nd : Prop1Node C T (maxNextLen M)) : Nat :=
  nd.2.1.1 * (maxNextLen M + 2) + (maxNextLen M + 1 - nd.2.2.1)

private theorem prop1NodeMeasure_children_lt {C : Type} [Fintype C] (M : ATM C) (T : Nat)
    (nd l r : Prop1Node C T (maxNextLen M))
    (hk : prop1NodeKind M T nd = .existNode l r \/ prop1NodeKind M T nd = .univNode l r) :
    prop1NodeMeasure M T l < prop1NodeMeasure M T nd /\
    prop1NodeMeasure M T r < prop1NodeMeasure M T nd := by
  unfold prop1NodeKind at hk
  by_cases h0 : nd.2.1.1 = 0
  · simp only [h0, ↓reduceDIte] at hk
    rcases hk with h | h <;> (by_cases hm : M.mode nd.1 = .acc <;> simp [hm] at h)
  · simp only [h0, ↓reduceDIte] at hk
    have hd : nd.2.1.1 = (nd.2.1.1 - 1) + 1 := by omega
    have hmul : nd.2.1.1 * (maxNextLen M + 2) =
        (nd.2.1.1 - 1) * (maxNextLen M + 2) + (maxNextLen M + 2) := by
      conv_lhs => rw [hd, Nat.succ_mul]
    cases hm : M.mode nd.1 with
    | acc => rw [hm] at hk; rcases hk with h | h <;> simp at h
    | rej => rw [hm] at hk; rcases hk with h | h <;> simp at h
    | exist =>
      rw [hm] at hk
      by_cases hlt : nd.2.2.1 < (M.next nd.1).length
      · simp only [hlt, ↓reduceDIte] at hk
        rcases hk with h | h
        · injection h with hl hr; subst hl; subst hr
          have hmax := length_next_le_maxNextLen M nd.1
          have h2 : nd.2.2.1 < maxNextLen M + 1 := nd.2.2.2
          unfold prop1NodeMeasure
          dsimp only
          rw [hmul]
          constructor <;> omega
        · simp at h
      · simp [hlt] at hk
    | univ =>
      rw [hm] at hk
      by_cases hlt : nd.2.2.1 < (M.next nd.1).length
      · simp only [hlt, ↓reduceDIte] at hk
        rcases hk with h | h
        · simp at h
        · injection h with hl hr; subst hl; subst hr
          have hmax := length_next_le_maxNextLen M nd.1
          have h2 : nd.2.2.1 < maxNextLen M + 1 := nd.2.2.2
          unfold prop1NodeMeasure
          dsimp only
          rw [hmul]
          constructor <;> omega
      · simp [hlt] at hk

/-- Structural-fuel evaluator for the Proposition 1 finite binary tree. -/
def prop1TreeEvalFuel {C : Type} [Fintype C] (M : ATM C) (T : Nat) :
    Nat -> Prop1Node C T (maxNextLen M) -> Bool
  | 0, _ => false
  | fuel + 1, nd =>
    match prop1NodeKind M T nd with
    | .leafAcc => true
    | .leafRej => false
    | .existNode l r => prop1TreeEvalFuel M T fuel l || prop1TreeEvalFuel M T fuel r
    | .univNode l r => prop1TreeEvalFuel M T fuel l && prop1TreeEvalFuel M T fuel r

private theorem prop1TreeEvalFuel_congr {C : Type} [Fintype C] (M : ATM C) (T : Nat) :
    forall (m : Nat) (nd : Prop1Node C T (maxNextLen M)) (f1 f2 : Nat),
      prop1NodeMeasure M T nd <= m ->
      prop1NodeMeasure M T nd < f1 -> prop1NodeMeasure M T nd < f2 ->
      prop1TreeEvalFuel M T f1 nd = prop1TreeEvalFuel M T f2 nd := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro nd f1 f2 hm hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        unfold prop1TreeEvalFuel
        cases hk : prop1NodeKind M T nd with
        | leafAcc => rfl
        | leafRej => rfl
        | existNode l r =>
          have hlt := prop1NodeMeasure_children_lt M T nd l r (Or.inl hk)
          have hmpos : m > 0 := by omega
          simp only
          rw [ih (m - 1) (by omega) l f1' f2' (by omega) (by omega) (by omega),
            ih (m - 1) (by omega) r f1' f2' (by omega) (by omega) (by omega)]
        | univNode l r =>
          have hlt := prop1NodeMeasure_children_lt M T nd l r (Or.inr hk)
          have hmpos : m > 0 := by omega
          simp only
          rw [ih (m - 1) (by omega) l f1' f2' (by omega) (by omega) (by omega),
            ih (m - 1) (by omega) r f1' f2' (by omega) (by omega) (by omega)]

/-- Recursive Boolean value of the finite binary evaluation tree rooted at `nd`. -/
def prop1TreeEval {C : Type} [Fintype C] (M : ATM C) (T : Nat)
    (nd : Prop1Node C T (maxNextLen M)) : Bool :=
  prop1TreeEvalFuel M T (prop1NodeMeasure M T nd + 1) nd

private theorem prop1TreeEval_leafAcc {C : Type} [Fintype C] {M : ATM C} {T : Nat}
    {nd : Prop1Node C T (maxNextLen M)} (hk : prop1NodeKind M T nd = .leafAcc) :
    prop1TreeEval M T nd = true := by
  unfold prop1TreeEval prop1TreeEvalFuel; simp [hk]

private theorem prop1TreeEval_leafRej {C : Type} [Fintype C] {M : ATM C} {T : Nat}
    {nd : Prop1Node C T (maxNextLen M)} (hk : prop1NodeKind M T nd = .leafRej) :
    prop1TreeEval M T nd = false := by
  unfold prop1TreeEval prop1TreeEvalFuel; simp [hk]

private theorem prop1TreeEval_existNode {C : Type} [Fintype C] {M : ATM C} {T : Nat}
    {nd l r : Prop1Node C T (maxNextLen M)} (hk : prop1NodeKind M T nd = .existNode l r) :
    prop1TreeEval M T nd = (prop1TreeEval M T l || prop1TreeEval M T r) := by
  have hlt := prop1NodeMeasure_children_lt M T nd l r (Or.inl hk)
  unfold prop1TreeEval
  conv_lhs => unfold prop1TreeEvalFuel
  simp only [hk]
  rw [prop1TreeEvalFuel_congr M T (prop1NodeMeasure M T l) l _ _ (Nat.le_refl _)
    hlt.1 (Nat.lt_succ_self _),
    prop1TreeEvalFuel_congr M T (prop1NodeMeasure M T r) r _ _ (Nat.le_refl _)
    hlt.2 (Nat.lt_succ_self _)]

private theorem prop1TreeEval_univNode {C : Type} [Fintype C] {M : ATM C} {T : Nat}
    {nd l r : Prop1Node C T (maxNextLen M)} (hk : prop1NodeKind M T nd = .univNode l r) :
    prop1TreeEval M T nd = (prop1TreeEval M T l && prop1TreeEval M T r) := by
  have hlt := prop1NodeMeasure_children_lt M T nd l r (Or.inr hk)
  unfold prop1TreeEval
  conv_lhs => unfold prop1TreeEvalFuel
  simp only [hk]
  rw [prop1TreeEvalFuel_congr M T (prop1NodeMeasure M T l) l _ _ (Nat.le_refl _)
    hlt.1 (Nat.lt_succ_self _),
    prop1TreeEvalFuel_congr M T (prop1NodeMeasure M T r) r _ _ (Nat.le_refl _)
    hlt.2 (Nat.lt_succ_self _)]

private theorem prop1TreeEval_drop_exist {C : Type} [Fintype C] (M : ATM C) (T : Nat)
    (c : C) (d : Nat) (hd : d + 1 < T + 1) (hm : M.mode c = .exist)
    (hsub : forall c', prop1TreeEval M T (c', ⟨d, by omega⟩, ⟨0, Nat.zero_lt_succ _⟩) = M.eval d c') :
    forall k : Nat, (hk : k <= (M.next c).length) ->
      prop1TreeEval M T (c, ⟨d + 1, hd⟩, ⟨k, by have := length_next_le_maxNextLen M c; omega⟩) =
        ((M.next c).drop k).any (M.eval d) := by
  intro k hk
  induction hrem : (M.next c).length - k generalizing k with
  | zero =>
    have hnot : Not (k < (M.next c).length) := by omega
    have hkind : prop1NodeKind M T
        (c, ⟨d + 1, hd⟩, ⟨k, by have := length_next_le_maxNextLen M c; omega⟩) = .leafRej := by
      unfold prop1NodeKind; simp [hm, hnot]
    rw [prop1TreeEval_leafRej hkind]
    have hdrop : (M.next c).drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]; rfl
  | succ rem ih =>
    have hlt : k < (M.next c).length := by omega
    have hkind : prop1NodeKind M T
        (c, ⟨d + 1, hd⟩, ⟨k, by have := length_next_le_maxNextLen M c; omega⟩) =
        .existNode
          ((M.next c)[k]'hlt, ⟨d, by omega⟩, ⟨0, Nat.zero_lt_succ _⟩)
          (c, ⟨d + 1, hd⟩, ⟨k + 1, by have := length_next_le_maxNextLen M c; omega⟩) := by
      unfold prop1NodeKind; simp [hm, hlt]
    rw [prop1TreeEval_existNode hkind, hsub _, ih (k + 1) (by omega) (by omega),
      List.drop_eq_getElem_cons hlt, List.any_cons]

private theorem prop1TreeEval_drop_univ {C : Type} [Fintype C] (M : ATM C) (T : Nat)
    (c : C) (d : Nat) (hd : d + 1 < T + 1) (hm : M.mode c = .univ)
    (hsub : forall c', prop1TreeEval M T (c', ⟨d, by omega⟩, ⟨0, Nat.zero_lt_succ _⟩) = M.eval d c') :
    forall k : Nat, (hk : k <= (M.next c).length) ->
      prop1TreeEval M T (c, ⟨d + 1, hd⟩, ⟨k, by have := length_next_le_maxNextLen M c; omega⟩) =
        ((M.next c).drop k).all (M.eval d) := by
  intro k hk
  induction hrem : (M.next c).length - k generalizing k with
  | zero =>
    have hnot : Not (k < (M.next c).length) := by omega
    have hkind : prop1NodeKind M T
        (c, ⟨d + 1, hd⟩, ⟨k, by have := length_next_le_maxNextLen M c; omega⟩) = .leafAcc := by
      unfold prop1NodeKind; simp [hm, hnot]
    rw [prop1TreeEval_leafAcc hkind]
    have hdrop : (M.next c).drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]; rfl
  | succ rem ih =>
    have hlt : k < (M.next c).length := by omega
    have hkind : prop1NodeKind M T
        (c, ⟨d + 1, hd⟩, ⟨k, by have := length_next_le_maxNextLen M c; omega⟩) =
        .univNode
          ((M.next c)[k]'hlt, ⟨d, by omega⟩, ⟨0, Nat.zero_lt_succ _⟩)
          (c, ⟨d + 1, hd⟩, ⟨k + 1, by have := length_next_le_maxNextLen M c; omega⟩) := by
      unfold prop1NodeKind; simp [hm, hlt]
    rw [prop1TreeEval_univNode hkind, hsub _, ih (k + 1) (by omega) (by omega),
      List.drop_eq_getElem_cons hlt, List.all_cons]

/-- Equivalence between finite binary evaluation-tree value `prop1TreeEval` and `M.eval d c`. -/
theorem prop1TreeEval_eq_atmEval {C : Type} [Fintype C] (M : ATM C) (T : Nat) :
    forall (d : Nat) (hd : d < T + 1) (c : C),
      prop1TreeEval M T (c, ⟨d, hd⟩, ⟨0, Nat.zero_lt_succ _⟩) = M.eval d c := by
  intro d
  induction d with
  | zero =>
    intro hd c
    by_cases hacc : M.mode c = .acc
    · have hk : prop1NodeKind M T (c, ⟨0, hd⟩, ⟨0, Nat.zero_lt_succ _⟩) = .leafAcc := by
        unfold prop1NodeKind; simp [hacc]
      rw [prop1TreeEval_leafAcc hk]; simp [ATM.eval, hacc]
    · have hk : prop1NodeKind M T (c, ⟨0, hd⟩, ⟨0, Nat.zero_lt_succ _⟩) = .leafRej := by
        unfold prop1NodeKind; simp [hacc]
      rw [prop1TreeEval_leafRej hk]; simp [ATM.eval, hacc]
  | succ d ih =>
    intro hd c
    cases hm : M.mode c with
    | acc =>
      have hk : prop1NodeKind M T (c, ⟨d + 1, hd⟩, ⟨0, Nat.zero_lt_succ _⟩) = .leafAcc := by
        unfold prop1NodeKind; simp [hm]
      rw [prop1TreeEval_leafAcc hk]; simp [ATM.eval, hm]
    | rej =>
      have hk : prop1NodeKind M T (c, ⟨d + 1, hd⟩, ⟨0, Nat.zero_lt_succ _⟩) = .leafRej := by
        unfold prop1NodeKind; simp [hm]
      rw [prop1TreeEval_leafRej hk]; simp [ATM.eval, hm]
    | exist =>
      have h0 := prop1TreeEval_drop_exist M T c d hd hm (fun c' => ih (by omega) c') 0 (Nat.zero_le _)
      simpa [ATM.eval, hm] using h0
    | univ =>
      have h0 := prop1TreeEval_drop_univ M T c d hd hm (fun c' => ih (by omega) c') 0 (Nat.zero_le _)
      simpa [ATM.eval, hm] using h0

/-- Control states for the Proposition 1 DFS simulation `UDPDA`: node exploration, true/false
backtracking, and absorbing input-consuming terminal states `doneAcc` / `doneRej`. -/
inductive Prop1State (Node : Type) where
  | explore (nd : Node)
  | acc
  | rej
  | doneAcc
  | doneRej
  deriving DecidableEq, Repr

private def prop1StateEquiv (Node : Type) : Prop1State Node ≃ Sum Node (Fin 4) where
  toFun
    | .explore nd => Sum.inl nd
    | .acc => Sum.inr 0
    | .rej => Sum.inr 1
    | .doneAcc => Sum.inr 2
    | .doneRej => Sum.inr 3
  invFun
    | Sum.inl nd => .explore nd
    | Sum.inr 0 => .acc
    | Sum.inr 1 => .rej
    | Sum.inr 2 => .doneAcc
    | Sum.inr 3 => .doneRej
  left_inv s := by
    cases s with
    | explore _ => rfl | acc => rfl | rej => rfl | doneAcc => rfl | doneRej => rfl
  right_inv x := by
    rcases x with _ | ⟨k, hk⟩
    · rfl
    · rcases k with _ | _ | _ | _ | _ <;> first | rfl | omega

instance instFintypeProp1State (Node : Type) [Fintype Node] : Fintype (Prop1State Node) :=
  Fintype.ofEquiv _ (prop1StateEquiv Node).symm

/-- Control-state count `|Node| + 4` for `Prop1State Node`. -/
theorem card_prop1State (Node : Type) [Fintype Node] :
    Fintype.card (Prop1State Node) = Fintype.card Node + 4 := by
  rw [Fintype.card_congr (prop1StateEquiv Node), Fintype.card_sum, Fintype.card_fin]

/-- Deterministic DFS transition function for Proposition 1 (`[ChistikovM14-P2-1]`), popping
the stack on existential-accept backtrack and on existential-reject right-child completion. -/
def prop1Step? {C : Type} [Fintype C] (M : ATM C) (T : Nat)
    (q : Prop1State (Prop1Node C T (maxNextLen M)))
    (g : Option (Prop1Node C T (maxNextLen M) × Bool)) :
    Option (Bool × Prop1State (Prop1Node C T (maxNextLen M)) ×
      List (Option (Prop1Node C T (maxNextLen M) × Bool))) :=
  match q with
  | .explore nd =>
    match prop1NodeKind M T nd with
    | .leafAcc => some (false, .acc, [g])
    | .leafRej => some (false, .rej, [g])
    | .existNode l _ => some (false, .explore l, [some (nd, false), g])
    | .univNode l _ => some (false, .explore l, [some (nd, false), g])
  | .acc =>
    match g with
    | none => some (false, .doneAcc, [])
    | some (p, d) =>
      match prop1NodeKind M T p with
      | .existNode _ _ => some (false, .acc, [])
      | .univNode _ r =>
        if d then some (false, .acc, [])
        else some (false, .explore r, [some (p, true)])
      | _ => none
  | .rej =>
    match g with
    | none => some (false, .doneRej, [])
    | some (p, d) =>
      match prop1NodeKind M T p with
      | .existNode _ r =>
        if d then some (false, .rej, [])
        else some (false, .explore r, [some (p, true)])
      | .univNode _ _ => some (false, .rej, [])
      | _ => none
  | .doneAcc =>
    match g with
    | none => some (true, .doneAcc, [])
    | some _ => none
  | .doneRej =>
    match g with
    | none => some (true, .doneRej, [])
    | some _ => none

private theorem prop1Step?_wf {C : Type} [Fintype C] (M : ATM C) (T : Nat)
    (q : Prop1State (Prop1Node C T (maxNextLen M)))
    (g : Option (Prop1Node C T (maxNextLen M) × Bool))
    (b : Bool) (dst : Prop1State (Prop1Node C T (maxNextLen M)))
    (ps : List (Option (Prop1Node C T (maxNextLen M) × Bool)))
    (h : prop1Step? M T q g = some (b, dst, ps)) :
    ps.length <= 2 /\ (Ne g none -> Not (Membership.mem ps none)) /\
    (g = none -> ps = [] \/ Exists (fun r => ps = r ++ [none] /\ Not (Membership.mem r none))) := by
  have hsingle : ps = [g] ->
      ps.length <= 2 /\ (Ne g none -> Not (Membership.mem ps none)) /\
      (g = none -> ps = [] \/ Exists (fun r => ps = r ++ [none] /\ Not (Membership.mem r none))) := by
    intro heq; subst heq
    exact ⟨Nat.le_succ 1, fun hne hm => hne (List.mem_singleton.mp hm).symm,
      fun hg => Or.inr ⟨[], by simp [hg], fun hm => by simp at hm⟩⟩
  have hpair : forall nd : Prop1Node C T (maxNextLen M), ps = [some (nd, false), g] ->
      ps.length <= 2 /\ (Ne g none -> Not (Membership.mem ps none)) /\
      (g = none -> ps = [] \/ Exists (fun r => ps = r ++ [none] /\ Not (Membership.mem r none))) := by
    intro nd heq; subst heq
    refine ⟨Nat.le_refl 2, fun hne hm => ?_, fun hg => Or.inr ⟨[some (nd, false)], by simp [hg], by simp⟩⟩
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1
    · exact hne (List.mem_singleton.mp h2).symm
  have hnil : ps = [] ->
      ps.length <= 2 /\ (Ne g none -> Not (Membership.mem ps none)) /\
      (g = none -> ps = [] \/ Exists (fun r => ps = r ++ [none] /\ Not (Membership.mem r none))) := by
    intro heq; subst heq; exact ⟨Nat.zero_le 2, fun _ hm => by simp at hm, fun _ => Or.inl rfl⟩
  cases q with
  | explore nd =>
    unfold prop1Step? at h
    cases hk : prop1NodeKind M T nd with
    | leafAcc => simp [hk] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hsingle rfl
    | leafRej => simp [hk] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hsingle rfl
    | existNode l _ => simp [hk] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hpair nd rfl
    | univNode l _ => simp [hk] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hpair nd rfl
  | acc =>
    unfold prop1Step? at h
    cases g with
    | none => simp at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hnil rfl
    | some pd =>
      rcases pd with ⟨p, d⟩
      cases hk : prop1NodeKind M T p with
      | leafAcc => simp [hk] at h
      | leafRej => simp [hk] at h
      | existNode _ _ => simp [hk] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hnil rfl
      | univNode _ r =>
        cases d <;> simp [hk] at h
        · rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨Nat.le_succ 1, fun _ hm => by simp at hm, fun hc => by cases hc⟩
        · rcases h with ⟨rfl, rfl, rfl⟩; exact hnil rfl
  | rej =>
    unfold prop1Step? at h
    cases g with
    | none => simp at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hnil rfl
    | some pd =>
      rcases pd with ⟨p, d⟩
      cases hk : prop1NodeKind M T p with
      | leafAcc => simp [hk] at h
      | leafRej => simp [hk] at h
      | existNode _ r =>
        cases d <;> simp [hk] at h
        · rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨Nat.le_succ 1, fun _ hm => by simp at hm, fun hc => by cases hc⟩
        · rcases h with ⟨rfl, rfl, rfl⟩; exact hnil rfl
      | univNode _ _ => simp [hk] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hnil rfl
  | doneAcc =>
    unfold prop1Step? at h
    cases g with
    | none => simp at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hnil rfl
    | some _ => simp at h
  | doneRej =>
    unfold prop1Step? at h
    cases g with
    | none => simp at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hnil rfl
    | some _ => simp at h

/-- Deterministic `UnaryPDA` simulating bounded-depth `ATM` evaluation from `c0` up to depth
`T`. When `accOut = true` it accepts `a^*` iff `M.eval T c0 = true`; when `accOut = false` it
accepts `a^*` iff `M.eval T c0 = false`. -/
noncomputable def prop1UDPDA {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (T : Nat) (c0 : C) (accOut : Bool) :
    UnaryPDA (Prop1State (Prop1Node C T (maxNextLen M)))
      (Option (Prop1Node C T (maxNextLen M) × Bool)) :=
  stepFunUDPDA none
    (.explore (c0, ⟨T, Nat.lt_succ_self T⟩, ⟨0, Nat.zero_lt_succ _⟩))
    (fun q => match q with | .doneAcc => accOut | .doneRej => !accOut | _ => false)
    (Finset.univ : Finset (Prop1State (Prop1Node C T (maxNextLen M)))).toList
    (Finset.univ : Finset (Option (Prop1Node C T (maxNextLen M) × Bool))).toList
    (prop1Step? M T)
    (prop1Step?_wf M T)

/-- `prop1UDPDA` is always deterministic (`IsUDPDA`). -/
theorem prop1UDPDA_isUDPDA {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (T : Nat) (c0 : C) (accOut : Bool) :
    IsUDPDA (prop1UDPDA M T c0 accOut) :=
  stepFunUDPDA_isUDPDA _ _ _ _ _ (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
    (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)) (prop1Step? M T) (prop1Step?_wf M T)

/-- Polynomial size bound for `prop1UDPDA`. -/
theorem pdaSize_prop1UDPDA {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (T : Nat) (c0 : C) (accOut : Bool) :
    pdaSize (prop1UDPDA M T c0 accOut) <=
      (Fintype.card C * ((T + 1) * (maxNextLen M + 1)) + 4) *
      (2 * (Fintype.card C * ((T + 1) * (maxNextLen M + 1))) + 1) := by
  dsimp only [pdaSize]
  simp only [card_prop1State, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  rw [Nat.mul_comm _ 2]

private theorem stepsT_zero_inv_local {Q Gamma : Type} {A : UnaryPDA Q Gamma}
    {c1 c2 : Prod Q (List Gamma)} {n : Nat} (h : A.StepsT c1 0 n c2) :
    n = 0 /\ c1 = c2 := by
  cases h; exact ⟨rfl, rfl⟩

private theorem stackTop_cons_fst {Gamma : Type} (bot : Gamma) {x : Gamma} {stk : List Gamma}
    (hne : Ne stk []) : (stackTop bot (x :: stk)).1 = x := by
  cases stk with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

private theorem list_any_eq_of_mem {α : Type} (L : List α) (f g : α -> Bool)
    (h : forall a, a ∈ L -> f a = g a) : L.any f = L.any g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.any_cons]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem list_all_eq_of_mem {α : Type} (L : List α) (f g : α -> Bool)
    (h : forall a, a ∈ L -> f a = g a) : L.all f = L.all g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.all_cons]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem prop1UDPDA_step_iff {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (T : Nat) (c0 : C) (accOut : Bool)
    {q : Prop1State (Prop1Node C T (maxNextLen M))}
    {stk : List (Option (Prop1Node C T (maxNextLen M) × Bool))}
    (hv : ValidStack none stk) {b : Bool}
    {c2 : Prod (Prop1State (Prop1Node C T (maxNextLen M)))
      (List (Option (Prop1Node C T (maxNextLen M) × Bool)))} :
    (prop1UDPDA M T c0 accOut).Step (q, stk) b c2 <->
      Exists (fun res => prop1Step? M T q (stackTop none stk).1 = some res /\
        b = res.1 /\ c2 = (res.2.1, applyStepFunPush none stk res.2.2)) :=
  stepFunUDPDA_step_iff _ _ _ _ _ (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
    (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)) (prop1Step? M T) (prop1Step?_wf M T) hv

private theorem prop1UDPDA_subtree_run {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (T : Nat) (c0 : C) (accOut : Bool) :
    forall (m : Nat) (nd : Prop1Node C T (maxNextLen M))
      (stk : List (Option (Prop1Node C T (maxNextLen M) × Bool))),
      prop1NodeMeasure M T nd <= m ->
      ValidStack none stk ->
      Exists (fun Tsub : Nat =>
        (prop1UDPDA M T c0 accOut).StepsT (.explore nd, stk) Tsub 0
          (if prop1TreeEval M T nd then .acc else .rej, stk) /\
        (forall t n' c', t <= Tsub ->
          (prop1UDPDA M T c0 accOut).StepsT (.explore nd, stk) t n' c' ->
          n' = 0 /\ c'.1 ≠ .doneAcc /\ c'.1 ≠ .doneRej)) := by
  set A := prop1UDPDA M T c0 accOut
  have hdet := prop1UDPDA_isUDPDA M T c0 accOut
  have step_of : forall {q stk b dst ps}, ValidStack none stk ->
      prop1Step? M T q (stackTop none stk).1 = some (b, dst, ps) ->
      A.Step (q, stk) b (dst, applyStepFunPush none stk ps) := fun {q stk b dst ps} hv h =>
    (prop1UDPDA_step_iff M T c0 accOut hv).mpr ⟨(b, dst, ps), h, rfl, rfl⟩
  have hsplit_aux : forall {c_a c_b : _} {Ta Tb : Nat}
      (hpre : A.StepsT c_a Ta 0 c_b)
      (hpre_ok : forall t n' c', t <= Ta -> A.StepsT c_a t n' c' ->
        n' = 0 /\ c'.1 ≠ .doneAcc /\ c'.1 ≠ .doneRej)
      (hpost_ok : forall t n' c', t <= Tb -> A.StepsT c_b t n' c' ->
        n' = 0 /\ c'.1 ≠ .doneAcc /\ c'.1 ≠ .doneRej)
      (hv_a : ValidStack none c_a.2),
      forall t n' c', t <= Ta + Tb -> A.StepsT c_a t n' c' ->
        n' = 0 /\ c'.1 ≠ .doneAcc /\ c'.1 ≠ .doneRej := by
    intro c_a c_b Ta Tb hpre hpre_ok hpost_ok hv_a t n' c' ht hs
    by_cases hle : t <= Ta
    · exact hpre_ok t n' c' hle hs
    · rw [show t = Ta + (t - Ta) from by omega] at hs
      obtain ⟨n1, n2, c1, hn, h1, h2⟩ := UnaryPDA.StepsT.split Ta (t - Ta) hs
      obtain ⟨hn1, hc1⟩ := hdet.stepsT_det hv_a hpre h1
      subst hc1
      have hpost := hpost_ok (t - Ta) n2 c' (by omega) h2
      exact ⟨by omega, hpost.2⟩
  have hstep_ok : forall {c1 c2 : _} {b : Bool}, ValidStack none c1.2 ->
      A.Step c1 b c2 -> b = false ->
      c1.1 ≠ .doneAcc -> c1.1 ≠ .doneRej -> c2.1 ≠ .doneAcc -> c2.1 ≠ .doneRej ->
      forall t n' c', t <= 1 -> A.StepsT c1 t n' c' ->
        n' = 0 /\ c'.1 ≠ .doneAcc /\ c'.1 ≠ .doneRej := by
    intro c1 c2 b hv hs hb h1a h1r h2a h2r t n' c' ht hsT
    cases t with
    | zero =>
      obtain ⟨rfl, hc'⟩ := stepsT_zero_inv_local hsT
      rw [<- hc']; exact ⟨rfl, h1a, h1r⟩
    | succ t' =>
      have ht0 : t' = 0 := by omega
      subst ht0
      have hs1 : A.StepsT c1 1 (if b then 1 else 0) c2 := by
        simpa [Nat.zero_add] using UnaryPDA.StepsT.step hs (UnaryPDA.StepsT.refl _)
      obtain ⟨hn', hc'⟩ := hdet.stepsT_det hv hsT hs1
      rw [hn', hb, hc']; exact ⟨rfl, h2a, h2r⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro nd stk hm hv
    cases hk : prop1NodeKind M T nd with
    | leafAcc =>
      have hev : prop1TreeEval M T nd = true := prop1TreeEval_leafAcc hk
      have hs : A.Step (.explore nd, stk) false (.acc, stk) := by
        have hs0 : A.Step (.explore nd, stk) false
            (.acc, applyStepFunPush none stk [(stackTop none stk).1]) :=
          step_of hv (by simp [prop1Step?, hk])
        rwa [applyStepFunPush_single none hv] at hs0
      simp only [hev, ↓reduceIte]
      refine ⟨1, by simpa [Nat.zero_add] using UnaryPDA.StepsT.step hs (UnaryPDA.StepsT.refl _), ?_⟩
      exact hstep_ok hv hs rfl (by simp) (by simp) (by simp) (by simp)
    | leafRej =>
      have hev : prop1TreeEval M T nd = false := prop1TreeEval_leafRej hk
      have hs : A.Step (.explore nd, stk) false (.rej, stk) := by
        have hs0 : A.Step (.explore nd, stk) false
            (.rej, applyStepFunPush none stk [(stackTop none stk).1]) :=
          step_of hv (by simp [prop1Step?, hk])
        rwa [applyStepFunPush_single none hv] at hs0
      simp only [hev, Bool.false_eq_true, ↓reduceIte]
      refine ⟨1, by simpa [Nat.zero_add] using UnaryPDA.StepsT.step hs (UnaryPDA.StepsT.refl _), ?_⟩
      exact hstep_ok hv hs rfl (by simp) (by simp) (by simp) (by simp)
    | existNode l r =>
      have hml := (prop1NodeMeasure_children_lt M T nd l r (Or.inl hk)).1
      have hmr := (prop1NodeMeasure_children_lt M T nd l r (Or.inl hk)).2
      have hvm : m > 0 := by omega
      have hs1 : A.Step (.explore nd, stk) false (.explore l, some (nd, false) :: stk) := by
        have hs0 : A.Step (.explore nd, stk) false
            (.explore l, applyStepFunPush none stk [some (nd, false), (stackTop none stk).1]) :=
          step_of hv (by simp [prop1Step?, hk])
        rwa [applyStepFunPush_pair none hv] at hs0
      have hvL : ValidStack none (some (nd, false) :: stk) := by
        rcases hv with ⟨up, hup, hnb⟩
        exact ⟨some (nd, false) :: up, by rw [hup, List.cons_append],
          fun hmem => by rcases List.mem_cons.mp hmem with h1 | h2; cases h1; exact hnb h2⟩
      obtain ⟨Tl, hlRun, hlOk⟩ := ih (m - 1) (by omega) l (some (nd, false) :: stk) (by omega) hvL
      have hs1_t : A.StepsT (.explore nd, stk) 1 0 (.explore l, some (nd, false) :: stk) :=
        UnaryPDA.StepsT.step hs1 (UnaryPDA.StepsT.refl _)
      have hs1_ok := hstep_ok hv hs1 rfl (by simp) (by simp) (by simp) (by simp)
      cases hL : prop1TreeEval M T l
      · rw [hL] at hlRun
        have hs2 : A.Step (.rej, some (nd, false) :: stk) false
            (.explore r, some (nd, true) :: stk) := by
          have hs0 : A.Step (.rej, some (nd, false) :: stk) false
              (.explore r, applyStepFunPush none (some (nd, false) :: stk) [some (nd, true)]) :=
            step_of hvL (by
              unfold prop1Step?; rw [stackTop_cons_fst none hv.ne_nil]; simp [hk])
          rwa [applyStepFunPush_replace none hvL] at hs0
        have hvR : ValidStack none (some (nd, true) :: stk) := by
          rcases hv with ⟨up, hup, hnb⟩
          exact ⟨some (nd, true) :: up, by rw [hup, List.cons_append],
            fun hmem => by rcases List.mem_cons.mp hmem with h1 | h2; cases h1; exact hnb h2⟩
        obtain ⟨Tr, hrRun, hrOk⟩ := ih (m - 1) (by omega) r (some (nd, true) :: stk) (by omega) hvR
        have hs3 : A.Step (if prop1TreeEval M T r then .acc else .rej, some (nd, true) :: stk) false
            (if prop1TreeEval M T r then .acc else .rej, stk) := by
          cases hr : prop1TreeEval M T r
          · have hs0 : A.Step (.rej, some (nd, true) :: stk) false
                (.rej, applyStepFunPush none (some (nd, true) :: stk) []) :=
              step_of hvR (by
                unfold prop1Step?; rw [stackTop_cons_fst none hv.ne_nil]; simp [hk])
            rwa [applyStepFunPush_pop none hv] at hs0
          · have hs0 : A.Step (.acc, some (nd, true) :: stk) false
                (.acc, applyStepFunPush none (some (nd, true) :: stk) []) :=
              step_of hvR (by
                unfold prop1Step?; rw [stackTop_cons_fst none hv.ne_nil]; simp [hk])
            rwa [applyStepFunPush_pop none hv] at hs0
        have hev : prop1TreeEval M T nd = prop1TreeEval M T r := by
          rw [prop1TreeEval_existNode hk, hL]; rfl
        rw [hev]
        have hs1l : A.StepsT (.explore nd, stk) (1 + Tl) 0 (.rej, some (nd, false) :: stk) := by
          simpa [Nat.zero_add] using hs1_t.trans hlRun
        have hs1l_ok := hsplit_aux hs1_t hs1_ok hlOk hv
        have hs2_t : A.StepsT (.rej, some (nd, false) :: stk) 1 0
            (.explore r, some (nd, true) :: stk) :=
          UnaryPDA.StepsT.step hs2 (UnaryPDA.StepsT.refl _)
        have hs2_ok := hstep_ok hvL hs2 rfl (by simp) (by simp) (by simp) (by simp)
        have hs1l2 : A.StepsT (.explore nd, stk) (1 + Tl + 1) 0
            (.explore r, some (nd, true) :: stk) := by
          simpa [Nat.zero_add] using hs1l.trans hs2_t
        have hs1l2_ok := hsplit_aux hs1l hs1l_ok hs2_ok hv
        have hs1l2r : A.StepsT (.explore nd, stk) (1 + Tl + 1 + Tr) 0
            (if prop1TreeEval M T r then .acc else .rej, some (nd, true) :: stk) := by
          simpa [Nat.zero_add] using hs1l2.trans hrRun
        have hs1l2r_ok := hsplit_aux hs1l2 hs1l2_ok hrOk hv
        have hs3_t : A.StepsT (if prop1TreeEval M T r then .acc else .rej, some (nd, true) :: stk) 1 0
            (if prop1TreeEval M T r then .acc else .rej, stk) :=
          UnaryPDA.StepsT.step hs3 (UnaryPDA.StepsT.refl _)
        have hs3_ok : forall t n' c', t <= 1 ->
            A.StepsT (if prop1TreeEval M T r then .acc else .rej, some (nd, true) :: stk) t n' c' ->
            n' = 0 /\ c'.1 ≠ .doneAcc /\ c'.1 ≠ .doneRej :=
          hstep_ok hvR hs3 rfl (by cases prop1TreeEval M T r <;> simp)
            (by cases prop1TreeEval M T r <;> simp)
            (by cases prop1TreeEval M T r <;> simp)
            (by cases prop1TreeEval M T r <;> simp)
        refine ⟨1 + Tl + 1 + Tr + 1, by simpa [Nat.zero_add] using hs1l2r.trans hs3_t,
          hsplit_aux hs1l2r hs1l2r_ok hs3_ok hv⟩
      · rw [hL] at hlRun
        have hs2 : A.Step (.acc, some (nd, false) :: stk) false (.acc, stk) := by
          have hs0 : A.Step (.acc, some (nd, false) :: stk) false
              (.acc, applyStepFunPush none (some (nd, false) :: stk) []) :=
            step_of hvL (by
              unfold prop1Step?; rw [stackTop_cons_fst none hv.ne_nil]; simp [hk])
          rwa [applyStepFunPush_pop none hv] at hs0
        have hev : prop1TreeEval M T nd = true := by rw [prop1TreeEval_existNode hk, hL]; rfl
        simp only [hev, ↓reduceIte]
        have hs1l : A.StepsT (.explore nd, stk) (1 + Tl) 0 (.acc, some (nd, false) :: stk) := by
          simpa [Nat.zero_add] using hs1_t.trans hlRun
        have hs1l_ok := hsplit_aux hs1_t hs1_ok hlOk hv
        have hs2_t : A.StepsT (.acc, some (nd, false) :: stk) 1 0 (.acc, stk) :=
          UnaryPDA.StepsT.step hs2 (UnaryPDA.StepsT.refl _)
        have hs2_ok := hstep_ok hvL hs2 rfl (by simp) (by simp) (by simp) (by simp)
        refine ⟨1 + Tl + 1, by simpa [Nat.zero_add] using hs1l.trans hs2_t,
          hsplit_aux hs1l hs1l_ok hs2_ok hv⟩
    | univNode l r =>
      have hml := (prop1NodeMeasure_children_lt M T nd l r (Or.inr hk)).1
      have hmr := (prop1NodeMeasure_children_lt M T nd l r (Or.inr hk)).2
      have hvm : m > 0 := by omega
      have hs1 : A.Step (.explore nd, stk) false (.explore l, some (nd, false) :: stk) := by
        have hs0 : A.Step (.explore nd, stk) false
            (.explore l, applyStepFunPush none stk [some (nd, false), (stackTop none stk).1]) :=
          step_of hv (by simp [prop1Step?, hk])
        rwa [applyStepFunPush_pair none hv] at hs0
      have hvL : ValidStack none (some (nd, false) :: stk) := by
        rcases hv with ⟨up, hup, hnb⟩
        exact ⟨some (nd, false) :: up, by rw [hup, List.cons_append],
          fun hmem => by rcases List.mem_cons.mp hmem with h1 | h2; cases h1; exact hnb h2⟩
      obtain ⟨Tl, hlRun, hlOk⟩ := ih (m - 1) (by omega) l (some (nd, false) :: stk) (by omega) hvL
      have hs1_t : A.StepsT (.explore nd, stk) 1 0 (.explore l, some (nd, false) :: stk) :=
        UnaryPDA.StepsT.step hs1 (UnaryPDA.StepsT.refl _)
      have hs1_ok := hstep_ok hv hs1 rfl (by simp) (by simp) (by simp) (by simp)
      cases hL : prop1TreeEval M T l
      · rw [hL] at hlRun
        have hs2 : A.Step (.rej, some (nd, false) :: stk) false (.rej, stk) := by
          have hs0 : A.Step (.rej, some (nd, false) :: stk) false
              (.rej, applyStepFunPush none (some (nd, false) :: stk) []) :=
            step_of hvL (by
              unfold prop1Step?; rw [stackTop_cons_fst none hv.ne_nil]; simp [hk])
          rwa [applyStepFunPush_pop none hv] at hs0
        have hev : prop1TreeEval M T nd = false := by rw [prop1TreeEval_univNode hk, hL]; rfl
        simp only [hev, Bool.false_eq_true, ↓reduceIte]
        have hs1l : A.StepsT (.explore nd, stk) (1 + Tl) 0 (.rej, some (nd, false) :: stk) := by
          simpa [Nat.zero_add] using hs1_t.trans hlRun
        have hs1l_ok := hsplit_aux hs1_t hs1_ok hlOk hv
        have hs2_t : A.StepsT (.rej, some (nd, false) :: stk) 1 0 (.rej, stk) :=
          UnaryPDA.StepsT.step hs2 (UnaryPDA.StepsT.refl _)
        have hs2_ok := hstep_ok hvL hs2 rfl (by simp) (by simp) (by simp) (by simp)
        refine ⟨1 + Tl + 1, by simpa [Nat.zero_add] using hs1l.trans hs2_t,
          hsplit_aux hs1l hs1l_ok hs2_ok hv⟩
      · rw [hL] at hlRun
        have hs2 : A.Step (.acc, some (nd, false) :: stk) false
            (.explore r, some (nd, true) :: stk) := by
          have hs0 : A.Step (.acc, some (nd, false) :: stk) false
              (.explore r, applyStepFunPush none (some (nd, false) :: stk) [some (nd, true)]) :=
            step_of hvL (by
              unfold prop1Step?; rw [stackTop_cons_fst none hv.ne_nil]; simp [hk])
          rwa [applyStepFunPush_replace none hvL] at hs0
        have hvR : ValidStack none (some (nd, true) :: stk) := by
          rcases hv with ⟨up, hup, hnb⟩
          exact ⟨some (nd, true) :: up, by rw [hup, List.cons_append],
            fun hmem => by rcases List.mem_cons.mp hmem with h1 | h2; cases h1; exact hnb h2⟩
        obtain ⟨Tr, hrRun, hrOk⟩ := ih (m - 1) (by omega) r (some (nd, true) :: stk) (by omega) hvR
        have hs3 : A.Step (if prop1TreeEval M T r then .acc else .rej, some (nd, true) :: stk) false
            (if prop1TreeEval M T r then .acc else .rej, stk) := by
          cases hr : prop1TreeEval M T r
          · have hs0 : A.Step (.rej, some (nd, true) :: stk) false
                (.rej, applyStepFunPush none (some (nd, true) :: stk) []) :=
              step_of hvR (by
                unfold prop1Step?; rw [stackTop_cons_fst none hv.ne_nil]; simp [hk])
            rwa [applyStepFunPush_pop none hv] at hs0
          · have hs0 : A.Step (.acc, some (nd, true) :: stk) false
                (.acc, applyStepFunPush none (some (nd, true) :: stk) []) :=
              step_of hvR (by
                unfold prop1Step?; rw [stackTop_cons_fst none hv.ne_nil]; simp [hk])
            rwa [applyStepFunPush_pop none hv] at hs0
        have hev : prop1TreeEval M T nd = prop1TreeEval M T r := by
          rw [prop1TreeEval_univNode hk, hL]; rfl
        rw [hev]
        have hs1l : A.StepsT (.explore nd, stk) (1 + Tl) 0 (.acc, some (nd, false) :: stk) := by
          simpa [Nat.zero_add] using hs1_t.trans hlRun
        have hs1l_ok := hsplit_aux hs1_t hs1_ok hlOk hv
        have hs2_t : A.StepsT (.acc, some (nd, false) :: stk) 1 0
            (.explore r, some (nd, true) :: stk) :=
          UnaryPDA.StepsT.step hs2 (UnaryPDA.StepsT.refl _)
        have hs2_ok := hstep_ok hvL hs2 rfl (by simp) (by simp) (by simp) (by simp)
        have hs1l2 : A.StepsT (.explore nd, stk) (1 + Tl + 1) 0
            (.explore r, some (nd, true) :: stk) := by
          simpa [Nat.zero_add] using hs1l.trans hs2_t
        have hs1l2_ok := hsplit_aux hs1l hs1l_ok hs2_ok hv
        have hs1l2r : A.StepsT (.explore nd, stk) (1 + Tl + 1 + Tr) 0
            (if prop1TreeEval M T r then .acc else .rej, some (nd, true) :: stk) := by
          simpa [Nat.zero_add] using hs1l2.trans hrRun
        have hs1l2r_ok := hsplit_aux hs1l2 hs1l2_ok hrOk hv
        have hs3_t : A.StepsT (if prop1TreeEval M T r then .acc else .rej, some (nd, true) :: stk) 1 0
            (if prop1TreeEval M T r then .acc else .rej, stk) :=
          UnaryPDA.StepsT.step hs3 (UnaryPDA.StepsT.refl _)
        have hs3_ok : forall t n' c', t <= 1 ->
            A.StepsT (if prop1TreeEval M T r then .acc else .rej, some (nd, true) :: stk) t n' c' ->
            n' = 0 /\ c'.1 ≠ .doneAcc /\ c'.1 ≠ .doneRej :=
          hstep_ok hvR hs3 rfl (by cases prop1TreeEval M T r <;> simp)
            (by cases prop1TreeEval M T r <;> simp)
            (by cases prop1TreeEval M T r <;> simp)
            (by cases prop1TreeEval M T r <;> simp)
        refine ⟨1 + Tl + 1 + Tr + 1, by simpa [Nat.zero_add] using hs1l2r.trans hs3_t,
          hsplit_aux hs1l2r hs1l2r_ok hs3_ok hv⟩

private theorem prop1UDPDA_done_loop {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (T : Nat) (c0 : C) (accOut : Bool) (isAcc : Bool) :
    let qd : Prop1State (Prop1Node C T (maxNextLen M)) := if isAcc then .doneAcc else .doneRej
    forall n : Nat, (prop1UDPDA M T c0 accOut).StepsT (qd, [none]) n n (qd, [none]) /\
      forall c', (prop1UDPDA M T c0 accOut).StepsT (qd, [none]) n n c' -> c' = (qd, [none]) := by
  intro qd n
  set A := prop1UDPDA M T c0 accOut
  have hbot : A.bot = none := rfl
  have hstep : A.Step (qd, [none]) true (qd, [none]) := by
    refine (prop1UDPDA_step_iff M T c0 accOut (validStack_bot none)).mpr ?_
    cases isAcc <;> exact ⟨(true, _, []), by simp [qd, prop1Step?, stackTop], rfl, rfl⟩
  have hrun : forall m, A.StepsT (qd, [none]) m m (qd, [none]) := by
    intro m; induction m with
    | zero => exact UnaryPDA.StepsT.refl _
    | succ k ih => simpa using UnaryPDA.StepsT.step hstep ih
  refine ⟨hrun n, fun c' hs => ?_⟩
  exact ((prop1UDPDA_isUDPDA M T c0 accOut).stepsT_det (hbot ▸ validStack_bot none) hs (hrun n)).2

/-- Exact language acceptance for `prop1UDPDA`: for every `n : Nat`, `prop1UDPDA M T c0 accOut`
accepts `a^n` iff `M.eval T c0 = accOut`. -/
theorem prop1UDPDA_accepts_iff {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (T : Nat) (c0 : C) (accOut : Bool) (n : Nat) :
    (prop1UDPDA M T c0 accOut).Accepts n <-> M.eval T c0 = accOut := by
  set A := prop1UDPDA M T c0 accOut
  have hbot : A.bot = none := rfl
  set root : Prop1Node C T (maxNextLen M) := (c0, ⟨T, Nat.lt_succ_self T⟩, ⟨0, Nat.zero_lt_succ _⟩)
  have hdet := prop1UDPDA_isUDPDA M T c0 accOut
  have hev : prop1TreeEval M T root = M.eval T c0 :=
    prop1TreeEval_eq_atmEval M T T (Nat.lt_succ_self T) c0
  obtain ⟨Tsub, hsub, hok⟩ := prop1UDPDA_subtree_run M T c0 accOut (prop1NodeMeasure M T root) root [none]
    (Nat.le_refl _) (validStack_bot none)
  let doneQ : Prop1State (Prop1Node C T (maxNextLen M)) :=
    if M.eval T c0 then .doneAcc else .doneRej
  have htoDone : A.Step (if M.eval T c0 then .acc else .rej, [none]) false (doneQ, [none]) := by
    refine (prop1UDPDA_step_iff M T c0 accOut (validStack_bot none)).mpr ?_
    cases hm : M.eval T c0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨(false, .doneRej, []), by simp [prop1Step?, stackTop], rfl,
        by simp [doneQ, hm, applyStepFunPush, stackTop]⟩
    · simp only [↓reduceIte]
      exact ⟨(false, .doneAcc, []), by simp [prop1Step?, stackTop], rfl,
        by simp [doneQ, hm, applyStepFunPush, stackTop]⟩
  have hfull : A.StepsT (A.start, [none]) (Tsub + 1) 0 (doneQ, [none]) := by
    have hsub' : A.StepsT (A.start, [none]) Tsub 0 (if M.eval T c0 then .acc else .rej, [none]) := by
      change A.StepsT (.explore root, [none]) Tsub 0 (if M.eval T c0 then .acc else .rej, [none])
      rw [<- hev]
      exact hsub
    exact hsub'.trans (UnaryPDA.StepsT.step htoDone (UnaryPDA.StepsT.refl _))
  have hdone_acc : A.accept doneQ = true <-> M.eval T c0 = accOut := by
    cases hm : M.eval T c0 <;> cases accOut <;> simp [A, prop1UDPDA, stepFunUDPDA, doneQ, hm]
  constructor
  · rintro ⟨qf, stkf, hs, hacc⟩
    obtain ⟨t, ht⟩ := hs.toStepsT
    change A.StepsT (.explore root, [none]) t n (qf, stkf) at ht
    by_cases hle : t <= Tsub
    · have hnd := (hok t n (qf, stkf) hle ht).2
      cases qf with
      | explore _ => simp [A, prop1UDPDA, stepFunUDPDA] at hacc
      | acc => simp [A, prop1UDPDA, stepFunUDPDA] at hacc
      | rej => simp [A, prop1UDPDA, stepFunUDPDA] at hacc
      | doneAcc => exact False.elim (hnd.1 rfl)
      | doneRej => exact False.elim (hnd.2 rfl)
    · rw [show t = (Tsub + 1) + (t - (Tsub + 1)) from by omega] at ht
      obtain ⟨n1, n2, c1, _, hpre, hpost⟩ := UnaryPDA.StepsT.split (Tsub + 1) (t - (Tsub + 1)) ht
      have hpre' : A.StepsT (A.start, [none]) (Tsub + 1) n1 c1 := hpre
      obtain ⟨_, hc1⟩ := hdet.stepsT_det (hbot ▸ validStack_bot none) hpre' hfull
      subst hc1
      have hdl : A.StepsT (doneQ, [none]) (t - (Tsub + 1)) (t - (Tsub + 1)) (doneQ, [none]) := by
        cases hm : M.eval T c0
        · simpa [doneQ, hm] using (prop1UDPDA_done_loop M T c0 accOut false (t - (Tsub + 1))).1
        · simpa [doneQ, hm] using (prop1UDPDA_done_loop M T c0 accOut true (t - (Tsub + 1))).1
      obtain ⟨_, hce⟩ := hdet.stepsT_det (hbot ▸ validStack_bot none) hpost hdl
      rw [(Prod.mk.inj hce).1] at hacc
      exact hdone_acc.mp hacc
  · intro heq
    have hdl : A.StepsT (doneQ, [none]) n n (doneQ, [none]) := by
      cases hm : M.eval T c0
      · simpa [doneQ, hm] using (prop1UDPDA_done_loop M T c0 accOut false n).1
      · simpa [doneQ, hm] using (prop1UDPDA_done_loop M T c0 accOut true n).1
    have hfin := (hfull.trans hdl).toSteps
    rw [Nat.zero_add] at hfin
    change A.Steps (A.start, [A.bot]) n (doneQ, [none]) at hfin
    exact ⟨doneQ, [none], hfin, hdone_acc.mpr heq⟩

/-- **Proposition 1 (`ATM` to `UDPDA` Emptiness and Universality, Section 2, `[ChistikovM14-P2-1]`):**
For every finite `ATM C`, configuration `c0`, and depth bound `T`, there exist polynomial-size
deterministic unary PDAs `A_emp` and `A_univ` such that `¬ A_emp.IsEmpty ↔ M.eval T c0 = true` and
`A_univ.IsUniversal ↔ M.eval T c0 = true` (coinciding with `M.Accepts c0` whenever `M.HaltsIn T c0`). -/
theorem prop1_atm_to_udpda {C : Type} [Fintype C] [DecidableEq C]
    (M : ATM C) (T : Nat) (c0 : C) :
    Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun Gamma : Type => Exists (fun (_ : Fintype Gamma) => Exists (fun (_ : DecidableEq Gamma) =>
        Exists (fun A_emp : UnaryPDA Q Gamma => Exists (fun A_univ : UnaryPDA Q Gamma =>
          IsUDPDA A_emp /\ IsUDPDA A_univ /\
          pdaSize A_emp <= (Fintype.card C * ((T + 1) * (maxNextLen M + 1)) + 4) *
            (2 * (Fintype.card C * ((T + 1) * (maxNextLen M + 1))) + 1) /\
          pdaSize A_univ <= (Fintype.card C * ((T + 1) * (maxNextLen M + 1)) + 4) *
            (2 * (Fintype.card C * ((T + 1) * (maxNextLen M + 1))) + 1) /\
          (Not A_emp.IsEmpty <-> M.eval T c0 = true) /\
          (A_univ.IsUniversal <-> M.eval T c0 = true) /\
          (M.HaltsIn T c0 ->
            (Not A_emp.IsEmpty <-> M.Accepts c0) /\
            (A_univ.IsUniversal <-> M.Accepts c0)))))))))) := by
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance,
    prop1UDPDA M T c0 true, prop1UDPDA M T c0 true,
    prop1UDPDA_isUDPDA M T c0 true, prop1UDPDA_isUDPDA M T c0 true,
    pdaSize_prop1UDPDA M T c0 true, pdaSize_prop1UDPDA M T c0 true, ?_, ?_, ?_⟩
  · constructor
    · intro hne
      by_contra hfalse
      apply hne
      intro n hacc
      exact hfalse ((prop1UDPDA_accepts_iff M T c0 true n).mp hacc)
    · intro htrue hemp
      exact hemp 0 ((prop1UDPDA_accepts_iff M T c0 true 0).mpr htrue)
  · constructor
    · intro huniv
      exact (prop1UDPDA_accepts_iff M T c0 true 0).mp (huniv 0)
    · intro htrue n
      exact (prop1UDPDA_accepts_iff M T c0 true n).mpr htrue
  · intro hhalt
    rw [M.accepts_iff_eval_of_haltsIn hhalt]
    refine ⟨?_, ?_⟩
    · constructor
      · intro hne; by_contra hf; apply hne; intro n hacc
        exact hf ((prop1UDPDA_accepts_iff M T c0 true n).mp hacc)
      · intro ht hemp; exact hemp 0 ((prop1UDPDA_accepts_iff M T c0 true 0).mpr ht)
    · constructor
      · intro hu; exact (prop1UDPDA_accepts_iff M T c0 true 0).mp (hu 0)
      · intro ht n; exact (prop1UDPDA_accepts_iff M T c0 true n).mpr ht

private theorem writeAt_getD {Γ : Type} (blank : Γ) (l : List Γ) (i j : Nat) (a : Γ) :
    (writeAt blank l i a).getD j blank = if j = i then a else l.getD j blank := by
  unfold writeAt
  set pad := l ++ List.replicate (i + 1 - l.length) blank
  have hpad : pad.length = max l.length (i + 1) := by
    simp only [pad, List.length_append, List.length_replicate]; omega
  have hilt : i < pad.length := by rw [hpad]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hji : j = i
  · subst hji; simp [hilt]
  · have hij : i ≠ j := Ne.symm hji
    simp only [hji, hij, ↓reduceIte]
    by_cases hjlt : j < l.length
    · simp only [pad, List.getElem?_append_left hjlt, List.getD_eq_getElem?_getD]
    · by_cases hjp : j < pad.length
      · have hrep : pad[j]? = some blank := by
          simp only [pad, List.getElem?_append_right (Nat.le_of_not_lt hjlt), List.getElem?_replicate]
          have hsub : j - l.length < i + 1 - l.length := by rw [hpad] at hjp; omega
          simp [hsub]
        rw [hrep, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hjlt), Option.getD_none]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hjp), Option.getD_none,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hjlt), Option.getD_none]

/-- **Proposition 1 (`TapeATM` Specialization):** Any time-`T` bounded `TapeATM` language
decider `M.DecidesInTime T L` compiles on bounded tape configurations `(TCfg)` into `UDPDA`
emptiness and universality instances deciding `L x = true`. -/
theorem prop1_tapeATM_to_udpda {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : TapeATM Q Γ) (T : Nat -> Nat) (L : List Bool -> Bool) (hdec : M.DecidesInTime T L)
    (x : List Bool) :
    let K := T x.length
    let C := Prod Q (Prod (Fin (x.length + 1)) (Prod (Fin (K + 2)) (Fin (K + 2) -> Γ)))
    Exists (fun M' : ATM C => Exists (fun c0 : C =>
      (M'.eval K c0 = L x) /\
      (M'.HaltsIn K c0) /\
      (Exists (fun Q' : Type => Exists (fun (_ : Fintype Q') => Exists (fun (_ : DecidableEq Q') =>
        Exists (fun Gamma' : Type => Exists (fun (_ : Fintype Gamma') => Exists (fun (_ : DecidableEq Gamma') =>
          Exists (fun A_emp : UnaryPDA Q' Gamma' => Exists (fun A_univ : UnaryPDA Q' Gamma' =>
            IsUDPDA A_emp /\ IsUDPDA A_univ /\
            (Not A_emp.IsEmpty <-> L x = true) /\
            (A_univ.IsUniversal <-> L x = true)))))))))))) := by
  intro K C
  let : DecidableEq (Fin (K + 2) -> Γ) := fun f g =>
    decidable_of_iff (forall i : Fin (K + 2), f i = g i) funext_iff.symm
  let decCfg : C -> TCfg Q Γ := fun ⟨q, ih, wh, tp⟩ =>
    ⟨q, ih.1, wh.1, (List.finRange (K + 2)).map (fun i => tp i)⟩
  let encCfg : TCfg Q Γ -> C := fun c =>
    (c.state,
     ⟨min c.ihead x.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     ⟨min c.whead (K + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     fun i => c.tape.getD i.1 M.blank)
  let M' : ATM C :=
    { mode := fun c => M.mode c.1
      next := fun c => ((M.toATM x).next (decCfg c)).map encCfg }
  have henc_next : forall cfg : TCfg Q Γ, cfg.ihead <= x.length -> cfg.whead <= K + 1 ->
      M'.next (encCfg cfg) = ((M.toATM x).next cfg).map encCfg := by
    intro cfg hi hw
    have hwlt : cfg.whead < K + 2 := by omega
    have hst : (decCfg (encCfg cfg)).state = cfg.state := rfl
    have hih : (decCfg (encCfg cfg)).ihead = cfg.ihead := by
      simp [decCfg, encCfg, Nat.min_eq_left hi]
    have hwh : (decCfg (encCfg cfg)).whead = cfg.whead := by
      simp [decCfg, encCfg, Nat.min_eq_left hw]
    have hcell : (decCfg (encCfg cfg)).tape.getD cfg.whead M.blank = cfg.tape.getD cfg.whead M.blank := by
      dsimp only [decCfg, encCfg]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hwlt]),
        List.getElem_map, List.getElem_finRange]
      rfl
    dsimp only [M', TapeATM.toATM]
    rw [hst, hih, hwh, hcell, List.map_map, List.map_map]
    congr 1; funext tr
    dsimp only [Function.comp_def, TapeATM.applyTr, encCfg]
    refine Prod.ext rfl (Prod.ext (Fin.ext (by simp [decCfg, Nat.min_eq_left hi]))
      (Prod.ext (Fin.ext (by simp [decCfg, Nat.min_eq_left hw])) ?_))
    funext j
    dsimp only [decCfg]
    rw [Nat.min_eq_left hw, writeAt_getD, writeAt_getD]
    by_cases hj : j.1 = cfg.whead
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [j.2]),
        List.getElem_map, List.getElem_finRange]
      rfl
  have hagree : forall (t : Nat) (cfg : TCfg Q Γ),
      cfg.ihead <= x.length -> cfg.whead + t <= K + 1 ->
      M'.eval t (encCfg cfg) = (M.toATM x).eval t cfg /\
      (M'.HaltsIn t (encCfg cfg) <-> (M.toATM x).HaltsIn t cfg) := by
    intro t
    induction t with
    | zero =>
      intro cfg _ _
      exact ⟨by simp [ATM.eval, M', encCfg, TapeATM.toATM],
        by simp [ATM.HaltsIn, M', encCfg, TapeATM.toATM]⟩
    | succ d ih =>
      intro cfg hi hw
      have hw1 : cfg.whead <= K + 1 := by omega
      have hnxt := henc_next cfg hi hw1
      have ih_children : forall tr, tr ∈ M.delta cfg.state x[cfg.ihead]? (cfg.tape.getD cfg.whead M.blank) ->
          let nxt := M.applyTr x.length cfg tr
          M'.eval d (encCfg nxt) = (M.toATM x).eval d nxt /\
          (M'.HaltsIn d (encCfg nxt) <-> (M.toATM x).HaltsIn d nxt) := by
        intro tr _
        apply ih
        · exact min_le_left _ _
        · dsimp only [TapeATM.applyTr]; have := tr.2.2.2.move_le cfg.whead; omega
      constructor
      · unfold ATM.eval
        have hmode : M'.mode (encCfg cfg) = (M.toATM x).mode cfg := rfl
        rw [hmode, hnxt]
        cases (M.toATM x).mode cfg with
        | acc => rfl
        | rej => rfl
        | exist =>
          dsimp only [TapeATM.toATM]
          simp only [List.any_map]
          exact list_any_eq_of_mem _ _ _ fun tr htr => (ih_children tr htr).1
        | univ =>
          dsimp only [TapeATM.toATM]
          simp only [List.all_map]
          exact list_all_eq_of_mem _ _ _ fun tr htr => (ih_children tr htr).1
      · unfold ATM.HaltsIn
        have hmode : M'.mode (encCfg cfg) = (M.toATM x).mode cfg := rfl
        rw [hmode, hnxt]
        simp only [List.mem_map]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr fun c2 hc2 => ?_)
            have hc2' : c2 ∈ ((M.toATM x).next cfg) := hc2
            unfold TapeATM.toATM at hc2'
            rcases List.mem_map.mp hc2' with ⟨tr, htr, rfl⟩
            exact (ih_children tr htr).2.mp (h (encCfg _) ⟨_, hc2, rfl⟩)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr fun c2 hc2 => ?_)
            rcases hc2 with ⟨c1, hc1, rfl⟩
            have hc1' : c1 ∈ ((M.toATM x).next cfg) := hc1
            unfold TapeATM.toATM at hc1'
            rcases List.mem_map.mp hc1' with ⟨tr, htr, rfl⟩
            exact (ih_children tr htr).2.mpr (h _ hc1)
  have hinit := hagree K M.init (Nat.zero_le _) (by dsimp only [TapeATM.init]; omega)
  have hevalK : M'.eval K (encCfg M.init) = L x := hinit.1.trans (hdec x).2
  have hhaltK : M'.HaltsIn K (encCfg M.init) := hinit.2.mpr (hdec x).1
  obtain ⟨Q', _, _, G', _, _, Ae, Au, hdAe, hdAu, _, _, hemp, huniv, _⟩ :=
    prop1_atm_to_udpda M' K (encCfg M.init)
  refine ⟨M', encCfg M.init, hevalK, hhaltK,
    Q', inferInstance, inferInstance, G', inferInstance, inferInstance, Ae, Au,
    hdAe, hdAu, ?_, ?_⟩
  · rw [hemp, hevalK]
  · rw [huniv, hevalK]

/-! ## Section 2: Theorem 2 (`UDPDA-Compressed-Membership` and `SLP-Query`) -/

private theorem getElem!_pos_local {α : Type} [Inhabited α] (xs : List α) (i : Nat)
    (hi : i < xs.length) : xs[i]! = xs[i]'hi := by
  simp [hi]

private theorem getElem?_eq_some_true_iff (xs : List Bool) (i : Nat) :
    xs[i]? = some true <-> i < xs.length /\ xs[i]! = true := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi, Option.some.injEq, getElem!_pos_local xs i hi]
    exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    exact ⟨fun h => (by cases h), fun h => False.elim (hi h.1)⟩

/-- `SLP-Query` predicate: position `n` lies within `|eval(P)|` and `eval(P)[n] = true`. -/
def SLPQuery (P : RootedSLP Bool) (n : Nat) : Prop :=
  n < P.eval.length /\ P.eval[n]! = true

/-- Heavy-path random access (`BLRSSW15`) decides `SLPQuery` exactly. -/
theorem slpQuery_iff_heavyPathAccess (P : RootedSLP Bool) (n : Nat) :
    SLPQuery P n <-> P.slp.heavyPathAccess P.root n = some true := by
  rw [blrssw15_heavyPathAccess_correct]
  exact (getElem?_eq_some_true_iff P.eval n).symm

/-- Linear jump-count bound for `SLP.heavyPathAccess`: at most `G.size` heavy-path jumps. -/
theorem heavyJumpCount_le_size {α : Type} (G : SLP α) {v pos : Nat}
    (hv : v < G.size) (hpos : pos < G.varLen v) :
    G.heavyJumpCount v pos <= G.size := by
  obtain ⟨hj1, hjpow⟩ := blrssw15_heavyJumpCount_pow_bound G hv hpos
  have hvpow := G.varLen_le_two_pow_idx hv
  have hle : 2 ^ (G.heavyJumpCount v pos - 1) <= 2 ^ v := Nat.le_trans hjpow hvpow
  have hidx : G.heavyJumpCount v pos - 1 <= v :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  omega

/-- Decidable compressed membership evaluator for an `IndicatorPair` at binary index `n`,
using `n < |P'|` vs `(n - |P'|) mod |P''|` (`[ChistikovM14-E3]`) and `SLP.heavyPathAccess`. -/
def ipQueryHeavyPath (ip : IndicatorPair) (n : Nat) : Bool :=
  let lenP := ip.pref.slp.varLen ip.pref.root
  let lenL := ip.loop.slp.varLen ip.loop.root
  if n < lenP then
    decide (ip.pref.slp.heavyPathAccess ip.pref.root n = some true)
  else
    decide (ip.loop.slp.heavyPathAccess ip.loop.root ((n - lenP) % lenL) = some true)

/-- Exact correctness of `ipQueryHeavyPath` for every `IndicatorPair` and `n : Nat`. -/
theorem ipQueryHeavyPath_eq_true_iff (ip : IndicatorPair) (n : Nat) :
    ipQueryHeavyPath ip n = true <-> ip.Accepts n := by
  unfold ipQueryHeavyPath IndicatorPair.Accepts IndicatorPair.charAt
  have hlenP : ip.pref.slp.varLen ip.pref.root = ip.pref.eval.length :=
    (ip.pref.slp.evalVar_length_eq_varLen ip.pref.root).symm
  have hlenL : ip.loop.slp.varLen ip.loop.root = ip.loop.eval.length :=
    (ip.loop.slp.evalVar_length_eq_varLen ip.loop.root).symm
  rw [hlenP, hlenL]
  by_cases hn : n < ip.pref.eval.length
  · simp only [hn, ↓reduceIte, decide_eq_true_eq, blrssw15_heavyPathAccess_correct]
    change ip.pref.eval[n]? = some true <-> ip.pref.eval[n]! = true
    rw [getElem?_eq_some_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩
  · simp only [hn, ↓reduceIte, decide_eq_true_eq, blrssw15_heavyPathAccess_correct]
    have hmod : (n - ip.pref.eval.length) % ip.loop.eval.length < ip.loop.eval.length :=
      Nat.mod_lt _ ip.loop.length_pos
    change ip.loop.eval[(n - ip.pref.eval.length) % ip.loop.eval.length]? = some true <->
      ip.loop.eval[(n - ip.pref.eval.length) % ip.loop.eval.length]! = true
    rw [getElem?_eq_some_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨hmod, h⟩⟩

/-- Jump-count bound for `ipQueryHeavyPath`: the active heavy-path query executes at most
`ip.size` light-edge jumps. -/
theorem ipQueryHeavyPath_jumps_le (ip : IndicatorPair) (n : Nat) :
    (n < ip.pref.slp.varLen ip.pref.root ->
      ip.pref.slp.heavyJumpCount ip.pref.root n <= ip.size) /\
    (ip.pref.slp.varLen ip.pref.root <= n ->
      ip.loop.slp.heavyJumpCount ip.loop.root
        ((n - ip.pref.slp.varLen ip.pref.root) % ip.loop.slp.varLen ip.loop.root) <= ip.size) := by
  have hsz : ip.size = ip.pref.size + ip.loop.size := rfl
  constructor
  · intro hn
    have hj := heavyJumpCount_le_size ip.pref.slp ip.pref.root_lt hn
    change ip.pref.slp.heavyJumpCount ip.pref.root n <= ip.pref.size + ip.loop.size
    have hp : ip.pref.slp.size = ip.pref.size := rfl
    omega
  · intro _
    have hposL : 1 <= ip.loop.slp.varLen ip.loop.root := ip.loop.slp.varLen_pos ip.loop.root_lt
    have hj := heavyJumpCount_le_size ip.loop.slp ip.loop.root_lt
      (Nat.mod_lt (n - ip.pref.slp.varLen ip.pref.root) hposL)
    change ip.loop.slp.heavyJumpCount ip.loop.root _ <= ip.pref.size + ip.loop.size
    have hl : ip.loop.slp.size = ip.loop.size := rfl
    omega

/-- **Theorem 2 (Upper Bound: `UDPDA-Compressed-Membership` to `SLP-Query`, Section 5.1):**
Every deterministic unary PDA `A` compiles into an `IndicatorPair` `ip` of linear size
`<= 384 * pdaSize A + 220` whose heavy-path SLP query `ipQueryHeavyPath ip n` decides
`A.Accepts n` in at most `ip.size` heavy-path jumps. -/
theorem theorem2_udpda_to_slp_query {Q Gamma : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) :
    Exists (fun ip : IndicatorPair =>
      ip.size <= 384 * pdaSize A + 220 /\
      (forall n : Nat, A.Accepts n <-> ipQueryHeavyPath ip n = true) /\
      (forall n : Nat,
        (n < ip.pref.slp.varLen ip.pref.root ->
          ip.pref.slp.heavyJumpCount ip.pref.root n <= ip.size) /\
        (ip.pref.slp.varLen ip.pref.root <= n ->
          ip.loop.slp.heavyJumpCount ip.loop.root
            ((n - ip.pref.slp.varLen ip.pref.root) % ip.loop.slp.varLen ip.loop.root) <=
            ip.size))) := by
  obtain ⟨ip, hipsz, hipacc⟩ := theorem1_part1_udpda_to_ip A hdet
  exact ⟨ip, hipsz, fun n => (hipacc n).symm.trans (ipQueryHeavyPath_eq_true_iff ip n).symm,
    ipQueryHeavyPath_jumps_le ip⟩

/-- Fixed single-bit `false` loop `RootedSLP` of size `1`, used in `Theorem 2` and `Theorem 5`
lower-bound padding (`[ChistikovM14-E3]`). -/
def unitFalseRootedSLP : RootedSLP Bool where
  slp := ((SLP.empty Bool).pushTerm false).1
  root := 0
  root_lt := by decide

/-- `unitFalseRootedSLP` evaluates to `[false]` and has size `1`. -/
theorem unitFalseRootedSLP_spec :
    unitFalseRootedSLP.size = 1 /\ unitFalseRootedSLP.eval = [false] :=
  ⟨rfl, rfl⟩

/-- **Theorem 2 (Lower Bound: `SLP-Query` to `UDPDA-Compressed-Membership`, Section 5.1):**
Every `RootedSLP Bool` `P` reduces in linear size (`<= 54 * P.size + 63`) to a deterministic
unary PDA `A` accepting `a^n` iff `SLPQuery P n` (equivalently `P.slp.heavyPathAccess P.root n =
some true`). -/
theorem theorem2_slp_query_to_udpda (P : RootedSLP Bool) :
    Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) =>
        IsUDPDA A /\ pdaSize A <= 54 * P.size + 63 /\
        forall n : Nat, A.Accepts n <-> SLPQuery P n)))) := by
  let ip : IndicatorPair := { pref := P, loop := unitFalseRootedSLP }
  obtain ⟨Q, hF, hD, A, hdet, hsz, hacc⟩ := lemma2_ip_to_udpda ip
  have hsz_ip : ip.size = P.size + 1 := rfl
  refine ⟨Q, hF, hD, A, hdet, by omega, fun n => ?_⟩
  rw [hacc n]
  change ip.charAt n = true <-> n < P.eval.length /\ P.eval[n]! = true
  unfold IndicatorPair.charAt
  change (if n < P.eval.length then P.eval[n]!
      else unitFalseRootedSLP.eval[(n - P.eval.length) % unitFalseRootedSLP.eval.length]!) =
      true <-> n < P.eval.length /\ P.eval[n]! = true
  by_cases hn : n < P.eval.length
  · simp [hn]
  · simp only [hn, ↓reduceIte, unitFalseRootedSLP_spec.2, List.length_singleton, Nat.mod_one]
    have hfalse : ([false] : List Bool)[0]! = false := rfl
    rw [hfalse]
    exact ⟨fun h => (by cases h), fun h => False.elim h.1⟩

/-- **Theorem 2 (`UDPDA-Compressed-Membership` <-> `SLP-Query`, Section 5.1):** Combines the
heavy-path upper bound and the linear-size lower-bound reduction. -/
theorem theorem2_compressed_membership :
    (forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
        (A : UnaryPDA Q Gamma), IsUDPDA A ->
      Exists (fun ip : IndicatorPair =>
        ip.size <= 384 * pdaSize A + 220 /\
        forall n : Nat, A.Accepts n <-> ipQueryHeavyPath ip n = true)) /\
    (forall P : RootedSLP Bool,
      Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
        Exists (fun A : UnaryPDA Q (Option Bool) =>
          IsUDPDA A /\ pdaSize A <= 54 * P.size + 63 /\
          forall n : Nat, A.Accepts n <-> P.slp.heavyPathAccess P.root n = some true))))) := by
  refine ⟨fun Q Gamma _ _ _ _ A hdet => ?_, fun P => ?_⟩
  · obtain ⟨ip, hsz, heq, _⟩ := theorem2_udpda_to_slp_query A hdet
    exact ⟨ip, hsz, heq⟩
  · obtain ⟨Q, hF, hD, A, hdet, hsz, heq⟩ := theorem2_slp_query_to_udpda P
    exact ⟨Q, hF, hD, A, hdet, hsz, fun n => (heq n).trans (slpQuery_iff_heavyPathAccess P n)⟩

/-! ## Section 3: Theorem 3 (`UDPDA-Equivalence` via `Nat.gcd` and 3 `SLP` Equations) -/

/-- Shifts variable indices in an `SLPRule` by `off`. -/
private def slpRuleShift {α : Type} (off : Nat) : SLPRule α -> SLPRule α
  | .term a => .term a
  | .concat l r => .concat (off + l) (off + r)

private theorem slpRuleShift_validBelow {α : Type} (off : Nat) {r : SLPRule α} {i : Nat}
    (h : r.ValidBelow i) : (slpRuleShift off r).ValidBelow (off + i) := by
  cases r with
  | term _ => trivial
  | concat l r => exact ⟨Nat.add_lt_add_left h.1 off, Nat.add_lt_add_left h.2 off⟩

/-- Appends all rules of `G2` (shifted by `G1.size`) after `G1`, preserving both rule sets in a
single shared acyclic `SLP`. -/
def slpImport {α : Type} (G1 G2 : SLP α) : SLP α where
  rules := G1.rules ++ G2.rules.map (slpRuleShift G1.size)
  wf := by
    intro i r hi
    by_cases hlt : i < G1.rules.length
    · rw [List.getElem?_append_left hlt] at hi
      exact G1.wf hi
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt), List.getElem?_map] at hi
      cases hr0 : G2.rules[i - G1.rules.length]? with
      | none => rw [hr0] at hi; cases hi
      | some r0 =>
        rw [hr0] at hi
        injection hi with hreq
        subst hreq
        have hsub : G1.rules.length + (i - G1.rules.length) = i := by omega
        have hvb := slpRuleShift_validBelow G1.size (G2.wf hr0)
        change (slpRuleShift G1.rules.length r0).ValidBelow
          (G1.rules.length + (i - G1.rules.length)) at hvb
        rwa [hsub] at hvb

private theorem slpImport_extends {α : Type} (G1 G2 : SLP α) :
    G1.Extends (slpImport G1 G2) :=
  ⟨G2.rules.map (slpRuleShift G1.size), rfl⟩

/-- Size of `slpImport G1 G2` is `G1.size + G2.size`. -/
theorem slpImport_size {α : Type} (G1 G2 : SLP α) :
    (slpImport G1 G2).size = G1.size + G2.size := by
  simp [slpImport, SLP.size]

private theorem slpImport_evalVar_add {α : Type} (G1 G2 : SLP α) :
    forall (i : Nat), i < G2.size ->
      (slpImport G1 G2).evalVar (G1.size + i) = G2.evalVar i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hget : (slpImport G1 G2).rules[G1.size + i]? =
        Option.map (slpRuleShift G1.size) (G2.rules[i]?) := by
      simp only [slpImport, SLP.size]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), List.getElem?_map,
        Nat.add_sub_cancel_left]
    cases hr : G2.rules[i]? with
    | none => exact False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hi)
    | some rule =>
      rw [hr] at hget
      cases rule with
      | term a =>
        rw [(slpImport G1 G2).evalVar_term hget, G2.evalVar_term hr]
      | concat l r =>
        have hwf := G2.wf hr
        dsimp only [SLPRule.ValidBelow] at hwf
        rw [(slpImport G1 G2).evalVar_concat hget, G2.evalVar_concat hr,
          ih l hwf.1 (Nat.lt_trans hwf.1 hi), ih r hwf.2 (Nat.lt_trans hwf.2 hi)]

-- Unified structural-fuel helper for `take m` (`isTake = true`) and `drop m` (`isTake = false`).
private def slpSplitAux {α : Type} (isTake : Bool) (G0 : SLP α) :
    Nat -> SLP α -> Nat -> Nat -> Prod (SLP α) OptVar
  | 0, Gacc, _, _ => (Gacc, none)
  | fuel + 1, Gacc, v, m =>
    if m = 0 then
      if isTake then (Gacc, none)
      else if v < Gacc.size then (Gacc, some v) else (Gacc, none)
    else if G0.varLen v <= m then
      if isTake then (if v < Gacc.size then (Gacc, some v) else (Gacc, none))
      else (Gacc, none)
    else
      match G0.rules[v]? with
      | some (.concat l r) =>
        let lenL := G0.varLen l
        if isTake then
          if m <= lenL then
            slpSplitAux true G0 fuel Gacc l m
          else
            let resR := slpSplitAux true G0 fuel Gacc r (m - lenL)
            if hl : l < resR.1.size then
              match resR.2 with
              | none => (resR.1, some l)
              | some vr =>
                if hvr : vr < resR.1.size then
                  let p := resR.1.pushConcat l vr hl hvr
                  (p.1, some p.2)
                else (resR.1, some l)
            else (resR.1, none)
        else
          if m < lenL then
            let resL := slpSplitAux false G0 fuel Gacc l m
            if hr : r < resL.1.size then
              match resL.2 with
              | none => (resL.1, some r)
              | some vl =>
                if hvl : vl < resL.1.size then
                  let p := resL.1.pushConcat vl r hvl hr
                  (p.1, some p.2)
                else (resL.1, some r)
            else (resL.1, none)
          else
            slpSplitAux false G0 fuel Gacc r (m - lenL)
      | _ => (Gacc, none)

private theorem slpSplitAux_spec {α : Type} (isTake : Bool) (G0 : SLP α) :
    forall (fuel : Nat) (Gacc : SLP α) (v m : Nat),
      v < fuel -> v < G0.size -> G0.Extends Gacc ->
      let res := slpSplitAux isTake G0 fuel Gacc v m
      Gacc.Extends res.1 /\ res.1.size <= Gacc.size + fuel /\
      OptVar.Valid res.1 res.2 /\
      OptVar.eval res.1 res.2 =
        (if isTake then (G0.evalVar v).take m else (G0.evalVar v).drop m) := by
  intro fuel
  induction fuel with
  | zero => intro _ v _ hvf; omega
  | succ fuel ih =>
    intro Gacc v m hvf hv0 hext
    unfold slpSplitAux
    by_cases hm0 : m = 0
    · subst hm0
      cases isTake
      · have hv_acc : v < Gacc.size := Nat.lt_of_lt_of_le hv0 hext.size_le
        simp only [Bool.false_eq_true, ↓reduceIte, hv_acc]
        refine ⟨SLP.Extends.refl Gacc, Nat.le_add_right _ _, hv_acc, ?_⟩
        change Gacc.evalVar v = (G0.evalVar v).drop 0
        rw [hext.evalVar_eq hv0, List.drop_zero]
      · simp only [↓reduceIte]
        exact ⟨SLP.Extends.refl Gacc, Nat.le_add_right _ _, trivial, by simp [OptVar.eval]⟩
    · simp only [hm0, ↓reduceIte]
      by_cases hle : G0.varLen v <= m
      · have hv_acc : v < Gacc.size := Nat.lt_of_lt_of_le hv0 hext.size_le
        cases isTake
        · simp only [hle, Bool.false_eq_true, ↓reduceIte]
          refine ⟨SLP.Extends.refl Gacc, Nat.le_add_right _ _, trivial, ?_⟩
          change [] = (G0.evalVar v).drop m
          rw [List.drop_eq_nil_of_le (by rw [G0.evalVar_length_eq_varLen]; exact hle)]
        · simp only [hle, hv_acc, ↓reduceIte]
          refine ⟨SLP.Extends.refl Gacc, Nat.le_add_right _ _, hv_acc, ?_⟩
          change Gacc.evalVar v = (G0.evalVar v).take m
          rw [hext.evalVar_eq hv0,
            List.take_of_length_le (by rw [G0.evalVar_length_eq_varLen]; exact hle)]
      · simp only [hle, ↓reduceIte]
        cases hr : G0.rules[v]? with
        | none => exact False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hv0)
        | some rule =>
          cases rule with
          | term a =>
            have h1 : G0.varLen v = 1 := G0.varLen_term hr
            omega
          | concat l r =>
            have hwf := G0.wf hr
            dsimp only [SLPRule.ValidBelow] at hwf
            have hl_f : l < fuel := by omega
            have hr_f : r < fuel := by omega
            have hl0 : l < G0.size := Nat.lt_trans hwf.1 hv0
            have hr0 : r < G0.size := Nat.lt_trans hwf.2 hv0
            cases isTake
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hml : m < G0.varLen l
              · simp only [hml, ↓reduceIte]
                obtain ⟨hextL, hszL, hvalL, hevL⟩ := ih Gacc l m hl_f hl0 hext
                simp only [Bool.false_eq_true, ↓reduceIte] at hevL
                set resL := slpSplitAux false G0 fuel Gacc l m
                have hrR : r < resL.1.size := Nat.lt_of_lt_of_le hr0 (hext.trans hextL).size_le
                simp only [hrR, ↓reduceDIte]
                have hleL : m <= (G0.evalVar l).length := by
                  rw [G0.evalVar_length_eq_varLen]; exact Nat.le_of_lt hml
                cases hres2 : resL.2 with
                | none =>
                  have hevL0 : [] = (G0.evalVar l).drop m := by
                    simpa [OptVar.eval, hres2] using hevL
                  refine ⟨hextL, by dsimp only; omega, hrR, ?_⟩
                  change resL.1.evalVar r = _
                  rw [(hext.trans hextL).evalVar_eq hr0, G0.evalVar_concat hr,
                    List.drop_append_of_le_length hleL, <- hevL0, List.nil_append]
                | some vl =>
                  have hvlL : vl < resL.1.size := by simpa [OptVar.Valid, hres2] using hvalL
                  simp only [hvlL, ↓reduceDIte]
                  have hps := resL.1.pushConcat_spec vl r hvlL hrR
                  have hpe := resL.1.pushConcat_eval vl r hvlL hrR
                  refine ⟨hextL.trans hps.1, by have := hps.2.1; omega, hps.2.2.2.1, ?_⟩
                  change (resL.1.pushConcat vl r hvlL hrR).1.evalVar _ = _
                  have hevL' : resL.1.evalVar vl = (G0.evalVar l).drop m := by
                    simpa [OptVar.eval, hres2] using hevL
                  rw [hpe.1, (hext.trans hextL).evalVar_eq hr0, hevL', G0.evalVar_concat hr,
                    List.drop_append_of_le_length hleL]
              · simp only [hml, ↓reduceIte]
                obtain ⟨hext', hsz', hval', hev'⟩ := ih Gacc r (m - G0.varLen l) hr_f hr0 hext
                simp only [Bool.false_eq_true, ↓reduceIte] at hev'
                have hleL : (G0.evalVar l).length <= m := by
                  rw [G0.evalVar_length_eq_varLen]; omega
                refine ⟨hext', by omega, hval', ?_⟩
                rw [hev', G0.evalVar_concat hr, List.drop_append,
                  List.drop_eq_nil_of_le hleL, List.nil_append, G0.evalVar_length_eq_varLen]
            · simp only [↓reduceIte]
              by_cases hml : m <= G0.varLen l
              · simp only [hml, ↓reduceIte]
                obtain ⟨hext', hsz', hval', hev'⟩ := ih Gacc l m hl_f hl0 hext
                simp only [↓reduceIte] at hev'
                refine ⟨hext', by omega, hval', ?_⟩
                rw [hev', G0.evalVar_concat hr,
                  List.take_append_of_le_length (by rw [G0.evalVar_length_eq_varLen]; exact hml)]
              · simp only [hml, ↓reduceIte]
                obtain ⟨hextR, hszR, hvalR, hevR⟩ := ih Gacc r (m - G0.varLen l) hr_f hr0 hext
                simp only [↓reduceIte] at hevR
                set resR := slpSplitAux true G0 fuel Gacc r (m - G0.varLen l)
                have hlR : l < resR.1.size := Nat.lt_of_lt_of_le hl0 (hext.trans hextR).size_le
                simp only [hlR, ↓reduceDIte]
                have hleL : (G0.evalVar l).length <= m := by
                  rw [G0.evalVar_length_eq_varLen]; omega
                cases hres2 : resR.2 with
                | none =>
                  have hevR0 : [] = (G0.evalVar r).take (m - G0.varLen l) := by
                    simpa [OptVar.eval, hres2] using hevR
                  refine ⟨hextR, by dsimp only; omega, hlR, ?_⟩
                  change resR.1.evalVar l = _
                  rw [(hext.trans hextR).evalVar_eq hl0, G0.evalVar_concat hr, List.take_append,
                    List.take_of_length_le hleL, G0.evalVar_length_eq_varLen,
                    <- hevR0, List.append_nil]
                | some vr =>
                  have hvrR : vr < resR.1.size := by simpa [OptVar.Valid, hres2] using hvalR
                  simp only [hvrR, ↓reduceDIte]
                  have hps := resR.1.pushConcat_spec l vr hlR hvrR
                  have hpe := resR.1.pushConcat_eval l vr hlR hvrR
                  refine ⟨hextR.trans hps.1, by have := hps.2.1; omega, hps.2.2.2.1, ?_⟩
                  change (resR.1.pushConcat l vr hlR hvrR).1.evalVar _ = _
                  have hevR' : resR.1.evalVar vr = (G0.evalVar r).take (m - G0.varLen l) := by
                    simpa [OptVar.eval, hres2] using hevR
                  rw [hpe.1, (hext.trans hextR).evalVar_eq hl0, hevR', G0.evalVar_concat hr,
                    List.take_append, List.take_of_length_le hleL, G0.evalVar_length_eq_varLen]

/-- Compiles a prefix `[0 .. m)` of an `OptVar` inside `G`, adding at most `G.size` rules. -/
def optPrefix {α : Type} (G : SLP α) (x : OptVar) (m : Nat) : Prod (SLP α) OptVar :=
  match x with
  | none => (G, none)
  | some v => slpSplitAux true G (v + 1) G v m

/-- Specification of `optPrefix`. -/
theorem optPrefix_spec {α : Type} (G : SLP α) (x : OptVar) (m : Nat) (hx : OptVar.Valid G x) :
    let res := optPrefix G x m
    G.Extends res.1 /\ res.1.size <= G.size + G.size /\
    OptVar.Valid res.1 res.2 /\ OptVar.eval res.1 res.2 = (OptVar.eval G x).take m := by
  cases x with
  | none =>
    exact ⟨SLP.Extends.refl G, Nat.le_add_right _ _, trivial, by simp [optPrefix, OptVar.eval]⟩
  | some v =>
    have hv : v < G.size := hx
    have hs := slpSplitAux_spec true G (v + 1) G v m (Nat.lt_succ_self v) hv (SLP.Extends.refl G)
    dsimp only [optPrefix]
    exact ⟨hs.1, by have := hs.2.1; omega, hs.2.2.1, hs.2.2.2⟩

/-- Compiles a suffix `drop m` of an `OptVar` inside `G`, adding at most `G.size` rules. -/
def optSuffix {α : Type} (G : SLP α) (x : OptVar) (m : Nat) : Prod (SLP α) OptVar :=
  match x with
  | none => (G, none)
  | some v => slpSplitAux false G (v + 1) G v m

/-- Specification of `optSuffix`. -/
theorem optSuffix_spec {α : Type} (G : SLP α) (x : OptVar) (m : Nat) (hx : OptVar.Valid G x) :
    let res := optSuffix G x m
    G.Extends res.1 /\ res.1.size <= G.size + G.size /\
    OptVar.Valid res.1 res.2 /\ OptVar.eval res.1 res.2 = (OptVar.eval G x).drop m := by
  cases x with
  | none =>
    exact ⟨SLP.Extends.refl G, Nat.le_add_right _ _, trivial, by simp [optSuffix, OptVar.eval]⟩
  | some v =>
    have hv : v < G.size := hx
    have hs := slpSplitAux_spec false G (v + 1) G v m (Nat.lt_succ_self v) hv (SLP.Extends.refl G)
    dsimp only [optSuffix]
    exact ⟨hs.1, by have := hs.2.1; omega, hs.2.2.1, hs.2.2.2⟩

/-- Compiles the cyclic shift `drop s ++ take s` of an `OptVar` inside `G`. -/
def optCycShift {α : Type} (G : SLP α) (x : OptVar) (s : Nat) :
    Prod (SLP α) OptVar :=
  let suf := optSuffix G x s
  let pref := optPrefix G x s
  let G1 := slpImport suf.1 pref.1
  let vSuf : OptVar := suf.2
  let vPref : OptVar := pref.2.map (fun j => suf.1.size + j)
  if h1 : OptVar.Valid G1 vSuf then
    if h2 : OptVar.Valid G1 vPref then
      optConcat G1 vSuf vPref h1 h2
    else (G1, vSuf)
  else (G1, none)

private theorem slpImport_optVar_eval {α : Type} (G1 G2 : SLP α) {v : OptVar}
    (hv : OptVar.Valid G2 v) :
    OptVar.Valid (slpImport G1 G2) (v.map (fun j => G1.size + j)) /\
    OptVar.eval (slpImport G1 G2) (v.map (fun j => G1.size + j)) = OptVar.eval G2 v := by
  cases v with
  | none => exact ⟨trivial, rfl⟩
  | some j =>
    have hj : j < G2.size := hv
    exact ⟨by simp only [OptVar.Valid, Option.map_some, slpImport_size]; omega,
      slpImport_evalVar_add G1 G2 j hj⟩

/-- Specification of `optCycShift` on a `RootedSLP`: size is at most `4 * P.size + 1` and output
equals `P.eval.drop s ++ P.eval.take s`. -/
theorem optCycShift_spec {α : Type} (P : RootedSLP α) (s : Nat) :
    let res := optCycShift P.slp (some P.root) s
    res.1.size <= 4 * P.size + 1 /\
    OptVar.Valid res.1 res.2 /\
    OptVar.eval res.1 res.2 = P.eval.drop s ++ P.eval.take s := by
  have hsuf := optSuffix_spec P.slp (some P.root) s P.root_lt
  have hpref := optPrefix_spec P.slp (some P.root) s P.root_lt
  dsimp only [optCycShift]
  set suf := optSuffix P.slp (some P.root) s
  set pref := optPrefix P.slp (some P.root) s
  set G1 := slpImport suf.1 pref.1
  have hv1 : OptVar.Valid G1 suf.2 := hsuf.2.2.1.extends (slpImport_extends suf.1 pref.1)
  have hmv := slpImport_optVar_eval suf.1 pref.1 hpref.2.2.1
  by_cases h1 : OptVar.Valid G1 suf.2
  · by_cases h2 : OptVar.Valid G1 (pref.2.map (fun j => suf.1.size + j))
    · simp only [h1, h2, ↓reduceDIte]
      have hc := optConcat_spec G1 suf.2 (pref.2.map (fun j => suf.1.size + j)) h1 h2
      have hP : P.slp.size = P.size := rfl
      have hsz_suf : suf.1.size <= 2 * P.size := by have := hsuf.2.1; omega
      have hsz_pref : pref.1.size <= 2 * P.size := by have := hpref.2.1; omega
      have hsz_g1 : G1.size = suf.1.size + pref.1.size := slpImport_size suf.1 pref.1
      have hsz_c := hc.2.1
      refine ⟨by omega, hc.2.2.1, ?_⟩
      rw [hc.2.2.2, OptVar.Extends.eval_eq (slpImport_extends suf.1 pref.1) hsuf.2.2.1,
        hmv.2, hsuf.2.2.2, hpref.2.2.2]
      rfl
    · exact False.elim (h2 hmv.1)
  · exact False.elim (h1 hv1)

private def optConcatSafe {α : Type} (G : SLP α) (x y : OptVar) : Prod (SLP α) OptVar :=
  if hx : OptVar.Valid G x then
    if hy : OptVar.Valid G y then optConcat G x y hx hy else (G, none)
  else (G, none)

private theorem optConcatSafe_spec {α : Type} (G : SLP α) (x y : OptVar)
    (hx : OptVar.Valid G x) (hy : OptVar.Valid G y) :
    let res := optConcatSafe G x y
    G.Extends res.1 /\ res.1.size <= G.size + 1 /\ OptVar.Valid res.1 res.2 /\
    OptVar.eval res.1 res.2 = OptVar.eval G x ++ OptVar.eval G y := by
  dsimp only [optConcatSafe]; simp only [hx, hy, ↓reduceDIte]
  exact optConcat_spec G x y hx hy

-- Binary-exponentiation repetition helper over `SLP α`.
private def optRepeatFuel {α : Type} (G : SLP α) (x : OptVar) :
    Nat -> Nat -> Prod (SLP α) OptVar
  | 0, _ => (G, none)
  | fuel + 1, k =>
    if k = 0 then (G, none)
    else if k = 1 then (G, x)
    else
      let half := optRepeatFuel G x fuel (k / 2)
      let sq := optConcatSafe half.1 half.2 half.2
      if k % 2 = 0 then sq else optConcatSafe sq.1 sq.2 x

private theorem optRepeatFuel_spec {α : Type} (G : SLP α) (x : OptVar) (hx : OptVar.Valid G x) :
    forall (fuel k : Nat), k < 2 ^ fuel ->
      let res := optRepeatFuel G x fuel k
      G.Extends res.1 /\ res.1.size <= G.size + 2 * fuel /\
      OptVar.Valid res.1 res.2 /\
      OptVar.eval res.1 res.2 = ChistikovM14DPNormalizationCore.repeatList (OptVar.eval G x) k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp only [Nat.pow_zero] at hk; omega
    subst hk0
    exact ⟨SLP.Extends.refl G, Nat.le_add_right _ _, trivial, rfl⟩
  | succ fuel ih =>
    intro k hk; unfold optRepeatFuel; dsimp only
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨SLP.Extends.refl G, Nat.le_add_right _ _, trivial, rfl⟩
    · simp only [hk0, ↓reduceIte]
      by_cases hk1 : k = 1
      · subst hk1; simp only [↓reduceIte]
        refine ⟨SLP.Extends.refl G, by omega, hx, ?_⟩
        simp [ChistikovM14DPNormalizationCore.repeatList]
      · simp only [hk1, ↓reduceIte]
        have hkdiv : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hk; omega
        have ihH := ih (k / 2) hkdiv
        dsimp only at ihH
        obtain ⟨hextH, hszH, hvalH, hevH⟩ := ihH
        have hsq := optConcatSafe_spec (optRepeatFuel G x fuel (k / 2)).1
          (optRepeatFuel G x fuel (k / 2)).2 (optRepeatFuel G x fuel (k / 2)).2 hvalH hvalH
        dsimp only at hsq
        have hevSq : OptVar.eval (optConcatSafe (optRepeatFuel G x fuel (k / 2)).1
            (optRepeatFuel G x fuel (k / 2)).2 (optRepeatFuel G x fuel (k / 2)).2).1
            (optConcatSafe (optRepeatFuel G x fuel (k / 2)).1
              (optRepeatFuel G x fuel (k / 2)).2 (optRepeatFuel G x fuel (k / 2)).2).2 =
            ChistikovM14DPNormalizationCore.repeatList (OptVar.eval G x) (k / 2 + k / 2) := by
          rw [hsq.2.2.2, hevH, ChistikovM14DPNormalizationCore.repeatList_add]
        by_cases hmod : k % 2 = 0
        · simp only [hmod, ↓reduceIte]
          have hkeq : k / 2 + k / 2 = k := by omega
          exact ⟨hextH.trans hsq.1, Nat.le_trans hsq.2.1 (by omega), hsq.2.2.1, by rw [hevSq, hkeq]⟩
        · simp only [hmod, ↓reduceIte]
          have hkeq : k / 2 + k / 2 + 1 = k := by omega
          have hxsq := hx.extends (hextH.trans hsq.1)
          have hres := optConcatSafe_spec _ _ x hsq.2.2.1 hxsq
          dsimp only at hres
          have hbd : (optConcatSafe (optRepeatFuel G x fuel (k / 2)).1
              (optRepeatFuel G x fuel (k / 2)).2 (optRepeatFuel G x fuel (k / 2)).2).1.size + 1 <=
              G.size + 2 * (fuel + 1) := by have := hsq.2.1; omega
          refine ⟨hextH.trans (hsq.1.trans hres.1), Nat.le_trans hres.2.1 hbd, hres.2.2.1, ?_⟩
          rw [hres.2.2.2, hevSq, OptVar.Extends.eval_eq (hextH.trans hsq.1) hx]
          conv_rhs => rw [<- hkeq, ChistikovM14DPNormalizationCore.repeatList]

/-- Repeats an `OptVar` `k` times inside `G` via binary exponentiation, adding at most
`2 * (Nat.log 2 k + 1)` rules. -/
def optRepeat {α : Type} (G : SLP α) (x : OptVar) (k : Nat) : Prod (SLP α) OptVar :=
  optRepeatFuel G x (Nat.log 2 k + 1) k

/-- Specification of `optRepeat`. -/
theorem optRepeat_spec {α : Type} (G : SLP α) (x : OptVar) (k : Nat) (hx : OptVar.Valid G x) :
    let res := optRepeat G x k
    G.Extends res.1 /\ res.1.size <= G.size + 2 * (Nat.log 2 k + 1) /\
    OptVar.Valid res.1 res.2 /\
    OptVar.eval res.1 res.2 = ChistikovM14DPNormalizationCore.repeatList (OptVar.eval G x) k := by
  have hlt : k < 2 ^ (Nat.log 2 k + 1) := by
    by_cases hk0 : k = 0
    · subst hk0; decide
    · exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  exact optRepeatFuel_spec G x hx (Nat.log 2 k + 1) k hlt

private def rootedOfNonEmptyOpt {α : Type} (G : SLP α) (v : OptVar)
    (hv : OptVar.Valid G v) (hne : OptVar.eval G v ≠ []) :
    Subtype (fun P : RootedSLP α => P.size = G.size /\ P.eval = OptVar.eval G v) :=
  match v, hv, hne with
  | none, _, hne => False.elim (hne rfl)
  | some r, hv, _ => ⟨{ slp := G, root := r, root_lt := hv }, rfl, rfl⟩

-- Pure `Nat` proof that any two periods `a >= 1` and `b >= 1` imply period `Nat.gcd a b`.
private theorem period_gcd_aux (f : Nat -> Bool) :
    forall (s a b : Nat), a + b <= s -> 1 <= a -> 1 <= b ->
      (forall k, f (k + a) = f k) -> (forall k, f (k + b) = f k) ->
      forall k, f (k + Nat.gcd a b) = f k := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hs ha hb hpa hpb k
    by_cases hab : a = b
    · subst hab; rw [Nat.gcd_self]; exact hpa k
    · rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have hstep : forall m, f (m + (b - a)) = f m := fun m => by
          have h1 : f ((m + (b - a)) + a) = f (m + (b - a)) := hpa (m + (b - a))
          have h2 : (m + (b - a)) + a = m + b := by omega
          rw [h2, hpb m] at h1
          exact h1.symm
        have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := by
          have hb_eq : b = (b - a) + a := by omega
          conv_lhs => rw [hb_eq]
          rw [Nat.gcd_add_self_right]
        rw [hgcd]
        exact ih (a + (b - a)) (by omega) a (b - a) (le_refl _) ha (by omega) hpa hstep k
      · have hstep : forall m, f (m + (a - b)) = f m := fun m => by
          have h1 : f ((m + (a - b)) + b) = f (m + (a - b)) := hpb (m + (a - b))
          have h2 : (m + (a - b)) + b = m + a := by omega
          rw [h2, hpa m] at h1
          exact h1.symm
        have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := by
          have ha_eq : a = (a - b) + b := by omega
          conv_lhs => rw [ha_eq]
          rw [Nat.gcd_add_self_left]
        rw [hgcd]
        exact ih ((a - b) + b) (by omega) (a - b) b (le_refl _) (by omega) hb hstep hpb k

/-- Pure `Nat` periodicity gcd lemma (`0`-`Int`): if `f : Nat -> Bool` has periods
`a >= 1` and `b >= 1`, then `f` has period `Nat.gcd a b`. -/
theorem period_gcd (f : Nat -> Bool) {a b : Nat} (ha : 1 <= a) (hb : 1 <= b)
    (hpa : forall k, f (k + a) = f k) (hpb : forall k, f (k + b) = f k) :
    forall k, f (k + Nat.gcd a b) = f k :=
  period_gcd_aux f (a + b) a b (le_refl _) ha hb hpa hpb

private theorem period_mod_eq (f : Nat -> Bool) {t : Nat} (_ht : 1 <= t)
    (hp : forall k, f (k + t) = f k) : forall k : Nat, f k = f (k % t) := by
  intro k
  have hmul : forall q j : Nat, f (q * t + j) = f j := by
    intro q j
    induction q with
    | zero => simp
    | succ q' ih =>
      rw [Nat.succ_mul, Nat.add_right_comm, hp (q' * t + j), ih]
  have hdiv : (k / t) * t + k % t = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k t
  conv_lhs => rw [<- hdiv]
  exact hmul (k / t) (k % t)

private theorem repeatList_getElem! {α : Type} [Inhabited α] (xs : List α) (hxs : 1 <= xs.length) :
    forall (m j : Nat), j < m * xs.length ->
      (ChistikovM14DPNormalizationCore.repeatList xs m)[j]! = xs[j % xs.length]! := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [ChistikovM14DPNormalizationCore.repeatList]
    have hlen : (ChistikovM14DPNormalizationCore.repeatList xs k).length = k * xs.length :=
      ChistikovM14DPNormalizationCore.length_repeatList xs k
    by_cases hjk : j < k * xs.length
    · rw [getElem!_pos_local _ j (by rw [List.length_append, hlen]; omega),
        List.getElem_append_left (by rw [hlen]; exact hjk),
        <- getElem!_pos_local _ j (by rw [hlen]; exact hjk)]
      exact ih j hjk
    · have hge : k * xs.length <= j := Nat.le_of_not_lt hjk
      have hsub : j - k * xs.length < xs.length := by rw [Nat.succ_mul] at hj; omega
      have hsub1 : j - (ChistikovM14DPNormalizationCore.repeatList xs k).length < xs.length := by omega
      rw [getElem!_pos_local _ j (by rw [List.length_append, hlen]; omega),
        List.getElem_append_right (by rw [hlen]; exact hge), <- getElem!_pos_local xs _ hsub1, hlen]
      have hmod : (j - k * xs.length) % xs.length = j % xs.length := by
        have h1 : j = (j - k * xs.length) + k * xs.length := by omega
        conv_rhs => rw [h1, Nat.add_mul_mod_self_right]
      rw [Nat.mod_eq_of_lt hsub] at hmod
      rw [hmod]

private theorem cycShift_getElem! {α : Type} [Inhabited α] (xs : List α) {s j : Nat}
    (hs : s < xs.length) (hj : j < xs.length) :
    (xs.drop s ++ xs.take s)[j]! = xs[(s + j) % xs.length]! := by
  have hlenD : (xs.drop s).length = xs.length - s := List.length_drop
  have hlenT : (xs.take s).length = s := List.length_take_of_le (Nat.le_of_lt hs)
  have hlen : (xs.drop s ++ xs.take s).length = xs.length := by rw [List.length_append, hlenD, hlenT]; omega
  rw [getElem!_pos_local _ j (hlen.symm ▸ hj)]
  by_cases hjd : j < xs.length - s
  · rw [List.getElem_append_left (hlenD.symm ▸ hjd), List.getElem_drop,
      <- getElem!_pos_local xs (s + j) (by omega), Nat.mod_eq_of_lt (by omega)]
  · have hge : xs.length - s <= j := Nat.le_of_not_lt hjd
    have hj' : j - (xs.drop s).length < xs.length := by omega
    rw [List.getElem_append_right (hlenD.symm ▸ hge), List.getElem_take,
      <- getElem!_pos_local xs _ hj', hlenD]
    have hmod : (s + j) % xs.length = j - (xs.length - s) := by
      have h1 : s + j = 1 * xs.length + (j - (xs.length - s)) := by omega
      rw [h1, Nat.mul_comm 1 xs.length, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]

private theorem list_eq_of_getElem! {α : Type} [Inhabited α] (xs ys : List α)
    (hlen : xs.length = ys.length)
    (hget : forall i, i < xs.length -> xs[i]! = ys[i]!) : xs = ys := by
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have h := hget i hi1
  rwa [getElem!_pos_local xs i hi1, getElem!_pos_local ys i hi2] at h

/-- Triple of `RootedSLP Bool` equations characterizing equivalence of two `IndicatorPair`s
(`Theorem 3`). -/
structure SLPEqTriple where
  -- Left-hand side of equation 1 (aligned prefix).
  eq1L : RootedSLP Bool
  -- Right-hand side of equation 1.
  eq1R : RootedSLP Bool
  -- Left-hand side of equation 2 (first period vs power of gcd block).
  eq2L : RootedSLP Bool
  -- Right-hand side of equation 2.
  eq2R : RootedSLP Bool
  -- Left-hand side of equation 3 (cyclically shifted second period vs power of gcd block).
  eq3L : RootedSLP Bool
  -- Right-hand side of equation 3.
  eq3R : RootedSLP Bool

/-- Propositional conjunction of the 3 `RootedSLP` word equalities. -/
def SLPEqTriple.Holds (T : SLPEqTriple) : Prop :=
  T.eq1L.eval = T.eq1R.eval /\ T.eq2L.eval = T.eq2R.eval /\ T.eq3L.eval = T.eq3R.eval

/-- Total SLP rule count across all 6 components of an `SLPEqTriple`. -/
def SLPEqTriple.totalSize (T : SLPEqTriple) : Nat :=
  T.eq1L.size + T.eq1R.size + T.eq2L.size + T.eq2R.size + T.eq3L.size + T.eq3R.size

private theorem log2_add_one_le_of_le_two_pow {k r : Nat} (hk : k <= 2 ^ r) :
    Nat.log 2 k + 1 <= r + 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hpow : 2 ^ Nat.log 2 k <= k := Nat.pow_log_le_self 2 hk0
    have hle : 2 ^ Nat.log 2 k <= 2 ^ r := Nat.le_trans hpow hk
    have hl : Nat.log 2 k <= r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    omega

private def buildAlignedPrefixSLP (P2 L2 : RootedSLP Bool) (d : Nat) :
    Subtype (fun R : RootedSLP Bool =>
      R.size <= 2 * (P2.size + L2.size) + 2 * (Nat.log 2 (d / L2.eval.length) + 1) + 2 /\
      R.eval = P2.eval ++
        ChistikovM14DPNormalizationCore.repeatList L2.eval (d / L2.eval.length) ++
        L2.eval.take (d % L2.eval.length)) :=
  let G0 := slpImport P2.slp L2.slp
  have hG0sz : G0.size = P2.size + L2.size := slpImport_size P2.slp L2.slp
  have hP2_v : OptVar.Valid G0 (some P2.root) := by
    simp only [OptVar.Valid, hG0sz]
    have hp : P2.root < P2.size := P2.root_lt
    omega
  let rL2 : OptVar := some (P2.size + L2.root)
  have hL2_v : OptVar.Valid G0 rL2 := by
    simp only [OptVar.Valid, rL2, hG0sz]
    have hl : L2.root < L2.size := L2.root_lt
    omega
  let q := d / L2.eval.length
  let s := d % L2.eval.length
  let suf := optPrefix G0 rL2 s
  have hsuf := optPrefix_spec G0 rL2 s hL2_v
  have hL2_v1 : OptVar.Valid suf.1 rL2 := hL2_v.extends hsuf.1
  let rep := optRepeat suf.1 rL2 q
  have hrep := optRepeat_spec suf.1 rL2 q hL2_v1
  have hsuf_v2 : OptVar.Valid rep.1 suf.2 := hsuf.2.2.1.extends hrep.1
  let tail := optConcat rep.1 rep.2 suf.2 hrep.2.2.1 hsuf_v2
  have htail := optConcat_spec rep.1 rep.2 suf.2 hrep.2.2.1 hsuf_v2
  have hP2_v3 : OptVar.Valid tail.1 (some P2.root) :=
    hP2_v.extends (hsuf.1.trans (hrep.1.trans htail.1))
  let fin := optConcat tail.1 (some P2.root) tail.2 hP2_v3 htail.2.2.1
  have hfin := optConcat_spec tail.1 (some P2.root) tail.2 hP2_v3 htail.2.2.1
  have hL2_ev0 : OptVar.eval G0 rL2 = L2.eval := slpImport_evalVar_add P2.slp L2.slp L2.root L2.root_lt
  have hP2_ev0 : OptVar.eval G0 (some P2.root) = P2.eval :=
    SLP.Extends.evalVar_eq (slpImport_extends P2.slp L2.slp) P2.root_lt
  have heval : OptVar.eval fin.1 fin.2 = P2.eval ++
      ChistikovM14DPNormalizationCore.repeatList L2.eval q ++ L2.eval.take s := by
    rw [hfin.2.2.2, OptVar.Extends.eval_eq (hsuf.1.trans (hrep.1.trans htail.1)) hP2_v, hP2_ev0,
      htail.2.2.2, hrep.2.2.2, OptVar.Extends.eval_eq hrep.1 hsuf.2.2.1,
      OptVar.Extends.eval_eq hsuf.1 hL2_v, hsuf.2.2.2, hL2_ev0, List.append_assoc]
  have hne : OptVar.eval fin.1 fin.2 ≠ [] := by
    rw [heval]
    intro hnil
    have hlen : 1 <= P2.eval.length := P2.length_pos
    have hlen0 : (P2.eval ++ ChistikovM14DPNormalizationCore.repeatList L2.eval q ++
        L2.eval.take s).length = 0 := by rw [hnil]; rfl
    rw [List.length_append, List.length_append] at hlen0; omega
  let out := rootedOfNonEmptyOpt fin.1 fin.2 hfin.2.2.1 hne
  ⟨out.1,
    by
      have h1 := Nat.le_trans out.2.1.le (Nat.le_trans hfin.2.1 (Nat.add_le_add_right
        (Nat.le_trans htail.2.1 (Nat.add_le_add_right
          (Nat.le_trans hrep.2.1 (Nat.add_le_add_right hsuf.2.1 _)) _)) _))
      have h2 : G0.size + G0.size = 2 * (P2.size + L2.size) := by omega
      have h3 : (G0.size + G0.size + 2 * (Nat.log 2 q + 1) + 1) + 1 =
          2 * (P2.size + L2.size) + 2 * (Nat.log 2 q + 1) + 2 := by omega
      rw [h3] at h1; exact h1,
    out.2.2.trans heval⟩

private def buildRepeatBlockSLP (L : RootedSLP Bool) (t k : Nat) (ht : 1 <= t) (hk : 1 <= k)
    (htle : t <= L.eval.length) :
    Subtype (fun R : RootedSLP Bool =>
      R.size <= 2 * L.size + 2 * (Nat.log 2 k + 1) /\
      R.eval = ChistikovM14DPNormalizationCore.repeatList (L.eval.take t) k) :=
  let base := optPrefix L.slp (some L.root) t
  have hbase := optPrefix_spec L.slp (some L.root) t L.root_lt
  let rep := optRepeat base.1 base.2 k
  have hrep := optRepeat_spec base.1 base.2 k hbase.2.2.1
  have heval : OptVar.eval rep.1 rep.2 =
      ChistikovM14DPNormalizationCore.repeatList (L.eval.take t) k := by
    rw [hrep.2.2.2, hbase.2.2.2]; rfl
  have hne : OptVar.eval rep.1 rep.2 ≠ [] := by
    rw [heval]
    intro hnil
    have hlen : (ChistikovM14DPNormalizationCore.repeatList (L.eval.take t) k).length =
        k * (L.eval.take t).length := ChistikovM14DPNormalizationCore.length_repeatList _ _
    have hlt : (L.eval.take t).length = t := List.length_take_of_le htle
    have h0 : k * t = 0 := by rw [← hlt, ← hlen, hnil]; rfl
    have hpos : 0 < k * t := Nat.mul_pos hk ht
    omega
  let out := rootedOfNonEmptyOpt rep.1 rep.2 hrep.2.2.1 hne
  ⟨out.1,
    Nat.le_trans out.2.1.le
      (Nat.le_trans hrep.2.1 (Nat.add_le_add_right (by simpa [RootedSLP.size, Nat.two_mul] using hbase.2.1) _)),
    out.2.2.trans heval⟩

private def buildCycShiftSLP (L : RootedSLP Bool) (s : Nat) :
    Subtype (fun R : RootedSLP Bool =>
      R.size <= 4 * L.size + 1 /\ R.eval = L.eval.drop s ++ L.eval.take s) :=
  let cs := optCycShift L.slp (some L.root) s
  have hcs := optCycShift_spec L s
  have hne : OptVar.eval cs.1 cs.2 ≠ [] := by
    rw [hcs.2.2]
    intro hnil
    have hlen : (L.eval.drop s ++ L.eval.take s).length = L.eval.length := by
      rw [List.length_append, List.length_drop, List.length_take]; omega
    have hpos := L.length_pos
    have h0 : (L.eval.drop s ++ L.eval.take s).length = 0 := by rw [hnil]; rfl
    omega
  let out := rootedOfNonEmptyOpt cs.1 cs.2 hcs.2.1 hne
  ⟨out.1, by rw [out.2.1]; exact hcs.1, out.2.2.trans hcs.2.2⟩

private def ipEquivOrdered (ip1 ip2 : IndicatorPair) : SLPEqTriple :=
  let lenP1 := ip1.pref.eval.length
  let lenP2 := ip2.pref.eval.length
  let lenL1 := ip1.loop.eval.length
  let lenL2 := ip2.loop.eval.length
  let d := lenP1 - lenP2
  let t := Nat.gcd lenL1 lenL2
  have ht : 1 <= t := Nat.gcd_pos_of_pos_left lenL2 ip1.loop.length_pos
  have htl1 : t <= lenL1 := Nat.le_of_dvd ip1.loop.length_pos (Nat.gcd_dvd_left lenL1 lenL2)
  have hdiv1 : 1 <= lenL1 / t := Nat.div_pos htl1 ht
  have htl2 : t <= lenL2 := Nat.le_of_dvd ip2.loop.length_pos (Nat.gcd_dvd_right lenL1 lenL2)
  have hdiv2 : 1 <= lenL2 / t := Nat.div_pos htl2 ht
  { eq1L := ip1.pref
    eq1R := (buildAlignedPrefixSLP ip2.pref ip2.loop d).1
    eq2L := ip1.loop
    eq2R := (buildRepeatBlockSLP ip1.loop t (lenL1 / t) ht hdiv1 htl1).1
    eq3L := (buildCycShiftSLP ip2.loop (d % lenL2)).1
    eq3R := (buildRepeatBlockSLP ip1.loop t (lenL2 / t) ht hdiv2 htl1).1 }

/-- Compiles any two `IndicatorPair`s `(ip1, ip2)` into an `SLPEqTriple` of linear total size
characterizing exact language equivalence `L(ip1) = L(ip2)` (`Theorem 3`). -/
def ipEquivSLPs (ip1 ip2 : IndicatorPair) : SLPEqTriple :=
  if ip2.pref.eval.length <= ip1.pref.eval.length then
    ipEquivOrdered ip1 ip2
  else
    ipEquivOrdered ip2 ip1

private theorem ipEquivOrdered_spec (ip1 ip2 : IndicatorPair)
    (hle : ip2.pref.eval.length <= ip1.pref.eval.length) :
    (ipEquivOrdered ip1 ip2).totalSize <= 10 * (ip1.size + ip2.size) + 3 /\
    ((forall n, ip1.Accepts n <-> ip2.Accepts n) <-> (ipEquivOrdered ip1 ip2).Holds) := by
  set lenP1 := ip1.pref.eval.length
  set lenP2 := ip2.pref.eval.length
  set lenL1 := ip1.loop.eval.length
  set lenL2 := ip2.loop.eval.length
  set d := lenP1 - lenP2
  set q := d / lenL2
  set s := d % lenL2
  set t := Nat.gcd lenL1 lenL2
  have hp1_pos : 1 <= lenP1 := ip1.pref.length_pos
  have hp2_pos : 1 <= lenP2 := ip2.pref.length_pos
  have hl1_pos : 1 <= lenL1 := ip1.loop.length_pos
  have hl2_pos : 1 <= lenL2 := ip2.loop.length_pos
  have ht : 1 <= t := Nat.gcd_pos_of_pos_left lenL2 hl1_pos
  have htl1 : t <= lenL1 := Nat.le_of_dvd hl1_pos (Nat.gcd_dvd_left lenL1 lenL2)
  have htl2 : t <= lenL2 := Nat.le_of_dvd hl2_pos (Nat.gcd_dvd_right lenL1 lenL2)
  have hdiv1 : 1 <= lenL1 / t := Nat.div_pos htl1 ht
  have hdiv2 : 1 <= lenL2 / t := Nat.div_pos htl2 ht
  have hs_lt : s < lenL2 := Nat.mod_lt d hl2_pos
  have hdiv_d : q * lenL2 + s = d := by rw [Nat.mul_comm]; exact Nat.div_add_mod d lenL2
  have hmul1 : (lenL1 / t) * t = lenL1 := Nat.div_mul_cancel (Nat.gcd_dvd_left lenL1 lenL2)
  have hmul2 : (lenL2 / t) * t = lenL2 := Nat.div_mul_cancel (Nat.gcd_dvd_right lenL1 lenL2)
  have hlenP1_pow : lenP1 <= 2 ^ ip1.pref.root := by
    change (ip1.pref.slp.evalVar ip1.pref.root).length <= 2 ^ ip1.pref.root
    rw [ip1.pref.slp.evalVar_length_eq_varLen]; exact ip1.pref.slp.varLen_le_two_pow_idx ip1.pref.root_lt
  have hlenL1_pow : lenL1 <= 2 ^ ip1.loop.root := by
    change (ip1.loop.slp.evalVar ip1.loop.root).length <= 2 ^ ip1.loop.root
    rw [ip1.loop.slp.evalVar_length_eq_varLen]; exact ip1.loop.slp.varLen_le_two_pow_idx ip1.loop.root_lt
  have hlenL2_pow : lenL2 <= 2 ^ ip2.loop.root := by
    change (ip2.loop.slp.evalVar ip2.loop.root).length <= 2 ^ ip2.loop.root
    rw [ip2.loop.slp.evalVar_length_eq_varLen]; exact ip2.loop.slp.varLen_le_two_pow_idx ip2.loop.root_lt
  have hlog_q : Nat.log 2 q + 1 <= ip1.pref.size := by
    have hq_le : q <= 2 ^ ip1.pref.root := Nat.le_trans (Nat.div_le_self d lenL2) (by omega)
    have h1 := log2_add_one_le_of_le_two_pow hq_le
    have hr : ip1.pref.root < ip1.pref.size := ip1.pref.root_lt; omega
  have hlog_l1 : Nat.log 2 (lenL1 / t) + 1 <= ip1.loop.size := by
    have h1 := log2_add_one_le_of_le_two_pow (Nat.le_trans (Nat.div_le_self lenL1 t) hlenL1_pow)
    have hr : ip1.loop.root < ip1.loop.size := ip1.loop.root_lt; omega
  have hlog_l2 : Nat.log 2 (lenL2 / t) + 1 <= ip2.loop.size := by
    have h1 := log2_add_one_le_of_le_two_pow (Nat.le_trans (Nat.div_le_self lenL2 t) hlenL2_pow)
    have hr : ip2.loop.root < ip2.loop.size := ip2.loop.root_lt; omega
  have hsz : (ipEquivOrdered ip1 ip2).totalSize <= 10 * (ip1.size + ip2.size) + 3 := by
    unfold SLPEqTriple.totalSize ipEquivOrdered; dsimp only
    have hb1 : (buildAlignedPrefixSLP ip2.pref ip2.loop d).1.size <=
        2 * (ip2.pref.size + ip2.loop.size) + 2 * (Nat.log 2 q + 1) + 2 :=
      (buildAlignedPrefixSLP ip2.pref ip2.loop d).2.1
    have hb2 : (buildRepeatBlockSLP ip1.loop t (lenL1 / t) ht hdiv1 htl1).1.size <=
        2 * ip1.loop.size + 2 * (Nat.log 2 (lenL1 / t) + 1) :=
      (buildRepeatBlockSLP ip1.loop t (lenL1 / t) ht hdiv1 htl1).2.1
    have hb3 : (buildCycShiftSLP ip2.loop (d % lenL2)).1.size <= 4 * ip2.loop.size + 1 :=
      (buildCycShiftSLP ip2.loop (d % lenL2)).2.1
    have hb4 : (buildRepeatBlockSLP ip1.loop t (lenL2 / t) ht hdiv2 htl1).1.size <=
        2 * ip1.loop.size + 2 * (Nat.log 2 (lenL2 / t) + 1) :=
      (buildRepeatBlockSLP ip1.loop t (lenL2 / t) ht hdiv2 htl1).2.1
    change ip1.pref.size + (buildAlignedPrefixSLP ip2.pref ip2.loop d).1.size +
        ip1.loop.size + (buildRepeatBlockSLP ip1.loop t (lenL1 / t) ht hdiv1 htl1).1.size +
        (buildCycShiftSLP ip2.loop (d % lenL2)).1.size +
        (buildRepeatBlockSLP ip1.loop t (lenL2 / t) ht hdiv2 htl1).1.size <=
      10 * ((ip1.pref.size + ip1.loop.size) + (ip2.pref.size + ip2.loop.size)) + 3
    omega
  refine ⟨hsz, ?_⟩
  have he1 : (ipEquivOrdered ip1 ip2).eq1R.eval =
      ip2.pref.eval ++ ChistikovM14DPNormalizationCore.repeatList ip2.loop.eval q ++
        ip2.loop.eval.take s :=
    (buildAlignedPrefixSLP ip2.pref ip2.loop d).2.2
  have he2 : (ipEquivOrdered ip1 ip2).eq2R.eval =
      ChistikovM14DPNormalizationCore.repeatList (ip1.loop.eval.take t) (lenL1 / t) :=
    (buildRepeatBlockSLP ip1.loop t (lenL1 / t) ht hdiv1 htl1).2.2
  have he3L : (ipEquivOrdered ip1 ip2).eq3L.eval =
      ip2.loop.eval.drop s ++ ip2.loop.eval.take s :=
    (buildCycShiftSLP ip2.loop s).2.2
  have he3R : (ipEquivOrdered ip1 ip2).eq3R.eval =
      ChistikovM14DPNormalizationCore.repeatList (ip1.loop.eval.take t) (lenL2 / t) :=
    (buildRepeatBlockSLP ip1.loop t (lenL2 / t) ht hdiv2 htl1).2.2
  have hlen_w1 : (ip2.pref.eval ++ ChistikovM14DPNormalizationCore.repeatList ip2.loop.eval q ++
      ip2.loop.eval.take s).length = lenP1 := by
    rw [List.length_append, List.length_append, ChistikovM14DPNormalizationCore.length_repeatList,
      List.length_take_of_le (Nat.le_of_lt hs_lt)]
    change lenP2 + q * lenL2 + s = lenP1
    omega
  have hw1_bit : forall i : Nat, i < lenP1 ->
      (ip2.pref.eval ++ ChistikovM14DPNormalizationCore.repeatList ip2.loop.eval q ++
        ip2.loop.eval.take s)[i]! = ip2.charAt i := by
    intro i hi
    unfold IndicatorPair.charAt
    change _ = if i < lenP2 then ip2.pref.eval[i]! else ip2.loop.eval[(i - lenP2) % lenL2]!
    by_cases hi2 : i < lenP2
    · simp only [hi2, ↓reduceIte]
      rw [List.append_assoc, getElem!_pos_local _ i (by rw [← List.append_assoc, hlen_w1]; exact hi),
        List.getElem_append_left hi2, <- getElem!_pos_local ip2.pref.eval i hi2]
    · simp only [hi2, ↓reduceIte]
      have hge2 : lenP2 <= i := Nat.le_of_not_lt hi2
      rw [List.append_assoc, getElem!_pos_local _ i (by rw [← List.append_assoc, hlen_w1]; exact hi),
        List.getElem_append_right hge2]
      have hrem_lt : i - lenP2 < q * lenL2 + s := by omega
      by_cases hq_lt : i - lenP2 < q * lenL2
      · have hlenR : (ChistikovM14DPNormalizationCore.repeatList ip2.loop.eval q).length = q * lenL2 :=
          ChistikovM14DPNormalizationCore.length_repeatList _ _
        rw [List.getElem_append_left (hlenR.symm ▸ hq_lt),
          <- getElem!_pos_local _ (i - lenP2) (hlenR.symm ▸ hq_lt),
          repeatList_getElem! ip2.loop.eval hl2_pos q (i - lenP2) hq_lt]
      · have hq_ge : q * lenL2 <= i - lenP2 := Nat.le_of_not_lt hq_lt
        have hlenR : (ChistikovM14DPNormalizationCore.repeatList ip2.loop.eval q).length = q * lenL2 :=
          ChistikovM14DPNormalizationCore.length_repeatList _ _
        have hsub_lt : i - lenP2 - q * lenL2 < s := by omega
        have hidx : i - ip2.pref.eval.length -
            (ChistikovM14DPNormalizationCore.repeatList ip2.loop.eval q).length < lenL2 := by
          change i - lenP2 - (ChistikovM14DPNormalizationCore.repeatList ip2.loop.eval q).length < lenL2
          omega
        rw [List.getElem_append_right (hlenR.symm ▸ hq_ge), List.getElem_take,
          <- getElem!_pos_local ip2.loop.eval _ hidx, hlenR]
        change ip2.loop.eval[i - lenP2 - q * lenL2]! = _
        have hmod : (i - lenP2) % lenL2 = i - lenP2 - q * lenL2 := by
          have h1 : i - lenP2 = (i - lenP2 - q * lenL2) + q * lenL2 := by omega
          conv_lhs => rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
  constructor
  · intro heq
    have hchar : forall n : Nat, ip1.charAt n = ip2.charAt n := fun n => by
      have hn := heq n
      change (ip1.charAt n = true <-> ip2.charAt n = true) at hn
      cases h1 : ip1.charAt n <;> cases h2 : ip2.charAt n <;> simp_all
    have hEq1 : (ipEquivOrdered ip1 ip2).eq1L.eval = (ipEquivOrdered ip1 ip2).eq1R.eval := by
      change ip1.pref.eval = _
      rw [he1]
      refine list_eq_of_getElem! _ _ hlen_w1.symm fun i hi => ?_
      rw [hw1_bit i hi, <- hchar i]
      unfold IndicatorPair.charAt
      simp [hi]
    let g : Nat -> Bool := fun k => ip1.charAt (lenP1 + k)
    have hpL1 : forall k, g (k + lenL1) = g k := fun k => by
      simp only [g, IndicatorPair.charAt]
      have h1 : Not (lenP1 + (k + lenL1) < ip1.pref.eval.length) := by omega
      have h2 : Not (lenP1 + k < ip1.pref.eval.length) := by omega
      simp only [h1, h2, ↓reduceIte]
      change ip1.loop.eval[(lenP1 + (k + lenL1) - lenP1) % lenL1]! =
        ip1.loop.eval[(lenP1 + k - lenP1) % lenL1]!
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_mod_right]
    have hpL2 : forall k, g (k + lenL2) = g k := fun k => by
      dsimp only [g]
      rw [hchar (lenP1 + (k + lenL2)), hchar (lenP1 + k)]
      simp only [IndicatorPair.charAt]
      have h1 : Not (lenP1 + (k + lenL2) < ip2.pref.eval.length) := by omega
      have h2 : Not (lenP1 + k < ip2.pref.eval.length) := by omega
      simp only [h1, h2, ↓reduceIte]
      change ip2.loop.eval[(lenP1 + (k + lenL2) - lenP2) % lenL2]! =
        ip2.loop.eval[(lenP1 + k - lenP2) % lenL2]!
      rw [show lenP1 + (k + lenL2) - lenP2 = (lenP1 + k - lenP2) + lenL2 from by omega,
        Nat.add_mod_right]
    have hpgcd : forall k, g (k + t) = g k := period_gcd g hl1_pos hl2_pos hpL1 hpL2
    have hgmod : forall k, g k = g (k % t) := period_mod_eq g ht hpgcd
    have hg_val : forall k, g k = ip1.loop.eval[k % lenL1]! := fun k => by
      simp only [g, IndicatorPair.charAt]
      have h1 : Not (lenP1 + k < ip1.pref.eval.length) := by omega
      simp only [h1, ↓reduceIte]
      change ip1.loop.eval[(lenP1 + k - lenP1) % lenL1]! = ip1.loop.eval[k % lenL1]!
      rw [Nat.add_sub_cancel_left]
    have hg_take : forall k, g k = (ip1.loop.eval.take t)[k % t]! := fun k => by
      rw [hgmod k, hg_val (k % t)]
      have hkt1 : k % t < lenL1 := Nat.lt_of_lt_of_le (Nat.mod_lt k ht) htl1
      have hkt : k % t < t := Nat.mod_lt k ht
      rw [Nat.mod_eq_of_lt hkt1, getElem!_pos_local ip1.loop.eval (k % t) hkt1,
        getElem!_pos_local (ip1.loop.eval.take t) (k % t)
          (by rw [List.length_take_of_le htl1]; exact hkt),
        List.getElem_take]
    have hlenT : (ip1.loop.eval.take t).length = t := List.length_take_of_le htl1
    have hEq2 : (ipEquivOrdered ip1 ip2).eq2L.eval = (ipEquivOrdered ip1 ip2).eq2R.eval := by
      change ip1.loop.eval = _
      rw [he2]
      refine list_eq_of_getElem! _ _
        (by rw [ChistikovM14DPNormalizationCore.length_repeatList, hlenT, hmul1]) fun i hi => ?_
      change i < lenL1 at hi
      rw [repeatList_getElem! (ip1.loop.eval.take t) (hlenT.symm ▸ ht) (lenL1 / t) i
          (by rw [hlenT, hmul1]; exact hi), hlenT, <- hg_take i, hg_val i, Nat.mod_eq_of_lt hi]
    have hEq3 : (ipEquivOrdered ip1 ip2).eq3L.eval = (ipEquivOrdered ip1 ip2).eq3R.eval := by
      rw [he3L, he3R]
      have hlen_cs : (ip2.loop.eval.drop s ++ ip2.loop.eval.take s).length = lenL2 := by
        rw [List.length_append, List.length_drop, List.length_take]; omega
      refine list_eq_of_getElem! _ _
        (by rw [hlen_cs, ChistikovM14DPNormalizationCore.length_repeatList, hlenT, hmul2]) fun i hi => ?_
      rw [hlen_cs] at hi
      rw [cycShift_getElem! ip2.loop.eval hs_lt hi,
        repeatList_getElem! (ip1.loop.eval.take t) (hlenT.symm ▸ ht) (lenL2 / t) i
          (by rw [hlenT, hmul2]; exact hi), hlenT, <- hg_take i]
      simp only [g]
      rw [hchar (lenP1 + i)]
      simp only [IndicatorPair.charAt]
      have hnot : Not (lenP1 + i < ip2.pref.eval.length) := by omega
      simp only [hnot, ↓reduceIte]
      have hmod_eq : (lenP1 + i - lenP2) % lenL2 = (s + i) % lenL2 := by
        have hsum : lenP1 + i - lenP2 = q * lenL2 + (s + i) := by omega
        rw [hsum, Nat.add_comm (q * lenL2) (s + i), Nat.add_mul_mod_self_right]
      change ip2.loop.eval[(s + i) % lenL2]! = ip2.loop.eval[(lenP1 + i - lenP2) % lenL2]!
      rw [hmod_eq]
    exact ⟨hEq1, hEq2, hEq3⟩
  · rintro ⟨hEq1, hEq2, hEq3⟩
    change ip1.pref.eval = _ at hEq1
    change ip1.loop.eval = _ at hEq2
    rw [he1] at hEq1
    rw [he2] at hEq2
    rw [he3L, he3R] at hEq3
    have hlenT : (ip1.loop.eval.take t).length = t := List.length_take_of_le htl1
    intro n
    change ip1.charAt n = true <-> ip2.charAt n = true
    suffices hbit : ip1.charAt n = ip2.charAt n by rw [hbit]
    by_cases hn : n < lenP1
    · have hn' : n < ip1.pref.eval.length := hn
      have h1 : ip1.charAt n = ip1.pref.eval[n]! := by
        change (if n < ip1.pref.eval.length then ip1.pref.eval[n]!
          else ip1.loop.eval[(n - ip1.pref.eval.length) % ip1.loop.eval.length]!) = _
        simp only [hn', ↓reduceIte]
      rw [h1, hEq1, hw1_bit n hn]
    · have hge : lenP1 <= n := Nat.le_of_not_lt hn
      set k := n - lenP1
      have h1 : ip1.charAt n = ip1.loop.eval[k % lenL1]! := by
        have hnot1 : Not (n < ip1.pref.eval.length) := hn
        change (if n < ip1.pref.eval.length then ip1.pref.eval[n]!
          else ip1.loop.eval[(n - ip1.pref.eval.length) % ip1.loop.eval.length]!) = _
        simp only [hnot1, ↓reduceIte]; rfl
      have h2 : ip2.charAt n = ip2.loop.eval[(d + k) % lenL2]! := by
        have hnot2 : Not (n < ip2.pref.eval.length) := by omega
        change (if n < ip2.pref.eval.length then ip2.pref.eval[n]!
          else ip2.loop.eval[(n - ip2.pref.eval.length) % ip2.loop.eval.length]!) =
          ip2.loop.eval[(d + k) % lenL2]!
        simp only [hnot2, ↓reduceIte]
        have hsub_eq : n - ip2.pref.eval.length = d + k := by omega
        rw [hsub_eq]
      have hb1 : ip1.loop.eval[k % lenL1]! = (ip1.loop.eval.take t)[k % t]! := by
        conv_lhs =>
          rw [hEq2, repeatList_getElem! (ip1.loop.eval.take t) (hlenT.symm ▸ ht) (lenL1 / t)
              (k % lenL1) (by rw [hlenT, hmul1]; exact Nat.mod_lt k hl1_pos),
            hlenT, Nat.mod_mod_of_dvd k (Nat.gcd_dvd_left lenL1 lenL2)]
      have hb2 : ip2.loop.eval[(d + k) % lenL2]! = (ip1.loop.eval.take t)[k % t]! := by
        have hdk : (d + k) % lenL2 = (s + (k % lenL2)) % lenL2 := by
          have hsum : d + k = q * lenL2 + (s + k) := by omega
          rw [hsum, Nat.add_comm (q * lenL2) (s + k), Nat.add_mul_mod_self_right,
            Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
        conv_lhs =>
          rw [hdk, <- cycShift_getElem! ip2.loop.eval hs_lt (Nat.mod_lt k hl2_pos), hEq3,
            repeatList_getElem! (ip1.loop.eval.take t) (hlenT.symm ▸ ht) (lenL2 / t)
              (k % lenL2) (by rw [hlenT, hmul2]; exact Nat.mod_lt k hl2_pos),
            hlenT, Nat.mod_mod_of_dvd k (Nat.gcd_dvd_right lenL1 lenL2)]
      rw [h1, h2, hb1, hb2]

/-- Correctness and linear size bound for `ipEquivSLPs`. -/
theorem ipEquivSLPs_spec (ip1 ip2 : IndicatorPair) :
    (ipEquivSLPs ip1 ip2).totalSize <= 10 * (ip1.size + ip2.size) + 3 /\
    ((forall n, ip1.Accepts n <-> ip2.Accepts n) <-> (ipEquivSLPs ip1 ip2).Holds) := by
  unfold ipEquivSLPs
  by_cases hle : ip2.pref.eval.length <= ip1.pref.eval.length
  · simp only [hle, ↓reduceIte]
    exact ipEquivOrdered_spec ip1 ip2 hle
  · simp only [hle, ↓reduceIte]
    have hsp := ipEquivOrdered_spec ip2 ip1 (by omega)
    refine ⟨by omega, ?_⟩
    rw [<- hsp.2]
    exact ⟨fun h n => (h n).symm, fun h n => (h n).symm⟩

/-- **Theorem 3 (`UDPDA-Equivalence` via `Nat.gcd` and 3 `SLP` Equations, Section 5.1):**
For any two deterministic unary PDAs `A1` and `A2`, there exists an `SLPEqTriple` of linear
total size `<= 3840 * (pdaSize A1 + pdaSize A2) + 4403` whose 3 `RootedSLP Bool` equalities hold
iff `A1.LangEq A2`. -/
theorem theorem3_udpda_equivalence {Q1 G1 Q2 G2 : Type}
    [Fintype Q1] [DecidableEq Q1] [Fintype G1] [DecidableEq G1]
    [Fintype Q2] [DecidableEq Q2] [Fintype G2] [DecidableEq G2]
    (A1 : UnaryPDA Q1 G1) (hdet1 : IsUDPDA A1)
    (A2 : UnaryPDA Q2 G2) (hdet2 : IsUDPDA A2) :
    Exists (fun T : SLPEqTriple =>
      T.totalSize <= 3840 * (pdaSize A1 + pdaSize A2) + 4403 /\
      (A1.LangEq A2 <-> T.Holds)) := by
  obtain ⟨ip1, hsz1, hacc1⟩ := theorem1_part1_udpda_to_ip A1 hdet1
  obtain ⟨ip2, hsz2, hacc2⟩ := theorem1_part1_udpda_to_ip A2 hdet2
  have hsp := ipEquivSLPs_spec ip1 ip2
  refine ⟨ipEquivSLPs ip1 ip2, by omega, ?_⟩
  rw [<- hsp.2]
  constructor
  · intro heq n; rw [hacc1 n, hacc2 n]; exact heq n
  · intro heq n; rw [<- hacc1 n, <- hacc2 n]; exact heq n

/-- Constant single-symbol `RootedSLP Bool` (`[b]`) of size `1`. -/
def unitBoolRootedSLP (b : Bool) : RootedSLP Bool where
  slp := ((SLP.empty Bool).pushTerm b).1
  root := 0
  root_lt := by rw [((SLP.empty Bool).pushTerm_spec b).2.1]; decide

/-- Constant-`b` `IndicatorPair` (`{a^n | b = true}`) of total size `2`. -/
def constIndicatorPair (b : Bool) : IndicatorPair where
  pref := unitBoolRootedSLP b
  loop := unitBoolRootedSLP b

/-- `constIndicatorPair b` accepts `n` iff `b = true`. -/
theorem constIndicatorPair_accepts_iff (b : Bool) (n : Nat) :
    (constIndicatorPair b).Accepts n <-> b = true := by
  unfold IndicatorPair.Accepts IndicatorPair.charAt constIndicatorPair unitBoolRootedSLP
  have hpe : (unitBoolRootedSLP b).eval = [b] := rfl
  change (if n < (unitBoolRootedSLP b).eval.length then (unitBoolRootedSLP b).eval[n]!
    else (unitBoolRootedSLP b).eval[(n - (unitBoolRootedSLP b).eval.length) %
      (unitBoolRootedSLP b).eval.length]!) = true <-> b = true
  rw [hpe, List.length_singleton]
  by_cases hn : n < 1
  · have hn0 : n = 0 := by omega
    subst hn0; simp only [Nat.zero_lt_one, ↓reduceIte]; rfl
  · simp only [hn, ↓reduceIte, Nat.mod_one]; rfl

/-- **Theorem 3 (Corollaries for `UDPDA-Emptiness` and `UDPDA-Universality`):** Both
`A.IsEmpty` and `A.IsUniversal` reduce in linear size via `ipEquivSLPs` to 3 `RootedSLP Bool`
equalities. -/
theorem theorem3_udpda_emptiness_and_universality {Q Gamma : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) :
    Exists (fun Te : SLPEqTriple =>
      Te.totalSize <= 3840 * pdaSize A + 2223 /\ (A.IsEmpty <-> Te.Holds)) /\
    Exists (fun Tu : SLPEqTriple =>
      Tu.totalSize <= 3840 * pdaSize A + 2223 /\ (A.IsUniversal <-> Tu.Holds)) := by
  obtain ⟨ip, hsz, hacc⟩ := theorem1_part1_udpda_to_ip A hdet
  have hce : (constIndicatorPair false).size = 2 := rfl
  have hcu : (constIndicatorPair true).size = 2 := rfl
  have hspe := ipEquivSLPs_spec ip (constIndicatorPair false)
  have hspu := ipEquivSLPs_spec ip (constIndicatorPair true)
  refine ⟨⟨ipEquivSLPs ip (constIndicatorPair false), by omega, ?_⟩,
    ⟨ipEquivSLPs ip (constIndicatorPair true), by omega, ?_⟩⟩
  · rw [<- hspe.2]
    constructor
    · intro hemp n
      rw [hacc n, constIndicatorPair_accepts_iff]
      exact ⟨fun ha => False.elim (hemp n ha), fun hf => by cases hf⟩
    · intro heq n ha
      have h0 := (heq n).mp ((hacc n).mpr ha)
      rw [constIndicatorPair_accepts_iff] at h0
      cases h0
  · rw [<- hspu.2]
    constructor
    · intro huniv n
      rw [hacc n, constIndicatorPair_accepts_iff]
      exact ⟨fun _ => rfl, fun _ => huniv n⟩
    · intro heq n
      exact (hacc n).mp ((heq n).mpr ((constIndicatorPair_accepts_iff true n).mpr rfl))

