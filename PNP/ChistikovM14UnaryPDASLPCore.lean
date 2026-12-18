/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
import PNP.RS59FiniteAutomataCore
import PNP.CS63DyckAndCFGCore

/-!
# Chistikov and Majumdar (2014) Module 1: Unary Pushdown Automata, Normal Form, and SLP-to-UDPDA

This module builds the foundational Lean 4 infrastructure for Dmitry Chistikov and Rupak Majumdar,
*"Unary Pushdown Automata and Straight-Line Programs"* (*ICALP 2014*, Part II, LNCS 8573,
pp. 146-157, `doi:10.1007/978-3-662-43951-7_13`; full 24-page proof version `arXiv:1403.0509v1`,
2014), anchored onto `PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore`,
`PNP.RS59FiniteAutomataCore`, and `PNP.CS63DyckAndCFGCore`.

## Main Components

1. **Unary Pushdown Automata (`UnaryPDA`, `IsUDPDA`):**
   - Finite-state pushdown automata over the unary alphabet `Unit` with bottom-of-stack marker
     `bot`, operational stack transitions (`pushSyms.length <= 2`, bottom-symbol invariant),
     size metric `pdaSize = |Q| * |Gamma|`, determinism predicate `IsUDPDA`, and unary acceptance
     `Accepts`.
2. **Normal-Form UDPDA (`NormUDPDA`) and `Claim 1` (`claim1_normalize_udpda`):**
   - Control-state partition into internal (`Q_0`), push (`Q_{+1}`), and pop (`Q_{-1}`) states
     together with input-reading flag `readsA`, deterministic infinite execution `NormUDPDA.run`,
     and explicit `O(m)` state normalization from any finite `UDPDA`.
3. **Transcripts (`HistSym`), Non-Empty SLP Wrappers (`OptVar`, `RootedSLP`), and `IndicatorPair`:**
   - Binary/history alphabet wrappers over non-empty `GJL21.SLP` rules via `OptVar := Option Nat`
     and `optConcat`, characteristic sequences `IndicatorPair.charSeq`, and linear-size prefix
     truncation `dropFirstSLP`.
4. **From Indicator Pairs to UDPDA (Theorem 1(2): Lemmas 1 and 2):**
   - Inline fanout-2 unit-chain reduction (`Fanout2SLP`, `toFanout2SLP`, size `<= 3 * m`) using
     constant `3`-symbol stack alphabet `Option Bool`, yielding `O(m)` `slpToSinglePDA` (`Lemma 1`,
     preserving non-final transitionless `qbar_0`) and `indicatorPairToUDPDA` (`Lemma 2`,
     handling length-1 prefixes `|P'| = 1` via fresh `q_init` without corrupting `q_0''`).
-/

set_option autoImplicit false

namespace PNP.ChistikovM14UnaryPDASLPCore

open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore

/-! ## Section 1: Unary Pushdown Automata (`UnaryPDA`, `IsUDPDA`) -/

/-- A transition tuple `(src, readA, topSym, dst, pushSyms)` of a unary pushdown automaton,
where `readA = true` consumes one input symbol `a` and `readA = false` is an epsilon move. -/
structure UnaryTransition (Q Gamma : Type) where
  -- Source control state.
  src : Q
  -- Whether this move consumes one unary input letter `a`.
  readA : Bool
  -- Required top-of-stack symbol.
  topSym : Gamma
  -- Target control state.
  dst : Q
  -- Replacement word pushed onto the stack (`length <= 2`).
  pushSyms : List Gamma
  deriving DecidableEq, Repr

/-- A unary (possibly nondeterministic) pushdown automaton over unary alphabet `Unit`,
following Section 2 of Chistikov and Majumdar (2014). -/
structure UnaryPDA (Q Gamma : Type) where
  -- Designated bottom-of-stack symbol.
  bot : Gamma
  -- Initial control state.
  start : Q
  -- Decidable accepting-state predicate.
  accept : Q -> Bool
  -- Finite list of transition rules.
  transitions : List (UnaryTransition Q Gamma)
  -- Every rule pushes at most 2 symbols and respects bottom-symbol discipline.
  wf : forall t, Membership.mem transitions t ->
    t.pushSyms.length <= 2 /\
    (Ne t.topSym bot -> Not (Membership.mem t.pushSyms bot)) /\
    (t.topSym = bot -> t.pushSyms = [] \/
      Exists (fun r => t.pushSyms = r ++ [bot] /\ Not (Membership.mem r bot)))

/-- Descriptional size `|Q| * |Gamma|` of a unary pushdown automaton. -/
def pdaSize {Q Gamma : Type} [Fintype Q] [Fintype Gamma] (_A : UnaryPDA Q Gamma) : Nat :=
  Fintype.card Q * Fintype.card Gamma

/-- Valid stack invariant: `stk` ends with a single `bot` at the bottom and contains no other
occurrences of `bot`. -/
def ValidStack {Gamma : Type} (bot : Gamma) (stk : List Gamma) : Prop :=
  Exists (fun upper : List Gamma => stk = upper ++ [bot] /\ Not (Membership.mem upper bot))

/-- The initial stack `[bot]` satisfies `ValidStack`. -/
theorem validStack_bot {Gamma : Type} (bot : Gamma) : ValidStack bot [bot] :=
  ⟨[], rfl, fun h => by simp at h⟩

/-- A valid stack is always non-empty. -/
theorem ValidStack.ne_nil {Gamma : Type} {bot : Gamma} {stk : List Gamma}
    (h : ValidStack bot stk) : Ne stk [] := by
  rcases h with ⟨upper, rfl, _⟩
  exact List.append_ne_nil_of_right_ne_nil upper (List.cons_ne_nil bot [])

/-- One-step configuration transition relation `(q1, s1) |-_b (q2, s2)` of `A` on valid
configurations. When `topSym = bot` and `pushSyms = []`, the stack remains `[bot]`. -/
def UnaryPDA.Step {Q Gamma : Type} (A : UnaryPDA Q Gamma)
    (c1 : Prod Q (List Gamma)) (readA : Bool) (c2 : Prod Q (List Gamma)) : Prop :=
  Exists (fun t => Membership.mem A.transitions t /\
    c1.1 = t.src /\ readA = t.readA /\ c2.1 = t.dst /\
    (((Ne t.topSym A.bot \/ Ne t.pushSyms []) /\
      Exists (fun rest : List Gamma => c1.2 = t.topSym :: rest /\ c2.2 = t.pushSyms ++ rest)) \/
     (t.topSym = A.bot /\ t.pushSyms = [] /\ c1.2 = [A.bot] /\ c2.2 = [A.bot])))

/-- A single `UnaryPDA.Step` preserves `ValidStack A.bot`. -/
theorem UnaryPDA.step_preserves_validStack {Q Gamma : Type} (A : UnaryPDA Q Gamma)
    {c1 c2 : Prod Q (List Gamma)} {b : Bool}
    (hv : ValidStack A.bot c1.2) (hs : A.Step c1 b c2) : ValidStack A.bot c2.2 := by
  rcases hv with ⟨upper, hstk, hnbot⟩
  rcases hs with ⟨t, ht, _, _, _, hcond⟩
  obtain ⟨_, htopNe, htopEq⟩ := A.wf t ht
  rcases hcond with ⟨hc, rest, hs1, hs2⟩ | ⟨_, _, _, hs2⟩
  · by_cases hbot : t.topSym = A.bot
    · have hne : Ne t.pushSyms [] := hc.elim (fun h1 => False.elim (h1 hbot)) id
      rcases htopEq hbot with hnil | ⟨r, hr, hrnbot⟩
      · exact False.elim (hne hnil)
      · have hrest : rest = [] := by
          have heq : upper ++ [A.bot] = t.topSym :: rest := hstk.symm.trans hs1
          rw [hbot] at heq
          cases upper with
          | nil => simp at heq; exact heq
          | cons u us => simp at heq; exact False.elim (hnbot (heq.1 ▸ List.mem_cons_self))
        subst hrest; rw [hs2, hr, List.append_nil]; exact ⟨r, rfl, hrnbot⟩
    · have heq : upper ++ [A.bot] = t.topSym :: rest := hstk.symm.trans hs1
      cases upper with
      | nil => simp at heq; exact False.elim (hbot heq.1.symm)
      | cons u us =>
        simp at heq
        refine ⟨t.pushSyms ++ us, by rw [hs2, List.append_assoc, <- heq.2], fun hmem => ?_⟩
        rcases List.mem_append.mp hmem with h1 | h2
        · exact htopNe hbot h1
        · exact hnbot (List.mem_cons_of_mem _ h2)
  · rw [hs2]; exact validStack_bot A.bot

/-- Multi-step configuration reachability consuming exactly `n` input letters `a`. -/
inductive UnaryPDA.Steps {Q Gamma : Type} (A : UnaryPDA Q Gamma) :
    Prod Q (List Gamma) -> Nat -> Prod Q (List Gamma) -> Prop where
  | refl (c : Prod Q (List Gamma)) : Steps A c 0 c
  | step {c1 c2 c3 : Prod Q (List Gamma)} {b : Bool} {n : Nat} :
      A.Step c1 b c2 -> Steps A c2 n c3 -> Steps A c1 (n + if b then 1 else 0) c3

/-- Concatenating two `UnaryPDA.Steps` segments adds their consumed unary lengths. -/
theorem UnaryPDA.Steps.trans {Q Gamma : Type} {A : UnaryPDA Q Gamma}
    {c1 c2 c3 : Prod Q (List Gamma)} {n1 n2 : Nat}
    (h1 : A.Steps c1 n1 c2) (h2 : A.Steps c2 n2 c3) :
    A.Steps c1 (n1 + n2) c3 := by
  induction h1 with
  | refl _ =>
    rw [Nat.zero_add]
    exact h2
  | @step c1 c2' c3' b m hs _ ih =>
    have hsum : (m + if b then 1 else 0) + n2 = (m + n2) + if b then 1 else 0 := by omega
    rw [hsum]
    exact UnaryPDA.Steps.step hs (ih h2)

/-- `UnaryPDA.Steps` preserves `ValidStack A.bot`. -/
theorem UnaryPDA.steps_preserves_validStack {Q Gamma : Type} {A : UnaryPDA Q Gamma}
    {c1 c2 : Prod Q (List Gamma)} {n : Nat}
    (hv : ValidStack A.bot c1.2) (hs : A.Steps c1 n c2) : ValidStack A.bot c2.2 := by
  induction hs with
  | refl _ => exact hv
  | step h1 _ ih => exact ih (A.step_preserves_validStack hv h1)

/-- Language membership for `UnaryPDA`: `A.Accepts n` holds when `a^n` reaches an accepting
state starting from `(A.start, [A.bot])`. -/
def UnaryPDA.Accepts {Q Gamma : Type} (A : UnaryPDA Q Gamma) (n : Nat) : Prop :=
  Exists (fun qf => Exists (fun stk =>
    A.Steps (A.start, [A.bot]) n (qf, stk) /\ A.accept qf = true))

/-- Language of a `UnaryPDA` as a set of unary lengths. -/
def UnaryPDA.lang {Q Gamma : Type} (A : UnaryPDA Q Gamma) : Set Nat :=
  { n | A.Accepts n }

/-- Determinism predicate for unary pushdown automata (`UDPDA`): at every valid configuration,
at most one move `(readA, nextCfg)` is available. -/
def IsUDPDA {Q Gamma : Type} (A : UnaryPDA Q Gamma) : Prop :=
  forall c1 b1 c2 b2 c2', ValidStack A.bot c1.2 ->
    A.Step c1 b1 c2 -> A.Step c1 b2 c2' -> b1 = b2 /\ c2 = c2'

/-- Emptiness decision predicate for unary pushdown automata. -/
def UnaryPDA.IsEmpty {Q Gamma : Type} (A : UnaryPDA Q Gamma) : Prop :=
  forall n : Nat, Not (A.Accepts n)

/-- Universality decision predicate for unary pushdown automata. -/
def UnaryPDA.IsUniversal {Q Gamma : Type} (A : UnaryPDA Q Gamma) : Prop :=
  forall n : Nat, A.Accepts n

/-- Language inclusion `L(A1) <= L(A2)` for unary pushdown automata. -/
def UnaryPDA.LangSubset {Q1 G1 Q2 G2 : Type}
    (A1 : UnaryPDA Q1 G1) (A2 : UnaryPDA Q2 G2) : Prop :=
  forall n : Nat, A1.Accepts n -> A2.Accepts n

/-- Language equivalence `L(A1) = L(A2)` for unary pushdown automata. -/
def UnaryPDA.LangEq {Q1 G1 Q2 G2 : Type}
    (A1 : UnaryPDA Q1 G1) (A2 : UnaryPDA Q2 G2) : Prop :=
  forall n : Nat, A1.Accepts n <-> A2.Accepts n

/-- Step-indexed determinism: in a `UDPDA`, if `c1` has a single valid step `(b, c2)`, any
other step from `c1` must agree with `(b, c2)`. -/
theorem IsUDPDA.step_unique {Q Gamma : Type} {A : UnaryPDA Q Gamma} (hdet : IsUDPDA A)
    {c1 c2 c2' : Prod Q (List Gamma)} {b b' : Bool}
    (hv : ValidStack A.bot c1.2) (h1 : A.Step c1 b c2) (h2 : A.Step c1 b' c2') :
    b = b' /\ c2 = c2' :=
  hdet c1 b c2 b' c2' hv h1 h2

/-- Helper for deterministic run chaining: a `UDPDA` path of `k` steps from a valid
configuration determines an exact sequence of visited configurations. -/
theorem IsUDPDA.steps_prefix_or_extend {Q Gamma : Type} {A : UnaryPDA Q Gamma}
    (hdet : IsUDPDA A) {c0 : Prod Q (List Gamma)} (hv : ValidStack A.bot c0.2) :
    forall {n1 n2 : Nat} {c1 c2 : Prod Q (List Gamma)},
      A.Steps c0 n1 c1 -> A.Steps c0 n2 c2 ->
      (Exists (fun m => n1 + m = n2 /\ A.Steps c1 m c2)) \/
      (Exists (fun m => n2 + m = n1 /\ A.Steps c2 m c1)) := by
  intro n1 n2 c1 c2 h1
  induction h1 generalizing n2 c2 with
  | refl c =>
    intro h2
    exact Or.inl ⟨n2, Nat.zero_add n2, h2⟩
  | @step ca cb cc b1 m1 hs1 hrest ih =>
    intro h2
    cases h2 with
    | refl _ =>
      refine Or.inr ⟨m1 + if b1 then 1 else 0, Nat.zero_add _, ?_⟩
      exact UnaryPDA.Steps.step hs1 hrest
    | @step _ cb' _ b2 m2 hs2 hrest2 =>
      obtain ⟨rfl, rfl⟩ := hdet.step_unique hv hs1 hs2
      have hv2 := A.step_preserves_validStack hv hs1
      rcases ih hv2 hrest2 with ⟨k, hk, hpath⟩ | ⟨k, hk, hpath⟩
      · refine Or.inl ⟨k, ?_, hpath⟩
        omega
      · refine Or.inr ⟨k, ?_, hpath⟩
        omega

/-! ## Section 2: Normal-Form UDPDA (`NormUDPDA`) and Claim 1 Linear Normalization -/

/-- Partition of control states in a normal-form UDPDA: internal (`Q_0`), push (`Q_{+1}`),
and pop (`Q_{-1}`). -/
inductive StateKind where
  | internal
  | push
  | pop
  deriving DecidableEq, Repr

/-- A normal-form unary deterministic pushdown automaton (`Claim 1`, Section 4.2):
the control states are partitioned into internal, push, and pop states, and each state
determines whether transitions from it consume `a` (`readsA`). -/
structure NormUDPDA (Q Gamma : Type) where
  -- Bottom-of-stack symbol.
  bot : Gamma
  -- Initial control state.
  start : Q
  -- Decidable accepting-state predicate.
  accept : Q -> Bool
  -- Partition `Q = Q_0 |_| Q_{+1} |_| Q_{-1}`.
  kind : Q -> StateKind
  -- Input-consumption indicator `R <= Q`.
  readsA : Q -> Bool
  -- Total internal transition `delta_0 : Q_0 -> Q`.
  transInt : Q -> Q
  -- Total push transition `delta_{+1} : Q_{+1} -> Q x Gamma`.
  transPush : Q -> Prod Q Gamma
  -- Total pop transition `delta_{-1} : Q_{-1} x Gamma -> Q`.
  transPop : Q -> Gamma -> Q
  -- Push transitions never push the bottom-of-stack marker.
  push_ne_bot : forall q : Q, kind q = .push -> Ne (transPush q).2 bot

/-- One deterministic configuration step of a normal-form UDPDA on `a^omega`. -/
def NormUDPDA.step {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    (c : Prod Q (List Gamma)) : Prod Q (List Gamma) :=
  match A.kind c.1 with
  | .internal => (A.transInt c.1, c.2)
  | .push =>
    let p := A.transPush c.1
    (p.1, p.2 :: c.2)
  | .pop =>
    match c.2 with
    | [] => (c.1, [])
    | [g] => (A.transPop c.1 g, [g])
    | g :: g' :: rest => (A.transPop c.1 g, g' :: rest)

/-- `NormUDPDA.step` preserves `ValidStack A.bot`. -/
theorem NormUDPDA.step_preserves_validStack {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    {c : Prod Q (List Gamma)} (hv : ValidStack A.bot c.2) :
    ValidStack A.bot (A.step c).2 := by
  rcases hv with ⟨upper, hstk, hnbot⟩
  unfold NormUDPDA.step
  cases hk : A.kind c.1 with
  | internal => exact ⟨upper, hstk, hnbot⟩
  | push =>
    refine ⟨(A.transPush c.1).2 :: upper, ?_, ?_⟩
    · simp [hstk]
    · intro hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · exact A.push_ne_bot c.1 hk heq.symm
      · exact hnbot hmem'
  | pop =>
    cases upper with
    | nil =>
      simp only [List.nil_append] at hstk
      simp only [hstk]
      exact validStack_bot A.bot
    | cons g rest =>
      have hne : Ne (rest ++ [A.bot]) [] :=
        List.append_ne_nil_of_right_ne_nil rest (List.cons_ne_nil A.bot [])
      cases hrest : rest ++ [A.bot] with
      | nil => exact False.elim (hne hrest)
      | cons g' rs =>
        have hstk' : c.2 = g :: g' :: rs := by rw [hstk, List.cons_append, hrest]
        simp only [hstk']
        refine ⟨rest, hrest.symm, ?_⟩
        intro hm
        exact hnbot (List.mem_cons_of_mem _ hm)

/-- Configuration reached after `k` steps of `A` from `c`. -/
def NormUDPDA.run {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    (c : Prod Q (List Gamma)) : Nat -> Prod Q (List Gamma)
  | 0 => c
  | k + 1 => A.run (A.step c) k

/-- Number of `a` input symbols consumed during the first `k` steps of `A` from `c`. -/
def NormUDPDA.readCount {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    (c : Prod Q (List Gamma)) : Nat -> Nat
  | 0 => 0
  | k + 1 => (if A.readsA c.1 then 1 else 0) + A.readCount (A.step c) k

/-- Composition of `NormUDPDA.run` across step counts `k1 + k2`. -/
theorem NormUDPDA.run_add {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    (c : Prod Q (List Gamma)) (k1 k2 : Nat) :
    A.run c (k1 + k2) = A.run (A.run c k1) k2 := by
  induction k1 generalizing c with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    have hsum : (m + 1) + k2 = (m + k2) + 1 := by omega
    rw [hsum, NormUDPDA.run, NormUDPDA.run]
    exact ih (A.step c)

/-- Additivity of `NormUDPDA.readCount` across step counts `k1 + k2`. -/
theorem NormUDPDA.readCount_add {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    (c : Prod Q (List Gamma)) (k1 k2 : Nat) :
    A.readCount c (k1 + k2) = A.readCount c k1 + A.readCount (A.run c k1) k2 := by
  induction k1 generalizing c with
  | zero =>
    rw [Nat.zero_add, NormUDPDA.readCount, NormUDPDA.run, Nat.zero_add]
  | succ m ih =>
    have hsum : (m + 1) + k2 = (m + k2) + 1 := by omega
    rw [hsum, NormUDPDA.readCount, NormUDPDA.readCount, NormUDPDA.run]
    rw [ih (A.step c), Nat.add_assoc]

/-- `NormUDPDA.run` preserves `ValidStack A.bot`. -/
theorem NormUDPDA.run_preserves_validStack {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    {c : Prod Q (List Gamma)} (hv : ValidStack A.bot c.2) (k : Nat) :
    ValidStack A.bot (A.run c k).2 := by
  induction k generalizing c with
  | zero => exact hv
  | succ m ih => exact ih (A.step_preserves_validStack hv)

/-- Unary language acceptance for `NormUDPDA`: `a^n` is accepted iff some step `k`
consumes `n` `a`'s and lands in an accepting state. -/
def NormUDPDA.Accepts {Q Gamma : Type} (A : NormUDPDA Q Gamma) (n : Nat) : Prop :=
  Exists (fun k : Nat => A.readCount (A.start, [A.bot]) k = n /\
    A.accept (A.run (A.start, [A.bot]) k).1 = true)

/-- Helper building the transition list of `NormUDPDA.toUnaryPDA` for a single `(q, g)` pair. -/
def NormUDPDA.mkTransition {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    (q : Q) (g : Gamma) : UnaryTransition Q Gamma :=
  match A.kind q with
  | .internal =>
    { src := q, readA := A.readsA q, topSym := g, dst := A.transInt q, pushSyms := [g] }
  | .push =>
    let p := A.transPush q
    { src := q, readA := A.readsA q, topSym := g, dst := p.1, pushSyms := [p.2, g] }
  | .pop =>
    { src := q, readA := A.readsA q, topSym := g, dst := A.transPop q g, pushSyms := [] }

/-- Embed a finite `NormUDPDA` as a standard `UnaryPDA` with identical size and semantics. -/
noncomputable def NormUDPDA.toUnaryPDA {Q Gamma : Type} [Fintype Q] [Fintype Gamma]
    (A : NormUDPDA Q Gamma) : UnaryPDA Q Gamma where
  bot := A.bot
  start := A.start
  accept := A.accept
  transitions :=
    (Finset.univ : Finset Q).toList.flatMap fun q =>
      (Finset.univ : Finset Gamma).toList.map fun g => A.mkTransition q g
  wf := by
    intro t ht
    simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map] at ht
    rcases ht with ⟨q, g, rfl⟩
    unfold NormUDPDA.mkTransition
    cases hkind : A.kind q with
    | internal =>
      dsimp only
      exact ⟨by simp, fun hne hm => hne (List.mem_singleton.mp hm).symm,
        fun heq => Or.inr ⟨[], by simp [heq], fun h => by simp at h⟩⟩
    | push =>
      dsimp only
      refine ⟨by simp, fun hne hm => ?_, fun heq => Or.inr ⟨[(A.transPush q).2], by simp [heq], ?_⟩⟩
      · rcases (List.mem_cons.mp hm) with h1 | h2
        · exact A.push_ne_bot q hkind h1.symm
        · exact hne (List.mem_singleton.mp h2).symm
      · intro hm; exact A.push_ne_bot q hkind (List.mem_singleton.mp hm).symm
    | pop => exact ⟨by simp, fun _ hm => by simp at hm, fun _ => Or.inl rfl⟩

/-- Exact one-step correspondence between `NormUDPDA.toUnaryPDA.Step` and `NormUDPDA.step`
on valid stacks. -/
theorem NormUDPDA.toUnaryPDA_step_iff {Q Gamma : Type} [Fintype Q] [Fintype Gamma]
    (A : NormUDPDA Q Gamma) {c1 c2 : Prod Q (List Gamma)} {b : Bool}
    (hv : ValidStack A.bot c1.2) :
    A.toUnaryPDA.Step c1 b c2 <-> b = A.readsA c1.1 /\ c2 = A.step c1 := by
  rcases hv with ⟨upper, hstk, hnbot⟩
  have hsplit : (upper = [] /\ c1.2 = [A.bot]) \/
      Exists (fun g => Exists (fun g' => Exists (fun rs => Exists (fun us =>
        Ne g A.bot /\ upper = g :: us /\ c1.2 = g :: g' :: rs /\ g' :: rs = us ++ [A.bot])))) := by
    cases upper with
    | nil => exact Or.inl ⟨rfl, by simp [hstk]⟩
    | cons u us =>
      have hne : Ne (us ++ [A.bot]) [] :=
        List.append_ne_nil_of_right_ne_nil us (List.cons_ne_nil A.bot [])
      cases hrest : us ++ [A.bot] with
      | nil => exact False.elim (hne hrest)
      | cons g' rs =>
        exact Or.inr ⟨u, g', rs, us, fun h => hnbot (h ▸ List.mem_cons_self),
          rfl, by rw [hstk, List.cons_append, hrest], hrest.symm⟩
  constructor
  · rintro ⟨t, ht, hq1, hb, hq2, hcond⟩
    simp only [NormUDPDA.toUnaryPDA, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and, List.mem_map] at ht
    rcases ht with ⟨q, g, rfl⟩
    have hqc : q = c1.1 := by
      unfold NormUDPDA.mkTransition at hq1; cases hk : A.kind q <;> simp [hk] at hq1 <;> exact hq1.symm
    subst hqc; unfold NormUDPDA.mkTransition at hb hq2 hcond; unfold NormUDPDA.step
    cases hk : A.kind c1.1 with
    | internal =>
      rw [hk] at hb hq2 hcond; dsimp only at hb hq2 hcond
      rcases hcond with ⟨_, rest, hs1, hs2⟩ | ⟨_, hne, _, _⟩
      · exact ⟨hb, Prod.ext hq2 (by rw [hs2, show [g] ++ rest = g :: rest from rfl, <- hs1])⟩
      · cases hne
    | push =>
      rw [hk] at hb hq2 hcond; dsimp only at hb hq2 hcond
      rcases hcond with ⟨_, rest, hs1, hs2⟩ | ⟨_, hne, _, _⟩
      · exact ⟨hb, Prod.ext hq2 (by
          rw [hs2, show [(A.transPush c1.1).2, g] ++ rest = (A.transPush c1.1).2 :: (g :: rest) from rfl, <- hs1])⟩
      · cases hne
    | pop =>
      rw [hk] at hb hq2 hcond; dsimp only at hb hq2 hcond
      rcases hcond with ⟨hc, rest, hs1, hs2⟩ | ⟨hbot, _, hs1, hs2⟩
      · have hg : Ne g A.bot := hc.elim id (fun h => False.elim (h rfl))
        rcases hsplit with ⟨_, hbotStk⟩ | ⟨u, g', rs, _, _, _, hstk2, _⟩
        · rw [hbotStk] at hs1; simp at hs1; exact False.elim (hg hs1.1.symm)
        · rw [hstk2] at hs1; simp at hs1; obtain ⟨rfl, rfl⟩ := hs1
          exact ⟨hb, Prod.ext (by simp [hstk2, hq2]) (by simp [hstk2, hs2])⟩
      · exact ⟨hb, Prod.ext (by simp [hs1, hbot ▸ hq2]) (by simp [hs1, hs2])⟩
  · rintro ⟨rfl, rfl⟩
    rcases hsplit with ⟨_, hstk'⟩ | ⟨g, g', rs, _, hneBot, _, hstk2, _⟩
    · refine ⟨A.mkTransition c1.1 A.bot, by simp [NormUDPDA.toUnaryPDA], ?_, ?_, ?_, ?_⟩
      · unfold NormUDPDA.mkTransition; cases A.kind c1.1 <;> rfl
      · unfold NormUDPDA.mkTransition; cases A.kind c1.1 <;> rfl
      · unfold NormUDPDA.mkTransition NormUDPDA.step; cases A.kind c1.1 <;> simp [hstk']
      · unfold NormUDPDA.mkTransition NormUDPDA.step
        cases A.kind c1.1
        · exact Or.inl ⟨Or.inr (List.cons_ne_nil _ []), [], hstk', by simp [hstk']⟩
        · exact Or.inl ⟨Or.inr (List.cons_ne_nil _ _), [], hstk', by simp [hstk']⟩
        · exact Or.inr ⟨rfl, rfl, hstk', by simp [NormUDPDA.toUnaryPDA, hstk']⟩
    · refine ⟨A.mkTransition c1.1 g, by simp [NormUDPDA.toUnaryPDA], ?_, ?_, ?_, ?_⟩
      · unfold NormUDPDA.mkTransition; cases A.kind c1.1 <;> rfl
      · unfold NormUDPDA.mkTransition; cases A.kind c1.1 <;> rfl
      · unfold NormUDPDA.mkTransition NormUDPDA.step; cases A.kind c1.1 <;> simp [hstk2]
      · unfold NormUDPDA.mkTransition NormUDPDA.step
        cases A.kind c1.1
        · exact Or.inl ⟨Or.inr (List.cons_ne_nil _ []), g' :: rs, hstk2, by simp [hstk2]⟩
        · exact Or.inl ⟨Or.inr (List.cons_ne_nil _ _), g' :: rs, hstk2, by simp [hstk2]⟩
        · exact Or.inl ⟨Or.inl hneBot, g' :: rs, hstk2, by simp [hstk2]⟩

/-- `NormUDPDA.toUnaryPDA` is always deterministic (`IsUDPDA`). -/
theorem NormUDPDA.toUnaryPDA_isUDPDA {Q Gamma : Type} [Fintype Q] [Fintype Gamma]
    (A : NormUDPDA Q Gamma) : IsUDPDA A.toUnaryPDA := by
  intro c1 b1 c2 b2 c2' hv h1 h2
  obtain ⟨hb1, hc1⟩ := (A.toUnaryPDA_step_iff hv).mp h1
  obtain ⟨hb2, hc2⟩ := (A.toUnaryPDA_step_iff hv).mp h2
  exact ⟨hb1.trans hb2.symm, hc1.trans hc2.symm⟩

/-- Exact multi-step equivalence between `NormUDPDA.toUnaryPDA.Steps` and `NormUDPDA.run`. -/
theorem NormUDPDA.toUnaryPDA_steps_iff {Q Gamma : Type} [Fintype Q] [Fintype Gamma]
    (A : NormUDPDA Q Gamma) {c1 c2 : Prod Q (List Gamma)} (hv : ValidStack A.bot c1.2) (n : Nat) :
    A.toUnaryPDA.Steps c1 n c2 <->
      Exists (fun k : Nat => A.readCount c1 k = n /\ A.run c1 k = c2) := by
  constructor
  · intro hs
    induction hs with
    | refl _ => exact ⟨0, rfl, rfl⟩
    | @step ca cb cc b m hstep _ ih =>
      obtain ⟨rfl, rfl⟩ := (A.toUnaryPDA_step_iff hv).mp hstep
      obtain ⟨k, hk, hrun⟩ := ih (A.step_preserves_validStack hv)
      refine ⟨k + 1, ?_, ?_⟩
      · rw [NormUDPDA.readCount, hk, Nat.add_comm]
      · exact hrun
  · rintro ⟨k, rfl, rfl⟩
    induction k generalizing c1 with
    | zero => exact UnaryPDA.Steps.refl c1
    | succ m ih =>
      have hstep : A.toUnaryPDA.Step c1 (A.readsA c1.1) (A.step c1) :=
        (A.toUnaryPDA_step_iff hv).mpr ⟨rfl, rfl⟩
      rw [NormUDPDA.readCount, Nat.add_comm]
      exact UnaryPDA.Steps.step hstep (ih (A.step_preserves_validStack hv))

/-- Exact language equivalence between `NormUDPDA.toUnaryPDA` and `NormUDPDA.Accepts`. -/
theorem NormUDPDA.toUnaryPDA_accepts_iff {Q Gamma : Type} [Fintype Q] [Fintype Gamma]
    (A : NormUDPDA Q Gamma) (n : Nat) :
    A.toUnaryPDA.Accepts n <-> A.Accepts n := by
  constructor
  · rintro ⟨qf, stk, hs, hacc⟩
    change A.toUnaryPDA.Steps (A.start, [A.bot]) n (qf, stk) at hs
    obtain ⟨k, hk, hrun⟩ := (A.toUnaryPDA_steps_iff (validStack_bot A.bot) n).mp hs
    exact ⟨k, hk, by rw [hrun]; exact hacc⟩
  · rintro ⟨k, hk, hacc⟩
    exact ⟨_, _, (A.toUnaryPDA_steps_iff (validStack_bot A.bot) n).mpr ⟨k, hk, rfl⟩, hacc⟩

/-- Control-state type for the `Claim 1` linear-size normal-form transformation:
each original `(q, g)` transition expands into a 4-step pipeline (`entry -> push2 -> push1 ->
finish -> entry`) plus a single non-accepting reading `sink`. -/
inductive NormState (Q Gamma : Type) where
  | entry (q : Q)
  | push2 (q : Q) (g : Gamma)
  | push1 (q : Q) (g : Gamma)
  | finish (q : Q) (g : Gamma)
  | sink
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `NormState Q Gamma` via equivalence with
`Option (Sum Q (Prod Q (Prod Gamma (Fin 3))))`. -/
def normStateEquiv {Q Gamma : Type} :
    NormState Q Gamma -> Option (Sum Q (Prod Q (Prod Gamma (Fin 3))))
  | .sink => none
  | .entry q => some (Sum.inl q)
  | .push2 q g => some (Sum.inr (q, g, 0))
  | .push1 q g => some (Sum.inr (q, g, 1))
  | .finish q g => some (Sum.inr (q, g, 2))

/-- Inverse of `normStateEquiv`. -/
def normStateInv {Q Gamma : Type} :
    Option (Sum Q (Prod Q (Prod Gamma (Fin 3)))) -> NormState Q Gamma
  | none => .sink
  | some (Sum.inl q) => .entry q
  | some (Sum.inr (q, g, ⟨0, _⟩)) => .push2 q g
  | some (Sum.inr (q, g, ⟨1, _⟩)) => .push1 q g
  | some (Sum.inr (q, g, ⟨2, _⟩)) => .finish q g

/-- Left inverse proof for `normStateEquiv`. -/
theorem normStateInv_equiv {Q Gamma : Type} (s : NormState Q Gamma) :
    normStateInv (normStateEquiv s) = s := by
  cases s <;> rfl

/-- Right inverse proof for `normStateEquiv`. -/
theorem normStateEquiv_inv {Q Gamma : Type}
    (x : Option (Sum Q (Prod Q (Prod Gamma (Fin 3))))) :
    normStateEquiv (normStateInv x) = x := by
  rcases x with _ | (q | ⟨q, g, ⟨k, hk⟩⟩)
  · rfl
  · rfl
  · rcases k with _ | _ | _ | _ <;> first | rfl | omega

noncomputable instance instFintypeNormState {Q Gamma : Type} [Fintype Q] [Fintype Gamma] :
    Fintype (NormState Q Gamma) :=
  Fintype.ofBijective normStateInv
    ⟨fun a b h => by
      have ha := congrArg normStateEquiv h
      rw [normStateEquiv_inv, normStateEquiv_inv] at ha
      exact ha,
     fun s => ⟨normStateEquiv s, normStateInv_equiv s⟩⟩

/-- Cardinality bound for `NormState Q Gamma`: `<= 4 * |Q| * |Gamma| + 1` whenever `Gamma`
is inhabited (e.g. contains `A.bot`). -/
theorem card_normState_le {Q Gamma : Type} [Fintype Q] [Fintype Gamma] (bot : Gamma) :
    Fintype.card (NormState Q Gamma) <= 4 * (Fintype.card Q * Fintype.card Gamma) + 1 := by
  have hcard : Fintype.card (NormState Q Gamma) =
      Fintype.card (Option (Sum Q (Prod Q (Prod Gamma (Fin 3))))) :=
    Fintype.card_congr ⟨normStateEquiv, normStateInv, normStateInv_equiv, normStateEquiv_inv⟩
  rw [hcard, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin]
  have hpos : 1 <= Fintype.card Gamma := Fintype.card_pos_iff.mpr ⟨bot⟩
  have hq : Fintype.card Q <= Fintype.card Q * Fintype.card Gamma :=
    Nat.le_mul_of_pos_right _ hpos
  linarith

/-- Deterministic lookup of the transition matching `(q, g)` in `A.transitions`. -/
def findTrans {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (q : Q) (g : Gamma) : Option (UnaryTransition Q Gamma) :=
  A.transitions.find? (fun t => decide (t.src = q /\ t.topSym = g))

/-- Symbols pushed above the remaining stack after popping `t.topSym`. -/
def toPushSyms {Q Gamma : Type} [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (t : UnaryTransition Q Gamma) : List Gamma :=
  if t.topSym = A.bot then
    match t.pushSyms with
    | [x, _] => [x]
    | _ => []
  else t.pushSyms

/-- Properties of `toPushSyms`: length `<= 2`, no `bot`, and exact stack effect. -/
theorem toPushSyms_spec {Q Gamma : Type} [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) {t : UnaryTransition Q Gamma} (ht : Membership.mem A.transitions t) :
    (toPushSyms A t).length <= 2 /\ Not (Membership.mem (toPushSyms A t) A.bot) := by
  obtain ⟨hlen, hne, heq⟩ := A.wf t ht
  unfold toPushSyms
  by_cases hbot : t.topSym = A.bot
  · simp only [hbot, ↓reduceIte]
    rcases heq hbot with hnil | ⟨r, hr, hnb⟩
    · simp only [hnil, List.length_nil]
      exact ⟨by decide, fun hm => by simp at hm⟩
    · rcases r with _ | ⟨x, r'⟩
      · simp only [List.nil_append] at hr
        simp only [hr, List.length_nil]
        exact ⟨by decide, fun hm => by simp at hm⟩
      · rcases r' with _ | ⟨y, r''⟩
        · simp only [List.cons_append, List.nil_append] at hr
          simp only [hr, List.length_singleton]
          refine ⟨by decide, fun hm => ?_⟩
          simp only [List.mem_singleton] at hm
          exact hnb (hm ▸ List.mem_cons_self)
        · rw [hr] at hlen
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
  · simp only [hbot, ↓reduceIte]
    exact ⟨hlen, hne hbot⟩

/-- Every element of `A.transitions` matching `(q, g)` gives a canonical `findTrans` witness. -/
theorem findTrans_mem_of_find {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (q : Q) (g : Gamma) (t : UnaryTransition Q Gamma)
    (hf : findTrans A q g = some t) :
    Membership.mem A.transitions t /\ t.src = q /\ t.topSym = g := by
  unfold findTrans at hf
  have hmem := List.mem_of_find?_eq_some hf
  have hpred := List.find?_some hf
  simp only [decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred.1, hpred.2⟩

/-- If any transition `t` in `A.transitions` matches `(q, g)`, `findTrans A q g` succeeds. -/
theorem findTrans_isSome_of_mem {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) {t : UnaryTransition Q Gamma}
    (hm : Membership.mem A.transitions t) :
    Exists (fun t' => findTrans A t.src t.topSym = some t') := by
  cases h : findTrans A t.src t.topSym with
  | some t' => exact ⟨t', rfl⟩
  | none =>
    unfold findTrans at h
    have hfalse := List.find?_eq_none.mp h t hm
    simp at hfalse

/-- Helper computing the push payload at `push2` or `push1` safely avoiding `A.bot`. -/
def pushAt2 {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (q : Q) (g : Gamma) : Option Gamma :=
  match findTrans A q g with
  | none => none
  | some t =>
    match toPushSyms A t with
    | [_, y] => some y
    | _ => none

/-- Helper computing the push payload at `push1` safely avoiding `A.bot`. -/
def pushAt1 {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (q : Q) (g : Gamma) : Option Gamma :=
  match findTrans A q g with
  | none => none
  | some t =>
    match toPushSyms A t with
    | [x] => some x
    | [x, _] => some x
    | _ => none

/-- Neither `pushAt2` nor `pushAt1` ever yields `A.bot`. -/
theorem pushAt_ne_bot {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (q : Q) (g : Gamma) :
    (forall y, pushAt2 A q g = some y -> Ne y A.bot) /\
    (forall x, pushAt1 A q g = some x -> Ne x A.bot) := by
  have hmem : forall {t : UnaryTransition Q Gamma}, Membership.mem A.transitions t ->
      forall {z : Gamma}, Membership.mem (toPushSyms A t) z -> Ne z A.bot := by
    intro t hm z hz heq
    exact (toPushSyms_spec A hm).2 (heq ▸ hz)
  constructor <;> intro z hz
  · unfold pushAt2 at hz
    cases hf : findTrans A q g with
    | none => simp [hf] at hz
    | some t =>
      have hm := (findTrans_mem_of_find A q g t hf).1
      rcases hp : toPushSyms A t with _ | ⟨a, _ | ⟨b, _ | ⟨c, l''⟩⟩⟩ <;> simp [hf, hp] at hz
      subst hz; exact hmem hm (hp ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  · unfold pushAt1 at hz
    cases hf : findTrans A q g with
    | none => simp [hf] at hz
    | some t =>
      have hm := (findTrans_mem_of_find A q g t hf).1
      rcases hp : toPushSyms A t with _ | ⟨a, _ | ⟨b, _ | ⟨c, l''⟩⟩⟩ <;> simp [hf, hp] at hz
      · subst hz; exact hmem hm (hp ▸ List.mem_cons_self)
      · subst hz; exact hmem hm (hp ▸ List.mem_cons_self)

/-- Constructive `Claim 1` normal-form UDPDA associated with any `UDPDA` `A`. -/
def normalizeUDPDA {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) : NormUDPDA (NormState Q Gamma) Gamma where
  bot := A.bot
  start := .entry A.start
  accept s := match s with | .entry q => A.accept q | _ => false
  kind s := match s with
    | .entry _ => .pop
    | .push2 q g => if (pushAt2 A q g).isSome then .push else .internal
    | .push1 q g => if (pushAt1 A q g).isSome then .push else .internal
    | _ => .internal
  readsA s := match s with
    | .finish q g => match findTrans A q g with | some t => t.readA | none => false
    | .sink => true
    | _ => false
  transInt s := match s with
    | .push2 q g => .push1 q g
    | .push1 q g => .finish q g
    | .finish q g => match findTrans A q g with | some t => .entry t.dst | none => .sink
    | _ => .sink
  transPush s := match s with
    | .push2 q g => match pushAt2 A q g with
      | some y => (.push1 q g, y) | none => (.push1 q g, A.bot)
    | .push1 q g => match pushAt1 A q g with
      | some x => (.finish q g, x) | none => (.finish q g, A.bot)
    | _ => (.sink, A.bot)
  transPop s g := match s with
    | .entry q => match findTrans A q g with | some _ => .push2 q g | none => .sink
    | _ => .sink
  push_ne_bot s hk := by
    cases s with
    | entry _ => simp at hk | finish _ _ => simp at hk | sink => simp at hk
    | push2 q g =>
      dsimp only at hk; cases h2 : pushAt2 A q g with
      | none => simp [h2] at hk
      | some y => dsimp only; rw [h2]; exact (pushAt_ne_bot A q g).1 y h2
    | push1 q g =>
      dsimp only at hk; cases h1 : pushAt1 A q g with
      | none => simp [h1] at hk
      | some x => dsimp only; rw [h1]; exact (pushAt_ne_bot A q g).2 x h1

/-- Once `(normalizeUDPDA A)` reaches `.sink`, it stays in `.sink` forever and never accepts. -/
theorem normalizeUDPDA_sink_run {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (stk : List Gamma) (k : Nat) :
    (normalizeUDPDA A).run (.sink, stk) k = (.sink, stk) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hstep : (normalizeUDPDA A).step (.sink, stk) = (.sink, stk) := rfl
    rw [NormUDPDA.run, hstep, ih]

/-- Helper unpacking the stack step effect of a single `A`-transition `t`. -/
theorem toPushSyms_step_eq {Q Gamma : Type} [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) {t : UnaryTransition Q Gamma} (ht : Membership.mem A.transitions t)
    {stk1 stk2 : List Gamma} (hv : ValidStack A.bot stk1)
    (hcond :
      ((Ne t.topSym A.bot \/ Ne t.pushSyms []) /\
        Exists (fun rest : List Gamma => stk1 = t.topSym :: rest /\ stk2 = t.pushSyms ++ rest)) \/
      (t.topSym = A.bot /\ t.pushSyms = [] /\ stk1 = [A.bot] /\ stk2 = [A.bot])) :
    Exists (fun g => Exists (fun rest =>
      (stk1 = [A.bot] /\ g = A.bot /\ rest = [] /\ stk2 = toPushSyms A t ++ [A.bot]) \/
      (Ne g A.bot /\ stk1 = g :: rest /\ stk2 = toPushSyms A t ++ rest))) := by
  rcases hv with ⟨upper, hstk, hnbot⟩
  obtain ⟨hlen, _, hbotEq⟩ := A.wf t ht
  rcases hcond with ⟨hc, rest, hs1, hs2⟩ | ⟨htop, hnil, hs1, hs2⟩
  · by_cases hbot : t.topSym = A.bot
    · have hne : Ne t.pushSyms [] := hc.elim (fun h1 => False.elim (h1 hbot)) id
      rcases hbotEq hbot with hnil' | ⟨r, hr, _⟩
      · exact False.elim (hne hnil')
      · have hup : upper = [] /\ rest = [] := by
          have heq : upper ++ [A.bot] = t.topSym :: rest := hstk.symm.trans hs1
          rw [hbot] at heq
          cases upper with
          | nil => simp at heq; exact ⟨rfl, heq⟩
          | cons u us => simp at heq; exact False.elim (hnbot (heq.1 ▸ List.mem_cons_self))
        refine ⟨A.bot, [], Or.inl ⟨by rw [hstk, hup.1]; rfl, rfl, rfl, ?_⟩⟩
        unfold toPushSyms; simp only [hbot, ↓reduceIte]
        rcases r with _ | ⟨x, _ | ⟨y, r''⟩⟩
        · simp at hr; simp [hs2, hup.2, hr]
        · simp at hr; simp [hs2, hup.2, hr]
        · rw [hr] at hlen; simp only [List.length_append, List.length_cons] at hlen; omega
    · exact ⟨t.topSym, rest, Or.inr ⟨hbot, hs1, by unfold toPushSyms; simp [hbot, hs2]⟩⟩
  · exact ⟨A.bot, [], Or.inl ⟨hs1, rfl, rfl, by unfold toPushSyms; simp [htop, hnil, hs2]⟩⟩

/-- Pop-top extraction matching `NormUDPDA.step` on `.pop` states for any non-empty stack. -/
def stackTop {Gamma : Type} (bot : Gamma) : List Gamma -> Prod Gamma (List Gamma)
  | [] => (bot, [bot])
  | [g] => (g, [g])
  | g :: g' :: rest => (g, g' :: rest)

/-- `NormUDPDA.step` on any `.pop` state reduces directly to `stackTop`. -/
theorem NormUDPDA.step_pop_eq_stackTop {Q Gamma : Type} (A : NormUDPDA Q Gamma)
    (q : Q) (hk : A.kind q = .pop) {stk : List Gamma} (hne : Ne stk []) :
    A.step (q, stk) = (A.transPop q (stackTop A.bot stk).1, (stackTop A.bot stk).2) := by
  unfold NormUDPDA.step
  rw [hk]
  cases stk with
  | nil => exact False.elim (hne rfl)
  | cons g rest =>
    cases rest with
    | nil => rfl
    | cons g' rs => rfl

/-- `stackTop` preserves `ValidStack` and characterizes the top symbol on any valid stack. -/
theorem stackTop_valid {Gamma : Type} (bot : Gamma) {stk : List Gamma}
    (hv : ValidStack bot stk) :
    ValidStack bot (stackTop bot stk).2 /\
    ((stk = [bot] /\ stackTop bot stk = (bot, [bot])) \/
     (Exists (fun g => Exists (fun rest =>
       Ne g bot /\ stk = g :: rest /\ stackTop bot stk = (g, rest) /\ ValidStack bot rest)))) := by
  rcases hv with ⟨upper, hstk, hnbot⟩
  cases upper with
  | nil =>
    simp only [List.nil_append] at hstk; rw [hstk]
    exact ⟨validStack_bot bot, Or.inl ⟨rfl, rfl⟩⟩
  | cons u us =>
    have hne : Ne (us ++ [bot]) [] := List.append_ne_nil_of_right_ne_nil us (List.cons_ne_nil bot [])
    cases hrest : us ++ [bot] with
    | nil => exact False.elim (hne hrest)
    | cons g' rs =>
      have hstk2 : stk = u :: g' :: rs := by rw [hstk, List.cons_append, hrest]
      have hneBot : Ne u bot := fun heq => hnbot (heq ▸ List.mem_cons_self)
      have hvRest : ValidStack bot (g' :: rs) := ⟨us, hrest.symm, fun hm => hnbot (List.mem_cons_of_mem _ hm)⟩
      have htopEq : stackTop bot stk = (u, g' :: rs) := by simp only [hstk2, stackTop]
      exact ⟨htopEq ▸ hvRest, Or.inr ⟨u, g' :: rs, hneBot, hstk2, htopEq, hvRest⟩⟩

/-- If `findTrans A q (stackTop A.bot stk).1 = some t` on a valid stack, `A` can take the
matching single step `(q, stk) |-_{t.readA} (t.dst, toPushSyms A t ++ (stackTop A.bot stk).2)`. -/
theorem step_of_findTrans {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) {q : Q} {stk : List Gamma} (hv : ValidStack A.bot stk)
    {t : UnaryTransition Q Gamma} (hf : findTrans A q (stackTop A.bot stk).1 = some t) :
    A.Step (q, stk) t.readA (t.dst, toPushSyms A t ++ (stackTop A.bot stk).2) := by
  obtain ⟨hm, hsrc, htop⟩ := findTrans_mem_of_find A q (stackTop A.bot stk).1 t hf
  obtain ⟨hlen, hne, heq⟩ := A.wf t hm
  rcases (stackTop_valid A.bot hv).2 with ⟨hstk, htopEq⟩ | ⟨g, rest, hneBot, hstk, htopEq, _⟩
  · rw [htopEq] at htop; dsimp only at htop
    refine ⟨t, hm, hsrc.symm, rfl, rfl, ?_⟩
    rcases heq htop with hnil | ⟨r, hr, _⟩
    · exact Or.inr ⟨htop, hnil, hstk, by unfold toPushSyms; simp [htop, hnil, htopEq]⟩
    · refine Or.inl ⟨Or.inr fun hnil => List.append_ne_nil_of_right_ne_nil r
        (List.cons_ne_nil A.bot []) (hnil ▸ hr).symm, [], hstk ▸ htop ▸ rfl, ?_⟩
      unfold toPushSyms; simp only [htop, ↓reduceIte, List.append_nil, htopEq]
      rcases r with _ | ⟨x, _ | ⟨y, r''⟩⟩
      · simp at hr; simp [hr]
      · simp at hr; simp [hr]
      · rw [hr] at hlen; simp only [List.length_append, List.length_cons] at hlen; omega
  · rw [htopEq] at htop; dsimp only at htop
    have htne : Ne t.topSym A.bot := htop.symm ▸ hneBot
    exact ⟨t, hm, hsrc.symm, rfl, rfl, Or.inl ⟨Or.inl htne, rest, hstk ▸ htop ▸ rfl,
      by unfold toPushSyms; simp [htne, htopEq]⟩⟩

/-- Converse direction: any `A.Step (q, stk) b (q', stk')` on a valid stack of a `UDPDA`
forces `findTrans` to return a matching `t` with identical target, `readA`, and resulting stack. -/
theorem findTrans_of_step {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) {q q' : Q} {stk stk' : List Gamma} {b : Bool}
    (hv : ValidStack A.bot stk) (hs : A.Step (q, stk) b (q', stk')) :
    Exists (fun t => findTrans A q (stackTop A.bot stk).1 = some t /\
      b = t.readA /\ q' = t.dst /\ stk' = toPushSyms A t ++ (stackTop A.bot stk).2) := by
  rcases hs with ⟨t0, hm0, hsrc0, hb0, hdst0, hcond0⟩
  obtain ⟨g0, rest0, hcases⟩ := toPushSyms_step_eq A hm0 hv hcond0
  have htop : (stackTop A.bot stk).1 = g0 /\ t0.topSym = g0 := by
    rcases hcases with ⟨hstk, hg0, _, _⟩ | ⟨hne0, hstk, _⟩
    · refine ⟨by rw [hstk, hg0]; rfl, ?_⟩
      rcases hcond0 with ⟨_, _, hs1, _⟩ | ⟨htop0, _, _, _⟩
      · rw [hstk] at hs1; simp only [List.cons.injEq] at hs1; exact hs1.1.symm.trans hg0.symm
      · exact htop0.trans hg0.symm
    · constructor
      · rcases (stackTop_valid A.bot hv).2 with ⟨hbStk, _⟩ | ⟨g1, _, _, hstk1, htop1', _⟩
        · rw [hbStk] at hstk; simp only [List.cons.injEq] at hstk; exact False.elim (hne0 hstk.1.symm)
        · rw [hstk1] at hstk; simp only [List.cons.injEq] at hstk; rw [htop1']; exact hstk.1
      · rcases hcond0 with ⟨_, _, hs1, _⟩ | ⟨_, _, hs1, _⟩
        · dsimp only at hs1; rw [hstk] at hs1; simp only [List.cons.injEq] at hs1; exact hs1.1.symm
        · dsimp only at hs1; rw [hs1] at hstk; simp only [List.cons.injEq] at hstk; exact False.elim (hne0 hstk.1.symm)
  have hf : Exists (fun t => findTrans A q (stackTop A.bot stk).1 = some t) := by
    dsimp only at hsrc0; rw [htop.1, <- htop.2, hsrc0]; exact findTrans_isSome_of_mem A hm0
  rcases hf with ⟨t, ht⟩
  obtain ⟨hbEq, hcfgEq⟩ := hdet.step_unique hv ⟨t0, hm0, hsrc0, hb0, hdst0, hcond0⟩ (step_of_findTrans A hv ht)
  exact ⟨t, ht, hbEq, (Prod.mk.inj hcfgEq).1, (Prod.mk.inj hcfgEq).2⟩

/-- Four-step lockstep behavior of `(normalizeUDPDA A)` starting from `(.entry q, stk)`
when `findTrans A q (stackTop A.bot stk).1 = some t`. -/
theorem normalizeUDPDA_four_steps {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) {q : Q} {stk : List Gamma} (hv : ValidStack A.bot stk)
    {t : UnaryTransition Q Gamma} (hf : findTrans A q (stackTop A.bot stk).1 = some t) :
    let stkOut := toPushSyms A t ++ (stackTop A.bot stk).2
    (normalizeUDPDA A).run (.entry q, stk) 4 = (.entry t.dst, stkOut) /\
    (normalizeUDPDA A).readCount (.entry q, stk) 4 = (if t.readA then 1 else 0) /\
    (normalizeUDPDA A).accept ((normalizeUDPDA A).run (.entry q, stk) 1).1 = false /\
    (normalizeUDPDA A).accept ((normalizeUDPDA A).run (.entry q, stk) 2).1 = false /\
    (normalizeUDPDA A).accept ((normalizeUDPDA A).run (.entry q, stk) 3).1 = false := by
  set g := (stackTop A.bot stk).1
  set stkPop := (stackTop A.bot stk).2
  have hlen := (toPushSyms_spec A (findTrans_mem_of_find A q g t hf).1).1
  have h1 : (normalizeUDPDA A).step (.entry q, stk) = (.push2 q g, stkPop) := by
    rw [NormUDPDA.step_pop_eq_stackTop (normalizeUDPDA A) (NormState.entry q) rfl hv.ne_nil]
    simp [normalizeUDPDA, hf, g, stkPop]
  have hs2eq : (normalizeUDPDA A).step (.push2 q g, stkPop) =
      match pushAt2 A q g with | some y => (.push1 q g, y :: stkPop) | none => (.push1 q g, stkPop) := by
    unfold NormUDPDA.step normalizeUDPDA; dsimp only; cases pushAt2 A q g <;> simp
  have hp1 : forall s, (normalizeUDPDA A).step (.push1 q g, s) =
      match pushAt1 A q g with | some x => (.finish q g, x :: s) | none => (.finish q g, s) := by
    intro s; unfold NormUDPDA.step normalizeUDPDA; dsimp only; cases pushAt1 A q g <;> simp
  have h23 : (normalizeUDPDA A).step ((normalizeUDPDA A).step (.push2 q g, stkPop)) =
      (.finish q g, toPushSyms A t ++ stkPop) := by
    rw [hs2eq]
    rcases hp : toPushSyms A t with _ | ⟨x, _ | ⟨y, _ | ⟨z, l'⟩⟩⟩
    · simp only [pushAt2, pushAt1, hf, hp] at hp1 ⊢; exact hp1 stkPop
    · simp only [pushAt2, pushAt1, hf, hp] at hp1 ⊢; exact hp1 stkPop
    · simp only [pushAt2, pushAt1, hf, hp] at hp1 ⊢; exact hp1 (y :: stkPop)
    · rw [hp] at hlen; simp only [List.length_cons] at hlen; omega
  have h4 : (normalizeUDPDA A).step (.finish q g, toPushSyms A t ++ stkPop) =
      (.entry t.dst, toPushSyms A t ++ stkPop) := by unfold NormUDPDA.step normalizeUDPDA; simp [hf]
  have hs2state : ((normalizeUDPDA A).step (.push2 q g, stkPop)).1 = .push1 q g := by
    rw [hs2eq]; cases pushAt2 A q g <;> rfl
  refine ⟨by rw [NormUDPDA.run, NormUDPDA.run, NormUDPDA.run, NormUDPDA.run, NormUDPDA.run,
      h1, h23, h4], ?_, ?_, ?_, ?_⟩
  · change (if (normalizeUDPDA A).readsA (.entry q) then 1 else 0) +
      ((if (normalizeUDPDA A).readsA ((normalizeUDPDA A).step (.entry q, stk)).1 then 1 else 0) +
      ((if (normalizeUDPDA A).readsA ((normalizeUDPDA A).step
          ((normalizeUDPDA A).step (.entry q, stk))).1 then 1 else 0) +
      ((if (normalizeUDPDA A).readsA ((normalizeUDPDA A).step
          ((normalizeUDPDA A).step ((normalizeUDPDA A).step (.entry q, stk)))).1 then 1 else 0) +
      0))) = _
    rw [h1, hs2state, h23]; simp [normalizeUDPDA, hf]
  · change (normalizeUDPDA A).accept ((normalizeUDPDA A).step (.entry q, stk)).1 = false
    rw [h1]; rfl
  · change (normalizeUDPDA A).accept
      ((normalizeUDPDA A).step ((normalizeUDPDA A).step (.entry q, stk))).1 = false
    rw [h1, hs2state]; rfl
  · change (normalizeUDPDA A).accept ((normalizeUDPDA A).step
      ((normalizeUDPDA A).step ((normalizeUDPDA A).step (.entry q, stk)))).1 = false
    rw [h1, h23]; rfl

/-- Dead-end behavior of `(normalizeUDPDA A)` when `findTrans` returns `none`:
no step `k >= 1` from `(.entry q, stk)` can ever reach an accepting state. -/
theorem normalizeUDPDA_none_rejects {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) {q : Q} {stk : List Gamma} (hv : ValidStack A.bot stk)
    (hf : findTrans A q (stackTop A.bot stk).1 = none) (k : Nat) (hk : 1 <= k) :
    (normalizeUDPDA A).accept ((normalizeUDPDA A).run (.entry q, stk) k).1 = false := by
  cases k with
  | zero => omega
  | succ m =>
    have hstep : (normalizeUDPDA A).step (.entry q, stk) =
        (.sink, (stackTop A.bot stk).2) := by
      rw [NormUDPDA.step_pop_eq_stackTop (normalizeUDPDA A) (NormState.entry q) rfl hv.ne_nil]
      simp [normalizeUDPDA, hf]
    rw [NormUDPDA.run, hstep, normalizeUDPDA_sink_run]
    rfl

-- Forward simulation of `UnaryPDA.Steps` into `normalizeUDPDA`.
private theorem normalizeUDPDA_of_steps_aux {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) {c1 c2 : Prod Q (List Gamma)} {n : Nat}
    (hv : ValidStack A.bot c1.2) (hs : A.Steps c1 n c2) :
    Exists (fun k : Nat =>
      (normalizeUDPDA A).readCount (.entry c1.1, c1.2) k = n /\
      (normalizeUDPDA A).run (.entry c1.1, c1.2) k = (.entry c2.1, c2.2)) := by
  induction hs with
  | refl _ => exact ⟨0, rfl, rfl⟩
  | @step ca cb cc b m hstep hrest ih =>
    rcases ca with ⟨qa, stka⟩
    rcases cb with ⟨qb, stkb⟩
    obtain ⟨t, hf, rfl, rfl, rfl⟩ := findTrans_of_step A hdet hv hstep
    have hv' := A.step_preserves_validStack hv hstep
    obtain ⟨k, hk, hrun⟩ := ih hv'
    have h4 := normalizeUDPDA_four_steps A hv hf
    refine ⟨4 + k, ?_, ?_⟩
    · rw [NormUDPDA.readCount_add, h4.1, h4.2.1, hk, Nat.add_comm]
    · rw [NormUDPDA.run_add, h4.1, hrun]

/-- Forward simulation of `UnaryPDA.Steps` into `normalizeUDPDA`. -/
theorem normalizeUDPDA_of_steps {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) {q q' : Q} {stk stk' : List Gamma}
    (hv : ValidStack A.bot stk) {n : Nat} (hs : A.Steps (q, stk) n (q', stk')) :
    Exists (fun k : Nat =>
      (normalizeUDPDA A).readCount (.entry q, stk) k = n /\
      (normalizeUDPDA A).run (.entry q, stk) k = (.entry q', stk')) :=
  normalizeUDPDA_of_steps_aux A hdet hv hs

/-- Backward simulation from `normalizeUDPDA` to `UnaryPDA.Steps`. -/
theorem steps_of_normalizeUDPDA {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) :
    forall (k : Nat) (q : Q) (stk : List Gamma) (qf : NormState Q Gamma) (stkf : List Gamma),
      ValidStack A.bot stk ->
      (normalizeUDPDA A).run (.entry q, stk) k = (qf, stkf) ->
      (normalizeUDPDA A).accept qf = true ->
      Exists (fun q'' => qf = .entry q'' /\ A.accept q'' = true /\
        A.Steps (q, stk) ((normalizeUDPDA A).readCount (.entry q, stk) k) (q'', stkf)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q stk qf stkf hv hrun hacc
    cases k with
    | zero =>
      simp only [NormUDPDA.run, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun; exact ⟨q, rfl, hacc, UnaryPDA.Steps.refl (q, stk)⟩
    | succ m =>
      cases hf : findTrans A q (stackTop A.bot stk).1 with
      | none =>
        have hrej := normalizeUDPDA_none_rejects A hv hf (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        rw [hrun, hacc] at hrej; cases hrej
      | some t =>
        have h4 := normalizeUDPDA_four_steps A hv hf
        have hge4 : 4 <= m + 1 := by
          rcases m with _ | _ | _ | m'
          · rw [hrun] at h4; simp only [hacc] at h4; cases h4.2.2.1
          · rw [hrun] at h4; simp only [hacc] at h4; cases h4.2.2.2.1
          · rw [hrun] at h4; simp only [hacc] at h4; cases h4.2.2.2.2
          · omega
        have hsplit : m + 1 = 4 + (m + 1 - 4) := by omega
        rw [hsplit, NormUDPDA.run_add, h4.1] at hrun
        have hstep1 := step_of_findTrans A hv hf
        obtain ⟨q'', hqf, hacc'', hrest⟩ := ih (m + 1 - 4) (by omega) t.dst
          (toPushSyms A t ++ (stackTop A.bot stk).2) qf stkf (A.step_preserves_validStack hv hstep1)
          hrun hacc
        refine ⟨q'', hqf, hacc'', ?_⟩
        rw [hsplit, NormUDPDA.readCount_add, h4.1, h4.2.1, Nat.add_comm]
        exact UnaryPDA.Steps.step hstep1 hrest

/-- Exact language equivalence for `Claim 1`: `(normalizeUDPDA A).Accepts n <-> A.Accepts n`. -/
theorem claim1_normalize_udpda_accepts {Q Gamma : Type} [DecidableEq Q] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) (n : Nat) :
    (normalizeUDPDA A).Accepts n <-> A.Accepts n := by
  constructor
  · rintro ⟨k, hk, hacc⟩
    obtain ⟨q'', _, hacc'', hsteps⟩ := steps_of_normalizeUDPDA A k A.start [A.bot]
      ((normalizeUDPDA A).run (.entry A.start, [A.bot]) k).1
      ((normalizeUDPDA A).run (.entry A.start, [A.bot]) k).2
      (validStack_bot A.bot) rfl hacc
    exact ⟨q'', _, (show (normalizeUDPDA A).readCount (.entry A.start, [A.bot]) k = n from hk) ▸
      hsteps, hacc''⟩
  · rintro ⟨qf, stk, hsteps, hacc⟩
    obtain ⟨k, hk, hrun⟩ := normalizeUDPDA_of_steps A hdet (validStack_bot A.bot) hsteps
    refine ⟨k, hk, ?_⟩
    change (normalizeUDPDA A).accept ((normalizeUDPDA A).run (.entry A.start, [A.bot]) k).1 = true
    rw [hrun]; exact hacc

/-- **Claim 1 (Linear-Size Normal Form, Section 4.2):** Any deterministic unary pushdown
automaton `A` of size `m = |Q| * |Gamma|` converts into an equivalent `NormUDPDA` with at most
`4 * m + 1 = O(m)` control states over the same stack alphabet `Gamma`. -/
theorem claim1_normalize_udpda {Q Gamma : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
    (A : UnaryPDA Q Gamma) (hdet : IsUDPDA A) :
    Exists (fun Q' : Type => Exists (fun (_ : Fintype Q') => Exists (fun (_ : DecidableEq Q') =>
      Exists (fun N : NormUDPDA Q' Gamma =>
        Fintype.card Q' <= 4 * pdaSize A + 1 /\
        N.bot = A.bot /\
        (forall n, N.Accepts n <-> A.Accepts n))))) :=
  ⟨NormState Q Gamma, inferInstance, inferInstance, normalizeUDPDA A,
    card_normState_le A.bot, rfl, claim1_normalize_udpda_accepts A hdet⟩

/-! ## Section 3: Transcripts, Non-Empty SLP Wrappers (`OptVar`), and `IndicatorPair` -/

/-- Transcript alphabet `{a, f}` recording input consumption (`a`) and final-state visits (`f`). -/
inductive HistSym where
  | a
  | f
  deriving DecidableEq, Repr

/-- A non-empty Chomsky-normal-form SLP paired with a designated valid root variable index. -/
structure RootedSLP (α : Type) where
  -- Underlying acyclic CNF straight-line program.
  slp : SLP α
  -- Designated axiom variable index.
  root : Nat
  -- Proof that the root variable index is in bounds (`=> 1 <= |eval|`).
  root_lt : root < slp.size

/-- Expanded string generated by a `RootedSLP`. -/
def RootedSLP.eval {α : Type} (P : RootedSLP α) : List α :=
  P.slp.evalVar P.root

/-- Number of rules in the underlying SLP. -/
def RootedSLP.size {α : Type} (P : RootedSLP α) : Nat :=
  P.slp.size

/-- Every `RootedSLP` generates a non-empty string (`1 <= P.eval.length`). -/
theorem RootedSLP.length_pos {α : Type} (P : RootedSLP α) : 1 <= P.eval.length := by
  unfold RootedSLP.eval
  rw [P.slp.evalVar_length_eq_varLen]
  exact P.slp.varLen_pos P.root_lt

/-- Nullable SLP variable wrapper over non-empty `GJL21.SLP`: `none` denotes the empty string
and `some i` denotes `G.evalVar i`. -/
abbrev OptVar : Type := Option Nat

/-- Validity invariant for an `OptVar` inside `G`: `some i` must satisfy `i < G.size`. -/
def OptVar.Valid {α : Type} (G : SLP α) : OptVar -> Prop
  | none => True
  | some i => i < G.size

/-- Expanded list of an `OptVar` in `G`. -/
def OptVar.eval {α : Type} (G : SLP α) : OptVar -> List α
  | none => []
  | some i => G.evalVar i

/-- `OptVar.Valid` is preserved along `SLP.Extends`. -/
theorem OptVar.Valid.extends {α : Type} {G1 G2 : SLP α} (hext : G1.Extends G2) :
    forall {v : OptVar}, OptVar.Valid G1 v -> OptVar.Valid G2 v
  | none, _ => trivial
  | some _, hi => Nat.lt_of_lt_of_le hi hext.size_le

/-- `OptVar.eval` is preserved along `SLP.Extends` for valid variables. -/
theorem OptVar.Extends.eval_eq {α : Type} {G1 G2 : SLP α} (hext : G1.Extends G2) :
    forall {v : OptVar}, OptVar.Valid G1 v -> OptVar.eval G2 v = OptVar.eval G1 v
  | none, _ => rfl
  | some _, hi => hext.evalVar_eq hi

/-- Append a terminal rule to `G` returning an `OptVar` (`some id`). -/
def optTerm {α : Type} (G : SLP α) (x : α) : Prod (SLP α) OptVar :=
  let res := G.pushTerm x
  (res.1, some res.2)

/-- Specification for `optTerm`. -/
theorem optTerm_spec {α : Type} (G : SLP α) (x : α) :
    let res := optTerm G x
    G.Extends res.1 /\ res.1.size = G.size + 1 /\ OptVar.Valid res.1 res.2 /\
    OptVar.eval res.1 res.2 = [x] := by
  have hs := G.pushTerm_spec x
  have he := G.pushTerm_eval x
  exact ⟨hs.1, hs.2.1, hs.2.2.2.1, he.1⟩

/-- Concatenate two `OptVar`s inside `G`, allocating at most one `.concat` rule and
short-circuiting `none` (`epsilon`) identities without adding dead rules. -/
def optConcat {α : Type} (G : SLP α) (x y : OptVar)
    (hx : OptVar.Valid G x) (hy : OptVar.Valid G y) : Prod (SLP α) OptVar :=
  match x, y with
  | none, y => (G, y)
  | some i, none => (G, some i)
  | some i, some j =>
    let res := G.pushConcat i j hx hy
    (res.1, some res.2)

/-- Specification for `optConcat`: preserves `Extends`, increases size by at most `1`,
and evaluates to `OptVar.eval G x ++ OptVar.eval G y`. -/
theorem optConcat_spec {α : Type} (G : SLP α) (x y : OptVar)
    (hx : OptVar.Valid G x) (hy : OptVar.Valid G y) :
    let res := optConcat G x y hx hy
    G.Extends res.1 /\ res.1.size <= G.size + 1 /\ OptVar.Valid res.1 res.2 /\
    OptVar.eval res.1 res.2 = OptVar.eval G x ++ OptVar.eval G y := by
  cases x with
  | none =>
    exact ⟨SLP.Extends.refl G, Nat.le_succ _, hy, by simp [optConcat, OptVar.eval]⟩
  | some i =>
    cases y with
    | none =>
      exact ⟨SLP.Extends.refl G, Nat.le_succ _, hx, by simp [optConcat, OptVar.eval]⟩
    | some j =>
      have hs := G.pushConcat_spec i j hx hy
      have he := G.pushConcat_eval i j hx hy
      exact ⟨hs.1, Nat.le_of_eq hs.2.1, hs.2.2.2.1, he.1⟩

/-- An indicator pair `(P', P'')` over `Bool` representing an eventually periodic unary language
with characteristic sequence `eval(P') ++ (eval(P''))^omega` (Definition 1). -/
structure IndicatorPair where
  -- Prefix SLP.
  pref : RootedSLP Bool
  -- Period (lasso) SLP.
  loop : RootedSLP Bool

/-- Total size `|P'| + |P''|` of an indicator pair. -/
def IndicatorPair.size (ip : IndicatorPair) : Nat :=
  ip.pref.size + ip.loop.size

/-- Characteristic bit at unary length `n` defined by `ip`. -/
def IndicatorPair.charAt (ip : IndicatorPair) (n : Nat) : Bool :=
  if n < ip.pref.eval.length then
    ip.pref.eval[n]!
  else
    ip.loop.eval[(n - ip.pref.eval.length) % ip.loop.eval.length]!

/-- Propositional acceptance predicate `charAt ip n = true`. -/
def IndicatorPair.Accepts (ip : IndicatorPair) (n : Nat) : Prop :=
  ip.charAt n = true

/-- Helper building the `i`-th entry of the bottom-up `dropFirst` table over `G.rules`. -/
def dropFirstStep {α : Type} (Gorig : SLP α) (st : Prod (SLP α) (List OptVar))
    (i : Nat) : Prod (SLP α) (List OptVar) :=
  match Gorig.rules[i]? with
  | none => (st.1, st.2 ++ [none])
  | some (.term _) => (st.1, st.2 ++ [none])
  | some (.concat l r) =>
    if hl : l < st.2.length then
      match st.2[l]'hl with
      | none =>
        if _hr : r < st.1.size then (st.1, st.2 ++ [some r])
        else (st.1, st.2 ++ [none])
      | some dl =>
        if hdl : dl < st.1.size then
          if hr : r < st.1.size then
            let res := st.1.pushConcat dl r hdl hr
            (res.1, st.2 ++ [some res.2])
          else (st.1, st.2 ++ [none])
        else (st.1, st.2 ++ [none])
    else (st.1, st.2 ++ [none])

/-- Bottom-up loop computing `dropFirst` entries for indices `0 .. k - 1`. -/
def dropFirstLoop {α : Type} (Gorig : SLP α) : Nat -> Prod (SLP α) (List OptVar)
  | 0 => (Gorig, [])
  | k + 1 => dropFirstStep Gorig (dropFirstLoop Gorig k) k

/-- Length preservation of `dropFirstStep`: always appends one `OptVar`. -/
theorem dropFirstStep_length {α : Type} (Gorig : SLP α) (st : Prod (SLP α) (List OptVar))
    (i : Nat) : (dropFirstStep Gorig st i).2.length = st.2.length + 1 := by
  unfold dropFirstStep
  cases Gorig.rules[i]? with
  | none => simp
  | some rule =>
    cases rule with
    | term _ => simp
    | concat l r =>
      by_cases hl : l < st.2.length
      · simp only [hl, ↓reduceDIte]
        cases st.2[l]'hl with
        | none => by_cases hr : r < st.1.size <;> simp [hr]
        | some dl =>
          by_cases hdl : dl < st.1.size
          · by_cases hr : r < st.1.size <;> simp [hdl, hr]
          · simp [hdl]
      · simp [hl]

/-- Prefix preservation of `dropFirstStep`: earlier entries `j < st.2.length` are unchanged. -/
theorem dropFirstStep_getElem?_lt {α : Type} (Gorig : SLP α)
    (st : Prod (SLP α) (List OptVar)) (i j : Nat) (hj : j < st.2.length) :
    (dropFirstStep Gorig st i).2[j]? = st.2[j]? := by
  unfold dropFirstStep
  cases Gorig.rules[i]? with
  | none => exact List.getElem?_append_left hj
  | some rule =>
    cases rule with
    | term _ => exact List.getElem?_append_left hj
    | concat l r =>
      by_cases hl : l < st.2.length
      · simp only [hl, ↓reduceDIte]
        cases st.2[l]'hl with
        | none =>
          by_cases hr : r < st.1.size <;> simp [hr, List.getElem?_append_left hj]
        | some dl =>
          by_cases hdl : dl < st.1.size
          · by_cases hr : r < st.1.size <;> simp [hdl, hr, List.getElem?_append_left hj]
          · simp [hdl, List.getElem?_append_left hj]
      · simp [hl, List.getElem?_append_left hj]

/-- Invariant for `dropFirstLoop`: `Gorig` extends into `st.1`, `st.1.size <= Gorig.size + k`,
`st.2.length = k`, and every `j < k` has an `OptVar` entry evaluating to `(Gorig.evalVar j).tail`. -/
theorem dropFirstLoop_spec {α : Type} (Gorig : SLP α) :
    forall k : Nat, k <= Gorig.size ->
      Gorig.Extends (dropFirstLoop Gorig k).1 /\
      (dropFirstLoop Gorig k).1.size <= Gorig.size + k /\
      (dropFirstLoop Gorig k).2.length = k /\
      forall j, j < k -> Exists (fun v =>
        (dropFirstLoop Gorig k).2[j]? = some v /\
        OptVar.Valid (dropFirstLoop Gorig k).1 v /\
        OptVar.eval (dropFirstLoop Gorig k).1 v = (Gorig.evalVar j).tail) := by
  intro k hk
  induction k with
  | zero => exact ⟨SLP.Extends.refl Gorig, Nat.le_add_right _ 0, rfl, fun j hj => by omega⟩
  | succ m ih =>
    obtain ⟨hext, hsize, hlen, hvals⟩ := ih (Nat.le_of_succ_le hk)
    set st := dropFirstLoop Gorig m
    have hm : m < Gorig.size := hk
    cases hr : Gorig.rules[m]? with
    | none => exact False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hm)
    | some rule =>
      have hstep_base : st.1.Extends (dropFirstStep Gorig st m).1 /\
          (dropFirstStep Gorig st m).1.size <= st.1.size + 1 /\
          Exists (fun v => (dropFirstStep Gorig st m).2[m]? = some v /\
            OptVar.Valid (dropFirstStep Gorig st m).1 v /\
            OptVar.eval (dropFirstStep Gorig st m).1 v = (Gorig.evalVar m).tail) := by
        unfold dropFirstStep; rw [hr]
        cases rule with
        | term a =>
          exact ⟨SLP.Extends.refl st.1, Nat.le_succ _, none,
            by rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl,
            trivial, by rw [Gorig.evalVar_term hr]; rfl⟩
        | concat l r =>
          have hwf := Gorig.wf hr; dsimp only [SLPRule.ValidBelow] at hwf
          have hl : l < st.2.length := hlen.symm ▸ hwf.1
          have hr_lt : r < st.1.size := Nat.lt_of_lt_of_le (Nat.lt_trans hwf.2 hm) hext.size_le
          obtain ⟨vl, hvl_get, hvl, hel⟩ := hvals l hwf.1
          have hvl_eq : st.2[l]'hl = vl := Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans hvl_get)
          have hlen_l : 1 <= (Gorig.evalVar l).length :=
            (Gorig.evalVar_length_eq_varLen l).symm ▸ Gorig.varLen_pos (Nat.lt_trans hwf.1 hm)
          have htail_m : (Gorig.evalVar m).tail = (Gorig.evalVar l).tail ++ Gorig.evalVar r := by
            rw [Gorig.evalVar_concat hr]
            cases hgl : Gorig.evalVar l with | nil => rw [hgl] at hlen_l; cases hlen_l | cons _ _ => rfl
          simp only [hl, ↓reduceDIte, hvl_eq]
          cases vl with
          | none =>
            simp only [hr_lt, ↓reduceDIte]
            refine ⟨SLP.Extends.refl st.1, Nat.le_succ _, some r,
              by rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl, hr_lt, ?_⟩
            change st.1.evalVar r = _; simp only [OptVar.eval] at hel
            rw [hext.evalVar_eq (Nat.lt_trans hwf.2 hm), htail_m, <- hel, List.nil_append]
          | some dl =>
            have hdl_lt : dl < st.1.size := hvl; simp only [hdl_lt, hr_lt, ↓reduceDIte]
            have hps := st.1.pushConcat_spec dl r hdl_lt hr_lt
            have hpe := st.1.pushConcat_eval dl r hdl_lt hr_lt
            refine ⟨hps.1, Nat.le_of_eq hps.2.1, some (st.1.pushConcat dl r hdl_lt hr_lt).2,
              by rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl,
              hps.2.2.2.1, ?_⟩
            change (st.1.pushConcat dl r hdl_lt hr_lt).1.evalVar _ = _
            change st.1.evalVar dl = _ at hel
            rw [hpe.1, hel, hext.evalVar_eq (Nat.lt_trans hwf.2 hm), htail_m]
      change Gorig.Extends (dropFirstStep Gorig st m).1 /\
        (dropFirstStep Gorig st m).1.size <= Gorig.size + (m + 1) /\
        (dropFirstStep Gorig st m).2.length = m + 1 /\ _
      refine ⟨hext.trans hstep_base.1, by have := hstep_base.2.1; omega,
        by rw [dropFirstStep_length, hlen], fun j hj => ?_⟩
      by_cases hjm : j < m
      · obtain ⟨vj, hvj_get, hvj_val, hvj_eval⟩ := hvals j hjm
        refine ⟨vj, ?_, hvj_val.extends hstep_base.1, (OptVar.Extends.eval_eq hstep_base.1 hvj_val).trans hvj_eval⟩
        change (dropFirstStep Gorig st m).2[j]? = some vj
        rw [dropFirstStep_getElem?_lt Gorig st m j (by omega)]; exact hvj_get
      · have hjeq : j = m := by omega
        subst hjeq; exact hstep_base.2.2

/-- Drops the first symbol of any `RootedSLP α` of length `>= 2` in linear size `<= 2 * P.size`. -/
def dropFirstSLP {α : Type} (P : RootedSLP α) (hlen : 2 <= P.eval.length) :
    Subtype (fun Q : RootedSLP α => Q.size <= 2 * P.size /\ Q.eval = P.eval.tail) :=
  let st := dropFirstLoop P.slp P.slp.size
  let hspec := dropFirstLoop_spec P.slp P.slp.size (Nat.le_refl _)
  have hlen_st : P.root < st.2.length := by rw [hspec.2.2.1]; exact P.root_lt
  match hopt : st.2[P.root]? with
  | none =>
    False.elim (by have hget := List.getElem?_eq_getElem hlen_st; rw [hopt] at hget; cases hget)
  | some none =>
    False.elim (by
      obtain ⟨v, hv_get, _, hv_eval⟩ := hspec.2.2.2 P.root P.root_lt
      change st.2[P.root]? = some v at hv_get; rw [hopt] at hv_get
      injection hv_get with hveq; rw [<- hveq] at hv_eval
      change [] = P.eval.tail at hv_eval
      cases hpe : P.eval with
      | nil => rw [hpe] at hlen; simp at hlen
      | cons _ tl =>
        rw [hpe, List.length_cons] at hlen; rw [hpe] at hv_eval
        simp only [List.tail_cons] at hv_eval
        have htl : tl.length = 0 := by rw [<- hv_eval]; rfl
        omega)
  | some (some root') =>
    ⟨{ slp := st.1, root := root'
       root_lt := by
         obtain ⟨v, hv_get, hv_val, _⟩ := hspec.2.2.2 P.root P.root_lt
         change st.2[P.root]? = some v at hv_get; rw [hopt] at hv_get
         injection hv_get with hveq; rw [<- hveq] at hv_val; exact hv_val },
     by
       have hsize : st.1.size <= P.slp.size + P.slp.size := hspec.2.1
       change st.1.size <= 2 * P.slp.size; omega,
     by
       obtain ⟨v, hv_get, _, hv_eval⟩ := hspec.2.2.2 P.root P.root_lt
       change st.2[P.root]? = some v at hv_get; rw [hopt] at hv_get
       injection hv_get with hveq; rw [<- hveq] at hv_eval; exact hv_eval⟩

/-! ## Section 4: Linear-Size SLP-to-UDPDA Translation (`Lemma 1`, `Lemma 2`, Theorem 1(2)) -/

/-- A rule in a fanout-2 straight-line program with explicit Boolean return slots `Fin 2`. -/
inductive F2Rule (α : Type) where
  | term (sym : α)
  | unit (child : Nat) (slot : Bool)
  | concat (left : Nat) (sl : Bool) (right : Nat) (sr : Bool)
  deriving DecidableEq, Repr

/-- Acyclicity predicate for `F2Rule`: every child index is strictly smaller than `idx`. -/
def F2Rule.ValidBelow {α : Type} (r : F2Rule α) (idx : Nat) : Prop :=
  match r with
  | .term _ => True
  | .unit c _ => c < idx
  | .concat l _ r _ => l < idx /\ r < idx

/-- Acyclic fanout-2 SLP with unary identity nodes and unique `(node, slot)` caller slots. -/
structure F2SLP (α : Type) where
  -- Topologically ordered rules.
  rules : List (F2Rule α)
  -- Acyclicity invariant.
  wf : forall i (r : F2Rule α), rules[i]? = some r -> F2Rule.ValidBelow r i

/-- Evaluates variable `i` of `F` using explicit structural fuel. -/
def evalF2Fuel {α : Type} (rules : List (F2Rule α)) : Nat -> Nat -> List α
  | 0, _ => []
  | fuel + 1, i =>
    match rules[i]? with
    | some (.term a) => [a]
    | some (.unit c _) => evalF2Fuel rules fuel c
    | some (.concat l _ r _) => evalF2Fuel rules fuel l ++ evalF2Fuel rules fuel r
    | none => []

/-- Expanded string generated by variable `i` of `F : F2SLP α`. -/
def F2SLP.evalVar {α : Type} (F : F2SLP α) (i : Nat) : List α :=
  evalF2Fuel F.rules (i + 1) i

/-- Fuel invariance for `evalF2Fuel` on acyclic `F2SLP`s. -/
theorem F2SLP.evalF2Fuel_congr {α : Type} (F : F2SLP α) :
    forall (i f1 f2 : Nat), i < f1 -> i < f2 ->
      evalF2Fuel F.rules f1 i = evalF2Fuel F.rules f2 i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => exact False.elim (Nat.not_lt_zero i hf1)
    | succ f1' =>
      cases f2 with
      | zero => exact False.elim (Nat.not_lt_zero i hf2)
      | succ f2' =>
        unfold evalF2Fuel
        cases hr : F.rules[i]? with
        | none => rfl
        | some rule =>
          cases rule with
          | term _ => rfl
          | unit c _ =>
            have hwf := F.wf i (.unit c _) hr
            dsimp only [F2Rule.ValidBelow] at hwf
            exact ih c hwf f1' f2' (by omega) (by omega)
          | concat l _ r _ =>
            have hwf := F.wf i (.concat l _ r _) hr
            dsimp only [F2Rule.ValidBelow] at hwf
            simp only
            rw [ih l hwf.1 f1' f2' (by omega) (by omega),
              ih r hwf.2 f1' f2' (by omega) (by omega)]

/-- Unfolding lemma for `F2SLP.evalVar` on `.term`. -/
theorem F2SLP.evalVar_term {α : Type} (F : F2SLP α) {i : Nat} {a : α}
    (hr : F.rules[i]? = some (.term a)) : F.evalVar i = [a] := by
  unfold F2SLP.evalVar evalF2Fuel
  simp [hr]

/-- Unfolding lemma for `F2SLP.evalVar` on `.unit`. -/
theorem F2SLP.evalVar_unit {α : Type} (F : F2SLP α) {i c : Nat} {sc : Bool}
    (hr : F.rules[i]? = some (.unit c sc)) : F.evalVar i = F.evalVar c := by
  have hwf := F.wf i (.unit c sc) hr
  dsimp only [F2Rule.ValidBelow] at hwf
  unfold F2SLP.evalVar
  conv_lhs => unfold evalF2Fuel
  simp only [hr]
  exact F.evalF2Fuel_congr c i (c + 1) hwf (Nat.lt_succ_self c)

/-- Unfolding lemma for `F2SLP.evalVar` on `.concat`. -/
theorem F2SLP.evalVar_concat {α : Type} (F : F2SLP α) {i l r : Nat} {sl sr : Bool}
    (hr : F.rules[i]? = some (.concat l sl r sr)) :
    F.evalVar i = F.evalVar l ++ F.evalVar r := by
  have hwf := F.wf i (.concat l sl r sr) hr
  dsimp only [F2Rule.ValidBelow] at hwf
  unfold F2SLP.evalVar
  conv_lhs => unfold evalF2Fuel
  simp only [hr]
  rw [F.evalF2Fuel_congr l i (l + 1) hwf.1 (Nat.lt_succ_self l),
    F.evalF2Fuel_congr r i (r + 1) hwf.2 (Nat.lt_succ_self r)]

/-- Prefix extension relation on `F2SLP`. -/
def F2SLP.Extends {α : Type} (F1 F2 : F2SLP α) : Prop :=
  Exists (fun tail => F2.rules = F1.rules ++ tail)

/-- Extending an `F2SLP` preserves `evalVar` for all existing variables. -/
theorem F2SLP.Extends.evalVar_eq {α : Type} {F1 F2 : F2SLP α} (hext : F1.Extends F2) :
    forall {i : Nat}, i < F1.rules.length -> F2.evalVar i = F1.evalVar i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases hext with ⟨tail, htail⟩
    have hget : F2.rules[i]? = F1.rules[i]? := by rw [htail, List.getElem?_append_left hi]
    cases hr : F1.rules[i]? with
    | none => exact False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hi)
    | some rule =>
      cases rule with
      | term a => rw [F1.evalVar_term hr, F2.evalVar_term (hget.trans hr)]
      | unit c sc =>
        have hwf := F1.wf i (.unit c sc) hr
        dsimp only [F2Rule.ValidBelow] at hwf
        rw [F1.evalVar_unit hr, F2.evalVar_unit (hget.trans hr)]
        exact ih c hwf (Nat.lt_trans hwf hi)
      | concat l sl r sr =>
        have hwf := F1.wf i (.concat l sl r sr) hr
        dsimp only [F2Rule.ValidBelow] at hwf
        rw [F1.evalVar_concat hr, F2.evalVar_concat (hget.trans hr),
          ih l hwf.1 (Nat.lt_trans hwf.1 hi), ih r hwf.2 (Nat.lt_trans hwf.2 hi)]

/-- Caller site inside an `F2SLP`: either the sole child of a `.unit`, the left child of a
`.concat`, or the right child of a `.concat`. -/
inductive F2Caller where
  | unit (parent : Nat)
  | left (parent : Nat)
  | right (parent : Nat)
  deriving DecidableEq, Repr

/-- Predicate asserting that rule `u` references `(x, sx)` at the given `F2Caller` slot. -/
def F2SLP.UsesSlot {α : Type} (F : F2SLP α) (x : Nat) (sx : Bool) : F2Caller -> Prop
  | .unit u => Exists (fun rule => F.rules[u]? = some rule /\ rule = .unit x sx)
  | .left u => Exists (fun r => Exists (fun sr => F.rules[u]? = some (.concat x sx r sr)))
  | .right u => Exists (fun l => Exists (fun sl => F.rules[u]? = some (.concat l sl x sx)))

/-- Uniqueness of `(node, slot)` callers (`UniqueSlots F`): every `(x, sx)` is referenced
at most once across the entire `F2SLP`, enabling constant `3`-symbol stack coding. -/
def F2SLP.UniqueSlots {α : Type} (F : F2SLP α) : Prop :=
  forall x sx c1 c2, F.UsesSlot x sx c1 -> F.UsesSlot x sx c2 -> c1 = c2

/-- Appends one valid `F2Rule` to `F`. -/
def F2SLP.pushRule {α : Type} (F : F2SLP α) (rule : F2Rule α)
    (hwf : rule.ValidBelow F.rules.length) : Prod (F2SLP α) Nat :=
  let idx := F.rules.length
  let F' : F2SLP α :=
    { rules := F.rules ++ [rule]
      wf := by
        intro i r h
        by_cases hlt : i < F.rules.length
        · rw [List.getElem?_append_left hlt] at h
          exact F.wf i r h
        · rw [List.getElem?_append_right (by omega)] at h
          cases hsub : i - F.rules.length with
          | zero =>
            have hi : i = F.rules.length := by omega
            rw [hsub, List.getElem?_cons_zero] at h
            injection h with hr
            subst hr
            rw [hi]
            exact hwf
          | succ _ =>
            rw [hsub, List.getElem?_cons_succ] at h
            simp at h }
  (F', idx)

/-- Specification for `F2SLP.pushRule`. -/
theorem F2SLP.pushRule_spec {α : Type} (F : F2SLP α) (rule : F2Rule α)
    (hwf : rule.ValidBelow F.rules.length) :
    let res := F.pushRule rule hwf
    F.Extends res.1 /\ res.1.rules.length = F.rules.length + 1 /\ res.2 = F.rules.length /\
    res.2 < res.1.rules.length /\ res.1.rules[res.2]? = some rule /\
    (forall i, i < F.rules.length -> res.1.rules[i]? = F.rules[i]?) := by
  refine ⟨⟨[rule], rfl⟩, ?_, rfl, ?_, ?_, ?_⟩
  · simp [F2SLP.pushRule]
  · simp [F2SLP.pushRule]
  · simp [F2SLP.pushRule]
  · intro i hi
    exact List.getElem?_append_left hi

/-- Parent rule index of an `F2Caller`. -/
def F2Caller.parent : F2Caller -> Nat
  | .unit u => u
  | .left u => u
  | .right u => u

/-- Helper: in any `F2SLP`, every existing `UsesSlot` caller index is `< F.rules.length`. -/
theorem F2SLP.usesSlot_lt {α : Type} (F : F2SLP α) {x : Nat} {sx : Bool} {c : F2Caller}
    (h : F.UsesSlot x sx c) : c.parent < F.rules.length := by
  cases c with
  | unit u =>
    rcases h with ⟨rule, hr, _⟩
    have hnone : Ne F.rules[u]? none := by rw [hr]; simp
    exact (List.getElem?_eq_some_iff.mp (Option.ne_none_iff_exists'.mp hnone).choose_spec).1
  | left u =>
    rcases h with ⟨r, sr, hr⟩
    have hnone : Ne F.rules[u]? none := by rw [hr]; simp
    exact (List.getElem?_eq_some_iff.mp (Option.ne_none_iff_exists'.mp hnone).choose_spec).1
  | right u =>
    rcases h with ⟨l, sl, hr⟩
    have hnone : Ne F.rules[u]? none := by rw [hr]; simp
    exact (List.getElem?_eq_some_iff.mp (Option.ne_none_iff_exists'.mp hnone).choose_spec).1

/-- Helper: any existing `UsesSlot` target index `x` is `< F.rules.length`. -/
theorem F2SLP.usesSlot_target_lt {α : Type} (F : F2SLP α) {x : Nat} {sx : Bool} {c : F2Caller}
    (h : F.UsesSlot x sx c) : x < F.rules.length := by
  cases c with
  | unit u =>
    rcases h with ⟨rule, hr, heq⟩
    subst heq
    have hwf := F.wf u (.unit x sx) hr
    dsimp only [F2Rule.ValidBelow] at hwf
    have := F.usesSlot_lt (c := .unit u) ⟨_, hr, rfl⟩
    dsimp only [F2Caller.parent] at this
    omega
  | left u =>
    rcases h with ⟨r, sr, hr⟩
    have hwf := F.wf u (.concat x sx r sr) hr
    dsimp only [F2Rule.ValidBelow] at hwf
    have := F.usesSlot_lt (c := .left u) ⟨r, sr, hr⟩
    dsimp only [F2Caller.parent] at this
    omega
  | right u =>
    rcases h with ⟨l, sl, hr⟩
    have hwf := F.wf u (.concat l sl x sx) hr
    dsimp only [F2Rule.ValidBelow] at hwf
    have := F.usesSlot_lt (c := .right u) ⟨l, sl, hr⟩
    dsimp only [F2Caller.parent] at this
    omega

/-- Invariant-carrying state of the fanout-2 compiler after processing `k` rules of `G`. -/
structure Fanout2State {α : Type} (G : SLP α) (k : Nat) where
  -- Compiled fanout-2 SLP.
  f2 : F2SLP α
  -- Current active head index for each original variable `j < k`.
  heads : List Nat
  -- Exact length `k`.
  heads_len : heads.length = k
  -- All active heads are valid variables of `f2`.
  heads_lt : forall j (hj : j < k), heads[j]'(heads_len.symm ▸ hj) < f2.rules.length
  -- Distinctness of active heads.
  heads_inj : forall j1 j2 (h1 : j1 < k) (h2 : j2 < k),
    Ne j1 j2 -> Ne (heads[j1]'(heads_len.symm ▸ h1)) (heads[j2]'(heads_len.symm ▸ h2))
  -- Every active head evaluates to the original variable's string.
  heads_eval : forall j (hj : j < k),
    f2.evalVar (heads[j]'(heads_len.symm ▸ hj)) = G.evalVar j
  -- Every `(node, slot)` is referenced at most once in `f2`.
  unique_slots : f2.UniqueSlots
  -- Active heads have zero callers in `f2` on either slot.
  unused_heads : forall j (hj : j < k) sx c,
    Not (f2.UsesSlot (heads[j]'(heads_len.symm ▸ hj)) sx c)

/-- Initial empty `Fanout2State G 0`. -/
def fanout2Init {α : Type} (G : SLP α) : Fanout2State G 0 where
  f2 := { rules := [], wf := by intro i r h; simp at h }
  heads := []
  heads_len := rfl
  heads_lt := fun j hj => False.elim (Nat.not_lt_zero j hj)
  heads_inj := fun j1 _ h1 => False.elim (Nat.not_lt_zero j1 h1)
  heads_eval := fun j hj => False.elim (Nat.not_lt_zero j hj)
  unique_slots := fun x sx c1 _ h1 =>
    False.elim (Nat.not_lt_zero x (F2SLP.usesSlot_target_lt _ h1))
  unused_heads := fun j hj => False.elim (Nat.not_lt_zero j hj)

/-- Characterization of `UsesSlot` after `F2SLP.pushRule`. -/
theorem F2SLP.pushRule_usesSlot {α : Type} (F : F2SLP α) (rule : F2Rule α)
    (hwf : rule.ValidBelow F.rules.length) (x : Nat) (sx : Bool) (c : F2Caller) :
    (F.pushRule rule hwf).1.UsesSlot x sx c ->
      F.UsesSlot x sx c \/
      (c.parent = F.rules.length /\
        match c, rule with
        | .unit _, .unit y sy => y = x /\ sy = sx
        | .left _, .concat l sl _ _ => l = x /\ sl = sx
        | .right _, .concat _ _ r sr => r = x /\ sr = sx
        | _, _ => False) := by
  intro h
  have hspec := F.pushRule_spec rule hwf
  have hsplit : forall u, (F.pushRule rule hwf).1.rules[u]? = F.rules[u]? \/
      (u = F.rules.length /\ (F.pushRule rule hwf).1.rules[u]? = some rule) := by
    intro u
    by_cases hu : u < F.rules.length
    · exact Or.inl (hspec.2.2.2.2.2 u hu)
    · by_cases heq : u = F.rules.length
      · subst heq; exact Or.inr ⟨rfl, by rw [<- hspec.2.2.1, hspec.2.2.2.2.1]⟩
      · exact Or.inl (by
          rw [List.getElem?_eq_none (by rw [hspec.2.1]; omega), List.getElem?_eq_none (by omega)])
  cases c with
  | unit u =>
    rcases h with ⟨r0, hr0, rfl⟩
    rcases hsplit u with hpre | ⟨rfl, hnew⟩
    · exact Or.inl ⟨_, hpre ▸ hr0, rfl⟩
    · cases rule <;> simp [hnew] at hr0
      exact Or.inr ⟨rfl, hr0.1, hr0.2⟩
  | left u =>
    rcases h with ⟨r0, sr0, hr0⟩
    rcases hsplit u with hpre | ⟨rfl, hnew⟩
    · exact Or.inl ⟨r0, sr0, hpre ▸ hr0⟩
    · cases rule <;> simp [hnew] at hr0
      exact Or.inr ⟨rfl, hr0.1, hr0.2.1⟩
  | right u =>
    rcases h with ⟨l0, sl0, hr0⟩
    rcases hsplit u with hpre | ⟨rfl, hnew⟩
    · exact Or.inl ⟨l0, sl0, hpre ▸ hr0⟩
    · cases rule <;> simp [hnew] at hr0
      exact Or.inr ⟨rfl, hr0.2.2.1, hr0.2.2.2⟩

-- Helper for `List.set` at the same index under proof irrelevance.
private theorem set_getElem_self {α : Type} (xs : List α) (i : Nat) (v : α)
    (h : i < (xs.set i v).length) : (xs.set i v)[i]'h = v :=
  List.getElem_set_self (by simpa using h)

-- Helper for `List.set` at a distinct index under proof irrelevance.
private theorem set_getElem_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (h : j < (xs.set i v).length) (hne : Ne i j) :
    (xs.set i v)[j]'h = xs[j]'(by simpa using h) :=
  List.getElem_set_ne hne h

-- Helper for `List.append [v]` at an earlier index.
private theorem append_getElem_lt {α : Type} (xs : List α) (v : α) (j : Nat)
    (hj : j < xs.length) (h : j < (xs ++ [v]).length) :
    (xs ++ [v])[j]'h = xs[j]'hj :=
  List.getElem_append_left hj

-- Helper for `List.append [v]` at the last index.
private theorem append_getElem_self {α : Type} (xs : List α) (v : α)
    (h : xs.length < (xs ++ [v]).length) :
    (xs ++ [v])[xs.length]'h = v := by
  simp

/-- Consumes one copy of variable `i` on `slot = true` by returning `(oldHead, newState)`
where `newState` replaces `heads[i]` with a fresh `.unit oldHead false` node. -/
def fanout2AllocChild {α : Type} {G : SLP α} {k : Nat} (st : Fanout2State G k)
    (i : Nat) (hi : i < k) :
    Subtype (fun p : Prod (Fanout2State G k) Nat =>
      st.f2.Extends p.1.f2 /\ p.1.f2.rules.length = st.f2.rules.length + 1 /\
      p.2 < p.1.f2.rules.length /\ p.1.f2.evalVar p.2 = G.evalVar i /\
      (forall sx c, Not (p.1.f2.UsesSlot p.2 sx c) \/
        (sx = false /\ c = .unit st.f2.rules.length)) /\
      (forall j (hj : j < k), p.1.heads[j]'(p.1.heads_len.symm ▸ hj) < p.1.f2.rules.length) /\
      (forall j (hj : j < k), Ne (p.1.heads[j]'(p.1.heads_len.symm ▸ hj)) p.2)) :=
  let oldH := st.heads[i]'(st.heads_len.symm ▸ hi)
  have hold : oldH < st.f2.rules.length := st.heads_lt i hi
  let res := st.f2.pushRule (.unit oldH false) hold
  have hspec := st.f2.pushRule_spec (.unit oldH false) hold
  have hext : st.f2.Extends res.1 := hspec.1
  have hlen : (st.heads.set i res.2).length = k := by simp [st.heads_len]
  have hlt : forall j (hj : j < k),
      (st.heads.set i res.2)[j]'(hlen.symm ▸ hj) < res.1.rules.length := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [set_getElem_self]; exact hspec.2.2.2.1
    · rw [set_getElem_ne _ _ _ _ _ (Ne.symm hji)]; exact Nat.lt_trans (st.heads_lt j hj) (by rw [hspec.2.1]; omega)
  have hne : forall j (hj : j < k), Ne ((st.heads.set i res.2)[j]'(hlen.symm ▸ hj)) oldH := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [set_getElem_self, hspec.2.2.1]; exact Nat.ne_of_gt hold
    · rw [set_getElem_ne _ _ _ _ _ (Ne.symm hji)]; exact st.heads_inj j i hj hi hji
  have hunique : res.1.UniqueSlots := by
    intro x sx c1 c2 h1 h2
    rcases st.f2.pushRule_usesSlot (.unit oldH false) hold x sx c1 h1 with h1' | ⟨hp1, hm1⟩
    · rcases st.f2.pushRule_usesSlot (.unit oldH false) hold x sx c2 h2 with h2' | ⟨_, hm2⟩
      · exact st.unique_slots x sx c1 c2 h1' h2'
      · cases c2 <;> simp at hm2
        exact False.elim (st.unused_heads i hi sx c1 (show st.f2.UsesSlot oldH sx c1 from hm2.1 ▸ h1'))
    · rcases st.f2.pushRule_usesSlot (.unit oldH false) hold x sx c2 h2 with h2' | ⟨hp2, hm2⟩
      · cases c1 <;> simp at hm1
        exact False.elim (st.unused_heads i hi sx c2 (show st.f2.UsesSlot oldH sx c2 from hm1.1 ▸ h2'))
      · cases c1 <;> cases c2 <;> simp at hm1 hm2; exact congrArg F2Caller.unit (hp1.trans hp2.symm)
  have huslot : forall sx c, Not (res.1.UsesSlot oldH sx c) \/
      (sx = false /\ c = .unit st.f2.rules.length) := by
    intro sx c
    by_cases hc : sx = false /\ c = .unit st.f2.rules.length
    · exact Or.inr hc
    · left; intro huse
      rcases st.f2.pushRule_usesSlot (.unit oldH false) hold oldH sx c huse with h0 | ⟨hp, hm⟩
      · exact st.unused_heads i hi sx c h0
      · cases c <;> simp at hm; exact hc ⟨hm, congrArg F2Caller.unit hp⟩
  let st' : Fanout2State G k :=
    { f2 := res.1, heads := st.heads.set i res.2, heads_len := hlen, heads_lt := hlt
      heads_inj := by
        intro j1 j2 h1 h2 hne12
        by_cases hj1 : j1 = i
        · subst hj1
          have hne_g : Ne res.2 (st.heads[j2]'(st.heads_len.symm ▸ h2)) := by
            rw [hspec.2.2.1]; exact Nat.ne_of_gt (st.heads_lt j2 h2)
          simpa [set_getElem_self, set_getElem_ne _ _ _ _ _ hne12] using hne_g
        · by_cases hj2 : j2 = i
          · subst hj2
            have hne_g : Ne (st.heads[j1]'(st.heads_len.symm ▸ h1)) res.2 := by
              rw [hspec.2.2.1]; exact Nat.ne_of_lt (st.heads_lt j1 h1)
            simpa [set_getElem_ne _ _ _ _ _ hne12.symm, set_getElem_self] using hne_g
          · rw [set_getElem_ne _ _ _ _ _ (Ne.symm hj1), set_getElem_ne _ _ _ _ _ (Ne.symm hj2)]
            exact st.heads_inj j1 j2 h1 h2 hne12
      heads_eval := by
        intro j hj; by_cases hji : j = i
        · subst hji; rw [set_getElem_self, res.1.evalVar_unit hspec.2.2.2.2.1, hext.evalVar_eq hold]
          exact st.heads_eval j hj
        · rw [set_getElem_ne _ _ _ _ _ (Ne.symm hji), hext.evalVar_eq (st.heads_lt j hj)]
          exact st.heads_eval j hj
      unique_slots := hunique
      unused_heads := by
        intro j hj sx c huse
        rcases st.f2.pushRule_usesSlot (.unit oldH false) hold _ sx c huse with h0 | ⟨_, hm⟩
        · by_cases hji : j = i
          · subst hji; rw [set_getElem_self] at h0
            exact Nat.lt_irrefl _ (hspec.2.2.1 ▸ F2SLP.usesSlot_target_lt _ h0)
          · rw [set_getElem_ne _ _ _ _ _ (Ne.symm hji)] at h0; exact st.unused_heads j hj sx c h0
        · cases c <;> simp at hm
          by_cases hji : j = i
          · subst hji; rw [set_getElem_self, hspec.2.2.1] at hm; exact Nat.ne_of_lt hold hm.1
          · rw [set_getElem_ne _ _ _ _ _ (Ne.symm hji)] at hm; exact st.heads_inj j i hj hi hji hm.1.symm }
  ⟨(st', oldH), hext, hspec.2.1, Nat.lt_trans hold (by rw [hspec.2.1]; omega),
    (hext.evalVar_eq hold).trans (st.heads_eval i hi), huslot, hlt, hne⟩

/-- Appends one new head rule to a `Fanout2State G k`, yielding `Fanout2State G (k + 1)`. -/
def fanout2AppendHead {α : Type} {G : SLP α} {k : Nat} (st : Fanout2State G k)
    (rule : F2Rule α) (hwf : rule.ValidBelow st.f2.rules.length)
    (heval : (st.f2.pushRule rule hwf).1.evalVar (st.f2.pushRule rule hwf).2 = G.evalVar k)
    (hunique : (st.f2.pushRule rule hwf).1.UniqueSlots)
    (hunused : forall j (hj : j < k) sx c,
      Not ((st.f2.pushRule rule hwf).1.UsesSlot (st.heads[j]'(st.heads_len.symm ▸ hj)) sx c)) :
    Fanout2State G (k + 1) :=
  let res := st.f2.pushRule rule hwf
  have hspec := st.f2.pushRule_spec rule hwf
  have hlen : (st.heads ++ [res.2]).length = k + 1 := by simp [st.heads_len]
  { f2 := res.1, heads := st.heads ++ [res.2], heads_len := hlen
    heads_lt := by
      intro j hj
      by_cases hjk : j < k
      · rw [append_getElem_lt _ _ _ (st.heads_len.symm ▸ hjk)]
        exact Nat.lt_trans (st.heads_lt j hjk) (by rw [hspec.2.1]; omega)
      · have hjeq : j = k := by omega
        subst j
        simpa [st.heads_len] using hspec.2.2.2.1
    heads_inj := by
      intro j1 j2 h1 h2 hne
      have hidx : forall h, (st.heads ++ [res.2])[k]'h = res.2 := fun _ => by simp [st.heads_len]
      by_cases h1k : j1 < k <;> by_cases h2k : j2 < k
      · rw [append_getElem_lt _ _ _ (st.heads_len.symm ▸ h1k),
          append_getElem_lt _ _ _ (st.heads_len.symm ▸ h2k)]
        exact st.heads_inj j1 j2 h1k h2k hne
      · have hj2 : j2 = k := by omega
        subst j2
        have hlt_j1 : Ne (st.heads[j1]'(st.heads_len.symm ▸ h1k)) res.2 := by
          rw [hspec.2.2.1]; exact Nat.ne_of_lt (st.heads_lt j1 h1k)
        simpa [append_getElem_lt _ _ _ (st.heads_len.symm ▸ h1k), hidx] using hlt_j1
      · have hj1 : j1 = k := by omega
        subst j1
        have hgt_j2 : Ne res.2 (st.heads[j2]'(st.heads_len.symm ▸ h2k)) := by
          rw [hspec.2.2.1]; exact Nat.ne_of_gt (st.heads_lt j2 h2k)
        simpa [append_getElem_lt _ _ _ (st.heads_len.symm ▸ h2k), hidx] using hgt_j2
      · omega
    heads_eval := by
      intro j hj
      by_cases hjk : j < k
      · rw [append_getElem_lt _ _ _ (st.heads_len.symm ▸ hjk), hspec.1.evalVar_eq (st.heads_lt j hjk)]
        exact st.heads_eval j hjk
      · have hjeq : j = k := by omega
        subst j; simpa [st.heads_len] using heval
    unique_slots := hunique
    unused_heads := by
      intro j hj sx c huse
      by_cases hjk : j < k
      · rw [append_getElem_lt _ _ _ (st.heads_len.symm ▸ hjk)] at huse; exact hunused j hjk sx c huse
      · have hjeq : j = k := by omega
        subst j
        have hidx : (st.heads ++ [res.2])[k]'(hlen.symm ▸ hj) = res.2 := by simp [st.heads_len]
        rw [hidx] at huse
        rcases st.f2.pushRule_usesSlot rule hwf _ sx c huse with h0 | ⟨_, hm⟩
        · exact Nat.lt_irrefl _ (hspec.2.2.1 ▸ F2SLP.usesSlot_target_lt _ h0)
        · rw [hspec.2.2.1] at hm
          cases c <;> cases rule <;> simp only [F2Rule.ValidBelow] at hwf hm <;>
            first | exact False.elim hm | (rw [hm.1] at hwf; omega) }

/-- Advances `Fanout2State` by compiling rule `k` of `G` (adding `<= 3` rules). -/
def fanout2Step {α : Type} (G : SLP α) (k : Nat) (hk : k < G.size)
    (st : Fanout2State G k) :
    Subtype (fun st' : Fanout2State G (k + 1) =>
      st'.f2.rules.length <= st.f2.rules.length + 3) :=
  match hr : G.rules[k]? with
  | none => False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hk)
  | some (.term a) =>
    let hspec := st.f2.pushRule_spec (.term a) trivial
    ⟨fanout2AppendHead st (.term a) trivial
      (by rw [(st.f2.pushRule (.term a) trivial).1.evalVar_term hspec.2.2.2.2.1, G.evalVar_term hr])
      (fun x sx c1 c2 h1 h2 => by
        rcases st.f2.pushRule_usesSlot (.term a) trivial x sx c1 h1 with h1' | ⟨_, hm⟩
        · rcases st.f2.pushRule_usesSlot (.term a) trivial x sx c2 h2 with h2' | ⟨_, hm2⟩
          · exact st.unique_slots x sx c1 c2 h1' h2'
          · cases c2 <;> cases hm2
        · cases c1 <;> cases hm)
      (fun j hj sx c huse => by
        rcases st.f2.pushRule_usesSlot (.term a) trivial _ sx c huse with h0 | ⟨_, hm⟩
        · exact st.unused_heads j hj sx c h0
        · cases c <;> cases hm),
      by change (st.f2.pushRule (.term a) trivial).1.rules.length <= st.f2.rules.length + 3; rw [hspec.2.1]; omega⟩
  | some (.concat l r) =>
    let hwf : l < k /\ r < k := G.wf hr
    let p1 := fanout2AllocChild st l hwf.1; let st1 := p1.1.1; let c1 := p1.1.2
    let p2 := fanout2AllocChild st1 r hwf.2; let st2 := p2.1.1; let c2 := p2.1.2
    have hext12 : st1.f2.Extends st2.f2 := p2.2.1
    have hc1_lt : c1 < st2.f2.rules.length := by
      have hc1 : c1 < st1.f2.rules.length := p1.2.2.2.1
      have hlen12 : st2.f2.rules.length = st1.f2.rules.length + 1 := p2.2.2.1
      omega
    have hc2_lt : c2 < st2.f2.rules.length := p2.2.2.2.1
    have hne12 : Ne c1 c2 := Ne.symm (p1.2.2.2.2.2.2.2 r hwf.2)
    have hspec := st2.f2.pushRule_spec (.concat c1 true c2 true) ⟨hc1_lt, hc2_lt⟩
    have hc1_unused : forall c, Not (st2.f2.UsesSlot c1 true c) := fun c huse => by
      rcases st1.f2.pushRule_usesSlot (.unit (st1.heads[r]'(st1.heads_len.symm ▸ hwf.2)) false)
        (st1.heads_lt r hwf.2) c1 true c huse with h0 | ⟨_, hm⟩
      · exact (p1.2.2.2.2.2.1 true c).elim (fun hno => hno h0) (fun hf' => by cases hf'.1)
      · cases c <;> simp at hm
    have hc2_unused : forall c, Not (st2.f2.UsesSlot c2 true c) := fun c huse =>
      (p2.2.2.2.2.2.1 true c).elim (fun hno => hno huse) (fun hf' => by cases hf'.1)
    let st' := fanout2AppendHead st2 (.concat c1 true c2 true) ⟨hc1_lt, hc2_lt⟩
      (by rw [(st2.f2.pushRule (.concat c1 true c2 true) ⟨hc1_lt, hc2_lt⟩).1.evalVar_concat hspec.2.2.2.2.1,
        hspec.1.evalVar_eq hc1_lt, hspec.1.evalVar_eq hc2_lt, hext12.evalVar_eq p1.2.2.2.1,
        p1.2.2.2.2.1, p2.2.2.2.2.1, G.evalVar_concat hr])
      (fun x sx cl1 cl2 h1 h2 => by
        rcases st2.f2.pushRule_usesSlot (.concat c1 true c2 true) ⟨hc1_lt, hc2_lt⟩ x sx cl1 h1 with h1' | ⟨hp1, hm1⟩
        · rcases st2.f2.pushRule_usesSlot (.concat c1 true c2 true) ⟨hc1_lt, hc2_lt⟩ x sx cl2 h2 with h2' | ⟨_, hm2⟩
          · exact st2.unique_slots x sx cl1 cl2 h1' h2'
          · cases cl2 <;> simp at hm2 <;> [exact False.elim (hc1_unused cl1 (hm2.1 ▸ hm2.2 ▸ h1'));
              exact False.elim (hc2_unused cl1 (hm2.1 ▸ hm2.2 ▸ h1'))]
        · rcases st2.f2.pushRule_usesSlot (.concat c1 true c2 true) ⟨hc1_lt, hc2_lt⟩ x sx cl2 h2 with h2' | ⟨hp2, hm2⟩
          · cases cl1 <;> simp at hm1 <;> [exact False.elim (hc1_unused cl2 (hm1.1 ▸ hm1.2 ▸ h2'));
              exact False.elim (hc2_unused cl2 (hm1.1 ▸ hm1.2 ▸ h2'))]
          · cases cl1 <;> cases cl2 <;> simp at hm1 hm2
            · exact congrArg F2Caller.left (hp1.trans hp2.symm)
            · exact False.elim (hne12 (hm1.1.trans hm2.1.symm))
            · exact False.elim (hne12 (hm2.1.trans hm1.1.symm))
            · exact congrArg F2Caller.right (hp1.trans hp2.symm))
      (fun j hj sx c huse => by
        rcases st2.f2.pushRule_usesSlot (.concat c1 true c2 true) ⟨hc1_lt, hc2_lt⟩ _ sx c huse with h0 | ⟨_, hm⟩
        · exact st2.unused_heads j hj sx c h0
        · cases c <;> simp at hm
          · by_cases hjr : j = r
            · subst hjr
              have hs2 : st2.heads[j]'(st2.heads_len.symm ▸ hj) = st1.f2.rules.length := by
                simp [st2, p2, fanout2AllocChild, F2SLP.pushRule]
              exact Nat.ne_of_gt (hs2 ▸ p1.2.2.2.1) hm.1.symm
            · have hs2 := set_getElem_ne st1.heads r j _ (st2.heads_len.symm ▸ hj) (Ne.symm hjr)
              exact p1.2.2.2.2.2.2.2 j hj (hs2 ▸ hm.1.symm)
          · exact p2.2.2.2.2.2.2.2 j hj hm.1.symm)
    ⟨st', by
      have hs1 : st1.f2.rules.length = st.f2.rules.length + 1 := p1.2.2.1
      have hs2 : st2.f2.rules.length = st1.f2.rules.length + 1 := p2.2.2.1
      have hs3 : st'.f2.rules.length = st2.f2.rules.length + 1 := hspec.2.1; omega⟩

/-- Loops `fanout2Step` over indices `0 .. k - 1`. -/
def fanout2Loop {α : Type} (G : SLP α) :
    forall (k : Nat), k <= G.size ->
      Subtype (fun st : Fanout2State G k => st.f2.rules.length <= 3 * k)
  | 0, _ => ⟨fanout2Init G, Nat.le_refl 0⟩
  | k + 1, hk =>
    let prev := fanout2Loop G k (Nat.le_of_succ_le hk)
    let next := fanout2Step G k hk prev.1
    ⟨next.1, Nat.le_trans next.2 (by have := prev.2; omega)⟩

/-- Compiles any `RootedSLP α` of size `m` into an equivalent fanout-2 `F2SLP α` of size
`<= 3 * m` satisfying `UniqueSlots`. -/
def toFanout2SLP {α : Type} (P : RootedSLP α) :
    Subtype (fun p : Prod (F2SLP α) Nat =>
      p.1.rules.length <= 3 * P.size /\ p.2 < p.1.rules.length /\
      p.1.evalVar p.2 = P.eval /\ p.1.UniqueSlots) :=
  let st := fanout2Loop P.slp P.slp.size (Nat.le_refl _)
  let root' := st.1.heads[P.root]'(st.1.heads_len.symm ▸ P.root_lt)
  ⟨(st.1.f2, root'), st.2, st.1.heads_lt P.root P.root_lt,
    st.1.heads_eval P.root P.root_lt, st.1.unique_slots⟩

/-- Raw transition-count step relation tracking total moves `t` and unary inputs `n`. -/
inductive UnaryPDA.StepsT {Q Gamma : Type} (A : UnaryPDA Q Gamma) :
    Prod Q (List Gamma) -> Nat -> Nat -> Prod Q (List Gamma) -> Prop where
  | refl (c : Prod Q (List Gamma)) : StepsT A c 0 0 c
  | step {c1 c2 c3 : Prod Q (List Gamma)} {b : Bool} {t n : Nat} :
      A.Step c1 b c2 -> StepsT A c2 t n c3 ->
      StepsT A c1 (t + 1) (n + if b then 1 else 0) c3

/-- Forgets raw transition count from `StepsT` to obtain `UnaryPDA.Steps`. -/
theorem UnaryPDA.StepsT.toSteps {Q Gamma : Type} {A : UnaryPDA Q Gamma}
    {c1 c2 : Prod Q (List Gamma)} {t n : Nat} (h : A.StepsT c1 t n c2) :
    A.Steps c1 n c2 := by
  induction h with
  | refl c => exact UnaryPDA.Steps.refl c
  | step hs _ ih => exact UnaryPDA.Steps.step hs ih

/-- Every `UnaryPDA.Steps` derivation lifts to `UnaryPDA.StepsT` for some raw step count `t`. -/
theorem UnaryPDA.Steps.toStepsT {Q Gamma : Type} {A : UnaryPDA Q Gamma}
    {c1 c2 : Prod Q (List Gamma)} {n : Nat} (h : A.Steps c1 n c2) :
    Exists (fun t => A.StepsT c1 t n c2) := by
  induction h with
  | refl c => exact ⟨0, UnaryPDA.StepsT.refl c⟩
  | step hs _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t + 1, UnaryPDA.StepsT.step hs ht⟩

/-- Concatenating two `StepsT` derivations adds both raw transition counts and unary lengths. -/
theorem UnaryPDA.StepsT.trans {Q Gamma : Type} {A : UnaryPDA Q Gamma}
    {c1 c2 c3 : Prod Q (List Gamma)} {t1 t2 n1 n2 : Nat}
    (h1 : A.StepsT c1 t1 n1 c2) (h2 : A.StepsT c2 t2 n2 c3) :
    A.StepsT c1 (t1 + t2) (n1 + n2) c3 := by
  induction h1 with
  | refl _ => rw [Nat.zero_add, Nat.zero_add]; exact h2
  | @step ca cb cc b m1 k1 hs _ ih =>
    have ht : (m1 + 1) + t2 = (m1 + t2) + 1 := by omega
    have hn : (k1 + if b then 1 else 0) + n2 = (k1 + n2) + if b then 1 else 0 := by omega
    rw [ht, hn]
    exact UnaryPDA.StepsT.step hs (ih h2)

/-- Splits a `StepsT` derivation of length `t1 + t2` at exact intermediate step `t1`. -/
theorem UnaryPDA.StepsT.split {Q Gamma : Type} {A : UnaryPDA Q Gamma} :
    forall (t1 t2 : Nat) {c0 c2 : Prod Q (List Gamma)} {n : Nat},
      A.StepsT c0 (t1 + t2) n c2 ->
      Exists (fun n1 => Exists (fun n2 => Exists (fun c1 =>
        n = n1 + n2 /\ A.StepsT c0 t1 n1 c1 /\ A.StepsT c1 t2 n2 c2)))
  | 0, _, c0, _, n, h =>
    ⟨0, n, c0, (Nat.zero_add n).symm, UnaryPDA.StepsT.refl c0, by simpa [Nat.zero_add] using h⟩
  | m + 1, t2, c0, c2, n, h => by
    rw [show (m + 1) + t2 = (m + t2) + 1 from by omega] at h
    cases h with
    | @step _ cm _ b _ nrest hs hrest =>
      obtain ⟨n1, n2, c1, hn, h1, h2⟩ := UnaryPDA.StepsT.split m t2 hrest
      exact ⟨n1 + if b then 1 else 0, n2, c1, by omega, UnaryPDA.StepsT.step hs h1, h2⟩

/-- Determinism of `StepsT` on any `UDPDA` starting from a valid stack. -/
theorem IsUDPDA.stepsT_det {Q Gamma : Type} {A : UnaryPDA Q Gamma} (hdet : IsUDPDA A)
    {c0 c1 c2 : Prod Q (List Gamma)} {t n1 n2 : Nat} (hv : ValidStack A.bot c0.2)
    (h1 : A.StepsT c0 t n1 c1) (h2 : A.StepsT c0 t n2 c2) : n1 = n2 /\ c1 = c2 := by
  induction h1 generalizing n2 c2 with
  | refl _ => cases h2; exact ⟨rfl, rfl⟩
  | @step ca cb cc b1 m1 k1 hs1 hrest1 ih =>
    cases h2 with
    | @step _ cb2 _ b2 _ k2 hs2 hrest2 =>
      obtain ⟨rfl, rfl⟩ := hdet.step_unique hv hs1 hs2
      obtain ⟨hk, hcfg⟩ := ih (A.step_preserves_validStack hv hs1) hrest2
      exact ⟨by omega, hcfg⟩

/-- Control states `{Done} union (Fin n x Fin 3)` for fanout-2 SLP simulation. -/
abbrev F2PDAState (n : Nat) : Type := Option (Prod (Fin n) (Fin 3))

/-- Exact control-state cardinality `3 * n + 1` for `F2PDAState n`. -/
theorem card_f2PDAState (n : Nat) : Fintype.card (F2PDAState n) = 3 * n + 1 := by
  simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

private theorem findSome?_exists {α β : Type} (f : α -> Option β) :
    forall (xs : List α) (b : β), xs.findSome? f = some b ->
      Exists (fun a => Membership.mem xs a /\ f a = some b)
  | [], _, h => by simp at h
  | a :: as, b, h => by
    unfold List.findSome? at h; cases hf : f a with
    | some v => simp [hf] at h; subst h; exact ⟨a, List.mem_cons_self, hf⟩
    | none => simp [hf] at h; obtain ⟨a', hm, ha'⟩ := findSome?_exists f as b h
              exact ⟨a', List.mem_cons_of_mem _ hm, ha'⟩

private theorem findSome?_isSome {α β : Type} (f : α -> Option β) :
    forall (xs : List α) (a : α), Membership.mem xs a -> (f a).isSome = true ->
      Exists (fun b => xs.findSome? f = some b)
  | [], _, hm, _ => by simp at hm
  | x :: xs, a, hm, hsome => by
    unfold List.findSome?; cases hf : f x with
    | some v => exact ⟨v, rfl⟩
    | none =>
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hf] at hsome; cases hsome
      · exact findSome?_isSome f xs a hm' hsome

/-- Inspects rule `u` in `F` to see whether `(x, sx)` is called at `.unit u`, `.left u`,
or `.right u`. -/
def callerAt? {α : Type} (F : F2SLP α) (x : Nat) (sx : Bool) (u : Nat) : Option F2Caller :=
  match F.rules[u]? with
  | some (.unit x' sx') => if x' = x /\ sx' = sx then some (.unit u) else none
  | some (.concat l sl r sr) =>
    if l = x /\ sl = sx then some (.left u)
    else if r = x /\ sr = sx then some (.right u)
    else none
  | _ => none

/-- Decidable caller lookup `(x, sx) |-> caller` across `F.rules`. -/
def findF2Caller? {α : Type} (F : F2SLP α) (x : Nat) (sx : Bool) : Option F2Caller :=
  (List.range F.rules.length).findSome? (callerAt? F x sx)

/-- Soundness of `callerAt?`: `callerAt? F x sx u = some c` implies `F.UsesSlot x sx c`. -/
theorem callerAt?_usesSlot {α : Type} (F : F2SLP α) {x : Nat} {sx : Bool} {u : Nat}
    {c : F2Caller} (h : callerAt? F x sx u = some c) : F.UsesSlot x sx c := by
  unfold callerAt? at h
  cases hr : F.rules[u]? with
  | none => simp [hr] at h
  | some rule =>
    cases rule with
    | term _ => simp [hr] at h
    | unit x' sx' =>
      simp only [hr] at h
      by_cases hc : x' = x /\ sx' = sx
      · simp [hc] at h; subst h; exact ⟨.unit x sx, hr.trans (by simp [hc]), rfl⟩
      · simp [hc] at h
    | concat l sl r sr =>
      simp only [hr] at h
      by_cases hc1 : l = x /\ sl = sx
      · simp [hc1] at h; subst h; exact ⟨r, sr, hr.trans (by simp [hc1])⟩
      · by_cases hc2 : r = x /\ sr = sx
        · simp [hc1, hc2] at h; subst h; exact ⟨l, sl, hr.trans (by simp [hc2])⟩
        · simp [hc1, hc2] at h

/-- Soundness of `findF2Caller?`: `findF2Caller? F x sx = some c` implies `F.UsesSlot x sx c`. -/
theorem findF2Caller?_usesSlot {α : Type} (F : F2SLP α) {x : Nat} {sx : Bool} {c : F2Caller}
    (h : findF2Caller? F x sx = some c) : F.UsesSlot x sx c := by
  obtain ⟨u, _, hu⟩ := findSome?_exists (callerAt? F x sx) (List.range F.rules.length) c h
  exact callerAt?_usesSlot F hu

/-- Completeness of `findF2Caller?` under `F.UniqueSlots`. -/
theorem usesSlot_findF2Caller? {α : Type} (F : F2SLP α) (huniq : F.UniqueSlots)
    {x : Nat} {sx : Bool} {c : F2Caller} (huse : F.UsesSlot x sx c) :
    findF2Caller? F x sx = some c := by
  have hcat : callerAt? F x sx c.parent = some c := by
    cases c with
    | unit u =>
      rcases huse with ⟨rule, hr, rfl⟩
      simp [callerAt?, F2Caller.parent, hr]
    | left u =>
      rcases huse with ⟨r, sr, hr⟩
      simp [callerAt?, F2Caller.parent, hr]
    | right u =>
      rcases huse with ⟨l, sl, hr⟩
      simp only [callerAt?, F2Caller.parent, hr]
      by_cases hc : l = x /\ sl = sx
      · have hleft : F.UsesSlot x sx (.left u) := ⟨x, sx, hr.trans (by simp [hc])⟩
        have hright : F.UsesSlot x sx (.right u) := ⟨l, sl, hr⟩
        cases huniq x sx (.left u) (.right u) hleft hright
      · simp [hc]
  have hm : Membership.mem (List.range F.rules.length) c.parent :=
    List.mem_range.mpr (F2SLP.usesSlot_lt F huse)
  have hsome : (callerAt? F x sx c.parent).isSome = true := by rw [hcat]; rfl
  obtain ⟨c', hc'⟩ := findSome?_isSome (callerAt? F x sx) (List.range F.rules.length) c.parent hm hsome
  change findF2Caller? F x sx = some c' at hc'
  rw [hc', huniq x sx c' c (findF2Caller?_usesSlot F hc') huse]

/-- Deterministic step transition function for fanout-2 SLP simulation on control state `q` and
top-of-stack symbol `g : Option Bool`. `none` (`Done`) has no outgoing transitions. -/
def f2Step? (F : F2SLP Bool) (root : Nat)
    (q : F2PDAState F.rules.length) (g : Option Bool) :
    Option (Prod Bool (Prod (F2PDAState F.rules.length) (List (Option Bool)))) :=
  match q with
  | none => none
  | some (u, ph) =>
    match ph.1 with
    | 0 =>
      match F.rules[u.1]? with
      | some (.term _) => some (true, some (u, (2 : Fin 3)), [g])
      | some (.unit c sc) =>
        if hc : c < F.rules.length then some (false, some (⟨c, hc⟩, (0 : Fin 3)), [some sc, g])
        else none
      | some (.concat l sl _ _) =>
        if hl : l < F.rules.length then some (false, some (⟨l, hl⟩, (0 : Fin 3)), [some sl, g])
        else none
      | none => none
    | 1 =>
      match F.rules[u.1]? with
      | some (.concat _ _ r sr) =>
        if hr : r < F.rules.length then some (false, some (⟨r, hr⟩, (0 : Fin 3)), [some sr, g])
        else none
      | _ => none
    | _ =>
      match g with
      | none => if u.1 = root then some (false, none, []) else none
      | some sx =>
        match findF2Caller? F u.1 sx with
        | some (.unit p) =>
          if hp : p < F.rules.length then some (false, some (⟨p, hp⟩, (2 : Fin 3)), []) else none
        | some (.left p) =>
          if hp : p < F.rules.length then some (false, some (⟨p, hp⟩, (1 : Fin 3)), []) else none
        | some (.right p) =>
          if hp : p < F.rules.length then some (false, some (⟨p, hp⟩, (2 : Fin 3)), []) else none
        | none => none

private theorem f2_ps_wf_single (g : Option Bool) :
    ([g] : List (Option Bool)).length <= 2 /\ (Ne g none -> Not (Membership.mem [g] none)) /\
    (g = none -> [g] = [] \/ Exists (fun r => [g] = r ++ [none] /\ Not (Membership.mem r none))) :=
  ⟨Nat.le_succ 1, fun hne hm => hne (List.mem_singleton.mp hm).symm,
   fun hg => Or.inr ⟨[], by simp [hg], fun hm => by simp at hm⟩⟩

private theorem f2_ps_wf_pair (s : Bool) (g : Option Bool) :
    ([some s, g] : List (Option Bool)).length <= 2 /\
    (Ne g none -> Not (Membership.mem [some s, g] none)) /\
    (g = none -> [some s, g] = [] \/
      Exists (fun r => [some s, g] = r ++ [none] /\ Not (Membership.mem r none))) :=
  ⟨Nat.le_refl 2, fun hne hm => by
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1
    · exact hne (List.mem_singleton.mp h2).symm,
   fun hg => Or.inr ⟨[some s], by simp [hg], fun hm => by simp at hm⟩⟩

-- Stack-push well-formedness for every transition emitted by `f2Step?`.
private theorem f2Step?_wf (F : F2SLP Bool) (root : Nat) (q : F2PDAState F.rules.length)
    (g : Option Bool) {b : Bool} {dst : F2PDAState F.rules.length} {ps : List (Option Bool)}
    (h : f2Step? F root q g = some (b, dst, ps)) :
    ps.length <= 2 /\ (Ne g none -> Not (Membership.mem ps none)) /\
    (g = none -> ps = [] \/ Exists (fun r => ps = r ++ [none] /\ Not (Membership.mem r none))) := by
  have hnil : ps = [] -> ps.length <= 2 /\ (Ne g none -> Not (Membership.mem ps none)) /\
      (g = none -> ps = [] \/ Exists (fun r => ps = r ++ [none] /\ Not (Membership.mem r none))) := by
    intro heq; subst heq; exact ⟨Nat.zero_le 2, fun _ hm => by simp at hm, fun _ => Or.inl rfl⟩
  unfold f2Step? at h
  rcases q with _ | ⟨u, ph⟩
  · cases h
  dsimp only at h
  cases hph : ph.1 with
  | zero =>
    rw [hph, List.getElem?_eq_getElem u.isLt] at h
    cases hrule : F.rules[u.1] with
    | term _ => simp [hrule] at h; rcases h with ⟨_, _, rfl⟩; exact f2_ps_wf_single g
    | unit c sc =>
      simp only [hrule] at h; by_cases hc : c < F.rules.length <;> simp [hc] at h
      rcases h with ⟨_, _, rfl⟩; exact f2_ps_wf_pair sc g
    | concat l sl _ _ =>
      simp only [hrule] at h; by_cases hl : l < F.rules.length <;> simp [hl] at h
      rcases h with ⟨_, _, rfl⟩; exact f2_ps_wf_pair sl g
  | succ m =>
    rw [hph] at h
    cases m with
    | zero =>
      rw [List.getElem?_eq_getElem u.isLt] at h
      cases hrule : F.rules[u.1] with
      | concat _ _ r sr =>
        simp only [hrule] at h; by_cases hr' : r < F.rules.length <;> simp [hr'] at h
        rcases h with ⟨_, _, rfl⟩; exact f2_ps_wf_pair sr g
      | term _ => simp [hrule] at h
      | unit _ _ => simp [hrule] at h
    | succ _ =>
      rcases g with _ | sx <;> dsimp only at h
      · by_cases hrt : u.1 = root <;> simp [hrt] at h; exact hnil h.2.2
      · cases hcal : findF2Caller? F u.1 sx with
        | none => simp [hcal] at h
        | some caller =>
          cases caller <;> (rename_i p; by_cases hp : p < F.rules.length <;>
            simp [hcal, hp] at h; exact hnil h.2.2)

/-- Enumerates every control state in `F2PDAState n`. -/
def f2AllStates (n : Nat) : List (F2PDAState n) :=
  none :: (List.finRange n).flatMap (fun u => [some (u, 0), some (u, 1), some (u, 2)])

/-- Every element of `F2PDAState n` appears in `f2AllStates n`. -/
theorem mem_f2AllStates {n : Nat} (q : F2PDAState n) : Membership.mem (f2AllStates n) q := by
  rcases q with _ | ⟨u, ⟨k, hk⟩⟩
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, ?_⟩)
    rcases k with _ | _ | _ | _
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · omega

-- Enumerates the 3 stack symbols of `Option Bool`.
private def f2AllGamma : List (Option Bool) := [none, some false, some true]

private theorem mem_f2AllGamma (g : Option Bool) : Membership.mem f2AllGamma g := by
  rcases g with _ | b
  · simp [f2AllGamma]
  · cases b <;> simp [f2AllGamma]

/-- Stack transformation performed by a rule of `f2UnaryPDA` with push list `ps`. -/
def applyF2Push (stk ps : List (Option Bool)) : List (Option Bool) :=
  match ps with
  | [] => (stackTop none stk).2
  | _ :: _ => ps ++ stk.tail

-- Pushing `[top]` preserves any valid stack.
private theorem applyF2Push_single {stk : List (Option Bool)} (hv : ValidStack none stk) :
    applyF2Push stk [(stackTop none stk).1] = stk := by
  rcases (stackTop_valid none hv).2 with ⟨h1, h2⟩ | ⟨g, rest, _, h1, h2, _⟩ <;>
    (rw [h2]; simp [h1, applyF2Push])

-- Pushing `[some s, top]` prepends `some s` to any valid stack.
private theorem applyF2Push_pair {stk : List (Option Bool)} (hv : ValidStack none stk) (s : Bool) :
    applyF2Push stk [some s, (stackTop none stk).1] = some s :: stk := by
  rcases (stackTop_valid none hv).2 with ⟨h1, h2⟩ | ⟨g, rest, _, h1, h2, _⟩ <;>
    (rw [h2]; simp [h1, applyF2Push])

-- Popping `some s` restores the underlying valid stack.
private theorem applyF2Push_pop {stk : List (Option Bool)} (hv : ValidStack none stk) (s : Bool) :
    applyF2Push (some s :: stk) [] = stk := by
  cases hstk : stk with
  | nil => exact False.elim (hv.ne_nil hstk)
  | cons g rs => simp [applyF2Push, stackTop]

/-- Transition table emitted from `f2Step? F root` over `f2AllStates` and `f2AllGamma`. -/
def f2Transitions (F : F2SLP Bool) (root : Nat) :
    List (UnaryTransition (F2PDAState F.rules.length) (Option Bool)) :=
  (f2AllStates F.rules.length).flatMap fun q =>
    f2AllGamma.filterMap fun g =>
      (f2Step? F root q g).map fun res =>
        { src := q, readA := res.1, topSym := g, dst := res.2.1, pushSyms := res.2.2 }

/-- Linear-size deterministic `UDPDA` (`Lemma 1`) for an acyclic fanout-2 SLP `F` and root
`root`, terminating at the non-final transitionless state `none` (`qbar_0`). -/
def f2UnaryPDA (F : F2SLP Bool) (root : Nat) (hroot : root < F.rules.length) :
    UnaryPDA (F2PDAState F.rules.length) (Option Bool) where
  bot := none
  start := some (⟨root, hroot⟩, (0 : Fin 3))
  accept q :=
    match q with
    | some (u, ph) =>
      if ph = (2 : Fin 3) then
        match F.rules[u.1]? with | some (.term true) => true | _ => false
      else false
    | none => false
  transitions := f2Transitions F root
  wf := by
    intro t ht
    simp only [f2Transitions, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    rcases ht with ⟨q, _, g, _, res, hstep, rfl⟩
    exact f2Step?_wf F root q g hstep

/-- Exact characterization of `f2UnaryPDA.Step` via `f2Step?` on valid stacks. -/
theorem f2UnaryPDA_step_iff (F : F2SLP Bool) (root : Nat) (hroot : root < F.rules.length)
    {q : F2PDAState F.rules.length} {stk : List (Option Bool)} (hv : ValidStack none stk)
    {b : Bool} {c2 : Prod (F2PDAState F.rules.length) (List (Option Bool))} :
    (f2UnaryPDA F root hroot).Step (q, stk) b c2 <->
      Exists (fun res => f2Step? F root q (stackTop none stk).1 = some res /\
        b = res.1 /\ c2 = (res.2.1, applyF2Push stk res.2.2)) := by
  constructor
  · rintro ⟨t, ht, hq, hb, hdst, hcond⟩
    simp only [f2UnaryPDA, f2Transitions, List.mem_flatMap, List.mem_filterMap,
      Option.map_eq_some_iff] at ht
    rcases ht with ⟨q0, _, g0, _, ⟨b0, dst0, ps0⟩, hstep, rfl⟩
    dsimp only [f2UnaryPDA] at hq hb hdst hcond; subst hq
    rcases (stackTop_valid none hv).2 with ⟨hbotStk, htop⟩ | ⟨g, rest, hne, hstk, htop, _⟩
    · have hg0 : g0 = none := by
        rcases hcond with ⟨_, r, hs1, _⟩ | ⟨rfl, _⟩
        · rw [hbotStk] at hs1; simp at hs1; exact hs1.1.symm
        · rfl
      subst hg0
      refine ⟨(b0, dst0, ps0), htop ▸ hstep, hb, Prod.ext hdst ?_⟩
      rcases hcond with ⟨hcond1, r, hs1, hs2⟩ | ⟨_, hps, _, hs2⟩
      · have hne_ps : Ne ps0 [] := hcond1.elim (fun hn => False.elim (hn rfl)) id
        rw [hbotStk] at hs1; simp at hs1; subst hs1
        cases ps0 with | nil => exact False.elim (hne_ps rfl) | cons _ _ => simp [hs2, hbotStk, applyF2Push]
      · rw [hps, applyF2Push, htop]; simp [hs2]
    · rcases hcond with ⟨_, r, hs1, hs2⟩ | ⟨rfl, _, hs1, _⟩
      · rw [hstk] at hs1; simp at hs1; obtain ⟨rfl, rfl⟩ := hs1
        refine ⟨(b0, dst0, ps0), htop ▸ hstep, hb, Prod.ext hdst ?_⟩
        cases ps0 with | nil => rw [applyF2Push, htop]; exact hs2 | cons _ _ => simp [applyF2Push, hstk, hs2]
      · rw [hstk] at hs1; simp at hs1; exact False.elim (hne hs1.1)
  · rintro ⟨⟨b0, dst0, ps0⟩, hstep, rfl, rfl⟩
    refine ⟨{ src := q, readA := b, topSym := (stackTop none stk).1, dst := dst0, pushSyms := ps0 },
      by simp only [f2UnaryPDA, f2Transitions, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
         exact ⟨q, mem_f2AllStates q, (stackTop none stk).1, mem_f2AllGamma _, ⟨(b, dst0, ps0), hstep, rfl⟩⟩,
      rfl, rfl, rfl, ?_⟩
    rcases (stackTop_valid none hv).2 with ⟨hbotStk, htop⟩ | ⟨g, rest, hne, hstk, htop, _⟩
    · have htop1 : (stackTop none stk).1 = none := by rw [htop]
      cases ps0 with
      | nil => exact Or.inr ⟨htop1, rfl, hbotStk, by rw [applyF2Push, htop]; simp [f2UnaryPDA]⟩
      | cons p ps' =>
        exact Or.inl ⟨Or.inr (List.cons_ne_nil p ps'), [], by rw [htop1, hbotStk],
          by rw [htop1]; simp [applyF2Push, hbotStk]⟩
    · have htop1 : (stackTop none stk).1 = g := by rw [htop]
      refine Or.inl ⟨Or.inl (htop1 ▸ hne), rest, by rw [htop1, hstk], ?_⟩
      cases ps0 with | nil => simp [applyF2Push, htop] | cons _ _ => rw [htop1]; simp [applyF2Push, hstk]

/-- `f2UnaryPDA` is always deterministic (`IsUDPDA`). -/
theorem f2UnaryPDA_isUDPDA (F : F2SLP Bool) (root : Nat) (hroot : root < F.rules.length) :
    IsUDPDA (f2UnaryPDA F root hroot) := by
  intro c1 b1 c2 b2 c2' hv h1 h2
  obtain ⟨r1, hs1, hb1, hc1⟩ := (f2UnaryPDA_step_iff F root hroot hv).mp h1
  obtain ⟨r2, hs2, hb2, hc2⟩ := (f2UnaryPDA_step_iff F root hroot hv).mp h2
  rw [hs1] at hs2; injection hs2 with hr
  exact ⟨hb1.trans (congrArg Prod.fst hr |>.trans hb2.symm),
    hc1.trans (by rw [hr]; exact hc2.symm)⟩

/-- Transitionless terminal state `none` (`qbar_0`) has no outgoing moves in `f2UnaryPDA`. -/
theorem f2UnaryPDA_done_no_step (F : F2SLP Bool) (root : Nat) (hroot : root < F.rules.length)
    {stk : List (Option Bool)} (hv : ValidStack none stk) {b : Bool}
    {c2 : Prod (F2PDAState F.rules.length) (List (Option Bool))} :
    Not ((f2UnaryPDA F root hroot).Step (none, stk) b c2) := by
  intro h
  obtain ⟨_, hs, _⟩ := (f2UnaryPDA_step_iff F root hroot hv).mp h
  cases hs

-- Pushing a non-`none` symbol onto a valid stack preserves `ValidStack none`.
private theorem validStack_cons_some {stk : List (Option Bool)} (hv : ValidStack none stk)
    (s : Bool) : ValidStack none (some s :: stk) := by
  rcases hv with ⟨up, rfl, hnb⟩
  refine ⟨some s :: up, rfl, fun hm => ?_⟩
  rcases List.mem_cons.mp hm with h1 | h2
  · cases h1
  · exact hnb h2

-- Bottom-of-`some s :: stk` top symbol helper for non-empty valid stacks.
private theorem stackTop_cons_some {stk : List (Option Bool)} (hv : ValidStack none stk)
    (s : Bool) : (stackTop none (some s :: stk)).1 = some s := by
  cases hstk : stk with
  | nil => exact False.elim (hv.ne_nil hstk)
  | cons _ _ => rfl

-- Helper converting `StepsT ... 0` to `n = 0 /\ cfg = c0`.
private theorem stepsT_zero_inv {Q Gamma : Type} {A : UnaryPDA Q Gamma}
    {c0 c1 : Prod Q (List Gamma)} {n : Nat} (h : A.StepsT c0 0 n c1) : n = 0 /\ c1 = c0 := by
  cases h; exact ⟨rfl, rfl⟩

-- Indexing helper for `[i]!` in left half of list append.
private theorem bool_getElem!_append_lt (xs ys : List Bool) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys)[i]! = xs[i]! := by
  have hxy : i < (xs ++ ys).length := by rw [List.length_append]; omega
  rw [getElem!_pos (xs ++ ys) i hxy, getElem!_pos xs i hi, List.getElem_append_left hi]

-- Indexing helper for `[i]!` in right half of list append.
private theorem bool_getElem!_append_ge (xs ys : List Bool) {i : Nat}
    (h1 : xs.length <= i) (h2 : i < (xs ++ ys).length) :
    (xs ++ ys)[i]! = ys[i - xs.length]! := by
  have hy : i - xs.length < ys.length := by rw [List.length_append] at h2; omega
  rw [getElem!_pos (xs ++ ys) i h2, getElem!_pos ys (i - xs.length) hy,
    List.getElem_append_right h1]

/-- Main structural node simulation for `f2UnaryPDA` (`Lemma 1`): starting from `(Entry u, stk)`
on any valid stack `stk`, execution takes `T` transitions to `(Exit u, stk)` consuming
`|F.evalVar u|` letters `a`, accepts at `t <= T` only for `1 <= n <= |evalVar u|` with
`(evalVar u)[n - 1]! = true`, and hits an accepting state for every such index. -/
theorem f2_node_run (F : F2SLP Bool) (huniq : F.UniqueSlots) {root : Nat}
    (hroot : root < F.rules.length) :
    forall (u : Nat) (hu : u < F.rules.length) (stk : List (Option Bool)),
      ValidStack none stk ->
      Exists (fun T : Nat =>
        (f2UnaryPDA F root hroot).StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) T
          (F.evalVar u).length (some (⟨u, hu⟩, (2 : Fin 3)), stk) /\
        (forall t n qf stkf, t <= T ->
          (f2UnaryPDA F root hroot).StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) t n (qf, stkf) ->
          (f2UnaryPDA F root hroot).accept qf = true ->
          1 <= n /\ n <= (F.evalVar u).length /\ (F.evalVar u)[n - 1]! = true) /\
        (forall i, i < (F.evalVar u).length -> (F.evalVar u)[i]! = true ->
          Exists (fun t => Exists (fun qf => Exists (fun stkf =>
            t <= T /\
            (f2UnaryPDA F root hroot).StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) t (i + 1) (qf, stkf) /\
            (f2UnaryPDA F root hroot).accept qf = true))))) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu stk hv
    set A := f2UnaryPDA F root hroot
    have hdet : IsUDPDA A := f2UnaryPDA_isUDPDA F root hroot
    have hvA : ValidStack A.bot stk := hv
    have hstep_of : forall {q : F2PDAState F.rules.length} {s : List (Option Bool)} {b : Bool}
        {dst : F2PDAState F.rules.length} {ps : List (Option Bool)},
        ValidStack none s -> f2Step? F root q (stackTop none s).1 = some (b, dst, ps) ->
        A.Step (q, s) b (dst, applyF2Push s ps) :=
      fun {q s b dst ps} hv' hf => (f2UnaryPDA_step_iff F root hroot hv').mpr ⟨(b, dst, ps), hf, rfl, rfl⟩
    have hru := List.getElem?_eq_getElem hu
    cases hrule : F.rules[u] with
    | term sym =>
      have hr : F.rules[u]? = some (.term sym) := hru.trans (congrArg some hrule)
      have hev : F.evalVar u = [sym] := F.evalVar_term hr
      have hf1 : f2Step? F root (some (⟨u, hu⟩, (0 : Fin 3))) (stackTop none stk).1 =
          some (true, some (⟨u, hu⟩, (2 : Fin 3)), [(stackTop none stk).1]) := by
        unfold f2Step?; simp [hr]
      have hs1 := hstep_of hv hf1; rw [applyF2Push_single hv] at hs1
      have hfull : A.StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) 1 [sym].length
          (some (⟨u, hu⟩, (2 : Fin 3)), stk) :=
        UnaryPDA.StepsT.step hs1 (UnaryPDA.StepsT.refl _)
      refine ⟨1, hev ▸ hfull, ?_, ?_⟩
      · intro t n qf stkf ht hs hacc
        rcases t with _ | t'
        · obtain ⟨_, hcfg0⟩ := stepsT_zero_inv hs
          rw [(Prod.mk.inj hcfg0).1] at hacc; dsimp only [A, f2UnaryPDA] at hacc; cases hacc
        · have ht0 : t' = 0 := by omega
          subst ht0
          obtain ⟨hn, hcfg⟩ := hdet.stepsT_det hvA hs hfull
          rw [(Prod.mk.inj hcfg).1] at hacc; dsimp only [A, f2UnaryPDA] at hacc
          cases sym <;> simp [hr] at hacc
          simp only [List.length_singleton] at hn; subst hn
          rw [hev]; exact ⟨by omega, by omega, rfl⟩
      · intro i hi hbit
        rw [hev] at hi hbit; have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp at hbit; subst hbit
        exact ⟨1, some (⟨u, hu⟩, (2 : Fin 3)), stk, Nat.le_refl 1, hfull,
          by dsimp only [A, f2UnaryPDA]; simp [hr]⟩
    | unit c sc =>
      have hr : F.rules[u]? = some (.unit c sc) := hru.trans (congrArg some hrule)
      have hc : c < u := F.wf u (.unit c sc) hr
      have hcu : c < F.rules.length := Nat.lt_trans hc hu
      have hev : F.evalVar u = F.evalVar c := F.evalVar_unit hr
      have hvc : ValidStack none (some sc :: stk) := validStack_cons_some hv sc
      have hf1 : f2Step? F root (some (⟨u, hu⟩, (0 : Fin 3))) (stackTop none stk).1 =
          some (false, some (⟨c, hcu⟩, (0 : Fin 3)), [some sc, (stackTop none stk).1]) := by
        unfold f2Step?; simp [hr, hcu]
      have hs1 := hstep_of hv hf1; rw [applyF2Push_pair hv sc] at hs1
      have hrun1 : A.StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) 1 0
          (some (⟨c, hcu⟩, (0 : Fin 3)), some sc :: stk) :=
        UnaryPDA.StepsT.step hs1 (UnaryPDA.StepsT.refl _)
      obtain ⟨Tc, hcRun, hcSound, hcComp⟩ := ih c hc hcu (some sc :: stk) hvc
      have hcal := usesSlot_findF2Caller? F huniq (x := c) (sx := sc) (c := .unit u) ⟨.unit c sc, hr, rfl⟩
      have hf2 : f2Step? F root (some (⟨c, hcu⟩, (2 : Fin 3))) (stackTop none (some sc :: stk)).1 =
          some (false, some (⟨u, hu⟩, (2 : Fin 3)), []) := by
        rw [stackTop_cons_some hv sc]; unfold f2Step?; simp [hcal, hu]
      have hs2 := hstep_of hvc hf2; rw [applyF2Push_pop hv sc] at hs2
      have hrun2 : A.StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) (1 + Tc) (F.evalVar c).length
          (some (⟨c, hcu⟩, (2 : Fin 3)), some sc :: stk) := by
        simpa [Nat.zero_add] using hrun1.trans hcRun
      have hfull : A.StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) (1 + Tc + 1) (F.evalVar c).length
          (some (⟨u, hu⟩, (2 : Fin 3)), stk) :=
        hrun2.trans (UnaryPDA.StepsT.step hs2 (UnaryPDA.StepsT.refl _))
      refine ⟨1 + Tc + 1, hev ▸ hfull, ?_, ?_⟩
      · intro t n qf stkf ht hs hacc
        rcases Nat.eq_or_lt_of_le ht with rfl | htlt
        · obtain ⟨_, hcfg⟩ := hdet.stepsT_det hvA hs hfull
          rw [(Prod.mk.inj hcfg).1] at hacc
          dsimp only [A, f2UnaryPDA] at hacc; simp [hr] at hacc
        · cases t with
          | zero =>
            obtain ⟨_, hcfg0⟩ := stepsT_zero_inv hs
            rw [(Prod.mk.inj hcfg0).1] at hacc; dsimp only [A, f2UnaryPDA] at hacc; cases hacc
          | succ t' =>
            rw [show t' + 1 = 1 + t' from by omega] at hs
            obtain ⟨n1, n2, c1, hn, hpre, hpost⟩ := UnaryPDA.StepsT.split 1 t' hs
            obtain ⟨hn1, hc1⟩ := hdet.stepsT_det hvA hpre hrun1
            rw [hn1, Nat.zero_add] at hn; rw [hc1] at hpost; rw [hn, hev]
            exact hcSound t' n2 qf stkf (by omega) hpost hacc
      · intro i hi hbit
        rw [hev] at hi hbit
        obtain ⟨t, qf, stkf, ht, hst, hacc⟩ := hcComp i hi hbit
        refine ⟨1 + t, qf, stkf, by omega, ?_, hacc⟩
        simpa [Nat.zero_add] using hrun1.trans hst
    | concat l sl r sr =>
      have hr : F.rules[u]? = some (.concat l sl r sr) := hru.trans (congrArg some hrule)
      have hwf := F.wf u (.concat l sl r sr) hr
      have hlu : l < F.rules.length := Nat.lt_trans hwf.1 hu
      have hru' : r < F.rules.length := Nat.lt_trans hwf.2 hu
      have hev : F.evalVar u = F.evalVar l ++ F.evalVar r := F.evalVar_concat hr
      have hvl : ValidStack none (some sl :: stk) := validStack_cons_some hv sl
      have hvr : ValidStack none (some sr :: stk) := validStack_cons_some hv sr
      have hf1 : f2Step? F root (some (⟨u, hu⟩, (0 : Fin 3))) (stackTop none stk).1 =
          some (false, some (⟨l, hlu⟩, (0 : Fin 3)), [some sl, (stackTop none stk).1]) := by
        unfold f2Step?; simp [hr, hlu]
      have hs1 := hstep_of hv hf1; rw [applyF2Push_pair hv sl] at hs1
      have runL0 : A.StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) 1 0
          (some (⟨l, hlu⟩, (0 : Fin 3)), some sl :: stk) :=
        UnaryPDA.StepsT.step hs1 (UnaryPDA.StepsT.refl _)
      obtain ⟨Tl, hlRun, hlSound, hlComp⟩ := ih l hwf.1 hlu (some sl :: stk) hvl
      have hcalL := usesSlot_findF2Caller? F huniq (x := l) (sx := sl) (c := .left u) ⟨r, sr, hr⟩
      have hf3 : f2Step? F root (some (⟨l, hlu⟩, (2 : Fin 3))) (stackTop none (some sl :: stk)).1 =
          some (false, some (⟨u, hu⟩, (1 : Fin 3)), []) := by
        rw [stackTop_cons_some hv sl]; unfold f2Step?; simp [hcalL, hu]
      have hs3 := hstep_of hvl hf3; rw [applyF2Push_pop hv sl] at hs3
      have hf4 : f2Step? F root (some (⟨u, hu⟩, (1 : Fin 3))) (stackTop none stk).1 =
          some (false, some (⟨r, hru'⟩, (0 : Fin 3)), [some sr, (stackTop none stk).1]) := by
        unfold f2Step?; simp [hr, hru']
      have hs4 := hstep_of hv hf4; rw [applyF2Push_pair hv sr] at hs4
      obtain ⟨Tr, hrRun, hrSound, hrComp⟩ := ih r hwf.2 hru' (some sr :: stk) hvr
      have hcalR := usesSlot_findF2Caller? F huniq (x := r) (sx := sr) (c := .right u) ⟨l, sl, hr⟩
      have hf6 : f2Step? F root (some (⟨r, hru'⟩, (2 : Fin 3))) (stackTop none (some sr :: stk)).1 =
          some (false, some (⟨u, hu⟩, (2 : Fin 3)), []) := by
        rw [stackTop_cons_some hv sr]; unfold f2Step?; simp [hcalR, hu]
      have hs6 := hstep_of hvr hf6; rw [applyF2Push_pop hv sr] at hs6
      have runMid : A.StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) (1 + Tl + 1) (F.evalVar l).length
          (some (⟨u, hu⟩, (1 : Fin 3)), stk) := by
        simpa [Nat.zero_add] using (runL0.trans hlRun).trans (UnaryPDA.StepsT.step hs3 (UnaryPDA.StepsT.refl _))
      have runR0 : A.StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) (1 + Tl + 2) (F.evalVar l).length
          (some (⟨r, hru'⟩, (0 : Fin 3)), some sr :: stk) := by
        simpa [Nat.add_assoc] using runMid.trans (UnaryPDA.StepsT.step hs4 (UnaryPDA.StepsT.refl _))
      have runFull : A.StepsT (some (⟨u, hu⟩, (0 : Fin 3)), stk) (1 + Tl + 2 + Tr + 1)
          ((F.evalVar l).length + (F.evalVar r).length) (some (⟨u, hu⟩, (2 : Fin 3)), stk) := by
        simpa [Nat.add_assoc] using (runR0.trans hrRun).trans (UnaryPDA.StepsT.step hs6 (UnaryPDA.StepsT.refl _))
      refine ⟨1 + Tl + 2 + Tr + 1, by rw [hev, List.length_append]; exact runFull, ?_, ?_⟩
      · intro t n qf stkf ht hs hacc
        by_cases h0 : t = 0
        · subst h0; obtain ⟨_, hcfg0⟩ := stepsT_zero_inv hs
          rw [(Prod.mk.inj hcfg0).1] at hacc; dsimp only [A, f2UnaryPDA] at hacc; cases hacc
        · by_cases hL : t <= 1 + Tl
          · rw [show t = 1 + (t - 1) from by omega] at hs
            obtain ⟨n1, n2, c1, hn, hpre, hpost⟩ := UnaryPDA.StepsT.split 1 (t - 1) hs
            obtain ⟨hn1, hc1⟩ := hdet.stepsT_det hvA hpre runL0
            rw [hn1, Nat.zero_add] at hn; rw [hc1] at hpost; rw [hn]
            obtain ⟨hn1', hnl, hbit⟩ := hlSound (t - 1) n2 qf stkf (by omega) hpost hacc
            refine ⟨hn1', by rw [hev, List.length_append]; omega, ?_⟩
            rw [hev, bool_getElem!_append_lt (F.evalVar l) (F.evalVar r) (by omega)]
            exact hbit
          · by_cases hMid : t = 1 + Tl + 1
            · subst hMid; obtain ⟨_, hcfg⟩ := hdet.stepsT_det hvA hs runMid
              rw [(Prod.mk.inj hcfg).1] at hacc; dsimp only [A, f2UnaryPDA] at hacc; cases hacc
            · by_cases hR : t <= 1 + Tl + 2 + Tr
              · rw [show t = (1 + Tl + 2) + (t - (1 + Tl + 2)) from by omega] at hs
                obtain ⟨n1, n2, c1, hn, hpre, hpost⟩ :=
                  UnaryPDA.StepsT.split (1 + Tl + 2) (t - (1 + Tl + 2)) hs
                obtain ⟨hn1, hc1⟩ := hdet.stepsT_det hvA hpre runR0
                rw [hn1] at hn; rw [hc1] at hpost; rw [hn]
                obtain ⟨hn1', hnr, hbit⟩ := hrSound (t - (1 + Tl + 2)) n2 qf stkf (by omega) hpost hacc
                have hidx : (F.evalVar l).length + n2 - 1 < (F.evalVar l ++ F.evalVar r).length := by
                  rw [List.length_append]; omega
                refine ⟨by omega, by rw [hev, List.length_append]; omega, ?_⟩
                rw [hev, bool_getElem!_append_ge (F.evalVar l) (F.evalVar r) (by omega) hidx,
                  show (F.evalVar l).length + n2 - 1 - (F.evalVar l).length = n2 - 1 from by omega]
                exact hbit
              · have hEnd : t = 1 + Tl + 2 + Tr + 1 := by omega
                subst hEnd; obtain ⟨_, hcfg⟩ := hdet.stepsT_det hvA hs runFull
                rw [(Prod.mk.inj hcfg).1] at hacc; dsimp only [A, f2UnaryPDA] at hacc; simp [hr] at hacc
      · intro i hi hbit
        rw [hev] at hi hbit
        by_cases hil : i < (F.evalVar l).length
        · have hbitL : (F.evalVar l)[i]! = true := by
            rw [<- bool_getElem!_append_lt (F.evalVar l) (F.evalVar r) hil]; exact hbit
          obtain ⟨t, qf, stkf, ht, hst, hacc⟩ := hlComp i hil hbitL
          refine ⟨1 + t, qf, stkf, by omega, by simpa [Nat.zero_add] using runL0.trans hst, hacc⟩
        · have hir : i - (F.evalVar l).length < (F.evalVar r).length := by
            rw [List.length_append] at hi; omega
          have hbitR : (F.evalVar r)[i - (F.evalVar l).length]! = true := by
            rw [<- bool_getElem!_append_ge (F.evalVar l) (F.evalVar r) (by omega) hi]; exact hbit
          obtain ⟨t, qf, stkf, ht, hst, hacc⟩ := hrComp (i - (F.evalVar l).length) hir hbitR
          refine ⟨(1 + Tl + 2) + t, qf, stkf, by omega, ?_, hacc⟩
          rw [show i + 1 = (F.evalVar l).length + (i - (F.evalVar l).length + 1) from by omega]
          exact runR0.trans hst

/-- Exact run and acceptance characterization of `f2UnaryPDA` reaching `none` (`qbar_0`),
proving **Lemma 1 (`[E5]`/`.term true` fix)** in linear size `<= 27 * P.size + 3`. -/
theorem f2UnaryPDA_reaches_done (F : F2SLP Bool) (huniq : F.UniqueSlots) {root : Nat}
    (hroot : root < F.rules.length) :
    Exists (fun T : Nat =>
      (f2UnaryPDA F root hroot).StepsT ((f2UnaryPDA F root hroot).start, [none]) (T + 1)
        (F.evalVar root).length (none, [none]) /\
      (forall n : Nat, (f2UnaryPDA F root hroot).Accepts n <->
        (1 <= n /\ n <= (F.evalVar root).length /\ (F.evalVar root)[n - 1]! = true))) := by
  set A := f2UnaryPDA F root hroot
  have hdet := f2UnaryPDA_isUDPDA F root hroot
  obtain ⟨T, hrun, hSound, hComp⟩ := f2_node_run F huniq hroot root hroot [none] (validStack_bot none)
  have hsDone : A.Step (some (⟨root, hroot⟩, (2 : Fin 3)), [none]) false (none, [none]) := by
    refine (f2UnaryPDA_step_iff F root hroot (validStack_bot none)).mpr ⟨(false, none, []), ?_, rfl, rfl⟩
    unfold f2Step?; simp [stackTop]
  have hfull : A.StepsT (A.start, [none]) (T + 1) (F.evalVar root).length (none, [none]) :=
    hrun.trans (UnaryPDA.StepsT.step hsDone (UnaryPDA.StepsT.refl _))
  refine ⟨T, hfull, fun n => ⟨?_, ?_⟩⟩
  · rintro ⟨qf, stkf, hs, hacc⟩
    obtain ⟨t, ht⟩ := hs.toStepsT
    by_cases hle : t <= T
    · exact hSound t n qf stkf hle ht hacc
    · rw [show t = (T + 1) + (t - (T + 1)) from by omega] at ht
      obtain ⟨_, _, c1, _, hpre, hpost⟩ := UnaryPDA.StepsT.split (T + 1) (t - (T + 1)) ht
      obtain ⟨_, hc1⟩ := hdet.stepsT_det (validStack_bot A.bot) hpre hfull
      subst hc1
      cases hd : t - (T + 1) with
      | zero =>
        rw [hd] at hpost; obtain ⟨_, hqeq⟩ := stepsT_zero_inv hpost
        rw [(Prod.mk.inj hqeq).1] at hacc; cases hacc
      | succ d =>
        rw [hd] at hpost; cases hpost with
        | step hs0 _ => exact False.elim (f2UnaryPDA_done_no_step F root hroot (validStack_bot none) hs0)
  · rintro ⟨hn1, hn2, hbit⟩
    obtain ⟨t, qf, stkf, _, hst, hacc⟩ := hComp (n - 1) (by omega) hbit
    rw [show n - 1 + 1 = n from by omega] at hst
    exact ⟨qf, stkf, hst.toSteps, hacc⟩

/-- **Lemma 1 (Linear-Size Single-SLP UDPDA with Non-Final Transitionless Exit, Section 4.3):**
For every `P : RootedSLP Bool`, there exists a deterministic `UnaryPDA` `A` of size
`<= 27 * P.size + 3 = O(|P|)` with designated non-final transitionless state `qdone` reached at
the end of `|P.eval|` inputs whose language is `{ a^n | 1 <= n <= |P.eval| /\ P.eval[n-1] = true }`. -/
theorem lemma1_slp_to_pda (P : RootedSLP Bool) :
    Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) => Exists (fun qdone : Q =>
        IsUDPDA A /\ pdaSize A <= 27 * P.size + 3 /\
        A.bot = none /\ A.accept qdone = false /\
        (forall stk b c2, ValidStack A.bot stk -> Not (A.Step (qdone, stk) b c2)) /\
        A.Steps (A.start, [A.bot]) P.eval.length (qdone, [A.bot]) /\
        (forall n : Nat, A.Accepts n <->
          (1 <= n /\ n <= P.eval.length /\ P.eval[n - 1]! = true))))))) := by
  let fp := toFanout2SLP P
  let F := fp.1.1; let root := fp.1.2
  have hroot : root < F.rules.length := fp.2.2.1
  have hlen : F.rules.length <= 3 * P.size := fp.2.1
  have heval : F.evalVar root = P.eval := fp.2.2.2.1
  obtain ⟨T, hfull, hacc⟩ := f2UnaryPDA_reaches_done F fp.2.2.2.2 hroot
  refine ⟨F2PDAState F.rules.length, inferInstance, inferInstance, f2UnaryPDA F root hroot, none,
    f2UnaryPDA_isUDPDA F root hroot, ?_, rfl, rfl,
    fun stk b c2 hv => f2UnaryPDA_done_no_step F root hroot hv,
    heval ▸ hfull.toSteps, fun n => heval ▸ hacc n⟩
  dsimp only [pdaSize]
  rw [card_f2PDAState, Fintype.card_option, Fintype.card_bool]
  omega

/-- Loops `f2UnaryPDA` back from `none` (`qbar_0`) to `start` on bottom-of-stack `[none]`. -/
def f2LoopPDA (F : F2SLP Bool) (root : Nat) (hroot : root < F.rules.length) :
    UnaryPDA (F2PDAState F.rules.length) (Option Bool) where
  bot := none
  start := (f2UnaryPDA F root hroot).start
  accept := (f2UnaryPDA F root hroot).accept
  transitions :=
    { src := none, readA := false, topSym := none,
      dst := (f2UnaryPDA F root hroot).start, pushSyms := [] } ::
    (f2UnaryPDA F root hroot).transitions
  wf := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨Nat.zero_le 2, fun h => False.elim (h rfl), fun _ => Or.inl rfl⟩
    · exact (f2UnaryPDA F root hroot).wf t ht'

/-- Exact step decomposition for `f2LoopPDA`: either a step of `f2UnaryPDA` or the cycle reset
from `(none, [none])` back to `(start, [none])`. -/
theorem f2LoopPDA_step_iff (F : F2SLP Bool) (root : Nat) (hroot : root < F.rules.length)
    {q : F2PDAState F.rules.length} {stk : List (Option Bool)} {b : Bool}
    {c2 : Prod (F2PDAState F.rules.length) (List (Option Bool))} :
    (f2LoopPDA F root hroot).Step (q, stk) b c2 <->
      ((f2UnaryPDA F root hroot).Step (q, stk) b c2 \/
       (q = none /\ stk = [none] /\ b = false /\ c2 = ((f2UnaryPDA F root hroot).start, [none]))) := by
  constructor
  · rintro ⟨t, ht, hq, hb, hdst, hcond⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · dsimp only [f2LoopPDA] at hcond
      rcases hcond with ⟨hc, _⟩ | ⟨_, _, hs1, hs2⟩
      · exact False.elim (hc.elim (fun h => h rfl) (fun h => h rfl))
      · exact Or.inr ⟨hq, hs1, hb, Prod.ext hdst hs2⟩
    · exact Or.inl ⟨t, ht', hq, hb, hdst, hcond⟩
  · rintro (⟨t, ht, hrest⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact ⟨t, List.mem_cons_of_mem _ ht, hrest⟩
    · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `f2LoopPDA` is deterministic (`IsUDPDA`). -/
theorem f2LoopPDA_isUDPDA (F : F2SLP Bool) (root : Nat) (hroot : root < F.rules.length) :
    IsUDPDA (f2LoopPDA F root hroot) := by
  intro c1 b1 c2 b2 c2' hv h1 h2
  rcases (f2LoopPDA_step_iff F root hroot).mp h1 with h1' | ⟨hq1, _, rfl, rfl⟩ <;>
    rcases (f2LoopPDA_step_iff F root hroot).mp h2 with h2' | ⟨hq2, _, rfl, rfl⟩
  · exact f2UnaryPDA_isUDPDA F root hroot c1 b1 c2 b2 c2' hv h1' h2'
  · rw [hq2] at h1'; exact False.elim (f2UnaryPDA_done_no_step F root hroot hv h1')
  · rw [hq1] at h2'; exact False.elim (f2UnaryPDA_done_no_step F root hroot hv h2')
  · exact ⟨rfl, rfl⟩

/-- Lifts a `UnaryTransition` along a control-state embedding `f : Q1 -> Q2`. -/
def UnaryTransition.mapQ {Q1 Q2 Gamma : Type} (f : Q1 -> Q2)
    (t : UnaryTransition Q1 Gamma) : UnaryTransition Q2 Gamma :=
  { src := f t.src, readA := t.readA, topSym := t.topSym, dst := f t.dst, pushSyms := t.pushSyms }

/-- Lifts a single `Step` along a control-state map `f` when mapped transitions lie in `A2`. -/
theorem UnaryPDA.step_mapQ {Q1 Q2 Gamma : Type} {A1 : UnaryPDA Q1 Gamma} {A2 : UnaryPDA Q2 Gamma}
    (f : Q1 -> Q2) (hbot : A2.bot = A1.bot)
    (hmem : forall t, Membership.mem A1.transitions t -> Membership.mem A2.transitions (t.mapQ f))
    {c1 c2 : Prod Q1 (List Gamma)} {b : Bool} (hs : A1.Step c1 b c2) :
    A2.Step (f c1.1, c1.2) b (f c2.1, c2.2) := by
  rcases hs with ⟨t, ht, hsrc, hb, hdst, hcond⟩
  exact ⟨t.mapQ f, hmem t ht, hsrc ▸ rfl, hb, hdst ▸ rfl, hbot ▸ hcond⟩

/-- Lifts `StepsT` along any `Step`-preserving control-state embedding `f`. -/
theorem UnaryPDA.stepsT_lift {Q1 Q2 Gamma : Type} {A1 : UnaryPDA Q1 Gamma} {A2 : UnaryPDA Q2 Gamma}
    (f : Q1 -> Q2)
    (hstep : forall c1 b c2, A1.Step c1 b c2 -> A2.Step (f c1.1, c1.2) b (f c2.1, c2.2))
    {c1 c2 : Prod Q1 (List Gamma)} {t n : Nat} (hs : A1.StepsT c1 t n c2) :
    A2.StepsT (f c1.1, c1.2) t n (f c2.1, c2.2) := by
  induction hs with
  | refl _ => exact UnaryPDA.StepsT.refl _
  | step h1 _ ih => exact UnaryPDA.StepsT.step (hstep _ _ _ h1) ih

/-- Exact periodic acceptance characterization for `f2LoopPDA`: accepts `n` iff `1 <= n` and
`(F.evalVar root)[(n - 1) % |F.evalVar root|]! = true`. -/
theorem f2LoopPDA_accepts_iff (F : F2SLP Bool) (huniq : F.UniqueSlots) {root : Nat}
    (hroot : root < F.rules.length) (hlen : 1 <= (F.evalVar root).length) :
    forall n : Nat, (f2LoopPDA F root hroot).Accepts n <->
      (1 <= n /\ (F.evalVar root)[(n - 1) % (F.evalVar root).length]! = true) := by
  set A2 := f2UnaryPDA F root hroot
  set L := f2LoopPDA F root hroot
  set W := (F.evalVar root).length
  have hdet : IsUDPDA L := f2LoopPDA_isUDPDA F root hroot
  have hbotL : L.bot = none := rfl
  have hlift : forall c1 b c2, A2.Step c1 b c2 -> L.Step c1 b c2 :=
    fun c1 b c2 h => (f2LoopPDA_step_iff F root hroot).mpr (Or.inl h)
  have hliftT : forall {c1 c2 t k}, A2.StepsT c1 t k c2 -> L.StepsT c1 t k c2 := by
    intro c1 c2 t k hs
    simpa using UnaryPDA.stepsT_lift id hlift hs
  obtain ⟨T, hfull, hacc⟩ := f2UnaryPDA_reaches_done F huniq hroot
  have hback : L.Step (none, [none]) false (A2.start, [none]) :=
    (f2LoopPDA_step_iff F root hroot).mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  have hcycle : L.StepsT (A2.start, [none]) (T + 2) W (A2.start, [none]) := by
    have hstep := UnaryPDA.StepsT.step hback (UnaryPDA.StepsT.refl (A2.start, [none]))
    simpa [Nat.add_assoc] using (hliftT hfull).trans hstep
  have hsound : forall t n qf stkf, L.StepsT (A2.start, [none]) t n (qf, stkf) ->
      L.accept qf = true -> 1 <= n /\ (F.evalVar root)[(n - 1) % W]! = true := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro n qf stkf hs hqf
      by_cases hle : t <= T + 1
      · rw [show T + 1 = t + (T + 1 - t) from by omega] at hfull
        obtain ⟨n1, _, c1, _, h1, _⟩ := UnaryPDA.StepsT.split t (T + 1 - t) hfull
        obtain ⟨hn, hc⟩ := hdet.stepsT_det (validStack_bot L.bot) hs (hliftT h1)
        rw [hn] at *; rw [(Prod.mk.inj hc).1] at hqf
        have hA : A2.Accepts n1 := ⟨c1.1, c1.2, h1.toSteps, hqf⟩
        obtain ⟨hn1, hnw, hbit⟩ := (hacc n1).mp hA
        refine ⟨hn1, ?_⟩
        rw [<- hn, Nat.mod_eq_of_lt (by omega)]; exact hbit
      · rw [show t = (T + 2) + (t - (T + 2)) from by omega] at hs
        obtain ⟨n1, n2, c1, hn, hpre, hpost⟩ := UnaryPDA.StepsT.split (T + 2) (t - (T + 2)) hs
        obtain ⟨hn1, hc1⟩ := hdet.stepsT_det (validStack_bot L.bot) hpre hcycle
        rw [hn1] at hn; rw [hc1] at hpost
        obtain ⟨hn2, hbit⟩ := ih (t - (T + 2)) (by omega) n2 qf stkf hpost hqf
        refine ⟨by omega, ?_⟩
        rw [hn, show (W + n2) - 1 = (n2 - 1) + W from by omega, Nat.add_mod_right]; exact hbit
  have hcycles : forall k, L.StepsT (A2.start, [none]) (k * (T + 2)) (k * W) (A2.start, [none]) := by
    intro k; induction k with
    | zero => simpa using UnaryPDA.StepsT.refl (A2.start, [none])
    | succ k' ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      exact ih.trans hcycle
  intro n; constructor
  · rintro ⟨qf, stkf, hs, hqf⟩
    obtain ⟨t, ht⟩ := hs.toStepsT
    exact hsound t n qf stkf ht hqf
  · rintro ⟨hn, hbit⟩
    set q := (n - 1) / W; set r := (n - 1) % W
    have hrlt : r < W := Nat.mod_lt _ hlen
    have hA : A2.Accepts (r + 1) := (hacc (r + 1)).mpr ⟨by omega, hrlt, hbit⟩
    rcases hA with ⟨qf, stkf, hsr, hqf⟩
    obtain ⟨tr, htr⟩ := hsr.toStepsT
    have htot := (hcycles q).trans (hliftT htr)
    have hsum : q * W + (r + 1) = n := by
      change ((n - 1) / W) * W + ((n - 1) % W + 1) = n
      have hdm := Nat.div_add_mod (n - 1) W
      rw [Nat.mul_comm] at hdm; omega
    exact ⟨qf, stkf, hsum ▸ htot.toSteps, hqf⟩

/-- Prepends a single initial state `none` accepting `0` iff `b0 = true` and epsilon-jumping
to `some A.start`, leaving `none` unreachable thereafter (`[E3, P2-2]`). -/
def prependStartBit {Q Gamma : Type} (b0 : Bool) (A : UnaryPDA Q Gamma) :
    UnaryPDA (Option Q) Gamma where
  bot := A.bot
  start := none
  accept q := match q with | none => b0 | some q' => A.accept q'
  transitions :=
    { src := none, readA := false, topSym := A.bot, dst := some A.start, pushSyms := [] } ::
    A.transitions.map (UnaryTransition.mapQ some)
  wf := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨Nat.zero_le 2, fun h => False.elim (h rfl), fun _ => Or.inl rfl⟩
    · rcases List.mem_map.mp ht' with ⟨t0, ht0, rfl⟩; exact A.wf t0 ht0

-- Step characterization and unlifting for `prependStartBit`.
private theorem prependStartBit_step_some {Q Gamma : Type} (b0 : Bool) (A : UnaryPDA Q Gamma)
    {q : Q} {stk : List Gamma} {b : Bool} {c2 : Prod (Option Q) (List Gamma)}
    (hs : (prependStartBit b0 A).Step (some q, stk) b c2) :
    Exists (fun q' => Exists (fun stk' => c2 = (some q', stk') /\ A.Step (q, stk) b (q', stk'))) := by
  rcases hs with ⟨t, ht, hq, hb, hdst, hcond⟩
  rcases List.mem_cons.mp ht with rfl | ht'
  · cases hq
  · rcases List.mem_map.mp ht' with ⟨t0, ht0, rfl⟩
    have hq' : q = t0.src := Option.some.inj hq
    exact ⟨t0.dst, c2.2, Prod.ext hdst rfl, t0, ht0, hq', hb, rfl, hcond⟩

private theorem prependStartBit_step_none {Q Gamma : Type} (b0 : Bool) (A : UnaryPDA Q Gamma)
    {stk : List Gamma} {b : Bool} {c2 : Prod (Option Q) (List Gamma)}
    (hs : (prependStartBit b0 A).Step (none, stk) b c2) :
    stk = [A.bot] /\ b = false /\ c2 = (some A.start, [A.bot]) := by
  rcases hs with ⟨t, ht, hq, hb, hdst, hcond⟩
  rcases List.mem_cons.mp ht with rfl | ht'
  · dsimp only [prependStartBit] at hcond
    rcases hcond with ⟨hc, _⟩ | ⟨_, _, hs1, hs2⟩
    · exact False.elim (hc.elim (fun h => h rfl) (fun h => h rfl))
    · exact ⟨hs1, hb, Prod.ext hdst hs2⟩
  · rcases List.mem_map.mp ht' with ⟨t0, _, rfl⟩; cases hq

/-- `prependStartBit` preserves determinism (`IsUDPDA`). -/
theorem prependStartBit_isUDPDA {Q Gamma : Type} (b0 : Bool) {A : UnaryPDA Q Gamma}
    (hdet : IsUDPDA A) : IsUDPDA (prependStartBit b0 A) := by
  intro c1 b1 c2 b2 c2' hv h1 h2
  rcases c1 with ⟨_ | q, stk⟩
  · obtain ⟨_, rfl, rfl⟩ := prependStartBit_step_none b0 A h1
    obtain ⟨_, rfl, rfl⟩ := prependStartBit_step_none b0 A h2
    exact ⟨rfl, rfl⟩
  · obtain ⟨q1', s1', rfl, hs1⟩ := prependStartBit_step_some b0 A h1
    obtain ⟨q2', s2', rfl, hs2⟩ := prependStartBit_step_some b0 A h2
    obtain ⟨rfl, hcfg⟩ := hdet.step_unique (show ValidStack A.bot stk from hv) hs1 hs2
    exact ⟨rfl, congrArg (fun p => (some p.1, p.2)) hcfg⟩

-- Helper unlifting `prependStartBit` runs starting from `some q`.
private theorem prependStartBit_stepsT_some_aux {Q Gamma : Type} (b0 : Bool) (A : UnaryPDA Q Gamma)
    {c1 c2 : Prod (Option Q) (List Gamma)} {t n : Nat}
    (h : (prependStartBit b0 A).StepsT c1 t n c2) :
    forall q : Q, c1.1 = some q ->
      Exists (fun qf' => c2.1 = some qf' /\ A.StepsT (q, c1.2) t n (qf', c2.2)) := by
  induction h with
  | refl c => intro q hc; exact ⟨q, hc, UnaryPDA.StepsT.refl (q, c.2)⟩
  | @step ca cb cc b m k hs _ ih =>
    intro q hca
    rcases ca with ⟨ca1, ca2⟩; dsimp only at hca; subst hca
    obtain ⟨qm, sm, hcb, hs'⟩ := prependStartBit_step_some b0 A hs
    subst hcb
    obtain ⟨qf', hcc, hrest⟩ := ih qm rfl
    exact ⟨qf', hcc, UnaryPDA.StepsT.step hs' hrest⟩

/-- Exact acceptance characterization for `prependStartBit` when `A` rejects `0`. -/
theorem prependStartBit_accepts_iff {Q Gamma : Type} (b0 : Bool) {A : UnaryPDA Q Gamma}
    (hdet : IsUDPDA A) (hno0 : Not (A.Accepts 0)) :
    ((prependStartBit b0 A).Accepts 0 <-> b0 = true) /\
    (forall n : Nat, (prependStartBit b0 A).Accepts (n + 1) <-> A.Accepts (n + 1)) := by
  refine ⟨⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · rintro ⟨qf, stkf, hs, hacc⟩
    obtain ⟨t, ht⟩ := hs.toStepsT
    cases t with
    | zero =>
      obtain ⟨_, hcfg⟩ := stepsT_zero_inv ht
      rw [(Prod.mk.inj hcfg).1] at hacc; exact hacc
    | succ t' =>
      have hinit : (prependStartBit b0 A).Step (none, [A.bot]) false (some A.start, [A.bot]) :=
        ⟨_, List.mem_cons_self, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
      have hrun1 : (prependStartBit b0 A).StepsT (none, [A.bot]) 1 0 (some A.start, [A.bot]) :=
        UnaryPDA.StepsT.step hinit (UnaryPDA.StepsT.refl _)
      rw [show t' + 1 = 1 + t' from by omega] at ht
      obtain ⟨n1, n2, c1, hn, hpre, hpost⟩ := UnaryPDA.StepsT.split 1 t' ht
      obtain ⟨hn1, hc1⟩ := (prependStartBit_isUDPDA b0 hdet).stepsT_det
        (validStack_bot (prependStartBit b0 A).bot) hpre hrun1
      rw [hn1, Nat.zero_add] at hn; rw [hc1] at hpost
      obtain ⟨qf', hqf, hA⟩ := prependStartBit_stepsT_some_aux b0 A hpost A.start rfl
      dsimp only at hqf; rw [hqf] at hacc
      exact False.elim (hno0 ⟨qf', stkf, hn ▸ hA.toSteps, hacc⟩)
  · intro hb; subst hb
    exact ⟨none, [A.bot], UnaryPDA.Steps.refl _, rfl⟩
  · rintro ⟨qf, stkf, hs, hacc⟩
    obtain ⟨t, ht⟩ := hs.toStepsT
    cases t with
    | zero => obtain ⟨hn, _⟩ := stepsT_zero_inv ht; omega
    | succ t' =>
      have hinit : (prependStartBit b0 A).Step (none, [A.bot]) false (some A.start, [A.bot]) :=
        ⟨_, List.mem_cons_self, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
      have hrun1 : (prependStartBit b0 A).StepsT (none, [A.bot]) 1 0 (some A.start, [A.bot]) :=
        UnaryPDA.StepsT.step hinit (UnaryPDA.StepsT.refl _)
      rw [show t' + 1 = 1 + t' from by omega] at ht
      obtain ⟨n1, n2, c1, hn, hpre, hpost⟩ := UnaryPDA.StepsT.split 1 t' ht
      obtain ⟨hn1, hc1⟩ := (prependStartBit_isUDPDA b0 hdet).stepsT_det
        (validStack_bot (prependStartBit b0 A).bot) hpre hrun1
      rw [hn1, Nat.zero_add] at hn; rw [hc1] at hpost
      obtain ⟨qf', hqf, hA⟩ := prependStartBit_stepsT_some_aux b0 A hpost A.start rfl
      dsimp only at hqf; rw [hqf] at hacc
      exact ⟨qf', stkf, hn ▸ hA.toSteps, hacc⟩
  · rintro ⟨qf, stkf, hs, hacc⟩
    obtain ⟨t, ht⟩ := hs.toStepsT
    have hinit : (prependStartBit b0 A).Step (none, [A.bot]) false (some A.start, [A.bot]) :=
      ⟨_, List.mem_cons_self, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hstep : forall c1 b c2, A.Step c1 b c2 ->
        (prependStartBit b0 A).Step (some c1.1, c1.2) b (some c2.1, c2.2) :=
      fun c1 b c2 h => UnaryPDA.step_mapQ some rfl
        (fun tr htr => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨tr, htr, rfl⟩)) h
    exact ⟨some qf, stkf, (UnaryPDA.StepsT.step hinit (UnaryPDA.stepsT_lift some hstep ht)).toSteps,
      hacc⟩

/-- Sequential composition of a terminating prefix automaton `A1` (via transitionless `qdone`)
into a looping automaton `A2` sharing the same stack bottom symbol. -/
def seqToLoop {Q1 Q2 Gamma : Type} (A1 : UnaryPDA Q1 Gamma) (qdone : Q1)
    (A2 : UnaryPDA Q2 Gamma) (hbot : A2.bot = A1.bot) :
    UnaryPDA (Sum Q1 Q2) Gamma where
  bot := A1.bot
  start := Sum.inl A1.start
  accept q := match q with | Sum.inl q1 => A1.accept q1 | Sum.inr q2 => A2.accept q2
  transitions :=
    { src := Sum.inl qdone, readA := false, topSym := A1.bot,
      dst := Sum.inr A2.start, pushSyms := [] } ::
    (A1.transitions.map (UnaryTransition.mapQ Sum.inl) ++
     A2.transitions.map (UnaryTransition.mapQ Sum.inr))
  wf := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨Nat.zero_le 2, fun h => False.elim (h rfl), fun _ => Or.inl rfl⟩
    · rcases List.mem_append.mp ht' with ht1 | ht2
      · rcases List.mem_map.mp ht1 with ⟨t1, ht1', rfl⟩; exact A1.wf t1 ht1'
      · rcases List.mem_map.mp ht2 with ⟨t2, ht2', rfl⟩; exact hbot ▸ A2.wf t2 ht2'

-- Step characterization on `Sum.inl` and `Sum.inr` inside `seqToLoop`.
private theorem seqToLoop_step_inl {Q1 Q2 Gamma : Type} (A1 : UnaryPDA Q1 Gamma) (qdone : Q1)
    (A2 : UnaryPDA Q2 Gamma) (hbot : A2.bot = A1.bot)
    {q : Q1} {stk : List Gamma} {b : Bool} {c2 : Prod (Sum Q1 Q2) (List Gamma)}
    (hs : (seqToLoop A1 qdone A2 hbot).Step (Sum.inl q, stk) b c2) :
    (q = qdone /\ stk = [A1.bot] /\ b = false /\ c2 = (Sum.inr A2.start, [A1.bot])) \/
    Exists (fun q' => Exists (fun stk' => c2 = (Sum.inl q', stk') /\ A1.Step (q, stk) b (q', stk'))) := by
  rcases hs with ⟨t, ht, hq, hb, hdst, hcond⟩
  rcases List.mem_cons.mp ht with rfl | ht'
  · dsimp only [seqToLoop] at hq hb hdst hcond
    rcases hcond with ⟨hc, _⟩ | ⟨_, _, hs1, hs2⟩
    · exact False.elim (hc.elim (fun h => h rfl) (fun h => h rfl))
    · exact Or.inl ⟨Sum.inl.inj hq, hs1, hb, Prod.ext hdst hs2⟩
  · rcases List.mem_append.mp ht' with ht1 | ht2
    · rcases List.mem_map.mp ht1 with ⟨t1, ht1', rfl⟩
      exact Or.inr ⟨t1.dst, c2.2, Prod.ext hdst rfl, t1, ht1', Sum.inl.inj hq, hb, rfl, hcond⟩
    · rcases List.mem_map.mp ht2 with ⟨t2, _, rfl⟩; cases hq

private theorem seqToLoop_step_inr {Q1 Q2 Gamma : Type} (A1 : UnaryPDA Q1 Gamma) (qdone : Q1)
    (A2 : UnaryPDA Q2 Gamma) (hbot : A2.bot = A1.bot)
    {q : Q2} {stk : List Gamma} {b : Bool} {c2 : Prod (Sum Q1 Q2) (List Gamma)}
    (hs : (seqToLoop A1 qdone A2 hbot).Step (Sum.inr q, stk) b c2) :
    Exists (fun q' => Exists (fun stk' => c2 = (Sum.inr q', stk') /\ A2.Step (q, stk) b (q', stk'))) := by
  rcases hs with ⟨t, ht, hq, hb, hdst, hcond⟩
  rcases List.mem_cons.mp ht with rfl | ht'
  · cases hq
  · rcases List.mem_append.mp ht' with ht1 | ht2
    · rcases List.mem_map.mp ht1 with ⟨t1, _, rfl⟩; cases hq
    · rcases List.mem_map.mp ht2 with ⟨t2, ht2', rfl⟩
      exact ⟨t2.dst, c2.2, Prod.ext hdst rfl, t2, ht2', Sum.inr.inj hq, hb, rfl, hbot.symm ▸ hcond⟩

/-- `seqToLoop` preserves determinism (`IsUDPDA`) when `qdone` has no outgoing `A1`-steps. -/
theorem seqToLoop_isUDPDA {Q1 Q2 Gamma : Type} (A1 : UnaryPDA Q1 Gamma) (qdone : Q1)
    (hdone_no : forall stk b c2, ValidStack A1.bot stk -> Not (A1.Step (qdone, stk) b c2))
    (A2 : UnaryPDA Q2 Gamma) (hbot : A2.bot = A1.bot)
    (hdet1 : IsUDPDA A1) (hdet2 : IsUDPDA A2) :
    IsUDPDA (seqToLoop A1 qdone A2 hbot) := by
  intro c1 b1 c2 b2 c2' hv h1 h2
  rcases c1 with ⟨q | q, stk⟩
  · rcases seqToLoop_step_inl A1 qdone A2 hbot h1 with ⟨hq1, _, rfl, rfl⟩ | ⟨q1', s1', rfl, hs1⟩ <;>
      rcases seqToLoop_step_inl A1 qdone A2 hbot h2 with ⟨hq2, _, rfl, rfl⟩ | ⟨q2', s2', rfl, hs2⟩
    · exact ⟨rfl, rfl⟩
    · rw [hq1] at hs2; exact False.elim (hdone_no stk b2 (q2', s2') hv hs2)
    · rw [hq2] at hs1; exact False.elim (hdone_no stk b1 (q1', s1') hv hs1)
    · obtain ⟨rfl, hcfg⟩ := hdet1.step_unique (show ValidStack A1.bot stk from hv) hs1 hs2
      exact ⟨rfl, congrArg (fun p => (Sum.inl p.1, p.2)) hcfg⟩
  · obtain ⟨q1', s1', rfl, hs1⟩ := seqToLoop_step_inr A1 qdone A2 hbot h1
    obtain ⟨q2', s2', rfl, hs2⟩ := seqToLoop_step_inr A1 qdone A2 hbot h2
    obtain ⟨rfl, hcfg⟩ := hdet2.step_unique (hbot ▸ hv) hs1 hs2
    exact ⟨rfl, congrArg (fun p => (Sum.inr p.1, p.2)) hcfg⟩

-- Unlifts `seqToLoop` runs starting from `Sum.inr q`.
private theorem seqToLoop_stepsT_inr {Q1 Q2 Gamma : Type} (A1 : UnaryPDA Q1 Gamma) (qdone : Q1)
    (A2 : UnaryPDA Q2 Gamma) (hbot : A2.bot = A1.bot)
    {c1 c2 : Prod (Sum Q1 Q2) (List Gamma)} {t n : Nat}
    (h : (seqToLoop A1 qdone A2 hbot).StepsT c1 t n c2) :
    forall q : Q2, c1.1 = Sum.inr q ->
      Exists (fun qf' => c2.1 = Sum.inr qf' /\ A2.StepsT (q, c1.2) t n (qf', c2.2)) := by
  induction h with
  | refl c => intro q hc; exact ⟨q, hc, UnaryPDA.StepsT.refl (q, c.2)⟩
  | @step ca cb cc b m k hs _ ih =>
    intro q hca
    rcases ca with ⟨ca1, ca2⟩; dsimp only at hca; subst hca
    obtain ⟨qm, sm, hcb, hs'⟩ := seqToLoop_step_inr A1 qdone A2 hbot hs
    subst hcb
    obtain ⟨qf', hcc, hrest⟩ := ih qm rfl
    exact ⟨qf', hcc, UnaryPDA.StepsT.step hs' hrest⟩

/-- Language and `0`-rejection characterization for `seqToLoop`. -/
theorem seqToLoop_accepts_iff {Q1 Q2 Gamma : Type} (A1 : UnaryPDA Q1 Gamma) (qdone : Q1)
    (hdone_no : forall stk b c2, ValidStack A1.bot stk -> Not (A1.Step (qdone, stk) b c2))
    (A2 : UnaryPDA Q2 Gamma) (hbot : A2.bot = A1.bot) (hdet1 : IsUDPDA A1) (hdet2 : IsUDPDA A2)
    {T1 L1 : Nat} (hL1 : 1 <= L1) (hfull1 : A1.StepsT (A1.start, [A1.bot]) T1 L1 (qdone, [A1.bot]))
    (hno01 : Not (A1.Accepts 0)) (hmax1 : forall n, A1.Accepts n -> n <= L1)
    (hno02 : Not (A2.Accepts 0)) :
    Not ((seqToLoop A1 qdone A2 hbot).Accepts 0) /\
    (forall n : Nat, (seqToLoop A1 qdone A2 hbot).Accepts n <->
      ((n <= L1 /\ A1.Accepts n) \/ (L1 + 1 <= n /\ A2.Accepts (n - L1)))) := by
  set S := seqToLoop A1 qdone A2 hbot
  have hdet : IsUDPDA S := seqToLoop_isUDPDA A1 qdone hdone_no A2 hbot hdet1 hdet2
  have hlift1 : forall {c1 c2 t k}, A1.StepsT c1 t k c2 ->
      S.StepsT (Sum.inl c1.1, c1.2) t k (Sum.inl c2.1, c2.2) := fun hs =>
    UnaryPDA.stepsT_lift Sum.inl (fun c1 b c2 h => UnaryPDA.step_mapQ Sum.inl rfl
      (fun tr htr => List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨tr, htr, rfl⟩)))) h) hs
  have hlift2 : forall {c1 c2 t k}, A2.StepsT c1 t k c2 ->
      S.StepsT (Sum.inr c1.1, c1.2) t k (Sum.inr c2.1, c2.2) := fun hs =>
    UnaryPDA.stepsT_lift Sum.inr (fun c1 b c2 h => UnaryPDA.step_mapQ Sum.inr hbot.symm
      (fun tr htr => List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨tr, htr, rfl⟩)))) h) hs
  have hbridge : S.Step (Sum.inl qdone, [A1.bot]) false (Sum.inr A2.start, [A1.bot]) :=
    ⟨_, List.mem_cons_self, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  have hseqFull : S.StepsT (S.start, [A1.bot]) (T1 + 1) L1 (Sum.inr A2.start, [A1.bot]) :=
    (hlift1 hfull1).trans (UnaryPDA.StepsT.step hbridge (UnaryPDA.StepsT.refl _))
  have hmain : forall n : Nat, S.Accepts n <->
      ((n <= L1 /\ A1.Accepts n) \/ (L1 + 1 <= n /\ A2.Accepts (n - L1))) := by
    intro n; constructor
    · rintro ⟨qf, stkf, hs, hacc⟩
      obtain ⟨t, ht⟩ := hs.toStepsT
      by_cases hle : t <= T1
      · rw [show T1 = t + (T1 - t) from by omega] at hfull1
        obtain ⟨n1, _, c1, _, h1, _⟩ := UnaryPDA.StepsT.split t (T1 - t) hfull1
        obtain ⟨hn, hc⟩ := hdet.stepsT_det (validStack_bot S.bot) ht (hlift1 h1)
        rw [hn] at *; rw [(Prod.mk.inj hc).1] at hacc
        have hA1 : A1.Accepts n1 := ⟨c1.1, c1.2, h1.toSteps, hacc⟩
        exact Or.inl ⟨hmax1 n1 hA1, hA1⟩
      · rw [show t = (T1 + 1) + (t - (T1 + 1)) from by omega] at ht
        obtain ⟨n1, n2, c1, hn, hpre, hpost⟩ := UnaryPDA.StepsT.split (T1 + 1) (t - (T1 + 1)) ht
        obtain ⟨hn1, hc1⟩ := hdet.stepsT_det (validStack_bot S.bot) hpre hseqFull
        rw [hn1] at hn; rw [hc1] at hpost
        obtain ⟨qf', hqf, hA2⟩ := seqToLoop_stepsT_inr A1 qdone A2 hbot hpost A2.start rfl
        dsimp only at hqf; rw [hqf] at hacc
        have hA2' : A2.Accepts n2 := ⟨qf', stkf, hbot ▸ hA2.toSteps, hacc⟩
        have hpos : 1 <= n2 := by
          cases hn2 : n2 with
          | zero => rw [hn2] at hA2'; exact False.elim (hno02 hA2')
          | succ _ => omega
        rw [hn, show L1 + n2 - L1 = n2 from by omega]
        exact Or.inr ⟨by omega, hA2'⟩
    · rintro (⟨_, ⟨qf, stkf, hs, hacc⟩⟩ | ⟨hge, ⟨qf, stkf, hs, hacc⟩⟩)
      · obtain ⟨t, ht⟩ := hs.toStepsT
        exact ⟨Sum.inl qf, stkf, (hlift1 ht).toSteps, hacc⟩
      · obtain ⟨t, ht⟩ := hs.toStepsT
        have hrun := hseqFull.trans (hlift2 (hbot ▸ ht))
        rw [show L1 + (n - L1) = n from by omega] at hrun
        exact ⟨Sum.inr qf, stkf, hrun.toSteps, hacc⟩
  refine ⟨fun h0 => ?_, hmain⟩
  rcases (hmain 0).mp h0 with ⟨_, h1⟩ | ⟨hge, _⟩
  · exact hno01 h1
  · omega

-- Indexing helper for `List.tail` on `[i - 1]!` for `1 <= i`.
private theorem bool_getElem!_tail (xs : List Bool) {i : Nat} (hi : 1 <= i) :
    xs.tail[i - 1]! = xs[i]! := by
  cases xs with
  | nil => cases hi <;> rfl
  | cons _ tl =>
    cases i with
    | zero => omega
    | succ m => rfl

/-- **Lemma 2 (Linear-Size Indicator-Pair UDPDA, Section 4.3, with `[E3, P2-2]` repair):**
Every `IndicatorPair` `ip` of size `m = |P'| + |P''|` compiles into an equivalent
deterministic `UnaryPDA` `A` of size `<= 54 * m + 9 = O(m)` accepting `a^n` iff
`IndicatorPair.Accepts ip n`. -/
theorem lemma2_ip_to_udpda (ip : IndicatorPair) :
    Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) =>
        IsUDPDA A /\ pdaSize A <= 54 * ip.size + 9 /\
        (forall n : Nat, A.Accepts n <-> ip.Accepts n))))) := by
  let fp2 := toFanout2SLP ip.loop
  let F2 := fp2.1.1; let r2 := fp2.1.2
  have hr2 : r2 < F2.rules.length := fp2.2.2.1
  have hev2 : F2.evalVar r2 = ip.loop.eval := fp2.2.2.2.1
  have huniq2 : F2.UniqueSlots := fp2.2.2.2.2
  have hlen2 : 1 <= (F2.evalVar r2).length := hev2 ▸ ip.loop.length_pos
  have hL2 := f2LoopPDA_accepts_iff F2 huniq2 hr2 hlen2
  have hno02 : Not ((f2LoopPDA F2 r2 hr2).Accepts 0) := fun h => by
    have := (hL2 0).mp h; omega
  have hpPos := ip.pref.length_pos
  by_cases hp1 : ip.pref.eval.length = 1
  · let A := prependStartBit ip.pref.eval[0]! (f2LoopPDA F2 r2 hr2)
    refine ⟨Option (F2PDAState F2.rules.length), inferInstance, inferInstance, A,
      prependStartBit_isUDPDA _ (f2LoopPDA_isUDPDA F2 r2 hr2), ?_, ?_⟩
    · dsimp only [pdaSize]
      rw [Fintype.card_option, card_f2PDAState, Fintype.card_option, Fintype.card_bool]
      have hsz2 : F2.rules.length <= 3 * ip.loop.size := fp2.2.1
      have hsz : ip.size = ip.pref.size + ip.loop.size := rfl
      omega
    · have hwrap := prependStartBit_accepts_iff ip.pref.eval[0]!
        (f2LoopPDA_isUDPDA F2 r2 hr2) hno02
      intro n; cases n with
      | zero =>
        change A.Accepts 0 <-> ip.charAt 0 = true
        rw [hwrap.1, IndicatorPair.charAt]; simp [hp1]
      | succ m =>
        change A.Accepts (m + 1) <-> ip.charAt (m + 1) = true
        rw [hwrap.2 m, hL2 (m + 1), IndicatorPair.charAt, hev2]
        simp only [hp1, show Not (m + 1 < 1) from by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · have hp2 : 2 <= ip.pref.eval.length := by omega
    let dp1 := dropFirstSLP ip.pref hp2
    let P1 := dp1.1
    let fp1 := toFanout2SLP P1
    let F1 := fp1.1.1; let r1 := fp1.1.2
    have hr1 : r1 < F1.rules.length := fp1.2.2.1
    have hev1 : F1.evalVar r1 = P1.eval := fp1.2.2.2.1
    have hL1pos : 1 <= (F1.evalVar r1).length := hev1 ▸ P1.length_pos
    obtain ⟨T1, hfull1, hA1⟩ := f2UnaryPDA_reaches_done F1 fp1.2.2.2.2 hr1
    have hno01 : Not ((f2UnaryPDA F1 r1 hr1).Accepts 0) := fun h => by
      have := (hA1 0).mp h; omega
    have hmax1 : forall k, (f2UnaryPDA F1 r1 hr1).Accepts k -> k <= (F1.evalVar r1).length :=
      fun k h => ((hA1 k).mp h).2.1
    have hSeq := seqToLoop_accepts_iff (f2UnaryPDA F1 r1 hr1) none
      (fun stk b c2 hv => f2UnaryPDA_done_no_step F1 r1 hr1 hv) (f2LoopPDA F2 r2 hr2) rfl
      (f2UnaryPDA_isUDPDA F1 r1 hr1) (f2LoopPDA_isUDPDA F2 r2 hr2)
      hL1pos hfull1 hno01 hmax1 hno02
    let S := seqToLoop (f2UnaryPDA F1 r1 hr1) none (f2LoopPDA F2 r2 hr2) rfl
    have hSdet := seqToLoop_isUDPDA (f2UnaryPDA F1 r1 hr1) none
      (fun stk b c2 hv => f2UnaryPDA_done_no_step F1 r1 hr1 hv) (f2LoopPDA F2 r2 hr2) rfl
      (f2UnaryPDA_isUDPDA F1 r1 hr1) (f2LoopPDA_isUDPDA F2 r2 hr2)
    let A := prependStartBit ip.pref.eval[0]! S
    refine ⟨Option (Sum (F2PDAState F1.rules.length) (F2PDAState F2.rules.length)),
      inferInstance, inferInstance, A, prependStartBit_isUDPDA _ hSdet, ?_, ?_⟩
    · dsimp only [pdaSize]
      rw [Fintype.card_option, Fintype.card_sum, card_f2PDAState, card_f2PDAState,
        Fintype.card_option, Fintype.card_bool]
      have hs1 : F1.rules.length <= 3 * P1.size := fp1.2.1
      have hs1' : P1.size <= 2 * ip.pref.size := dp1.2.1
      have hs2 : F2.rules.length <= 3 * ip.loop.size := fp2.2.1
      have hsz : ip.size = ip.pref.size + ip.loop.size := rfl
      omega
    · have hwrap := prependStartBit_accepts_iff ip.pref.eval[0]! hSdet hSeq.1
      have hev1' : (F1.evalVar r1).length + 1 = ip.pref.eval.length := by
        rw [hev1, dp1.2.2]
        cases hpe : ip.pref.eval with
        | nil => rw [hpe] at hp2; simp at hp2
        | cons _ _ => simp
      have htl_len : ip.pref.eval.tail.length + 1 = ip.pref.eval.length := by
        rw [<- dp1.2.2, <- hev1]; exact hev1'
      have hlen1 : (F1.evalVar r1).length = ip.pref.eval.tail.length := by
        rw [hev1, dp1.2.2]
      intro n; cases n with
      | zero =>
        change A.Accepts 0 <-> ip.charAt 0 = true
        rw [hwrap.1, IndicatorPair.charAt]
        simp only [show 0 < ip.pref.eval.length from hpPos, ↓reduceIte]
      | succ m =>
        change A.Accepts (m + 1) <-> ip.charAt (m + 1) = true
        rw [hwrap.2 m, hSeq.2 (m + 1), hA1 (m + 1), hL2 (m + 1 - (F1.evalVar r1).length),
          IndicatorPair.charAt, hev1, dp1.2.2, hev2]
        by_cases hm : m + 1 < ip.pref.eval.length
        · simp only [hm, ↓reduceIte]
          constructor
          · rintro (⟨_, _, hn2, hbit⟩ | ⟨hge, _⟩)
            · rwa [<- bool_getElem!_tail ip.pref.eval (by omega)]
            · omega
          · intro hbit
            exact Or.inl ⟨by omega, by omega, by omega,
              by rw [bool_getElem!_tail ip.pref.eval (by omega)]; exact hbit⟩
        · have hsub : m + 1 - ip.pref.eval.tail.length - 1 = m + 1 - ip.pref.eval.length := by omega
          simp only [hm, ↓reduceIte]
          constructor
          · rintro (⟨_, _, hn2, _⟩ | ⟨_, _, hbit⟩)
            · omega
            · rwa [<- hsub]
          · intro hbit
            exact Or.inr ⟨by omega, by omega, by rw [hsub]; exact hbit⟩

end PNP.ChistikovM14UnaryPDASLPCore
