/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.Hart78LogSpaceTransducerAndPadCore

/-!
# Complete S-Automata, Automaton Monoids, Levi's Lemma, and Example 2.7 (`DAngeliRW24MealyMonoidCore`)

This module develops the zero-Mathlib foundations for finite-state letter-to-letter transducers
(complete S-automata) and the semigroups and monoids they generate, following Section 2 of
Daniele D'Angeli, Emanuele Rodaro, and Jan Philipp Wachter, *"The Freeness Problem for Automaton
Semigroups"* (*49th MFCS 2024*, LIPIcs Vol. 306, Art. 44, `doi:10.4230/LIPIcs.MFCS.2024.44`;
extended version `arXiv:2402.01372v2`).

## Main Components

1. **Complete S-Automata & Cross Diagrams (`CompleteSAutomaton`, `actWord`, `dualAct`, `dualAut`):**
   - Total deterministic transition semantics `(next, out) : Q -> Sigma -> Q x Sigma`, cross-diagram
     left action `p o u` (`actWord`) and dual right action `p . u` (`dualAct`), composition and
     concatenation laws, dual automaton `dualAut`, subautomaton embeddings (`SubautomatonEmb`), and
     automaton isomorphisms (`AutIso`).
2. **Automaton Congruence, Monoid `M(T)`, and Semigroup `S(T)`:**
   - Behavioral equivalence `AutEq T p q` (characterized via `PNP.Huet80AbstractRewritingCore.Conv`),
     quotient monoid `AutMonoid T` and quotient semigroup `AutSemigroup T`, congruence of the dual
     action (`autEq_dualAct`), and identity-state elimination (`ActsAsIdentity`).
3. **Free Semigroups/Monoids, Fact 2.1, and Fact 2.2 (Levi's Lemma):**
   - Lightweight zero-Mathlib algebraic interfaces (`SimpleMonoid`, `SimpleSemigroup`, `MonoidsIso`,
     `IsFreeMonoid`, `IsFreeSemigroup`, `IsLeftCancellative`, `IsEquidivisible`, `ProperLengthFn`).
   - Fact 2.1: free monoids and free semigroups are cancellative.
   - Fact 2.2 (Levi's Lemma): constructive proof via atomic decomposition that a monoid is free if
     and only if it is equidivisible and admits a proper length function.
4. **Example 2.7 (`ex27Aut`, `ex27WithIdAut`) & `|R| = 1` Sharpness Witness:**
   - Proves that for any alphabet `R` with `|R| >= 2`, `ex27Aut R` generates the free semigroup `R^+`
     and free monoid `R^*`, and `ex27WithIdAut R` generates `R^*` as both semigroup and monoid, while
     `ex27Aut Unit` (`|R| = 1`) collapses to a trivial 1-element semigroup and is not free.
5. **Concrete Nat-Table Representation (`ConcreteSAutomaton`):**
   - Finite `Nat`-indexed transition-table representation used for computable reductions and
     executable witnesses, together with `AutIso` invariance theorems.
-/

set_option autoImplicit false

namespace PNP.DAngeliRW24MealyMonoidCore

open PNP.Huet80AbstractRewritingCore (ARS Conv)

/-! ## Section 1: Complete S-Automata and Cross-Diagram Actions -/

/-- A complete deterministic letter-to-letter transducer (complete S-automaton) over state type `Q`
and alphabet `Sigma`, given by total transition and output functions `next` and `out`. -/
structure CompleteSAutomaton (Q Sigma : Type) where
  -- Next state entered on `(q, a)`.
  next : Q -> Sigma -> Q
  -- Output letter emitted on `(q, a)`.
  out : Q -> Sigma -> Sigma

/-- Single-state word action (`q o u`) of a complete S-automaton on an input word `u`. -/
def stateAct {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (q : Q) :
    List Sigma -> List Sigma
  | [] => []
  | a :: as => T.out q a :: stateAct T (T.next q a) as

/-- Single-state dual transition (`q . u`) returning the exit state after reading `u`. -/
def stateDual {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (q : Q) : List Sigma -> Q
  | [] => q
  | a :: as => stateDual T (T.next q a) as

/-- Left action (`p o u`) of a state sequence `p : List Q` on a word `u : List Sigma`. In sequence
`q :: ps`, `ps` acts first on `u` (top of the cross diagram) and `q` acts on the resulting word. -/
def actWord {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) :
    List Q -> List Sigma -> List Sigma
  | [], u => u
  | q :: ps, u => stateAct T q (actWord T ps u)

/-- Dual right action (`p . u`) of a word `u : List Sigma` on a state sequence `p : List Q`. -/
def dualAct {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) :
    List Q -> List Sigma -> List Q
  | [], _ => []
  | q :: ps, u => stateDual T q (actWord T ps u) :: dualAct T ps u

/-- `stateAct` preserves word length. -/
theorem stateAct_length {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (q : Q)
    (u : List Sigma) : (stateAct T q u).length = u.length := by
  induction u generalizing q with
  | nil => rfl
  | cons a as ih => simp [stateAct, ih]

/-- `actWord` preserves word length. -/
theorem actWord_length {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (p : List Q)
    (u : List Sigma) : (actWord T p u).length = u.length := by
  induction p with
  | nil => rfl
  | cons q ps ih => simp [actWord, stateAct_length, ih]

/-- `dualAct` preserves state-sequence length. -/
theorem dualAct_length {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (p : List Q)
    (u : List Sigma) : (dualAct T p u).length = p.length := by
  induction p with
  | nil => rfl
  | cons q ps ih => simp [dualAct, ih]

/-- `stateAct` distributes over word concatenation via `stateDual`. -/
theorem stateAct_append {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (q : Q)
    (u v : List Sigma) :
    stateAct T q (u ++ v) = stateAct T q u ++ stateAct T (stateDual T q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a as ih => simp [stateAct, stateDual, ih]

/-- `stateDual` composes over word concatenation. -/
theorem stateDual_append {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (q : Q)
    (u v : List Sigma) :
    stateDual T q (u ++ v) = stateDual T (stateDual T q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a as ih => simp [stateDual, ih]

/-- Empty state sequence acts as identity on words. -/
@[simp] theorem actWord_nil_left {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (u : List Sigma) : actWord T [] u = u := rfl

/-- Any state sequence acts trivially on the empty word. -/
@[simp] theorem actWord_nil_right {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (p : List Q) : actWord T p [] = [] := by
  induction p with
  | nil => rfl
  | cons q ps ih => simp [actWord, ih, stateAct]

/-- Empty state sequence has empty dual action. -/
@[simp] theorem dualAct_nil_left {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (u : List Sigma) : dualAct T [] u = [] := rfl

/-- Any state sequence is fixed by the dual action of the empty word. -/
@[simp] theorem dualAct_nil_right {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (p : List Q) : dualAct T p [] = p := by
  induction p with
  | nil => rfl
  | cons q ps ih => simp [dualAct, stateDual, ih]

/-- Left action law `(p ++ q) o u = p o (q o u)`. -/
theorem actWord_append {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (p q : List Q) (u : List Sigma) :
    actWord T (p ++ q) u = actWord T p (actWord T q u) := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [actWord, ih]

/-- Dual interaction law `(p ++ q) . u = (p . (q o u)) ++ (q . u)`. -/
theorem dualAct_append {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (p q : List Q) (u : List Sigma) :
    dualAct T (p ++ q) u = dualAct T p (actWord T q u) ++ dualAct T q u := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [dualAct, actWord_append, ih]

/-- Cross-diagram horizontal split `p o (u ++ v) = (p o u) ++ ((p . u) o v)`. -/
theorem actWord_append_word {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (p : List Q) (u v : List Sigma) :
    actWord T p (u ++ v) = actWord T p u ++ actWord T (dualAct T p u) v := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [actWord, dualAct]
    rw [ih, stateAct_append]

/-- Right action law `p . (u ++ v) = (p . u) . v`. -/
theorem dualAct_append_word {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (p : List Q) (u v : List Sigma) :
    dualAct T p (u ++ v) = dualAct T (dualAct T p u) v := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [dualAct]
    rw [actWord_append_word, stateDual_append, ih]

/-- Single-letter evaluation of `stateAct`. -/
@[simp] theorem stateAct_singleton {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (q : Q) (a : Sigma) : stateAct T q [a] = [T.out q a] := rfl

/-- Single-letter evaluation of `stateDual`. -/
@[simp] theorem stateDual_singleton {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (q : Q) (a : Sigma) : stateDual T q [a] = T.next q a := rfl

/-- Dual automaton `dT` obtained by swapping the roles of states `Q` and alphabet `Sigma`. -/
def dualAut {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) : CompleteSAutomaton Sigma Q where
  next a p := T.out p a
  out a p := T.next p a

/-- Taking the dual twice recovers the original complete S-automaton. -/
theorem dualAut_dualAut {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) :
    dualAut (dualAut T) = T := by
  cases T; rfl

/-- Running `dualAut T` from letter `a` on `p.reverse` computes `(dualAct T p [a]).reverse`
and ends at the single letter output by `actWord T p [a]`. -/
theorem dualAut_stateAct_reverse {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma)
    (a : Sigma) (p : List Q) :
    Prod.mk (stateAct (dualAut T) a p.reverse) [stateDual (dualAut T) a p.reverse] =
      Prod.mk (dualAct T p [a]).reverse (actWord T p [a]) := by
  induction p with
  | nil => rfl
  | cons q ps ih =>
    have ihAct : stateAct (dualAut T) a ps.reverse = (dualAct T ps [a]).reverse :=
      congrArg Prod.fst ih
    have ihDual : [stateDual (dualAut T) a ps.reverse] = actWord T ps [a] :=
      congrArg Prod.snd ih
    have hact : actWord T ps [a] = [stateDual (dualAut T) a ps.reverse] := ihDual.symm
    simp only [List.reverse_cons, stateAct_append, stateDual_append, ihAct, hact,
      actWord, dualAct, stateAct_singleton, stateDual_singleton]
    rfl

/-- An embedding of a complete S-automaton `S` as a subautomaton of `T`. -/
structure SubautomatonEmb {P Gamma Q Sigma : Type}
    (S : CompleteSAutomaton P Gamma) (T : CompleteSAutomaton Q Sigma) where
  -- State injection `P -> Q`.
  embQ : P -> Q
  -- Alphabet injection `Gamma -> Sigma`.
  embSigma : Gamma -> Sigma
  -- Preservation of transition target states.
  next_ok : forall p a, T.next (embQ p) (embSigma a) = embQ (S.next p a)
  -- Preservation of output letters.
  out_ok : forall p a, T.out (embQ p) (embSigma a) = embSigma (S.out p a)

/-- `stateAct` and `stateDual` commute with a subautomaton embedding. -/
theorem SubautomatonEmb.state_comm {P Gamma Q Sigma : Type}
    {S : CompleteSAutomaton P Gamma} {T : CompleteSAutomaton Q Sigma}
    (E : SubautomatonEmb S T) (p : P) (u : List Gamma) :
    Prod.mk (stateAct T (E.embQ p) (u.map E.embSigma))
      (stateDual T (E.embQ p) (u.map E.embSigma)) =
      Prod.mk ((stateAct S p u).map E.embSigma) (E.embQ (stateDual S p u)) := by
  induction u generalizing p with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, stateAct, stateDual, E.out_ok, E.next_ok]
    have h := ih (S.next p a)
    exact (Prod.mk.injEq _ _ _ _).mpr
      (And.intro (congrArg (fun l => E.embSigma (S.out p a) :: l) (congrArg Prod.fst h))
        (congrArg Prod.snd h))

/-- `actWord` commutes with a subautomaton embedding. -/
theorem SubautomatonEmb.actWord_comm {P Gamma Q Sigma : Type}
    {S : CompleteSAutomaton P Gamma} {T : CompleteSAutomaton Q Sigma}
    (E : SubautomatonEmb S T) (p : List P) (u : List Gamma) :
    actWord T (p.map E.embQ) (u.map E.embSigma) = (actWord S p u).map E.embSigma := by
  induction p with
  | nil => rfl
  | cons q ps ih =>
    simp only [List.map_cons, actWord, ih]
    exact congrArg Prod.fst (E.state_comm q (actWord S ps u))

/-- `dualAct` commutes with a subautomaton embedding. -/
theorem SubautomatonEmb.dualAct_comm {P Gamma Q Sigma : Type}
    {S : CompleteSAutomaton P Gamma} {T : CompleteSAutomaton Q Sigma}
    (E : SubautomatonEmb S T) (p : List P) (u : List Gamma) :
    dualAct T (p.map E.embQ) (u.map E.embSigma) = (dualAct S p u).map E.embQ := by
  induction p with
  | nil => rfl
  | cons q ps ih =>
    simp only [List.map_cons, dualAct, E.actWord_comm, ih]
    exact congrArg (fun q => q :: (dualAct S ps u).map E.embQ)
      (congrArg Prod.snd (E.state_comm q (actWord S ps u)))

/-- An isomorphism between two complete S-automata `T1` and `T2`. -/
structure AutIso {Q1 Sigma1 Q2 Sigma2 : Type}
    (T1 : CompleteSAutomaton Q1 Sigma1) (T2 : CompleteSAutomaton Q2 Sigma2) where
  -- Forward state bijection.
  toQ : Q1 -> Q2
  -- Inverse state bijection.
  invQ : Q2 -> Q1
  -- Forward alphabet bijection.
  toSigma : Sigma1 -> Sigma2
  -- Inverse alphabet bijection.
  invSigma : Sigma2 -> Sigma1
  -- Left inverse on states.
  left_invQ : forall q, invQ (toQ q) = q
  -- Right inverse on states.
  right_invQ : forall q, toQ (invQ q) = q
  -- Left inverse on alphabet.
  left_invSigma : forall a, invSigma (toSigma a) = a
  -- Right inverse on alphabet.
  right_invSigma : forall a, toSigma (invSigma a) = a
  -- Transition state preservation.
  next_ok : forall q a, T2.next (toQ q) (toSigma a) = toQ (T1.next q a)
  -- Output preservation.
  out_ok : forall q a, T2.out (toQ q) (toSigma a) = toSigma (T1.out q a)

/-- Forward subautomaton embedding induced by an `AutIso`. -/
def AutIso.toEmb {Q1 Sigma1 Q2 Sigma2 : Type}
    {T1 : CompleteSAutomaton Q1 Sigma1} {T2 : CompleteSAutomaton Q2 Sigma2}
    (iso : AutIso T1 T2) : SubautomatonEmb T1 T2 where
  embQ := iso.toQ
  embSigma := iso.toSigma
  next_ok := iso.next_ok
  out_ok := iso.out_ok

/-- Symmetry of `AutIso`. -/
def AutIso.symm {Q1 Sigma1 Q2 Sigma2 : Type}
    {T1 : CompleteSAutomaton Q1 Sigma1} {T2 : CompleteSAutomaton Q2 Sigma2}
    (iso : AutIso T1 T2) : AutIso T2 T1 where
  toQ := iso.invQ
  invQ := iso.toQ
  toSigma := iso.invSigma
  invSigma := iso.toSigma
  left_invQ := iso.right_invQ
  right_invQ := iso.left_invQ
  left_invSigma := iso.right_invSigma
  right_invSigma := iso.left_invSigma
  next_ok q a := by
    have h := iso.next_ok (iso.invQ q) (iso.invSigma a)
    rw [iso.right_invQ, iso.right_invSigma] at h
    have h' := congrArg iso.invQ h
    rw [iso.left_invQ] at h'
    exact h'.symm
  out_ok q a := by
    have h := iso.out_ok (iso.invQ q) (iso.invSigma a)
    rw [iso.right_invQ, iso.right_invSigma] at h
    have h' := congrArg iso.invSigma h
    rw [iso.left_invSigma] at h'
    exact h'.symm

/-! ## Section 2: Automaton Congruence, Monoid `M(T)`, and Semigroup `S(T)` -/

/-- Behavioral congruence `p =_T q` on state sequences `List Q`: `p` and `q` induce the same
left action on all words `u : List Sigma`. -/
def AutEq {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (p q : List Q) : Prop :=
  forall u : List Sigma, actWord T p u = actWord T q u

/-- Reflexivity of `AutEq`. -/
theorem autEq_refl {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (p : List Q) :
    AutEq T p p := fun _ => rfl

/-- Symmetry of `AutEq`. -/
theorem autEq_symm {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma} {p q : List Q}
    (h : AutEq T p q) : AutEq T q p := fun u => (h u).symm

/-- Transitivity of `AutEq`. -/
theorem autEq_trans {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma} {p q r : List Q}
    (h1 : AutEq T p q) (h2 : AutEq T q r) : AutEq T p r :=
  fun u => (h1 u).trans (h2 u)

/-- Congruence of `AutEq` with respect to concatenation. -/
theorem autEq_append {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma}
    {p1 p2 q1 q2 : List Q} (h1 : AutEq T p1 q1) (h2 : AutEq T p2 q2) :
    AutEq T (p1 ++ p2) (q1 ++ q2) := by
  intro u
  rw [actWord_append, actWord_append, h2 u, h1 (actWord T q2 u)]

/-- `AutEq` is preserved under the dual action `(. u)`. -/
theorem autEq_dualAct {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma} {p q : List Q}
    (h : AutEq T p q) (u : List Sigma) :
    AutEq T (dualAct T p u) (dualAct T q u) := by
  intro v
  have huv := h (u ++ v)
  rw [actWord_append_word, actWord_append_word, h u] at huv
  exact List.append_cancel_left huv

/-- Conversion closure (`Huet80AbstractRewritingCore.Conv`) of `AutEq` coincides with `AutEq`. -/
theorem conv_autEq_iff {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (p q : List Q) :
    Conv (AutEq T) p q <-> AutEq T p q := by
  constructor
  . intro h
    induction h with
    | refl => exact autEq_refl T p
    | tail _ hstep ih =>
      rcases hstep with hfwd | hbwd
      . exact autEq_trans ih hfwd
      . exact autEq_trans ih (autEq_symm hbwd)
  . intro h
    exact PNP.Huet80AbstractRewritingCore.Conv.of_red h

/-- Helper: `List.map` with an injective function is injective. -/
private theorem list_map_inj {A B : Type} {f : A -> B}
    (hf : forall x y, f x = f y -> x = y) {xs ys : List A}
    (h : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf x y h.1, ih h.2]

/-- Behavioral congruence lifts backward along an injective-alphabet subautomaton embedding. -/
theorem SubautomatonEmb.autEq_back {P Gamma Q Sigma : Type}
    {S : CompleteSAutomaton P Gamma} {T : CompleteSAutomaton Q Sigma}
    (E : SubautomatonEmb S T) (hinj : forall a b, E.embSigma a = E.embSigma b -> a = b)
    {p q : List P} (h : AutEq T (p.map E.embQ) (q.map E.embQ)) :
    AutEq S p q := by
  intro u
  have hu := h (u.map E.embSigma)
  rw [E.actWord_comm, E.actWord_comm] at hu
  exact list_map_inj hinj hu

/-- An `AutIso` preserves `AutEq` in both directions. -/
theorem AutIso.autEq_iff {Q1 Sigma1 Q2 Sigma2 : Type}
    {T1 : CompleteSAutomaton Q1 Sigma1} {T2 : CompleteSAutomaton Q2 Sigma2}
    (iso : AutIso T1 T2) (p q : List Q1) :
    AutEq T1 p q <-> AutEq T2 (p.map iso.toQ) (q.map iso.toQ) := by
  constructor
  . intro h u
    have hmap : u = (u.map iso.invSigma).map iso.toSigma := by
      induction u with
      | nil => rfl
      | cons c cs ih => rw [List.map_cons, List.map_cons, iso.right_invSigma, <- ih]
    have h1 := iso.toEmb.actWord_comm p (u.map iso.invSigma)
    have h2 := iso.toEmb.actWord_comm q (u.map iso.invSigma)
    dsimp [AutIso.toEmb] at h1 h2
    rw [hmap, h1, h2, h (u.map iso.invSigma)]
  . intro h
    exact iso.toEmb.autEq_back
      (fun a b hab => by
        dsimp [AutIso.toEmb] at hab
        have h' := congrArg iso.invSigma hab
        rw [iso.left_invSigma, iso.left_invSigma] at h'
        exact h') h

/-- Predicate stating that state `e : Q` acts as the identity on all letters `Sigma`. -/
def ActsAsIdentity {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) (e : Q) : Prop :=
  forall a : Sigma, T.out e a = a /\ T.next e a = e

/-- A single identity state `e` acts trivially on any word `u`. -/
theorem ActsAsIdentity.stateAct_eq {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma} {e : Q}
    (he : ActsAsIdentity T e) (u : List Sigma) :
    Prod.mk (stateAct T e u) (stateDual T e u) = Prod.mk u e := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    have h1 : stateAct T e as = as := congrArg Prod.fst ih
    have h2 : stateDual T e as = e := congrArg Prod.snd ih
    simp only [stateAct, stateDual, (he a).1, (he a).2, h1, h2]

/-- Prepending an identity state `e` does not change `actWord`. -/
theorem ActsAsIdentity.actWord_cons {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma} {e : Q}
    (he : ActsAsIdentity T e) (ps : List Q) (u : List Sigma) :
    actWord T (e :: ps) u = actWord T ps u := by
  simp only [actWord]
  exact congrArg Prod.fst (he.stateAct_eq (actWord T ps u))

/-- Filtering out an identity state `e` preserves `AutEq`. -/
theorem ActsAsIdentity.autEq_filter {Q Sigma : Type} [DecidableEq Q]
    {T : CompleteSAutomaton Q Sigma} {e : Q} (he : ActsAsIdentity T e) (p : List Q) :
    AutEq T p (p.filter (fun q => decide (Not (q = e)))) := by
  intro u
  induction p with
  | nil => rfl
  | cons q ps ih =>
    by_cases hqe : q = e
    . subst hqe
      simp only [List.filter_cons, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false]
      exact (he.actWord_cons ps u).trans ih
    . simp only [List.filter_cons, hqe, not_false_eq_true, decide_true, ite_true, actWord, ih]

/-- Setoid on `List Q` given by `AutEq T`. -/
def autMonoidSetoid {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) : Setoid (List Q) where
  r := AutEq T
  iseqv := Equivalence.mk (autEq_refl T) autEq_symm autEq_trans

/-- The complete automaton monoid `M(T) = Q^* / =_T`. -/
def AutMonoid {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) : Type :=
  Quotient (autMonoidSetoid T)

/-- Non-empty words over `B`, encoded cleanly as `Prod B (List B)` representing `head :: tail`. -/
def NEWord (B : Type) : Type := Prod B (List B)

/-- Convert a non-empty word `NEWord B` to its underlying `List B`. -/
def NEWord.toList {B : Type} (w : NEWord B) : List B := w.1 :: w.2

/-- Concatenation of two non-empty words `NEWord B`. -/
def NEWord.append {B : Type} (w1 w2 : NEWord B) : NEWord B :=
  Prod.mk w1.1 (w1.2 ++ w2.1 :: w2.2)

/-- `NEWord.toList` sends `NEWord.append` to `List.append`. -/
theorem NEWord.toList_append {B : Type} (w1 w2 : NEWord B) :
    (NEWord.append w1 w2).toList = w1.toList ++ w2.toList := rfl

/-- `NEWord.toList` is injective. -/
theorem NEWord.toList_inj {B : Type} {w1 w2 : NEWord B}
    (h : w1.toList = w2.toList) : w1 = w2 := by
  cases w1 with
  | mk a1 l1 =>
    cases w2 with
    | mk a2 l2 =>
      simp only [NEWord.toList, List.cons.injEq] at h
      rw [h.1, h.2]

/-- Setoid on non-empty state sequences `NEWord Q` induced by `AutEq T`. -/
def autSemigroupSetoid {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) :
    Setoid (NEWord Q) where
  r p q := AutEq T p.toList q.toList
  iseqv := Equivalence.mk (fun p => autEq_refl T p.toList)
    (fun h => autEq_symm h) (fun h1 h2 => autEq_trans h1 h2)

/-- The complete automaton semigroup `S(T) = Q^+ / =_T`. -/
def AutSemigroup {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) : Type :=
  Quotient (autSemigroupSetoid T)

/-! ## Section 3: Algebraic Structures, Fact 2.1, and Fact 2.2 (Levi's Lemma) -/

/-- Lightweight zero-Mathlib monoid structure over a carrier `M : Type`. -/
class SimpleMonoid (M : Type) where
  -- Binary monoid multiplication.
  mul : M -> M -> M
  -- Two-sided identity element.
  one : M
  -- Associativity of multiplication.
  mul_assoc : forall x y z : M, mul (mul x y) z = mul x (mul y z)
  -- Left identity law.
  one_mul : forall x : M, mul one x = x
  -- Right identity law.
  mul_one : forall x : M, mul x one = x

/-- Lightweight zero-Mathlib semigroup structure over a carrier `S : Type`. -/
class SimpleSemigroup (S : Type) where
  -- Binary semigroup multiplication.
  mul : S -> S -> S
  -- Associativity of multiplication.
  mul_assoc : forall x y z : S, mul (mul x y) z = mul x (mul y z)

/-- Every `SimpleMonoid` induces a `SimpleSemigroup` by forgetting the identity. -/
instance (priority := 100) instSimpleSemigroupOfMonoid (M : Type) [SimpleMonoid M] :
    SimpleSemigroup M where
  mul := SimpleMonoid.mul
  mul_assoc := SimpleMonoid.mul_assoc

/-- Free monoid structure on `List B` under list concatenation. -/
instance instSimpleMonoidList (B : Type) : SimpleMonoid (List B) where
  mul := List.append
  one := []
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

/-- Free semigroup structure on `NEWord B` under non-empty concatenation. -/
instance instSimpleSemigroupNEWord (B : Type) : SimpleSemigroup (NEWord B) where
  mul := NEWord.append
  mul_assoc x y z := NEWord.toList_inj (by
    simp only [NEWord.toList_append, List.append_assoc])

/-- Monoid multiplication on `AutMonoid T`. -/
def AutMonoid.mul {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma}
    (x y : AutMonoid T) : AutMonoid T :=
  Quotient.lift (fun p =>
    Quotient.lift (fun q => Quotient.mk (autMonoidSetoid T) (p ++ q))
      (fun _ _ h2 => by
        change AutEq T _ _ at h2
        exact Quotient.sound (autEq_append (autEq_refl T p) h2)) y)
    (fun _ _ h1 => Quotient.inductionOn y (fun q => by
      change AutEq T _ _ at h1
      exact Quotient.sound (autEq_append h1 (autEq_refl T q)))) x

/-- `SimpleMonoid` instance on `AutMonoid T`. -/
instance instSimpleMonoidAutMonoid {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) :
    SimpleMonoid (AutMonoid T) where
  mul := AutMonoid.mul
  one := Quotient.mk (autMonoidSetoid T) []
  mul_assoc x y z := by
    refine Quotient.inductionOn x (fun p =>
      Quotient.inductionOn y (fun q =>
        Quotient.inductionOn z (fun r => ?_)))
    exact Quotient.sound (by rw [List.append_assoc]; exact autEq_refl T _)
  one_mul x := by
    refine Quotient.inductionOn x (fun p => ?_)
    exact Quotient.sound (by rw [List.nil_append]; exact autEq_refl T _)
  mul_one x := by
    refine Quotient.inductionOn x (fun p => ?_)
    exact Quotient.sound (by rw [List.append_nil]; exact autEq_refl T _)

/-- Semigroup multiplication on `AutSemigroup T`. -/
def AutSemigroup.mul {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma}
    (x y : AutSemigroup T) : AutSemigroup T :=
  Quotient.lift (fun p =>
    Quotient.lift (fun q => Quotient.mk (autSemigroupSetoid T) (NEWord.append p q))
      (fun _ _ h2 => Quotient.sound (by
        show AutEq T (NEWord.append _ _).toList (NEWord.append _ _).toList
        rw [NEWord.toList_append, NEWord.toList_append]
        exact autEq_append (autEq_refl T p.toList) h2)) y)
    (fun _ _ h1 => Quotient.inductionOn y (fun q =>
      Quotient.sound (by
        show AutEq T (NEWord.append _ _).toList (NEWord.append _ _).toList
        rw [NEWord.toList_append, NEWord.toList_append]
        exact autEq_append h1 (autEq_refl T q.toList)))) x

/-- `SimpleSemigroup` instance on `AutSemigroup T`. -/
instance instSimpleSemigroupAutSemigroup {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) :
    SimpleSemigroup (AutSemigroup T) where
  mul := AutSemigroup.mul
  mul_assoc x y z := by
    refine Quotient.inductionOn x (fun p =>
      Quotient.inductionOn y (fun q =>
        Quotient.inductionOn z (fun r => ?_)))
    exact Quotient.sound (by
      show AutEq T _ _
      simp only [NEWord.toList_append, List.append_assoc]
      exact autEq_refl T _)

/-- Monoid homomorphism between two `SimpleMonoid` types. -/
def IsMonoidHom {M N : Type} [SimpleMonoid M] [SimpleMonoid N] (f : M -> N) : Prop :=
  f SimpleMonoid.one = SimpleMonoid.one /\
    forall x y : M, f (SimpleMonoid.mul x y) = SimpleMonoid.mul (f x) (f y)

/-- Explicit monoid isomorphism witness between `M` and `N`. -/
structure MonoidIso (M N : Type) [SimpleMonoid M] [SimpleMonoid N] where
  -- Forward map.
  toFun : M -> N
  -- Inverse map.
  invFun : N -> M
  -- Left inverse law.
  left_inv : forall x, invFun (toFun x) = x
  -- Right inverse law.
  right_inv : forall y, toFun (invFun y) = y
  -- Preservation of identity.
  map_one : toFun SimpleMonoid.one = SimpleMonoid.one
  -- Preservation of multiplication.
  map_mul : forall x y, toFun (SimpleMonoid.mul x y) = SimpleMonoid.mul (toFun x) (toFun y)

/-- Existence of a monoid isomorphism between `M` and `N`. -/
def MonoidsIso (M N : Type) [SimpleMonoid M] [SimpleMonoid N] : Prop :=
  Nonempty (MonoidIso M N)

/-- Semigroup homomorphism between two `SimpleSemigroup` types. -/
def IsSemigroupHom {S R : Type} [SimpleSemigroup S] [SimpleSemigroup R] (f : S -> R) : Prop :=
  forall x y : S, f (SimpleSemigroup.mul x y) = SimpleSemigroup.mul (f x) (f y)

/-- Explicit semigroup isomorphism witness between `S` and `R`. -/
structure SemigroupIso (S R : Type) [SimpleSemigroup S] [SimpleSemigroup R] where
  -- Forward map.
  toFun : S -> R
  -- Inverse map.
  invFun : R -> S
  -- Left inverse law.
  left_inv : forall x, invFun (toFun x) = x
  -- Right inverse law.
  right_inv : forall y, toFun (invFun y) = y
  -- Preservation of multiplication.
  map_mul : forall x y, toFun (SimpleSemigroup.mul x y) = SimpleSemigroup.mul (toFun x) (toFun y)

/-- Existence of a semigroup isomorphism between `S` and `R`. -/
def SemigroupsIso (S R : Type) [SimpleSemigroup S] [SimpleSemigroup R] : Prop :=
  Nonempty (SemigroupIso S R)

/-- Symmetry of `MonoidIso`. -/
def MonoidIso.symm {M N : Type} [SimpleMonoid M] [SimpleMonoid N]
    (iso : MonoidIso M N) : MonoidIso N M where
  toFun := iso.invFun
  invFun := iso.toFun
  left_inv := iso.right_inv
  right_inv := iso.left_inv
  map_one := by
    have h := congrArg iso.invFun iso.map_one
    rw [iso.left_inv] at h
    exact h.symm
  map_mul x y := by
    have h := iso.map_mul (iso.invFun x) (iso.invFun y)
    rw [iso.right_inv, iso.right_inv] at h
    have h' := congrArg iso.invFun h
    rw [iso.left_inv] at h'
    exact h'.symm

/-- Transitivity of `MonoidIso`. -/
def MonoidIso.trans {M N P : Type} [SimpleMonoid M] [SimpleMonoid N] [SimpleMonoid P]
    (i1 : MonoidIso M N) (i2 : MonoidIso N P) : MonoidIso M P where
  toFun x := i2.toFun (i1.toFun x)
  invFun z := i1.invFun (i2.invFun z)
  left_inv x := by simp [i2.left_inv, i1.left_inv]
  right_inv z := by simp [i1.right_inv, i2.right_inv]
  map_one := by simp [i1.map_one, i2.map_one]
  map_mul x y := by simp [i1.map_mul, i2.map_mul]

/-- Symmetry of `SemigroupIso`. -/
def SemigroupIso.symm {S R : Type} [SimpleSemigroup S] [SimpleSemigroup R]
    (iso : SemigroupIso S R) : SemigroupIso R S where
  toFun := iso.invFun
  invFun := iso.toFun
  left_inv := iso.right_inv
  right_inv := iso.left_inv
  map_mul x y := by
    have h := iso.map_mul (iso.invFun x) (iso.invFun y)
    rw [iso.right_inv, iso.right_inv] at h
    have h' := congrArg iso.invFun h
    rw [iso.left_inv] at h'
    exact h'.symm

/-- Transitivity of `SemigroupIso`. -/
def SemigroupIso.trans {S R T : Type} [SimpleSemigroup S] [SimpleSemigroup R] [SimpleSemigroup T]
    (i1 : SemigroupIso S R) (i2 : SemigroupIso R T) : SemigroupIso S T where
  toFun x := i2.toFun (i1.toFun x)
  invFun z := i1.invFun (i2.invFun z)
  left_inv x := by simp [i2.left_inv, i1.left_inv]
  right_inv z := by simp [i1.right_inv, i2.right_inv]
  map_mul x y := by simp [i1.map_mul, i2.map_mul]

/-- A monoid `M` is free if it is isomorphic to `List B` for some basis type `B`. -/
def IsFreeMonoid (M : Type) [SimpleMonoid M] : Prop :=
  exists B : Type, MonoidsIso M (List B)

/-- A semigroup `S` is free if it is isomorphic to `NEWord B` for some basis type `B`. -/
def IsFreeSemigroup (S : Type) [SimpleSemigroup S] : Prop :=
  exists B : Type, SemigroupsIso S (NEWord B)

/-- Left cancellativity of a semigroup `S`. -/
def IsLeftCancellative (S : Type) [SimpleSemigroup S] : Prop :=
  forall s t1 t2 : S, SimpleSemigroup.mul s t1 = SimpleSemigroup.mul s t2 -> t1 = t2

/-- Right cancellativity of a semigroup `S`. -/
def IsRightCancellative (S : Type) [SimpleSemigroup S] : Prop :=
  forall s1 s2 t : S, SimpleSemigroup.mul s1 t = SimpleSemigroup.mul s2 t -> s1 = s2

/-- Two-sided cancellativity of a semigroup `S`. -/
def IsCancellative (S : Type) [SimpleSemigroup S] : Prop :=
  IsLeftCancellative S /\ IsRightCancellative S

/-- Equidivisibility of a monoid `M`: any two factorizations `s1 * s2 = s1' * s2'` admit a
common intermediate factor `x : M`. -/
def IsEquidivisibleMonoid (M : Type) [SimpleMonoid M] : Prop :=
  forall s1 s2 s1' s2' : M, SimpleMonoid.mul s1 s2 = SimpleMonoid.mul s1' s2' ->
    (exists x : M, s1 = SimpleMonoid.mul s1' x /\ SimpleMonoid.mul x s2 = s2') \/
    (exists x : M, SimpleMonoid.mul s1 x = s1' /\ s2 = SimpleMonoid.mul x s2')

/-- Proper length function on a monoid `M`: a monoid homomorphism `M -> (Nat, +)` whose sole
preimage of `0` is `SimpleMonoid.one`. -/
structure ProperLengthFn (M : Type) [SimpleMonoid M] where
  -- Length map to `Nat`.
  fn : M -> Nat
  -- Identity maps to `0`.
  map_one : fn SimpleMonoid.one = 0
  -- Homomorphism into `(Nat, +)`.
  map_mul : forall x y : M, fn (SimpleMonoid.mul x y) = fn x + fn y
  -- Only `SimpleMonoid.one` has length `0`.
  eq_one_of_zero : forall x : M, fn x = 0 -> x = SimpleMonoid.one

/-- Existence of a proper length function on a monoid `M`. -/
def HasProperLengthFn (M : Type) [SimpleMonoid M] : Prop :=
  Nonempty (ProperLengthFn M)

/-- Fact 2.1 (monoid case): every free monoid `List B` is left and right cancellative. -/
theorem list_isCancellative (B : Type) : IsCancellative (List B) := by
  constructor
  . intro s t1 t2 h
    exact List.append_cancel_left h
  . intro s1 s2 t h
    exact List.append_cancel_right h

/-- Fact 2.1 (semigroup case): every free semigroup `NEWord B` is cancellative. -/
theorem neWord_isCancellative (B : Type) : IsCancellative (NEWord B) := by
  constructor
  . intro s t1 t2 h
    apply NEWord.toList_inj
    change NEWord.append s t1 = NEWord.append s t2 at h
    have h' := congrArg NEWord.toList h
    rw [NEWord.toList_append, NEWord.toList_append] at h'
    exact List.append_cancel_left h'
  . intro s1 s2 t h
    apply NEWord.toList_inj
    change NEWord.append s1 t = NEWord.append s2 t at h
    have h' := congrArg NEWord.toList h
    rw [NEWord.toList_append, NEWord.toList_append] at h'
    exact List.append_cancel_right h'

/-- Transport `IsLeftCancellative` across a semigroup isomorphism. -/
theorem isLeftCancellative_of_semigroupsIso {S R : Type} [SimpleSemigroup S] [SimpleSemigroup R]
    (hiso : SemigroupsIso S R) (hR : IsLeftCancellative R) : IsLeftCancellative S := by
  cases hiso with
  | intro iso =>
    intro s t1 t2 h
    have h1 := congrArg iso.toFun h
    rw [iso.map_mul, iso.map_mul] at h1
    have h2 := hR (iso.toFun s) (iso.toFun t1) (iso.toFun t2) h1
    have h3 := congrArg iso.invFun h2
    rw [iso.left_inv, iso.left_inv] at h3
    exact h3

/-- Transport `IsCancellative` across a semigroup isomorphism. -/
theorem isCancellative_of_semigroupsIso {S R : Type} [SimpleSemigroup S] [SimpleSemigroup R]
    (hiso : SemigroupsIso S R) (hR : IsCancellative R) : IsCancellative S := by
  cases hiso with
  | intro iso =>
    refine And.intro (isLeftCancellative_of_semigroupsIso (Nonempty.intro iso) hR.1) ?_
    intro s1 s2 t h
    have h1 := congrArg iso.toFun h
    rw [iso.map_mul, iso.map_mul] at h1
    have h2 := hR.2 (iso.toFun s1) (iso.toFun s2) (iso.toFun t) h1
    have h3 := congrArg iso.invFun h2
    rw [iso.left_inv, iso.left_inv] at h3
    exact h3

/-- Every free monoid is cancellative (Fact 2.1). -/
theorem isFreeMonoid_isCancellative {M : Type} [SimpleMonoid M]
    (h : IsFreeMonoid M) : IsCancellative M := by
  cases h with
  | intro B hiso =>
    cases hiso with
    | intro iso =>
      refine isCancellative_of_semigroupsIso (Nonempty.intro {
        toFun := iso.toFun
        invFun := iso.invFun
        left_inv := iso.left_inv
        right_inv := iso.right_inv
        map_mul := iso.map_mul
      }) (list_isCancellative B)

/-- Every free semigroup is cancellative (Fact 2.1). -/
theorem isFreeSemigroup_isCancellative {S : Type} [SimpleSemigroup S]
    (h : IsFreeSemigroup S) : IsCancellative S := by
  cases h with
  | intro B hiso =>
    exact isCancellative_of_semigroupsIso hiso (neWord_isCancellative B)

/-- Free monoids `List B` are equidivisible. -/
theorem list_isEquidivisible (B : Type) : IsEquidivisibleMonoid (List B) := by
  intro s1 s2 s1' s2' h
  change s1 ++ s2 = s1' ++ s2' at h
  cases List.append_eq_append_iff.mp h with
  | inl h1 =>
    cases h1 with
    | intro a ha => exact Or.inr (Exists.intro a (And.intro ha.1.symm ha.2))
  | inr h2 =>
    cases h2 with
    | intro a ha => exact Or.inl (Exists.intro a (And.intro ha.1 ha.2.symm))

/-- Free monoids `List B` admit `List.length` as a proper length function. -/
theorem list_hasProperLengthFn (B : Type) : HasProperLengthFn (List B) :=
  Nonempty.intro {
    fn := List.length
    map_one := rfl
    map_mul := fun _ _ => List.length_append
    eq_one_of_zero := fun _ hx => List.length_eq_zero_iff.mp hx
  }

/-- Transport `IsEquidivisibleMonoid` across a monoid isomorphism. -/
theorem isEquidivisible_of_monoidsIso {M N : Type} [SimpleMonoid M] [SimpleMonoid N]
    (hiso : MonoidsIso M N) (hN : IsEquidivisibleMonoid N) : IsEquidivisibleMonoid M := by
  cases hiso with
  | intro iso =>
    intro s1 s2 s1' s2' h
    have h1 := congrArg iso.toFun h
    rw [iso.map_mul, iso.map_mul] at h1
    cases hN (iso.toFun s1) (iso.toFun s2) (iso.toFun s1') (iso.toFun s2') h1 with
    | inl hL =>
      cases hL with
      | intro x hx =>
        refine Or.inl (Exists.intro (iso.invFun x) (And.intro ?_ ?_))
        . have h' := congrArg iso.invFun hx.1
          change iso.invFun (iso.toFun s1) = iso.symm.toFun (SimpleMonoid.mul (iso.toFun s1') x) at h'
          rw [iso.left_inv, iso.symm.map_mul] at h'
          change s1 = SimpleMonoid.mul (iso.invFun (iso.toFun s1')) (iso.invFun x) at h'
          rw [iso.left_inv] at h'
          exact h'
        . have h' := congrArg iso.invFun hx.2
          change iso.symm.toFun (SimpleMonoid.mul x (iso.toFun s2)) = iso.invFun (iso.toFun s2') at h'
          rw [iso.symm.map_mul, iso.left_inv] at h'
          change SimpleMonoid.mul (iso.invFun x) (iso.invFun (iso.toFun s2)) = s2' at h'
          rw [iso.left_inv] at h'
          exact h'
    | inr hR =>
      cases hR with
      | intro x hx =>
        refine Or.inr (Exists.intro (iso.invFun x) (And.intro ?_ ?_))
        . have h' := congrArg iso.invFun hx.1
          change iso.symm.toFun (SimpleMonoid.mul (iso.toFun s1) x) = iso.invFun (iso.toFun s1') at h'
          rw [iso.symm.map_mul, iso.left_inv] at h'
          change SimpleMonoid.mul (iso.invFun (iso.toFun s1)) (iso.invFun x) = s1' at h'
          rw [iso.left_inv] at h'
          exact h'
        . have h' := congrArg iso.invFun hx.2
          change iso.invFun (iso.toFun s2) = iso.symm.toFun (SimpleMonoid.mul x (iso.toFun s2')) at h'
          rw [iso.left_inv, iso.symm.map_mul] at h'
          change s2 = SimpleMonoid.mul (iso.invFun x) (iso.invFun (iso.toFun s2')) at h'
          rw [iso.left_inv] at h'
          exact h'

/-- Transport `HasProperLengthFn` across a monoid isomorphism. -/
theorem hasProperLengthFn_of_monoidsIso {M N : Type} [SimpleMonoid M] [SimpleMonoid N]
    (hiso : MonoidsIso M N) (hN : HasProperLengthFn N) : HasProperLengthFn M := by
  cases hiso with
  | intro iso =>
    cases hN with
    | intro L =>
      refine Nonempty.intro {
        fn := fun x => L.fn (iso.toFun x)
        map_one := by rw [iso.map_one, L.map_one]
        map_mul := fun x y => by rw [iso.map_mul, L.map_mul]
        eq_one_of_zero := fun x hx => by
          have h1 := L.eq_one_of_zero (iso.toFun x) hx
          have h2 := congrArg iso.invFun h1
          rw [iso.left_inv] at h2
          change x = iso.symm.toFun SimpleMonoid.one at h2
          rw [iso.symm.map_one] at h2
          exact h2
      }

/-- An atom (irreducible element) of a monoid `M`: `b != 1` and `b = x * y -> x = 1 \/ y = 1`. -/
def IsMonoidAtom {M : Type} [SimpleMonoid M] (b : M) : Prop :=
  Ne b SimpleMonoid.one /\
    forall x y : M, b = SimpleMonoid.mul x y -> x = SimpleMonoid.one \/ y = SimpleMonoid.one

/-- Product of a list of monoid atoms in `M`. -/
def evalAtoms {M : Type} [SimpleMonoid M] : List (Subtype (@IsMonoidAtom M _)) -> M
  | [] => SimpleMonoid.one
  | a :: as => SimpleMonoid.mul a.1 (evalAtoms as)

/-- `evalAtoms` is a monoid homomorphism from `List (Atom M)` to `M`. -/
theorem evalAtoms_append {M : Type} [SimpleMonoid M]
    (xs ys : List (Subtype (@IsMonoidAtom M _))) :
    evalAtoms (xs ++ ys) = SimpleMonoid.mul (evalAtoms xs) (evalAtoms ys) := by
  induction xs with
  | nil => simp [evalAtoms, SimpleMonoid.one_mul]
  | cons a as ih => simp [evalAtoms, ih, SimpleMonoid.mul_assoc]

/-- Every element of a monoid with a proper length function decomposes as a product of atoms. -/
theorem exists_atom_decomp {M : Type} [SimpleMonoid M] (L : ProperLengthFn M) :
    forall m : M, exists xs : List (Subtype (@IsMonoidAtom M _)), evalAtoms xs = m := by
  have aux : forall n (m : M), L.fn m = n ->
      exists xs : List (Subtype (@IsMonoidAtom M _)), evalAtoms xs = m := by
    intro n
    refine Nat.strongRecOn n (fun n ih m hm => ?_)
    cases n with
    | zero =>
      exact Exists.intro [] (L.eq_one_of_zero m hm).symm
    | succ k =>
      have hm_ne : Ne m SimpleMonoid.one := by
        intro heq
        rw [heq, L.map_one] at hm
        cases hm
      . cases Classical.em (IsMonoidAtom m) with
        | inl hat =>
          exact Exists.intro [Subtype.mk m hat] (by simp [evalAtoms, SimpleMonoid.mul_one])
        | inr hat =>
          have hnot : exists x y : M,
              m = SimpleMonoid.mul x y /\ Ne x SimpleMonoid.one /\ Ne y SimpleMonoid.one := by
            apply Classical.byContradiction
            intro hnone
            apply hat
            refine And.intro hm_ne (fun x y hxy => ?_)
            apply Classical.byContradiction
            intro hneither
            apply hnone
            exact Exists.intro x (Exists.intro y (And.intro hxy
              (And.intro (fun hx => hneither (Or.inl hx)) (fun hy => hneither (Or.inr hy)))))
          cases hnot with
          | intro x hx =>
            cases hx with
            | intro y hy =>
              have hxy := hy.1
              have hx_ne := hy.2.1
              have hy_ne := hy.2.2
              have hx_pos : 0 < L.fn x := Nat.pos_of_ne_zero (fun h0 => hx_ne (L.eq_one_of_zero x h0))
              have hy_pos : 0 < L.fn y := Nat.pos_of_ne_zero (fun h0 => hy_ne (L.eq_one_of_zero y h0))
              have hlen : L.fn m = L.fn x + L.fn y := by rw [hxy, L.map_mul]
              have hx_lt : L.fn x < k + 1 := by omega
              have hy_lt : L.fn y < k + 1 := by omega
              cases ih (L.fn x) hx_lt x rfl with
              | intro xs hxs =>
                cases ih (L.fn y) hy_lt y rfl with
                | intro ys hys =>
                  refine Exists.intro (xs ++ ys) ?_
                  rw [evalAtoms_append, hxs, hys, <- hxy]
  intro m
  exact aux (L.fn m) m rfl

/-- In an equidivisible monoid with a proper length function, atom factorization is unique. -/
theorem evalAtoms_inj {M : Type} [SimpleMonoid M] (L : ProperLengthFn M)
    (hequi : IsEquidivisibleMonoid M) :
    forall xs ys : List (Subtype (@IsMonoidAtom M _)),
      evalAtoms xs = evalAtoms ys -> xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons b bs =>
      have hlen := congrArg L.fn h
      simp only [evalAtoms, L.map_one, L.map_mul] at hlen
      have hb_pos : 0 < L.fn b.1 :=
        Nat.pos_of_ne_zero (fun h0 => b.2.1 (L.eq_one_of_zero b.1 h0))
      omega
  | cons a as ih =>
    intro ys h
    cases ys with
    | nil =>
      have hlen := congrArg L.fn h
      simp only [evalAtoms, L.map_one, L.map_mul] at hlen
      have ha_pos : 0 < L.fn a.1 :=
        Nat.pos_of_ne_zero (fun h0 => a.2.1 (L.eq_one_of_zero a.1 h0))
      omega
    | cons b bs =>
      simp only [evalAtoms] at h
      cases hequi a.1 (evalAtoms as) b.1 (evalAtoms bs) h with
      | inl hL =>
        cases hL with
        | intro z hz =>
          cases a.2.2 b.1 z hz.1 with
          | inl hb1 => exact False.elim (b.2.1 hb1)
          | inr hz1_one =>
            subst hz1_one
            have hab : a = b := Subtype.ext (hz.1.trans (SimpleMonoid.mul_one b.1))
            subst hab
            have htail : evalAtoms as = evalAtoms bs :=
              (SimpleMonoid.one_mul (evalAtoms as)).symm.trans hz.2
            exact congrArg (fun l => a :: l) (ih bs htail)
      | inr hR =>
        cases hR with
        | intro z hz =>
          cases b.2.2 a.1 z hz.1.symm with
          | inl ha1 => exact False.elim (a.2.1 ha1)
          | inr hz1_one =>
            subst hz1_one
            have hab : a = b := Subtype.ext ((SimpleMonoid.mul_one a.1).symm.trans hz.1)
            subst hab
            have htail : evalAtoms as = evalAtoms bs :=
              hz.2.trans (SimpleMonoid.one_mul (evalAtoms bs))
            exact congrArg (fun l => a :: l) (ih bs htail)

/-- Constructive direction of Fact 2.2 (Levi's Lemma): every equidivisible monoid with a
proper length function is isomorphic to the free monoid over its atoms. -/
theorem isFreeMonoid_of_equidivisible_properLengthFn {M : Type} [SimpleMonoid M]
    (hequi : IsEquidivisibleMonoid M) (hlen : HasProperLengthFn M) :
    IsFreeMonoid M := by
  cases hlen with
  | intro L =>
    let f : M -> List (Subtype (@IsMonoidAtom M _)) :=
      fun m => Classical.choose (exists_atom_decomp L m)
    have hf_spec : forall m, evalAtoms (f m) = m :=
      fun m => Classical.choose_spec (exists_atom_decomp L m)
    refine Exists.intro (Subtype (@IsMonoidAtom M _)) (Nonempty.intro {
      toFun := f
      invFun := evalAtoms
      left_inv := hf_spec
      right_inv := fun xs => evalAtoms_inj L hequi (f (evalAtoms xs)) xs (hf_spec (evalAtoms xs))
      map_one := evalAtoms_inj L hequi (f SimpleMonoid.one) [] (by
        rw [hf_spec]; rfl)
      map_mul := fun x y => evalAtoms_inj L hequi (f (SimpleMonoid.mul x y)) (f x ++ f y) (by
        rw [hf_spec, evalAtoms_append, hf_spec, hf_spec])
    })

/-- Fact 2.2 (Levi's Lemma): a monoid is free if and only if it is equidivisible and admits
a proper length function. -/
theorem levi_lemma_iff (M : Type) [SimpleMonoid M] :
    IsFreeMonoid M <-> IsEquidivisibleMonoid M /\ HasProperLengthFn M := by
  constructor
  . intro h
    cases h with
    | intro B hiso =>
      exact And.intro (isEquidivisible_of_monoidsIso hiso (list_isEquidivisible B))
        (hasProperLengthFn_of_monoidsIso hiso (list_hasProperLengthFn B))
  . intro h
    exact isFreeMonoid_of_equidivisible_properLengthFn h.1 h.2

/-- When `e : Q` acts as the identity in `T`, `AutSemigroup T` and `AutMonoid T` are isomorphic
as semigroups. -/
def autSemigroupMonoidIso {Q Sigma : Type} {T : CompleteSAutomaton Q Sigma}
    (e : Q) (he : ActsAsIdentity T e) :
    SemigroupIso (AutSemigroup T) (AutMonoid T) where
  toFun := Quotient.lift (fun p => Quotient.mk (autMonoidSetoid T) p.toList)
    (fun _ _ h => Quotient.sound h)
  invFun := Quotient.lift (fun p => Quotient.mk (autSemigroupSetoid T) (Prod.mk e p))
    (fun _ _ h => Quotient.sound (by
      show AutEq T (e :: _) (e :: _)
      intro u
      rw [he.actWord_cons, he.actWord_cons]
      exact h u))
  left_inv x := by
    refine Quotient.inductionOn x (fun p => Quotient.sound ?_)
    intro u
    exact (he.actWord_cons p.toList u)
  right_inv y := by
    refine Quotient.inductionOn y (fun p => Quotient.sound ?_)
    intro u
    exact (he.actWord_cons p u)
  map_mul x y := by
    refine Quotient.inductionOn x (fun p => Quotient.inductionOn y (fun q => ?_))
    exact Quotient.sound (by rw [NEWord.toList_append]; exact autEq_refl T _)

/-! ## Section 4: Example 2.7 (`ex27Aut`, `ex27WithIdAut`) and `|R| = 1` Sharpness Witness -/

/-- Example 2.7 complete S-automaton over `R`: `a --b/a--> b` for all `a, b : R`. -/
def ex27Aut (R : Type) : CompleteSAutomaton R R where
  next _ b := b
  out a _ := a

/-- Single-state cross-diagram invariant for `ex27Aut R`: `(a o u) ++ [a . u] = a :: u`. -/
theorem ex27_state_invariant (R : Type) (a : R) (u : List R) :
    stateAct (ex27Aut R) a u ++ [stateDual (ex27Aut R) a u] = a :: u := by
  induction u generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [stateAct, stateDual, ex27Aut]
    exact congrArg (fun l => a :: l) (ih b)

/-- Single-letter dual shift for `ex27Aut R`: `(v o [z]) ++ (v . [z]) = v ++ [z]`. -/
theorem ex27_single_shift (R : Type) (v : List R) (z : R) :
    actWord (ex27Aut R) v [z] ++ dualAct (ex27Aut R) v [z] = v ++ [z] := by
  induction v with
  | nil => rfl
  | cons c vs ih =>
    have hlen : (actWord (ex27Aut R) vs [z]).length = 1 := actWord_length _ _ _
    cases hw : actWord (ex27Aut R) vs [z] with
    | nil => rw [hw] at hlen; cases hlen
    | cons w rest =>
      rw [hw] at hlen
      have hrest : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hlen)
      subst hrest
      rw [hw] at ih
      rw [actWord, dualAct, hw, stateAct_singleton, stateDual_singleton, List.singleton_append,
        List.cons_append]
      exact congrArg (fun l => c :: l) ih

/-- Helper: splitting `stateAct` and `stateDual` on a list of length `n + 1`. -/
private theorem ex27_state_append_singleton (R : Type) (a : R) (ps : List R) (z : R) :
    stateAct (ex27Aut R) a (ps ++ [z]) = a :: ps /\
      stateDual (ex27Aut R) a (ps ++ [z]) = z := by
  have h := ex27_state_invariant R a (ps ++ [z])
  have hlen : (stateAct (ex27Aut R) a (ps ++ [z])).length = (a :: ps).length := by
    rw [stateAct_length, List.length_append, List.length_cons, List.length_nil, List.length_cons]
  have h1 := congrArg (List.take (a :: ps).length) h
  rw [List.take_left' hlen, <- List.cons_append, List.take_left' rfl] at h1
  rw [h1, <- List.cons_append] at h
  have h2 := List.append_cancel_left h
  simp only [List.cons.injEq] at h2
  exact And.intro h1 h2.1

/-- Helper: any non-empty list splits into a prefix and its last element. -/
private theorem list_split_last {A : Type} (u : List A) (hpos : 0 < u.length) :
    exists v : List A, exists z : A, u = v ++ [z] /\ v.length + 1 = u.length := by
  induction u with
  | nil => cases hpos
  | cons a as ih =>
    cases as with
    | nil => exact Exists.intro [] (Exists.intro a (And.intro rfl rfl))
    | cons b bs =>
      have hsub := ih (by simp)
      cases hsub with
      | intro v hv =>
        cases hv with
        | intro z hz =>
          refine Exists.intro (a :: v) (Exists.intro z (And.intro ?_ ?_))
          . rw [hz.1]; rfl
          . simp [hz.2]

/-- For equal-length state sequence `p` and word `u` in `ex27Aut R`, `p o u = p` and
`p . u = u`. -/
theorem ex27_actWord_dualAct_same_len (R : Type) (p u : List R) (hlen : p.length = u.length) :
    actWord (ex27Aut R) p u = p /\ dualAct (ex27Aut R) p u = u := by
  induction p generalizing u with
  | nil =>
    have hu : u = [] := List.length_eq_zero_iff.mp hlen.symm
    subst hu
    exact And.intro rfl rfl
  | cons a ps ih =>
    have hpos : 0 < u.length := by rw [<- hlen]; exact Nat.succ_pos _
    cases list_split_last u hpos with
    | intro v hv =>
      cases hv with
      | intro z hz =>
        have hu_split : u = v ++ [z] := hz.1
        have hv_len : ps.length = v.length := by
          have hv1 := hz.2
          rw [<- hlen, List.length_cons] at hv1
          omega
        have hih := ih v hv_len
        have hlen1 : (actWord (ex27Aut R) v [z]).length = 1 := actWord_length _ _ _
        cases hw : actWord (ex27Aut R) v [z] with
        | nil => rw [hw] at hlen1; cases hlen1
        | cons w rest =>
          rw [hw] at hlen1
          have hrest : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hlen1)
          subst hrest
          have hact_ps : actWord (ex27Aut R) ps u = ps ++ [w] := by
            rw [hu_split, actWord_append_word, hih.1, hih.2, hw]
          have hdual_ps : dualAct (ex27Aut R) ps u = dualAct (ex27Aut R) v [z] := by
            rw [hu_split, dualAct_append_word, hih.2]
          have hst := ex27_state_append_singleton R a ps w
          have hshift := ex27_single_shift R v z
          rw [hw, List.singleton_append] at hshift
          refine And.intro ?_ ?_
          . simp only [actWord, hact_ps, hst.1]
          . simp only [dualAct, hact_ps, hst.2, hdual_ps, hshift]
            exact hu_split.symm

/-- Helper: splitting `List.replicate (m + n) a`. -/
private theorem list_replicate_add {A : Type} (m n : Nat) (a : A) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Repeating any single letter `a : R` acts as identity on `replicate r a` in `ex27Aut R`. -/
theorem ex27_replicate_action (R : Type) (k r : Nat) (a : R) :
    actWord (ex27Aut R) (List.replicate k a) (List.replicate r a) = List.replicate r a := by
  have h1 : forall n, stateAct (ex27Aut R) a (List.replicate n a) = List.replicate n a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ihn =>
      rw [List.replicate_succ, stateAct]
      exact congrArg (fun l => a :: l) ihn
  induction k with
  | zero => rfl
  | succ k ihk => simp [List.replicate_succ, actWord, ihk, h1]

/-- Explicit action of `q : List R` on `replicate m a` when `q.length <= m`. -/
theorem ex27_actWord_replicate_of_le (R : Type) (q : List R) (m : Nat) (a : R)
    (hle : q.length <= m) :
    actWord (ex27Aut R) q (List.replicate m a) = q ++ List.replicate (m - q.length) a := by
  have hsplit : List.replicate m a = List.replicate q.length a ++ List.replicate (m - q.length) a := by
    rw [<- list_replicate_add, Nat.add_sub_cancel' hle]
  have hsame := ex27_actWord_dualAct_same_len R q (List.replicate q.length a)
    (by simp [List.length_replicate])
  rw [hsplit, actWord_append_word, hsame.1, hsame.2, ex27_replicate_action]

/-- Example 2.7 (`|R| >= 2`): two state sequences in `ex27Aut R` are congruent iff they
are identical as words in `R^*`. -/
theorem ex27_autEq_iff (R : Type) (hge2 : exists x y : R, Ne x y) (p q : List R) :
    AutEq (ex27Aut R) p q <-> p = q := by
  constructor
  . intro h
    suffices haux : forall a b : List R, AutEq (ex27Aut R) a b -> b.length <= a.length -> a = b by
      cases Nat.le_total q.length p.length with
      | inl hqp => exact haux p q h hqp
      | inr hpq => exact (haux q p (autEq_symm h) hpq).symm
    intro a b hab hlen
    cases hge2 with
    | intro x hx =>
      cases hx with
      | intro y hxy =>
        cases a with
        | nil =>
          rw [List.length_nil] at hlen
          exact (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)).symm
        | cons a0 as =>
          let aa := a0 :: as
          let lastA := aa.getLast (List.cons_ne_nil a0 as)
          have hchoose : exists c : R, Ne c lastA := by
            cases Classical.em (lastA = x) with
            | inl hlast => exact Exists.intro y (fun hcy => hxy (hcy.trans hlast).symm)
            | inr hlast => exact Exists.intro x (fun hcx => hlast hcx.symm)
          cases hchoose with
          | intro c hne_last =>
            have h1 := hab (List.replicate aa.length c)
            have ha_act := ex27_actWord_replicate_of_le R aa aa.length c (Nat.le_refl _)
            have hb_act := ex27_actWord_replicate_of_le R b aa.length c hlen
            rw [ha_act, Nat.sub_self, List.replicate_zero, List.append_nil, hb_act] at h1
            by_cases hlt : b.length < aa.length
            . exfalso
              have hpos : 0 < aa.length - b.length := Nat.sub_pos_of_lt hlt
              have hne_nil : Ne (b ++ List.replicate (aa.length - b.length) c) [] := by
                intro hnil
                have hlen0 := congrArg List.length hnil
                simp [List.length_append, List.length_replicate] at hlen0
                omega
              have hlast_eq : (aa.getLast (List.cons_ne_nil a0 as)) =
                  (b ++ List.replicate (aa.length - b.length) c).getLast hne_nil := by
                congr 1
              have hrep_ne : Ne (List.replicate (aa.length - b.length) c) [] := by
                intro hnil
                have h0 := congrArg List.length hnil
                rw [List.length_replicate, List.length_nil] at h0
                omega
              rw [List.getLast_append_of_ne_nil _ hrep_ne, List.getLast_replicate] at hlast_eq
              exact hne_last hlast_eq.symm
            . have heq_len : aa.length - b.length = 0 := by omega
              rw [heq_len, List.replicate_zero, List.append_nil] at h1
              exact h1
  . intro h
    subst h
    exact autEq_refl _ _

/-- Example 2.7 (`|R| >= 2`): `AutMonoid (ex27Aut R)` is isomorphic to the free monoid `List R`. -/
def ex27_autMonoidIso (R : Type) (hge2 : exists x y : R, Ne x y) :
    MonoidIso (AutMonoid (ex27Aut R)) (List R) where
  toFun := Quotient.lift id (fun _ _ h => (ex27_autEq_iff R hge2 _ _).mp h)
  invFun := Quotient.mk (autMonoidSetoid (ex27Aut R))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv _ := rfl
  map_one := rfl
  map_mul x y := Quotient.inductionOn x (fun _ => Quotient.inductionOn y (fun _ => rfl))

/-- Example 2.7 (`|R| >= 2`): `AutSemigroup (ex27Aut R)` is isomorphic to the free semigroup
`NEWord R`. -/
def ex27_autSemigroupIso (R : Type) (hge2 : exists x y : R, Ne x y) :
    SemigroupIso (AutSemigroup (ex27Aut R)) (NEWord R) where
  toFun := Quotient.lift id (fun p q h =>
    NEWord.toList_inj ((ex27_autEq_iff R hge2 p.toList q.toList).mp h))
  invFun := Quotient.mk (autSemigroupSetoid (ex27Aut R))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv _ := rfl
  map_mul x y := Quotient.inductionOn x (fun _ => Quotient.inductionOn y (fun _ => rfl))

/-- Example 2.7 with an explicit identity state `none`: `Option R` over alphabet `R`. -/
def ex27WithIdAut (R : Type) : CompleteSAutomaton (Option R) R where
  next
    | none, _ => none
    | some _, b => some b
  out
    | none, b => b
    | some a, _ => a

/-- `none` acts as the identity in `ex27WithIdAut R`. -/
theorem ex27WithId_actsAsIdentity (R : Type) : ActsAsIdentity (ex27WithIdAut R) none :=
  fun _ => And.intro rfl rfl

/-- `ex27Aut R` embeds into `ex27WithIdAut R` via `some`. -/
def ex27_emb_withId (R : Type) : SubautomatonEmb (ex27Aut R) (ex27WithIdAut R) where
  embQ := some
  embSigma := id
  next_ok _ _ := rfl
  out_ok _ _ := rfl

/-- Filtering `none` from `p : List (Option R)` preserves `AutEq` in `ex27WithIdAut R`. -/
theorem ex27WithId_autEq_filterMap (R : Type) (p : List (Option R)) :
    AutEq (ex27WithIdAut R) p ((p.filterMap id).map some) := by
  intro u
  induction p with
  | nil => rfl
  | cons q ps ih =>
    cases q with
    | none =>
      simp only [List.filterMap_cons, id_eq]
      exact ((ex27WithId_actsAsIdentity R).actWord_cons ps u).trans ih
    | some r =>
      simp only [List.filterMap_cons, id_eq, List.map_cons, actWord, ih]

/-- In `ex27WithIdAut R` (`|R| >= 2`), `p =_T q` iff `p.filterMap id = q.filterMap id`. -/
theorem ex27WithId_autEq_iff (R : Type) (hge2 : exists x y : R, Ne x y) (p q : List (Option R)) :
    AutEq (ex27WithIdAut R) p q <-> p.filterMap id = q.filterMap id := by
  have hp := ex27WithId_autEq_filterMap R p
  have hq := ex27WithId_autEq_filterMap R q
  constructor
  . intro h
    have hmap : AutEq (ex27WithIdAut R) ((p.filterMap id).map some) ((q.filterMap id).map some) :=
      autEq_trans (autEq_symm hp) (autEq_trans h hq)
    have hsub := (ex27_emb_withId R).autEq_back (fun _ _ hab => hab) hmap
    exact (ex27_autEq_iff R hge2 _ _).mp hsub
  . intro h
    have heq : ((p.filterMap id).map some) = ((q.filterMap id).map some) := by rw [h]
    rw [heq] at hp
    exact autEq_trans hp (autEq_symm hq)

/-- Helper: `List.filterMap` distributes over `++`. -/
private theorem list_filterMap_append {A B : Type} (f : A -> Option B) (xs ys : List A) :
    (xs ++ ys).filterMap f = xs.filterMap f ++ ys.filterMap f := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases hfa : f a with
    | none => simp only [List.cons_append, List.filterMap_cons, hfa, ih]
    | some b => simp only [List.cons_append, List.filterMap_cons, hfa, ih]

/-- `AutMonoid (ex27WithIdAut R)` is isomorphic to `List R` when `|R| >= 2`. -/
def ex27WithId_autMonoidIso (R : Type) (hge2 : exists x y : R, Ne x y) :
    MonoidIso (AutMonoid (ex27WithIdAut R)) (List R) where
  toFun := Quotient.lift (fun p => p.filterMap id)
    (fun _ _ h => (ex27WithId_autEq_iff R hge2 _ _).mp h)
  invFun := fun r => Quotient.mk (autMonoidSetoid (ex27WithIdAut R)) (r.map some)
  left_inv x := Quotient.inductionOn x (fun p =>
    Quotient.sound (autEq_symm (ex27WithId_autEq_filterMap R p)))
  right_inv r := by
    induction r with
    | nil => rfl
    | cons a as ih =>
      change (List.map some (a :: as)).filterMap id = a :: as
      rw [List.map_cons, List.filterMap_cons]
      dsimp only [id_eq]
      exact congrArg (fun l => a :: l) ih
  map_one := rfl
  map_mul x y := Quotient.inductionOn x (fun p => Quotient.inductionOn y (fun q => by
    change (p ++ q).filterMap id = p.filterMap id ++ q.filterMap id
    exact list_filterMap_append id p q))

/-- Negative control (`|R| = 1`): in `ex27Aut Unit`, `[()] =_T [(), ()]`, collapsing the
generated semigroup to a single element (hence not free). -/
theorem ex27_unit_not_free :
    AutEq (ex27Aut Unit) [()] [(), ()] /\
      Not (IsFreeSemigroup (AutSemigroup (ex27Aut Unit))) := by
  have heq : AutEq (ex27Aut Unit) [()] [(), ()] := by
    intro u
    have h1 := actWord_length (ex27Aut Unit) [()] u
    have h2 := actWord_length (ex27Aut Unit) [(), ()] u
    have hsame : forall a b : List Unit, a.length = b.length -> a = b := by
      intro a
      induction a with
      | nil => intro b hb; exact (List.length_eq_zero_iff.mp hb.symm).symm
      | cons x xs ih =>
        intro b hb
        cases b with
        | nil => cases hb
        | cons y ys =>
          have hxy : x = y := Subsingleton.elim x y
          rw [hxy, ih ys (Nat.succ.inj hb)]
    exact hsame _ _ (h1.trans h2.symm)
  refine And.intro heq ?_
  intro hfree
  cases hfree with
  | intro B hiso =>
    cases hiso with
    | intro iso =>
      let u1 : AutSemigroup (ex27Aut Unit) := Quotient.mk _ (Prod.mk () [])
      let b1 : NEWord B := iso.toFun u1
      let b2 : NEWord B := SimpleSemigroup.mul b1 b1
      have hne : Ne b1 b2 := by
        intro h
        have hl : b2.toList.length = b1.toList.length + b1.toList.length := by
          change (NEWord.append b1 b1).toList.length = _
          rw [NEWord.toList_append, List.length_append]
        rw [<- h] at hl
        have hpos : 0 < b1.toList.length := by
          change 0 < (b1.1 :: b1.2).length
          rw [List.length_cons]
          exact Nat.succ_pos _
        omega
      have hu_all : forall x : AutSemigroup (ex27Aut Unit), x = u1 := by
        intro x
        refine Quotient.inductionOn x (fun p => Quotient.sound ?_)
        intro u
        have h1 := actWord_length (ex27Aut Unit) p.toList u
        have h2 := actWord_length (ex27Aut Unit) [()] u
        have hsame : forall a b : List Unit, a.length = b.length -> a = b := by
          intro a
          induction a with
          | nil => intro b hb; exact (List.length_eq_zero_iff.mp hb.symm).symm
          | cons _ xs ih =>
            intro b hb
            cases b with
            | nil => cases hb
            | cons _ ys => exact congrArg (fun l => () :: l) (ih ys (Nat.succ.inj hb))
        exact hsame _ _ (h1.trans h2.symm)
      have hinv : iso.invFun b1 = iso.invFun b2 := (hu_all _).trans (hu_all _).symm
      have hb_eq := congrArg iso.toFun hinv
      rw [iso.right_inv, iso.right_inv] at hb_eq
      exact hne hb_eq

/-! ## Section 5: Concrete Nat-Table S-Automata and Isomorphism Transport -/

/-- Concrete finite complete S-automaton represented by explicit state and alphabet counts
together with a `numStates x numAlpha` table of `(out, next)` pairs. -/
structure ConcreteSAutomaton where
  -- Number of states `Fin numStates`.
  numStates : Nat
  -- Alphabet size `Fin numAlpha`.
  numAlpha : Nat
  -- Row-major transition table mapping `(q, a)` to `(out, next)`.
  table : List (List (Prod Nat Nat))
  deriving DecidableEq, Repr

/-- Well-formedness predicate for `ConcreteSAutomaton`: non-empty state and alphabet sets,
exact table dimensions, and in-bounds `(out, next)` entries. -/
def ConcreteSAutomaton.WellFormed (T : ConcreteSAutomaton) : Prop :=
  0 < T.numStates /\ 0 < T.numAlpha /\ T.table.length = T.numStates /\
    forall row, List.Mem row T.table ->
      row.length = T.numAlpha /\
        forall entry, List.Mem entry row -> entry.1 < T.numAlpha /\ entry.2 < T.numStates

/-- Interpret a non-empty `ConcreteSAutomaton` as a `CompleteSAutomaton (Fin T.numStates) (Fin T.numAlpha)`. -/
def ConcreteSAutomaton.toComplete (T : ConcreteSAutomaton)
    (hQ : 0 < T.numStates) (hSig : 0 < T.numAlpha) :
    CompleteSAutomaton (Fin T.numStates) (Fin T.numAlpha) where
  next q a :=
    match (T.table[q.val]?).bind (fun row => row[a.val]?) with
    | some (_, q') => if h : q' < T.numStates then Fin.mk q' h else Fin.mk 0 hQ
    | none => Fin.mk 0 hQ
  out q a :=
    match (T.table[q.val]?).bind (fun row => row[a.val]?) with
    | some (b, _) => if h : b < T.numAlpha then Fin.mk b h else Fin.mk 0 hSig
    | none => Fin.mk 0 hSig

/-- Induce a monoid isomorphism `AutMonoid T1 <-> AutMonoid T2` from an automaton isomorphism
`AutIso T1 T2`. -/
def autMonoidIsoOfAutIso {Q1 Sigma1 Q2 Sigma2 : Type}
    {T1 : CompleteSAutomaton Q1 Sigma1} {T2 : CompleteSAutomaton Q2 Sigma2}
    (iso : AutIso T1 T2) : MonoidIso (AutMonoid T1) (AutMonoid T2) where
  toFun := Quotient.lift (fun p => Quotient.mk (autMonoidSetoid T2) (p.map iso.toQ))
    (fun _ _ h => Quotient.sound ((iso.autEq_iff _ _).mp h))
  invFun := Quotient.lift (fun p => Quotient.mk (autMonoidSetoid T1) (p.map iso.invQ))
    (fun _ _ h => Quotient.sound ((iso.symm.autEq_iff _ _).mp h))
  left_inv x := Quotient.inductionOn x (fun p => Quotient.sound (by
    have hmap : (p.map iso.toQ).map iso.invQ = p := by
      induction p with
      | nil => rfl
      | cons q ps ih => simp [iso.left_invQ, ih]
    rw [hmap]
    exact autEq_refl _ _))
  right_inv y := Quotient.inductionOn y (fun p => Quotient.sound (by
    have hmap : (p.map iso.invQ).map iso.toQ = p := by
      induction p with
      | nil => rfl
      | cons q ps ih => simp [iso.right_invQ, ih]
    rw [hmap]
    exact autEq_refl _ _))
  map_one := rfl
  map_mul x y := Quotient.inductionOn x (fun p => Quotient.inductionOn y (fun q => by
    exact Quotient.sound (by
      show AutEq T2 ((p ++ q).map iso.toQ) (p.map iso.toQ ++ q.map iso.toQ)
      rw [List.map_append]
      exact autEq_refl _ _)))

/-- Transport `IsFreeMonoid`, `IsLeftCancellative`, and `IsEquidivisibleMonoid` across `AutIso`. -/
theorem autIso_preserves_monoid_props {Q1 Sigma1 Q2 Sigma2 : Type}
    {T1 : CompleteSAutomaton Q1 Sigma1} {T2 : CompleteSAutomaton Q2 Sigma2}
    (iso : AutIso T1 T2) :
    (IsFreeMonoid (AutMonoid T1) <-> IsFreeMonoid (AutMonoid T2)) /\
      (IsLeftCancellative (AutMonoid T1) <-> IsLeftCancellative (AutMonoid T2)) /\
      (IsEquidivisibleMonoid (AutMonoid T1) <-> IsEquidivisibleMonoid (AutMonoid T2)) := by
  let mIso := autMonoidIsoOfAutIso iso
  let sIso12 : SemigroupIso (AutMonoid T1) (AutMonoid T2) := {
    toFun := mIso.toFun
    invFun := mIso.invFun
    left_inv := mIso.left_inv
    right_inv := mIso.right_inv
    map_mul := mIso.map_mul
  }
  let sIso21 := sIso12.symm
  refine And.intro ?_ (And.intro ?_ ?_)
  . constructor
    . intro h
      cases h with
      | intro B hi =>
        cases hi with
        | intro iB => exact Exists.intro B (Nonempty.intro (mIso.symm.trans iB))
    . intro h
      cases h with
      | intro B hi =>
        cases hi with
        | intro iB => exact Exists.intro B (Nonempty.intro (mIso.trans iB))
  . exact Iff.intro
      (fun h => isLeftCancellative_of_semigroupsIso (Nonempty.intro sIso21) h)
      (fun h => isLeftCancellative_of_semigroupsIso (Nonempty.intro sIso12) h)
  . exact Iff.intro
      (fun h => isEquidivisible_of_monoidsIso (Nonempty.intro mIso.symm) h)
      (fun h => isEquidivisible_of_monoidsIso (Nonempty.intro mIso) h)

end PNP.DAngeliRW24MealyMonoidCore
