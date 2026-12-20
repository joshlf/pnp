/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20GraphStorageCore

/-!
# Graph Acceptors (`GL`), Lemmas 4.2 & 4.4, and `MSOL(S, A)` (`Engelfriet20GraphAcceptorsAndLogicCore`)

Self-contained zero-Mathlib formalization of Sections 4.2 and 5 of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Graph Acceptors (`GL`), Behaviors (`B(S, g)`), and Lemmas 4.2 & 4.4:**
   - Consecutive-component pair graphs `pairOfConsec`, unique `S`-behaviors on string-like
     graphs, graph acceptor language `GL(A)`, regular characterization `lem4_2_graph_recognizable`,
     and concrete component-gluing equivalence `lem4_4_lang_eq`.
2. **Two-Level Logic `MSOL(S, A)`, Observation 5.1, and Observation 5.3:**
   - Two-level formulas `MSOSSFormula`, behavior guard `behFormula` (`obs5_1_beh_iff`), and
     alpha-fresh capture-avoiding translation `translateMSOLS` into `MSOL(Sigma, Gamma (+) Ae)`
     (`obs5_3_definable`).
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

universe u v

/-! ## Section 2: Graph Acceptors (`GL`), Behaviors `B(S, g)`, and Lemmas 4.2 & 4.4 -/

/-- Pair graph `lambda_{Ae, nu}(g[V_i union V_{i+1}])` extracted at step `i : Fin d.n` of a
string-like decomposition `d` (Section 4.1-4.2). -/
noncomputable def pairOfConsec {Sigma Gamma A : Type}
    {S : MSOStorageType Sigma Gamma} {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (i : Fin d.n) : FinGraph Sigma (Sum Gamma Unit) where
  V := { u : g.V // (d.comp u).val = i.val \/ (d.comp u).val = i.val + 1 }
  finV := g.finV.subtype (fun u => (d.comp u).val = i.val \/ (d.comp u).val = i.val + 1) (by
    cases d.comp_nonempty (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) with
    | intro u hu => exact Exists.intro u (Or.inl (by simp only [hu])))
  edge u c v :=
    match c with
    | Sum.inl g0 => g.edge u.1 (Sum.inl g0) v.1
    | Sum.inr () => exists a : Option A, g.edge u.1 (Sum.inr a) v.1
  loopless u c he := by
    cases c with
    | inl g0 => exact g.loopless u.1 (Sum.inl g0) he
    | inr u0 =>
        cases u0
        cases he with
        | intro a ha => exact g.loopless u.1 (Sum.inr a) ha
  label u := g.label u.1

/-- `pairOfConsec d i` is a valid pair graph whose components are `V_i` and `V_{i+1}`. -/
theorem pairOfConsec_isPairGraph {Sigma Gamma A : Type}
    {S : MSOStorageType Sigma Gamma} {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (i : Fin d.n) :
    IsPairGraph (pairOfConsec d i) := by
  refine Exists.intro (fun u => (d.comp u.1).val = i.val)
    (Exists.intro (fun v => (d.comp v.1).val = i.val + 1) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . cases d.comp_nonempty (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) with
    | intro u hu => exact Exists.intro ⟨u, Or.inl (by simp only [hu])⟩ (by simp only [hu])
  . cases d.comp_nonempty (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) with
    | intro v hv => exact Exists.intro ⟨v, Or.inr (by simp only [hv])⟩ (by simp only [hv])
  . intro u
    constructor
    . exact u.2
    . rintro ⟨h1, h2⟩; omega
  . intro u v
    constructor
    . rintro ⟨a, ha⟩
      have hstep := ((d.ae_bridge u.1 a v.1).mp ha).1
      rcases u.2 with hu | hu <;> rcases v.2 with hv | hv <;> omega
    . rintro ⟨hu, hv⟩
      have hltr : (d.comp u.1).val < d.tr.length := by rw [d.tr_len, hu]; exact i.isLt
      exact Exists.intro (d.tr[(d.comp u.1).val]'hltr)
        ((d.ae_bridge u.1 _ v.1).mpr (Exists.intro (by omega) rfl))

/-- Set `B(S, g)` of `S`-behaviors `(theta_1, ..., theta_n)` matching consecutive pair graphs
of `g` (Section 4.2). -/
def BehavioursOnGraph {Sigma Gamma A : Type}
    (S : MSOStorageType Sigma Gamma) (g : FinGraph Sigma (Sum Gamma (Option A)))
    (d : StringLikeDecomp S A g) (bs : List S.Theta) : Prop :=
  exists hlen : bs.length = d.n,
    forall i : Fin d.n, evalClosed (S.instFormula (bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)))
      (pairOfConsec d i)

/-- By exclusiveness of `S`, `B(S, g)` is a subsingleton (at most one behavior per `g`). -/
theorem behavioursOnGraph_subsingleton {Sigma Gamma A : Type}
    (S : MSOStorageType Sigma Gamma) (g : FinGraph Sigma (Sum Gamma (Option A)))
    (d : StringLikeDecomp S A g) (bs1 bs2 : List S.Theta)
    (h1 : BehavioursOnGraph S g d bs1) (h2 : BehavioursOnGraph S g d bs2) :
    bs1 = bs2 := by
  letI := S.decTheta
  rcases h1 with ⟨hl1, hb1⟩
  rcases h2 with ⟨hl2, hb2⟩
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro i hi1 hi2
  have hi : i < d.n := by rw [← hl1]; exact hi1
  have e1 := hb1 (Fin.mk i hi)
  have e2 := hb2 (Fin.mk i hi)
  exact Classical.byContradiction (fun hne =>
    S.inst_exclusive _ _ (pairOfConsec d (Fin.mk i hi)) (bne_iff_ne.mpr hne) e1 e2)

/-- Graph language `GL(A) <= G[S, A]` accepted by an MSO graph `S`-automaton `A` (Section 4.2). -/
def GL {Sigma Gamma A Q : Type} (S : MSOStorageType Sigma Gamma)
    (aut : SAutomaton S.Theta A Q) (g : FinGraph Sigma (Sum Gamma (Option A))) : Prop :=
  exists d : StringLikeDecomp S A g,
    exists (qs : Fin (d.n + 1) -> Q) (ts : Fin d.n -> S.Theta),
      aut.init (qs (Fin.mk 0 (Nat.zero_lt_succ d.n))) /\
      aut.accept (qs (Fin.mk d.n (Nat.lt_succ_self d.n))) /\
      forall i : Fin d.n,
        aut.trans (qs (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))
          (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm))
          (ts i)
          (qs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))) /\
        evalClosed (S.instFormula (ts i)) (pairOfConsec d i)

/-- A graph language `L <= G[S, A]` is `S`-recognizable if `L = GL(A)` for some finite-state
`S`-automaton `A`. -/
def SRecognizableGraph {Sigma Gamma A : Type} (S : MSOStorageType Sigma Gamma)
    (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop) : Prop :=
  exists (Q : Type) (_ : FinAlpha Q) (_ : DecidableEq Q) (aut : SAutomaton S.Theta A Q),
    forall g, L g <-> GL S aut g

/-- Finite-state automaton graph language over `Option A x S.Theta` (for Lemma 4.2). -/
def RegRunLang {Theta A Q : Type} (aut : SAutomaton Theta A Q)
    (w : List (Prod (Option A) Theta)) : Prop :=
  exists qs : Fin (w.length + 1) -> Q,
    aut.init (qs (Fin.mk 0 (Nat.zero_lt_succ w.length))) /\
    aut.accept (qs (Fin.mk w.length (Nat.lt_succ_self w.length))) /\
    forall i : Fin w.length,
      aut.trans (qs (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))
        (w[i.val]'i.isLt).1 (w[i.val]'i.isLt).2
        (qs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))

/-- Lemma 4.2: a graph language `L <= G[S, A]` is `S`-recognizable iff there is a regular
language `R = RegRunLang aut` over `(Option A x Theta)` picking `GL(A)` via `tr(g)` and `B(S, g)`. -/
theorem lem4_2_graph_recognizable {Sigma Gamma A : Type}
    (S : MSOStorageType Sigma Gamma)
    (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop) :
    SRecognizableGraph S L <->
      exists (Q : Type) (_ : FinAlpha Q) (_ : DecidableEq Q) (aut : SAutomaton S.Theta A Q),
        forall g, L g <->
          exists d : StringLikeDecomp S A g,
            exists bs : List S.Theta,
              BehavioursOnGraph S g d bs /\
              exists hlen : bs.length = d.n,
                RegRunLang aut ((List.finRange d.n).map (fun i =>
                  (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
                   bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)))) := by
  constructor
  . rintro ⟨Q, hfq, hdq, aut, hL⟩
    refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut ?_)))
    intro g
    rw [hL g]
    constructor
    . rintro ⟨d, qs, ts, hq0, hqn, hstep⟩
      let bs : List S.Theta := (List.finRange d.n).map ts
      have hbs_len : bs.length = d.n := by simp [bs]
      have hbs_get : forall i : Fin d.n,
          bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbs_len.symm) = ts i := by
        intro i; simp [bs]
      refine Exists.intro d (Exists.intro bs (And.intro (Exists.intro hbs_len (fun i => ?_))
        (Exists.intro hbs_len ?_)))
      . rw [hbs_get i]; exact (hstep i).2
      . let w := (List.finRange d.n).map (fun i =>
          (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
           bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbs_len.symm)))
        have hw_len : w.length = d.n := by simp [w]
        refine Exists.intro (fun i => qs (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (by rw [hw_len]))))
          (And.intro hq0 (And.intro (by simpa [hw_len] using hqn) (fun i => ?_)))
        have hi : i.val < d.n := Nat.lt_of_lt_of_eq i.isLt hw_len
        have hget : w[i.val]'i.isLt =
            (d.tr[i.val]'(Nat.lt_of_lt_of_eq hi d.tr_len.symm), ts (Fin.mk i.val hi)) := by
          simp only [w, List.getElem_map, List.getElem_finRange]
          congr 1; exact hbs_get (Fin.mk i.val hi)
        rw [hget]
        exact (hstep (Fin.mk i.val hi)).1
    . rintro ⟨d, bs, ⟨hlen, hbeh⟩, _, qs, hq0, hqn, hrun⟩
      let w := (List.finRange d.n).map (fun i =>
        (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
         bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)))
      have hw_len : w.length = d.n := by simp [w]
      refine Exists.intro d (Exists.intro (fun i => qs (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt
          (by rw [hw_len])))) (Exists.intro (fun i => bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
        (And.intro hq0 (And.intro (by simpa [hw_len] using hqn) (fun i => ?_)))))
      have hrun_i := hrun (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hw_len.symm))
      have hget : w[i.val]'(Nat.lt_of_lt_of_eq i.isLt hw_len.symm) =
          (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
           bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) := by
        simp [w]
      rw [hget] at hrun_i
      exact And.intro hrun_i (hbeh i)
  . rintro ⟨Q, hfq, hdq, aut, hL⟩
    refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut ?_)))
    intro g
    rw [hL g]
    constructor
    . rintro ⟨d, bs, ⟨hlen, hbeh⟩, _, qs, hq0, hqn, hrun⟩
      let w := (List.finRange d.n).map (fun i =>
        (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
         bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)))
      have hw_len : w.length = d.n := by simp [w]
      refine Exists.intro d (Exists.intro (fun i => qs (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt
          (by rw [hw_len])))) (Exists.intro (fun i => bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
        (And.intro hq0 (And.intro (by simpa [hw_len] using hqn) (fun i => ?_)))))
      have hrun_i := hrun (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt hw_len.symm))
      have hget : w[i.val]'(Nat.lt_of_lt_of_eq i.isLt hw_len.symm) =
          (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
           bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) := by
        simp [w]
      rw [hget] at hrun_i
      exact And.intro hrun_i (hbeh i)
    . rintro ⟨d, qs, ts, hq0, hqn, hstep⟩
      let bs : List S.Theta := (List.finRange d.n).map ts
      have hbs_len : bs.length = d.n := by simp [bs]
      have hbs_get : forall i : Fin d.n,
          bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbs_len.symm) = ts i := by
        intro i; simp [bs]
      refine Exists.intro d (Exists.intro bs (And.intro (Exists.intro hbs_len (fun i => ?_))
        (Exists.intro hbs_len ?_)))
      . rw [hbs_get i]; exact (hstep i).2
      . let w := (List.finRange d.n).map (fun i =>
          (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
           bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbs_len.symm)))
        have hw_len : w.length = d.n := by simp [w]
        refine Exists.intro (fun i => qs (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (by rw [hw_len]))))
          (And.intro hq0 (And.intro (by simpa [hw_len] using hqn) (fun i => ?_)))
        have hi : i.val < d.n := Nat.lt_of_lt_of_eq i.isLt hw_len
        have hget : w[i.val]'i.isLt =
            (d.tr[i.val]'(Nat.lt_of_lt_of_eq hi d.tr_len.symm), ts (Fin.mk i.val hi)) := by
          simp only [w, List.getElem_map, List.getElem_finRange]
          congr 1; exact hbs_get (Fin.mk i.val hi)
        rw [hget]
        exact (hstep (Fin.mk i.val hi)).1

/-- Predicate `wLike S A g w` asserting `g` is string-like over `S, A` with `mu_e(tr(g)) = w`. -/
def wLike {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type)
    (g : FinGraph Sigma (Sum Gamma (Option A))) (w : List A) : Prop :=
  exists d : StringLikeDecomp S A g, muE d.tr = w

private theorem sAutSteps_to_seq {Cfg : Type u} {Theta : Type v} {A Q : Type}
    {S : StorageType Cfg Theta} {aut : SAutomaton Theta A Q} :
    forall (trace : List (Prod (Option A) Theta)) (q0 qF : Q) (c0 cF : Cfg),
      SAutSteps S aut q0 c0 trace qF cF ->
      exists (qs : Fin (trace.length + 1) -> Q) (cs : Fin (trace.length + 1) -> Cfg),
        qs (Fin.mk 0 (Nat.zero_lt_succ trace.length)) = q0 /\
        cs (Fin.mk 0 (Nat.zero_lt_succ trace.length)) = c0 /\
        qs (Fin.mk trace.length (Nat.lt_succ_self trace.length)) = qF /\
        cs (Fin.mk trace.length (Nat.lt_succ_self trace.length)) = cF /\
        forall i : Fin trace.length,
          aut.trans (qs (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))
            (trace[i.val]'i.isLt).1 (trace[i.val]'i.isLt).2
            (qs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))) /\
          S.m (trace[i.val]'i.isLt).2
            (cs (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))
            (cs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))
  | [], q0, qF, c0, cF, ⟨hq, hc⟩ => by
      subst hq; subst hc
      refine Exists.intro (fun _ => q0) (Exists.intro (fun _ => c0)
        (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (fun i => nomatch i))))))
  | (alpha, theta) :: rest, q0, qF, c0, cF, ⟨qMid, cMid, htr, hm, hrest⟩ => by
      rcases sAutSteps_to_seq rest qMid qF cMid cF hrest with
        ⟨qs, cs, hq0, hc0, hqn, hcn, hstep⟩
      let qs' : Fin ((rest.length + 1) + 1) -> Q := fun i =>
        match i with
        | ⟨0, _⟩ => q0
        | ⟨j + 1, hi⟩ => qs (Fin.mk j (Nat.lt_of_succ_lt_succ hi))
      let cs' : Fin ((rest.length + 1) + 1) -> Cfg := fun i =>
        match i with
        | ⟨0, _⟩ => c0
        | ⟨j + 1, hi⟩ => cs (Fin.mk j (Nat.lt_of_succ_lt_succ hi))
      refine Exists.intro qs' (Exists.intro cs' (And.intro rfl (And.intro rfl
        (And.intro hqn (And.intro hcn (fun i => ?_))))))
      cases i with
      | mk ivalt hilt =>
          cases ivalt with
          | zero =>
              dsimp only [qs', cs']
              simp only [List.getElem_cons_zero]
              rw [hq0, hc0]
              exact And.intro htr hm
          | succ j =>
              dsimp only [qs', cs']
              simp only [List.getElem_cons_succ]
              exact hstep (Fin.mk j (Nat.lt_of_succ_lt_succ hilt))

private theorem seq_to_sAutSteps {Cfg : Type u} {Theta : Type v} {A Q : Type}
    {S : StorageType Cfg Theta} {aut : SAutomaton Theta A Q} :
    forall (trace : List (Prod (Option A) Theta)) (qs : Fin (trace.length + 1) -> Q)
      (cs : Fin (trace.length + 1) -> Cfg),
      (forall i : Fin trace.length,
        aut.trans (qs (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))
          (trace[i.val]'i.isLt).1 (trace[i.val]'i.isLt).2
          (qs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))) /\
        S.m (trace[i.val]'i.isLt).2
          (cs (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)))
          (cs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))) ->
      SAutSteps S aut (qs (Fin.mk 0 (Nat.zero_lt_succ trace.length)))
        (cs (Fin.mk 0 (Nat.zero_lt_succ trace.length))) trace
        (qs (Fin.mk trace.length (Nat.lt_succ_self trace.length)))
        (cs (Fin.mk trace.length (Nat.lt_succ_self trace.length)))
  | [], _, _, _ => And.intro rfl rfl
  | (alpha, theta) :: rest, qs, cs, hstep => by
      have h0 := hstep (Fin.mk 0 (Nat.zero_lt_succ rest.length))
      simp only [List.getElem_cons_zero] at h0
      refine Exists.intro (qs (Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ rest.length))))
        (Exists.intro (cs (Fin.mk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ rest.length))))
          (And.intro h0.1 (And.intro h0.2 ?_)))
      exact seq_to_sAutSteps rest
        (fun i => qs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))
        (fun i => cs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))
        (fun i => hstep (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))

@[reducible]
private def gluedGraph {Sigma Gamma A : Type} (n : Nat)
    (tr : Fin n -> Option A) (gAt : Fin (n + 1) -> FinGraph Sigma Gamma)
    (hs : Fin n -> FinGraph Sigma (Sum Gamma Unit))
    (hp : forall i : Fin n, IsPairGraph (hs i))
    (iso1 : forall i : Fin n, GraphIso (pairComp1 (hp i))
      (gAt (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))))
    (iso2 : forall i : Fin n, GraphIso (pairComp2 (hp i))
      (gAt (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))) :
    FinGraph Sigma (Sum Gamma (Option A)) := {
  V := _root_.Sigma (fun i : Fin (n + 1) => (gAt i).V)
  finV := FinList.sigmaFinSucc (fun i => (gAt i).finV)
  edge := fun u c v =>
    match c with
    | Sum.inl g0 =>
        if hsame : u.1 = v.1 then
          (gAt u.1).edge u.2 g0 (cast (congrArg (fun k => (gAt k).V) hsame.symm) v.2)
        else if hsucc : v.1.val = u.1.val + 1 then
          let i : Fin n := Fin.mk u.1.val (by have := v.1.isLt; omega)
          let u' := (iso1 i).invFun u.2
          let v' := (iso2 i).invFun
            (cast (congrArg (fun k => (gAt k).V)
              (Fin.ext hsucc.symm : Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt) = v.1).symm) v.2)
          (hs i).edge u'.1 (Sum.inl g0) v'.1
        else if hpred : u.1.val = v.1.val + 1 then
          let i : Fin n := Fin.mk v.1.val (by have := u.1.isLt; omega)
          let u' := (iso2 i).invFun
            (cast (congrArg (fun k => (gAt k).V)
              (Fin.ext hpred.symm : Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt) = u.1).symm) u.2)
          let v' := (iso1 i).invFun v.2
          (hs i).edge u'.1 (Sum.inl g0) v'.1
        else False
    | Sum.inr a =>
        exists h : v.1.val = u.1.val + 1,
          a = tr (Fin.mk u.1.val (by have := v.1.isLt; omega))
  loopless := fun u c he => by
    cases c with
    | inl g0 =>
        dsimp only at he
        simp only [dite_true] at he
        exact (gAt u.1).loopless u.2 g0 he
    | inr a =>
        rcases he with ⟨h, _⟩
        omega
  label := fun u => (gAt u.1).label u.2
}

@[reducible]
private def gluedGraphDecomp {Sigma Gamma A : Type}
    (S : MSOStorageType Sigma Gamma) (n : Nat) (trList : List (Option A))
    (htr_len : trList.length = n)
    (gAt : Fin (n + 1) -> FinGraph Sigma Gamma)
    (hs : Fin n -> FinGraph Sigma (Sum Gamma Unit))
    (hp : forall i : Fin n, IsPairGraph (hs i))
    (iso1 : forall i : Fin n, GraphIso (pairComp1 (hp i))
      (gAt (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))))
    (iso2 : forall i : Fin n, GraphIso (pairComp2 (hp i))
      (gAt (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))))
    (hinit : GraphIso (gAt (Fin.mk 0 (Nat.zero_lt_succ n))) S.g_in) :
    StringLikeDecomp S A (gluedGraph n (fun i => trList[i.val]'(Nat.lt_of_lt_of_eq i.isLt htr_len.symm))
      gAt hs hp iso1 iso2) := {
  n := n
  tr := trList
  tr_len := htr_len
  comp := fun u => u.1
  comp_nonempty := fun i => Exists.intro ⟨i, (gAt i).finV.nonempty_witness⟩ rfl
  gamma_local := fun u g0 v he => by
    dsimp only [gluedGraph] at he
    by_cases hsame : u.1 = v.1
    . exact Or.inl hsame
    . by_cases hsucc : v.1.val = u.1.val + 1
      . exact Or.inr (Or.inl hsucc)
      . by_cases hpred : u.1.val = v.1.val + 1
        . exact Or.inr (Or.inr hpred)
        . simp only [hsame, hsucc, hpred, dite_false] at he
  ae_bridge := fun u a v => Iff.rfl
  init_iso := Nonempty.intro {
    toFun := fun u => hinit.toFun (cast (congrArg (fun k => (gAt k).V) u.2) u.1.2)
    invFun := fun v => ⟨⟨Fin.mk 0 (Nat.zero_lt_succ n), hinit.invFun v⟩, rfl⟩
    left_inv := fun u => by
      rcases u with ⟨⟨j, uj⟩, hj⟩
      dsimp only at hj
      subst hj
      apply Subtype.ext
      dsimp only [cast]
      congr 1
      exact hinit.left_inv uj
    right_inv := fun v => hinit.right_inv v
    map_edge := fun u c' v => by
      rcases u with ⟨⟨ju, uu⟩, hju⟩
      rcases v with ⟨⟨jv, vv⟩, hjv⟩
      dsimp only at hju hjv
      subst hju; subst hjv
      cases c' with
      | inl g0 =>
          simp only [FinGraph.inducedSubgraph, FinGraph.relabelEdge, gluedGraph, dite_true]
          constructor
          . intro he
            exact Exists.intro g0 (And.intro ((hinit.map_edge uu g0 vv).mp he) rfl)
          . rintro ⟨c0, hc0, heq⟩
            cases Sum.inl.inj heq
            exact (hinit.map_edge uu g0 vv).mpr hc0
      | inr a =>
          simp only [FinGraph.inducedSubgraph, FinGraph.relabelEdge, gluedGraph]
          constructor
          . rintro ⟨h, _⟩; simp at h
          . rintro ⟨_, _, hc0⟩; cases hc0
    map_label := fun u => by
      rcases u with ⟨⟨j, uj⟩, hj⟩
      dsimp only at hj
      subst hj
      simp only [FinGraph.inducedSubgraph, FinGraph.relabelEdge, gluedGraph]
      exact hinit.map_label uj
  }
}

private theorem dite_pos_eq {c : Prop} [Decidable c] {alpha : Type _} (h : c)
    (t : c -> alpha) (e : Not c -> alpha) :
    (if hc : c then t hc else e hc) = t h := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hf => exact False.elim (hf h)

private theorem dite_neg_eq {c : Prop} [Decidable c] {alpha : Type _} (h : Not c)
    (t : c -> alpha) (e : Not c -> alpha) :
    (if hc : c then t hc else e hc) = e h := by
  cases ‹Decidable c› with
  | isTrue ht => exact False.elim (h ht)
  | isFalse _ => rfl

private noncomputable def gluedGraph_pair_iso {Sigma Gamma A : Type}
    (_S : MSOStorageType Sigma Gamma) (n : Nat) (trList : List (Option A))
    (htr_len : trList.length = n)
    (gAt : Fin (n + 1) -> FinGraph Sigma Gamma)
    (hs : Fin n -> FinGraph Sigma (Sum Gamma Unit))
    (hp : forall i : Fin n, IsPairGraph (hs i))
    (iso1 : forall i : Fin n, GraphIso (pairComp1 (hp i))
      (gAt (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))))
    (iso2 : forall i : Fin n, GraphIso (pairComp2 (hp i))
      (gAt (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))))
    (hinit : GraphIso (gAt (Fin.mk 0 (Nat.zero_lt_succ n))) _S.g_in)
    (i : Fin n) :
    GraphIso (pairOfConsec (gluedGraphDecomp _S n trList htr_len gAt hs hp iso1 iso2 hinit) i)
      (hs i) := by
  classical
  have hpart := isPairGraph_components (hp i)
  let i0 : Fin (n + 1) := Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)
  let i1 : Fin (n + 1) := Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)
  have hne01 : Not (i0 = i1) := fun h => by
    have hv := Fin.ext_iff.mp h; dsimp [i0, i1] at hv; omega
  have hne10 : Not (i1 = i0) := fun h => hne01 h.symm
  refine {
    toFun := fun u =>
      if h : u.1.1 = i0 then
        ((iso1 i).invFun (cast (congrArg (fun k => (gAt k).V) h) u.1.2)).1
      else
        ((iso2 i).invFun (cast (congrArg (fun k => (gAt k).V) (Fin.ext (by
          rcases u.2 with hu | hu
          . exact False.elim (h (Fin.ext hu))
          . exact hu) : u.1.1 = i1)) u.1.2)).1
    invFun := fun x =>
      if hx : pairV1 (hs i) x then
        ⟨⟨i0, (iso1 i).toFun ⟨x, hx⟩⟩, Or.inl rfl⟩
      else
        have hx2 : pairV2 (hs i) x := Or.resolve_left (hpart.2.2.1 x).1 hx
        ⟨⟨i1, (iso2 i).toFun ⟨x, hx2⟩⟩, Or.inr rfl⟩
    left_inv := fun u => by
      rcases u with ⟨⟨j, uj⟩, hj⟩
      dsimp only
      by_cases hji0 : j = i0
      . subst hji0
        let x1 : (hs i).V :=
          if h : i0 = i0 then ((iso1 i).invFun (cast (congrArg (fun k => (gAt k).V) h) uj)).1
          else ((iso2 i).invFun (cast (congrArg (fun k => (gAt k).V) (Fin.ext (by
            rcases hj with hu | hu
            . exact False.elim (h (Fin.ext hu))
            . exact hu) : i0 = i1)) uj)).1
        have hx1 : x1 = ((iso1 i).invFun uj).1 := dite_pos_eq (rfl : i0 = i0) _ _
        have hv1 : pairV1 (hs i) x1 := hx1 ▸ ((iso1 i).invFun uj).2
        let res1 :
            (pairOfConsec (gluedGraphDecomp _S n trList htr_len gAt hs hp iso1 iso2 hinit) i).V :=
          if hx : pairV1 (hs i) x1 then ⟨⟨i0, (iso1 i).toFun ⟨x1, hx⟩⟩, Or.inl rfl⟩
          else ⟨⟨i1, (iso2 i).toFun ⟨x1, Or.resolve_left (hpart.2.2.1 x1).1 hx⟩⟩, Or.inr rfl⟩
        have hres : res1 = ⟨⟨i0, (iso1 i).toFun ⟨x1, hv1⟩⟩, Or.inl rfl⟩ :=
          dite_pos_eq hv1 _ _
        change res1 = ⟨⟨i0, uj⟩, hj⟩
        rw [hres]
        apply Subtype.ext
        dsimp only
        congr 1
        have hsub : (⟨x1, hv1⟩ : (pairComp1 (hp i)).V) = (iso1 i).invFun uj := Subtype.ext hx1
        rw [hsub]
        exact (iso1 i).right_inv uj
      . have hji1 : j = i1 := Fin.ext (by
          rcases hj with h0 | h1
          . exact False.elim (hji0 (Fin.ext h0))
          . exact h1)
        subst hji1
        let x2 : (hs i).V :=
          if h : i1 = i0 then ((iso1 i).invFun (cast (congrArg (fun k => (gAt k).V) h) uj)).1
          else ((iso2 i).invFun (cast (congrArg (fun k => (gAt k).V) (Fin.ext (by
            rcases hj with hu | hu
            . exact False.elim (h (Fin.ext hu))
            . exact hu) : i1 = i1)) uj)).1
        have hx2 : x2 = ((iso2 i).invFun uj).1 := dite_neg_eq hne10 _ _
        have hv2 : pairV2 (hs i) x2 := hx2 ▸ ((iso2 i).invFun uj).2
        have hnv1 : Not (pairV1 (hs i) x2) := fun hv1 =>
          (hpart.2.2.1 _).2 (And.intro hv1 hv2)
        let res2 :
            (pairOfConsec (gluedGraphDecomp _S n trList htr_len gAt hs hp iso1 iso2 hinit) i).V :=
          if hx : pairV1 (hs i) x2 then ⟨⟨i0, (iso1 i).toFun ⟨x2, hx⟩⟩, Or.inl rfl⟩
          else ⟨⟨i1, (iso2 i).toFun ⟨x2, Or.resolve_left (hpart.2.2.1 x2).1 hx⟩⟩, Or.inr rfl⟩
        have hres : res2 =
            ⟨⟨i1, (iso2 i).toFun ⟨x2, Or.resolve_left (hpart.2.2.1 x2).1 hnv1⟩⟩, Or.inr rfl⟩ :=
          dite_neg_eq hnv1 _ _
        change res2 = ⟨⟨i1, uj⟩, hj⟩
        rw [hres]
        apply Subtype.ext
        dsimp only
        congr 1
        have hsub :
            (⟨x2, Or.resolve_left (hpart.2.2.1 x2).1 hnv1⟩ : (pairComp2 (hp i)).V) =
              (iso2 i).invFun uj :=
          Subtype.ext hx2
        rw [hsub]
        exact (iso2 i).right_inv uj
    right_inv := fun x => by
      dsimp only
      let y : (pairOfConsec (gluedGraphDecomp _S n trList htr_len gAt hs hp iso1 iso2 hinit) i).V :=
        if hx : pairV1 (hs i) x then
          ⟨⟨i0, (iso1 i).toFun ⟨x, hx⟩⟩, Or.inl rfl⟩
        else
          ⟨⟨i1, (iso2 i).toFun ⟨x, Or.resolve_left (hpart.2.2.1 x).1 hx⟩⟩, Or.inr rfl⟩
      change (if h : y.1.1 = i0 then
          ((iso1 i).invFun (cast (congrArg (fun k => (gAt k).V) h) y.1.2)).1
        else
          ((iso2 i).invFun (cast (congrArg (fun k => (gAt k).V) (Fin.ext (by
            rcases y.2 with hu | hu
            . exact False.elim (h (Fin.ext hu))
            . exact hu) : y.1.1 = i1)) y.1.2)).1) = x
      by_cases hx1 : pairV1 (hs i) x
      . have hy : y = ⟨⟨i0, (iso1 i).toFun ⟨x, hx1⟩⟩, Or.inl rfl⟩ := dite_pos_eq hx1 _ _
        rw [hy]
        dsimp only
        rw [dite_pos_eq (rfl : i0 = i0)]
        dsimp only [cast]
        exact congrArg Subtype.val ((iso1 i).left_inv ⟨x, hx1⟩)
      . have hy : y =
            ⟨⟨i1, (iso2 i).toFun ⟨x, Or.resolve_left (hpart.2.2.1 x).1 hx1⟩⟩, Or.inr rfl⟩ :=
          dite_neg_eq hx1 _ _
        rw [hy]
        dsimp only
        rw [dite_neg_eq hne10]
        dsimp only [cast]
        exact congrArg Subtype.val
          ((iso2 i).left_inv ⟨x, Or.resolve_left (hpart.2.2.1 x).1 hx1⟩)
    map_edge := fun u c' v => by
      rcases u with ⟨⟨ju, uu⟩, hju⟩
      rcases v with ⟨⟨jv, vv⟩, hjv⟩
      cases c' with
      | inl g0 =>
          simp only [pairOfConsec, gluedGraphDecomp, gluedGraph]
          by_cases hju0 : ju = i0 <;> by_cases hjv0 : jv = i0
          . subst hju0; subst hjv0
            simp only [dite_true]
            have hm := ((iso1 i).map_edge ((iso1 i).invFun uu) g0 ((iso1 i).invFun vv)).symm
            rw [(iso1 i).right_inv uu, (iso1 i).right_inv vv] at hm
            exact hm
          . have hjv1 : jv = i1 := Fin.ext (by
              rcases hjv with h0 | h1
              . exact False.elim (hjv0 (Fin.ext h0))
              . exact h1)
            subst hju0; subst hjv1
            have hsuc : i1.val = i0.val + 1 := rfl
            simp only [dite_true, hne01, hne10, dite_false, hsuc]
            exact Iff.rfl
          . have hju1 : ju = i1 := Fin.ext (by
              rcases hju with h0 | h1
              . exact False.elim (hju0 (Fin.ext h0))
              . exact h1)
            subst hju1; subst hjv0
            have hnsuc : Not (i0.val = (i0.val + 1) + 1) := by dsimp [i0]; omega
            have hpred : i1.val = i0.val + 1 := rfl
            simp only [dite_true, hne10, dite_false, hnsuc, hpred]
            exact Iff.rfl
          . have hju1 : ju = i1 := Fin.ext (by
              rcases hju with h0 | h1
              . exact False.elim (hju0 (Fin.ext h0))
              . exact h1)
            have hjv1 : jv = i1 := Fin.ext (by
              rcases hjv with h0 | h1
              . exact False.elim (hjv0 (Fin.ext h0))
              . exact h1)
            subst hju1; subst hjv1
            simp only [hju0, dite_false, dite_true]
            have hm := ((iso2 i).map_edge ((iso2 i).invFun uu) g0 ((iso2 i).invFun vv)).symm
            rw [(iso2 i).right_inv uu, (iso2 i).right_inv vv] at hm
            exact hm
      | inr unitArg =>
          cases unitArg
          simp only [pairOfConsec, gluedGraphDecomp, gluedGraph]
          rw [hpart.2.2.2]
          by_cases hju0 : ju = i0 <;> by_cases hjv0 : jv = i0
          . subst hju0; subst hjv0
            simp only [dite_true]
            constructor
            . rintro ⟨a, h, _⟩; exact False.elim (by omega)
            . rintro ⟨_, hx2⟩
              exact False.elim ((hpart.2.2.1 _).2 (And.intro ((iso1 i).invFun _).2 hx2))
          . have hjv1 : jv = i1 := Fin.ext (by
              rcases hjv with h0 | h1
              . exact False.elim (hjv0 (Fin.ext h0))
              . exact h1)
            subst hju0; subst hjv1
            simp only [dite_true, hne10, dite_false]
            constructor
            . intro _; exact And.intro ((iso1 i).invFun uu).2 ((iso2 i).invFun vv).2
            . intro _
              exact Exists.intro (trList[i.val]'(Nat.lt_of_lt_of_eq i.isLt htr_len.symm))
                (Exists.intro rfl rfl)
          . have hju1 : ju = i1 := Fin.ext (by
              rcases hju with h0 | h1
              . exact False.elim (hju0 (Fin.ext h0))
              . exact h1)
            subst hju1; subst hjv0
            simp only [hju0, dite_false, dite_true]
            constructor
            . rintro ⟨a, h, _⟩; dsimp [i0, i1] at h; omega
            . rintro ⟨hx1, _⟩
              exact False.elim ((hpart.2.2.1 _).2 (And.intro hx1 ((iso2 i).invFun uu).2))
          . have hju1 : ju = i1 := Fin.ext (by
              rcases hju with h0 | h1
              . exact False.elim (hju0 (Fin.ext h0))
              . exact h1)
            have hjv1 : jv = i1 := Fin.ext (by
              rcases hjv with h0 | h1
              . exact False.elim (hjv0 (Fin.ext h0))
              . exact h1)
            subst hju1; subst hjv1
            simp only [hju0, dite_false]
            constructor
            . rintro ⟨a, h, _⟩; omega
            . rintro ⟨hx1, _⟩
              exact False.elim ((hpart.2.2.1 _).2 (And.intro hx1 ((iso2 i).invFun uu).2))
    map_label := fun u => by
      rcases u with ⟨⟨j, uj⟩, hj⟩
      dsimp only [pairOfConsec, gluedGraphDecomp, gluedGraph]
      by_cases hj0 : j = i0
      . subst hj0; simp only [dite_true]
        have hl := (iso1 i).map_label ((iso1 i).invFun uj)
        rw [(iso1 i).right_inv uj] at hl
        exact hl.symm
      . have hj1 : j = i1 := Fin.ext (by
          rcases hj with h0 | h1
          . exact False.elim (hj0 (Fin.ext h0))
          . exact h1)
        subst hj1; simp only [hj0, dite_false]
        have hl := (iso2 i).map_label ((iso2 i).invFun uj)
        rw [(iso2 i).right_inv uj] at hl
        exact hl.symm
  }

/-- Lemma 4.4 (`[EV20-P2-6]`): a string `w` is accepted by an `S`-automaton `A` over
an MSO graph storage type `S` iff there exists a `w`-like graph `g in GL(A)`. -/
theorem lem4_4_lang_eq {Sigma Gamma A Q : Type}
    (S : MSOStorageType Sigma Gamma) (aut : SAutomaton S.Theta A Q) (w : List A) :
    aut.lang S.toStorageType w <->
      exists g : FinGraph Sigma (Sum Gamma (Option A)), wLike S A g w /\ GL S aut g := by
  classical
  constructor
  . rintro ⟨q0, qF, cF, trace, hinit, hacc, hmu, hsteps⟩
    rcases sAutSteps_to_seq trace q0 qF S.toStorageType.c_in cF hsteps with
      ⟨qs, cs, hq0, hc0, hqn, hcn, hstep⟩
    let n := trace.length
    have hpair : forall i : Fin n, exists h : FinGraph Sigma (Sum Gamma Unit),
        evalClosed (S.instFormula (trace[i.val]'i.isLt).2) h /\
        exists hp : IsPairGraph h,
          Quotient.mk (graphIsoSetoid Sigma Gamma) (pairComp1 hp) =
            (cs (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))).1 /\
          Quotient.mk (graphIsoSetoid Sigma Gamma) (pairComp2 hp) =
            (cs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))).1 :=
      fun i => (hstep i).2
    let hs : forall i : Fin n, FinGraph Sigma (Sum Gamma Unit) :=
      fun i => Classical.choose (hpair i)
    have hhs : forall i : Fin n,
        evalClosed (S.instFormula (trace[i.val]'i.isLt).2) (hs i) /\
        exists hp : IsPairGraph (hs i),
          Quotient.mk (graphIsoSetoid Sigma Gamma) (pairComp1 hp) =
            (cs (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))).1 /\
          Quotient.mk (graphIsoSetoid Sigma Gamma) (pairComp2 hp) =
            (cs (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))).1 :=
      fun i => Classical.choose_spec (hpair i)
    let hp : forall i : Fin n, IsPairGraph (hs i) := fun i => Classical.choose (hhs i).2
    let gAt : Fin (n + 1) -> FinGraph Sigma Gamma := fun i =>
      if h0 : i.val = 0 then S.g_in
      else Classical.choose (Quotient.exists_rep (cs i).1)
    have hgAt_eq : forall i : Fin (n + 1),
        Quotient.mk (graphIsoSetoid Sigma Gamma) (gAt i) = (cs i).1 := by
      intro i
      by_cases h0 : i.val = 0
      . have hi0 : i = Fin.mk 0 (Nat.zero_lt_succ n) := Fin.ext h0
        subst hi0
        simp only [gAt, dite_true, hc0, MSOStorageType.toStorageType]
      . simp only [gAt, h0, dite_false]
        exact Classical.choose_spec (Quotient.exists_rep (cs i).1)
    let iso1 : forall i : Fin n,
        GraphIso (pairComp1 (hp i)) (gAt (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))) := fun i =>
      Classical.choice (Quotient.exact
        ((Classical.choose_spec (hhs i).2).1.trans
          (hgAt_eq (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))).symm))
    let iso2 : forall i : Fin n,
        GraphIso (pairComp2 (hp i)) (gAt (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))) :=
      fun i => Classical.choice (Quotient.exact
        ((Classical.choose_spec (hhs i).2).2.trans
          (hgAt_eq (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))).symm))
    have hgAt0 : gAt (Fin.mk 0 (Nat.zero_lt_succ n)) = S.g_in := by simp only [gAt, dite_true]
    let hinit0 : GraphIso (gAt (Fin.mk 0 (Nat.zero_lt_succ n))) S.g_in := {
      toFun := cast (congrArg FinGraph.V hgAt0)
      invFun := cast (congrArg FinGraph.V hgAt0.symm)
      left_inv := fun u => by cases hgAt0; rfl
      right_inv := fun v => by cases hgAt0; rfl
      map_edge := fun u c v => by cases hgAt0; exact Iff.rfl
      map_label := fun u => by cases hgAt0; rfl
    }
    let trList := trace.map Prod.fst
    have htr_len : trList.length = n := List.length_map _
    let gGlued := gluedGraph n (fun i => trList[i.val]'(Nat.lt_of_lt_of_eq i.isLt htr_len.symm))
      gAt hs hp iso1 iso2
    let d := gluedGraphDecomp S n trList htr_len gAt hs hp iso1 iso2 hinit0
    refine Exists.intro gGlued (And.intro (Exists.intro d hmu)
      (Exists.intro d (Exists.intro qs (Exists.intro (fun i => (trace[i.val]'i.isLt).2)
        (And.intro (hq0 ▸ hinit) (And.intro (hqn ▸ hacc) (fun i => And.intro ?_ ?_)))))))
    . have htr_i : d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm) = (trace[i.val]'i.isLt).1 := by
        simp [d, gluedGraphDecomp, trList]
      rw [htr_i]
      exact (hstep i).1
    . exact (graphIso_evalClosed_iff
        (gluedGraph_pair_iso S n trList htr_len gAt hs hp iso1 iso2 hinit0 i)
        (S.inst_closed _)).mpr (hhs i).1
  . rintro ⟨g, ⟨d, hmu⟩, ⟨d', qs, ts, hq0, hqn, hstep⟩⟩
    have huniq := stringLike_decomp_unique d d'
    let trace : List (Prod (Option A) S.Theta) :=
      (List.finRange d'.n).map (fun i =>
        (d'.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d'.tr_len.symm), ts i))
    have htr_len : trace.length = d'.n := by simp [trace]
    let cs : Fin (trace.length + 1) -> S.Cfg := fun i =>
      ⟨Quotient.mk (graphIsoSetoid Sigma Gamma)
          { V := { u : g.V // (d'.comp u).val = i.val }
            finV := g.finV.subtype (fun u => (d'.comp u).val = i.val)
              (by rcases d'.comp_nonempty
                    (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (congrArg Nat.succ htr_len))) with
                    ⟨u, hu⟩
                  exact Exists.intro u (congrArg Fin.val hu))
            edge := fun u c v => g.edge u.1 (Sum.inl c) v.1
            loopless := fun u c => g.loopless u.1 (Sum.inl c)
            label := fun u => g.label u.1 }, by
        have hcomp_cfg : forall k : Fin (d'.n + 1),
            evalClosed S.phi_c
              { V := { u : g.V // d'.comp u = k }
                finV := g.finV.subtype (fun u => d'.comp u = k) (d'.comp_nonempty k)
                edge := fun u c v => g.edge u.1 (Sum.inl c) v.1
                loopless := fun u c => g.loopless u.1 (Sum.inl c)
                label := fun u => g.label u.1 } := by
          intro k
          by_cases hd_n : d'.n = 0
          . have hk0 : k = Fin.mk 0 (Nat.zero_lt_succ d'.n) := Fin.ext (by have := k.isLt; omega)
            subst hk0
            rcases d'.init_iso with ⟨iso0⟩
            let g0 : FinGraph Sigma Gamma :=
              { V := { u : g.V // d'.comp u = Fin.mk 0 (Nat.zero_lt_succ d'.n) }
                finV := g.finV.subtype _ (d'.comp_nonempty _)
                edge := fun u c v => g.edge u.1 (Sum.inl c) v.1
                loopless := fun u c => g.loopless u.1 (Sum.inl c)
                label := fun u => g.label u.1 }
            have hiso : GraphIso g0 S.g_in := {
              toFun := iso0.toFun, invFun := iso0.invFun,
              left_inv := iso0.left_inv, right_inv := iso0.right_inv,
              map_edge := fun u c v => by
                have hm := iso0.map_edge u (Sum.inl c) v
                simp only [FinGraph.relabelEdge] at hm
                constructor
                . intro h; rcases hm.mp h with ⟨c0, hc0, heq⟩; cases Sum.inl.inj heq; exact hc0
                . intro h; exact hm.mpr ⟨c, h, rfl⟩
              map_label := iso0.map_label
            }
            exact (graphIso_evalClosed_iff hiso S.phi_c_closed).mpr S.g_in_valid
          . let m := d'.n - 1
            have hm_eq : d'.n = m + 1 := by omega
            by_cases hkn : k.val < d'.n
            . let j : Fin d'.n := Fin.mk k.val hkn
              have hv := S.inst_valid (ts j) (pairOfConsec d' j) (hstep j).2
              rcases hv with ⟨hp, hc1, _⟩
              have hiso : GraphIso
                  { V := { u : g.V // d'.comp u = k }
                    finV := g.finV.subtype _ (d'.comp_nonempty k)
                    edge := fun u c v => g.edge u.1 (Sum.inl c) v.1
                    loopless := fun u c => g.loopless u.1 (Sum.inl c)
                    label := fun u => g.label u.1 }
                  (pairComp1 hp) := {
                toFun := fun u => ⟨⟨u.1, Or.inl (by rw [u.2])⟩, by
                  have hpart := isPairGraph_components hp
                  rcases d'.comp_nonempty (Fin.mk (k.val + 1) (Nat.succ_lt_succ hkn)) with ⟨w, hw⟩
                  have hltw : (d'.comp u.1).val < d'.tr.length := by
                    rw [d'.tr_len, u.2]; exact hkn
                  exact Exists.intro ⟨w, Or.inr (by rw [hw])⟩
                    (Exists.intro (d'.tr[(d'.comp u.1).val]'hltw)
                      ((d'.ae_bridge u.1 _ w).mpr (Exists.intro (by simp only [u.2, hw]) rfl)))⟩
                invFun := fun v => ⟨v.1.1, Fin.ext (by
                  have hstep_v := v.2
                  rcases hstep_v with ⟨w, a, ha⟩
                  have hst := ((d'.ae_bridge v.1.1 a w.1).mp ha).1
                  rcases v.1.2 with h1 | h2 <;> rcases w.2 with w1 | w2 <;> omega)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_edge := fun _ _ _ => Iff.rfl
                map_label := fun _ => rfl
              }
              exact (graphIso_evalClosed_iff hiso S.phi_c_closed).mpr hc1
            . have hk_eq : k.val = m + 1 := by have := k.isLt; omega
              let j : Fin d'.n := Fin.mk m (by omega)
              have hv := S.inst_valid (ts j) (pairOfConsec d' j) (hstep j).2
              rcases hv with ⟨hp, _, hc2⟩
              have hiso : GraphIso
                  { V := { u : g.V // d'.comp u = k }
                    finV := g.finV.subtype _ (d'.comp_nonempty k)
                    edge := fun u c v => g.edge u.1 (Sum.inl c) v.1
                    loopless := fun u c => g.loopless u.1 (Sum.inl c)
                    label := fun u => g.label u.1 }
                  (pairComp2 hp) := {
                toFun := fun u => ⟨⟨u.1, Or.inr (by rw [u.2]; exact hk_eq)⟩, by
                  rcases d'.comp_nonempty (Fin.mk m (by omega)) with ⟨w, hw⟩
                  have hltw : (d'.comp w).val < d'.tr.length := by
                    rw [d'.tr_len, hw]; dsimp only [Fin.val]; omega
                  exact Exists.intro ⟨w, Or.inl (by rw [hw])⟩
                    (Exists.intro (d'.tr[(d'.comp w).val]'hltw)
                      ((d'.ae_bridge w _ u.1).mpr
                        (Exists.intro (by rw [u.2, hw]; dsimp only [Fin.val]; exact hk_eq) rfl)))⟩
                invFun := fun v => ⟨v.1.1, Fin.ext (by
                  rcases v.2 with ⟨w, a, ha⟩
                  have hst := ((d'.ae_bridge w.1 a v.1.1).mp ha).1
                  rcases w.2 with w1 | w2 <;> rcases v.1.2 with v1 | v2
                  . omega
                  . exact v2.trans hk_eq.symm
                  . omega
                  . exact v2.trans hk_eq.symm)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_edge := fun _ _ _ => Iff.rfl
                map_label := fun _ => rfl
              }
              exact (graphIso_evalClosed_iff hiso S.phi_c_closed).mpr hc2
        let gVal : FinGraph Sigma Gamma :=
          { V := { u : g.V // (d'.comp u).val = i.val }
            finV := g.finV.subtype (fun u => (d'.comp u).val = i.val)
              (by rcases d'.comp_nonempty
                    (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (congrArg Nat.succ htr_len))) with
                    ⟨u, hu⟩
                  exact Exists.intro u (congrArg Fin.val hu))
            edge := fun u c v => g.edge u.1 (Sum.inl c) v.1
            loopless := fun u c => g.loopless u.1 (Sum.inl c)
            label := fun u => g.label u.1 }
        let k_i : Fin (d'.n + 1) :=
          Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (congrArg Nat.succ htr_len))
        let gFin : FinGraph Sigma Gamma :=
          { V := { u : g.V // d'.comp u = k_i }
            finV := g.finV.subtype (fun u => d'.comp u = k_i) (d'.comp_nonempty k_i)
            edge := fun u c v => g.edge u.1 (Sum.inl c) v.1
            loopless := fun u c => g.loopless u.1 (Sum.inl c)
            label := fun u => g.label u.1 }
        let hiso_val : GraphIso gVal gFin :=
          { toFun := fun u => ⟨u.1, Fin.ext u.2⟩
            invFun := fun v => ⟨v.1, congrArg Fin.val v.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_edge := fun _ _ _ => Iff.rfl
            map_label := fun _ => rfl }
        change evalClosed S.phi_c gVal
        exact (graphIso_evalClosed_iff hiso_val S.phi_c_closed).mpr (hcomp_cfg k_i)⟩
    have hc0_eq : cs (Fin.mk 0 (Nat.zero_lt_succ trace.length)) = S.toStorageType.c_in := by
      apply Subtype.ext
      apply Quotient.sound
      rcases d'.init_iso with ⟨iso0⟩
      exact Nonempty.intro {
        toFun := fun u => iso0.toFun ⟨u.1, Fin.ext u.2⟩
        invFun := fun v => ⟨(iso0.invFun v).1, congrArg Fin.val (iso0.invFun v).2⟩
        left_inv := fun u => Subtype.ext (congrArg
          (fun (z : { x : g.V // d'.comp x = Fin.mk 0 (Nat.zero_lt_succ d'.n) }) => z.1)
          (iso0.left_inv ⟨u.1, Fin.ext u.2⟩))
        right_inv := fun v => iso0.right_inv v
        map_edge := fun u c v => by
          have hm := iso0.map_edge ⟨u.1, Fin.ext u.2⟩ (Sum.inl c) ⟨v.1, Fin.ext v.2⟩
          simp only [FinGraph.relabelEdge] at hm
          constructor
          . intro h; rcases hm.mp h with ⟨c0, hc0, heq⟩; cases Sum.inl.inj heq; exact hc0
          . intro h; exact hm.mpr ⟨c, h, rfl⟩
        map_label := fun u => iso0.map_label ⟨u.1, Fin.ext u.2⟩
      }
    refine Exists.intro (qs (Fin.mk 0 (Nat.zero_lt_succ d'.n)))
      (Exists.intro (qs (Fin.mk d'.n (Nat.lt_succ_self d'.n)))
      (Exists.intro (cs (Fin.mk trace.length (Nat.lt_succ_self trace.length)))
      (Exists.intro trace (And.intro hq0 (And.intro hqn (And.intro ?_ ?_))))))
    . have htr_fst : trace.map Prod.fst = d'.tr := by
        apply List.ext_getElem (by simp [trace, d'.tr_len])
        intro i hi1 hi2
        simp [trace]
      rw [htr_fst, ← huniq.2.1]; exact hmu
    . have hq_end :
          qs (Fin.mk trace.length (Nat.lt_of_lt_of_eq (Nat.lt_succ_self trace.length)
            (congrArg Nat.succ htr_len))) = qs (Fin.mk d'.n (Nat.lt_succ_self d'.n)) :=
        congrArg qs (Fin.ext htr_len)
      rw [← hc0_eq, ← hq_end]
      refine seq_to_sAutSteps trace
        (fun i => qs (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (congrArg Nat.succ htr_len))))
        cs (fun i => ?_)
      have hi : i.val < d'.n := Nat.lt_of_lt_of_eq i.isLt htr_len
      have hget : trace[i.val]'i.isLt =
          (d'.tr[i.val]'(Nat.lt_of_lt_of_eq hi d'.tr_len.symm), ts (Fin.mk i.val hi)) := by
        simp [trace]
      rw [hget]
      refine And.intro (hstep (Fin.mk i.val hi)).1 ?_
      refine Exists.intro (pairOfConsec d' (Fin.mk i.val hi))
        (And.intro (hstep (Fin.mk i.val hi)).2
          (Exists.intro (pairOfConsec_isPairGraph d' (Fin.mk i.val hi)) (And.intro ?_ ?_)))
      . apply Quotient.sound
        exact Nonempty.intro {
          toFun := fun u => ⟨u.1.1, by
            rcases u.2 with ⟨w, a, ha⟩
            have := ((d'.ae_bridge u.1.1 a w.1).mp ha).1
            rcases u.1.2 with h1 | h2 <;> rcases w.2 with w1 | w2 <;> omega⟩
          invFun := fun v => ⟨⟨v.1, Or.inl v.2⟩, by
            rcases d'.comp_nonempty (Fin.mk (i.val + 1) (Nat.succ_lt_succ hi)) with ⟨w, hw⟩
            have hltv : (d'.comp v.1).val < d'.tr.length := by rw [d'.tr_len, v.2]; exact hi
            exact Exists.intro ⟨w, Or.inr (by simp only [hw])⟩
              (Exists.intro (d'.tr[(d'.comp v.1).val]'hltv)
                ((d'.ae_bridge v.1 _ w).mpr (Exists.intro (by simp only [hw, v.2]) rfl)))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_edge := fun _ _ _ => Iff.rfl
          map_label := fun _ => rfl
        }
      . apply Quotient.sound
        exact Nonempty.intro {
          toFun := fun u => ⟨u.1.1, by
            rcases u.2 with ⟨w, a, ha⟩
            have := ((d'.ae_bridge w.1 a u.1.1).mp ha).1
            rcases w.2 with w1 | w2 <;> rcases u.1.2 with h1 | h2 <;> omega⟩
          invFun := fun v => ⟨⟨v.1, Or.inr v.2⟩, by
            rcases d'.comp_nonempty (Fin.mk i.val (Nat.lt_succ_of_lt hi)) with ⟨w, hw⟩
            have hltw : (d'.comp w).val < d'.tr.length := by rw [d'.tr_len, hw]; exact hi
            exact Exists.intro ⟨w, Or.inl (by simp only [hw])⟩
              (Exists.intro (d'.tr[(d'.comp w).val]'hltw)
                ((d'.ae_bridge w _ v.1).mpr (Exists.intro (by simp only [hw, v.2]) rfl)))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_edge := fun _ _ _ => Iff.rfl
          map_label := fun _ => rfl
        }

/-! ## Section 3: Two-Level Logic `MSOL(S, A)`, Observation 5.1, and Observation 5.3 -/

/-- Two-level monadic second-order formulas `MSOL(S, A)` over an MSO graph storage type `S`
and alphabet `A` (Section 5). -/
inductive MSOSSFormula {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) : Type where
  -- Directed `Ae`-edge test `edge_alpha(x, y)`.
  | edge : Option A -> FVar -> FVar -> MSOSSFormula S A
  -- Component-level membership test `x e X` (true iff some `y in X` is in the same component as `x`).
  | memComp : FVar -> SVar -> MSOSSFormula S A
  -- Storage-instruction test `next(theta, x, y)` on consecutive components.
  | next : S.Theta -> FVar -> FVar -> MSOSSFormula S A
  -- Boolean negation `not phi`.
  | neg : MSOSSFormula S A -> MSOSSFormula S A
  -- Boolean disjunction `phi or psi`.
  | disj : MSOSSFormula S A -> MSOSSFormula S A -> MSOSSFormula S A
  -- First-order node quantifier `exists x. phi`.
  | exNode : FVar -> MSOSSFormula S A -> MSOSSFormula S A
  -- Second-order node-set quantifier `exists X. phi`.
  | exSet : SVar -> MSOSSFormula S A -> MSOSSFormula S A

/-- Free first-order node variables of an `MSOL(S, A)` formula. -/
def FreeFS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma} : MSOSSFormula S A -> List FVar
  | .edge _ x y => [x, y]
  | .memComp x _ => [x]
  | .next _ x y => [x, y]
  | .neg phi => FreeFS phi
  | .disj phi psi => FreeFS phi ++ FreeFS psi
  | .exNode x phi => (FreeFS phi).filter (fun z => z != x)
  | .exSet _ phi => FreeFS phi

/-- Free second-order set variables of an `MSOL(S, A)` formula. -/
def FreeSS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma} : MSOSSFormula S A -> List SVar
  | .edge _ _ _ => []
  | .memComp _ X => [X]
  | .next _ _ _ => []
  | .neg phi => FreeSS phi
  | .disj phi psi => FreeSS phi ++ FreeSS psi
  | .exNode _ phi => FreeSS phi
  | .exSet X phi => (FreeSS phi).filter (fun Z => Z != X)

/-- All second-order set variables occurring anywhere in an `MSOL(S, A)` formula. -/
def AllSS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma} : MSOSSFormula S A -> List SVar
  | .edge _ _ _ => []
  | .memComp _ X => [X]
  | .next _ _ _ => []
  | .neg phi => AllSS phi
  | .disj phi psi => AllSS phi ++ AllSS psi
  | .exNode _ phi => AllSS phi
  | .exSet X phi => X :: AllSS phi

/-- Maximum second-order variable index occurring in an `MSOL(S, A)` formula (`0` if none). -/
def maxAllSS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma} : MSOSSFormula S A -> Nat
  | .edge _ _ _ => 0
  | .memComp _ X => X
  | .next _ _ _ => 0
  | .neg phi => maxAllSS phi
  | .disj phi psi => max (maxAllSS phi) (maxAllSS psi)
  | .exNode _ phi => maxAllSS phi
  | .exSet X phi => max X (maxAllSS phi)

/-- Closedness predicate for `MSOL(S, A)` formulas. -/
def ClosedMSOS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    (phi : MSOSSFormula S A) : Prop :=
  FreeFS phi = [] /\ FreeSS phi = []

/-- Satisfaction `(g, rho) |= phi` for `MSOL(S, A)` over a string-like decomposition `d`
of `g` (Section 5). -/
def evalMSOS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g) :
    Valuation g -> MSOSSFormula S A -> Prop
  | rho, .edge a x y => g.edge (rho.fn x) (Sum.inr a) (rho.fn y)
  | rho, .memComp x X => exists y : g.V, rho.fs X y /\ d.comp (rho.fn x) = d.comp y
  | rho, .next t x y =>
      exists i : Fin d.n,
        (d.comp (rho.fn x)).val = i.val /\
        (d.comp (rho.fn y)).val = i.val + 1 /\
        evalClosed (S.instFormula t) (pairOfConsec d i)
  | rho, .neg phi => Not (evalMSOS g d rho phi)
  | rho, .disj phi psi => evalMSOS g d rho phi \/ evalMSOS g d rho psi
  | rho, .exNode x phi => exists u : g.V, evalMSOS g d (rho.updN x u) phi
  | rho, .exSet X phi => exists U : g.V -> Prop, evalMSOS g d (rho.updS X U) phi

/-- Closed satisfaction `g |= phi` in `MSOL(S, A)`. -/
def evalClosedMSOS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    (phi : MSOSSFormula S A) (g : FinGraph Sigma (Sum Gamma (Option A)))
    (d : StringLikeDecomp S A g) : Prop :=
  evalMSOS g d (defaultValuation g) phi

/-- Big disjunction in `MSOL(S, A)`. -/
def bigOrMSOS {Sigma Gamma A alpha : Type} {S : MSOStorageType Sigma Gamma}
    (xs : List alpha) (f : alpha -> MSOSSFormula S A) : MSOSSFormula S A :=
  match xs with
  | [] => .exNode 0 (.edge none 0 0)
  | a :: rest => .disj (f a) (bigOrMSOS rest f)

/-- Conjunction, implication, universal node quantification, and big conjunction in `MSOL(S, A)`. -/
def conjMSOS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    (phi psi : MSOSSFormula S A) : MSOSSFormula S A :=
  .neg (.disj (.neg phi) (.neg psi))

/-- Implication `phi -> psi` in `MSOL(S, A)`. -/
def impMSOS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    (phi psi : MSOSSFormula S A) : MSOSSFormula S A :=
  .disj (.neg phi) psi

/-- Universal node quantifier `forall x. phi` in `MSOL(S, A)`. -/
def allNodeMSOS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    (x : FVar) (phi : MSOSSFormula S A) : MSOSSFormula S A :=
  .neg (.exNode x (.neg phi))

/-- Big conjunction in `MSOL(S, A)`. -/
def bigAndMSOS {Sigma Gamma A alpha : Type} {S : MSOStorageType Sigma Gamma}
    (xs : List alpha) (f : alpha -> MSOSSFormula S A) : MSOSSFormula S A :=
  match xs with
  | [] => .neg (.exNode 0 (.edge none 0 0))
  | a :: rest => conjMSOS (f a) (bigAndMSOS rest f)

/-- Behavior guard `beh in MSOL(S, A)` (Section 5, Observation 5.1). -/
def behFormula {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A] :
    MSOSSFormula S A :=
  letI := S.finTheta
  allNodeMSOS 0 (allNodeMSOS 1 (bigAndMSOS (FinAlpha.univ : List (Option A)) (fun a =>
    impMSOS (.edge a 0 1) (bigOrMSOS (FinAlpha.univ : List S.Theta) (fun t => .next t 0 1)))))

private theorem eval_bigOrMSOS {Sigma Gamma A alpha : Type} {S : MSOStorageType Sigma Gamma}
    (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g)
    (rho : Valuation g) (xs : List alpha) (f : alpha -> MSOSSFormula S A) :
    evalMSOS g d rho (bigOrMSOS xs f) <-> exists a, Membership.mem xs a /\ evalMSOS g d rho (f a) := by
  induction xs with
  | nil =>
      simp only [bigOrMSOS, evalMSOS, List.not_mem_nil, false_and, exists_false]
      constructor
      . rintro ⟨u, hu⟩; exact g.loopless u _ hu
      . exact False.elim
  | cons a rest ih =>
      simp only [bigOrMSOS, evalMSOS, ih, List.mem_cons]
      constructor
      . rintro (ha | ⟨b, hb, hfb⟩)
        . exact Exists.intro a (And.intro (Or.inl rfl) ha)
        . exact Exists.intro b (And.intro (Or.inr hb) hfb)
      . rintro ⟨b, rfl | hb, hfb⟩
        . exact Or.inl hfb
        . exact Or.inr (Exists.intro b (And.intro hb hfb))

private theorem eval_bigAndMSOS {Sigma Gamma A alpha : Type} {S : MSOStorageType Sigma Gamma}
    (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g)
    (rho : Valuation g) (xs : List alpha) (f : alpha -> MSOSSFormula S A) :
    evalMSOS g d rho (bigAndMSOS xs f) <-> forall a, Membership.mem xs a -> evalMSOS g d rho (f a) := by
  induction xs with
  | nil =>
      simp only [bigAndMSOS, evalMSOS, List.not_mem_nil]
      constructor
      . intro _ a ha; exact nomatch ha
      . intro _; rintro ⟨u, he⟩; exact g.loopless u _ he
  | cons a rest ih =>
      simp only [bigAndMSOS, conjMSOS, evalMSOS, ih, List.mem_cons]
      constructor
      . intro h b hb
        have h' : (evalMSOS g d rho (f a)) /\ (forall b, Membership.mem rest b -> evalMSOS g d rho (f b)) := by
          constructor
          . exact Classical.byContradiction (fun hna => h (Or.inl hna))
          . exact Classical.byContradiction (fun hnr => h (Or.inr hnr))
        rcases hb with rfl | hr
        . exact h'.1
        . exact h'.2 b hr
      . intro h hdisj
        rcases hdisj with hna | hnr
        . exact hna (h a (Or.inl rfl))
        . exact hnr (fun b hb => h b (Or.inr hb))

/-- Observation 5.1: for every `g in G[S, A]`, `g |= beh` iff `B(S, g)` is nonempty. -/
theorem obs5_1_beh_iff {Sigma Gamma A : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) (g : FinGraph Sigma (Sum Gamma (Option A)))
    (d : StringLikeDecomp S A g) :
    evalClosedMSOS (behFormula S A) g d <-> exists bs : List S.Theta, BehavioursOnGraph S g d bs := by
  letI := S.finTheta
  unfold evalClosedMSOS behFormula allNodeMSOS impMSOS
  simp only [evalMSOS, not_exists, Classical.not_not]
  constructor
  . intro h
    have hi_ex : forall i : Fin d.n, exists t : S.Theta,
        evalClosed (S.instFormula t) (pairOfConsec d i) := by
      intro i
      cases d.comp_nonempty (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) with
      | intro u hu =>
          cases d.comp_nonempty (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) with
          | intro v hv =>
              have hltu : (d.comp u).val < d.tr.length := by
                rw [d.tr_len, hu]; exact i.isLt
              have he : g.edge u (Sum.inr (d.tr[(d.comp u).val]'hltu)) v :=
                (d.ae_bridge u _ v).mpr (Exists.intro (by simp only [hu, hv]) rfl)
              have hu_be := (eval_bigAndMSOS g d _ (FinAlpha.univ : List (Option A)) _).mp (h u v)
                (d.tr[(d.comp u).val]'hltu) (FinAlpha.mem_univ _)
              simp only [evalMSOS, Valuation.updN, ite_true,
                (by decide : Not ((0 : FVar) = 1)), ite_false] at hu_be
              have hne_or : (evalMSOS g d (((defaultValuation g).updN 0 u).updN 1 v)
                  (bigOrMSOS (FinAlpha.univ : List S.Theta) (fun t => .next t 0 1))) :=
                Classical.byContradiction (fun hnot => hu_be.elim (fun hno => hno he) hnot)
              rcases (eval_bigOrMSOS g d _ (FinAlpha.univ : List S.Theta) _).mp hne_or with
                ⟨t, _, j, hj1, hj2, heval⟩
              simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
                ite_false] at hj1 hj2
              have hij : j = i := Fin.ext (by simp only [hu] at hj1; exact hj1.symm)
              subst hij
              exact Exists.intro t heval
    let ts : Fin d.n -> S.Theta := fun i => Classical.choose (hi_ex i)
    refine Exists.intro ((List.finRange d.n).map ts)
      (Exists.intro (by simp) (fun i => by
        simp only [List.getElem_map, List.getElem_finRange]
        exact Classical.choose_spec (hi_ex i)))
  . rintro ⟨bs, hlen, hbeh⟩ u v
    refine (eval_bigAndMSOS g d _ (FinAlpha.univ : List (Option A)) _).mpr ?_
    intro a _
    by_cases he : g.edge u (Sum.inr a) v
    . right
      refine (eval_bigOrMSOS g d _ (FinAlpha.univ : List S.Theta) _).mpr ?_
      have hstep := ((d.ae_bridge u a v).mp he).1
      have hi : (d.comp u).val < d.n := by have := (d.comp v).isLt; omega
      let i : Fin d.n := Fin.mk (d.comp u).val hi
      refine Exists.intro (bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
        (And.intro (FinAlpha.mem_univ _) (Exists.intro i ?_))
      simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
      exact And.intro rfl (And.intro hstep (hbeh i))
    . left
      simpa only [evalMSOS, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
        ite_false] using he

/-- Replace all `nu`-edges in a pair-graph formula with disjunctions of `Ae`-edges
(for Observation 5.3). -/
def replaceNuWithAe {Sigma Gamma : Type} (A : Type) [FinAlpha A] :
    MSOFormula Sigma (Sum Gamma Unit) -> MSOFormula Sigma (Sum Gamma (Option A))
  | .lab s x => .lab s x
  | .edge (Sum.inl g0) x y => .edge (Sum.inl g0) x y
  | .edge (Sum.inr ()) x y => bigOr ((FinAlpha.univ : List (Option A)).map Sum.inr) (fun a => .edge a x y)
  | .mem x X => .mem x X
  | .neg phi => .neg (replaceNuWithAe A phi)
  | .disj phi psi => .disj (replaceNuWithAe A phi) (replaceNuWithAe A psi)
  | .exNode x phi => .exNode x (replaceNuWithAe A phi)
  | .exSet X phi => .exSet X (replaceNuWithAe A phi)

private theorem freeF_replaceNuWithAe {Sigma Gamma A : Type} [FinAlpha A] :
    forall (phi : MSOFormula Sigma (Sum Gamma Unit)) (z : FVar),
      Membership.mem (FreeF (replaceNuWithAe A phi)) z -> Membership.mem (FreeF phi) z
  | .lab _ _, _, h => h
  | .edge (Sum.inl _) _ _, _, h => h
  | .edge (Sum.inr ()) x y, z, h => by
      rcases freeF_edgeList _ x y z h with rfl | rfl
      . exact List.mem_cons_self
      . exact List.mem_cons_of_mem x (List.mem_singleton.mpr rfl)
  | .mem _ _, _, h => h
  | .neg phi, z, h => freeF_replaceNuWithAe phi z h
  | .disj phi psi, z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeF_replaceNuWithAe phi z h1)
      | inr h2 => exact List.mem_append_right _ (freeF_replaceNuWithAe psi z h2)
  | .exNode x phi, z, h => by
      have hm := List.mem_filter.mp h
      exact List.mem_filter.mpr (And.intro (freeF_replaceNuWithAe phi z hm.1) hm.2)
  | .exSet _ phi, z, h => freeF_replaceNuWithAe phi z h

private theorem freeS_replaceNuWithAe {Sigma Gamma A : Type} [FinAlpha A] :
    forall (phi : MSOFormula Sigma (Sum Gamma Unit)),
      FreeS (replaceNuWithAe A phi) = FreeS phi
  | .lab _ _ => rfl
  | .edge (Sum.inl _) _ _ => rfl
  | .edge (Sum.inr ()) x y => freeS_edgeList _ x y
  | .mem _ _ => rfl
  | .neg phi => freeS_replaceNuWithAe phi
  | .disj phi psi => by simp [replaceNuWithAe, FreeS, freeS_replaceNuWithAe phi, freeS_replaceNuWithAe psi]
  | .exNode _ phi => freeS_replaceNuWithAe phi
  | .exSet X phi => by simp [replaceNuWithAe, FreeS, freeS_replaceNuWithAe phi]

private theorem mem_allS_edgeList_eq_zero {Sigma Gamma : Type} (ls : List Gamma)
    (x y : FVar) (Z : SVar) :
    Membership.mem (AllS (edgeList (Sigma := Sigma) ls x y)) Z -> Z = 0 := by
  induction ls with
  | nil =>
      intro h
      simp only [edgeList, bigOr, msoFalse, msoTrue, AllS, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl
  | cons _ rest ih =>
      intro h
      simp only [edgeList, bigOr, AllS, List.mem_append] at h
      rcases h with h1 | h2
      . exact nomatch h1
      . exact ih h2

private theorem mem_allS_replaceNuWithAe {Sigma Gamma A : Type} [FinAlpha A] :
    forall (phi : MSOFormula Sigma (Sum Gamma Unit)) (Z : SVar),
      Membership.mem (AllS (replaceNuWithAe A phi)) Z ->
      Z = 0 \/ Membership.mem (AllS phi) Z
  | .lab _ _, _, h => by simp [replaceNuWithAe, AllS] at h
  | .edge c x y, Z, h => by
      cases c with
      | inl _ => simp [replaceNuWithAe, AllS] at h
      | inr _ => exact Or.inl (mem_allS_edgeList_eq_zero _ x y Z h)
  | .mem _ _, _, h => Or.inr h
  | .neg phi, Z, h => mem_allS_replaceNuWithAe phi Z h
  | .disj phi psi, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 =>
          rcases mem_allS_replaceNuWithAe phi Z h1 with rfl | hp
          . exact Or.inl rfl
          . exact Or.inr (List.mem_append_left _ hp)
      | inr h2 =>
          rcases mem_allS_replaceNuWithAe psi Z h2 with rfl | hq
          . exact Or.inl rfl
          . exact Or.inr (List.mem_append_right _ hq)
  | .exNode _ phi, Z, h => mem_allS_replaceNuWithAe phi Z h
  | .exSet X phi, Z, h => by
      rcases List.mem_cons.mp h with rfl | hm
      . exact Or.inr List.mem_cons_self
      . rcases mem_allS_replaceNuWithAe phi Z hm with rfl | hp
        . exact Or.inl rfl
        . exact Or.inr (List.mem_cons_of_mem X hp)

private theorem replaceNuWithAe_evalClosed {Sigma Gamma A : Type} [FinAlpha A]
    {S : MSOStorageType Sigma Gamma} {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (i : Fin d.n)
    (theta : MSOFormula Sigma (Sum Gamma Unit)) (_hcl : Closed theta) :
    evalClosed theta (pairOfConsec d i) <->
      evalClosed (replaceNuWithAe A theta) (g.inducedSubgraph
        (fun u => (d.comp u).val = i.val \/ (d.comp u).val = i.val + 1)
        (by cases d.comp_nonempty (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) with
            | intro u hu => exact Exists.intro u (Or.inl (by simp only [hu])))) := by
  let gSub := g.inducedSubgraph
    (fun u => (d.comp u).val = i.val \/ (d.comp u).val = i.val + 1)
    (by cases d.comp_nonempty (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) with
        | intro u hu => exact Exists.intro u (Or.inl (by simp only [hu])))
  have hgen : forall (phi : MSOFormula Sigma (Sum Gamma Unit))
      (rho1 : Valuation (pairOfConsec d i)) (rho2 : Valuation gSub),
      (forall x, rho1.fn x = rho2.fn x) ->
      (forall X u, rho1.fs X u <-> rho2.fs X u) ->
      (eval (pairOfConsec d i) rho1 phi <-> eval gSub rho2 (replaceNuWithAe A phi)) := by
    intro phi
    induction phi with
    | lab s x =>
        intro rho1 rho2 hfn _
        simp only [replaceNuWithAe, eval, pairOfConsec, gSub, FinGraph.inducedSubgraph, hfn x]
    | edge c x y =>
        intro rho1 rho2 hfn _
        cases c with
        | inl g0 =>
            simp only [replaceNuWithAe, eval, pairOfConsec, gSub, FinGraph.inducedSubgraph, hfn]
        | inr u0 =>
            cases u0
            dsimp only [replaceNuWithAe]
            rw [eval_bigOr]
            simp only [eval, pairOfConsec, gSub, FinGraph.inducedSubgraph, hfn]
            constructor
            . rintro ⟨a, ha⟩
              exact Exists.intro (Sum.inr a : Sum Gamma (Option A))
                (And.intro (List.mem_map.mpr (Exists.intro a (And.intro (FinAlpha.mem_univ a) rfl))) ha)
            . rintro ⟨_, hc, ha⟩
              rcases List.mem_map.mp hc with ⟨a, _, rfl⟩
              exact Exists.intro a ha
    | mem x X =>
        intro rho1 rho2 hfn hfs
        simp only [replaceNuWithAe, eval, hfn x]
        exact hfs X (rho2.fn x)
    | neg phi ih =>
        intro rho1 rho2 hfn hfs
        exact not_congr (ih rho1 rho2 hfn hfs)
    | disj phi psi ih1 ih2 =>
        intro rho1 rho2 hfn hfs
        exact or_congr (ih1 rho1 rho2 hfn hfs) (ih2 rho1 rho2 hfn hfs)
    | exNode x phi ih =>
        intro rho1 rho2 hfn hfs
        simp only [replaceNuWithAe, eval]
        constructor <;> rintro ⟨u, hu⟩ <;> refine Exists.intro u ?_
        . refine (ih (rho1.updN x u) (rho2.updN x u) ?_ hfs).mp hu
          intro z; by_cases hz : z = x
          . subst hz; simp only [Valuation.updN, ite_true]; rfl
          . simp only [Valuation.updN, hz, ite_false]; exact hfn z
        . refine (ih (rho1.updN x u) (rho2.updN x u) ?_ hfs).mpr hu
          intro z; by_cases hz : z = x
          . subst hz; simp only [Valuation.updN, ite_true]; rfl
          . simp only [Valuation.updN, hz, ite_false]; exact hfn z
    | exSet X phi ih =>
        intro rho1 rho2 hfn hfs
        simp only [replaceNuWithAe, eval]
        constructor <;> rintro ⟨U, hU⟩ <;> refine Exists.intro U ?_
        . refine (ih (rho1.updS X U) (rho2.updS X U) hfn ?_).mp hU
          intro Z u; by_cases hZ : Z = X
          . subst hZ; simp [Valuation.updS]
          . simp [Valuation.updS, hZ, hfs Z u]
        . refine (ih (rho1.updS X U) (rho2.updS X U) hfn ?_).mpr hU
          intro Z u; by_cases hZ : Z = X
          . subst hZ; simp [Valuation.updS]
          . simp [Valuation.updS, hZ, hfs Z u]
  exact hgen theta (defaultValuation (pairOfConsec d i)) (defaultValuation gSub)
    (fun _ => rfl) (fun _ _ => Iff.rfl)

/-- Maximum second-order variable index appearing in any instruction formula of `S`. -/
def maxAllSTheta {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) : Nat :=
  letI := S.finTheta
  (FinAlpha.univ : List S.Theta).foldl (fun acc t => max acc (maxAllS (S.instFormula t))) 0

private theorem le_foldl_max {alpha : Type} (f : alpha -> Nat) :
    forall (xs : List alpha) (init : Nat) (a : alpha),
      (init <= xs.foldl (fun acc x => max acc (f x)) init) /\
      (Membership.mem xs a -> f a <= xs.foldl (fun acc x => max acc (f x)) init)
  | [], init, a => And.intro (Nat.le_refl init) (fun h => nomatch h)
  | x :: rest, init, a => by
      have ih1 := le_foldl_max f rest (max init (f x)) a
      constructor
      . exact Nat.le_trans (Nat.le_max_left init (f x)) ih1.1
      . intro hm
        rcases List.mem_cons.mp hm with rfl | hr
        . exact Nat.le_trans (Nat.le_max_right init (f a)) ih1.1
        . exact ih1.2 hr

/-- Equivalence-class predicate `ec(x, X)` asserting `X` is the `eq_Ae`-class of `x`. -/
def ecFormula {Sigma Gamma : Type} (A : Type) [FinAlpha A] (x : FVar) (X : SVar) :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let y := x + 1
  allNode y (iff (.mem y X) (eqAeFormula A x y))

/-- Union predicate `union(X, Y, Z)` asserting `Z = X union Y`. -/
def unionFormula {Sigma Gamma : Type} (X Y Z : SVar) : MSOFormula Sigma Gamma :=
  allNode 0 (iff (.mem 0 Z) (.disj (.mem 0 X) (.mem 0 Y)))

/-- Alpha-fresh translation (`[EV20-P2-5]`) from `MSOL(S, A)` to `MSOL(Sigma, Gamma (+) Ae)`
taking all freshly bound set variables `X0, Y0, Z0` strictly above `max (maxAllSS phi) (maxAllSTheta S)`. -/
def translateMSOLSWith {Sigma Gamma A : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma)
    (X0 Y0 Z0 : SVar) :
    MSOSSFormula S A -> MSOFormula Sigma (Sum Gamma (Option A))
  | .edge a x y => .edge (Sum.inr a) x y
  | .memComp x X =>
      let y := x + 1
      .exNode y (conj (.mem y X) (eqAeFormula A x y))
  | .next t x y =>
      conj (edgeList ((FinAlpha.univ : List (Option A)).map Sum.inr) x y)
        (allSet X0 (allSet Y0 (allSet Z0
          (imp (conj (ecFormula A x X0) (conj (ecFormula A y Y0) (unionFormula X0 Y0 Z0)))
               (relativize Z0 (replaceNuWithAe A (S.instFormula t)))))))
  | .neg phi => .neg (translateMSOLSWith S X0 Y0 Z0 phi)
  | .disj phi psi => .disj (translateMSOLSWith S X0 Y0 Z0 phi) (translateMSOLSWith S X0 Y0 Z0 psi)
  | .exNode x phi => .exNode x (translateMSOLSWith S X0 Y0 Z0 phi)
  | .exSet X phi => .exSet X (translateMSOLSWith S X0 Y0 Z0 phi)

/-- Observation 5.3 constructive translator `phi -> phi' in MSOL(Sigma, Gamma (+) Ae)`. -/
def translateMSOLS {Sigma Gamma A : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma)
    (phi : MSOSSFormula S A) : MSOFormula Sigma (Sum Gamma (Option A)) :=
  let base := max (maxAllSS phi) (maxAllSTheta S)
  translateMSOLSWith S (base + 1) (base + 2) (base + 3) phi

private theorem maxAllSS_le_base {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma} :
    forall (phi : MSOSSFormula S A) (Z : SVar),
      Membership.mem (AllSS phi) Z -> Z <= maxAllSS phi
  | .edge _ _ _, _, h => nomatch h
  | .memComp _ _, _, h => by rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | .next _ _ _, _, h => nomatch h
  | .neg phi, Z, h => maxAllSS_le_base phi Z h
  | .disj phi psi, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact Nat.le_trans (maxAllSS_le_base phi Z h1) (Nat.le_max_left _ _)
      | inr h2 => exact Nat.le_trans (maxAllSS_le_base psi Z h2) (Nat.le_max_right _ _)
  | .exNode _ phi, Z, h => maxAllSS_le_base phi Z h
  | .exSet X phi, Z, h => by
      rcases List.mem_cons.mp h with rfl | hm
      . exact Nat.le_max_left _ _
      . exact Nat.le_trans (maxAllSS_le_base phi Z hm) (Nat.le_max_right _ _)

private theorem freeS_ecFormula {Sigma Gamma : Type} (A : Type) [FinAlpha A]
    (x : FVar) (X Z : SVar) :
    Membership.mem (FreeS (ecFormula (Sigma := Sigma) (Gamma := Gamma) A x X)) Z -> Z = X := by
  intro h
  simp only [ecFormula, allNode, iff, conj, imp, FreeS, freeS_eqAeFormula, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, false_or, List.append_nil] at h
  rcases h with h | h <;> exact h

private theorem freeF_iff {Sigma Gamma : Type} (a b : MSOFormula Sigma Gamma) (z : FVar) :
    Membership.mem (FreeF (iff a b)) z ->
    Membership.mem (FreeF a) z \/ Membership.mem (FreeF b) z := by
  intro h
  simp only [iff, conj, imp, FreeF, List.mem_append] at h
  rcases h with (h1 | h2) | (h3 | h4)
  . exact Or.inl h1
  . exact Or.inr h2
  . exact Or.inr h3
  . exact Or.inl h4

private theorem freeF_ecFormula {Sigma Gamma : Type} (A : Type) [FinAlpha A]
    (x : FVar) (X : SVar) (z : FVar) :
    Membership.mem (FreeF (ecFormula (Sigma := Sigma) (Gamma := Gamma) A x X)) z -> z = x := by
  intro h
  simp only [ecFormula, allNode, FreeF, List.mem_filter] at h
  rcases freeF_iff _ _ z h.1 with h1 | h2
  . simp only [FreeF, List.mem_singleton] at h1
    rw [h1] at h
    simp at h
  . rcases freeF_eqAeFormula (A := A) x (x + 1) z h2 with rfl | rfl
    . rfl
    . simp at h

private theorem freeS_unionFormula {Sigma Gamma : Type} (X Y Z W : SVar) :
    Membership.mem (FreeS (unionFormula (Sigma := Sigma) (Gamma := Gamma) X Y Z)) W ->
    W = X \/ W = Y \/ W = Z := by
  intro h
  simp only [unionFormula, allNode, iff, conj, imp, FreeS, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | (rfl | rfl)) | ((rfl | rfl) | rfl)) |
    ((rfl | (rfl | rfl)) | ((rfl | rfl) | rfl))
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem freeF_unionFormula {Sigma Gamma : Type} (X Y Z : SVar) :
    FreeF (unionFormula (Sigma := Sigma) (Gamma := Gamma) X Y Z) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  simp only [unionFormula, allNode, FreeF, List.mem_filter] at hz
  rcases freeF_iff _ _ z hz.1 with h1 | h2
  . simp only [FreeF, List.mem_singleton] at h1
    rw [h1] at hz; simp at hz
  . simp only [FreeF, List.mem_append, List.mem_singleton] at h2
    rcases h2 with h2' | h2' <;> (rw [h2'] at hz; simp at hz)

private theorem freeS_translateMSOLSWith_subset {Sigma Gamma A : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) (X0 Y0 Z0 : SVar) :
    forall (phi : MSOSSFormula S A) (Z : SVar),
      Membership.mem (FreeS (translateMSOLSWith S X0 Y0 Z0 phi)) Z ->
      Membership.mem (FreeSS phi) Z
  | .edge _ _ _, _, h => nomatch h
  | .memComp x X, Z, h => by
      simp only [translateMSOLSWith, conj, FreeS, freeS_eqAeFormula, List.mem_singleton,
        List.append_nil] at h
      exact List.mem_singleton.mpr h
  | .next t x y, Z, h => by
      simp only [translateMSOLSWith, conj, allSet, imp, FreeS, freeS_edgeList,
        List.mem_filter, List.mem_append, List.nil_append] at h
      rcases h with ⟨⟨⟨((hec1 | (hec2 | hunion)) | hrel), hneZ⟩, hneY⟩, hneX⟩
      . have hzx := freeS_ecFormula A x X0 Z hec1
        rw [hzx] at hneX; simp at hneX
      . have hzy := freeS_ecFormula A y Y0 Z hec2
        rw [hzy] at hneY; simp at hneY
      . rcases freeS_unionFormula X0 Y0 Z0 Z hunion with rfl | rfl | rfl
        . simp at hneX
        . simp at hneY
        . simp at hneZ
      . rcases freeS_relativize Z0 (replaceNuWithAe A (S.instFormula t)) Z hrel with rfl | hmem
        . simp at hneZ
        . rw [freeS_replaceNuWithAe, (S.inst_closed t).2] at hmem
          exact nomatch hmem
  | .neg phi, Z, h => freeS_translateMSOLSWith_subset S X0 Y0 Z0 phi Z h
  | .disj phi psi, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeS_translateMSOLSWith_subset S X0 Y0 Z0 phi Z h1)
      | inr h2 => exact List.mem_append_right _ (freeS_translateMSOLSWith_subset S X0 Y0 Z0 psi Z h2)
  | .exNode x phi, Z, h => freeS_translateMSOLSWith_subset S X0 Y0 Z0 phi Z h
  | .exSet X phi, Z, h => by
      have hm := List.mem_filter.mp h
      exact List.mem_filter.mpr (And.intro (freeS_translateMSOLSWith_subset S X0 Y0 Z0 phi Z hm.1) hm.2)

private theorem freeF_translateMSOLSWith_subset {Sigma Gamma A : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) (X0 Y0 Z0 : SVar) :
    forall (phi : MSOSSFormula S A) (z : FVar),
      Membership.mem (FreeF (translateMSOLSWith S X0 Y0 Z0 phi)) z ->
      Membership.mem (FreeFS phi) z
  | .edge _ _ _, _, h => h
  | .memComp x X, z, h => by
      simp only [translateMSOLSWith, conj, FreeF, List.mem_filter, List.mem_append,
        List.mem_singleton] at h
      rcases h.1 with rfl | h2
      . exact False.elim (by simpa using h.2)
      . rcases freeF_eqAeFormula (A := A) x (x + 1) z h2 with rfl | rfl
        . exact List.mem_singleton.mpr rfl
        . exact False.elim (by simpa using h.2)
  | .next t x y, z, h => by
      simp only [translateMSOLSWith, conj, allSet, imp, FreeF, freeF_unionFormula,
        List.mem_append, List.not_mem_nil, or_false] at h
      rcases h with h1 | ((hec1 | hec2) | hrel)
      . rcases freeF_edgeList _ x y z h1 with rfl | rfl
        . exact List.mem_cons_self
        . exact List.mem_cons_of_mem x (List.mem_singleton.mpr rfl)
      . rw [freeF_ecFormula A x X0 z hec1]
        exact List.mem_cons_self
      . rw [freeF_ecFormula A y Y0 z hec2]
        exact List.mem_cons_of_mem x (List.mem_singleton.mpr rfl)
      . have h2 := freeF_replaceNuWithAe (S.instFormula t) z
          (freeF_relativize Z0 (replaceNuWithAe A (S.instFormula t)) z hrel)
        rw [(S.inst_closed t).1] at h2
        exact nomatch h2
  | .neg phi, z, h => freeF_translateMSOLSWith_subset S X0 Y0 Z0 phi z h
  | .disj phi psi, z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeF_translateMSOLSWith_subset S X0 Y0 Z0 phi z h1)
      | inr h2 => exact List.mem_append_right _ (freeF_translateMSOLSWith_subset S X0 Y0 Z0 psi z h2)
  | .exNode x phi, z, h => by
      have hm := List.mem_filter.mp h
      exact List.mem_filter.mpr (And.intro (freeF_translateMSOLSWith_subset S X0 Y0 Z0 phi z hm.1) hm.2)
  | .exSet _ phi, z, h => freeF_translateMSOLSWith_subset S X0 Y0 Z0 phi z h

/-- Translation `translateMSOLS` preserves closedness. -/
theorem closed_translateMSOLS {Sigma Gamma A : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) {phi : MSOSSFormula S A} (hcl : ClosedMSOS phi) :
    Closed (translateMSOLS S phi) := by
  let base := max (maxAllSS phi) (maxAllSTheta S)
  constructor
  . apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have := freeF_translateMSOLSWith_subset S (base + 1) (base + 2) (base + 3) phi z hz
    rw [hcl.1] at this; exact nomatch this
  . apply List.eq_nil_iff_forall_not_mem.mpr
    intro Z hZ
    have := freeS_translateMSOLSWith_subset S (base + 1) (base + 2) (base + 3) phi Z hZ
    rw [hcl.2] at this; exact nomatch this

/-- Observation 5.3 valuation equivalence: on any string-like graph `g in G[S, A]`,
`translateMSOLS S phi` agrees with `phi` on all valuations whenever `X0, Y0, Z0` avoid
`AllSS phi` and all instruction formulas of `S`. -/
theorem translateMSOLSWith_eval_iff {Sigma Gamma A : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (X0 Y0 Z0 : SVar)
    (hXY : Not (X0 = Y0)) (hXZ : Not (X0 = Z0)) (hYZ : Not (Y0 = Z0)) (hZ0 : Not (Z0 = 0))
    (hZ_th : forall t : S.Theta, Not (Membership.mem (AllS (S.instFormula t)) Z0)) :
    forall (phi : MSOSSFormula S A) (rho : Valuation g),
      (forall Z, Membership.mem (AllSS phi) Z -> Not (Z = X0) /\ Not (Z = Y0) /\ Not (Z = Z0)) ->
      (evalMSOS g d rho phi <-> eval g rho (translateMSOLSWith S X0 Y0 Z0 phi))
  | .edge a x y, rho, _ => Iff.rfl
  | .memComp x X, rho, _ => by
      have hx_ne : Not (x = x + 1) := by dsimp [FVar]; omega
      simp only [evalMSOS, translateMSOLSWith, eval, eval_conj, eval_eqAeFormula, Valuation.updN,
        ite_true, hx_ne, ite_false]
      constructor
      . rintro ⟨y, hyX, hcomp⟩
        exact Exists.intro y (And.intro hyX ((stringLike_same_comp_iff_eqAe d (rho.fn x) y).mp hcomp))
      . rintro ⟨y, hyX, heq⟩
        exact Exists.intro y (And.intro hyX ((stringLike_same_comp_iff_eqAe d (rho.fn x) y).mpr heq))
  | .next t x y, rho, _ => by
      simp only [evalMSOS, translateMSOLSWith, eval_conj, eval_edgeList, eval_allSet, eval_imp,
        List.mem_map]
      constructor
      . rintro ⟨i, hx, hy, heval⟩
        constructor
        . have hlt : (d.comp (rho.fn x)).val < d.tr.length := by rw [d.tr_len, hx]; exact i.isLt
          exact Exists.intro (Sum.inr (d.tr[(d.comp (rho.fn x)).val]'hlt))
            (And.intro ⟨_, FinAlpha.mem_univ _, rfl⟩
              ((d.ae_bridge (rho.fn x) _ (rho.fn y)).mpr (Exists.intro (by rw [hx, hy]) rfl)))
        . intro U_X U_Y U_Z ⟨hecX, hecY, hunion⟩
          have hUX : forall u, U_X u <-> d.comp u = d.comp (rho.fn x) := by
            intro u
            unfold ecFormula at hecX
            have hx_ne : Not (x = x + 1) := by dsimp [FVar]; omega
            simp only [eval_allNode, eval_iff, eval, eval_eqAeFormula, Valuation.updN, ite_true,
              hx_ne, ite_false] at hecX
            have hu := hecX u
            simp only [Valuation.updS, ite_true, hXZ, hXY, ite_false] at hu
            exact hu.trans
              ((stringLike_same_comp_iff_eqAe d (rho.fn x) u).symm.trans
                (Iff.intro Eq.symm Eq.symm))
          have hUY : forall u, U_Y u <-> d.comp u = d.comp (rho.fn y) := by
            intro u
            unfold ecFormula at hecY
            have hy_ne : Not (y = y + 1) := by dsimp [FVar]; omega
            simp only [eval_allNode, eval_iff, eval, eval_eqAeFormula, Valuation.updN, ite_true,
              hy_ne, ite_false] at hecY
            have hu := hecY u
            simp only [Valuation.updS, ite_true, hYZ, ite_false] at hu
            exact hu.trans
              ((stringLike_same_comp_iff_eqAe d (rho.fn y) u).symm.trans
                (Iff.intro Eq.symm Eq.symm))
          have hUZ : forall u, U_Z u <-> (d.comp u).val = i.val \/ (d.comp u).val = i.val + 1 := by
            intro u
            unfold unionFormula at hunion
            simp only [eval_allNode, eval_iff, eval] at hunion
            have hu := hunion u
            simp only [Valuation.updN, Valuation.updS, ite_true, hYZ, hXZ, hXY, ite_false] at hu
            rw [hu, hUX u, hUY u]
            constructor
            . rintro (h1 | h2)
              . left; rw [← hx]; exact congrArg Fin.val h1
              . right; rw [← hy]; exact congrArg Fin.val h2
            . rintro (h1 | h2)
              . left; exact Fin.ext (h1.trans hx.symm)
              . right; exact Fin.ext (h2.trans hy.symm)
          have hcl' : Closed (replaceNuWithAe A (S.instFormula t)) :=
            And.intro (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => by
              have := freeF_replaceNuWithAe (S.instFormula t) z hz
              rw [(S.inst_closed t).1] at this; exact nomatch this))
              ((freeS_replaceNuWithAe (S.instFormula t)).trans (S.inst_closed t).2)
          have hZ_fresh : Not (Membership.mem (AllS (replaceNuWithAe A (S.instFormula t))) Z0) := by
            intro hm
            rcases mem_allS_replaceNuWithAe (S.instFormula t) Z0 hm with rfl | ht
            . exact hZ0 rfl
            . exact hZ_th t ht
          have hne_sub : exists v : g.V,
              (d.comp v).val = i.val \/ (d.comp v).val = i.val + 1 := by
            cases d.comp_nonempty (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) with
            | intro v hv => exact Exists.intro v (Or.inl (congrArg Fin.val hv))
          refine (relativize_evalClosed_iff hne_sub hcl' hZ_fresh _ (fun v => by
            simp only [Valuation.updS, ite_true]; exact hUZ v)).mp ?_
          exact (replaceNuWithAe_evalClosed d i (S.instFormula t) (S.inst_closed t)).mp heval
      . rintro ⟨⟨_, ⟨a, _, rfl⟩, hae⟩, hfor⟩
        have hstep := ((d.ae_bridge (rho.fn x) a (rho.fn y)).mp hae).1
        have hi : (d.comp (rho.fn x)).val < d.n := by have := (d.comp (rho.fn y)).isLt; omega
        let i : Fin d.n := Fin.mk (d.comp (rho.fn x)).val hi
        let UX : g.V -> Prop := fun u => d.comp u = d.comp (rho.fn x)
        let UY : g.V -> Prop := fun u => d.comp u = d.comp (rho.fn y)
        let UZ : g.V -> Prop := fun u => (d.comp u).val = i.val \/ (d.comp u).val = i.val + 1
        have hecX : eval g (((rho.updS X0 UX).updS Y0 UY).updS Z0 UZ) (ecFormula A x X0) := by
          unfold ecFormula
          have hx_ne : Not (x = x + 1) := by dsimp [FVar]; omega
          simp only [eval_allNode, eval_iff, eval, eval_eqAeFormula, Valuation.updN, Valuation.updS,
            ite_true, hx_ne, hXZ, hXY, ite_false]
          intro u
          exact (Iff.intro Eq.symm Eq.symm).trans (stringLike_same_comp_iff_eqAe d (rho.fn x) u)
        have hecY : eval g (((rho.updS X0 UX).updS Y0 UY).updS Z0 UZ) (ecFormula A y Y0) := by
          unfold ecFormula
          have hy_ne : Not (y = y + 1) := by dsimp [FVar]; omega
          simp only [eval_allNode, eval_iff, eval, eval_eqAeFormula, Valuation.updN, Valuation.updS,
            ite_true, hy_ne, hYZ, ite_false]
          intro u
          exact (Iff.intro Eq.symm Eq.symm).trans (stringLike_same_comp_iff_eqAe d (rho.fn y) u)
        have hunion : eval g (((rho.updS X0 UX).updS Y0 UY).updS Z0 UZ) (unionFormula X0 Y0 Z0) := by
          unfold unionFormula
          simp only [eval_allNode, eval_iff, eval, Valuation.updN, Valuation.updS, ite_true,
            hYZ, hXZ, hXY, ite_false]
          intro u
          constructor
          . rintro (h1 | h2)
            . left; exact Fin.ext h1
            . right; exact Fin.ext (h2.trans hstep.symm)
          . rintro (h1 | h2)
            . left; exact congrArg Fin.val h1
            . right; exact (congrArg Fin.val h2).trans hstep
        have hrel := hfor UX UY UZ (And.intro hecX (And.intro hecY hunion))
        have hcl' : Closed (replaceNuWithAe A (S.instFormula t)) :=
          And.intro (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => by
            have := freeF_replaceNuWithAe (S.instFormula t) z hz
            rw [(S.inst_closed t).1] at this; exact nomatch this))
            ((freeS_replaceNuWithAe (S.instFormula t)).trans (S.inst_closed t).2)
        have hZ_fresh : Not (Membership.mem (AllS (replaceNuWithAe A (S.instFormula t))) Z0) := by
          intro hm
          rcases mem_allS_replaceNuWithAe (S.instFormula t) Z0 hm with rfl | ht
          . exact hZ0 rfl
          . exact hZ_th t ht
        have hne_sub2 : exists v : g.V, UZ v := Exists.intro (rho.fn x) (Or.inl rfl)
        have hne_sub2 : exists v : g.V, UZ v := Exists.intro (rho.fn x) (Or.inl rfl)
        have hev_sub := (relativize_evalClosed_iff hne_sub2 hcl' hZ_fresh _ (fun v => by
          simp only [Valuation.updS, ite_true])).mpr hrel
        refine Exists.intro i (And.intro rfl (And.intro hstep ?_))
        exact (replaceNuWithAe_evalClosed d i (S.instFormula t) (S.inst_closed t)).mpr hev_sub
  | .neg phi, rho, hfresh =>
      not_congr (translateMSOLSWith_eval_iff S d X0 Y0 Z0 hXY hXZ hYZ hZ0 hZ_th phi rho hfresh)
  | .disj phi psi, rho, hfresh =>
      or_congr
        (translateMSOLSWith_eval_iff S d X0 Y0 Z0 hXY hXZ hYZ hZ0 hZ_th phi rho
          (fun Z hZ => hfresh Z (List.mem_append_left _ hZ)))
        (translateMSOLSWith_eval_iff S d X0 Y0 Z0 hXY hXZ hYZ hZ0 hZ_th psi rho
          (fun Z hZ => hfresh Z (List.mem_append_right _ hZ)))
  | .exNode x phi, rho, hfresh => by
      simp only [evalMSOS, translateMSOLSWith, eval]
      constructor <;> rintro ⟨u, hu⟩ <;> refine Exists.intro u ?_
      . exact (translateMSOLSWith_eval_iff S d X0 Y0 Z0 hXY hXZ hYZ hZ0 hZ_th phi (rho.updN x u) hfresh).mp hu
      . exact (translateMSOLSWith_eval_iff S d X0 Y0 Z0 hXY hXZ hYZ hZ0 hZ_th phi (rho.updN x u) hfresh).mpr hu
  | .exSet X phi, rho, hfresh => by
      simp only [evalMSOS, translateMSOLSWith, eval]
      constructor <;> rintro ⟨U, hU⟩ <;> refine Exists.intro U ?_
      . exact (translateMSOLSWith_eval_iff S d X0 Y0 Z0 hXY hXZ hYZ hZ0 hZ_th phi (rho.updS X U)
          (fun Z hZ => hfresh Z (List.mem_cons_of_mem X hZ))).mp hU
      . exact (translateMSOLSWith_eval_iff S d X0 Y0 Z0 hXY hXZ hYZ hZ0 hZ_th phi (rho.updS X U)
          (fun Z hZ => hfresh Z (List.mem_cons_of_mem X hZ))).mpr hU

private theorem eval_translateMSOLS_iff {Sigma Gamma A : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (phi : MSOSSFormula S A) :
    eval g (defaultValuation g) (translateMSOLS S phi) <->
      evalClosedMSOS phi g d := by
  letI := S.finTheta
  unfold translateMSOLS evalClosedMSOS
  dsimp only
  let base := max (maxAllSS phi) (maxAllSTheta S)
  refine (translateMSOLSWith_eval_iff S d (base + 1) (base + 2) (base + 3)
    (by dsimp [SVar]; omega) (by dsimp [SVar]; omega) (by dsimp [SVar]; omega)
    (by dsimp [SVar]; omega) ?_ phi (defaultValuation g) ?_).symm
  . intro t hm
    have hle1 : base + 3 <= maxAllS (S.instFormula t) :=
      le_maxAllS (S.instFormula t) (base + 3) hm
    have hle2 : maxAllS (S.instFormula t) <= maxAllSTheta S :=
      (le_foldl_max (fun t => maxAllS (S.instFormula t)) FinAlpha.univ 0 t).2 (FinAlpha.mem_univ t)
    have hle3 : maxAllSTheta S <= base := Nat.le_max_right _ _
    omega
  . intro Z hZ
    have hle := Nat.le_trans (maxAllSS_le_base phi Z hZ)
      (Nat.le_max_left (maxAllSS phi) (maxAllSTheta S))
    refine And.intro (by dsimp [SVar]; omega) (And.intro (by dsimp [SVar]; omega) (by dsimp [SVar]; omega))

/-- Observation 5.3: every `MSOL(S, A)`-definable set of string-like graphs is
`MSOL(Sigma, Gamma (+) Ae)`-definable. -/
theorem obs5_3_definable {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A]
    (S : MSOStorageType Sigma Gamma) (phi : MSOSSFormula S A) (hcl : ClosedMSOS phi) :
    exists psi : MSOFormula Sigma (Sum Gamma (Option A)),
      Closed psi /\
      forall (g : FinGraph Sigma (Sum Gamma (Option A))),
        evalClosed psi g <->
          exists d : StringLikeDecomp S A g,
            evalClosedMSOS (behFormula S A) g d /\ evalClosedMSOS phi g d := by
  letI := S.finTheta
  let psi : MSOFormula Sigma (Sum Gamma (Option A)) :=
    conj (stringLikeFormula S A)
      (conj (translateMSOLS S (behFormula S A)) (translateMSOLS S phi))
  have hbeh_cl : ClosedMSOS (behFormula S A) := by
    unfold ClosedMSOS behFormula allNodeMSOS impMSOS
    have hbo : forall xs : List S.Theta,
        (forall z, Membership.mem (FreeFS (bigOrMSOS (S := S) (A := A) xs (fun t => .next t 0 1))) z ->
          z = 0 \/ z = 1) /\
        FreeSS (bigOrMSOS (S := S) (A := A) xs (fun t => .next t 0 1)) = [] := by
      intro xs
      induction xs with
      | nil =>
          constructor
          . intro z hz
            simp only [bigOrMSOS, FreeFS] at hz
            exact nomatch hz
          . rfl
      | cons t rest ih =>
          constructor
          . intro z hz
            simp only [bigOrMSOS, FreeFS, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with (rfl | rfl) | h2
            . exact Or.inl rfl
            . exact Or.inr rfl
            . exact ih.1 z h2
          . simp only [bigOrMSOS, FreeSS, ih.2]; rfl
    have hba : forall xs : List (Option A),
        (forall z, Membership.mem (FreeFS (bigAndMSOS (S := S) (A := A) xs (fun a =>
          .disj (.neg (.edge a 0 1))
            (bigOrMSOS (FinAlpha.univ : List S.Theta) (fun t => .next t 0 1))))) z ->
          z = 0 \/ z = 1) /\
        FreeSS (bigAndMSOS (S := S) (A := A) xs (fun a =>
          .disj (.neg (.edge a 0 1))
            (bigOrMSOS (FinAlpha.univ : List S.Theta) (fun t => .next t 0 1)))) = [] := by
      intro xs
      induction xs with
      | nil =>
          constructor
          . intro z hz
            simp only [bigAndMSOS, FreeFS] at hz
            exact nomatch hz
          . rfl
      | cons a rest ih =>
          constructor
          . intro z hz
            simp only [bigAndMSOS, conjMSOS, FreeFS, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            rcases hz with ((rfl | rfl) | hbo_mem) | hrest
            . exact Or.inl rfl
            . exact Or.inr rfl
            . exact (hbo FinAlpha.univ).1 z hbo_mem
            . exact ih.1 z hrest
          . simp only [bigAndMSOS, conjMSOS, FreeSS, (hbo FinAlpha.univ).2, ih.2]; rfl
    constructor
    . apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      simp only [FreeFS, List.mem_filter] at hz
      rcases (hba FinAlpha.univ).1 z hz.1.1 with rfl | rfl
      . simp at hz
      . simp at hz
    . exact (hba FinAlpha.univ).2
  refine Exists.intro psi (And.intro
    (closed_conj (stringLikeFormula_closed S A)
      (closed_conj (closed_translateMSOLS S hbeh_cl) (closed_translateMSOLS S hcl))) ?_)
  intro g
  dsimp only [psi, evalClosed]
  rw [eval_conj, eval_conj]
  constructor
  . rintro ⟨hsl, hbeh, hphi⟩
    rcases (evalClosed_stringLikeFormula_iff S A g).mp hsl with ⟨d⟩
    refine Exists.intro d (And.intro ?_ ?_)
    . exact (eval_translateMSOLS_iff S d (behFormula S A)).mp hbeh
    . exact (eval_translateMSOLS_iff S d phi).mp hphi
  . rintro ⟨d, hbeh, hphi⟩
    refine And.intro ((evalClosed_stringLikeFormula_iff S A g).mpr (Nonempty.intro d))
      (And.intro ?_ ?_)
    . exact (eval_translateMSOLS_iff S d (behFormula S A)).mpr hbeh
    . exact (eval_translateMSOLS_iff S d phi).mpr hphi

end PNP.Engelfriet20
