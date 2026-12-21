/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.Zantema12DistinctDiamondCore

/-!
# Zantema (2012) Module 2: Orthogonal TRSs, Lemma 2, Theorem 3, and Unary Arithmetic

This module formalizes Section 2 of Hans Zantema, *"Strategy Independent Reduction Lengths
in Rewriting and Binary Arithmetic"* (*WRS 2011 / EPTCS* Vol. 82, pp. 69-76, 2012,
`doi:10.4204/EPTCS.82.5`, `arXiv:1204.5545`), built strictly over
`PNP.Huet80AbstractRewritingCore`, `PNP.SaitoHirokawa24TermsAndSemLabCore`, and
`PNP.Zantema12DistinctDiamondCore` with zero Mathlib imports.

## Contents

1. **Contexts, Two-Hole Contexts (`Ctx2`), and Structural Peak Decomposition:**
   - Variable/symbol occurrence lemmas for `Ctx.fill` and `Term.subst`, linearity
     (`termIsLinear`), unique-hole extraction (`exists_unique_ctx_of_linear_hasVar`),
     two-hole contexts (`Ctx2`), context-fill trichotomy (`ctx_fill_trichotomy`),
     and pattern-context splitting (`pattern_ctx_split`).
2. **Orthogonality, Variable Preservation, Lemma 2, and Theorem 3:**
   - Standard TRS orthogonality (`IsOrthogonal := TRS.IsValid /\ IsLeftLinear /\ IsNonOverlapping`),
     where `IsNonOverlapping` excludes only the trivial root self-overlap `(rl1 = rl2 /\ dp = .hole)`
     so non-root self-overlaps remain excluded.
   - Variable-preserving rules (`IsVarPreservingRule`), enforcing `Rule.IsValid` so extra
     right-hand-side variables are excluded, plus equivalence with `Term.varCount = 1`.
   - **Lemma 2 (Zantema 2012, p. 70):** Every variable-preserving orthogonal TRS satisfies
     `DistinctDiamond (Step R)` and hence uniform reduction lengths on all terms.
   - **Theorem 3 (Zantema 2012, pp. 71-72):** Defined symbols (`IsDefinedSym`), basic terms
     (`IsBasic`), the `Sigma'`-argument invariant (`SigmaPrimeArgsClean`), separation condition
     (`SigmaPrimeSeparated`), preservation Claim (`theorem3_claim`), and strategy-independent
     reduction lengths for all open and ground basic terms (`theorem3_strategy_independent_basic`).
3. **Constructor-TRS Checkers and Pure-`Nat` Termination Algebras:**
   - Sound computable checkers (`checkOrthogonalConstructorTRS`, `checkSigmaPrimeSeparated`)
     for finite constructor systems, plus strictly monotone positive `Nat` algebras
     (`PosStrictNatAlgebra`) proving `Noetherian (Step R)` on all open and ground terms.
4. **Unary Arithmetic, Factorial, Converse Counterexample, and Sharpness Witnesses:**
   - Unary `plus` (Lemma 2), unary `plus + mult` (Theorem 3, exact step count
     `1 + 2*m + n * (m * (m - 1) / 2)`, termination, non-basic witness `mult(0, plus(0, 0))`
     with lengths 1 and 2), unary `fib` (Theorem 3, termination, correctness),
     unary `fact` (`fact(s(0))` basic with lengths 5 and 6, no `Sigma'` separation),
     p. 73 converse counterexample (`f(0) -> 0, f(s(x)) -> s(0), g(x) -> f(f(x))` with all
     basic reductions unique of length `<= 3` yet violating Theorem 3), and hypothesis
     sharpness witnesses (extra RHS variable and non-root self-overlap `f(f(x)) -> g(x)`).
-/

set_option autoImplicit false

namespace PNP.Zantema12OrthogonalTRSCore

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Zantema12DistinctDiamondCore

/-! ## Section 1: Contexts, Two-Hole Contexts, and Peak Decomposition -/

/-- Exact-length context closure: `StepsN (Step R)` is preserved under wrapping in any context `c`. -/
theorem stepsN_step_ctx {F V : Type} {R : TRS F V} (c : Ctx F V) {n : Nat} {s t : Term F V}
    (h : StepsN (Step R) n s t) : StepsN (Step R) n (c.fill s) (c.fill t) := by
  induction h with
  | zero a => exact StepsN.zero (c.fill a)
  | succ hstep _ ih => exact StepsN.succ (Step.ctx c hstep) ih

/-- List of all variables occurring in the side subterms of a one-hole context `c`. -/
def ctxVarList {F V : Type} : Ctx F V -> List V
  | .hole => []
  | .app _ l c r => l.flatMap Term.varList ++ ctxVarList c ++ r.flatMap Term.varList

/-- Predicate stating that variable `x` occurs in the side subterms of context `c`. -/
def ctxHasVar {F V : Type} (x : V) (c : Ctx F V) : Prop :=
  Membership.mem (ctxVarList c) x

/-- A term is linear if no variable occurs more than once in its variable list. -/
def termIsLinear {F V : Type} (t : Term F V) : Prop :=
  t.varList.Nodup

/-- Variable occurrences in `c.fill t` are precisely those in `c` or in `t`. -/
theorem hasVar_fill_iff {F V : Type} (c : Ctx F V) (t : Term F V) (x : V) :
    (c.fill t).hasVar x <-> ctxHasVar x c \/ t.hasVar x := by
  induction c with
  | hole =>
    simp [Ctx.fill, ctxHasVar, ctxVarList]
  | app f l c' r ih =>
    simp only [Ctx.fill, Term.hasVar, Term.varList_app, List.flatMap_append, List.flatMap_cons,
      ctxHasVar, ctxVarList, List.mem_append] at ih |-
    refine Iff.intro ?_ ?_
    . intro h
      cases h with
      | inl hl => exact Or.inl (Or.inl (Or.inl hl))
      | inr hcr =>
        cases hcr with
        | inl hc =>
          cases ih.mp hc with
          | inl hc' => exact Or.inl (Or.inl (Or.inr hc'))
          | inr ht => exact Or.inr ht
        | inr hr => exact Or.inl (Or.inr hr)
    . intro h
      cases h with
      | inl hc =>
        cases hc with
        | inl hlc =>
          cases hlc with
          | inl hl => exact Or.inl hl
          | inr hc' => exact Or.inr (Or.inl (ih.mpr (Or.inl hc')))
        | inr hr => exact Or.inr (Or.inr hr)
      | inr ht => exact Or.inr (Or.inl (ih.mpr (Or.inr ht)))

/-- If `c.fill (.var x)` is linear, then `x` does not occur anywhere in the side subterms of `c`. -/
theorem not_ctxHasVar_of_linear_fill_var {F V : Type} {c : Ctx F V} {x : V}
    (hlin : termIsLinear (c.fill (.var x))) : Not (ctxHasVar x c) := by
  induction c with
  | hole =>
    simp [ctxHasVar, ctxVarList]
  | app f l c' r ih =>
    unfold termIsLinear at hlin
    simp only [Ctx.fill, Term.varList_app, List.flatMap_append, List.flatMap_cons] at hlin
    have hsplit := List.nodup_append.mp hlin
    have hcr := List.nodup_append.mp hsplit.2.1
    have hcx : Membership.mem (c'.fill (.var x)).varList x :=
      (hasVar_fill_iff c' (.var x) x).mpr (Or.inr (by simp [Term.hasVar]))
    intro hmem
    simp only [ctxHasVar, ctxVarList, List.mem_append] at hmem
    cases hmem with
    | inl hlc =>
      cases hlc with
      | inl hl =>
        exact hsplit.2.2 x hl x (List.mem_append_left _ hcx) rfl
      | inr hc' =>
        exact ih hcr.1 hc'
    | inr hr =>
      exact hcr.2.2 x hcx x hr rfl

/-- Context substitution depends only on variables occurring in the context. -/
theorem ctx_subst_congr {F V : Type} {sigma tau : Subst F V} {c : Ctx F V}
    (h : forall x, ctxHasVar x c -> sigma x = tau x) : c.subst sigma = c.subst tau := by
  induction c with
  | hole => rfl
  | app f l c' r ih =>
    simp only [Ctx.subst]
    have hl : l.map (Term.subst sigma) = l.map (Term.subst tau) := by
      refine List.map_congr_left (fun u hu => Term.subst_congr (fun x hx => h x ?_))
      simp only [ctxHasVar, ctxVarList, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Exists.intro u (And.intro hu hx)))
    have hr : r.map (Term.subst sigma) = r.map (Term.subst tau) := by
      refine List.map_congr_left (fun u hu => Term.subst_congr (fun x hx => h x ?_))
      simp only [ctxHasVar, ctxVarList, List.mem_append, List.mem_flatMap]
      exact Or.inr (Exists.intro u (And.intro hu hx))
    have hc' : c'.subst sigma = c'.subst tau := by
      refine ih (fun x hx => h x ?_)
      simp only [ctxHasVar, ctxVarList, List.mem_append]
      exact Or.inl (Or.inr hx)
    rw [hl, hc', hr]

/-- If `t.subst sigma = t.subst tau`, then `sigma` and `tau` agree on every variable in `t`. -/
theorem subst_eq_on_vars {F V : Type} {sigma tau : Subst F V} {t : Term F V}
    (heq : t.subst sigma = t.subst tau) : forall x, t.hasVar x -> sigma x = tau x := by
  induction t using Term.ind with
  | hvar y =>
    intro x hx
    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
    subst hx
    simpa [Term.subst_var] using heq
  | happ f ts ih =>
    intro x hx
    simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
    cases hx with
    | intro u hu =>
      simp only [Term.subst_app] at heq
      have hmap : ts.map (Term.subst sigma) = ts.map (Term.subst tau) := (Term.app.inj heq).2
      have hu_eq : u.subst sigma = u.subst tau := by
        have haux : forall xs : List (Term F V),
            xs.map (Term.subst sigma) = xs.map (Term.subst tau) ->
            Membership.mem xs u -> u.subst sigma = u.subst tau := by
          intro xs hxs hmem
          induction xs with
          | nil => cases hmem
          | cons a as iha =>
            simp only [List.map_cons] at hxs
            cases hmem with
            | head => exact (List.cons.inj hxs).1
            | tail _ hmem' => exact iha (List.cons.inj hxs).2 hmem'
        exact haux ts hmap hu.1
      exact ih u hu.1 hu_eq x hu.2

/-- Extracting the unique hole context for a variable occurring in a linear term. -/
theorem exists_unique_ctx_of_linear_hasVar {F V : Type} {r : Term F V} {x : V}
    (hlin : termIsLinear r) (hx : r.hasVar x) :
    exists E : Ctx F V, r = E.fill (.var x) /\ Not (ctxHasVar x E) := by
  induction r using Term.ind with
  | hvar y =>
    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
    subst hx
    exact Exists.intro Ctx.hole (And.intro rfl (by simp [ctxHasVar, ctxVarList]))
  | happ f ts ih =>
    simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
    cases hx with
    | intro u hu =>
      cases List.append_of_mem hu.1 with
      | intro l hl =>
        cases hl with
        | intro rest hts =>
          have hlin' : (l.flatMap Term.varList ++ (u.varList ++ rest.flatMap Term.varList)).Nodup := by
            unfold termIsLinear at hlin
            rw [hts, Term.varList_app, List.flatMap_append, List.flatMap_cons] at hlin
            exact hlin
          have hsplit := List.nodup_append.mp hlin'
          have hur := List.nodup_append.mp hsplit.2.1
          cases ih u hu.1 hur.1 hu.2 with
          | intro E' hE' =>
            refine Exists.intro (Ctx.app f l E' rest) (And.intro ?_ ?_)
            . rw [hts, Ctx.fill, <- hE'.1]
            . intro hmem
              simp only [ctxHasVar, ctxVarList, List.mem_append] at hmem
              cases hmem with
              | inl hle =>
                cases hle with
                | inl hlx => exact hsplit.2.2 x hlx x (List.mem_append_left _ hu.2) rfl
                | inr he' => exact hE'.2 he'
              | inr hrx => exact hur.2.2 x hu.2 x hrx rfl

/-- Symbol occurrence inside a subterm lifts to any enclosing context. -/
theorem hasFun_of_fill {F V : Type} (c : Ctx F V) {t : Term F V} {f : F}
    (h : t.HasFun f) : (c.fill t).HasFun f := by
  induction c with
  | hole => exact h
  | app g l c' r ih =>
    exact Term.HasFun.arg (by simp) ih

/-- Symbol occurrences in `t.subst sigma` arise either from `t` or from some `sigma x` with `x` in `t`. -/
theorem hasFun_subst_iff {F V : Type} (sigma : Subst F V) (t : Term F V) (f : F) :
    (t.subst sigma).HasFun f <-> t.HasFun f \/ exists x, t.hasVar x /\ (sigma x).HasFun f := by
  induction t using Term.ind with
  | hvar y =>
    refine Iff.intro ?_ ?_
    . intro h
      rw [Term.subst_var] at h
      exact Or.inr (Exists.intro y (And.intro (by simp [Term.hasVar]) h))
    . intro h
      cases h with
      | inl hvar => cases hvar
      | inr hex =>
        cases hex with
        | intro x hx =>
          simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
          have hxy : x = y := hx.1
          subst hxy
          rw [Term.subst_var]
          exact hx.2
  | happ g ts ih =>
    refine Iff.intro ?_ ?_
    . intro h
      simp only [Term.subst_app] at h
      cases h with
      | root => exact Or.inl (Term.HasFun.root ts)
      | arg hmem hsub =>
        rw [List.mem_map] at hmem
        cases hmem with
        | intro u hu =>
          have hsub' : (u.subst sigma).HasFun f := by
            rw [hu.2]
            exact hsub
          cases (ih u hu.1).mp hsub' with
          | inl huf => exact Or.inl (Term.HasFun.arg hu.1 huf)
          | inr hex =>
            cases hex with
            | intro x hx =>
              refine Or.inr (Exists.intro x (And.intro ?_ hx.2))
              simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
              exact Exists.intro u (And.intro hu.1 hx.1)
    . intro h
      simp only [Term.subst_app]
      cases h with
      | inl hfun =>
        cases hfun with
        | root => exact Term.HasFun.root _
        | arg hmem huf =>
          exact Term.HasFun.arg (List.mem_map_of_mem hmem) ((ih _ hmem).mpr (Or.inl huf))
      | inr hex =>
        cases hex with
        | intro x hx =>
          simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
          cases hx.1 with
          | intro u hu =>
            exact Term.HasFun.arg (List.mem_map_of_mem hu.1)
              ((ih u hu.1).mpr (Or.inr (Exists.intro x (And.intro hu.2 hx.2))))

/-- List-splitting helper for comparing two index decompositions `l1 ++ a1 :: r1 = l2 ++ a2 :: r2`. -/
theorem list_append_cons_trichotomy {alpha : Type}
    (l1 r1 l2 r2 : List alpha) (a1 a2 : alpha)
    (heq : l1 ++ a1 :: r1 = l2 ++ a2 :: r2) :
    (l1 = l2 /\ a1 = a2 /\ r1 = r2) \/
    (exists m, l2 = l1 ++ a1 :: m /\ r1 = m ++ a2 :: r2) \/
    (exists m, l1 = l2 ++ a2 :: m /\ r2 = m ++ a1 :: r1) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil =>
      simp only [List.nil_append] at heq
      have hcons := List.cons.inj heq
      exact Or.inl (And.intro rfl (And.intro hcons.1 hcons.2))
    | cons b bs =>
      simp only [List.nil_append, List.cons_append] at heq
      have hcons := List.cons.inj heq
      exact Or.inr (Or.inl (Exists.intro bs (And.intro (by simp [hcons.1]) hcons.2)))
  | cons x xs ih =>
    cases l2 with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      have hcons := List.cons.inj heq
      exact Or.inr (Or.inr (Exists.intro xs (And.intro (by simp [hcons.1]) hcons.2.symm)))
    | cons y ys =>
      simp only [List.cons_append] at heq
      have hcons := List.cons.inj heq
      have hxy : x = y := hcons.1
      subst hxy
      cases ih ys hcons.2 with
      | inl h =>
        exact Or.inl (And.intro (congrArg (List.cons x) h.1) h.2)
      | inr hrest =>
        cases hrest with
        | inl hlt =>
          cases hlt with
          | intro m hm =>
            exact Or.inr (Or.inl (Exists.intro m
              (And.intro (by simp [hm.1]) hm.2)))
        | inr hgt =>
          cases hgt with
          | intro m hm =>
            exact Or.inr (Or.inr (Exists.intro m
              (And.intro (by simp [hm.1]) hm.2)))

/-- Two-hole contexts over signature `F` and variables `V` for parallel redex positions. -/
inductive Ctx2 (F V : Type) : Type where
  -- Shared outer function symbol wrapping a two-hole subcontext.
  | app : F -> List (Term F V) -> Ctx2 F V -> List (Term F V) -> Ctx2 F V
  -- Fork where hole 1 lies strictly to the left of hole 2.
  | forkLeft : F -> List (Term F V) -> Ctx F V -> List (Term F V) ->
      Ctx F V -> List (Term F V) -> Ctx2 F V
  -- Fork where hole 2 lies strictly to the left of hole 1.
  | forkRight : F -> List (Term F V) -> Ctx F V -> List (Term F V) ->
      Ctx F V -> List (Term F V) -> Ctx2 F V

/-- Filling both holes of a two-hole context `C[a, b]`. -/
def Ctx2.fill {F V : Type} : Ctx2 F V -> Term F V -> Term F V -> Term F V
  | .app f l c r, a, b => .app f (l ++ c.fill a b :: r)
  | .forkLeft f l c1 m c2 r, a, b => .app f (l ++ c1.fill a :: m ++ c2.fill b :: r)
  | .forkRight f l c2 m c1 r, a, b => .app f (l ++ c2.fill b :: m ++ c1.fill a :: r)

/-- Fixing the second hole of `C : Ctx2 F V` to `b` yields a one-hole context for hole 1. -/
def Ctx2.fixRight {F V : Type} : Ctx2 F V -> Term F V -> Ctx F V
  | .app f l c r, b => .app f l (c.fixRight b) r
  | .forkLeft f l c1 m c2 r, b => .app f l c1 (m ++ c2.fill b :: r)
  | .forkRight f l c2 m c1 r, b => .app f (l ++ c2.fill b :: m) c1 r

/-- Fixing the first hole of `C : Ctx2 F V` to `a` yields a one-hole context for hole 2. -/
def Ctx2.fixLeft {F V : Type} : Ctx2 F V -> Term F V -> Ctx F V
  | .app f l c r, a => .app f l (c.fixLeft a) r
  | .forkLeft f l c1 m c2 r, a => .app f (l ++ c1.fill a :: m) c2 r
  | .forkRight f l c2 m c1 r, a => .app f l c2 (m ++ c1.fill a :: r)

/-- Filling `C.fixRight b` with `a` equals `C.fill a b`. -/
theorem Ctx2.fill_fixRight {F V : Type} (C : Ctx2 F V) (a b : Term F V) :
    (C.fixRight b).fill a = C.fill a b := by
  induction C with
  | app f l c r ih => simp [Ctx2.fixRight, Ctx2.fill, Ctx.fill, ih]
  | forkLeft f l c1 m c2 r => simp [Ctx2.fixRight, Ctx2.fill, Ctx.fill]
  | forkRight f l c2 m c1 r => simp [Ctx2.fixRight, Ctx2.fill, Ctx.fill, List.append_assoc]

/-- Filling `C.fixLeft a` with `b` equals `C.fill a b`. -/
theorem Ctx2.fill_fixLeft {F V : Type} (C : Ctx2 F V) (a b : Term F V) :
    (C.fixLeft a).fill b = C.fill a b := by
  induction C with
  | app f l c r ih => simp [Ctx2.fixLeft, Ctx2.fill, Ctx.fill, ih]
  | forkLeft f l c1 m c2 r => simp [Ctx2.fixLeft, Ctx2.fill, Ctx.fill, List.append_assoc]
  | forkRight f l c2 m c1 r => simp [Ctx2.fixLeft, Ctx2.fill, Ctx.fill]

/-- **Context-Fill Trichotomy:**
Any two decompositions `c1.fill u1 = c2.fill u2` of the same term are either nested
(`c1` above `c2`), strictly reverse-nested (`c2` strictly above `c1`), or parallel
(captured by a two-hole context `C : Ctx2 F V`). -/
theorem ctx_fill_trichotomy {F V : Type} (c1 c2 : Ctx F V) (u1 u2 : Term F V)
    (h : c1.fill u1 = c2.fill u2) :
    (exists d : Ctx F V, c2 = c1.comp d /\ u1 = d.fill u2) \/
    (exists d : Ctx F V, Ne d .hole /\ c1 = c2.comp d /\ u2 = d.fill u1) \/
    (exists C : Ctx2 F V, C.fixRight u2 = c1 /\ C.fixLeft u1 = c2) := by
  induction c1 generalizing c2 with
  | hole =>
    exact Or.inl (Exists.intro c2 (And.intro rfl h))
  | app f l1 c1' r1 ih =>
    cases c2 with
    | hole =>
      refine Or.inr (Or.inl (Exists.intro (Ctx.app f l1 c1' r1) (And.intro ?_ (And.intro rfl h.symm))))
      intro hcontra
      cases hcontra
    | app g l2 c2' r2 =>
      simp only [Ctx.fill] at h
      have hinj := Term.app.inj h
      have hfg : f = g := hinj.1
      subst hfg
      cases list_append_cons_trichotomy l1 r1 l2 r2 (c1'.fill u1) (c2'.fill u2) hinj.2 with
      | inl hsame =>
        have hl : l1 = l2 := hsame.1
        have hr : r1 = r2 := hsame.2.2
        subst hl
        subst hr
        cases ih c2' hsame.2.1 with
        | inl h1 =>
          cases h1 with
          | intro d hd =>
            exact Or.inl (Exists.intro d (And.intro (by simp [Ctx.comp, hd.1]) hd.2))
        | inr hrest =>
          cases hrest with
          | inl h2 =>
            cases h2 with
            | intro d hd =>
              exact Or.inr (Or.inl (Exists.intro d
                (And.intro hd.1 (And.intro (by simp [Ctx.comp, hd.2.1]) hd.2.2))))
          | inr h3 =>
            cases h3 with
            | intro C hC =>
              exact Or.inr (Or.inr (Exists.intro (Ctx2.app f l1 C r1)
                (And.intro (by simp [Ctx2.fixRight, hC.1]) (by simp [Ctx2.fixLeft, hC.2]))))
      | inr hdiff =>
        cases hdiff with
        | inl hleft =>
          cases hleft with
          | intro m hm =>
            refine Or.inr (Or.inr (Exists.intro (Ctx2.forkLeft f l1 c1' m c2' r2) ?_))
            exact And.intro (by simp [Ctx2.fixRight, hm.2]) (by simp [Ctx2.fixLeft, hm.1])
        | inr hright =>
          cases hright with
          | intro m hm =>
            refine Or.inr (Or.inr (Exists.intro (Ctx2.forkRight f l2 c2' m c1' r1) ?_))
            exact And.intro (by simp [Ctx2.fixRight, hm.1]) (by simp [Ctx2.fixLeft, hm.2])

/-- Pulling back a list split through `List.map`. -/
theorem list_map_split {alpha beta : Type} (g : alpha -> beta) (ps : List alpha)
    (l r : List beta) (b : beta) (h : ps.map g = l ++ b :: r) :
    exists (pl pr : List alpha) (a : alpha),
      ps = pl ++ a :: pr /\ pl.map g = l /\ g a = b /\ pr.map g = r := by
  induction l generalizing ps with
  | nil =>
    cases ps with
    | nil => cases h
    | cons a pr =>
      simp only [List.map_cons, List.nil_append] at h
      have hc := List.cons.inj h
      exact Exists.intro [] (Exists.intro pr (Exists.intro a
        (And.intro rfl (And.intro rfl (And.intro hc.1 hc.2)))))
  | cons x xs ih =>
    cases ps with
    | nil => cases h
    | cons a ps' =>
      simp only [List.map_cons, List.cons_append] at h
      have hc := List.cons.inj h
      cases ih ps' hc.2 with
      | intro pl hpl =>
        cases hpl with
        | intro pr hpr =>
          cases hpr with
          | intro u hu =>
            exact Exists.intro (a :: pl) (Exists.intro pr (Exists.intro u
              (And.intro (by simp [hu.1]) (And.intro (by simp [hc.1, hu.2.1]) hu.2.2))))

/-- **Pattern-Context Splitting:**
When a pattern instance `p.subst sigma` equals `d.fill v`, either `d` points to a
non-variable subterm of `p` (overlap position), or `d` passes through a variable
occurrence `x` of `p` into `sigma x`. -/
theorem pattern_ctx_split {F V : Type} (p : Term F V) (sigma : Subst F V)
    (d : Ctx F V) (v : Term F V) (h : p.subst sigma = d.fill v) :
    (exists (dp : Ctx F V) (psub : Term F V),
      psub.isVar = false /\ p = dp.fill psub /\ d = dp.subst sigma /\ v = psub.subst sigma) \/
    (exists (x : V) (dp dvar : Ctx F V),
      p = dp.fill (.var x) /\ d = (dp.subst sigma).comp dvar /\ sigma x = dvar.fill v) := by
  induction d generalizing p with
  | hole =>
    cases p with
    | var x =>
      rw [Term.subst_var] at h
      exact Or.inr (Exists.intro x (Exists.intro .hole (Exists.intro .hole
        (And.intro rfl (And.intro rfl h)))))
    | app f ps =>
      exact Or.inl (Exists.intro .hole (Exists.intro (.app f ps)
        (And.intro rfl (And.intro rfl (And.intro rfl h.symm)))))
  | app g l d' r ih =>
    cases p with
    | var x =>
      rw [Term.subst_var] at h
      exact Or.inr (Exists.intro x (Exists.intro .hole (Exists.intro (.app g l d' r)
        (And.intro rfl (And.intro rfl h)))))
    | app f ps =>
      simp only [Term.subst_app, Ctx.fill] at h
      have hinj := Term.app.inj h
      have hfg : f = g := hinj.1
      subst hfg
      cases list_map_split (Term.subst sigma) ps l r (d'.fill v) hinj.2 with
      | intro pl hpl =>
        cases hpl with
        | intro pr hpr =>
          cases hpr with
          | intro pi hpi =>
            cases ih pi hpi.2.2.1 with
            | inl hov =>
              cases hov with
              | intro dp' hdp' =>
                cases hdp' with
                | intro psub hpsub =>
                  refine Or.inl (Exists.intro (.app f pl dp' pr) (Exists.intro psub ?_))
                  refine And.intro hpsub.1 (And.intro ?_ (And.intro ?_ hpsub.2.2.2))
                  . rw [hpi.1, Ctx.fill, <- hpsub.2.1]
                  . simp [Ctx.subst, hpi.2.1, hpi.2.2.2, hpsub.2.2.1]
            | inr hvar =>
              cases hvar with
              | intro x hx =>
                cases hx with
                | intro dp' hdp' =>
                  cases hdp' with
                  | intro dvar hdvar =>
                    refine Or.inr (Exists.intro x
                      (Exists.intro (.app f pl dp' pr) (Exists.intro dvar ?_)))
                    refine And.intro ?_ (And.intro ?_ hdvar.2.2)
                    . rw [hpi.1, Ctx.fill, <- hdvar.1]
                    . simp [Ctx.subst, Ctx.comp, hpi.2.1, hpi.2.2.2, hdvar.2.1]

/-! ## Section 2: Orthogonality, Lemma 2, and Theorem 3 -/

/-- A TRS is left-linear if every rule's left-hand side is linear. -/
def IsLeftLinear {F V : Type} (R : TRS F V) : Prop :=
  forall rl, R rl -> termIsLinear rl.lhs

/-- A rewrite rule `lhs -> rhs` is variable-preserving (Zantema 2012, p. 70, with standard
TRS well-formedness `Rule.IsValid`): `lhs` is non-variable, `rhs` is linear, and `lhs` and
`rhs` have the exact same occurring variables (so every variable in `lhs` occurs exactly
once in `rhs` and no extra variable appears in `rhs`). -/
def IsVarPreservingRule {F V : Type} (rl : Rule F V) : Prop :=
  rl.IsValid /\ termIsLinear rl.rhs /\ forall x, rl.lhs.hasVar x <-> rl.rhs.hasVar x

/-- Counting characterization of `List.Nodup`: a list is `Nodup` iff every member has count 1. -/
theorem nodup_iff_count_eq_one {alpha : Type} [DecidableEq alpha] (xs : List alpha) :
    xs.Nodup <-> forall a, Membership.mem xs a -> xs.count a = 1 := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons]
    refine Iff.intro ?_ ?_
    . intro h a ha
      cases ha with
      | inl hax =>
        subst hax
        rw [List.count_cons_self, List.count_eq_zero.mpr h.1]
      | inr hmem =>
        have hne : Ne x a := by
          intro hxa
          subst hxa
          exact h.1 hmem
        rw [List.count_cons_of_ne hne]
        exact (ih.mp h.2) a hmem
    . intro h
      refine And.intro ?_ ?_
      . intro hxmem
        have hc := h x (Or.inl rfl)
        rw [List.count_cons_self] at hc
        have hpos : 0 < xs.count x := List.count_pos_iff.mpr hxmem
        omega
      . refine ih.mpr (fun a ha => ?_)
        have hne : Ne x a := by
          intro hxa
          subst hxa
          have hc := h x (Or.inl rfl)
          rw [List.count_cons_self] at hc
          have hpos : 0 < xs.count x := List.count_pos_iff.mpr ha
          omega
        have hc := h a (Or.inr ha)
        rw [List.count_cons_of_ne hne] at hc
        exact hc

/-- Equivalence between `IsVarPreservingRule` and the multiplicity formulation
(`rl.IsValid /\ forall x, rl.lhs.hasVar x -> rl.rhs.varCount x = 1`) for `[DecidableEq V]`. -/
theorem isVarPreservingRule_iff_varCount {F V : Type} [DecidableEq V] (rl : Rule F V) :
    IsVarPreservingRule rl <->
      rl.IsValid /\ forall x, rl.lhs.hasVar x -> rl.rhs.varCount x = 1 := by
  refine Iff.intro ?_ ?_
  . intro h
    refine And.intro h.1 (fun x hx => ?_)
    exact (nodup_iff_count_eq_one rl.rhs.varList).mp h.2.1 x ((h.2.2 x).mp hx)
  . intro h
    refine And.intro h.1 (And.intro ?_ ?_)
    . refine (nodup_iff_count_eq_one rl.rhs.varList).mpr (fun x hx => ?_)
      exact h.2 x (h.1.2 x hx)
    . intro x
      refine Iff.intro ?_ (h.1.2 x)
      intro hx
      have hc : rl.rhs.varList.count x = 1 := h.2 x hx
      exact List.count_pos_iff.mp (by omega)

/-- A TRS is variable-preserving if every rule in `R` is variable-preserving. -/
def IsVarPreserving {F V : Type} (R : TRS F V) : Prop :=
  forall rl, R rl -> IsVarPreservingRule rl

/-- Non-overlapping condition for a TRS `R`: if a non-variable subterm `psub` of `rl1.lhs`
at context `dp` shares a common instance with `rl2.lhs`, then necessarily `rl1 = rl2` and
`dp = .hole`. Non-root self-overlaps (`dp != .hole`) are strictly forbidden. -/
def IsNonOverlapping {F V : Type} (R : TRS F V) : Prop :=
  forall (rl1 rl2 : Rule F V) (dp : Ctx F V) (psub : Term F V) (sigma tau : Subst F V),
    R rl1 -> R rl2 -> psub.isVar = false -> rl1.lhs = dp.fill psub ->
    psub.subst sigma = rl2.lhs.subst tau -> rl1 = rl2 /\ dp = .hole

/-- An orthogonal TRS is valid (`Rule.IsValid`), left-linear, and non-overlapping. -/
def IsOrthogonal {F V : Type} (R : TRS F V) : Prop :=
  R.IsValid /\ IsLeftLinear R /\ IsNonOverlapping R

/-- Case 1 of Lemma 2 and Theorem 3: any parallel redex peak closes in one step on each side. -/
theorem parallel_step_close {F V : Type} {R : TRS F V}
    {rl1 rl2 : Rule F V} {sigma tau : Subst F V} {C : Ctx2 F V}
    (hrl1 : R rl1) (hrl2 : R rl2) :
    let u := (C.fixRight (rl2.lhs.subst tau)).fill (rl1.rhs.subst sigma)
    let v := (C.fixLeft (rl1.lhs.subst sigma)).fill (rl2.rhs.subst tau)
    exists w, Step R u w /\ Step R v w := by
  intro u v
  refine Exists.intro (C.fill (rl1.rhs.subst sigma) (rl2.rhs.subst tau)) (And.intro ?_ ?_)
  . refine Exists.intro rl2 (Exists.intro (C.fixLeft (rl1.rhs.subst sigma)) (Exists.intro tau ?_))
    exact And.intro hrl2 (And.intro
      (by simp only [u, Ctx2.fill_fixRight, Ctx2.fill_fixLeft])
      (by simp only [Ctx2.fill_fixLeft]))
  . refine Exists.intro rl1 (Exists.intro (C.fixRight (rl2.rhs.subst tau)) (Exists.intro sigma ?_))
    exact And.intro hrl1 (And.intro
      (by simp only [v, Ctx2.fill_fixLeft, Ctx2.fill_fixRight])
      (by simp only [Ctx2.fill_fixRight]))

/-- Case 2 of Lemma 2 and Theorem 3 (Unified Nested-Peak Closure):
In an orthogonal TRS `R`, whenever an outer redex `(rl1, c1, sigma)` lies above an inner
redex `(rl2, c1.comp d, tau)` producing distinct reducts `u != v`, and the outer rule `rl1`
is variable-preserving, there exists `w` with `Step R u w` and `Step R v w`. -/
theorem nested_step_close_of_outer_varPreserving {F V : Type} {R : TRS F V}
    (horth : IsOrthogonal R)
    {rl1 rl2 : Rule F V} {c1 d : Ctx F V} {sigma tau : Subst F V}
    (hrl1 : R rl1) (hrl2 : R rl2) (hvp1 : IsVarPreservingRule rl1)
    (hmatch : rl1.lhs.subst sigma = d.fill (rl2.lhs.subst tau))
    (hne : Ne (c1.fill (rl1.rhs.subst sigma)) ((c1.comp d).fill (rl2.rhs.subst tau))) :
    exists w, Step R (c1.fill (rl1.rhs.subst sigma)) w /\
      Step R ((c1.comp d).fill (rl2.rhs.subst tau)) w := by
  cases pattern_ctx_split rl1.lhs sigma d (rl2.lhs.subst tau) hmatch with
  | inl hov =>
    cases hov with
    | intro dp hdp =>
      cases hdp with
      | intro psub hpsub =>
        have hnov := horth.2.2 rl1 rl2 dp psub sigma tau hrl1 hrl2 hpsub.1 hpsub.2.1 hpsub.2.2.2.symm
        have hrl_eq : rl1 = rl2 := hnov.1
        have hdp_eq : dp = .hole := hnov.2
        subst hrl_eq
        subst hdp_eq
        have hpsub_eq : psub = rl1.lhs := hpsub.2.1.symm
        subst hpsub_eq
        have hd_eq : d = .hole := hpsub.2.2.1
        subst hd_eq
        have hlhs_eq : rl1.lhs.subst sigma = rl1.lhs.subst tau := hpsub.2.2.2.symm
        have hrhs_eq : rl1.rhs.subst sigma = rl1.rhs.subst tau :=
          Term.subst_congr (fun x hx => subst_eq_on_vars hlhs_eq x ((horth.1 rl1 hrl1).2 x hx))
        have huv : c1.fill (rl1.rhs.subst sigma) = (c1.comp .hole).fill (rl1.rhs.subst tau) := by
          rw [Ctx.fill_comp, Ctx.fill, hrhs_eq]
        exact False.elim (hne huv)
  | inr hvar =>
    cases hvar with
    | intro x hx =>
      cases hx with
      | intro dp hdp =>
        cases hdp with
        | intro dvar hdvar =>
          let sigma' : Subst F V :=
            fun y => @ite _ (y = x) (Classical.propDecidable (y = x))
              (dvar.fill (rl2.rhs.subst tau)) (sigma y)
          have hsig'_x : sigma' x = dvar.fill (rl2.rhs.subst tau) := by
            simp [sigma']
          have hsig'_ne : forall y, Ne y x -> sigma' y = sigma y := by
            intro y hne_yx
            simp [sigma', hne_yx]
          have hlin1 : termIsLinear (dp.fill (.var x)) := by
            rw [<- hdvar.1]
            exact horth.2.1 rl1 hrl1
          have hnot_dp : Not (ctxHasVar x dp) := not_ctxHasVar_of_linear_fill_var hlin1
          have hdp_subst : dp.subst sigma = dp.subst sigma' := by
            refine ctx_subst_congr (fun y hy => (hsig'_ne y ?_).symm)
            intro hyx
            subst hyx
            exact hnot_dp hy
          have hlhs_hasx : rl1.lhs.hasVar x := by
            rw [hdvar.1]
            exact (hasVar_fill_iff dp (.var x) x).mpr (Or.inr (by simp [Term.hasVar]))
          have hrhs_hasx : rl1.rhs.hasVar x := (hvp1.2.2 x).mp hlhs_hasx
          cases exists_unique_ctx_of_linear_hasVar hvp1.2.1 hrhs_hasx with
          | intro E hE =>
            have hE_subst : E.subst sigma = E.subst sigma' := by
              refine ctx_subst_congr (fun y hy => (hsig'_ne y ?_).symm)
              intro hyx
              subst hyx
              exact hE.2 hy
            have hstep_x : Step R (sigma x) (sigma' x) :=
              Exists.intro rl2 (Exists.intro dvar (Exists.intro tau
                (And.intro hrl2 (And.intro hdvar.2.2 hsig'_x))))
            refine Exists.intro (c1.fill (rl1.rhs.subst sigma')) (And.intro ?_ ?_)
            . have hu_eq : c1.fill (rl1.rhs.subst sigma) =
                  (c1.comp (E.subst sigma)).fill (sigma x) := by
                rw [Ctx.fill_comp, hE.1, Ctx.subst_fill, Term.subst_var]
              have hw_eq : c1.fill (rl1.rhs.subst sigma') =
                  (c1.comp (E.subst sigma)).fill (sigma' x) := by
                rw [Ctx.fill_comp, hE.1, Ctx.subst_fill, Term.subst_var, hE_subst]
              rw [hu_eq, hw_eq]
              exact Step.ctx (c1.comp (E.subst sigma)) hstep_x
            . have hv_eq : (c1.comp d).fill (rl2.rhs.subst tau) = c1.fill (rl1.lhs.subst sigma') := by
                rw [Ctx.fill_comp, hdvar.2.1, Ctx.fill_comp, <- hsig'_x, hdp_subst,
                  hdvar.1, Ctx.subst_fill, Term.subst_var]
              rw [hv_eq]
              exact Exists.intro rl1 (Exists.intro c1 (Exists.intro sigma'
                (And.intro hrl1 (And.intro rfl rfl))))

/-- **Lemma 2 (Zantema 2012, Section 2, p. 70):**
For any variable-preserving orthogonal TRS `R`, the one-step rewrite relation `Step R`
satisfies `DistinctDiamond` on the set of all terms. -/
theorem lemma2_variable_preserving_diamond {F V : Type} {R : TRS F V}
    (horth : IsOrthogonal R) (hvp : IsVarPreserving R) :
    DistinctDiamond (Step R) := by
  intro t u v htu htv hne
  cases htu with
  | intro rl1 h1 =>
    cases h1 with
    | intro c1 h1 =>
      cases h1 with
      | intro sigma h1 =>
        cases htv with
        | intro rl2 h2 =>
          cases h2 with
          | intro c2 h2 =>
            cases h2 with
            | intro tau h2 =>
              have hfill : c1.fill (rl1.lhs.subst sigma) = c2.fill (rl2.lhs.subst tau) :=
                h1.2.1.symm.trans h2.2.1
              rw [h1.2.2, h2.2.2] at hne |-
              cases ctx_fill_trichotomy c1 c2 (rl1.lhs.subst sigma) (rl2.lhs.subst tau) hfill with
              | inl hnest1 =>
                cases hnest1 with
                | intro d hd =>
                  rw [hd.1] at hne |-
                  exact nested_step_close_of_outer_varPreserving horth h1.1 h2.1
                    (hvp rl1 h1.1) hd.2 hne
              | inr hrest =>
                cases hrest with
                | inl hnest2 =>
                  cases hnest2 with
                  | intro d hd =>
                    rw [hd.2.1] at hne |-
                    cases nested_step_close_of_outer_varPreserving horth h2.1 h1.1
                      (hvp rl2 h2.1) hd.2.2 hne.symm with
                    | intro w hw => exact Exists.intro w (And.intro hw.2 hw.1)
                | inr hpar =>
                  cases hpar with
                  | intro C hC =>
                    rw [<- hC.1, <- hC.2]
                    exact parallel_step_close h1.1 h2.1

/-- Direct corollary of Lemmas 1 and 2: in any variable-preserving orthogonal TRS,
every term has strategy-independent reduction length, unique normal forms, and confluence. -/
theorem lemma2_uniform_reduction_length {F V : Type} {R : TRS F V}
    (horth : IsOrthogonal R) (hvp : IsVarPreserving R) :
    UniformReductionLengthAll (Step R) /\ Confluent (Step R) /\ UNR (Step R) := by
  have hd := lemma2_variable_preserving_diamond horth hvp
  exact And.intro (lemma1_uniform_reduction_length hd)
    (And.intro (distinctDiamond_implies_confluent hd) (distinctDiamond_implies_unr hd))

/-- A function symbol `f` is a defined symbol of `R` if it occurs as the root of the
left-hand side of some rule in `R`. -/
def IsDefinedSym {F V : Type} (R : TRS F V) (f : F) : Prop :=
  exists rl : Rule F V, R rl /\ rl.lhs.root? = some f

/-- A term contains no defined symbols of `R`. -/
def termNoDefinedSym {F V : Type} (R : TRS F V) (t : Term F V) : Prop :=
  forall f, t.HasFun f -> Not (IsDefinedSym R f)

/-- A term is basic for `R` (Zantema 2012, p. 71) if its root is a defined symbol and no
defined symbol occurs anywhere inside its arguments. Both open and ground terms are allowed. -/
def IsBasic {F V : Type} (R : TRS F V) : Term F V -> Prop
  | .var _ => False
  | .app f ts => IsDefinedSym R f /\ forall a, Membership.mem ts a -> termNoDefinedSym R a

/-- Every term containing no defined symbols of a valid TRS is a normal form. -/
theorem isNormalForm_of_noDefinedSym {F V : Type} {R : TRS F V}
    (hval : R.IsValid) {t : Term F V} (hno : termNoDefinedSym R t) :
    IsNormalForm (Step R) t := by
  intro u hstep
  cases hstep with
  | intro rl h1 =>
    cases h1 with
    | intro c h1 =>
      cases h1 with
      | intro sigma h1 =>
        cases hlhs : rl.lhs with
        | var x =>
          have hv := (hval rl h1.1).1
          rw [hlhs] at hv
          cases hv
        | app f args =>
          have hdef : IsDefinedSym R f := Exists.intro rl (And.intro h1.1 (by simp [hlhs, Term.root?]))
          have hfun_lhs : (rl.lhs.subst sigma).HasFun f := by
            rw [hlhs, Term.subst_app]
            exact Term.HasFun.root _
          have hfun_t : t.HasFun f := by
            rw [h1.2.1]
            exact hasFun_of_fill c hfun_lhs
          exact hno f hfun_t hdef

/-- Structural invariant of Theorem 3's Claim: for every occurrence of a symbol `f` in `S'`
inside `u`, none of the arguments of `f` contain any defined symbol of `R`. -/
def SigmaPrimeArgsClean {F V : Type} (R : TRS F V) (S' : F -> Prop) : Term F V -> Prop
  | .var _ => True
  | .app f args =>
      (S' f -> forall a, Membership.mem args a -> termNoDefinedSym R a) /\
      (forall a, Membership.mem args a -> SigmaPrimeArgsClean R S' a)

/-- Any subterm of a term with `termNoDefinedSym R` also has `termNoDefinedSym R`. -/
theorem noDefinedSym_of_fill {F V : Type} {R : TRS F V} (c : Ctx F V) {t : Term F V}
    (h : termNoDefinedSym R (c.fill t)) : termNoDefinedSym R t :=
  fun f hf => h f (hasFun_of_fill c hf)

/-- Every term with no defined symbols satisfies `SigmaPrimeArgsClean R S'` for any `S'`. -/
theorem sigmaPrimeArgsClean_of_noDefinedSym {F V : Type} {R : TRS F V} {S' : F -> Prop}
    {t : Term F V} (hno : termNoDefinedSym R t) : SigmaPrimeArgsClean R S' t := by
  induction t using Term.ind with
  | hvar x => simp [SigmaPrimeArgsClean]
  | happ f args ih =>
    simp only [SigmaPrimeArgsClean]
    refine And.intro ?_ ?_
    . intro _ a ha g hg
      exact hno g (Term.HasFun.arg ha hg)
    . intro a ha
      exact ih a ha (fun g hg => hno g (Term.HasFun.arg ha hg))

/-- Every basic term satisfies `SigmaPrimeArgsClean R S'` for every `S'`. -/
theorem isBasic_implies_sigmaPrimeArgsClean {F V : Type} {R : TRS F V} {S' : F -> Prop}
    {t : Term F V} (hbas : IsBasic R t) : SigmaPrimeArgsClean R S' t := by
  cases t with
  | var _ => cases hbas
  | app f args =>
    simp only [SigmaPrimeArgsClean]
    exact And.intro (fun _ a ha => hbas.2 a ha)
      (fun a ha => sigmaPrimeArgsClean_of_noDefinedSym (hbas.2 a ha))

/-- Subterm projection for `SigmaPrimeArgsClean`: if `c.fill t` is clean, then `t` is clean. -/
theorem sigmaPrimeArgsClean_of_fill {F V : Type} {R : TRS F V} {S' : F -> Prop}
    (c : Ctx F V) {t : Term F V} (h : SigmaPrimeArgsClean R S' (c.fill t)) :
    SigmaPrimeArgsClean R S' t := by
  induction c with
  | hole => exact h
  | app f l c' r ih =>
    simp only [Ctx.fill, SigmaPrimeArgsClean] at h
    exact ih (h.2 (c'.fill t) (by simp))

/-- Context-based characterization of `SigmaPrimeArgsClean`: equivalent to the statement
that every subterm `f(args)` with `S' f` has arguments free of defined symbols. -/
theorem sigmaPrimeArgsClean_iff_ctx {F V : Type} {R : TRS F V} {S' : F -> Prop} {u : Term F V} :
    SigmaPrimeArgsClean R S' u <->
      forall (c : Ctx F V) (f : F) (args : List (Term F V)),
        u = c.fill (.app f args) -> S' f -> forall a, Membership.mem args a -> termNoDefinedSym R a := by
  refine Iff.intro ?_ ?_
  . intro h c f args heq hsf a ha
    rw [heq] at h
    have hsub := sigmaPrimeArgsClean_of_fill c h
    simp only [SigmaPrimeArgsClean] at hsub
    exact hsub.1 hsf a ha
  . intro h
    induction u using Term.ind with
    | hvar _ => simp [SigmaPrimeArgsClean]
    | happ f args ih =>
      simp only [SigmaPrimeArgsClean]
      refine And.intro (fun hsf a ha => h Ctx.hole f args rfl hsf a ha) ?_
      intro a ha
      cases List.append_of_mem ha with
      | intro l hl =>
        cases hl with
        | intro r hargs =>
          refine ih a ha (fun c g gs heq => ?_)
          exact h (Ctx.app f l c r) g gs (by rw [hargs, Ctx.fill, heq])

/-- Substitution preserves `termNoDefinedSym R` when every occurring variable maps to a
term with `termNoDefinedSym R`. -/
theorem noDefinedSym_subst {F V : Type} {R : TRS F V} {sigma : Subst F V} {t : Term F V}
    (ht : termNoDefinedSym R t) (hsig : forall x, t.hasVar x -> termNoDefinedSym R (sigma x)) :
    termNoDefinedSym R (t.subst sigma) := by
  intro f hf
  cases (hasFun_subst_iff sigma t f).mp hf with
  | inl htf => exact ht f htf
  | inr hex =>
    cases hex with
    | intro x hx => exact hsig x hx.1 f hx.2

/-- If `t` contains no `S'`-symbols, then substituting clean terms yields a clean term. -/
theorem sigmaPrimeArgsClean_subst_noSPrime {F V : Type} {R : TRS F V} {S' : F -> Prop}
    {sigma : Subst F V} {t : Term F V}
    (hnoS : forall f, S' f -> Not (t.HasFun f))
    (hsig : forall x, t.hasVar x -> SigmaPrimeArgsClean R S' (sigma x)) :
    SigmaPrimeArgsClean R S' (t.subst sigma) := by
  induction t using Term.ind with
  | hvar x =>
    rw [Term.subst_var]
    exact hsig x (by simp [Term.hasVar])
  | happ f args ih =>
    simp only [Term.subst_app, SigmaPrimeArgsClean]
    refine And.intro ?_ ?_
    . intro hsf
      exact False.elim (hnoS f hsf (Term.HasFun.root args))
    . intro a ha
      rw [List.mem_map] at ha
      cases ha with
      | intro u hu =>
        rw [<- hu.2]
        refine ih u hu.1 (fun g hsg huf => hnoS g hsg (Term.HasFun.arg hu.1 huf)) ?_
        intro x hx
        refine hsig x ?_
        simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
        exact Exists.intro u (And.intro hu.1 hx)

/-- If `SigmaPrimeArgsClean R S' t` holds and every variable in `t` maps to a term with
`termNoDefinedSym R`, then `t.subst sigma` satisfies `SigmaPrimeArgsClean R S'`. -/
theorem sigmaPrimeArgsClean_subst_of_noDefinedSym {F V : Type} {R : TRS F V} {S' : F -> Prop}
    {sigma : Subst F V} {t : Term F V}
    (ht : SigmaPrimeArgsClean R S' t)
    (hsig : forall x, t.hasVar x -> termNoDefinedSym R (sigma x)) :
    SigmaPrimeArgsClean R S' (t.subst sigma) := by
  induction t using Term.ind with
  | hvar x =>
    rw [Term.subst_var]
    exact sigmaPrimeArgsClean_of_noDefinedSym (hsig x (by simp [Term.hasVar]))
  | happ f args ih =>
    simp only [SigmaPrimeArgsClean] at ht
    simp only [Term.subst_app, SigmaPrimeArgsClean]
    refine And.intro ?_ ?_
    . intro hsf a ha
      rw [List.mem_map] at ha
      cases ha with
      | intro u hu =>
        rw [<- hu.2]
        refine noDefinedSym_subst (ht.1 hsf u hu.1) (fun x hx => hsig x ?_)
        simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
        exact Exists.intro u (And.intro hu.1 hx)
    . intro a ha
      rw [List.mem_map] at ha
      cases ha with
      | intro u hu =>
        rw [<- hu.2]
        refine ih u hu.1 (ht.2 u hu.1) (fun x hx => hsig x ?_)
        simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
        exact Exists.intro u (And.intro hu.1 hx)

/-- If `c.fill old` is clean and `old` contains a defined symbol, then replacing `old` with
any clean term `new` preserves `SigmaPrimeArgsClean R S' (c.fill new)`, because no symbol
from `S'` can appear along the path from the root of `c` to its hole. -/
theorem sigmaPrimeArgsClean_replace_of_hasDefinedSym {F V : Type} {R : TRS F V} {S' : F -> Prop}
    (c : Ctx F V) {old new : Term F V} {fd : F}
    (hdef : IsDefinedSym R fd) (hfun : old.HasFun fd)
    (hold : SigmaPrimeArgsClean R S' (c.fill old))
    (hnew : SigmaPrimeArgsClean R S' new) :
    SigmaPrimeArgsClean R S' (c.fill new) := by
  induction c with
  | hole => exact hnew
  | app f l c' r ih =>
    simp only [Ctx.fill, SigmaPrimeArgsClean] at hold |-
    refine And.intro ?_ ?_
    . intro hsf
      have hno : termNoDefinedSym R (c'.fill old) := hold.1 hsf (c'.fill old) (by simp)
      exact False.elim (hno fd (hasFun_of_fill c' hfun) hdef)
    . intro a ha
      rw [List.mem_append, List.mem_cons] at ha
      cases ha with
      | inl hl => exact hold.2 a (by simp [hl])
      | inr hcr =>
        cases hcr with
        | inl hEq =>
          subst hEq
          exact ih (hold.2 (c'.fill old) (by simp))
        | inr hr => exact hold.2 a (by simp [hr])

/-- **Theorem 3 Separation Hypothesis (`SigmaPrimeSeparated`, Zantema 2012, p. 71):**
Every rule `rl` of `R` either:
- (Type 1) is variable-preserving and neither `rl.lhs` nor `rl.rhs` contains any symbol in `S'`; or
- (Type 2) has root symbol of `rl.lhs` in `S'` and satisfies `SigmaPrimeArgsClean R S' rl.rhs`. -/
def SigmaPrimeSeparated {F V : Type} (R : TRS F V) (S' : F -> Prop) : Prop :=
  forall rl, R rl ->
    (IsVarPreservingRule rl /\
      forall f, S' f -> Not (rl.lhs.HasFun f) /\ Not (rl.rhs.HasFun f)) \/
    ((exists f, rl.lhs.root? = some f /\ S' f) /\ SigmaPrimeArgsClean R S' rl.rhs)

/-- `SigmaPrimeArgsClean R S'` is closed under `Step R` whenever `R` is valid and
satisfies `SigmaPrimeSeparated R S'`. -/
theorem closedUnder_sigmaPrimeArgsClean {F V : Type} {R : TRS F V} {S' : F -> Prop}
    (hval : R.IsValid) (hsep : SigmaPrimeSeparated R S') :
    ClosedUnder (Step R) (SigmaPrimeArgsClean R S') := by
  intro u' u hu' hstep
  cases hstep with
  | intro rl h1 =>
    cases h1 with
    | intro c h1 =>
      cases h1 with
      | intro sigma h1 =>
        rw [h1.2.1] at hu'
        rw [h1.2.2]
        cases hlhs : rl.lhs with
        | var _ =>
          have hv := (hval rl h1.1).1
          rw [hlhs] at hv
          cases hv
        | app f_rl args_rl =>
          have hdef_f : IsDefinedSym R f_rl :=
            Exists.intro rl (And.intro h1.1 (by simp [hlhs, Term.root?]))
          have hfun_lhs : (rl.lhs.subst sigma).HasFun f_rl := by
            rw [hlhs, Term.subst_app]
            exact Term.HasFun.root _
          have hlhs_clean : SigmaPrimeArgsClean R S' (rl.lhs.subst sigma) :=
            sigmaPrimeArgsClean_of_fill c hu'
          have hrhs_clean : SigmaPrimeArgsClean R S' (rl.rhs.subst sigma) := by
            cases hsep rl h1.1 with
            | inl ht1 =>
              refine sigmaPrimeArgsClean_subst_noSPrime (fun g hsg => (ht1.2 g hsg).2) ?_
              intro x hx
              have hx_lhs : rl.lhs.hasVar x := (hval rl h1.1).2 x hx
              cases subterm_var_of_hasVar hx_lhs with
              | intro cx hcx =>
                have hsub : rl.lhs.subst sigma = (cx.subst sigma).fill (sigma x) := by
                  rw [hcx, Ctx.subst_fill, Term.subst_var]
                rw [hsub] at hlhs_clean
                exact sigmaPrimeArgsClean_of_fill (cx.subst sigma) hlhs_clean
            | inr ht2 =>
              refine sigmaPrimeArgsClean_subst_of_noDefinedSym ht2.2 ?_
              intro x hx
              have hx_lhs : rl.lhs.hasVar x := (hval rl h1.1).2 x hx
              rw [hlhs] at hx_lhs hlhs_clean
              simp only [Term.subst_app, SigmaPrimeArgsClean] at hlhs_clean
              simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx_lhs
              cases hx_lhs with
              | intro a ha =>
                cases ht2.1 with
                | intro f' hf' =>
                  rw [hlhs] at hf'
                  simp only [Term.root?, Option.some.injEq] at hf'
                  have hsf : S' f_rl := by
                    rw [hf'.1]
                    exact hf'.2
                  have ha_no : termNoDefinedSym R (a.subst sigma) :=
                    hlhs_clean.1 hsf (a.subst sigma) (List.mem_map_of_mem ha.1)
                  cases subterm_var_of_hasVar ha.2 with
                  | intro cx hcx =>
                    have hsub : a.subst sigma = (cx.subst sigma).fill (sigma x) := by
                      rw [hcx, Ctx.subst_fill, Term.subst_var]
                    rw [hsub] at ha_no
                    exact noDefinedSym_of_fill (cx.subst sigma) ha_no
          exact sigmaPrimeArgsClean_replace_of_hasDefinedSym c hdef_f hfun_lhs hu' hrhs_clean

/-- **Zantema's Claim (Theorem 3, p. 71):**
Every reduct `u` of a basic term `t` satisfies `SigmaPrimeArgsClean R S' u`. -/
theorem theorem3_claim {F V : Type} {R : TRS F V} {S' : F -> Prop}
    (hval : R.IsValid) (hsep : SigmaPrimeSeparated R S')
    {t u : Term F V} (hbas : IsBasic R t) (hred : RedStar (Step R) t u) :
    SigmaPrimeArgsClean R S' u :=
  (closedUnder_sigmaPrimeArgsClean hval hsep).redStar
    (isBasic_implies_sigmaPrimeArgsClean hbas) hred

/-- Under `SigmaPrimeArgsClean R S'`, no proper subterm of a Type-2 redex can contain a redex,
so in any nested divergent peak on a clean term the outermost rule must be variable-preserving. -/
theorem outer_rule_varPreserving_of_nested_clean {F V : Type} {R : TRS F V} {S' : F -> Prop}
    (hval : R.IsValid) (hsep : SigmaPrimeSeparated R S')
    {rl1 rl2 : Rule F V} {c1 d : Ctx F V} {sigma tau : Subst F V}
    (hrl1 : R rl1) (hrl2 : R rl2)
    (hclean : SigmaPrimeArgsClean R S' (c1.fill (rl1.lhs.subst sigma)))
    (hd_ne : Ne d .hole)
    (hmatch : rl1.lhs.subst sigma = d.fill (rl2.lhs.subst tau)) :
    IsVarPreservingRule rl1 := by
  cases hsep rl1 hrl1 with
  | inl ht1 => exact ht1.1
  | inr ht2 =>
    cases ht2.1 with
    | intro f1 hf1 =>
      cases hlhs1 : rl1.lhs with
      | var _ =>
        rw [hlhs1, Term.root?] at hf1
        cases hf1.1
      | app f1' args1 =>
        rw [hlhs1, Term.root?] at hf1
        have hf1_eq : f1' = f1 := Option.some.inj hf1.1
        subst hf1_eq
        cases d with
        | hole => exact False.elim (hd_ne rfl)
        | app g l d' r =>
          have hlhs1_clean : SigmaPrimeArgsClean R S' (rl1.lhs.subst sigma) :=
            sigmaPrimeArgsClean_of_fill c1 hclean
          rw [hlhs1, Term.subst_app, Ctx.fill] at hmatch
          have hinj := Term.app.inj hmatch
          have hfg : f1' = g := hinj.1
          subst hfg
          rw [hlhs1, Term.subst_app] at hlhs1_clean
          simp only [SigmaPrimeArgsClean] at hlhs1_clean
          have harg_mem : Membership.mem (args1.map (Term.subst sigma))
              (d'.fill (rl2.lhs.subst tau)) := by
            rw [hinj.2]
            simp
          have harg_no : termNoDefinedSym R (d'.fill (rl2.lhs.subst tau)) :=
            hlhs1_clean.1 hf1.2 _ harg_mem
          cases hlhs2 : rl2.lhs with
          | var _ =>
            have hv2 := (hval rl2 hrl2).1
            rw [hlhs2] at hv2
            cases hv2
          | app f2 args2 =>
            have hdef2 : IsDefinedSym R f2 :=
              Exists.intro rl2 (And.intro hrl2 (by simp [hlhs2, Term.root?]))
            have hfun2 : (rl2.lhs.subst tau).HasFun f2 := by
              rw [hlhs2, Term.subst_app]
              exact Term.HasFun.root _
            exact False.elim (harg_no f2 (hasFun_of_fill d' hfun2) hdef2)

/-- `Step R` satisfies `DistinctDiamond` on all terms satisfying `SigmaPrimeArgsClean R S'`. -/
theorem distinctDiamond_on_sigmaPrimeArgsClean {F V : Type} {R : TRS F V} {S' : F -> Prop}
    (horth : IsOrthogonal R) (hsep : SigmaPrimeSeparated R S') :
    forall s u v, SigmaPrimeArgsClean R S' s -> Step R s u -> Step R s v -> Ne u v ->
      exists w, Step R u w /\ Step R v w := by
  intro s u v hs hsu hsv hne
  cases hsu with
  | intro rl1 h1 =>
    cases h1 with
    | intro c1 h1 =>
      cases h1 with
      | intro sigma h1 =>
        cases hsv with
        | intro rl2 h2 =>
          cases h2 with
          | intro c2 h2 =>
            cases h2 with
            | intro tau h2 =>
              have hfill : c1.fill (rl1.lhs.subst sigma) = c2.fill (rl2.lhs.subst tau) :=
                h1.2.1.symm.trans h2.2.1
              have hs1 : SigmaPrimeArgsClean R S' (c1.fill (rl1.lhs.subst sigma)) := by
                rw [<- h1.2.1]; exact hs
              have hs2 : SigmaPrimeArgsClean R S' (c2.fill (rl2.lhs.subst tau)) := by
                rw [<- h2.2.1]; exact hs
              rw [h1.2.2, h2.2.2] at hne |-
              cases ctx_fill_trichotomy c1 c2 (rl1.lhs.subst sigma) (rl2.lhs.subst tau) hfill with
              | inl hnest1 =>
                cases hnest1 with
                | intro d hd =>
                  rw [hd.1] at hne |-
                  cases d with
                  | hole =>
                    have hnov := horth.2.2 rl1 rl2 .hole rl1.lhs sigma tau h1.1 h2.1
                      (horth.1 rl1 h1.1).1 rfl hd.2
                    have hrl_eq : rl1 = rl2 := hnov.1
                    subst hrl_eq
                    have hrhs_eq : rl1.rhs.subst sigma = rl1.rhs.subst tau :=
                      Term.subst_congr (fun x hx =>
                        subst_eq_on_vars hd.2 x ((horth.1 rl1 h1.1).2 x hx))
                    have huv : c1.fill (rl1.rhs.subst sigma) =
                        (c1.comp .hole).fill (rl1.rhs.subst tau) := by
                      rw [Ctx.fill_comp, Ctx.fill, hrhs_eq]
                    exact False.elim (hne huv)
                  | app g l d' r =>
                    have hne_hole : Ne (Ctx.app g l d' r) .hole := fun h => nomatch h
                    have hvp1 := outer_rule_varPreserving_of_nested_clean horth.1 hsep
                      h1.1 h2.1 hs1 hne_hole hd.2
                    exact nested_step_close_of_outer_varPreserving horth h1.1 h2.1 hvp1 hd.2 hne
              | inr hrest =>
                cases hrest with
                | inl hnest2 =>
                  cases hnest2 with
                  | intro d hd =>
                    rw [hd.2.1] at hne |-
                    have hvp2 := outer_rule_varPreserving_of_nested_clean horth.1 hsep
                      h2.1 h1.1 hs2 hd.1 hd.2.2
                    cases nested_step_close_of_outer_varPreserving horth h2.1 h1.1
                      hvp2 hd.2.2 hne.symm with
                    | intro w hw => exact Exists.intro w (And.intro hw.2 hw.1)
                | inr hpar =>
                  cases hpar with
                  | intro C hC =>
                    rw [<- hC.1, <- hC.2]
                    exact parallel_step_close h1.1 h2.1

/-- Stronger invariant version of Theorem 3: every term satisfying `SigmaPrimeArgsClean R S'`
has unique normal forms, uniform reduction lengths, exact reduct distances, and local SN. -/
theorem theorem3_sigmaPrimeArgsClean_uniform {F V : Type} {R : TRS F V} {S' : F -> Prop}
    (horth : IsOrthogonal R) (hsep : SigmaPrimeSeparated R S') {t : Term F V}
    (hclean : SigmaPrimeArgsClean R S' t) :
    (forall n1 n2 k1 k2,
      HasNormalFormOfLen (Step R) t n1 k1 ->
      HasNormalFormOfLen (Step R) t n2 k2 -> n1 = n2 /\ k1 = k2) /\
    (forall n k, HasNormalFormOfLen (Step R) t n k ->
      (forall p u, StepsN (Step R) p t u -> exists q, StepsN (Step R) q u n /\ p + q = k) /\
      Acc (fun b a => Step R a b) t) :=
  lemma1_on_closed_subset (closedUnder_sigmaPrimeArgsClean horth.1 hsep)
    (distinctDiamond_on_sigmaPrimeArgsClean horth hsep) t hclean

/-- **Theorem 3 (Zantema 2012, Section 2, pp. 71-72):**
Let `R` be an orthogonal TRS over `F` and `S' : F -> Prop` satisfy `SigmaPrimeSeparated R S'`.
Then for every basic term `t` (open or ground), any two reductions of `t` to normal form
reach the same normal form in the exact same number of steps (and if `t` has a normal form,
`t` is locally strongly normalizing). -/
theorem theorem3_strategy_independent_basic {F V : Type} {R : TRS F V} {S' : F -> Prop}
    (horth : IsOrthogonal R) (hsep : SigmaPrimeSeparated R S') {t : Term F V}
    (hbas : IsBasic R t) :
    (forall n1 n2 k1 k2,
      HasNormalFormOfLen (Step R) t n1 k1 ->
      HasNormalFormOfLen (Step R) t n2 k2 -> n1 = n2 /\ k1 = k2) /\
    UniformReductionLength (Step R) t /\
    (forall n k, HasNormalFormOfLen (Step R) t n k -> Acc (fun b a => Step R a b) t) := by
  have h := theorem3_sigmaPrimeArgsClean_uniform horth hsep
    (isBasic_implies_sigmaPrimeArgsClean hbas)
  exact And.intro h.1
    (And.intro (fun y1 y2 m n h1 h2 => (h.1 y1 y2 m n h1 h2).2)
      (fun n k hnf => (h.2 n k hnf).2))

/-! ## Section 3: Constructor-TRS Checkers and Pure-`Nat` Termination Algebras -/

/-- TRS generated by a finite list of rewrite rules. -/
def trsOfList {F V : Type} (rls : List (Rule F V)) : TRS F V :=
  fun rl => Membership.mem rls rl

/-- Pointwise Boolean conjunction across two lists of equal length. -/
def listAll2 {A B : Type} (p : A -> B -> Bool) : List A -> List B -> Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && listAll2 p as bs
  | _, _ => false

/-- Pointwise Boolean disjunction across two lists. -/
def listAny2 {A B : Type} (p : A -> B -> Bool) : List A -> List B -> Bool
  | a :: as, b :: bs => p a b || listAny2 p as bs
  | _, _ => false

/-- Monadic `flatMap` over a list using an `Option`-returning element function. -/
def optFlatMap {A B : Type} (f : A -> Option (List B)) : List A -> Option (List B)
  | [] => some []
  | a :: as =>
      match f a, optFlatMap f as with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none

/-- Fuel-bounded structural Boolean equality on `Term F V` (kernel-reducible on `Nat`). -/
def termBeqFuel {F V : Type} [DecidableEq F] [DecidableEq V] :
    Nat -> Term F V -> Term F V -> Bool
  | 0, _, _ => false
  | _ + 1, .var x, .var y => decide (x = y)
  | k + 1, .app f ss, .app g ts => decide (f = g) && listAll2 (termBeqFuel k) ss ts
  | _ + 1, _, _ => false

/-- Soundness of `termBeqFuel`: returning `true` implies exact term equality. -/
theorem eq_of_termBeqFuel {F V : Type} [DecidableEq F] [DecidableEq V] :
    forall fuel (s t : Term F V), termBeqFuel fuel s t = true -> s = t
  | 0, _, _, h => by cases h
  | _ + 1, .var x, .var y, h => by
      simp only [termBeqFuel, decide_eq_true_eq] at h
      rw [h]
  | _ + 1, .var _, .app _ _, h => by cases h
  | _ + 1, .app _ _, .var _, h => by cases h
  | k + 1, .app f ss, .app g ts, h => by
      simp only [termBeqFuel, Bool.and_eq_true, decide_eq_true_eq] at h
      have hlist : forall xs ys : List (Term F V),
          listAll2 (termBeqFuel k) xs ys = true -> xs = ys := by
        intro xs
        induction xs with
        | nil => intro ys hy; cases ys with | nil => rfl | cons _ _ => cases hy
        | cons x xs ih =>
          intro ys hy
          cases ys with
          | nil => cases hy
          | cons y ys =>
            simp only [listAll2, Bool.and_eq_true] at hy
            rw [eq_of_termBeqFuel k x y hy.1, ih ys hy.2]
      rw [h.1, hlist ss ts h.2]

/-- Computable equality check for `Rule F V` (kernel-reducible via `termBeqFuel`). -/
def ruleBeq {F V : Type} [DecidableEq F] [DecidableEq V] (r1 r2 : Rule F V) : Bool :=
  termBeqFuel 16 r1.lhs r2.lhs && termBeqFuel 16 r1.rhs r2.rhs

/-- Soundness of `ruleBeq`: `ruleBeq r1 r2 = true` implies `r1 = r2`. -/
theorem eq_of_ruleBeq {F V : Type} [DecidableEq F] [DecidableEq V]
    {r1 r2 : Rule F V} (h : ruleBeq r1 r2 = true) : r1 = r2 := by
  cases r1; cases r2
  simp only [ruleBeq, Bool.and_eq_true] at h
  rw [eq_of_termBeqFuel 16 _ _ h.1, eq_of_termBeqFuel 16 _ _ h.2]

/-- Fuel-bounded clash test detecting non-unifiability of two patterns (kernel-reducible). -/
def patternsClashFuel {F V : Type} [DecidableEq F] : Nat -> Term F V -> Term F V -> Bool
  | 0, _, _ => false
  | k + 1, .app f ss, .app g ts =>
      if f = g then
        if ss.length = ts.length then listAny2 (patternsClashFuel k) ss ts else true
      else true
  | _ + 1, _, _ => false

/-- Soundness of `patternsClashFuel`: clashing patterns have no common instance. -/
theorem patternsClashFuel_sound {F V : Type} [DecidableEq F] :
    forall fuel (s t : Term F V), patternsClashFuel fuel s t = true ->
      forall (sigma tau : Subst F V), Ne (s.subst sigma) (t.subst tau)
  | 0, _, _, h, _, _ => by cases h
  | _ + 1, .var _, _, h, _, _ => by cases h
  | _ + 1, .app _ _, .var _, h, _, _ => by cases h
  | k + 1, .app f ss, .app g ts, h, sigma, tau => by
      intro heq
      simp only [Term.subst_app] at heq
      have hinj := Term.app.inj heq
      have hfg : f = g := hinj.1
      subst hfg
      have hlen : ss.length = ts.length := by
        have hm := congrArg List.length hinj.2
        simpa using hm
      simp only [patternsClashFuel, ite_true, hlen] at h
      have hlist : forall xs ys : List (Term F V),
          listAny2 (patternsClashFuel k) xs ys = true ->
          Ne (xs.map (Term.subst sigma)) (ys.map (Term.subst tau)) := by
        intro xs
        induction xs with
        | nil => intro ys hy; cases ys <;> cases hy
        | cons x xs ih =>
          intro ys hy hmap
          cases ys with
          | nil => cases hy
          | cons y ys =>
            simp only [listAny2, Bool.or_eq_true] at hy
            simp only [List.map_cons] at hmap
            have hc := List.cons.inj hmap
            cases hy with
            | inl hxy => exact patternsClashFuel_sound k x y hxy sigma tau hc.1
            | inr hrest => exact ih ys hrest hc.2
      exact hlist ss ts h hinj.2

/-- Computable test detecting guaranteed non-unifiability of two patterns via a symbol or
arity clash at some shared non-variable position. -/
def patternsClash {F V : Type} [DecidableEq F] (s t : Term F V) : Bool :=
  patternsClashFuel 16 s t

/-- Soundness of `patternsClash`: clashing patterns have no common instance. -/
theorem patternsClash_sound {F V : Type} [DecidableEq F]
    (s t : Term F V) (h : patternsClash s t = true)
    (sigma tau : Subst F V) : Ne (s.subst sigma) (t.subst tau) :=
  patternsClashFuel_sound 16 s t h sigma tau

/-- Fuel-bounded check that no symbol satisfying Boolean predicate `p` occurs in `t`. -/
def checkNoPredFuel {F V : Type} : Nat -> (F -> Bool) -> Term F V -> Bool
  | 0, _, _ => false
  | _ + 1, _, .var _ => true
  | k + 1, p, .app f args => !(p f) && args.all (checkNoPredFuel k p)

/-- Soundness of `checkNoPredFuel`. -/
theorem checkNoPredFuel_sound {F V : Type} :
    forall fuel (p : F -> Bool) (t : Term F V), checkNoPredFuel fuel p t = true ->
      forall f, t.HasFun f -> p f = false
  | 0, _, _, h => by cases h
  | _ + 1, _, .var _, _ => fun _ hf => by cases hf
  | k + 1, p, .app g args, h => by
      simp only [checkNoPredFuel, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
      intro f hf
      cases hf with
      | root => exact h.1
      | arg hmem hsub => exact checkNoPredFuel_sound k p _ (h.2 _ hmem) f hsub

/-- Computable check that no symbol satisfying Boolean predicate `p` occurs in `t`. -/
def checkNoPred {F V : Type} (p : F -> Bool) (t : Term F V) : Bool :=
  checkNoPredFuel 16 p t

/-- Soundness of `checkNoPred`. -/
theorem checkNoPred_sound {F V : Type} (p : F -> Bool) (t : Term F V)
    (h : checkNoPred p t = true) : forall f, t.HasFun f -> p f = false :=
  checkNoPredFuel_sound 16 p t h

/-- Fuel-bounded computable variable list (`some t.varList` when `fuel` exceeds term depth). -/
def termVarListFuel {F V : Type} : Nat -> Term F V -> Option (List V)
  | 0, _ => none
  | _ + 1, .var x => some [x]
  | k + 1, .app _ args => optFlatMap (termVarListFuel k) args

/-- Soundness of `termVarListFuel`: `some xs` equals `t.varList`. -/
theorem termVarListFuel_sound {F V : Type} :
    forall fuel (t : Term F V) xs, termVarListFuel fuel t = some xs -> xs = t.varList
  | 0, _, _, h => by cases h
  | _ + 1, .var x, xs, h => by
      simp only [termVarListFuel, Option.some.injEq] at h
      rw [<- h, Term.varList_var]
  | k + 1, .app _ args, xs, h => by
      simp only [termVarListFuel] at h
      rw [Term.varList_app]
      have hlist : forall (us : List (Term F V)) (ys : List V),
          optFlatMap (termVarListFuel k) us = some ys ->
          ys = us.flatMap Term.varList := by
        intro us
        induction us with
        | nil =>
          intro ys hy
          simp only [optFlatMap, Option.some.injEq] at hy
          rw [<- hy, List.flatMap_nil]
        | cons u us ih =>
          intro ys hy
          simp only [optFlatMap] at hy
          cases hu : termVarListFuel k u with
          | none => rw [hu] at hy; cases hy
          | some ux =>
            cases hus : optFlatMap (termVarListFuel k) us with
            | none => rw [hu, hus] at hy; cases hy
            | some usx =>
              rw [hu, hus] at hy
              simp only [Option.some.injEq] at hy
              rw [<- hy, termVarListFuel_sound k u ux hu, ih usx hus, List.flatMap_cons]
      exact hlist args xs h

/-- Computable duplicate-free check on a list of variables. -/
def nodupBool {V : Type} [DecidableEq V] : List V -> Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => decide (y = x))) && nodupBool xs

/-- Computable linearity check (`t.varList.Nodup`) for `[DecidableEq V]`. -/
def checkLinear {F V : Type} [DecidableEq V] (t : Term F V) : Bool :=
  match termVarListFuel 16 t with
  | some xs => nodupBool xs
  | none => false

/-- Soundness of `checkLinear`. -/
theorem checkLinear_sound {F V : Type} [DecidableEq V] {t : Term F V}
    (h : checkLinear t = true) : termIsLinear t := by
  unfold termIsLinear
  unfold checkLinear at h
  cases hvl : termVarListFuel 16 t with
  | none => rw [hvl] at h; cases h
  | some xs =>
    rw [hvl] at h
    rw [<- termVarListFuel_sound 16 t xs hvl]
    clear hvl
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine List.nodup_cons.mpr (And.intro ?_ (ih h.2))
      intro hxmem
      have hany : xs.any (fun y => decide (y = x)) = true :=
        List.any_eq_true.mpr (Exists.intro x (And.intro hxmem (by simp)))
      rw [hany] at h
      cases h.1

/-- Computable validity check (`Rule.IsValid`) for `[DecidableEq V]`. -/
def checkValidRule {F V : Type} [DecidableEq V] (rl : Rule F V) : Bool :=
  match termVarListFuel 16 rl.lhs, termVarListFuel 16 rl.rhs with
  | some lvs, some rvs =>
      !(rl.lhs.isVar) && rvs.all (fun x => lvs.any (fun y => decide (y = x)))
  | _, _ => false

/-- Soundness of `checkValidRule`. -/
theorem checkValidRule_sound {F V : Type} [DecidableEq V] {rl : Rule F V}
    (h : checkValidRule rl = true) : rl.IsValid := by
  unfold checkValidRule at h
  cases hl : termVarListFuel 16 rl.lhs with
  | none => rw [hl] at h; cases h
  | some lvs =>
    cases hr : termVarListFuel 16 rl.rhs with
    | none => rw [hl, hr] at h; cases h
    | some rvs =>
      rw [hl, hr] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
      have hleq := termVarListFuel_sound 16 rl.lhs lvs hl
      have hreq := termVarListFuel_sound 16 rl.rhs rvs hr
      refine And.intro h.1 (fun x hx => ?_)
      rw [Term.hasVar, <- hreq] at hx
      have hany := List.any_eq_true.mp (h.2 x hx)
      cases hany with
      | intro y hy =>
        simp only [decide_eq_true_eq] at hy
        rw [Term.hasVar, <- hleq, <- hy.2]
        exact hy.1

/-- Computable variable-preservation check (`IsVarPreservingRule`) for `[DecidableEq V]`. -/
def checkVarPreservingRule {F V : Type} [DecidableEq V] (rl : Rule F V) : Bool :=
  match termVarListFuel 16 rl.lhs, termVarListFuel 16 rl.rhs with
  | some lvs, some rvs =>
      checkValidRule rl && nodupBool rvs &&
        lvs.all (fun x => rvs.any (fun y => decide (y = x)))
  | _, _ => false

/-- Soundness of `checkVarPreservingRule`. -/
theorem checkVarPreservingRule_sound {F V : Type} [DecidableEq V] {rl : Rule F V}
    (h : checkVarPreservingRule rl = true) : IsVarPreservingRule rl := by
  unfold checkVarPreservingRule at h
  cases hl : termVarListFuel 16 rl.lhs with
  | none => rw [hl] at h; cases h
  | some lvs =>
    cases hr : termVarListFuel 16 rl.rhs with
    | none => rw [hl, hr] at h; cases h
    | some rvs =>
      rw [hl, hr] at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      have hval := checkValidRule_sound h.1.1
      have hlin : termIsLinear rl.rhs := by
        refine checkLinear_sound ?_
        unfold checkLinear
        rw [hr]
        exact h.1.2
      have hleq := termVarListFuel_sound 16 rl.lhs lvs hl
      have hreq := termVarListFuel_sound 16 rl.rhs rvs hr
      refine And.intro hval (And.intro hlin (fun x => ?_))
      refine Iff.intro ?_ (hval.2 x)
      intro hx
      rw [Term.hasVar, <- hleq] at hx
      have hany := List.any_eq_true.mp (h.2 x hx)
      cases hany with
      | intro y hy =>
        simp only [decide_eq_true_eq] at hy
        rw [Term.hasVar, <- hreq, <- hy.2]
        exact hy.1

/-- Computable defined-symbol predicate for a finite rule list `rls`. -/
def isDefBool {F V : Type} [DecidableEq F] (rls : List (Rule F V)) (f : F) : Bool :=
  rls.any (fun rl => match rl.lhs.root? with | some g => decide (g = f) | none => false)

/-- Exact correspondence between `isDefBool rls f = true` and `IsDefinedSym (trsOfList rls) f`. -/
theorem isDefBool_eq_true_iff {F V : Type} [DecidableEq F] (rls : List (Rule F V)) (f : F) :
    isDefBool rls f = true <-> IsDefinedSym (trsOfList rls) f := by
  unfold isDefBool IsDefinedSym trsOfList
  rw [List.any_eq_true]
  refine Iff.intro ?_ ?_
  . intro h
    cases h with
    | intro rl hrl =>
      cases hroot : rl.lhs.root? with
      | none =>
        rw [hroot] at hrl
        cases hrl.2
      | some g =>
        rw [hroot, decide_eq_true_eq] at hrl
        exact Exists.intro rl (And.intro hrl.1 (by rw [hroot, hrl.2]))
  . intro h
    cases h with
    | intro rl hrl =>
      exact Exists.intro rl (And.intro hrl.1 (by rw [hrl.2]; simp))

/-- Fuel-bounded check for `SigmaPrimeArgsClean` (kernel-reducible on `Nat`). -/
def checkArgsCleanFuel {F V : Type} :
    Nat -> (F -> Bool) -> (F -> Bool) -> Term F V -> Bool
  | 0, _, _, _ => false
  | _ + 1, _, _, .var _ => true
  | k + 1, isDef, sPrime, .app f args =>
      (if sPrime f then args.all (checkNoPredFuel k isDef) else true) &&
      args.all (checkArgsCleanFuel k isDef sPrime)

/-- Soundness of `checkArgsCleanFuel`. -/
theorem checkArgsCleanFuel_sound {F V : Type} [DecidableEq F] :
    forall fuel (rls : List (Rule F V)) (sPrime : F -> Bool) (t : Term F V),
      checkArgsCleanFuel fuel (isDefBool rls) sPrime t = true ->
      SigmaPrimeArgsClean (trsOfList rls) (fun f => sPrime f = true) t
  | 0, _, _, _, h => by cases h
  | _ + 1, _, _, .var _, _ => by simp [SigmaPrimeArgsClean]
  | k + 1, rls, sPrime, .app f args, h => by
      simp only [checkArgsCleanFuel, Bool.and_eq_true, List.all_eq_true] at h
      simp only [SigmaPrimeArgsClean]
      refine And.intro ?_ ?_
      . intro hsf a ha g hg hdef
        rw [hsf] at h
        simp only [ite_true, List.all_eq_true] at h
        have hfalse := checkNoPredFuel_sound k (isDefBool rls) a (h.1 a ha) g hg
        have htrue := (isDefBool_eq_true_iff rls g).mpr hdef
        rw [hfalse] at htrue
        cases htrue
      . intro a ha
        exact checkArgsCleanFuel_sound k rls sPrime a (h.2 a ha)

/-- Computable check that `t` satisfies `SigmaPrimeArgsClean (trsOfList rls) (fun f => sPrime f = true)`. -/
def checkArgsClean {F V : Type} (isDef sPrime : F -> Bool) (t : Term F V) : Bool :=
  checkArgsCleanFuel 16 isDef sPrime t

/-- Soundness of `checkArgsClean`. -/
theorem checkArgsClean_sound {F V : Type} [DecidableEq F]
    (rls : List (Rule F V)) (sPrime : F -> Bool) (t : Term F V)
    (h : checkArgsClean (isDefBool rls) sPrime t = true) :
    SigmaPrimeArgsClean (trsOfList rls) (fun f => sPrime f = true) t :=
  checkArgsCleanFuel_sound 16 rls sPrime t h

/-- Computable check that `rl.lhs` is a constructor-system pattern (defined root, all
arguments free of defined symbols). -/
def checkConstructorLhs {F V : Type} (isDef : F -> Bool) (rl : Rule F V) : Bool :=
  match rl.lhs with
  | .var _ => false
  | .app f args => isDef f && args.all (checkNoPred isDef)

/-- Computable checker certifying that a finite list of rules forms an orthogonal
constructor TRS (`IsOrthogonal (trsOfList rls)`). -/
def checkOrthogonalConstructorTRS {F V : Type} [DecidableEq F] [DecidableEq V]
    (rls : List (Rule F V)) : Bool :=
  let isDef := isDefBool rls
  rls.all (fun rl => checkValidRule rl && checkLinear rl.lhs && checkConstructorLhs isDef rl) &&
  rls.all (fun rl1 =>
    rls.all (fun rl2 => ruleBeq rl1 rl2 || patternsClash rl1.lhs rl2.lhs))

/-- Soundness of `checkOrthogonalConstructorTRS`: `true` certifies `IsOrthogonal (trsOfList rls)`. -/
theorem checkOrthogonalConstructorTRS_sound {F V : Type} [DecidableEq F] [DecidableEq V]
    {rls : List (Rule F V)} (h : checkOrthogonalConstructorTRS rls = true) :
    IsOrthogonal (trsOfList rls) := by
  simp only [checkOrthogonalConstructorTRS, Bool.and_eq_true, List.all_eq_true] at h
  have hval : (trsOfList rls).IsValid := fun rl hrl =>
    checkValidRule_sound (h.1 rl hrl).1.1
  have hll : IsLeftLinear (trsOfList rls) := fun rl hrl =>
    checkLinear_sound (h.1 rl hrl).1.2
  refine And.intro hval (And.intro hll ?_)
  intro rl1 rl2 dp psub sigma tau hrl1 hrl2 hnv hfill heq
  cases dp with
  | hole =>
    simp only [Ctx.fill] at hfill
    subst hfill
    have hpair := h.2 rl1 hrl1 rl2 hrl2
    simp only [Bool.or_eq_true] at hpair
    cases hpair with
    | inl hbeq => exact And.intro (eq_of_ruleBeq hbeq) rfl
    | inr hclash => exact False.elim (patternsClash_sound rl1.lhs rl2.lhs hclash sigma tau heq)
  | app f l dp' r =>
    have hcons := (h.1 rl1 hrl1).2
    unfold checkConstructorLhs at hcons
    rw [hfill] at hcons
    simp only [Ctx.fill, Bool.and_eq_true, List.all_eq_true] at hcons
    have harg_no := checkNoPred_sound (isDefBool rls) (dp'.fill psub)
      (hcons.2 (dp'.fill psub) (by simp))
    cases hpsub : psub with
    | var _ => rw [hpsub] at hnv; cases hnv
    | app g gs =>
      rw [hpsub, Term.subst_app] at heq
      cases hlhs2 : rl2.lhs with
      | var _ =>
        have hv2 := (hval rl2 hrl2).1
        rw [hlhs2] at hv2
        cases hv2
      | app g2 gs2 =>
        rw [hlhs2, Term.subst_app] at heq
        have hgg2 : g = g2 := (Term.app.inj heq).1
        subst hgg2
        have hdef_g : IsDefinedSym (trsOfList rls) g :=
          Exists.intro rl2 (And.intro hrl2 (by simp [hlhs2, Term.root?]))
        have hfalse := harg_no g (hasFun_of_fill dp' (by rw [hpsub]; exact Term.HasFun.root gs))
        have htrue := (isDefBool_eq_true_iff rls g).mpr hdef_g
        rw [hfalse] at htrue
        cases htrue

/-- Computable checker for `SigmaPrimeSeparated (trsOfList rls) (fun f => sPrime f = true)`. -/
def checkSigmaPrimeSeparated {F V : Type} [DecidableEq F] [DecidableEq V]
    (sPrime : F -> Bool) (rls : List (Rule F V)) : Bool :=
  let isDef := isDefBool rls
  rls.all (fun rl =>
    (checkVarPreservingRule rl && checkNoPred sPrime rl.lhs && checkNoPred sPrime rl.rhs) ||
    ((match rl.lhs.root? with | some f => sPrime f | none => false) &&
      checkArgsClean isDef sPrime rl.rhs))

/-- Soundness of `checkSigmaPrimeSeparated`. -/
theorem checkSigmaPrimeSeparated_sound {F V : Type} [DecidableEq F] [DecidableEq V]
    {sPrime : F -> Bool} {rls : List (Rule F V)}
    (h : checkSigmaPrimeSeparated sPrime rls = true) :
    SigmaPrimeSeparated (trsOfList rls) (fun f => sPrime f = true) := by
  simp only [checkSigmaPrimeSeparated, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  intro rl hrl
  cases h rl hrl with
  | inl ht1 =>
    refine Or.inl (And.intro (checkVarPreservingRule_sound ht1.1.1) (fun f hsf => And.intro ?_ ?_))
    . intro hf
      have hfalse := checkNoPred_sound sPrime rl.lhs ht1.1.2 f hf
      dsimp at hsf; rw [hfalse] at hsf; cases hsf
    . intro hf
      have hfalse := checkNoPred_sound sPrime rl.rhs ht1.2 f hf
      dsimp at hsf; rw [hfalse] at hsf; cases hsf
  | inr ht2 =>
    refine Or.inr (And.intro ?_ (checkArgsClean_sound rls sPrime rl.rhs ht2.2))
    cases hroot : rl.lhs.root? with
    | none => rw [hroot] at ht2; cases ht2.1
    | some f =>
      rw [hroot] at ht2
      exact Exists.intro f (And.intro rfl ht2.1)

/-- Strictly monotone positive natural-number algebra on signature `F` for proving
full termination (`Noetherian (Step R)`) on all open and ground terms. -/
structure PosStrictNatAlgebra (F : Type) where
  -- Semantic interpretation of each symbol on argument weights.
  interp : F -> List Nat -> Nat
  -- Outputs remain positive (`>= 1`) whenever all inputs are positive (`>= 1`).
  pos : forall f xs, (forall a, Membership.mem xs a -> 1 <= a) -> 1 <= interp f xs
  -- Strict monotonicity in every coordinate on positive inputs.
  strictMono : forall f l r a b,
    (forall u, Membership.mem l u -> 1 <= u) ->
    (forall u, Membership.mem r u -> 1 <= u) ->
    1 <= a -> a < b -> interp f (l ++ a :: r) < interp f (l ++ b :: r)

/-- Evaluating a term in a `PosStrictNatAlgebra` under variable assignment `alpha`. -/
def evalPosNat {F V : Type} (alg : PosStrictNatAlgebra F) (alpha : V -> Nat) : Term F V -> Nat
  | .var x => alpha x
  | .app f args => alg.interp f (args.map (evalPosNat alg alpha))

/-- Positive assignments yield positive term evaluations in any `PosStrictNatAlgebra`. -/
theorem evalPosNat_pos {F V : Type} (alg : PosStrictNatAlgebra F) {alpha : V -> Nat}
    (halpha : forall x, 1 <= alpha x) (t : Term F V) : 1 <= evalPosNat alg alpha t := by
  induction t using Term.ind with
  | hvar x =>
    simp only [evalPosNat]
    exact halpha x
  | happ f args ih =>
    simp only [evalPosNat]
    refine alg.pos f _ (fun a ha => ?_)
    rw [List.mem_map] at ha
    cases ha with
    | intro u hu =>
      rw [<- hu.2]
      exact ih u hu.1

/-- Substitution lemma for `evalPosNat`. -/
theorem evalPosNat_subst {F V : Type} (alg : PosStrictNatAlgebra F) (alpha : V -> Nat)
    (sigma : Subst F V) (t : Term F V) :
    evalPosNat alg alpha (t.subst sigma) =
      evalPosNat alg (fun x => evalPosNat alg alpha (sigma x)) t := by
  induction t using Term.ind with
  | hvar x => simp only [Term.subst_var, evalPosNat]
  | happ f args ih =>
    simp only [Term.subst_app, evalPosNat, List.map_map]
    exact congrArg (alg.interp f) (List.map_congr_left (fun u hu => ih u hu))

/-- Context strict monotonicity for `evalPosNat` under positive variable assignments. -/
theorem evalPosNat_ctx_lt {F V : Type} (alg : PosStrictNatAlgebra F) {alpha : V -> Nat}
    (halpha : forall x, 1 <= alpha x) (c : Ctx F V) {s t : Term F V}
    (hlt : evalPosNat alg alpha t < evalPosNat alg alpha s) :
    evalPosNat alg alpha (c.fill t) < evalPosNat alg alpha (c.fill s) := by
  induction c with
  | hole => exact hlt
  | app f l c' r ih =>
    simp only [Ctx.fill, evalPosNat, List.map_append, List.map_cons]
    refine alg.strictMono f (l.map (evalPosNat alg alpha)) (r.map (evalPosNat alg alpha))
      (evalPosNat alg alpha (c'.fill t)) (evalPosNat alg alpha (c'.fill s)) ?_ ?_
      (evalPosNat_pos alg halpha _) ih
    . intro u hu
      rw [List.mem_map] at hu
      cases hu with
      | intro v hv => rw [<- hv.2]; exact evalPosNat_pos alg halpha v
    . intro u hu
      rw [List.mem_map] at hu
      cases hu with
      | intro v hv => rw [<- hv.2]; exact evalPosNat_pos alg halpha v

/-- **Pure-`Nat` Algebra Termination Criterion:**
If every rule of `R` strictly decreases `evalPosNat alg alpha` for all positive assignments
`alpha`, then `Step R` is `Noetherian` on all open and ground terms. -/
theorem terminating_of_posStrictNatAlgebra {F V : Type} {R : TRS F V}
    (alg : PosStrictNatAlgebra F)
    (hdec : forall rl, R rl -> forall alpha : V -> Nat, (forall x, 1 <= alpha x) ->
      evalPosNat alg alpha rl.rhs < evalPosNat alg alpha rl.lhs) :
    Noetherian (Step R) := by
  let alpha0 : V -> Nat := fun _ => 1
  have halpha0 : forall x : V, 1 <= alpha0 x := fun _ => Nat.le_refl 1
  refine noetherian_of_measure (evalPosNat alg alpha0) ?_
  intro s t hstep
  cases hstep with
  | intro rl h1 =>
    cases h1 with
    | intro c h1 =>
      cases h1 with
      | intro sigma h1 =>
        rw [h1.2.1, h1.2.2]
        refine evalPosNat_ctx_lt alg halpha0 c ?_
        rw [evalPosNat_subst, evalPosNat_subst]
        exact hdec rl h1.1 (fun x => evalPosNat alg alpha0 (sigma x))
          (fun x => evalPosNat_pos alg halpha0 (sigma x))

/-- Strict monotonicity of list sum when replacing one element with a strictly larger one. -/
theorem list_sum_lt_of_middle {l r : List Nat} {a b : Nat} (hlt : a < b) :
    (l ++ a :: r).sum < (l ++ b :: r).sum := by
  simp only [List.sum_append, List.sum_cons]
  omega

/-- Constant symbol interpretation for `PosStrictNatAlgebra` (`[] |-> c`, fallback `xs.sum + 1`). -/
def interpConst (c : Nat) : List Nat -> Nat
  | [] => c
  | xs => xs.sum + 1

/-- Positivity of `interpConst c` whenever `1 <= c`. -/
theorem interpConst_pos {c : Nat} (hc : 1 <= c) (xs : List Nat) : 1 <= interpConst c xs := by
  cases xs with
  | nil => exact hc
  | cons _ _ => simp only [interpConst]; omega

/-- Strict monotonicity of `interpConst c`. -/
theorem interpConst_strictMono (c : Nat) (l r : List Nat) (a b : Nat) (hlt : a < b) :
    interpConst c (l ++ a :: r) < interpConst c (l ++ b :: r) := by
  cases l with
  | nil =>
    simp only [List.nil_append, interpConst, List.sum_cons]
    omega
  | cons u us =>
    have hs := list_sum_lt_of_middle (l := us) (r := r) hlt
    simp only [List.cons_append, interpConst, List.sum_cons]
    omega

/-- Unary symbol interpretation for `PosStrictNatAlgebra` (`[x] |-> g x`, fallback `xs.sum + 1`). -/
def interpUnary (g : Nat -> Nat) : List Nat -> Nat
  | [x] => g x
  | xs => xs.sum + 1

/-- Positivity of `interpUnary g` whenever `g` preserves `>= 1`. -/
theorem interpUnary_pos {g : Nat -> Nat} (hg : forall x, 1 <= x -> 1 <= g x)
    (xs : List Nat) (hxs : forall a, Membership.mem xs a -> 1 <= a) :
    1 <= interpUnary g xs := by
  cases xs with
  | nil => simp only [interpUnary]; omega
  | cons a rest =>
    cases rest with
    | nil => exact hg a (hxs a (by simp))
    | cons _ _ => simp only [interpUnary]; omega

/-- Strict monotonicity of `interpUnary g`. -/
theorem interpUnary_strictMono (g : Nat -> Nat)
    (hg : forall a b, 1 <= a -> a < b -> g a < g b)
    (l r : List Nat) (a b : Nat) (ha1 : 1 <= a) (hlt : a < b) :
    interpUnary g (l ++ a :: r) < interpUnary g (l ++ b :: r) := by
  cases l with
  | nil =>
    cases r with
    | nil => exact hg a b ha1 hlt
    | cons u us =>
      simp only [List.nil_append, interpUnary, List.sum_cons]
      omega
  | cons u us =>
    have hs := list_sum_lt_of_middle (l := us) (r := r) hlt
    cases h1 : us ++ a :: r with
    | nil => cases us <;> simp at h1
    | cons x xs =>
      cases h2 : us ++ b :: r with
      | nil => cases us <;> simp at h2
      | cons y ys =>
        rw [h1, h2] at hs
        simp only [List.cons_append, h1, h2, interpUnary, List.sum_cons] at hs |-
        omega

/-- Binary symbol interpretation for `PosStrictNatAlgebra` (`[x, y] |-> g x y`, fallback `xs.sum + 1`). -/
def interpBinary (g : Nat -> Nat -> Nat) : List Nat -> Nat
  | [x, y] => g x y
  | xs => xs.sum + 1

/-- Positivity of `interpBinary g` whenever `g` preserves `>= 1`. -/
theorem interpBinary_pos {g : Nat -> Nat -> Nat}
    (hg : forall x y, 1 <= x -> 1 <= y -> 1 <= g x y)
    (xs : List Nat) (hxs : forall a, Membership.mem xs a -> 1 <= a) :
    1 <= interpBinary g xs := by
  cases xs with
  | nil => simp only [interpBinary]; omega
  | cons a rest =>
    cases rest with
    | nil => simp only [interpBinary]; omega
    | cons b rest2 =>
      cases rest2 with
      | nil => exact hg a b (hxs a (by simp)) (hxs b (by simp))
      | cons _ _ => simp only [interpBinary]; omega

/-- Strict monotonicity of `interpBinary g`. -/
theorem interpBinary_strictMono (g : Nat -> Nat -> Nat)
    (hg1 : forall a b y, 1 <= a -> 1 <= y -> a < b -> g a y < g b y)
    (hg2 : forall x a b, 1 <= x -> 1 <= a -> a < b -> g x a < g x b)
    (l r : List Nat) (a b : Nat)
    (hl : forall u, Membership.mem l u -> 1 <= u)
    (hr : forall u, Membership.mem r u -> 1 <= u)
    (ha1 : 1 <= a) (hlt : a < b) :
    interpBinary g (l ++ a :: r) < interpBinary g (l ++ b :: r) := by
  cases l with
  | nil =>
    cases r with
    | nil => simp only [List.nil_append, interpBinary, List.sum_cons, List.sum_nil]; omega
    | cons y ys =>
      cases ys with
      | nil => exact hg1 a b y ha1 (hr y (by simp)) hlt
      | cons z zs => simp only [List.nil_append, interpBinary, List.sum_cons]; omega
  | cons x xs =>
    cases xs with
    | nil =>
      cases r with
      | nil => exact hg2 x a b (hl x (by simp)) ha1 hlt
      | cons z zs => simp only [List.cons_append, List.nil_append, interpBinary, List.sum_cons]; omega
    | cons x2 xs2 =>
      have hs := list_sum_lt_of_middle (l := xs2) (r := r) hlt
      cases h1 : xs2 ++ a :: r with
      | nil => cases xs2 <;> simp at h1
      | cons u us =>
        cases h2 : xs2 ++ b :: r with
        | nil => cases xs2 <;> simp at h2
        | cons v vs =>
          rw [h1, h2] at hs
          simp only [List.cons_append, h1, h2, interpBinary, List.sum_cons] at hs |-
          omega

/-! ## Section 4: Unary Arithmetic, Factorial, Converse Counterexample, and Sharpness -/

/-- Signature for unary addition and multiplication (`0, s, plus, mult`). -/
inductive UnaryArithSym : Type where
  -- Constant `0`.
  | zero : UnaryArithSym
  -- Unary successor `s`.
  | succ : UnaryArithSym
  -- Binary addition `plus`.
  | plus : UnaryArithSym
  -- Binary multiplication `mult`.
  | mult : UnaryArithSym
  deriving DecidableEq

/-- Unary numeral constructor `s^n(0)` over `UnaryArithSym`. -/
def uNat : Nat -> Term UnaryArithSym Nat
  | 0 => .app .zero []
  | n + 1 => .app .succ [uNat n]

/-- Rules for unary addition (`plus(0, x) -> x`, `plus(s(x), y) -> s(plus(x, y))`). -/
def unaryPlusRules : List (Rule UnaryArithSym Nat) :=
  [ Rule.mk (.app .plus [.app .zero [], .var 0]) (.var 0),
    Rule.mk (.app .plus [.app .succ [.var 0], .var 1])
      (.app .succ [.app .plus [.var 0, .var 1]]) ]

/-- Unary addition TRS. -/
def unaryPlusTRS : TRS UnaryArithSym Nat := trsOfList unaryPlusRules

/-- Rules for unary addition and multiplication (Zantema 2012, Section 1, p. 69). -/
def unaryPlusMultRules : List (Rule UnaryArithSym Nat) :=
  unaryPlusRules ++
  [ Rule.mk (.app .mult [.app .zero [], .var 0]) (.app .zero []),
    Rule.mk (.app .mult [.app .succ [.var 0], .var 1])
      (.app .plus [.app .mult [.var 0, .var 1], .var 1]) ]

/-- Unary addition + multiplication TRS. -/
def unaryPlusMultTRS : TRS UnaryArithSym Nat := trsOfList unaryPlusMultRules

/-- Unary `plus` is an orthogonal variable-preserving TRS, hence satisfies `DistinctDiamond`
and uniform reduction length on all terms by Lemmas 1 and 2. -/
theorem unaryPlus_distinctDiamond_and_uniform :
    IsOrthogonal unaryPlusTRS /\ IsVarPreserving unaryPlusTRS /\
      DistinctDiamond (Step unaryPlusTRS) /\ UniformReductionLengthAll (Step unaryPlusTRS) := by
  have horth : IsOrthogonal unaryPlusTRS :=
    checkOrthogonalConstructorTRS_sound (by decide)
  have hvp : IsVarPreserving unaryPlusTRS := by
    have hall : unaryPlusRules.all checkVarPreservingRule = true := by decide
    rw [List.all_eq_true] at hall
    intro rl hrl
    exact checkVarPreservingRule_sound (hall rl hrl)
  have hd := lemma2_variable_preserving_diamond horth hvp
  exact And.intro horth (And.intro hvp (And.intro hd (lemma1_uniform_reduction_length hd)))

/-- Unary `plus + mult` is orthogonal and satisfies Theorem 3 with `S' = {mult}`. -/
theorem unaryPlusMult_theorem3_hypotheses :
    IsOrthogonal unaryPlusMultTRS /\
      SigmaPrimeSeparated unaryPlusMultTRS (fun f => decide (f = UnaryArithSym.mult) = true) :=
  And.intro
    (checkOrthogonalConstructorTRS_sound (by decide))
    (checkSigmaPrimeSeparated_sound (by decide))

/-- Pure-`Nat` positive strictly monotone algebra certifying termination of `unaryPlusMultTRS`. -/
def unaryPlusMultAlgebra : PosStrictNatAlgebra UnaryArithSym where
  interp
    | .zero => interpConst 1
    | .succ => interpUnary (fun x => x + 1)
    | .plus => interpBinary (fun x y => 2 * x + y + 1)
    | .mult => interpBinary (fun x y => 2 ^ (2 * x) * (y + 1))
  pos := by
    intro f xs hxs
    cases f with
    | zero => exact interpConst_pos (Nat.le_refl 1) xs
    | succ => exact interpUnary_pos (fun _ _ => by omega) xs hxs
    | plus => exact interpBinary_pos (fun _ _ _ _ => by omega) xs hxs
    | mult =>
      refine interpBinary_pos (fun a b _ _ => ?_) xs hxs
      have hpow : 1 <= 2 ^ (2 * a) := Nat.one_le_two_pow
      have hb : 1 <= b + 1 := Nat.succ_le_succ (Nat.zero_le b)
      exact Nat.le_trans hpow (Nat.le_mul_of_pos_right _ hb)
  strictMono := by
    intro f l r a b hl hr ha1 hlt
    cases f with
    | zero => exact interpConst_strictMono 1 l r a b hlt
    | succ =>
      exact interpUnary_strictMono (fun x => x + 1) (fun _ _ _ h => by omega) l r a b ha1 hlt
    | plus =>
      exact interpBinary_strictMono (fun x y => 2 * x + y + 1)
        (fun _ _ _ _ _ h => by omega) (fun _ _ _ _ _ h => by omega) l r a b hl hr ha1 hlt
    | mult =>
      refine interpBinary_strictMono (fun x y => 2 ^ (2 * x) * (y + 1)) ?_ ?_ l r a b hl hr ha1 hlt
      . intro x1 x2 y _ _ hxy
        have hpow_lt : 2 ^ (2 * x1) < 2 ^ (2 * x2) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        exact Nat.mul_lt_mul_of_pos_right hpow_lt (by omega)
      . intro x y1 y2 _ _ hy
        have hpow_pos : 0 < 2 ^ (2 * x) := Nat.two_pow_pos (2 * x)
        exact Nat.mul_lt_mul_of_pos_left (by omega) hpow_pos

/-- Termination of `unaryPlusMultTRS` on all open and ground terms via pure-`Nat` algebra. -/
theorem unaryPlusMult_terminating : Noetherian (Step unaryPlusMultTRS) := by
  refine terminating_of_posStrictNatAlgebra unaryPlusMultAlgebra ?_
  intro rl hrl alpha halpha
  have ha0 : 1 <= alpha 0 := halpha 0
  have ha1 : 1 <= alpha 1 := halpha 1
  unfold unaryPlusMultTRS trsOfList unaryPlusMultRules unaryPlusRules at hrl
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl
  . simp only [evalPosNat, unaryPlusMultAlgebra, interpConst, interpBinary, List.map]; omega
  . simp only [evalPosNat, unaryPlusMultAlgebra, interpUnary, interpBinary, List.map]; omega
  . simp only [evalPosNat, unaryPlusMultAlgebra, interpConst, interpBinary, List.map]
    have h4 : 4 <= 2 ^ (2 * 1) := by decide
    have hmul : 4 * (alpha 0 + 1) <= 2 ^ (2 * 1) * (alpha 0 + 1) :=
      Nat.mul_le_mul_right _ h4
    omega
  . simp only [evalPosNat, unaryPlusMultAlgebra, interpUnary, interpBinary, List.map]
    have hpow_eq : 2 ^ (2 * (alpha 0 + 1)) = 4 * 2 ^ (2 * alpha 0) := by
      have h1 : 2 * (alpha 0 + 1) = 2 * alpha 0 + 2 := by omega
      rw [h1, Nat.pow_add]
      omega
    have hge4 : 4 <= 2 ^ (2 * alpha 0) := by
      have h2 : 2 <= 2 * alpha 0 := by omega
      have hp : 2 ^ 2 <= 2 ^ (2 * alpha 0) := Nat.pow_le_pow_right (by omega) h2
      omega
    rw [hpow_eq, Nat.mul_assoc]
    have hmul1 : 4 * (alpha 1 + 1) <= 2 ^ (2 * alpha 0) * (alpha 1 + 1) :=
      Nat.mul_le_mul_right _ hge4
    omega

/-- Every unary numeral `uNat k` contains no defined symbols of `unaryPlusMultTRS`. -/
theorem uNat_noDefinedSym (k : Nat) : termNoDefinedSym unaryPlusMultTRS (uNat k) := by
  induction k with
  | zero =>
    intro f hf hdef
    cases hf with
    | root =>
      have h := (isDefBool_eq_true_iff unaryPlusMultRules .zero).mpr hdef
      revert h; decide
    | arg hmem _ => cases hmem
  | succ k ih =>
    intro f hf hdef
    cases hf with
    | root =>
      have h := (isDefBool_eq_true_iff unaryPlusMultRules .succ).mpr hdef
      revert h; decide
    | arg hmem hsub =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      exact ih f hsub hdef

/-- Every unary numeral `uNat k` is a normal form of `unaryPlusMultTRS`. -/
theorem uNat_isNormalForm (k : Nat) : IsNormalForm (Step unaryPlusMultTRS) (uNat k) :=
  isNormalForm_of_noDefinedSym unaryPlusMult_theorem3_hypotheses.1.1 (uNat_noDefinedSym k)

/-- Exact `(m + 1)`-step derivation `plus(s^m(0), s^n(0)) ->^{m+1} s^{m+n}(0)`. -/
theorem unaryPlusMult_plus_steps (m n : Nat) :
    HasNormalFormOfLen (Step unaryPlusMultTRS)
      (.app .plus [uNat m, uNat n]) (uNat (m + n)) (m + 1) := by
  refine And.intro ?_ (uNat_isNormalForm (m + n))
  induction m with
  | zero =>
    rw [Nat.zero_add]
    refine StepsN.single (Exists.intro (Rule.mk (.app .plus [.app .zero [], .var 0]) (.var 0))
      (Exists.intro .hole (Exists.intro (fun _ => uNat n) ?_)))
    exact And.intro (by simp [unaryPlusMultTRS, trsOfList, unaryPlusMultRules, unaryPlusRules])
      (And.intro (by simp [Ctx.fill, uNat]) (by simp [Ctx.fill]))
  | succ m ih =>
    have hstep1 : Step unaryPlusMultTRS
        (.app .plus [uNat (m + 1), uNat n])
        (.app .succ [.app .plus [uNat m, uNat n]]) := by
      refine Exists.intro (Rule.mk (.app .plus [.app .succ [.var 0], .var 1])
        (.app .succ [.app .plus [.var 0, .var 1]]))
        (Exists.intro .hole (Exists.intro (fun i => if i = 0 then uNat m else uNat n) ?_))
      exact And.intro (by simp [unaryPlusMultTRS, trsOfList, unaryPlusMultRules, unaryPlusRules])
        (And.intro (by simp [Ctx.fill, uNat]) (by simp [Ctx.fill]))
    have hrest := stepsN_step_ctx (Ctx.app .succ [] .hole []) ih
    have heq : uNat (m + 1 + n) = .app .succ [uNat (m + n)] := by
      rw [Nat.succ_add]; rfl
    rw [heq]
    exact StepsN.succ hstep1 hrest

/-- Closed-form step count `1 + 2 * m + n * (m * (m - 1) / 2)` for unary multiplication. -/
def unaryMultStepCount (m n : Nat) : Nat :=
  1 + 2 * m + n * (m * (m - 1) / 2)

/-- Recurrence identity for `unaryMultStepCount`. -/
theorem unaryMultStepCount_succ (m n : Nat) :
    unaryMultStepCount (m + 1) n = unaryMultStepCount m n + 2 + m * n := by
  unfold unaryMultStepCount
  have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
    cases m with
    | zero => rfl
    | succ k =>
      have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add]
        omega
      rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by omega)]
  rw [Nat.add_sub_cancel, htri, Nat.mul_add, Nat.mul_add]
  have hcomm : n * m = m * n := Nat.mul_comm n m
  rw [hcomm]
  omega

/-- Exact derivation `mult(s^m(0), s^n(0)) ->^{unaryMultStepCount m n} s^{m*n}(0)`. -/
theorem unaryPlusMult_mult_steps (m n : Nat) :
    HasNormalFormOfLen (Step unaryPlusMultTRS)
      (.app .mult [uNat m, uNat n]) (uNat (m * n)) (unaryMultStepCount m n) := by
  refine And.intro ?_ (uNat_isNormalForm (m * n))
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    have hlen : unaryMultStepCount 0 n = 1 := by simp [unaryMultStepCount]
    rw [hlen]
    refine StepsN.single (Exists.intro (Rule.mk (.app .mult [.app .zero [], .var 0]) (.app .zero []))
      (Exists.intro .hole (Exists.intro (fun _ => uNat n) ?_)))
    exact And.intro (by simp [unaryPlusMultTRS, trsOfList, unaryPlusMultRules, unaryPlusRules])
      (And.intro (by simp [Ctx.fill, uNat]) (by simp [Ctx.fill, uNat]))
  | succ m ih =>
    have hstep1 : Step unaryPlusMultTRS
        (.app .mult [uNat (m + 1), uNat n])
        (.app .plus [.app .mult [uNat m, uNat n], uNat n]) := by
      refine Exists.intro (Rule.mk (.app .mult [.app .succ [.var 0], .var 1])
        (.app .plus [.app .mult [.var 0, .var 1], .var 1]))
        (Exists.intro .hole (Exists.intro (fun i => if i = 0 then uNat m else uNat n) ?_))
      exact And.intro (by simp [unaryPlusMultTRS, trsOfList, unaryPlusMultRules, unaryPlusRules])
        (And.intro (by simp [Ctx.fill, uNat]) (by simp [Ctx.fill]))
    have hmid := stepsN_step_ctx (Ctx.app .plus [] .hole [uNat n]) ih
    have hplus := (unaryPlusMult_plus_steps (m * n) n).1
    have hcomb : StepsN (Step unaryPlusMultTRS) (1 + unaryMultStepCount m n + (m * n + 1))
        (.app .mult [uNat (m + 1), uNat n]) (uNat (m * n + n)) := by
      have h12 : StepsN (Step unaryPlusMultTRS) (1 + unaryMultStepCount m n)
          (.app .mult [uNat (m + 1), uNat n]) (.app .plus [uNat (m * n), uNat n]) := by
        rw [Nat.add_comm]
        exact StepsN.succ hstep1 hmid
      exact StepsN.trans h12 hplus
    have hcount : 1 + unaryMultStepCount m n + (m * n + 1) = unaryMultStepCount (m + 1) n := by
      rw [unaryMultStepCount_succ]; omega
    have hmul : m * n + n = (m + 1) * n := by rw [Nat.succ_mul]
    rw [hcount, hmul] at hcomb
    exact hcomb

/-- **Unary Multiplication Strategy Independence (Zantema 2012, p. 72):**
Every reduction of the basic term `mult(s^m(0), s^n(0))` to normal form reaches `s^{m*n}(0)`
in exactly `1 + 2 * m + n * (m * (m - 1) / 2)` steps. -/
theorem unaryPlusMult_mult_exact_all_strategies (m n : Nat) :
    IsBasic unaryPlusMultTRS (.app .mult [uNat m, uNat n]) /\
      forall nf k,
        HasNormalFormOfLen (Step unaryPlusMultTRS) (.app .mult [uNat m, uNat n]) nf k ->
          nf = uNat (m * n) /\ k = unaryMultStepCount m n := by
  have hbas : IsBasic unaryPlusMultTRS (.app .mult [uNat m, uNat n]) := by
    refine And.intro ?_ ?_
    . exact (isDefBool_eq_true_iff unaryPlusMultRules .mult).mp (by decide)
    . intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      cases ha with
      | inl h => rw [h]; exact uNat_noDefinedSym m
      | inr h => rw [h]; exact uNat_noDefinedSym n
  refine And.intro hbas (fun nf k hnf => ?_)
  have hthm3 := theorem3_strategy_independent_basic
    unaryPlusMult_theorem3_hypotheses.1 unaryPlusMult_theorem3_hypotheses.2 hbas
  exact hthm3.1 nf (uNat (m * n)) k (unaryMultStepCount m n) hnf (unaryPlusMult_mult_steps m n)

/-- **Non-Basic Contrast Witness (Zantema 2012, p. 71):**
`mult(0, plus(0, 0))` is not basic and reduces to normal form `0` in both 1 step and 2 steps. -/
theorem unaryPlusMult_nonbasic_separation :
    let t : Term UnaryArithSym Nat := .app .mult [.app .zero [], .app .plus [.app .zero [], .app .zero []]]
    Not (IsBasic unaryPlusMultTRS t) /\
      HasNormalFormOfLen (Step unaryPlusMultTRS) t (.app .zero []) 1 /\
      HasNormalFormOfLen (Step unaryPlusMultTRS) t (.app .zero []) 2 /\
      Not (UniformReductionLength (Step unaryPlusMultTRS) t) := by
  intro t
  have hnf0 : IsNormalForm (Step unaryPlusMultTRS) (.app .zero []) := uNat_isNormalForm 0
  have hnotbas : Not (IsBasic unaryPlusMultTRS t) := by
    intro hbas
    have hno := hbas.2 (.app .plus [.app .zero [], .app .zero []]) (by simp)
    have hdef : IsDefinedSym unaryPlusMultTRS .plus :=
      (isDefBool_eq_true_iff unaryPlusMultRules .plus).mp (by decide)
    exact hno .plus (Term.HasFun.root _) hdef
  have h1 : HasNormalFormOfLen (Step unaryPlusMultTRS) t (.app .zero []) 1 := by
    refine And.intro (StepsN.single ?_) hnf0
    refine Exists.intro (Rule.mk (.app .mult [.app .zero [], .var 0]) (.app .zero []))
      (Exists.intro .hole (Exists.intro (fun _ => .app .plus [.app .zero [], .app .zero []]) ?_))
    exact And.intro (by simp [unaryPlusMultTRS, trsOfList, unaryPlusMultRules, unaryPlusRules])
      (And.intro (by simp [Ctx.fill, t]) (by simp [Ctx.fill]))
  have h2 : HasNormalFormOfLen (Step unaryPlusMultTRS) t (.app .zero []) 2 := by
    have hs1 : Step unaryPlusMultTRS t (.app .mult [.app .zero [], .app .zero []]) := by
      refine Exists.intro (Rule.mk (.app .plus [.app .zero [], .var 0]) (.var 0))
        (Exists.intro (.app .mult [.app .zero []] .hole []) (Exists.intro (fun _ => .app .zero []) ?_))
      exact And.intro (by simp [unaryPlusMultTRS, trsOfList, unaryPlusMultRules, unaryPlusRules])
        (And.intro (by simp [Ctx.fill, t]) (by simp [Ctx.fill]))
    have hs2 : Step unaryPlusMultTRS (.app .mult [.app .zero [], .app .zero []]) (.app .zero []) := by
      refine Exists.intro (Rule.mk (.app .mult [.app .zero [], .var 0]) (.app .zero []))
        (Exists.intro .hole (Exists.intro (fun _ => .app .zero []) ?_))
      exact And.intro (by simp [unaryPlusMultTRS, trsOfList, unaryPlusMultRules, unaryPlusRules])
        (And.intro (by simp [Ctx.fill]) (by simp [Ctx.fill]))
    exact And.intro (StepsN.succ hs1 (StepsN.single hs2)) hnf0
  have hnotunif : Not (UniformReductionLength (Step unaryPlusMultTRS) t) := by
    intro hu
    have heq := hu _ _ 1 2 h1 h2
    omega
  exact And.intro hnotbas (And.intro h1 (And.intro h2 hnotunif))

/-- Signature for unary Fibonacci (`0, s, plus, fib`). -/
inductive UnaryFibSym : Type where
  -- Constant `0`.
  | zero : UnaryFibSym
  -- Unary successor `s`.
  | succ : UnaryFibSym
  -- Binary addition `plus`.
  | plus : UnaryFibSym
  -- Unary Fibonacci function `fib`.
  | fib : UnaryFibSym
  deriving DecidableEq

/-- Unary numeral constructor `s^n(0)` over `UnaryFibSym`. -/
def uFibNat : Nat -> Term UnaryFibSym Nat
  | 0 => .app .zero []
  | n + 1 => .app .succ [uFibNat n]

/-- Standard natural-number Fibonacci sequence `0, 1, 1, 2, 3, 5, ...`. -/
def natFib : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => natFib n + natFib (n + 1)

/-- Rules for unary Fibonacci (Zantema 2012, Section 2, p. 72). -/
def unaryFibRules : List (Rule UnaryFibSym Nat) :=
  [ Rule.mk (.app .plus [.app .zero [], .var 0]) (.var 0),
    Rule.mk (.app .plus [.app .succ [.var 0], .var 1])
      (.app .succ [.app .plus [.var 0, .var 1]]),
    Rule.mk (.app .fib [.app .zero []]) (.app .zero []),
    Rule.mk (.app .fib [.app .succ [.app .zero []]]) (.app .succ [.app .zero []]),
    Rule.mk (.app .fib [.app .succ [.app .succ [.var 0]]])
      (.app .plus [.app .fib [.var 0], .app .fib [.app .succ [.var 0]]]) ]

/-- Unary Fibonacci TRS. -/
def unaryFibTRS : TRS UnaryFibSym Nat := trsOfList unaryFibRules

/-- Pure-`Nat` positive strictly monotone algebra certifying termination of `unaryFibTRS`. -/
def unaryFibAlgebra : PosStrictNatAlgebra UnaryFibSym where
  interp
    | .zero => interpConst 1
    | .succ => interpUnary (fun x => x + 1)
    | .plus => interpBinary (fun x y => 2 * x + y + 1)
    | .fib => interpUnary (fun x => 2 ^ (2 * x))
  pos := by
    intro f xs hxs
    cases f with
    | zero => exact interpConst_pos (Nat.le_refl 1) xs
    | succ => exact interpUnary_pos (fun _ _ => by omega) xs hxs
    | plus => exact interpBinary_pos (fun _ _ _ _ => by omega) xs hxs
    | fib => exact interpUnary_pos (fun _ _ => Nat.one_le_two_pow) xs hxs
  strictMono := by
    intro f l r a b hl hr ha1 hlt
    cases f with
    | zero => exact interpConst_strictMono 1 l r a b hlt
    | succ =>
      exact interpUnary_strictMono (fun x => x + 1) (fun _ _ _ h => by omega) l r a b ha1 hlt
    | plus =>
      exact interpBinary_strictMono (fun x y => 2 * x + y + 1)
        (fun _ _ _ _ _ h => by omega) (fun _ _ _ _ _ h => by omega) l r a b hl hr ha1 hlt
    | fib =>
      exact interpUnary_strictMono (fun x => 2 ^ (2 * x))
        (fun _ _ _ h => Nat.pow_lt_pow_right (by omega) (by omega)) l r a b ha1 hlt

/-- Unary Fibonacci satisfies Theorem 3 with `S' = {fib}`, is terminating on all terms,
computes `natFib k`, and has strategy-independent reduction length for every `fib(s^k(0))`. -/
theorem unaryFib_theorem3_and_correctness :
    IsOrthogonal unaryFibTRS /\
      SigmaPrimeSeparated unaryFibTRS (fun f => decide (f = UnaryFibSym.fib) = true) /\
      Noetherian (Step unaryFibTRS) /\
      (forall k, HasNormalForm (Step unaryFibTRS) (.app .fib [uFibNat k]) (uFibNat (natFib k)) /\
        UniformReductionLength (Step unaryFibTRS) (.app .fib [uFibNat k])) := by
  have horth : IsOrthogonal unaryFibTRS := checkOrthogonalConstructorTRS_sound (by decide)
  have hsep : SigmaPrimeSeparated unaryFibTRS (fun f => decide (f = UnaryFibSym.fib) = true) :=
    checkSigmaPrimeSeparated_sound (by decide)
  have hterm : Noetherian (Step unaryFibTRS) := by
    refine terminating_of_posStrictNatAlgebra unaryFibAlgebra ?_
    intro rl hrl alpha _
    simp only [unaryFibTRS, trsOfList, unaryFibRules, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl | rfl | rfl
    . simp only [evalPosNat, unaryFibAlgebra, interpConst, interpBinary, List.map]; omega
    . simp only [evalPosNat, unaryFibAlgebra, interpUnary, interpBinary, List.map]; omega
    . simp only [evalPosNat, unaryFibAlgebra, interpConst, interpUnary, List.map]; decide
    . simp only [evalPosNat, unaryFibAlgebra, interpConst, interpUnary, List.map]; decide
    . simp only [evalPosNat, unaryFibAlgebra, interpUnary, interpBinary, List.map]
      have h1 : 2 ^ (2 * (alpha 0 + 1 + 1)) = 16 * 2 ^ (2 * alpha 0) := by
        have he : 2 * (alpha 0 + 1 + 1) = 2 * alpha 0 + 4 := by omega
        rw [he, Nat.pow_add]; omega
      have h2 : 2 ^ (2 * (alpha 0 + 1)) = 4 * 2 ^ (2 * alpha 0) := by
        have he : 2 * (alpha 0 + 1) = 2 * alpha 0 + 2 := by omega
        rw [he, Nat.pow_add]; omega
      have hpos : 1 <= 2 ^ (2 * alpha 0) := Nat.one_le_two_pow
      rw [h1, h2]
      omega
  have huNo : forall k, termNoDefinedSym unaryFibTRS (uFibNat k) := by
    intro k
    induction k with
    | zero =>
      intro f hf hdef
      cases hf with
      | root =>
        have h := (isDefBool_eq_true_iff unaryFibRules .zero).mpr hdef
        revert h; decide
      | arg hm _ => cases hm
    | succ k ih =>
      intro f hf hdef
      cases hf with
      | root =>
        have h := (isDefBool_eq_true_iff unaryFibRules .succ).mpr hdef
        revert h; decide
      | arg hm hsub =>
        simp only [List.mem_singleton] at hm; subst hm; exact ih f hsub hdef
  have hplus_red : forall a b, RedStar (Step unaryFibTRS)
      (.app .plus [uFibNat a, uFibNat b]) (uFibNat (a + b)) := by
    intro a b
    induction a with
    | zero =>
      rw [Nat.zero_add]
      refine RedStar.single (Exists.intro (Rule.mk (.app .plus [.app .zero [], .var 0]) (.var 0))
        (Exists.intro .hole (Exists.intro (fun _ => uFibNat b) ?_)))
      exact And.intro (by simp [unaryFibTRS, trsOfList, unaryFibRules])
        (And.intro (by simp [Ctx.fill, uFibNat]) (by simp [Ctx.fill]))
    | succ a ih =>
      have hs : Step unaryFibTRS (.app .plus [uFibNat (a + 1), uFibNat b])
          (.app .succ [.app .plus [uFibNat a, uFibNat b]]) := by
        refine Exists.intro (Rule.mk (.app .plus [.app .succ [.var 0], .var 1])
          (.app .succ [.app .plus [.var 0, .var 1]]))
          (Exists.intro .hole (Exists.intro (fun i => if i = 0 then uFibNat a else uFibNat b) ?_))
        exact And.intro (by simp [unaryFibTRS, trsOfList, unaryFibRules])
          (And.intro (by simp [Ctx.fill, uFibNat]) (by simp [Ctx.fill]))
      have heq : uFibNat (a + 1 + b) = .app .succ [uFibNat (a + b)] := by rw [Nat.succ_add]; rfl
      rw [heq]
      exact RedStar.trans (RedStar.single hs)
        (RedStar.step_ctx (Ctx.app UnaryFibSym.succ [] .hole []) ih)
  have hfib_red : forall k, RedStar (Step unaryFibTRS) (.app .fib [uFibNat k]) (uFibNat (natFib k)) := by
    intro k
    have hstrong : forall n, forall m, m <= n ->
        RedStar (Step unaryFibTRS) (.app .fib [uFibNat m]) (uFibNat (natFib m)) := by
      intro n
      induction n with
      | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        subst hm0
        refine RedStar.single (Exists.intro (Rule.mk (.app .fib [.app .zero []]) (.app .zero []))
          (Exists.intro .hole (Exists.intro Term.var ?_)))
        exact And.intro (by simp [unaryFibTRS, trsOfList, unaryFibRules])
          (And.intro (by simp [Ctx.fill, uFibNat]) (by simp [Ctx.fill, natFib, uFibNat]))
      | succ n ih =>
        intro m hm
        cases m with
        | zero => exact ih 0 (Nat.zero_le n)
        | succ m' =>
          cases m' with
          | zero =>
            refine RedStar.single (Exists.intro
              (Rule.mk (.app .fib [.app .succ [.app .zero []]]) (.app .succ [.app .zero []]))
              (Exists.intro .hole (Exists.intro Term.var ?_)))
            exact And.intro (by simp [unaryFibTRS, trsOfList, unaryFibRules])
              (And.intro (by simp [Ctx.fill, uFibNat]) (by simp [Ctx.fill, natFib, uFibNat]))
          | succ k' =>
            have hs : Step unaryFibTRS (.app .fib [uFibNat (k' + 2)])
                (.app .plus [.app .fib [uFibNat k'], .app .fib [uFibNat (k' + 1)]]) := by
              refine Exists.intro (Rule.mk (.app .fib [.app .succ [.app .succ [.var 0]]])
                (.app .plus [.app .fib [.var 0], .app .fib [.app .succ [.var 0]]]))
                (Exists.intro .hole (Exists.intro (fun _ => uFibNat k') ?_))
              exact And.intro (by simp [unaryFibTRS, trsOfList, unaryFibRules])
                (And.intro (by simp [Ctx.fill, uFibNat]) (by simp [Ctx.fill, uFibNat]))
            have hr1 := RedStar.step_ctx (Ctx.app .plus [] .hole [.app .fib [uFibNat (k' + 1)]])
              (ih k' (by omega))
            have hr2 := RedStar.step_ctx (Ctx.app .plus [uFibNat (natFib k')] .hole [])
              (ih (k' + 1) (by omega))
            exact RedStar.trans (RedStar.single hs) (RedStar.trans hr1 (RedStar.trans hr2
              (hplus_red (natFib k') (natFib (k' + 1)))))
    exact hstrong k k (Nat.le_refl k)
  refine And.intro horth (And.intro hsep (And.intro hterm (fun k => ?_)))
  have hbas : IsBasic unaryFibTRS (.app .fib [uFibNat k]) := by
    refine And.intro ((isDefBool_eq_true_iff unaryFibRules .fib).mp (by decide)) ?_
    intro a ha
    simp only [List.mem_singleton] at ha
    rw [ha]
    exact huNo k
  exact And.intro
    (And.intro (hfib_red k) (isNormalForm_of_noDefinedSym horth.1 (huNo (natFib k))))
    (theorem3_strategy_independent_basic horth hsep hbas).2.1

/-- Signature for unary factorial (`0, s, plus, mult, fact`). -/
inductive UnaryFactSym : Type where
  -- Constant `0`.
  | zero : UnaryFactSym
  -- Unary successor `s`.
  | succ : UnaryFactSym
  -- Binary addition `plus`.
  | plus : UnaryFactSym
  -- Binary multiplication `mult`.
  | mult : UnaryFactSym
  -- Unary factorial `fact`.
  | fact : UnaryFactSym
  deriving DecidableEq

/-- Rules for unary factorial (Zantema 2012, Section 2, pp. 72-73). -/
def unaryFactRules : List (Rule UnaryFactSym Nat) :=
  [ Rule.mk (.app .plus [.app .zero [], .var 0]) (.var 0),
    Rule.mk (.app .plus [.app .succ [.var 0], .var 1])
      (.app .succ [.app .plus [.var 0, .var 1]]),
    Rule.mk (.app .mult [.app .zero [], .var 0]) (.app .zero []),
    Rule.mk (.app .mult [.app .succ [.var 0], .var 1])
      (.app .plus [.app .mult [.var 0, .var 1], .var 1]),
    Rule.mk (.app .fact [.app .zero []]) (.app .succ [.app .zero []]),
    Rule.mk (.app .fact [.app .succ [.var 0]])
      (.app .mult [.app .succ [.var 0], .app .fact [.var 0]]) ]

/-- Unary factorial TRS. -/
def unaryFactTRS : TRS UnaryFactSym Nat := trsOfList unaryFactRules

/-- **Factorial Negative Witness (Zantema 2012, pp. 72-73):**
`fact(s(0))` is a basic term admitting normal-form reductions to `s(0)` of BOTH length 5
and length 6, and no subset `S'` satisfies `SigmaPrimeSeparated unaryFactTRS S'`. -/
theorem unaryFact_basic_two_lengths_and_no_sigmaPrime :
    let t0 : Term UnaryFactSym Nat := .app .fact [.app .succ [.app .zero []]]
    let nf : Term UnaryFactSym Nat := .app .succ [.app .zero []]
    IsOrthogonal unaryFactTRS /\
      IsBasic unaryFactTRS t0 /\
      HasNormalFormOfLen (Step unaryFactTRS) t0 nf 5 /\
      HasNormalFormOfLen (Step unaryFactTRS) t0 nf 6 /\
      Not (UniformReductionLength (Step unaryFactTRS) t0) /\
      Not (exists S', SigmaPrimeSeparated unaryFactTRS S') := by
  intro t0 nf
  have horth : IsOrthogonal unaryFactTRS := checkOrthogonalConstructorTRS_sound (by decide)
  have hno_nf : termNoDefinedSym unaryFactTRS nf := by
    intro f hf hdef
    have hd := (isDefBool_eq_true_iff unaryFactRules f).mpr hdef
    dsimp only [nf] at hf
    cases hf with
    | root => revert hd; decide
    | arg hm hsub =>
      simp only [List.mem_singleton] at hm; subst hm
      cases hsub with
      | root => revert hd; decide
      | arg hm2 _ => cases hm2
  have hnf : IsNormalForm (Step unaryFactTRS) nf := isNormalForm_of_noDefinedSym horth.1 hno_nf
  have hbas : IsBasic unaryFactTRS t0 := by
    refine And.intro ((isDefBool_eq_true_iff unaryFactRules .fact).mp (by decide)) ?_
    intro a ha
    simp only [List.mem_singleton] at ha
    rw [ha]
    exact hno_nf
  let z : Term UnaryFactSym Nat := .app .zero []
  let f0 : Term UnaryFactSym Nat := .app .fact [z]
  have hs1 : Step unaryFactTRS t0 (.app .mult [nf, f0]) :=
    Exists.intro (Rule.mk (.app .fact [.app .succ [.var 0]])
      (.app .mult [.app .succ [.var 0], .app .fact [.var 0]]))
      (Exists.intro .hole (Exists.intro (fun _ => z)
        (And.intro (by simp [unaryFactTRS, trsOfList, unaryFactRules])
          (And.intro (by simp [Ctx.fill, t0, z]) (by simp [Ctx.fill, nf, f0, z])))))
  have hs2 : Step unaryFactTRS (.app .mult [nf, f0]) (.app .plus [.app .mult [z, f0], f0]) :=
    Exists.intro (Rule.mk (.app .mult [.app .succ [.var 0], .var 1])
      (.app .plus [.app .mult [.var 0, .var 1], .var 1]))
      (Exists.intro .hole (Exists.intro (fun i => if i = 0 then z else f0)
        (And.intro (by simp [unaryFactTRS, trsOfList, unaryFactRules])
          (And.intro (by simp [Ctx.fill, nf, z]) (by simp [Ctx.fill])))))
  have hs3a : Step unaryFactTRS (.app .plus [.app .mult [z, f0], f0]) (.app .plus [z, f0]) :=
    Exists.intro (Rule.mk (.app .mult [.app .zero [], .var 0]) (.app .zero []))
      (Exists.intro (.app .plus [] .hole [f0]) (Exists.intro (fun _ => f0)
        (And.intro (by simp [unaryFactTRS, trsOfList, unaryFactRules])
          (And.intro (by simp [Ctx.fill, z]) (by simp [Ctx.fill, z])))))
  have hs3b : Step unaryFactTRS (.app .plus [.app .mult [z, f0], f0])
      (.app .plus [.app .mult [z, nf], f0]) :=
    Exists.intro (Rule.mk (.app .fact [.app .zero []]) (.app .succ [.app .zero []]))
      (Exists.intro (.app .plus [] (.app .mult [z] .hole []) [f0]) (Exists.intro Term.var
        (And.intro (by simp [unaryFactTRS, trsOfList, unaryFactRules])
          (And.intro (by simp [Ctx.fill, f0, z]) (by simp [Ctx.fill, nf])))))
  have hs4b : Step unaryFactTRS (.app .plus [.app .mult [z, nf], f0]) (.app .plus [z, f0]) :=
    Exists.intro (Rule.mk (.app .mult [.app .zero [], .var 0]) (.app .zero []))
      (Exists.intro (.app .plus [] .hole [f0]) (Exists.intro (fun _ => nf)
        (And.intro (by simp [unaryFactTRS, trsOfList, unaryFactRules])
          (And.intro (by simp [Ctx.fill, z]) (by simp [Ctx.fill, z])))))
  have hs4 : Step unaryFactTRS (.app .plus [z, f0]) f0 :=
    Exists.intro (Rule.mk (.app .plus [.app .zero [], .var 0]) (.var 0))
      (Exists.intro .hole (Exists.intro (fun _ => f0)
        (And.intro (by simp [unaryFactTRS, trsOfList, unaryFactRules])
          (And.intro (by simp [Ctx.fill, z]) (by simp [Ctx.fill])))))
  have hs5 : Step unaryFactTRS f0 nf :=
    Exists.intro (Rule.mk (.app .fact [.app .zero []]) (.app .succ [.app .zero []]))
      (Exists.intro .hole (Exists.intro Term.var
        (And.intro (by simp [unaryFactTRS, trsOfList, unaryFactRules])
          (And.intro (by simp [Ctx.fill, f0, z]) (by simp [Ctx.fill, nf])))))
  have hlen5 : HasNormalFormOfLen (Step unaryFactTRS) t0 nf 5 :=
    And.intro (StepsN.succ hs1 (StepsN.succ hs2 (StepsN.succ hs3a (StepsN.succ hs4 (StepsN.single hs5))))) hnf
  have hlen6 : HasNormalFormOfLen (Step unaryFactTRS) t0 nf 6 :=
    And.intro (StepsN.succ hs1 (StepsN.succ hs2 (StepsN.succ hs3b
      (StepsN.succ hs4b (StepsN.succ hs4 (StepsN.single hs5)))))) hnf
  have hnotunif : Not (UniformReductionLength (Step unaryFactTRS) t0) := by
    intro hu
    have heq := hu _ _ 5 6 hlen5 hlen6
    omega
  have hnoS : Not (exists S', SigmaPrimeSeparated unaryFactTRS S') := by
    intro hex
    cases hex with
    | intro S' hsep =>
      exact hnotunif (theorem3_strategy_independent_basic horth hsep hbas).2.1
  exact And.intro horth (And.intro hbas (And.intro hlen5 (And.intro hlen6
    (And.intro hnotunif hnoS))))

/-- Signature for Zantema's converse counterexample (p. 73): `0, s, f, g`. -/
inductive ConverseSym : Type where
  -- Constant `0`.
  | zero : ConverseSym
  -- Unary successor `s`.
  | succ : ConverseSym
  -- Defined symbol `f`.
  | f : ConverseSym
  -- Defined symbol `g`.
  | g : ConverseSym
  deriving DecidableEq

/-- Rules for the p. 73 converse counterexample: `f(0) -> 0, f(s(x)) -> s(0), g(x) -> f(f(x))`. -/
def converseRules : List (Rule ConverseSym Nat) :=
  [ Rule.mk (.app .f [.app .zero []]) (.app .zero []),
    Rule.mk (.app .f [.app .succ [.var 0]]) (.app .succ [.app .zero []]),
    Rule.mk (.app .g [.var 0]) (.app .f [.app .f [.var 0]]) ]

/-- Converse counterexample TRS. -/
def converseTRS : TRS ConverseSym Nat := trsOfList converseRules

/-- Standard arity function for `ConverseSym`. -/
def converseArity : ConverseSym -> Nat
  | .zero => 0
  | .succ => 1
  | .f => 1
  | .g => 1

/-- Pure-`Nat` positive strictly monotone algebra certifying termination of `converseTRS`. -/
def converseAlgebra : PosStrictNatAlgebra ConverseSym where
  interp
    | .zero => interpConst 1
    | .succ => interpUnary (fun x => x + 1)
    | .f => interpUnary (fun x => x + 2)
    | .g => interpUnary (fun x => x + 5)
  pos := by
    intro sym xs hxs
    cases sym with
    | zero => exact interpConst_pos (Nat.le_refl 1) xs
    | succ => exact interpUnary_pos (fun _ _ => by omega) xs hxs
    | f => exact interpUnary_pos (fun _ _ => by omega) xs hxs
    | g => exact interpUnary_pos (fun _ _ => by omega) xs hxs
  strictMono := by
    intro sym l r a b _ _ ha1 hlt
    cases sym with
    | zero => exact interpConst_strictMono 1 l r a b hlt
    | succ =>
      exact interpUnary_strictMono (fun x => x + 1) (fun _ _ _ h => by omega) l r a b ha1 hlt
    | f =>
      exact interpUnary_strictMono (fun x => x + 2) (fun _ _ _ h => by omega) l r a b ha1 hlt
    | g =>
      exact interpUnary_strictMono (fun x => x + 5) (fun _ _ _ h => by omega) l r a b ha1 hlt

/-- Helper: in `converseTRS`, if `u` has no defined symbols, then `f(u)` has at most one
outgoing step, which immediately leads to `0` or `s(0)`. -/
theorem converse_step_from_f_clean {u v : Term ConverseSym Nat}
    (hu : termNoDefinedSym converseTRS u) (hstep : Step converseTRS (.app .f [u]) v) :
    (u = .app .zero [] /\ v = .app .zero []) \/
    (exists w, u = .app .succ [w] /\ v = .app .succ [.app .zero []]) := by
  have horth : IsOrthogonal converseTRS := checkOrthogonalConstructorTRS_sound (by decide)
  cases hstep with
  | intro rl h1 =>
    cases h1 with
    | intro c h1 =>
      cases h1 with
      | intro sigma h1 =>
        cases c with
        | hole =>
          simp only [Ctx.fill] at h1
          simp only [converseTRS, trsOfList, converseRules, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1.1 with rfl | rfl | rfl
          . simp only [Term.subst_app, List.map] at h1
            have hu0 : u = .app .zero [] := (List.cons.inj (Term.app.inj h1.2.1).2).1
            exact Or.inl (And.intro hu0 h1.2.2)
          . simp only [Term.subst_app, Term.subst_var, List.map] at h1
            have hus : u = .app .succ [sigma 0] := (List.cons.inj (Term.app.inj h1.2.1).2).1
            exact Or.inr (Exists.intro (sigma 0) (And.intro hus h1.2.2))
          . simp only [Term.subst_app] at h1
            cases (Term.app.inj h1.2.1).1
        | app sym l c' r =>
          simp only [Ctx.fill] at h1
          have hinj := Term.app.inj h1.2.1
          cases l with
          | nil =>
            cases r with
            | nil =>
              have hu_eq : u = c'.fill (rl.lhs.subst sigma) := (List.cons.inj hinj.2).1
              have hstep_u : Step converseTRS u (c'.fill (rl.rhs.subst sigma)) :=
                Exists.intro rl (Exists.intro c' (Exists.intro sigma (And.intro h1.1 (And.intro hu_eq rfl))))
              exact False.elim (isNormalForm_of_noDefinedSym horth.1 hu _ hstep_u)
            | cons _ _ =>
              have hlen := congrArg List.length hinj.2
              simp at hlen
          | cons _ _ =>
            have hlen := congrArg List.length hinj.2
            simp at hlen

/-- Helper: in `converseTRS`, if `u` has no defined symbols, then any step from `f(f(u))`
must reduce the inner `f(u)` to `0` or `s(0)`. -/
theorem converse_step_from_ff_clean {u v : Term ConverseSym Nat}
    (hu : termNoDefinedSym converseTRS u) (hstep : Step converseTRS (.app .f [.app .f [u]]) v) :
    (u = .app .zero [] /\ v = .app .f [.app .zero []]) \/
    (exists w, u = .app .succ [w] /\ v = .app .f [.app .succ [.app .zero []]]) := by
  cases hstep with
  | intro rl h1 =>
    cases h1 with
    | intro c h1 =>
      cases h1 with
      | intro sigma h1 =>
        cases c with
        | hole =>
          simp only [Ctx.fill] at h1
          simp only [converseTRS, trsOfList, converseRules, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1.1 with rfl | rfl | rfl
          . simp only [Term.subst_app, List.map] at h1
            have hc := (List.cons.inj (Term.app.inj h1.2.1).2).1
            cases (Term.app.inj hc).1
          . simp only [Term.subst_app, Term.subst_var, List.map] at h1
            have hc := (List.cons.inj (Term.app.inj h1.2.1).2).1
            cases (Term.app.inj hc).1
          . simp only [Term.subst_app] at h1
            cases (Term.app.inj h1.2.1).1
        | app sym l c' r =>
          simp only [Ctx.fill] at h1
          have hinj := Term.app.inj h1.2.1
          have hsym : ConverseSym.f = sym := hinj.1
          subst hsym
          cases l with
          | nil =>
            cases r with
            | nil =>
              have hfu : Term.app .f [u] = c'.fill (rl.lhs.subst sigma) := (List.cons.inj hinj.2).1
              have hinner : Step converseTRS (.app .f [u]) (c'.fill (rl.rhs.subst sigma)) :=
                Exists.intro rl (Exists.intro c' (Exists.intro sigma (And.intro h1.1 (And.intro hfu rfl))))
              cases converse_step_from_f_clean hu hinner with
              | inl h0 =>
                exact Or.inl (And.intro h0.1 (by rw [h1.2.2, h0.2]; rfl))
              | inr hs =>
                cases hs with
                | intro w hw =>
                  exact Or.inr (Exists.intro w (And.intro hw.1 (by rw [h1.2.2, hw.2]; rfl)))
            | cons _ _ =>
              have hlen := congrArg List.length hinj.2
              simp at hlen
          | cons _ _ =>
            have hlen := congrArg List.length hinj.2
            simp at hlen

/-- Closed deterministic invariant covering all basic terms of `converseTRS` and their reducts. -/
def ConverseBasicClosure (t : Term ConverseSym Nat) : Prop :=
  IsNormalForm (Step converseTRS) t \/
  (exists u, t = .app .f [u] /\ termNoDefinedSym converseTRS u) \/
  (exists u, t = .app .f [.app .f [u]] /\ termNoDefinedSym converseTRS u) \/
  (exists u, t = .app .g [u] /\ termNoDefinedSym converseTRS u)

/-- **Converse Counterexample (Zantema 2012, Section 2, p. 73):**
`converseTRS` (`f(0) -> 0, f(s(x)) -> s(0), g(x) -> f(f(x))`) is orthogonal, terminating,
exhaustive on well-arity ground constructor inputs, and every basic term has a unique
reduction to normal form of length `<= 3` (hence `UniformReductionLength`), yet NO subset
`S'` satisfies Theorem 3's `SigmaPrimeSeparated` condition. -/
theorem converse_counterexample_zantema12 :
    IsOrthogonal converseTRS /\
      Noetherian (Step converseTRS) /\
      (forall t, t.Ground -> t.WellArity converseArity ->
        IsNormalForm (Step converseTRS) t -> termNoDefinedSym converseTRS t) /\
      (forall t, IsBasic converseTRS t ->
        (exists nf k, k <= 3 /\ HasNormalFormOfLen (Step converseTRS) t nf k) /\
        UniformReductionLength (Step converseTRS) t) /\
      Not (exists S', SigmaPrimeSeparated converseTRS S') := by
  have horth : IsOrthogonal converseTRS := checkOrthogonalConstructorTRS_sound (by decide)
  have hterm : Noetherian (Step converseTRS) := by
    refine terminating_of_posStrictNatAlgebra converseAlgebra ?_
    intro rl hrl alpha _
    simp only [converseTRS, trsOfList, converseRules, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl | rfl
    . simp only [evalPosNat, converseAlgebra, interpConst, interpUnary, List.map]; omega
    . simp only [evalPosNat, converseAlgebra, interpConst, interpUnary, List.map]; omega
    . simp only [evalPosNat, converseAlgebra, interpUnary, List.map]; omega
  have hno0 : termNoDefinedSym converseTRS (Term.app ConverseSym.zero []) := by
    intro sym hf hdef
    have hd := (isDefBool_eq_true_iff converseRules sym).mpr hdef
    cases hf with
    | root => revert hd; decide
    | arg hm _ => cases hm
  have hno1 : termNoDefinedSym converseTRS (Term.app ConverseSym.succ [.app .zero []]) := by
    intro sym hf hdef
    have hd := (isDefBool_eq_true_iff converseRules sym).mpr hdef
    cases hf with
    | root => revert hd; decide
    | arg hm hs =>
      simp only [List.mem_singleton] at hm; subst hm
      exact hno0 sym hs hdef
  have hnf0 : IsNormalForm (Step converseTRS) (.app .zero []) :=
    isNormalForm_of_noDefinedSym horth.1 hno0
  have hnf1 : IsNormalForm (Step converseTRS) (.app .succ [.app .zero []]) :=
    isNormalForm_of_noDefinedSym horth.1 hno1
  have hstep_f0 : Step converseTRS (.app .f [.app .zero []]) (.app .zero []) :=
    Exists.intro (Rule.mk (.app .f [.app .zero []]) (.app .zero []))
      (Exists.intro .hole (Exists.intro Term.var
        (And.intro (by simp [converseTRS, trsOfList, converseRules])
          (And.intro (by simp [Ctx.fill]) (by simp [Ctx.fill])))))
  have hstep_fs : forall w, Step converseTRS (.app .f [.app .succ [w]]) (.app .succ [.app .zero []]) :=
    fun w => Exists.intro (Rule.mk (.app .f [.app .succ [.var 0]]) (.app .succ [.app .zero []]))
      (Exists.intro .hole (Exists.intro (fun _ => w)
        (And.intro (by simp [converseTRS, trsOfList, converseRules])
          (And.intro (by simp [Ctx.fill]) (by simp [Ctx.fill])))))
  have hstep_g : forall u, Step converseTRS (.app .g [u]) (.app .f [.app .f [u]]) :=
    fun u => Exists.intro (Rule.mk (.app .g [.var 0]) (.app .f [.app .f [.var 0]]))
      (Exists.intro .hole (Exists.intro (fun _ => u)
        (And.intro (by simp [converseTRS, trsOfList, converseRules])
          (And.intro (by simp [Ctx.fill]) (by simp [Ctx.fill])))))
  have hstep_g_only : forall u v, termNoDefinedSym converseTRS u ->
      Step converseTRS (.app .g [u]) v -> v = .app .f [.app .f [u]] := by
    intro u v hu hv
    cases hv with
    | intro rl h1 =>
      cases h1 with
      | intro c h1 =>
        cases h1 with
        | intro sigma h1 =>
          cases c with
          | hole =>
            simp only [Ctx.fill] at h1
            simp only [converseTRS, trsOfList, converseRules, List.mem_cons,
              List.not_mem_nil, or_false] at h1
            rcases h1.1 with rfl | rfl | rfl
            . simp only [Term.subst_app] at h1; cases (Term.app.inj h1.2.1).1
            . simp only [Term.subst_app] at h1; cases (Term.app.inj h1.2.1).1
            . simp only [Term.subst_app, Term.subst_var, List.map] at h1
              have hus : u = sigma 0 := (List.cons.inj (Term.app.inj h1.2.1).2).1
              rw [h1.2.2, <- hus]
          | app sym l c' r =>
            simp only [Ctx.fill] at h1
            have hinj := Term.app.inj h1.2.1
            have hmem : Membership.mem [u] (c'.fill (rl.lhs.subst sigma)) := by
              rw [hinj.2]; simp
            simp only [List.mem_singleton] at hmem
            exact False.elim (isNormalForm_of_noDefinedSym horth.1 hu
              (c'.fill (rl.rhs.subst sigma))
              (Exists.intro rl (Exists.intro c' (Exists.intro sigma
                (And.intro h1.1 (And.intro hmem.symm rfl))))))
  have hclosed : ClosedUnder (Step converseTRS) ConverseBasicClosure := by
    intro x y hx hxy
    cases hx with
    | inl hnf => exact False.elim (hnf y hxy)
    | inr hx1 =>
      cases hx1 with
      | inl hf =>
        cases hf with
        | intro u hu =>
          rw [hu.1] at hxy
          cases converse_step_from_f_clean hu.2 hxy with
          | inl h0 => rw [h0.2]; exact Or.inl hnf0
          | inr hs =>
            cases hs with | intro w hw => rw [hw.2]; exact Or.inl hnf1
      | inr hx2 =>
        cases hx2 with
        | inl hff =>
          cases hff with
          | intro u hu =>
            rw [hu.1] at hxy
            cases converse_step_from_ff_clean hu.2 hxy with
            | inl h0 => rw [h0.2]; exact Or.inr (Or.inl (Exists.intro _ (And.intro rfl hno0)))
            | inr hs =>
              cases hs with
              | intro w hw => rw [hw.2]; exact Or.inr (Or.inl (Exists.intro _ (And.intro rfl hno1)))
        | inr hg =>
          cases hg with
          | intro u hu =>
            rw [hu.1] at hxy
            rw [hstep_g_only u y hu.2 hxy]
            exact Or.inr (Or.inr (Or.inl (Exists.intro u (And.intro rfl hu.2))))
  have hdet : forall s u v, ConverseBasicClosure s -> Step converseTRS s u ->
      Step converseTRS s v -> Ne u v -> exists w, Step converseTRS u w /\ Step converseTRS v w := by
    intro s u v hs hsu hsv hne
    apply False.elim
    apply hne
    cases hs with
    | inl hnf => exact False.elim (hnf u hsu)
    | inr hs1 =>
      cases hs1 with
      | inl hf =>
        cases hf with
        | intro a ha =>
          rw [ha.1] at hsu hsv
          cases converse_step_from_f_clean ha.2 hsu with
          | inl h1 =>
            cases converse_step_from_f_clean ha.2 hsv with
            | inl h2 => rw [h1.2, h2.2]
            | inr h2 => cases h2 with | intro w hw => rw [h1.1] at hw; cases hw.1
          | inr h1 =>
            cases h1 with
            | intro w1 hw1 =>
              cases converse_step_from_f_clean ha.2 hsv with
              | inl h2 => rw [h2.1] at hw1; cases hw1.1
              | inr h2 => cases h2 with | intro w2 hw2 => rw [hw1.2, hw2.2]
      | inr hs2 =>
        cases hs2 with
        | inl hff =>
          cases hff with
          | intro a ha =>
            rw [ha.1] at hsu hsv
            cases converse_step_from_ff_clean ha.2 hsu with
            | inl h1 =>
              cases converse_step_from_ff_clean ha.2 hsv with
              | inl h2 => rw [h1.2, h2.2]
              | inr h2 => cases h2 with | intro w hw => rw [h1.1] at hw; cases hw.1
            | inr h1 =>
              cases h1 with
              | intro w1 hw1 =>
                cases converse_step_from_ff_clean ha.2 hsv with
                | inl h2 => rw [h2.1] at hw1; cases hw1.1
                | inr h2 => cases h2 with | intro w2 hw2 => rw [hw1.2, hw2.2]
        | inr hg =>
          cases hg with
          | intro a ha =>
            rw [ha.1] at hsu hsv
            rw [hstep_g_only a u ha.2 hsu, hstep_g_only a v ha.2 hsv]
  have hnf_nonunary : forall sym args, Ne args.length 1 ->
      (forall a, Membership.mem args a -> termNoDefinedSym converseTRS a) ->
      IsNormalForm (Step converseTRS) (.app sym args) := by
    intro sym args hlen hargs v hv
    cases hv with
    | intro rl h1 =>
      cases h1 with
      | intro c h1 =>
        cases h1 with
        | intro sigma h1 =>
          cases c with
          | hole =>
            simp only [Ctx.fill] at h1
            simp only [converseTRS, trsOfList, converseRules, List.mem_cons,
              List.not_mem_nil, or_false] at h1
            rcases h1.1 with rfl | rfl | rfl <;>
              (simp only [Term.subst_app, List.map] at h1;
               have harg_len := congrArg List.length (Term.app.inj h1.2.1).2;
               simp at harg_len; exact hlen harg_len)
          | app sym' l c' r =>
            simp only [Ctx.fill] at h1
            have hinj := Term.app.inj h1.2.1
            have hmem : Membership.mem args (c'.fill (rl.lhs.subst sigma)) := by
              rw [hinj.2]; simp
            exact isNormalForm_of_noDefinedSym horth.1 (hargs _ hmem)
              (c'.fill (rl.rhs.subst sigma))
              (Exists.intro rl (Exists.intro c' (Exists.intro sigma
                (And.intro h1.1 (And.intro rfl rfl)))))
  have hexhaust : forall t, t.Ground -> t.WellArity converseArity ->
      IsNormalForm (Step converseTRS) t -> termNoDefinedSym converseTRS t := by
    intro t
    induction t using Term.ind with
    | hvar x =>
      intro hg _ _; simp [Term.Ground] at hg
    | happ sym args ih =>
      intro hg hwa hnf d hfun hdef
      cases hwa with
      | app hlen hargs =>
        have harg_no : forall a, Membership.mem args a -> termNoDefinedSym converseTRS a := by
          intro a ha
          cases List.append_of_mem ha with
          | intro l hl =>
            cases hl with
            | intro r hlr =>
              have ha_nf : IsNormalForm (Step converseTRS) a := by
                intro b hab
                rw [hlr] at hnf
                exact hnf (.app sym (l ++ b :: r)) (Step.ctx (Ctx.app sym l .hole r) hab)
              have ha_g : a.Ground :=
                Subterm.ground hg (Exists.intro (Ctx.app sym l .hole r) (by rw [hlr]; rfl))
              exact ih a ha ha_g (hargs a ha) ha_nf
        cases hfun with
        | arg ha hd => exact harg_no _ ha d hd hdef
        | root =>
          cases sym with
          | zero =>
            have hd := (isDefBool_eq_true_iff converseRules .zero).mpr hdef; revert hd; decide
          | succ =>
            have hd := (isDefBool_eq_true_iff converseRules .succ).mpr hdef; revert hd; decide
          | g =>
            cases args with
            | nil => simp [converseArity] at hlen
            | cons u rest =>
              cases rest with
              | nil => exact hnf _ (hstep_g u)
              | cons _ _ => simp [converseArity] at hlen
          | f =>
            cases args with
            | nil => simp [converseArity] at hlen
            | cons u rest =>
              cases rest with
              | nil =>
                have hu_no := harg_no u (by simp)
                have hu_wa := hargs u (by simp)
                have hu_g : u.Ground :=
                  Subterm.ground hg (Exists.intro (Ctx.app .f [] .hole []) rfl)
                cases u with
                | var _ => simp [Term.Ground] at hu_g
                | app su us =>
                  cases hu_wa with
                  | app hulen _ =>
                    cases su with
                    | zero =>
                      cases us with
                      | nil => exact hnf _ hstep_f0
                      | cons _ _ => simp [converseArity] at hulen
                    | succ =>
                      cases us with
                      | nil => simp [converseArity] at hulen
                      | cons w wr =>
                        cases wr with
                        | nil => exact hnf _ (hstep_fs w)
                        | cons _ _ => simp [converseArity] at hulen
                    | f =>
                      exact hu_no .f (Term.HasFun.root _)
                        ((isDefBool_eq_true_iff converseRules .f).mp (by decide))
                    | g =>
                      exact hu_no .g (Term.HasFun.root _)
                        ((isDefBool_eq_true_iff converseRules .g).mp (by decide))
              | cons _ _ => simp [converseArity] at hlen
  have hbasic_all : forall t, IsBasic converseTRS t ->
      (exists nf k, k <= 3 /\ HasNormalFormOfLen (Step converseTRS) t nf k) /\
      UniformReductionLength (Step converseTRS) t := by
    intro t hbas
    have hmem_clos : ConverseBasicClosure t := by
      cases t with
      | var _ => cases hbas
      | app sym args =>
        have hsym_def := (isDefBool_eq_true_iff converseRules sym).mpr hbas.1
        cases sym with
        | zero =>
          have hf : isDefBool converseRules .zero = false := by decide
          rw [hf] at hsym_def; cases hsym_def
        | succ =>
          have hf : isDefBool converseRules .succ = false := by decide
          rw [hf] at hsym_def; cases hsym_def
        | f =>
          cases args with
          | cons u rest =>
            cases rest with
            | nil => exact Or.inr (Or.inl (Exists.intro u (And.intro rfl (hbas.2 u (by simp)))))
            | cons _ _ => exact Or.inl (hnf_nonunary .f _ (by simp) hbas.2)
          | nil => exact Or.inl (hnf_nonunary .f _ (by simp) hbas.2)
        | g =>
          cases args with
          | cons u rest =>
            cases rest with
            | nil => exact Or.inr (Or.inr (Or.inr (Exists.intro u (And.intro rfl (hbas.2 u (by simp))))))
            | cons _ _ => exact Or.inl (hnf_nonunary .g _ (by simp) hbas.2)
          | nil => exact Or.inl (hnf_nonunary .g _ (by simp) hbas.2)
    have hunif : UniformReductionLength (Step converseTRS) t :=
      fun y1 y2 m n h1 h2 => (lemma1_on_closed_subset hclosed hdet t hmem_clos).1 y1 y2 m n h1 h2 |>.2
    refine And.intro ?_ hunif
    cases hmem_clos with
    | inl hnf =>
      exact Exists.intro t (Exists.intro 0 (And.intro (by omega) (And.intro (StepsN.zero t) hnf)))
    | inr hc1 =>
      cases hc1 with
      | inl hf =>
        cases hf with
        | intro u hu =>
          rw [hu.1]
          cases Classical.em (u = .app .zero []) with
          | inl hu0 =>
            subst hu0
            exact Exists.intro _ (Exists.intro 1 (And.intro (by omega)
              (And.intro (StepsN.single hstep_f0) hnf0)))
          | inr hne0 =>
            cases Classical.em (exists w, u = .app .succ [w]) with
            | inl hsu =>
              cases hsu with
              | intro w hw =>
                subst hw
                exact Exists.intro _ (Exists.intro 1 (And.intro (by omega)
                  (And.intro (StepsN.single (hstep_fs w)) hnf1)))
            | inr hnes =>
              have hnf_fu : IsNormalForm (Step converseTRS) (.app .f [u]) := by
                intro v hv
                cases converse_step_from_f_clean hu.2 hv with
                | inl h0 => exact hne0 h0.1
                | inr hs => cases hs with | intro w hw => exact hnes (Exists.intro w hw.1)
              exact Exists.intro _ (Exists.intro 0 (And.intro (by omega) (And.intro (StepsN.zero _) hnf_fu)))
      | inr hc2 =>
        cases hc2 with
        | inl hff =>
          cases hff with
          | intro u hu =>
            rw [hu.1]
            cases Classical.em (u = .app .zero []) with
            | inl hu0 =>
              subst hu0
              exact Exists.intro _ (Exists.intro 2 (And.intro (by omega)
                (And.intro (StepsN.succ (Step.ctx (Ctx.app ConverseSym.f [] .hole []) hstep_f0)
                  (StepsN.single hstep_f0)) hnf0)))
            | inr hne0 =>
              cases Classical.em (exists w, u = .app .succ [w]) with
              | inl hsu =>
                cases hsu with
                | intro w hw =>
                  subst hw
                  exact Exists.intro _ (Exists.intro 2 (And.intro (by omega)
                    (And.intro
                      (StepsN.succ (Step.ctx (Ctx.app ConverseSym.f [] .hole []) (hstep_fs w))
                        (StepsN.single (hstep_fs (.app .zero [])))) hnf1)))
              | inr hnes =>
                have hnf_ff : IsNormalForm (Step converseTRS) (.app .f [.app .f [u]]) := by
                  intro v hv
                  cases converse_step_from_ff_clean hu.2 hv with
                  | inl h0 => exact hne0 h0.1
                  | inr hs => cases hs with | intro w hw => exact hnes (Exists.intro w hw.1)
                exact Exists.intro _ (Exists.intro 0 (And.intro (by omega) (And.intro (StepsN.zero _) hnf_ff)))
        | inr hg =>
          cases hg with
          | intro u hu =>
            rw [hu.1]
            cases Classical.em (u = .app .zero []) with
            | inl hu0 =>
              subst hu0
              exact Exists.intro _ (Exists.intro 3 (And.intro (by omega)
                (And.intro (StepsN.succ (hstep_g _)
                  (StepsN.succ (Step.ctx (Ctx.app ConverseSym.f [] .hole []) hstep_f0)
                    (StepsN.single hstep_f0))) hnf0)))
            | inr hne0 =>
              cases Classical.em (exists w, u = .app .succ [w]) with
              | inl hsu =>
                cases hsu with
                | intro w hw =>
                  subst hw
                  exact Exists.intro _ (Exists.intro 3 (And.intro (by omega)
                    (And.intro (StepsN.succ (hstep_g _)
                      (StepsN.succ (Step.ctx (Ctx.app ConverseSym.f [] .hole []) (hstep_fs w))
                        (StepsN.single (hstep_fs (.app .zero []))))) hnf1)))
              | inr hnes =>
                have hnf_ff : IsNormalForm (Step converseTRS) (.app .f [.app .f [u]]) := by
                  intro v hv
                  cases converse_step_from_ff_clean hu.2 hv with
                  | inl h0 => exact hne0 h0.1
                  | inr hs => cases hs with | intro w hw => exact hnes (Exists.intro w hw.1)
                exact Exists.intro _ (Exists.intro 1 (And.intro (by omega)
                  (And.intro (StepsN.single (hstep_g u)) hnf_ff)))
  have hnoS : Not (exists S', SigmaPrimeSeparated converseTRS S') := by
    intro hex
    cases hex with
    | intro S' hsep =>
      have hrf_mem : converseTRS (Rule.mk (.app .f [.app .succ [.var 0]]) (.app .succ [.app .zero []])) := by
        simp [converseTRS, trsOfList, converseRules]
      have hsf : S' .f := by
        cases hsep _ hrf_mem with
        | inl ht1 =>
          have hx0 : (Term.app ConverseSym.f [.app .succ [.var 0]]).hasVar 0 := by
            simp [Term.hasVar]
          have hcontra := (ht1.1.2.2 0).mp hx0
          simp [Term.hasVar] at hcontra
        | inr ht2 =>
          cases ht2.1 with
          | intro sym hsym =>
            simp only [Term.root?, Option.some.injEq] at hsym
            rw [hsym.1]
            exact hsym.2
      have hrg_mem : converseTRS (Rule.mk (.app .g [.var 0]) (.app .f [.app .f [.var 0]])) := by
        simp [converseTRS, trsOfList, converseRules]
      cases hsep _ hrg_mem with
      | inl ht1 =>
        exact (ht1.2 .f hsf).2 (Term.HasFun.root _)
      | inr ht2 =>
        have hcl := ht2.2
        simp only [SigmaPrimeArgsClean] at hcl
        have hno_inner : termNoDefinedSym converseTRS (Term.app ConverseSym.f [.var 0]) :=
          hcl.1 hsf (.app .f [.var 0]) (by simp)
        have hdef_f : IsDefinedSym converseTRS .f :=
          (isDefBool_eq_true_iff converseRules .f).mp (by decide)
        exact hno_inner .f (Term.HasFun.root _) hdef_f
  exact And.intro horth (And.intro hterm (And.intro hexhaust (And.intro hbasic_all hnoS)))

/-- **Hypothesis Sharpness (Extra RHS Variable and Non-Root Self-Overlap):**
1. A rule `f(x) -> g(x, y)` with extra RHS variable `y` violates `Rule.IsValid` and hence
   is excluded from `IsVarPreservingRule` and `IsOrthogonal`.
2. A single-rule TRS `{f(f(x)) -> g(x)}` is valid and left-linear yet fails
   `IsNonOverlapping` (and thus `IsOrthogonal`) due to its non-root self-overlap. -/
theorem hypothesis_sharpness_extraVar_and_selfOverlap :
    let rlExtra : Rule ConverseSym Nat := Rule.mk (.app .f [.var 0]) (.app .g [.var 0, .var 1])
    let rlSelf : Rule ConverseSym Nat := Rule.mk (.app .f [.app .f [.var 0]]) (.app .g [.var 0])
    let trsSelf : TRS ConverseSym Nat := trsOfList [rlSelf]
    Not rlExtra.IsValid /\ Not (IsVarPreservingRule rlExtra) /\
      trsSelf.IsValid /\ IsLeftLinear trsSelf /\ Not (IsNonOverlapping trsSelf) /\
      Not (IsOrthogonal trsSelf) := by
  intro rlExtra rlSelf trsSelf
  have hnotval : Not rlExtra.IsValid := by
    intro hv
    have hy : rlExtra.rhs.hasVar 1 := by simp [rlExtra, Term.hasVar]
    have hcontra := hv.2 1 hy
    simp [rlExtra, Term.hasVar] at hcontra
  have hnotvp : Not (IsVarPreservingRule rlExtra) := fun h => hnotval h.1
  have hvalSelf : trsSelf.IsValid := by
    intro rl hrl
    simp only [trsSelf, trsOfList, List.mem_singleton] at hrl
    rw [hrl]
    exact checkValidRule_sound (by decide)
  have hllSelf : IsLeftLinear trsSelf := by
    intro rl hrl
    simp only [trsSelf, trsOfList, List.mem_singleton] at hrl
    rw [hrl]
    exact checkLinear_sound (by decide)
  have hnotnov : Not (IsNonOverlapping trsSelf) := by
    intro hnov
    have hmem : trsSelf rlSelf := by simp [trsSelf, trsOfList]
    have hres := hnov rlSelf rlSelf (.app .f [] .hole []) (.app .f [.var 0])
      (fun _ => .app .f [.app .zero []]) (fun _ => .app .zero [])
      hmem hmem rfl rfl (by simp [rlSelf])
    cases hres.2
  exact And.intro hnotval (And.intro hnotvp (And.intro hvalSelf
    (And.intro hllSelf (And.intro hnotnov (fun ho => hnotnov ho.2.2)))))

end PNP.Zantema12OrthogonalTRSCore
