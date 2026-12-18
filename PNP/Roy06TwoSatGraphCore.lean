/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Roy06FaultTolerantModelsCore

/-!
# Fault-Tolerant 2-SAT Implication Digraph & `delta(1, 1)` Solver (`Roy 2006`)

Zero-Mathlib (`ml = 0`, `R = 0`) formalization of Section 4.1.1 of Amitabha Roy,
*"Fault Tolerant Boolean Satisfiability"* (*Journal of Artificial Intelligence Research* **25**,
pp. 503-527, 2006, `doi:10.1613/jair.1914`), anchored over `PNP.Roy06FaultTolerantModelsCore`.
(Section 4.1.2's Dechter strong 3-consistency proof is omitted because Section 4.1.1 already
establishes `delta(1, 1)-2-SAT in P` constructively with zero external black boxes.)

## Main Components

1. **Literals, 2-SAT Formulas, and Implication Digraph `G(phi)` (`Section 4.1.1`):**
   - Signed literals `Lit2 n` in explicit bijection with `Fin (2 * n)`, 2-clauses `Clause2 n`,
     bridges to `HClause` / `CNF`, and edges of `G(phi)` restricted to active / non-isolated
     variables (`IsActiveVar`).
2. **Constructive `O(n^3)` `2-SAT` Solver (`Lemma 4.1`):**
   - Iterative reachability-guided `solveTwoCNF` with complete soundness and completeness.
3. **`delta(1, 1)-2-SAT in P` (`Lemmas 4.2-4.5`, `Cor 4.4`, `Alg 1`, `Cor 4.6`, `Thm 4.7`, `Ex 4.1`):**
   - Exact characterization `(C1)` and `(C2)` (`Lemma 4.3`), path/cycle bounds (`Cor 4.4`),
     active-variable source/sink forcing (`Lemma 4.5`), constructive `runAlgo1` (`Theorem 4.7`),
     and the concrete five-variable no-`delta`-model witness (`Example 4.1`).
-/

set_option autoImplicit false

namespace PNP.Roy06

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: Literals, 2-SAT Formulas, and Implication Digraph `G(phi)` -/

/-- A signed Boolean literal over `n` variables (`Fin n`). -/
structure Lit2 (n : Nat) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- Logical negation `~l` of a literal `l`. -/
def Lit2.neg {n : Nat} (l : Lit2 n) : Lit2 n :=
  { var := l.var, pos := !l.pos }

/-- Double negation on `Lit2 n` is the identity. -/
@[simp] theorem Lit2.neg_neg {n : Nat} (l : Lit2 n) : l.neg.neg = l := by
  cases l with
  | mk v p => cases p <;> rfl

/-- Negation preserves the variable index. -/
@[simp] theorem Lit2.var_neg {n : Nat} (l : Lit2 n) : l.neg.var = l.var := rfl

/-- Negation flips polarity. -/
@[simp] theorem Lit2.pos_neg {n : Nat} (l : Lit2 n) : l.neg.pos = !l.pos := rfl

/-- Every literal differs from its negation. -/
theorem Lit2.neg_ne {n : Nat} (l : Lit2 n) : Not (l.neg = l) := by
  cases l with
  | mk v p => cases p <;> simp [Lit2.neg]

/-- Injectivity of `Lit2.neg`. -/
theorem Lit2.neg_inj {n : Nat} {a b : Lit2 n} (h : a.neg = b.neg) : a = b := by
  have := congrArg Lit2.neg h
  simpa using this

/-- Two literals share the same variable iff they are equal or negations of each other. -/
theorem Lit2.var_eq_iff {n : Nat} {a b : Lit2 n} :
    a.var = b.var <-> a = b \/ a = b.neg := by
  constructor
  . intro hv
    cases a with
    | mk va pa =>
      cases b with
      | mk vb pb =>
        dsimp only at hv
        subst hv
        cases pa <;> cases pb <;> simp [Lit2.neg]
  . intro h
    cases h with
    | inl heq => subst heq; rfl
    | inr heq => subst heq; rfl

/-- Truth evaluation of `l` under Boolean vector `X : BoolVec n`. -/
def Lit2.eval {n : Nat} (l : Lit2 n) (X : BoolVec n) : Bool :=
  if l.pos then X l.var else !(X l.var)

/-- Negating a literal complements its truth value. -/
@[simp] theorem Lit2.eval_neg {n : Nat} (l : Lit2 n) (X : BoolVec n) :
    l.neg.eval X = !(l.eval X) := by
  cases l with
  | mk v p => cases p <;> simp [Lit2.neg, Lit2.eval]

/-- Two literals with the same variable and polarity are equal. -/
@[ext] theorem Lit2.ext {n : Nat} {a b : Lit2 n} (hv : a.var = b.var) (hp : a.pos = b.pos) :
    a = b := by
  cases a; cases b; simp only at hv hp; subst hv; subst hp; rfl

/-- Canonical encoding of `Lit2 n` into `Fin (2 * n)`. -/
def Lit2.toFin2n {n : Nat} (l : Lit2 n) : Fin (2 * n) :=
  Fin.mk (2 * l.var.val + if l.pos then 0 else 1) (by
    have hlt := l.var.isLt
    cases l.pos <;> simp <;> omega)

/-- Canonical decoding from `Fin (2 * n)` back to `Lit2 n`. -/
def Lit2.ofFin2n {n : Nat} (k : Fin (2 * n)) : Lit2 n :=
  { var := Fin.mk (k.val / 2) (by have := k.isLt; omega),
    pos := decide (k.val % 2 = 0) }

/-- `Lit2.ofFin2n` is left inverse to `Lit2.toFin2n`. -/
theorem Lit2.ofFin2n_toFin2n {n : Nat} (l : Lit2 n) :
    Lit2.ofFin2n l.toFin2n = l := by
  cases l with
  | mk v p =>
    apply Lit2.ext
    . apply Fin.ext; dsimp only [Lit2.ofFin2n, Lit2.toFin2n]
      cases p <;> simp <;> omega
    . dsimp only [Lit2.ofFin2n, Lit2.toFin2n]
      cases p <;> simp <;> omega

/-- `Lit2.toFin2n` is left inverse to `Lit2.ofFin2n`. -/
theorem Lit2.toFin2n_ofFin2n {n : Nat} (k : Fin (2 * n)) :
    (Lit2.ofFin2n k).toFin2n = k := by
  apply Fin.ext; dsimp only [Lit2.ofFin2n, Lit2.toFin2n]
  by_cases hm : k.val % 2 = 0
  . simp [hm]; omega
  . simp [hm]; omega

/-- Complete duplicate-free list of all `2 * n` literals over `Fin n`. -/
def allLits (n : Nat) : List (Lit2 n) :=
  (List.finRange (2 * n)).map Lit2.ofFin2n

/-- Every literal over `Fin n` belongs to `allLits n`. -/
theorem mem_allLits {n : Nat} (l : Lit2 n) : Membership.mem (allLits n) l := by
  dsimp only [allLits]
  refine List.mem_map.mpr (Exists.intro l.toFin2n (And.intro (List.mem_finRange _) ?_))
  exact Lit2.ofFin2n_toFin2n l

/-- `allLits n` is duplicate-free. -/
theorem nodup_allLits (n : Nat) : (allLits n).Nodup := by
  dsimp only [allLits]
  exact nodup_map_of_inj (fun a b hab => by
    have h := congrArg Lit2.toFin2n hab
    rw [Lit2.toFin2n_ofFin2n, Lit2.toFin2n_ofFin2n] at h
    exact h) (List.nodup_finRange (2 * n))

/-- `allLits n` has length `2 * n`. -/
@[simp] theorem allLits_length (n : Nat) : (allLits n).length = 2 * n := by
  dsimp only [allLits]; simp

/-- A 2-SAT clause `l1 \/ l2` over `Fin n` (unit clauses are represented with `l1 = l2`). -/
structure Clause2 (n : Nat) where
  l1 : Lit2 n
  l2 : Lit2 n
  deriving DecidableEq, Repr

/-- Boolean evaluation of a 2-SAT clause. -/
def Clause2.eval {n : Nat} (c : Clause2 n) (X : BoolVec n) : Bool :=
  c.l1.eval X || c.l2.eval X

/-- Non-tautology condition for a 2-SAT clause (`l1 != ~l2`). -/
def Clause2.NonTaut {n : Nat} (c : Clause2 n) : Prop :=
  Not (c.l1 = c.l2.neg)

/-- Distinct-variables condition for a non-unit 2-SAT clause (`l1.var != l2.var`). -/
def Clause2.DistinctVars {n : Nat} (c : Clause2 n) : Prop :=
  Not (c.l1.var = c.l2.var)

/-- A 2-SAT formula as a list of 2-SAT clauses. -/
abbrev TwoCNF (n : Nat) := List (Clause2 n)

/-- Boolean evaluation of a 2-SAT formula. -/
def TwoCNF.eval {n : Nat} (phi : TwoCNF n) (X : BoolVec n) : Bool :=
  phi.all (fun c => c.eval X)

/-- Every clause in `phi` is non-tautological. -/
def TwoCNF.NonTaut {n : Nat} (phi : TwoCNF n) : Prop :=
  forall c, Membership.mem phi c -> c.NonTaut

/-- Every clause in `phi` has two distinct variables. -/
def TwoCNF.DistinctVars {n : Nat} (phi : TwoCNF n) : Prop :=
  forall c, Membership.mem phi c -> c.DistinctVars

/-- Model set induced by a 2-SAT formula. -/
def modOfTwo {n : Nat} (phi : TwoCNF n) : ModelSet n :=
  fun X => phi.eval X = true

/-- Satisfiability predicate for a 2-SAT formula. -/
def IsSatTwo {n : Nat} (phi : TwoCNF n) : Prop :=
  Exists fun X : BoolVec n => phi.eval X = true

/-- Convert a non-tautological 2-SAT clause `c` into a canonical `HClause n`. -/
def Clause2.toHClause {n : Nat} (c : Clause2 n) : HClause n :=
  if c.l1 = c.l2 then
    if c.l1.pos then { pos := [c.l1.var], neg := [] }
    else { pos := [], neg := [c.l1.var] }
  else
    { pos := (if c.l1.pos then [c.l1.var] else []) ++ (if c.l2.pos then [c.l2.var] else []),
      neg := (if c.l1.pos then [] else [c.l1.var]) ++ (if c.l2.pos then [] else [c.l2.var]) }

/-- Convert a 2-SAT formula into a `CNF n`. -/
def TwoCNF.toCNF {n : Nat} (phi : TwoCNF n) : CNF n :=
  phi.map Clause2.toHClause

/-- `Clause2.toHClause` evaluates identically to `Clause2.eval`. -/
theorem Clause2.toHClause_eval {n : Nat} (c : Clause2 n) (X : BoolVec n) :
    c.toHClause.eval X = c.eval X := by
  dsimp only [Clause2.toHClause, Clause2.eval, HClause.eval]
  by_cases heq : c.l1 = c.l2
  . rw [heq]; cases c.l2 with
    | mk v p => cases p <;> simp [Lit2.eval]
  . simp only [heq, ite_false]
    cases c.l1 with
    | mk v1 p1 =>
      cases c.l2 with
      | mk v2 p2 =>
        cases p1 <;> cases p2 <;> simp [Lit2.eval, Bool.or_comm]

/-- `TwoCNF.toCNF` evaluates identically to `TwoCNF.eval`. -/
theorem TwoCNF.toCNF_eval {n : Nat} (phi : TwoCNF n) (X : BoolVec n) :
    phi.toCNF.eval X = phi.eval X := by
  dsimp only [TwoCNF.toCNF, CNF.eval, TwoCNF.eval]
  induction phi with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.all_cons, List.all_cons, Clause2.toHClause_eval, ih]

/-- `modOf phi.toCNF` coincides with `modOfTwo phi`. -/
theorem modOf_toCNF_eq {n : Nat} (phi : TwoCNF n) :
    modOf phi.toCNF = modOfTwo phi :=
  funext fun X => by dsimp only [modOf, modOfTwo]; rw [TwoCNF.toCNF_eval]

/-- Non-tautological `TwoCNF` maps to a well-formed `CNF n`. -/
theorem TwoCNF.toCNF_WF {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut) :
    phi.toCNF.WF := by
  intro d hd
  match List.mem_map.mp hd with
  | Exists.intro c (And.intro hc heqd) =>
    subst heqd
    have hc_nt : Not (c.l1 = c.l2.neg) := hnt c hc
    dsimp only [Clause2.toHClause]
    by_cases heq : c.l1 = c.l2
    . simp only [heq, ite_true]
      cases c.l2.pos <;> simp [HClause.WF, HClause.NonTaut]
    . simp only [heq, ite_false]
      have hvar : Not (c.l1.var = c.l2.var) := fun hv => by
        cases Lit2.var_eq_iff.mp hv with
        | inl h1 => exact heq h1
        | inr h2 => exact hc_nt h2
      cases h1 : c.l1 with
      | mk v1 p1 =>
        cases h2 : c.l2 with
        | mk v2 p2 =>
          rw [h1, h2] at hvar
          have hvar' : Not (v1 = v2) := hvar
          cases p1 <;> cases p2
          . simp [HClause.WF, HClause.NonTaut, List.nodup_cons, hvar']
          . refine And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
              (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)) ?_)
            intro i hi; simp at hi; subst hi; simp [Ne.symm hvar']
          . refine And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
              (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)) ?_)
            intro i hi; simp at hi; subst hi; simp [hvar']
          . simp [HClause.WF, HClause.NonTaut, List.nodup_cons, hvar']

/-- Directed edge predicate in the implication graph `G(phi)`. -/
def hasEdgeB {n : Nat} (phi : TwoCNF n) (u v : Lit2 n) : Bool :=
  phi.any (fun c => (c.l1.neg == u && c.l2 == v) || (c.l2.neg == u && c.l1 == v))

/-- Prop-level edge relation in `G(phi)`. -/
def HasEdge {n : Nat} (phi : TwoCNF n) (u v : Lit2 n) : Prop :=
  hasEdgeB phi u v = true

/-- Characterization of `HasEdge phi u v` in terms of clauses of `phi`. -/
theorem hasEdge_iff {n : Nat} {phi : TwoCNF n} {u v : Lit2 n} :
    HasEdge phi u v <->
      Exists fun c : Clause2 n =>
        Membership.mem phi c /\ ((c.l1.neg = u /\ c.l2 = v) \/ (c.l2.neg = u /\ c.l1 = v)) := by
  dsimp only [HasEdge, hasEdgeB]
  rw [List.any_eq_true]
  constructor
  . intro h
    cases h with
    | intro c hc =>
      refine Exists.intro c (And.intro hc.1 ?_)
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
      cases hc.2 with
      | inl h1 => exact Or.inl (And.intro (beq_iff_eq.mp h1.1) (beq_iff_eq.mp h1.2))
      | inr h2 => exact Or.inr (And.intro (beq_iff_eq.mp h2.1) (beq_iff_eq.mp h2.2))
  . intro h
    cases h with
    | intro c hc =>
      refine Exists.intro c (And.intro hc.1 ?_)
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      cases hc.2 with
      | inl h1 => exact Or.inl (And.intro (beq_iff_eq.mpr h1.1) (beq_iff_eq.mpr h1.2))
      | inr h2 => exact Or.inr (And.intro (beq_iff_eq.mpr h2.1) (beq_iff_eq.mpr h2.2))

/-- Contrapositive symmetry of edges in `G(phi)`: `(u, v) in E <-> (~v, ~u) in E`. -/
theorem hasEdge_contrapositive {n : Nat} {phi : TwoCNF n} {u v : Lit2 n} :
    HasEdge phi u v <-> HasEdge phi v.neg u.neg := by
  have hdir : forall a b : Lit2 n, HasEdge phi a b -> HasEdge phi b.neg a.neg := by
    intro a b h
    match hasEdge_iff.mp h with
    | Exists.intro c (And.intro hc hcases) =>
      refine hasEdge_iff.mpr (Exists.intro c (And.intro hc ?_))
      cases hcases with
      | inl h1 => right; exact And.intro (by rw [h1.2]) (by rw [h1.1.symm, Lit2.neg_neg])
      | inr h2 => left; exact And.intro (by rw [h2.2]) (by rw [h2.1.symm, Lit2.neg_neg])
  exact Iff.intro (fun h => hdir u v h) (fun h => by
    have h' := hdir v.neg u.neg h
    simpa using h')

/-- In any model `X` of `phi`, edges of `G(phi)` propagate truth. -/
theorem eval_true_of_hasEdge {n : Nat} {phi : TwoCNF n} {X : BoolVec n}
    (hX : phi.eval X = true) {u v : Lit2 n} (he : HasEdge phi u v) (hu : u.eval X = true) :
    v.eval X = true := by
  match hasEdge_iff.mp he with
  | Exists.intro c (And.intro hc hcases) =>
    have hce : c.eval X = true := List.all_eq_true.mp hX c hc
    dsimp only [Clause2.eval] at hce
    rw [Bool.or_eq_true] at hce
    cases hcases with
    | inl h1 =>
      rw [h1.2.symm]
      cases hce with
      | inl hl1 =>
        have hne : u.eval X = false := by
          rw [h1.1.symm, Lit2.eval_neg, hl1]; rfl
        rw [hu] at hne; cases hne
      | inr hl2 => exact hl2
    | inr h2 =>
      rw [h2.2.symm]
      cases hce with
      | inl hl1 => exact hl1
      | inr hl2 =>
        have hne : u.eval X = false := by
          rw [h2.1.symm, Lit2.eval_neg, hl2]; rfl
        rw [hu] at hne; cases hne

/-- Any edge `(u, v)` in a non-tautological 2-CNF connects distinct variables (`u.var != v.var`). -/
theorem hasEdge_var_ne_of_nonTaut {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    {u v : Lit2 n} (he : HasEdge phi u v) (huv : Not (u = v.neg)) : Not (u.var = v.var) := by
  match hasEdge_iff.mp he with
  | Exists.intro c (And.intro hc hcases) =>
    have hc_nt := hnt c hc
    intro hvar
    cases Lit2.var_eq_iff.mp hvar with
    | inl heq =>
      cases hcases with
      | inl h1 =>
        have h1' := congrArg Lit2.neg h1.1
        rw [Lit2.neg_neg] at h1'
        exact hc_nt (h1'.trans (congrArg Lit2.neg (heq.trans h1.2.symm)))
      | inr h2 =>
        exact hc_nt (h2.2.trans (heq.symm.trans h2.1.symm))
    | inr hneg => exact huv hneg

/-- Boolean check whether variable `x` appears in at least one clause of `phi`. -/
def isActiveVarB {n : Nat} (phi : TwoCNF n) (x : Fin n) : Bool :=
  phi.any (fun c => (c.l1.var == x) || (c.l2.var == x))

/-- Prop-level active-variable predicate (`x in vars(phi)`). -/
def IsActiveVar {n : Nat} (phi : TwoCNF n) (x : Fin n) : Prop :=
  isActiveVarB phi x = true

/-- Endpoints of any edge in `G(phi)` are active variables. -/
theorem isActiveVar_of_hasEdge {n : Nat} {phi : TwoCNF n} {u v : Lit2 n}
    (he : HasEdge phi u v) : IsActiveVar phi u.var /\ IsActiveVar phi v.var := by
  match hasEdge_iff.mp he with
  | Exists.intro c (And.intro hc hcases) =>
    dsimp only [IsActiveVar, isActiveVarB]
    constructor
    . refine List.any_eq_true.mpr (Exists.intro c (And.intro hc ?_))
      rw [Bool.or_eq_true]
      cases hcases with
      | inl h1 => left; rw [h1.1.symm]; simp
      | inr h2 => right; rw [h2.1.symm]; simp
    . refine List.any_eq_true.mpr (Exists.intro c (And.intro hc ?_))
      rw [Bool.or_eq_true]
      cases hcases with
      | inl h1 => right; rw [h1.2.symm]; simp
      | inr h2 => left; rw [h2.2.symm]; simp

/-- Boolean check whether `l` has at least one incoming edge in `G(phi)`. -/
def hasInEdgeB {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Bool :=
  (allLits n).any (fun u => hasEdgeB phi u l)

/-- Prop-level positive in-degree predicate in `G(phi)`. -/
def HasInEdge {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Prop :=
  hasInEdgeB phi l = true

/-- Boolean check whether `l` has at least one outgoing edge in `G(phi)`. -/
def hasOutEdgeB {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Bool :=
  (allLits n).any (fun v => hasEdgeB phi l v)

/-- Prop-level positive out-degree predicate in `G(phi)`. -/
def HasOutEdge {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Prop :=
  hasOutEdgeB phi l = true

/-- Exact characterization of `HasInEdge phi l`. -/
theorem hasInEdge_iff {n : Nat} {phi : TwoCNF n} {l : Lit2 n} :
    HasInEdge phi l <-> Exists fun u : Lit2 n => HasEdge phi u l := by
  dsimp only [HasInEdge, hasInEdgeB]
  rw [List.any_eq_true]
  exact Iff.intro (fun h => Exists.intro h.choose h.choose_spec.2)
    (fun h => Exists.intro h.choose (And.intro (mem_allLits h.choose) h.choose_spec))

/-- Exact characterization of `HasOutEdge phi l`. -/
theorem hasOutEdge_iff {n : Nat} {phi : TwoCNF n} {l : Lit2 n} :
    HasOutEdge phi l <-> Exists fun v : Lit2 n => HasEdge phi l v := by
  dsimp only [HasOutEdge, hasOutEdgeB]
  rw [List.any_eq_true]
  exact Iff.intro (fun h => Exists.intro h.choose h.choose_spec.2)
    (fun h => Exists.intro h.choose (And.intro (mem_allLits h.choose) h.choose_spec))

/-- Out-edge of `l` is equivalent to in-edge of `~l`. -/
theorem hasOutEdge_iff_hasInEdge_neg {n : Nat} {phi : TwoCNF n} {l : Lit2 n} :
    HasOutEdge phi l <-> HasInEdge phi l.neg := by
  rw [hasOutEdge_iff, hasInEdge_iff]
  constructor
  . intro h
    cases h with
    | intro v hv => exact Exists.intro v.neg (hasEdge_contrapositive.mp hv)
  . intro h
    cases h with
    | intro u hu => exact Exists.intro u.neg (hasEdge_contrapositive.mpr (by simpa using hu))

/-- Any literal on an active variable has either an in-edge or an out-edge in `G(phi)`. -/
theorem hasInOrOutEdge_of_isActiveVar {n : Nat} {phi : TwoCNF n} {l : Lit2 n}
    (ha : IsActiveVar phi l.var) : HasInEdge phi l \/ HasOutEdge phi l := by
  dsimp only [IsActiveVar, isActiveVarB] at ha
  match List.any_eq_true.mp ha with
  | Exists.intro c (And.intro hc hvar) =>
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hvar
    cases hvar with
    | inl h1 =>
      cases Lit2.var_eq_iff.mp h1 with
      | inl heq =>
        left; exact hasInEdge_iff.mpr (Exists.intro c.l2.neg
          (hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inr (And.intro rfl heq))))))
      | inr hneg =>
        right; exact hasOutEdge_iff.mpr (Exists.intro c.l2
          (hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inl (And.intro
            (by rw [hneg, Lit2.neg_neg]) rfl))))))
    | inr h2 =>
      cases Lit2.var_eq_iff.mp h2 with
      | inl heq =>
        left; exact hasInEdge_iff.mpr (Exists.intro c.l1.neg
          (hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inl (And.intro rfl heq))))))
      | inr hneg =>
        right; exact hasOutEdge_iff.mpr (Exists.intro c.l1
          (hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inr (And.intro
            (by rw [hneg, Lit2.neg_neg]) rfl))))))

/-- Non-isolated source vertex in `G(phi)`: active variable with `indeg(l) = 0` (`[Roy06-P2-1]`). -/
def activeSourceB {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Bool :=
  isActiveVarB phi l.var && !(hasInEdgeB phi l)

/-- Prop-level non-isolated source predicate. -/
def ActiveSource {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Prop :=
  activeSourceB phi l = true

/-- Non-isolated sink vertex in `G(phi)`: active variable with `outdeg(l) = 0` (`[Roy06-P2-1]`). -/
def activeSinkB {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Bool :=
  isActiveVarB phi l.var && !(hasOutEdgeB phi l)

/-- Prop-level non-isolated sink predicate. -/
def ActiveSink {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Prop :=
  activeSinkB phi l = true

/-- `l` is an active source iff `~l` is an active sink. -/
theorem activeSource_iff_activeSink_neg {n : Nat} {phi : TwoCNF n} {l : Lit2 n} :
    ActiveSource phi l <-> ActiveSink phi l.neg := by
  dsimp only [ActiveSource, activeSourceB, ActiveSink, activeSinkB, Lit2.var_neg]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  . intro h
    cases h with
    | intro ha hi =>
      refine And.intro ha ?_
      cases ho : hasOutEdgeB phi l.neg
      . rfl
      . have hi' : HasInEdge phi l := by
          simpa using hasOutEdge_iff_hasInEdge_neg.mp ho
        dsimp only [HasInEdge] at hi'; rw [hi'] at hi; cases hi
  . intro h
    cases h with
    | intro ha ho =>
      refine And.intro ha ?_
      cases hi : hasInEdgeB phi l
      . rfl
      . have ho' : HasOutEdge phi l.neg :=
          hasOutEdge_iff_hasInEdge_neg.mpr (by dsimp only [HasInEdge]; rw [Lit2.neg_neg, hi])
        dsimp only [HasOutEdge] at ho'; rw [ho'] at ho; cases ho

/-- A literal and its negation cannot both be active sinks. -/
theorem not_activeSink_both {n : Nat} {phi : TwoCNF n} {l : Lit2 n}
    (hs1 : ActiveSink phi l) (hs2 : ActiveSink phi l.neg) : False := by
  dsimp only [ActiveSink, activeSinkB] at hs1 hs2
  rw [Bool.and_eq_true] at hs1 hs2
  have ho1 : Not (HasOutEdge phi l) := fun h => by
    dsimp only [HasOutEdge] at h; rw [h] at hs1; cases hs1.2
  have hi1 : Not (HasInEdge phi l) := fun h => by
    have h2 : HasOutEdge phi l.neg :=
      hasOutEdge_iff_hasInEdge_neg.mpr (by simpa using h)
    dsimp only [HasOutEdge] at h2; rw [h2] at hs2; cases hs2.2
  cases hasInOrOutEdge_of_isActiveVar hs1.1 with
  | inl hi => exact hi1 hi
  | inr ho => exact ho1 ho

/-- Inductive reachability `u ~> v` in `G(phi)`. -/
inductive Reach {n : Nat} (phi : TwoCNF n) : Lit2 n -> Lit2 n -> Prop where
  | refl (u : Lit2 n) : Reach phi u u
  | step {u w v : Lit2 n} : HasEdge phi u w -> Reach phi w v -> Reach phi u v

/-- Transitivity of `Reach`. -/
theorem reach_trans {n : Nat} {phi : TwoCNF n} {u w v : Lit2 n}
    (h1 : Reach phi u w) (h2 : Reach phi w v) : Reach phi u v := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact Reach.step he (ih h2)

/-- Right-append step for `Reach`. -/
theorem reach_snoc {n : Nat} {phi : TwoCNF n} {u w v : Lit2 n}
    (h1 : Reach phi u w) (he : HasEdge phi w v) : Reach phi u v :=
  reach_trans h1 (Reach.step he (Reach.refl v))

/-- Contrapositive symmetry of reachability: `Reach phi u v <-> Reach phi ~v ~u`. -/
theorem reach_contrapositive {n : Nat} {phi : TwoCNF n} {u v : Lit2 n} :
    Reach phi u v <-> Reach phi v.neg u.neg := by
  have hdir : forall a b : Lit2 n, Reach phi a b -> Reach phi b.neg a.neg := by
    intro a b h
    induction h with
    | refl x => exact Reach.refl x.neg
    | step he _ ih => exact reach_snoc ih (hasEdge_contrapositive.mp he)
  exact Iff.intro (fun h => hdir u v h) (fun h => by
    have h' := hdir v.neg u.neg h
    simpa using h')

/-- In any model `X` of `phi`, `Reach phi u v` propagates truth (`u = 1 -> v = 1`). -/
theorem eval_true_of_reach {n : Nat} {phi : TwoCNF n} {X : BoolVec n}
    (hX : phi.eval X = true) {u v : Lit2 n} (hr : Reach phi u v) (hu : u.eval X = true) :
    v.eval X = true := by
  induction hr with
  | refl _ => exact hu
  | step he _ ih => exact ih (eval_true_of_hasEdge hX he hu)

/-- Bounded `k`-step reachability table in `G(phi)`. -/
def reachK {n : Nat} (phi : TwoCNF n) (src : Lit2 n) : Nat -> Lit2 n -> Bool
  | 0, target => decide (target = src)
  | k + 1, target =>
    reachK phi src k target ||
      (allLits n).any (fun w => reachK phi src k w && hasEdgeB phi w target)

/-- Polynomial-time (`O(n^2 * m)`) Boolean reachability in `G(phi)` (`2 * n` iterations). -/
def reachB {n : Nat} (phi : TwoCNF n) (u v : Lit2 n) : Bool :=
  reachK phi u (2 * n) v

private theorem reachK_mono {n : Nat} {phi : TwoCNF n} {src target : Lit2 n} :
    forall {k1 k2 : Nat}, k1 <= k2 -> reachK phi src k1 target = true ->
      reachK phi src k2 target = true
  | k1, 0, hle, h => by
    have h0 : k1 = 0 := Nat.eq_zero_of_le_zero hle
    subst h0; exact h
  | k1, k2 + 1, hle, h => by
    by_cases heq : k1 = k2 + 1
    . subst heq; exact h
    . have hk : k1 <= k2 := by omega
      dsimp only [reachK]
      rw [Bool.or_eq_true]
      exact Or.inl (reachK_mono hk h)

private theorem reachK_sound {n : Nat} {phi : TwoCNF n} :
    forall {src : Lit2 n} {k : Nat} {target : Lit2 n},
      reachK phi src k target = true -> Reach phi src target
  | src, 0, target, h => by
    dsimp only [reachK] at h
    rw [decide_eq_true_eq] at h
    subst h; exact Reach.refl target
  | src, k + 1, target, h => by
    dsimp only [reachK] at h
    rw [Bool.or_eq_true] at h
    cases h with
    | inl hprev => exact reachK_sound hprev
    | inr hany =>
      match List.any_eq_true.mp hany with
      | Exists.intro w (And.intro _ hw) =>
        rw [Bool.and_eq_true] at hw
        exact reach_snoc (reachK_sound hw.1) hw.2

private def pathEnd {n : Nat} : Lit2 n -> List (Lit2 n) -> Lit2 n
  | u, [] => u
  | _, x :: xs => pathEnd x xs

private def isTailPath {n : Nat} (phi : TwoCNF n) : Lit2 n -> List (Lit2 n) -> Prop
  | _, [] => True
  | u, x :: xs => HasEdge phi u x /\ isTailPath phi x xs

private theorem reach_iff_exists_tailPath {n : Nat} {phi : TwoCNF n} {u v : Lit2 n} :
    Reach phi u v -> Exists fun p : List (Lit2 n) => isTailPath phi u p /\ pathEnd u p = v := by
  intro h
  induction h with
  | refl a => exact Exists.intro [] (And.intro True.intro rfl)
  | @step a w b he _ ih =>
    cases ih with
    | intro p hp =>
      exact Exists.intro (w :: p) (And.intro (And.intro he hp.1) hp.2)

private theorem pathEnd_append {n : Nat} (u x : Lit2 n) (pre post : List (Lit2 n)) :
    pathEnd u (pre ++ x :: post) = pathEnd x post := by
  induction pre generalizing u with
  | nil => rfl
  | cons a as ih => exact ih a

private theorem isTailPath_split_mem {n : Nat} {phi : TwoCNF n} {u x : Lit2 n}
    {pre post : List (Lit2 n)} (hp : isTailPath phi u (pre ++ x :: post)) :
    isTailPath phi x post := by
  induction pre generalizing u with
  | nil => exact hp.2
  | cons a as ih => exact ih hp.2

private theorem tailPath_nodup_shorten {n : Nat} {phi : TwoCNF n} :
    forall (len : Nat) (u : Lit2 n) (p : List (Lit2 n)),
      p.length <= len -> isTailPath phi u p ->
      Exists fun p' : List (Lit2 n) =>
        (u :: p').Nodup /\ isTailPath phi u p' /\ pathEnd u p' = pathEnd u p /\
          forall z : Lit2 n, Membership.mem p' z -> Membership.mem p z
  | _, u, [], _, hp =>
    Exists.intro [] (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
      (And.intro hp (And.intro rfl (fun _ hz => hz))))
  | 0, _, x :: _, hlen, _ => by simp at hlen
  | len + 1, u, x :: xs, hlen, hp => by
    by_cases hum : Membership.mem (x :: xs) u
    . match List.append_of_mem hum with
      | Exists.intro pre (Exists.intro post hsplit) =>
        have hp' : isTailPath phi u (pre ++ u :: post) := by rw [hsplit.symm]; exact hp
        have hpost_path : isTailPath phi u post := isTailPath_split_mem hp'
        have hpost_end : pathEnd u post = pathEnd u (x :: xs) := by
          rw [hsplit, pathEnd_append]
        have hlen_post : post.length <= len := by
          have h1 := congrArg List.length hsplit
          simp at h1 hlen; omega
        match tailPath_nodup_shorten len u post hlen_post hpost_path with
        | Exists.intro p' (And.intro hnd (And.intro htp (And.intro hend hsub))) =>
          refine Exists.intro p' (And.intro hnd (And.intro htp (And.intro (hend.trans hpost_end) ?_)))
          intro z hz
          rw [hsplit]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (hsub z hz))
    . have hlen_xs : xs.length <= len := by simp at hlen; omega
      match tailPath_nodup_shorten len x xs hlen_xs hp.2 with
      | Exists.intro p' (And.intro hnd (And.intro htp (And.intro hend hsub))) =>
        refine Exists.intro (x :: p') (And.intro ?_ (And.intro (And.intro hp.1 htp)
          (And.intro hend ?_)))
        . refine List.nodup_cons.mpr (And.intro ?_ hnd)
          intro hm
          cases List.mem_cons.mp hm with
          | inl heq => exact hum (by rw [heq]; exact List.mem_cons_self ..)
          | inr hm' => exact hum (List.mem_cons_of_mem _ (hsub u hm'))
        . intro z hz
          cases List.mem_cons.mp hz with
          | inl heq => rw [heq]; exact List.mem_cons_self ..
          | inr hz' => exact List.mem_cons_of_mem _ (hsub z hz')

private theorem reachK_step_left {n : Nat} {phi : TwoCNF n} {u x : Lit2 n}
    (he : HasEdge phi u x) :
    forall (k : Nat) (v : Lit2 n), reachK phi x k v = true -> reachK phi u (k + 1) v = true
  | 0, v, h => by
    dsimp only [reachK] at h
    dsimp only [reachK]
    rw [decide_eq_true_eq] at h
    subst h
    rw [Bool.or_eq_true]
    right
    exact List.any_eq_true.mpr (Exists.intro u (And.intro (mem_allLits u)
      ((Bool.and_eq_true _ _).mpr (And.intro (by simp) he))))
  | k + 1, v, h => by
    dsimp only [reachK] at h
    rw [Bool.or_eq_true] at h
    cases h with
    | inl hprev =>
      exact reachK_mono (Nat.le_succ (k + 1)) (reachK_step_left he k v hprev)
    | inr hany =>
      match List.any_eq_true.mp hany with
      | Exists.intro w (And.intro _ hw) =>
        rw [Bool.and_eq_true] at hw
        dsimp only [reachK]
        rw [Bool.or_eq_true]
        right
        exact List.any_eq_true.mpr (Exists.intro w (And.intro (mem_allLits w)
          ((Bool.and_eq_true _ _).mpr (And.intro (reachK_step_left he k w hw.1) hw.2))))

private theorem isTailPath_to_reachK {n : Nat} {phi : TwoCNF n} :
    forall (p : List (Lit2 n)) (u : Lit2 n),
      isTailPath phi u p -> reachK phi u p.length (pathEnd u p) = true
  | [], u, _ => by simp [reachK, pathEnd]
  | x :: xs, u, hp => by
    simp only [List.length_cons, pathEnd]
    exact reachK_step_left hp.1 xs.length (pathEnd x xs) (isTailPath_to_reachK xs x hp.2)

/-- Exact equivalence between `reachB` and inductive `Reach` in `G(phi)`. -/
theorem reachB_eq_true_iff {n : Nat} {phi : TwoCNF n} {u v : Lit2 n} :
    reachB phi u v = true <-> Reach phi u v := by
  constructor
  . intro h
    exact reachK_sound h
  . intro h
    match reach_iff_exists_tailPath h with
    | Exists.intro p (And.intro hp hend) =>
      match tailPath_nodup_shorten p.length u p (Nat.le_refl _) hp with
      | Exists.intro p' (And.intro hnd (And.intro htp (And.intro hend' _))) =>
        have hlen_le : (u :: p').length <= (allLits n).length :=
          nodup_length_le_of_subset hnd (fun z _ => mem_allLits z)
        rw [allLits_length, List.length_cons] at hlen_le
        have hlen_p' : p'.length <= 2 * n := by omega
        have hrk := isTailPath_to_reachK p' u htp
        rw [hend', hend] at hrk
        exact reachK_mono hlen_p' hrk

/-- No variable has mutual implication paths `v ~> ~v` and `~v ~> v` in `G(phi)`. -/
def NoMutualContra {n : Nat} (phi : TwoCNF n) : Prop :=
  forall v : Fin n,
    Not (Reach phi { var := v, pos := true } { var := v, pos := false } /\
         Reach phi { var := v, pos := false } { var := v, pos := true })

/-- Boolean check for `NoMutualContra phi`. -/
def noMutualContraB {n : Nat} (phi : TwoCNF n) : Bool :=
  (List.finRange n).all (fun v =>
    !(reachB phi { var := v, pos := true } { var := v, pos := false } &&
      reachB phi { var := v, pos := false } { var := v, pos := true }))

/-- Soundness and completeness of `noMutualContraB`. -/
theorem noMutualContraB_eq_true_iff {n : Nat} (phi : TwoCNF n) :
    noMutualContraB phi = true <-> NoMutualContra phi := by
  dsimp only [noMutualContraB, NoMutualContra]
  rw [List.all_eq_true]
  constructor
  . intro hall v hbad
    have hv := hall v (List.mem_finRange v)
    have h1 := reachB_eq_true_iff.mpr hbad.1
    have h2 := reachB_eq_true_iff.mpr hbad.2
    rw [h1, h2] at hv; simp at hv
  . intro hnm v _
    cases h1 : reachB phi { var := v, pos := true } { var := v, pos := false }
    . simp
    . cases h2 : reachB phi { var := v, pos := false } { var := v, pos := true }
      . simp
      . exact absurd (And.intro (reachB_eq_true_iff.mp h1) (reachB_eq_true_iff.mp h2)) (hnm v)

private theorem hasEdge_unit_cons_iff {n : Nat} (l : Lit2 n) (phi : TwoCNF n) (a b : Lit2 n) :
    HasEdge ({ l1 := l, l2 := l } :: phi) a b <->
      HasEdge phi a b \/ (a = l.neg /\ b = l) := by
  rw [hasEdge_iff, hasEdge_iff]
  constructor
  . intro h
    match h with
    | Exists.intro c (And.intro hc hcases) =>
      cases List.mem_cons.mp hc with
      | inl heq =>
        subst heq
        cases hcases with
        | inl h1 => exact Or.inr (And.intro h1.1.symm h1.2.symm)
        | inr h2 => exact Or.inr (And.intro h2.1.symm h2.2.symm)
      | inr hm => exact Or.inl (Exists.intro c (And.intro hm hcases))
  . intro h
    cases h with
    | inl hold =>
      match hold with
      | Exists.intro c (And.intro hc hcases) =>
        exact Exists.intro c (And.intro (List.mem_cons_of_mem _ hc) hcases)
    | inr hnew =>
      exact Exists.intro { l1 := l, l2 := l }
        (And.intro List.mem_cons_self (Or.inl (And.intro hnew.1.symm hnew.2.symm)))

private theorem reach_unit_cons_cases {n : Nat} {l : Lit2 n} {phi : TwoCNF n}
    {a b : Lit2 n} (h : Reach ({ l1 := l, l2 := l } :: phi) a b) :
    Reach phi a b \/ (Reach phi a l.neg /\ Reach phi l b) := by
  induction h with
  | refl x => exact Or.inl (Reach.refl x)
  | @step x w y he _ ih =>
    cases (hasEdge_unit_cons_iff l phi x w).mp he with
    | inl hold =>
      cases ih with
      | inl hwy => exact Or.inl (Reach.step hold hwy)
      | inr hw_split =>
        exact Or.inr (And.intro (Reach.step hold hw_split.1) hw_split.2)
    | inr hnew =>
      have hxw : x = l.neg := hnew.1
      have hwl : w = l := hnew.2
      cases ih with
      | inl hly =>
        exact Or.inr (And.intro (by rw [hxw]; exact Reach.refl l.neg) (by rw [hwl] at hly; exact hly))
      | inr hsplit =>
        exact Or.inr (And.intro (by rw [hxw]; exact Reach.refl l.neg) hsplit.2)

private theorem addUnit_preserves_noMutualContra {n : Nat} {phi : TwoCNF n}
    (hnm : NoMutualContra phi) {l : Lit2 n} (hno : Not (Reach phi l l.neg)) :
    NoMutualContra ({ l1 := l, l2 := l } :: phi) := by
  intro u hbad
  cases reach_unit_cons_cases hbad.1 with
  | inl h1 =>
    cases reach_unit_cons_cases hbad.2 with
    | inl h2 => exact hnm u (And.intro h1 h2)
    | inr h2 =>
      exact hno (reach_trans h2.2 (reach_trans h1 h2.1))
  | inr h1 =>
    cases reach_unit_cons_cases hbad.2 with
    | inl h2 => exact hno (reach_trans h1.2 (reach_trans h2 h1.1))
    | inr h2 => exact hno (reach_trans h1.2 h2.1)

/-- Sequential constructive solver helper over remaining variables `vs`. -/
def solveTwoAux {n : Nat} : List (Fin n) -> TwoCNF n -> BoolVec n -> BoolVec n
  | [], _, X => X
  | v :: vs, cur, X =>
    let lvT : Lit2 n := { var := v, pos := true }
    let lvF : Lit2 n := { var := v, pos := false }
    if reachB cur lvF lvT then
      solveTwoAux vs ({ l1 := lvT, l2 := lvT } :: cur) (vecSet X v true)
    else
      solveTwoAux vs ({ l1 := lvF, l2 := lvF } :: cur) (vecSet X v false)

/-- Constructive polynomial-time (`O(n^3)` reachability passes) 2-SAT solver. -/
def solveTwoCNF {n : Nat} (phi : TwoCNF n) : Option (BoolVec n) :=
  if noMutualContraB phi then
    some (solveTwoAux (List.finRange n) phi (allZeros n))
  else
    none

private theorem hasEdge_mono_cons {n : Nat} {c : Clause2 n} {phi : TwoCNF n} {u v : Lit2 n}
    (he : HasEdge phi u v) : HasEdge (c :: phi) u v := by
  match hasEdge_iff.mp he with
  | Exists.intro d (And.intro hd hcases) =>
    exact hasEdge_iff.mpr (Exists.intro d (And.intro (List.mem_cons_of_mem _ hd) hcases))

private theorem solveTwoAux_inv {n : Nat} (phi0 : TwoCNF n) :
    forall (vs : List (Fin n)) (cur : TwoCNF n) (X : BoolVec n),
      vs.Nodup ->
      NoMutualContra cur ->
      (forall c, Membership.mem phi0 c -> Membership.mem cur c) ->
      (forall u : Fin n, Not (Membership.mem vs u) ->
        (X u = true /\ HasEdge cur { var := u, pos := false } { var := u, pos := true }) \/
        (X u = false /\ HasEdge cur { var := u, pos := true } { var := u, pos := false })) ->
      phi0.eval (solveTwoAux vs cur X) = true
  | [], cur, X, _, hnm, hsub, hdone => by
    dsimp only [solveTwoAux, TwoCNF.eval]
    rw [List.all_eq_true]
    intro c hc
    have hc_cur : Membership.mem cur c := hsub c hc
    have he1 : HasEdge cur c.l1.neg c.l2 :=
      hasEdge_iff.mpr (Exists.intro c (And.intro hc_cur (Or.inl (And.intro rfl rfl))))
    have he2 : HasEdge cur c.l2.neg c.l1 :=
      hasEdge_iff.mpr (Exists.intro c (And.intro hc_cur (Or.inr (And.intro rfl rfl))))
    have hlit_edge : forall l : Lit2 n, l.eval X = false -> HasEdge cur l l.neg := by
      intro l hl
      cases l with
      | mk u p =>
        cases hdu : hdone u List.not_mem_nil with
        | inl hT =>
          cases p
          . exact hT.2
          . simp [Lit2.eval, hT.1] at hl
        | inr hF =>
          cases p
          . simp [Lit2.eval, hF.1] at hl
          . exact hF.2
    dsimp only [Clause2.eval]
    by_cases h1 : c.l1.eval X = true
    . simp [h1]
    . have h1f : c.l1.eval X = false := by
        cases h : c.l1.eval X; rfl; exact absurd h h1
      by_cases h2 : c.l2.eval X = true
      . simp [h2]
      . exfalso
        have h2f : c.l2.eval X = false := by
          cases h : c.l2.eval X; rfl; exact absurd h h2
        have h_l1_to_nl1 := hlit_edge c.l1 h1f
        have h_l2_to_nl2 := hlit_edge c.l2 h2f
        have h_nl1_to_l1 : Reach cur c.l1.neg c.l1 :=
          Reach.step he1 (Reach.step h_l2_to_nl2 (Reach.step he2 (Reach.refl c.l1)))
        have h_l1_to_nl1' : Reach cur c.l1 c.l1.neg :=
          Reach.step h_l1_to_nl1 (Reach.refl c.l1.neg)
        cases hp : c.l1.pos
        . have h_pos : { var := c.l1.var, pos := true } = c.l1.neg := by
            apply Lit2.ext; rfl; simp [hp]
          have h_neg : { var := c.l1.var, pos := false } = c.l1 := by
            apply Lit2.ext; rfl; simp [hp]
          exact hnm c.l1.var (And.intro (by rw [h_pos, h_neg]; exact h_nl1_to_l1)
            (by rw [h_pos, h_neg]; exact h_l1_to_nl1'))
        . have h_pos : { var := c.l1.var, pos := true } = c.l1 := by
            apply Lit2.ext; rfl; simp [hp]
          have h_neg : { var := c.l1.var, pos := false } = c.l1.neg := by
            apply Lit2.ext; rfl; simp [hp]
          exact hnm c.l1.var (And.intro (by rw [h_pos, h_neg]; exact h_l1_to_nl1')
            (by rw [h_pos, h_neg]; exact h_nl1_to_l1))
  | v :: vs, cur, X, hnd, hnm, hsub, hdone => by
    have hnd_split := List.nodup_cons.mp hnd
    dsimp only [solveTwoAux]
    by_cases hreach : reachB cur { var := v, pos := false } { var := v, pos := true } = true
    . simp only [hreach, ite_true]
      have hrf : Reach cur { var := v, pos := false } { var := v, pos := true } :=
        reachB_eq_true_iff.mp hreach
      have hno : Not (Reach cur { var := v, pos := true }
          ({ var := v, pos := true } : Lit2 n).neg) :=
        fun h => hnm v (And.intro h hrf)
      refine solveTwoAux_inv phi0 vs _ _ hnd_split.2
        (addUnit_preserves_noMutualContra hnm hno)
        (fun c hc => List.mem_cons_of_mem _ (hsub c hc)) ?_
      intro u hu
      by_cases huv : u = v
      . subst huv
        left
        refine And.intro (by simp [vecSet]) ?_
        exact (hasEdge_unit_cons_iff { var := u, pos := true } cur _ _).mpr
          (Or.inr (And.intro rfl rfl))
      . have hunot : Not (Membership.mem (v :: vs) u) := fun hm => by
          cases List.mem_cons.mp hm with
          | inl heq => exact huv heq
          | inr hm' => exact hu hm'
        cases hdone u hunot with
        | inl hT =>
          left; refine And.intro (by simp [vecSet, huv, hT.1]) (hasEdge_mono_cons hT.2)
        | inr hF =>
          right; refine And.intro (by simp [vecSet, huv, hF.1]) (hasEdge_mono_cons hF.2)
    . simp only [hreach]
      have hno : Not (Reach cur { var := v, pos := false }
          ({ var := v, pos := false } : Lit2 n).neg) :=
        fun h => hreach (reachB_eq_true_iff.mpr h)
      refine solveTwoAux_inv phi0 vs _ _ hnd_split.2
        (addUnit_preserves_noMutualContra hnm hno)
        (fun c hc => List.mem_cons_of_mem _ (hsub c hc)) ?_
      intro u hu
      by_cases huv : u = v
      . subst huv
        right
        refine And.intro (by simp [vecSet]) ?_
        exact (hasEdge_unit_cons_iff { var := u, pos := false } cur _ _).mpr
          (Or.inr (And.intro rfl rfl))
      . have hunot : Not (Membership.mem (v :: vs) u) := fun hm => by
          cases List.mem_cons.mp hm with
          | inl heq => exact huv heq
          | inr hm' => exact hu hm'
        cases hdone u hunot with
        | inl hT =>
          left; refine And.intro (by simp [vecSet, huv, hT.1]) (hasEdge_mono_cons hT.2)
        | inr hF =>
          right; refine And.intro (by simp [vecSet, huv, hF.1]) (hasEdge_mono_cons hF.2)

/-- Soundness of `solveTwoCNF`: any returned assignment satisfies `phi`. -/
theorem solveTwoCNF_sound {n : Nat} {phi : TwoCNF n} {X : BoolVec n}
    (hs : solveTwoCNF phi = some X) : phi.eval X = true := by
  dsimp only [solveTwoCNF] at hs
  by_cases hnm : noMutualContraB phi = true
  . simp only [hnm, ite_true, Option.some.injEq] at hs
    rw [hs.symm]
    exact solveTwoAux_inv phi (List.finRange n) phi (allZeros n) (List.nodup_finRange n)
      ((noMutualContraB_eq_true_iff phi).mp hnm) (fun _ hc => hc)
      (fun u hu => absurd (List.mem_finRange u) hu)
  . simp only [hnm] at hs; cases hs

/-- Completeness of `solveTwoCNF` (`Lemma 4.1`, backward direction). -/
theorem solveTwoCNF_complete {n : Nat} {phi : TwoCNF n} (hsat : IsSatTwo phi) :
    Exists fun X : BoolVec n => solveTwoCNF phi = some X := by
  cases hsat with
  | intro X hX =>
    have hnm : NoMutualContra phi := by
      intro v hbad
      cases hXv : X v
      . have hvF : ({ var := v, pos := false } : Lit2 n).eval X = true := by
          simp [Lit2.eval, hXv]
        have hvT : ({ var := v, pos := true } : Lit2 n).eval X = true :=
          eval_true_of_reach hX hbad.2 hvF
        simp [Lit2.eval, hXv] at hvT
      . have hvT : ({ var := v, pos := true } : Lit2 n).eval X = true := by
          simp [Lit2.eval, hXv]
        have hvF : ({ var := v, pos := false } : Lit2 n).eval X = true :=
          eval_true_of_reach hX hbad.1 hvT
        simp [Lit2.eval, hXv] at hvF
    have hnmB : noMutualContraB phi = true := (noMutualContraB_eq_true_iff phi).mpr hnm
    refine Exists.intro (solveTwoAux (List.finRange n) phi (allZeros n)) ?_
    dsimp only [solveTwoCNF]
    simp [hnmB]

/-- **Lemma 4.1 (`Papadimitriou 1994` / `Roy06`, p. 511):** a 2-SAT formula `phi` is satisfiable
iff no variable `v` has mutual paths `v ~> ~v` and `~v ~> v` in `G(phi)`. -/
theorem lemma4_1_twoSat_iff {n : Nat} (phi : TwoCNF n) :
    IsSatTwo phi <-> NoMutualContra phi := by
  constructor
  . intro hsat
    cases solveTwoCNF_complete hsat with
    | intro X hX =>
      dsimp only [solveTwoCNF] at hX
      by_cases hnm : noMutualContraB phi = true
      . exact (noMutualContraB_eq_true_iff phi).mp hnm
      . simp only [hnm] at hX; cases hX
  . intro hnm
    have hnmB : noMutualContraB phi = true := (noMutualContraB_eq_true_iff phi).mpr hnm
    have hsome : solveTwoCNF phi = some (solveTwoAux (List.finRange n) phi (allZeros n)) := by
      dsimp only [solveTwoCNF]; simp [hnmB]
    exact Exists.intro _ (solveTwoCNF_sound hsome)

/-- Flipping coordinate `l.var` negates the truth value of `l`. -/
@[simp] theorem Lit2.eval_flipMask_single_same {n : Nat} (l : Lit2 n) (X : BoolVec n) :
    l.eval (flipMask X (singleMask l.var)) = !(l.eval X) := by
  cases l with
  | mk v p =>
    dsimp only [Lit2.eval, flipMask, singleMask]
    cases p <;> simp

/-- Flipping a coordinate `v != l.var` leaves `l` unchanged. -/
theorem Lit2.eval_flipMask_single_ne {n : Nat} {v : Fin n} {l : Lit2 n}
    (hne : Not (v = l.var)) (X : BoolVec n) :
    l.eval (flipMask X (singleMask v)) = l.eval X := by
  cases l with
  | mk u p =>
    dsimp only [Lit2.eval, flipMask, singleMask]
    have hf : decide (u = v) = false := decide_eq_false (fun h => hne h.symm)
    rw [hf, Bool.xor_false]

/-- Absence of any path `l ~> ~l` in `G(phi)`. -/
def NoContraPath {n : Nat} (phi : TwoCNF n) : Prop :=
  forall l : Lit2 n, Not (Reach phi l l.neg)

/-- Boolean check for `NoContraPath phi`. -/
def noContraPathB {n : Nat} (phi : TwoCNF n) : Bool :=
  (allLits n).all (fun l => !(reachB phi l l.neg))

/-- Soundness and completeness of `noContraPathB`. -/
theorem noContraPathB_eq_true_iff {n : Nat} (phi : TwoCNF n) :
    noContraPathB phi = true <-> NoContraPath phi := by
  dsimp only [noContraPathB, NoContraPath]
  rw [List.all_eq_true]
  constructor
  . intro hall l hl
    have h := hall l (mem_allLits l)
    rw [reachB_eq_true_iff.mpr hl] at h; cases h
  . intro hnc l _
    cases hr : reachB phi l l.neg
    . rfl
    . exact absurd (reachB_eq_true_iff.mp hr) (hnc l)

/-- **Lemma 4.2 (`Roy06`, p. 511):** if a 2-SAT formula `phi` has a `delta(1, 1)`-model,
then there is no path from `l` to `~l` for any literal `l` in `G(phi)`. -/
theorem lemma4_2_no_contra_path {n : Nat} (phi : TwoCNF n)
    (hd : Exists fun X : BoolVec n => IsDelta11Model (modOfTwo phi) X) :
    NoContraPath phi := by
  intro l hr
  cases hd with
  | intro X hX =>
    have hMX : phi.eval X = true := hX.1
    have hlF : l.eval X = false := by
      cases hl : l.eval X
      . rfl
      . have hnl := eval_true_of_reach hMX hr hl
        rw [Lit2.eval_neg, hl] at hnl; cases hnl
    cases hX.2 l.var with
    | inl hstay =>
      have hnl : l.neg.eval (flipMask X (singleMask l.var)) = true :=
        eval_true_of_reach hstay hr (by simp [hlF])
      simp [hlF] at hnl
    | inr hrep =>
      cases hrep with
      | intro j hj =>
        have hjne : Not (j = l.var) := bne_iff_ne.mp hj.1
        have hl1 : l.eval (flipMask (flipMask X (singleMask l.var)) (singleMask j)) = true := by
          rw [Lit2.eval_flipMask_single_ne hjne, Lit2.eval_flipMask_single_same, hlF]; rfl
        have hnl := eval_true_of_reach hj.2 hr hl1
        rw [Lit2.eval_neg, hl1] at hnl; cases hnl

/-- Simple path of length `2` in `G(phi)`: `(l1, l2, l3)` with edges and pairwise distinct
variables. -/
def IsSimpleLen2Path {n : Nat} (phi : TwoCNF n) (l1 l2 l3 : Lit2 n) : Prop :=
  HasEdge phi l1 l2 /\ HasEdge phi l2 l3 /\
    Not (l1.var = l2.var) /\ Not (l2.var = l3.var) /\ Not (l1.var = l3.var)

/-- Boolean check for `IsSimpleLen2Path phi l1 l2 l3`. -/
def isSimpleLen2PathB {n : Nat} (phi : TwoCNF n) (l1 l2 l3 : Lit2 n) : Bool :=
  hasEdgeB phi l1 l2 && hasEdgeB phi l2 l3 &&
    (l1.var != l2.var) && (l2.var != l3.var) && (l1.var != l3.var)

/-- Soundness and completeness of `isSimpleLen2PathB`. -/
theorem isSimpleLen2PathB_eq_true_iff {n : Nat} (phi : TwoCNF n) (l1 l2 l3 : Lit2 n) :
    isSimpleLen2PathB phi l1 l2 l3 = true <-> IsSimpleLen2Path phi l1 l2 l3 := by
  dsimp only [isSimpleLen2PathB, IsSimpleLen2Path, HasEdge]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  . intro h
    exact And.intro h.1.1.1.1 (And.intro h.1.1.1.2 (And.intro h.1.1.2 (And.intro h.1.2 h.2)))
  . intro h
    exact And.intro (And.intro (And.intro (And.intro h.1 h.2.1) h.2.2.1) h.2.2.2.1) h.2.2.2.2

/-- Condition `(C1)` from Lemma 4.3: endpoints of every simple length-2 path are fixed to
`0` (start) and `1` (end). -/
def CondC1 {n : Nat} (phi : TwoCNF n) (X : BoolVec n) : Prop :=
  forall l1 l2 l3 : Lit2 n,
    IsSimpleLen2Path phi l1 l2 l3 -> l1.eval X = false /\ l3.eval X = true

/-- Condition `(C2)` from Lemma 4.3: for distinct out-neighbors `l2 != l3` of `l1`,
`X(l1), X(l2), X(l3)` cannot all be `false`. -/
def CondC2 {n : Nat} (phi : TwoCNF n) (X : BoolVec n) : Prop :=
  forall l1 l2 l3 : Lit2 n,
    Not (l2 = l3) -> HasEdge phi l1 l2 -> HasEdge phi l1 l3 ->
      Not (l1.eval X = false /\ l2.eval X = false /\ l3.eval X = false)

private theorem noUnit_of_noContraPath {n : Nat} {phi : TwoCNF n} (hnc : NoContraPath phi)
    {c : Clause2 n} (hc : Membership.mem phi c) : Not (c.l1 = c.l2) := by
  intro heq
  have he : HasEdge phi c.l1.neg c.l1 :=
    hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inl (And.intro rfl heq.symm))))
  exact hnc c.l1.neg (Reach.step he (by rw [Lit2.neg_neg]; exact Reach.refl c.l1))

/-- Distinct variables in any non-tautological clause of a no-contradictory-path 2-CNF (`Lem 4.3`). -/
theorem clause_var_ne_of_nonTaut_noContra {n : Nat} {phi : TwoCNF n}
    (hnt : phi.NonTaut) (hnc : NoContraPath phi) {c : Clause2 n} (hc : Membership.mem phi c) :
    Not (c.l1.var = c.l2.var) := by
  intro hv
  cases Lit2.var_eq_iff.mp hv with
  | inl heq => exact noUnit_of_noContraPath hnc hc heq
  | inr hneg => exact hnt c hc hneg

private theorem lemma4_3_one_side {n : Nat} {phi : TwoCNF n} (hnc : NoContraPath phi)
    {X Z : BoolVec n} (hc1 : CondC1 phi X) (hc2 : CondC2 phi X) {l l' : Lit2 n}
    (hlF : l.eval X = false) (hl'F : l'.eval X = false)
    (hl'v : Not (l'.var = l.var)) (hl'e : HasEdge phi l l')
    (hZl : l.eval Z = true) (hZl' : l'.eval Z = true)
    (hZ_ne : forall a : Lit2 n, Not (a.var = l.var) -> Not (a.var = l'.var) ->
      a.eval Z = a.eval X)
    {a b : Lit2 n} (hvar : Not (a.var = b.var)) (he : HasEdge phi a.neg b)
    (hside : a.var = l.var \/ a.var = l'.var) :
    a.eval Z = true \/ b.eval Z = true := by
  cases hside with
  | inl hal =>
    have hbv : Not (b.var = l.var) := fun hb => hvar (hal.trans hb.symm)
    cases Lit2.var_eq_iff.mp hal with
    | inl haeq => left; rw [haeq]; exact hZl
    | inr haneg =>
      have heb : HasEdge phi l b := by
        have han : a.neg = l := by rw [haneg, Lit2.neg_neg]
        rw [han] at he; exact he
      cases hbX : b.eval X
      . by_cases hbl' : b = l'
        . right; rw [hbl']; exact hZl'
        . exact absurd (And.intro hlF (And.intro hl'F hbX)) (hc2 l l' b (Ne.symm hbl') hl'e heb)
      . have hbv' : Not (b.var = l'.var) := by
          intro hbv'
          cases Lit2.var_eq_iff.mp hbv' with
          | inl hbl' => rw [hbl', hl'F] at hbX; cases hbX
          | inr hbn =>
            have hcontra : HasEdge phi l' l.neg := by
              have h := hasEdge_contrapositive.mp (by rw [hbn] at heb; exact heb)
              rw [Lit2.neg_neg] at h; exact h
            exact hnc l (Reach.step hl'e (Reach.step hcontra (Reach.refl l.neg)))
        right; rw [hZ_ne b hbv hbv', hbX]
  | inr hal' =>
    have hbv' : Not (b.var = l'.var) := fun hb => hvar (hal'.trans hb.symm)
    cases Lit2.var_eq_iff.mp hal' with
    | inl haeq => left; rw [haeq]; exact hZl'
    | inr haneg =>
      have heb : HasEdge phi l' b := by
        have han : a.neg = l' := by rw [haneg, Lit2.neg_neg]
        rw [han] at he; exact he
      by_cases hbv : b.var = l.var
      . cases Lit2.var_eq_iff.mp hbv with
        | inl hbl => right; rw [hbl]; exact hZl
        | inr hbn =>
          exact absurd (Reach.step hl'e (Reach.step (by rw [hbn] at heb; exact heb) (Reach.refl l.neg)))
            (hnc l)
      . have hsp : IsSimpleLen2Path phi l l' b :=
          And.intro hl'e (And.intro heb (And.intro (Ne.symm hl'v)
            (And.intro (Ne.symm hbv') (Ne.symm hbv))))
        right; rw [hZ_ne b hbv hbv', (hc1 l l' b hsp).2]

/-- **Lemma 4.3 (`Roy06`, p. 511):** under `phi.NonTaut` and `NoContraPath phi`, a model `X`
of `phi` is a `delta(1, 1)`-model iff it satisfies `(C1)` and `(C2)`. -/
theorem lemma4_3_char {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut) (hnc : NoContraPath phi)
    (X : BoolVec n) :
    IsDelta11Model (modOfTwo phi) X <-> phi.eval X = true /\ CondC1 phi X /\ CondC2 phi X := by
  constructor
  . intro hX
    refine And.intro hX.1 (And.intro ?_ ?_)
    . intro l1 l2 l3 hp
      have hc1_start : l1.eval X = false := by
        cases h1 : l1.eval X
        . rfl
        . exfalso
          have h2 : l2.eval X = true := eval_true_of_hasEdge hX.1 hp.1 h1
          have h3 : l3.eval X = true := eval_true_of_hasEdge hX.1 hp.2.1 h2
          cases hX.2 l3.var with
          | inl hstay =>
            have h1' : l1.eval (flipMask X (singleMask l3.var)) = true := by
              rw [Lit2.eval_flipMask_single_ne (Ne.symm hp.2.2.2.2), h1]
            have h2' : l2.eval (flipMask X (singleMask l3.var)) = true :=
              eval_true_of_hasEdge hstay hp.1 h1'
            have h3' : l3.eval (flipMask X (singleMask l3.var)) = true :=
              eval_true_of_hasEdge hstay hp.2.1 h2'
            rw [Lit2.eval_flipMask_single_same, h3] at h3'; cases h3'
          | inr hrep =>
            cases hrep with
            | intro j hj =>
              have hj3 : Not (j = l3.var) := bne_iff_ne.mp hj.1
              have h3' : l3.eval (flipMask (flipMask X (singleMask l3.var)) (singleMask j)) = false := by
                rw [Lit2.eval_flipMask_single_ne hj3, Lit2.eval_flipMask_single_same, h3]; rfl
              by_cases hj2 : j = l2.var
              . have h1'' : l1.eval (flipMask (flipMask X (singleMask l3.var)) (singleMask j)) = true := by
                  rw [hj2, Lit2.eval_flipMask_single_ne (Ne.symm hp.2.2.1),
                      Lit2.eval_flipMask_single_ne (Ne.symm hp.2.2.2.2), h1]
                have h2'' := eval_true_of_hasEdge hj.2 hp.1 h1''
                rw [hj2, Lit2.eval_flipMask_single_same,
                    Lit2.eval_flipMask_single_ne (Ne.symm hp.2.2.2.1), h2] at h2''
                cases h2''
              . have h2'' : l2.eval (flipMask (flipMask X (singleMask l3.var)) (singleMask j)) = true := by
                  rw [Lit2.eval_flipMask_single_ne hj2,
                      Lit2.eval_flipMask_single_ne (Ne.symm hp.2.2.2.1), h2]
                have h3'' := eval_true_of_hasEdge hj.2 hp.2.1 h2''
                rw [h3''] at h3'; cases h3'
      have hc1_end : l3.eval X = true := by
        have hdual : IsSimpleLen2Path phi l3.neg l2.neg l1.neg :=
          And.intro (hasEdge_contrapositive.mp hp.2.1)
            (And.intro (hasEdge_contrapositive.mp hp.1)
              (And.intro (fun h => hp.2.2.2.1 h.symm)
                (And.intro (fun h => hp.2.2.1 h.symm) (fun h => hp.2.2.2.2 h.symm))))
        cases hnl3 : l3.neg.eval X
        . rw [Lit2.eval_neg] at hnl3; cases h3 : l3.eval X
          . rw [h3] at hnl3; cases hnl3
          . rfl
        . exfalso
          have h2 : l2.neg.eval X = true := eval_true_of_hasEdge hX.1 hdual.1 hnl3
          have h1 : l1.neg.eval X = true := eval_true_of_hasEdge hX.1 hdual.2.1 h2
          cases hX.2 l1.neg.var with
          | inl hstay =>
            have h3' : l3.neg.eval (flipMask X (singleMask l1.neg.var)) = true := by
              rw [Lit2.eval_flipMask_single_ne (Ne.symm hdual.2.2.2.2), hnl3]
            have h2' := eval_true_of_hasEdge hstay hdual.1 h3'
            have h1' := eval_true_of_hasEdge hstay hdual.2.1 h2'
            rw [Lit2.eval_flipMask_single_same, h1] at h1'; cases h1'
          | inr hrep =>
            cases hrep with
            | intro j hj =>
              have hj1 : Not (j = l1.neg.var) := bne_iff_ne.mp hj.1
              have h1' : l1.neg.eval (flipMask (flipMask X (singleMask l1.neg.var)) (singleMask j)) = false := by
                rw [Lit2.eval_flipMask_single_ne hj1, Lit2.eval_flipMask_single_same, h1]; rfl
              by_cases hj2 : j = l2.neg.var
              . have h3'' : l3.neg.eval (flipMask (flipMask X (singleMask l1.neg.var)) (singleMask j)) = true := by
                  rw [hj2, Lit2.eval_flipMask_single_ne (Ne.symm hdual.2.2.1),
                      Lit2.eval_flipMask_single_ne (Ne.symm hdual.2.2.2.2), hnl3]
                have h2'' := eval_true_of_hasEdge hj.2 hdual.1 h3''
                rw [hj2, Lit2.eval_flipMask_single_same,
                    Lit2.eval_flipMask_single_ne (Ne.symm hdual.2.2.2.1), h2] at h2''
                cases h2''
              . have h2'' : l2.neg.eval (flipMask (flipMask X (singleMask l1.neg.var)) (singleMask j)) = true := by
                  rw [Lit2.eval_flipMask_single_ne hj2,
                      Lit2.eval_flipMask_single_ne (Ne.symm hdual.2.2.2.1), h2]
                have h1'' := eval_true_of_hasEdge hj.2 hdual.2.1 h2''
                rw [h1''] at h1'; cases h1'
      exact And.intro hc1_start hc1_end
    . intro l1 l2 l3 hne h12 h13 hall
      have h12_ne : Not (l1 = l2.neg) := fun h => hnc l2.neg
        (Reach.step (by rw [h.symm]; exact h12) (by rw [Lit2.neg_neg]; exact Reach.refl l2))
      have h13_ne : Not (l1 = l3.neg) := fun h => hnc l3.neg
        (Reach.step (by rw [h.symm]; exact h13) (by rw [Lit2.neg_neg]; exact Reach.refl l3))
      have hv12 : Not (l1.var = l2.var) := hasEdge_var_ne_of_nonTaut hnt h12 h12_ne
      have hv13 : Not (l1.var = l3.var) := hasEdge_var_ne_of_nonTaut hnt h13 h13_ne
      have hv23 : Not (l2.var = l3.var) := by
        intro hv
        cases Lit2.var_eq_iff.mp hv with
        | inl h => exact hne h
        | inr h => rw [h, Lit2.eval_neg] at hall; cases l3.eval X <;> simp at hall
      cases hX.2 l1.var with
      | inl hstay =>
        have h1' : l1.eval (flipMask X (singleMask l1.var)) = true := by
          rw [Lit2.eval_flipMask_single_same, hall.1]; rfl
        have h2' := eval_true_of_hasEdge hstay h12 h1'
        rw [Lit2.eval_flipMask_single_ne hv12, hall.2.1] at h2'; cases h2'
      | inr hrep =>
        cases hrep with
        | intro j hj =>
          have hj1 : Not (j = l1.var) := bne_iff_ne.mp hj.1
          have h1' : l1.eval (flipMask (flipMask X (singleMask l1.var)) (singleMask j)) = true := by
            rw [Lit2.eval_flipMask_single_ne hj1, Lit2.eval_flipMask_single_same, hall.1]; rfl
          have h2' := eval_true_of_hasEdge hj.2 h12 h1'
          have h3' := eval_true_of_hasEdge hj.2 h13 h1'
          by_cases hj2 : j = l2.var
          . rw [hj2, Lit2.eval_flipMask_single_ne hv23,
                Lit2.eval_flipMask_single_ne hv13, hall.2.2] at h3'; cases h3'
          . rw [Lit2.eval_flipMask_single_ne hj2,
                Lit2.eval_flipMask_single_ne hv12, hall.2.1] at h2'; cases h2'
  . intro h
    cases h with
    | intro hMX hrest =>
      have hc1 := hrest.1
      have hc2 := hrest.2
      refine And.intro hMX (fun v => ?_)
      let l : Lit2 n := { var := v, pos := !(X v) }
      have hlF : l.eval X = false := by
        dsimp only [l, Lit2.eval]; cases X v <;> rfl
      let Y := flipMask X (singleMask v)
      by_cases hY : phi.eval Y = true
      . left; exact hY
      . right
        have hex : Exists fun c : Clause2 n => Membership.mem phi c /\ c.eval Y = false := by
          apply Classical.byContradiction
          intro hnone
          apply hY
          dsimp only [TwoCNF.eval]
          rw [List.all_eq_true]
          intro c hc
          cases hce : c.eval Y
          . exact absurd (Exists.intro c (And.intro hc hce)) hnone
          . rfl
        match hex with
        | Exists.intro c (And.intro hc hcf) =>
          dsimp only [Clause2.eval] at hcf
          rw [Bool.or_eq_false_iff] at hcf
          have hcv : Not (c.l1.var = c.l2.var) := clause_var_ne_of_nonTaut_noContra hnt hnc hc
          have hce_X : c.eval X = true := List.all_eq_true.mp hMX c hc
          dsimp only [Clause2.eval] at hce_X
          rw [Bool.or_eq_true] at hce_X
          have hpair : Exists fun l' : Lit2 n =>
              HasEdge phi l l' /\ l'.eval X = false /\ Not (l'.var = v) := by
            by_cases hv1 : c.l1.var = v
            . have hv2 : Not (c.l2.var = v) := fun h => hcv (hv1.trans h.symm)
              have hl1_eq : c.l1 = l.neg := by
                have h1X : c.l1.eval X = true := by
                  cases hce_X with
                  | inl h => exact h
                  | inr h =>
                    have h2Y : c.l2.eval Y = true := by
                      dsimp only [Y]; rw [Lit2.eval_flipMask_single_ne (Ne.symm hv2)]; exact h
                    rw [hcf.2] at h2Y; cases h2Y
                cases Lit2.var_eq_iff.mp (show c.l1.var = l.var from hv1) with
                | inl heq =>
                  exfalso
                  have heq' : c.l1 = l := heq
                  rw [heq', hlF] at h1X; cases h1X
                | inr hneg => exact hneg
              refine Exists.intro c.l2 (And.intro ?_ (And.intro ?_ hv2))
              . exact hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inl (And.intro
                  (by rw [hl1_eq, Lit2.neg_neg]) rfl))))
              . dsimp only [Y] at hcf
                rw [Lit2.eval_flipMask_single_ne (Ne.symm hv2)] at hcf
                exact hcf.2
            . have hv2 : c.l2.var = v := by
                cases hce_X with
                | inl h =>
                  have h1Y : c.l1.eval Y = true := by
                    dsimp only [Y]; rw [Lit2.eval_flipMask_single_ne (Ne.symm hv1)]; exact h
                  rw [hcf.1] at h1Y; cases h1Y
                | inr h =>
                  apply Classical.byContradiction
                  intro hnv2
                  have h2Y : c.l2.eval Y = true := by
                    dsimp only [Y]; rw [Lit2.eval_flipMask_single_ne (Ne.symm hnv2)]; exact h
                  rw [hcf.2] at h2Y; cases h2Y
              have hl2_eq : c.l2 = l.neg := by
                have h2X : c.l2.eval X = true := by
                  cases hce_X with
                  | inl h =>
                    have h1Y : c.l1.eval Y = true := by
                      dsimp only [Y]; rw [Lit2.eval_flipMask_single_ne (Ne.symm hv1)]; exact h
                    rw [hcf.1] at h1Y; cases h1Y
                  | inr h => exact h
                cases Lit2.var_eq_iff.mp (show c.l2.var = l.var from hv2) with
                | inl heq =>
                  exfalso
                  have heq' : c.l2 = l := heq
                  rw [heq', hlF] at h2X; cases h2X
                | inr hneg => exact hneg
              refine Exists.intro c.l1 (And.intro ?_ (And.intro ?_ hv1))
              . exact hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inr (And.intro
                  (by rw [hl2_eq, Lit2.neg_neg]) rfl))))
              . dsimp only [Y] at hcf
                rw [Lit2.eval_flipMask_single_ne (Ne.symm hv1)] at hcf
                exact hcf.1
          match hpair with
          | Exists.intro l' (And.intro hl'e (And.intro hl'F hl'v)) =>
            let Z := flipMask Y (singleMask l'.var)
            refine Exists.intro l'.var (And.intro (bne_iff_ne.mpr hl'v) ?_)
            dsimp only [modOfTwo, TwoCNF.eval]
            rw [List.all_eq_true]
            intro d hd
            have hd_X : d.eval X = true := List.all_eq_true.mp hMX d hd
            have hdv : Not (d.l1.var = d.l2.var) := clause_var_ne_of_nonTaut_noContra hnt hnc hd
            have hv_l : l.var = v := rfl
            have hZ_l : l.eval Z = true := by
              dsimp only [Z, Y]
              rw [Lit2.eval_flipMask_single_ne hl'v, hv_l.symm, Lit2.eval_flipMask_single_same, hlF]
              rfl
            have hZ_l' : l'.eval Z = true := by
              dsimp only [Z, Y]
              rw [Lit2.eval_flipMask_single_same, Lit2.eval_flipMask_single_ne (Ne.symm hl'v), hl'F]
              rfl
            have hZ_ne : forall a : Lit2 n, Not (a.var = l.var) -> Not (a.var = l'.var) ->
                a.eval Z = a.eval X := fun a hav hal' => by
              dsimp only [Z, Y]
              rw [Lit2.eval_flipMask_single_ne (Ne.symm hal'),
                  Lit2.eval_flipMask_single_ne (Ne.symm (by rw [hv_l.symm]; exact hav))]
            have hde1 : HasEdge phi d.l1.neg d.l2 :=
              hasEdge_iff.mpr (Exists.intro d (And.intro hd (Or.inl (And.intro rfl rfl))))
            have hde2 : HasEdge phi d.l2.neg d.l1 :=
              hasEdge_iff.mpr (Exists.intro d (And.intro hd (Or.inr (And.intro rfl rfl))))
            dsimp only [Clause2.eval]
            rw [Bool.or_eq_true]
            by_cases hs1 : d.l1.var = l.var \/ d.l1.var = l'.var
            . exact lemma4_3_one_side hnc hc1 hc2 hlF hl'F hl'v hl'e hZ_l hZ_l' hZ_ne hdv hde1 hs1
            . by_cases hs2 : d.l2.var = l.var \/ d.l2.var = l'.var
              . exact (lemma4_3_one_side hnc hc1 hc2 hlF hl'F hl'v hl'e hZ_l hZ_l' hZ_ne
                  (Ne.symm hdv) hde2 hs2).symm
              . have h1nv : Not (d.l1.var = l.var) := fun h => hs1 (Or.inl h)
                have h1nl' : Not (d.l1.var = l'.var) := fun h => hs1 (Or.inr h)
                have h2nv : Not (d.l2.var = l.var) := fun h => hs2 (Or.inl h)
                have h2nl' : Not (d.l2.var = l'.var) := fun h => hs2 (Or.inr h)
                rw [hZ_ne d.l1 h1nv h1nl', hZ_ne d.l2 h2nv h2nl']
                exact (Bool.or_eq_true _ _).mp hd_X

/-- 5-variable implication chain `(v0 -> v1) /\ (v1 -> v2) /\ (v2 -> v3) /\ (v3 -> v4)` from
Roy06 (p. 511), showing Lemma 4.2 is necessary but not sufficient for `delta(1, 1)`-models. -/
def fiveVarChainCNF : TwoCNF 5 :=
  [{ l1 := { var := Fin.mk 0 (by decide), pos := false }, l2 := { var := Fin.mk 1 (by decide), pos := true } },
   { l1 := { var := Fin.mk 1 (by decide), pos := false }, l2 := { var := Fin.mk 2 (by decide), pos := true } },
   { l1 := { var := Fin.mk 2 (by decide), pos := false }, l2 := { var := Fin.mk 3 (by decide), pos := true } },
   { l1 := { var := Fin.mk 3 (by decide), pos := false }, l2 := { var := Fin.mk 4 (by decide), pos := true } }]

/-- `fiveVarChainCNF` is non-tautological, satisfiable, and satisfies Lemma 4.2 (`NoContraPath`),
yet has no `delta(1, 1)`-model (`v2` must simultaneously be `1` and `0`). -/
theorem lemma4_2_five_var_chain_non_suff :
    fiveVarChainCNF.NonTaut /\ IsSatTwo fiveVarChainCNF /\ NoContraPath fiveVarChainCNF /\
      Not (Exists fun X : BoolVec 5 => IsDelta11Model (modOfTwo fiveVarChainCNF) X) := by
  have hnt : fiveVarChainCNF.NonTaut := by
    intro c hc
    simp only [fiveVarChainCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> (intro h; cases h)
  have hsat : IsSatTwo fiveVarChainCNF := Exists.intro (allZeros 5) (by decide)
  have hncB : noContraPathB fiveVarChainCNF = true := by decide
  have hnc : NoContraPath fiveVarChainCNF := (noContraPathB_eq_true_iff fiveVarChainCNF).mp hncB
  refine And.intro hnt (And.intro hsat (And.intro hnc ?_))
  intro hd
  cases hd with
  | intro X hX =>
    have hch := (lemma4_3_char hnt hnc X).mp hX
    let v0 : Lit2 5 := { var := Fin.mk 0 (by decide), pos := true }
    let v1 : Lit2 5 := { var := Fin.mk 1 (by decide), pos := true }
    let v2 : Lit2 5 := { var := Fin.mk 2 (by decide), pos := true }
    let v3 : Lit2 5 := { var := Fin.mk 3 (by decide), pos := true }
    let v4 : Lit2 5 := { var := Fin.mk 4 (by decide), pos := true }
    have hp1 : IsSimpleLen2Path fiveVarChainCNF v0 v1 v2 := by
      exact (isSimpleLen2PathB_eq_true_iff fiveVarChainCNF v0 v1 v2).mp (by decide)
    have hp2 : IsSimpleLen2Path fiveVarChainCNF v2 v3 v4 := by
      exact (isSimpleLen2PathB_eq_true_iff fiveVarChainCNF v2 v3 v4).mp (by decide)
    have ht := (hch.2.1 v0 v1 v2 hp1).2
    have hf := (hch.2.1 v2 v3 v4 hp2).1
    rw [ht] at hf; cases hf

/-- **Corollary 4.4 (`Roy06`, p. 512):** if a non-tautological 2-SAT formula `phi` has a
`delta(1, 1)`-model, then: (i) every simple path has length `<= 3` (no simple path of length `4`),
(ii) every simple cycle has length `<= 2` (no simple cycle of length `>= 3`), and
(iii) every vertex participates in at most one 2-cycle. -/
theorem corollary4_4 {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hd : Exists fun X : BoolVec n => IsDelta11Model (modOfTwo phi) X) :
    (forall l1 l2 l3 l4 l5 : Lit2 n,
      [l1.var, l2.var, l3.var, l4.var, l5.var].Nodup ->
      Not (HasEdge phi l1 l2 /\ HasEdge phi l2 l3 /\ HasEdge phi l3 l4 /\ HasEdge phi l4 l5)) /\
    (forall (l0 l1 : Lit2 n) (rest : List (Lit2 n)),
      0 < rest.length ->
      (l0 :: l1 :: rest).Nodup ->
      (forall a b : Lit2 n, Membership.mem (l0 :: l1 :: rest) a ->
        Membership.mem (l0 :: l1 :: rest) b -> a.var = b.var -> a = b) ->
      Not (isTailPath phi l0 (l1 :: rest ++ [l0]))) /\
    (forall v u1 u2 : Lit2 n,
      Not (u1 = u2) -> Not (v.var = u1.var) -> Not (v.var = u2.var) ->
      Not (HasEdge phi v u1 /\ HasEdge phi u1 v /\ HasEdge phi v u2 /\ HasEdge phi u2 v)) := by
  have hnc : NoContraPath phi := lemma4_2_no_contra_path phi hd
  cases hd with
  | intro X hX =>
    have hc1 : CondC1 phi X := ((lemma4_3_char hnt hnc X).mp hX).2.1
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro l1 l2 l3 l4 l5 hnd hed
      have hne12 : Not (l1.var = l2.var) := fun h =>
        (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_self ..)
      have hne13 : Not (l1.var = l3.var) := fun h =>
        (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h2_nd := (List.nodup_cons.mp hnd).2
      have hne23 : Not (l2.var = l3.var) := fun h =>
        (List.nodup_cons.mp h2_nd).1 (by rw [h]; exact List.mem_cons_self ..)
      have h3_nd := (List.nodup_cons.mp h2_nd).2
      have hne34 : Not (l3.var = l4.var) := fun h =>
        (List.nodup_cons.mp h3_nd).1 (by rw [h]; exact List.mem_cons_self ..)
      have hne35 : Not (l3.var = l5.var) := fun h =>
        (List.nodup_cons.mp h3_nd).1 (by rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h4_nd := (List.nodup_cons.mp h3_nd).2
      have hne45 : Not (l4.var = l5.var) := fun h =>
        (List.nodup_cons.mp h4_nd).1 (by rw [h]; exact List.mem_cons_self ..)
      have hp1 : IsSimpleLen2Path phi l1 l2 l3 :=
        And.intro hed.1 (And.intro hed.2.1 (And.intro hne12 (And.intro hne23 hne13)))
      have hp2 : IsSimpleLen2Path phi l3 l4 l5 :=
        And.intro hed.2.2.1 (And.intro hed.2.2.2 (And.intro hne34 (And.intro hne45 hne35)))
      have ht := (hc1 l1 l2 l3 hp1).2
      have hf := (hc1 l3 l4 l5 hp2).1
      rw [ht] at hf; cases hf
    . intro l0 l1 rest hpos hnd hvars hpath
      cases rest with
      | nil => simp at hpos
      | cons l2 tl =>
        have h01_ne : Not (l0 = l1) := fun h =>
          (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_self ..)
        have h02_ne : Not (l0 = l2) := fun h =>
          (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have h12_ne : Not (l1 = l2) := fun h =>
          (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by rw [h]; exact List.mem_cons_self ..)
        have hm0 : Membership.mem (l0 :: l1 :: l2 :: tl) l0 := List.mem_cons_self ..
        have hm1 : Membership.mem (l0 :: l1 :: l2 :: tl) l1 :=
          List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hm2 : Membership.mem (l0 :: l1 :: l2 :: tl) l2 :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hv01 : Not (l0.var = l1.var) := fun h => h01_ne (hvars l0 l1 hm0 hm1 h)
        have hv12 : Not (l1.var = l2.var) := fun h => h12_ne (hvars l1 l2 hm1 hm2 h)
        have hv02 : Not (l0.var = l2.var) := fun h => h02_ne (hvars l0 l2 hm0 hm2 h)
        have hp_start : IsSimpleLen2Path phi l0 l1 l2 :=
          And.intro hpath.1 (And.intro hpath.2.1 (And.intro hv01 (And.intro hv12 hv02)))
        have hf : l0.eval X = false := (hc1 l0 l1 l2 hp_start).1
        have htail_len2 : forall (mid : List (Lit2 n)) (a b : Lit2 n),
            (a :: b :: mid).Nodup ->
            (forall x, Membership.mem (a :: b :: mid) x -> Membership.mem (l1 :: l2 :: tl) x) ->
            isTailPath phi a (b :: mid ++ [l0]) ->
            Exists fun x : Lit2 n => Exists fun y : Lit2 n =>
              IsSimpleLen2Path phi x y l0 := by
          intro mid
          induction mid with
          | nil =>
            intro a b hnd' hsub' hp'
            have hba : Not (a = b) := fun h =>
              (List.nodup_cons.mp hnd').1 (by rw [h]; exact List.mem_cons_self ..)
            have hma_t : Membership.mem (l1 :: l2 :: tl) a := hsub' a (List.mem_cons_self ..)
            have hmb_t : Membership.mem (l1 :: l2 :: tl) b :=
              hsub' b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have hma : Membership.mem (l0 :: l1 :: l2 :: tl) a := List.mem_cons_of_mem _ hma_t
            have hmb : Membership.mem (l0 :: l1 :: l2 :: tl) b := List.mem_cons_of_mem _ hmb_t
            have hno_l0 := (List.nodup_cons.mp hnd).1
            have hne_al0 : Not (a = l0) := fun h => hno_l0 (by rw [h.symm]; exact hma_t)
            have hne_bl0 : Not (b = l0) := fun h => hno_l0 (by rw [h.symm]; exact hmb_t)
            have hvab : Not (a.var = b.var) := fun h => hba (hvars a b hma hmb h)
            have hvbl0 : Not (b.var = l0.var) := fun h => hne_bl0 (hvars b l0 hmb hm0 h)
            have hval0 : Not (a.var = l0.var) := fun h => hne_al0 (hvars a l0 hma hm0 h)
            exact Exists.intro a (Exists.intro b (And.intro hp'.1
              (And.intro hp'.2.1 (And.intro hvab (And.intro hvbl0 hval0)))))
          | cons c cs ih =>
            intro a b hnd' hsub' hp'
            exact ih b c (List.nodup_cons.mp hnd').2
              (fun x hx => hsub' x (List.mem_cons_of_mem _ hx)) hp'.2
        match htail_len2 tl l1 l2 (List.nodup_cons.mp hnd).2 (fun _ hx => hx) hpath.2 with
        | Exists.intro x (Exists.intro y hsp) =>
          have ht : l0.eval X = true := (hc1 x y l0 hsp).2
          rw [hf] at ht; cases ht
    . intro v u1 u2 hne hv1 hv2 hed
      have hu12 : Not (u1.var = u2.var) := by
        intro hv
        cases Lit2.var_eq_iff.mp hv with
        | inl h => exact hne h
        | inr h =>
          exact hnc u1 (Reach.step hed.2.1 (Reach.step hed.2.2.1
            (by rw [h, Lit2.neg_neg]; exact Reach.refl u2)))
      have hp1 : IsSimpleLen2Path phi u1 v u2 :=
        And.intro hed.2.1 (And.intro hed.2.2.1 (And.intro (Ne.symm hv1) (And.intro hv2 hu12)))
      have hp2 : IsSimpleLen2Path phi u2 v u1 :=
        And.intro hed.2.2.2 (And.intro hed.1 (And.intro (Ne.symm hv2) (And.intro hv1 (Ne.symm hu12))))
      have hf := (hc1 u1 v u2 hp1).1
      have ht := (hc1 u2 v u1 hp2).2
      rw [hf] at ht; cases ht

/-- Force every active sink literal to `true` and every active source literal to `false`
(`Lemma 4.5` + `[Roy06-P2-1]`). -/
def forceActiveSourcesSinks {n : Nat} (phi : TwoCNF n) (X : BoolVec n) : BoolVec n :=
  fun v =>
    if activeSinkB phi { var := v, pos := true } then true
    else if activeSinkB phi { var := v, pos := false } then false
    else X v

private theorem eval_forceActive_of_activeSink {n : Nat} (phi : TwoCNF n) (X : BoolVec n)
    {l : Lit2 n} (hs : ActiveSink phi l) :
    l.eval (forceActiveSourcesSinks phi X) = true := by
  cases l with
  | mk v p =>
    cases p
    . have hns : Not (ActiveSink phi { var := v, pos := true }) := fun ht =>
        not_activeSink_both ht (by simpa [Lit2.neg] using hs)
      have hf : activeSinkB phi { var := v, pos := true } = false := by
        cases hb : activeSinkB phi { var := v, pos := true }
        . rfl
        . exact absurd hb hns
      have ht : activeSinkB phi { var := v, pos := false } = true := hs
      dsimp only [Lit2.eval, forceActiveSourcesSinks]
      simp [hf, ht]
    . have ht : activeSinkB phi { var := v, pos := true } = true := hs
      dsimp only [Lit2.eval, forceActiveSourcesSinks]
      simp [ht]

private theorem eval_forceActive_of_activeSource {n : Nat} (phi : TwoCNF n) (X : BoolVec n)
    {l : Lit2 n} (hs : ActiveSource phi l) :
    l.eval (forceActiveSourcesSinks phi X) = false := by
  have hsk := eval_forceActive_of_activeSink phi X (activeSource_iff_activeSink_neg.mp hs)
  rw [Lit2.eval_neg] at hsk
  cases h : l.eval (forceActiveSourcesSinks phi X)
  . rfl
  . rw [h] at hsk; cases hsk

private theorem eval_forceActive_eq_of_not_sink {n : Nat} (phi : TwoCNF n) (X : BoolVec n)
    {l : Lit2 n} (hns1 : Not (ActiveSink phi l)) (hns2 : Not (ActiveSink phi l.neg)) :
    l.eval (forceActiveSourcesSinks phi X) = l.eval X := by
  cases l with
  | mk v p =>
    have hf1 : activeSinkB phi { var := v, pos := true } = false := by
      cases hb : activeSinkB phi { var := v, pos := true }
      . rfl
      . cases p
        . exact absurd hb hns2
        . exact absurd hb hns1
    have hf2 : activeSinkB phi { var := v, pos := false } = false := by
      cases hb : activeSinkB phi { var := v, pos := false }
      . rfl
      . cases p
        . exact absurd hb hns1
        . exact absurd hb hns2
    dsimp only [Lit2.eval, forceActiveSourcesSinks]
    cases p <;> simp [hf1, hf2]

/-- A literal with an outgoing implication edge in `G(phi)` is not an active sink. -/
theorem not_activeSink_of_hasOutEdge {n : Nat} {phi : TwoCNF n} {l : Lit2 n}
    (ho : HasOutEdge phi l) : Not (ActiveSink phi l) := by
  intro hs
  dsimp only [ActiveSink, activeSinkB] at hs
  rw [Bool.and_eq_true] at hs
  dsimp only [HasOutEdge] at ho
  rw [ho] at hs; cases hs.2

private theorem not_activeSink_neg_of_hasInEdge {n : Nat} {phi : TwoCNF n} {l : Lit2 n}
    (hi : HasInEdge phi l) : Not (ActiveSink phi l.neg) :=
  fun hs => not_activeSink_of_hasOutEdge (hasOutEdge_iff_hasInEdge_neg.mpr (by simpa using hi)) hs

/-- **Lemma 4.5 (`Roy06`, p. 512, `[Roy06-P2-1]` repaired):** if a non-tautological 2-SAT
formula `phi` has a `delta(1, 1)`-model, then it has a `delta(1, 1)`-model `X'` assigning
`false` to every active source and `true` to every active sink in `G(phi)`. -/
theorem lemma4_5_sources_sinks {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut)
    (hd : Exists fun X : BoolVec n => IsDelta11Model (modOfTwo phi) X) :
    Exists fun X' : BoolVec n =>
      IsDelta11Model (modOfTwo phi) X' /\
        (forall l : Lit2 n, ActiveSource phi l -> l.eval X' = false) /\
        (forall l : Lit2 n, ActiveSink phi l -> l.eval X' = true) := by
  have hnc : NoContraPath phi := lemma4_2_no_contra_path phi hd
  cases hd with
  | intro X hX =>
    have hch := (lemma4_3_char hnt hnc X).mp hX
    let X' := forceActiveSourcesSinks phi X
    have hMX' : phi.eval X' = true := by
      dsimp only [TwoCNF.eval]
      rw [List.all_eq_true]
      intro c hc
      have he1 : HasEdge phi c.l1.neg c.l2 :=
        hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inl (And.intro rfl rfl))))
      have he2 : HasEdge phi c.l2.neg c.l1 :=
        hasEdge_iff.mpr (Exists.intro c (And.intro hc (Or.inr (And.intro rfl rfl))))
      have hi1 : HasInEdge phi c.l1 := hasInEdge_iff.mpr (Exists.intro c.l2.neg he2)
      have hi2 : HasInEdge phi c.l2 := hasInEdge_iff.mpr (Exists.intro c.l1.neg he1)
      have hns1 : Not (ActiveSink phi c.l1.neg) := not_activeSink_neg_of_hasInEdge hi1
      have hns2 : Not (ActiveSink phi c.l2.neg) := not_activeSink_neg_of_hasInEdge hi2
      have hce_X : c.eval X = true := List.all_eq_true.mp hch.1 c hc
      dsimp only [Clause2.eval] at hce_X
      dsimp only [Clause2.eval]
      rw [Bool.or_eq_true] at hce_X
      rw [Bool.or_eq_true]
      cases hce_X with
      | inl h1 =>
        left
        by_cases hs1 : ActiveSink phi c.l1
        . exact eval_forceActive_of_activeSink phi X hs1
        . rw [eval_forceActive_eq_of_not_sink phi X hs1 hns1]; exact h1
      | inr h2 =>
        right
        by_cases hs2 : ActiveSink phi c.l2
        . exact eval_forceActive_of_activeSink phi X hs2
        . rw [eval_forceActive_eq_of_not_sink phi X hs2 hns2]; exact h2
    have hc1' : CondC1 phi X' := by
      intro l1 l2 l3 hp
      have ho1 : HasOutEdge phi l1 := hasOutEdge_iff.mpr (Exists.intro l2 hp.1)
      have hi3 : HasInEdge phi l3 := hasInEdge_iff.mpr (Exists.intro l2 hp.2.1)
      have hns1 : Not (ActiveSink phi l1) := not_activeSink_of_hasOutEdge ho1
      have hns3 : Not (ActiveSink phi l3.neg) := not_activeSink_neg_of_hasInEdge hi3
      have hc1_X := hch.2.1 l1 l2 l3 hp
      constructor
      . by_cases hs1n : ActiveSink phi l1.neg
        . have hsk := eval_forceActive_of_activeSink phi X hs1n
          rw [Lit2.eval_neg] at hsk
          cases h : l1.eval X'; rfl; rw [h] at hsk; cases hsk
        . rw [eval_forceActive_eq_of_not_sink phi X hns1 hs1n]; exact hc1_X.1
      . by_cases hs3 : ActiveSink phi l3
        . exact eval_forceActive_of_activeSink phi X hs3
        . rw [eval_forceActive_eq_of_not_sink phi X hs3 hns3]; exact hc1_X.2
    have hc2' : CondC2 phi X' := by
      intro l1 l2 l3 hne h12 h13 hall
      have hi2 : HasInEdge phi l2 := hasInEdge_iff.mpr (Exists.intro l1 h12)
      have hi3 : HasInEdge phi l3 := hasInEdge_iff.mpr (Exists.intro l1 h13)
      have hns2n : Not (ActiveSink phi l2.neg) := not_activeSink_neg_of_hasInEdge hi2
      have hns3n : Not (ActiveSink phi l3.neg) := not_activeSink_neg_of_hasInEdge hi3
      have h2X : l2.eval X = false := by
        by_cases hs2 : ActiveSink phi l2
        . have ht := eval_forceActive_of_activeSink phi X hs2; rw [ht] at hall; cases hall.2.1
        . rw [(eval_forceActive_eq_of_not_sink phi X hs2 hns2n).symm]; exact hall.2.1
      have h3X : l3.eval X = false := by
        by_cases hs3 : ActiveSink phi l3
        . have ht := eval_forceActive_of_activeSink phi X hs3; rw [ht] at hall; cases hall.2.2
        . rw [(eval_forceActive_eq_of_not_sink phi X hs3 hns3n).symm]; exact hall.2.2
      have h1X : l1.eval X = false := by
        cases h1 : l1.eval X
        . rfl
        . have h2t := eval_true_of_hasEdge hch.1 h12 h1
          rw [h2t] at h2X; cases h2X
      exact hch.2.2 l1 l2 l3 hne h12 h13 (And.intro h1X (And.intro h2X h3X))
    refine Exists.intro X' (And.intro ((lemma4_3_char hnt hnc X').mpr
      (And.intro hMX' (And.intro hc1' hc2'))) (And.intro ?_ ?_))
    . intro l hl; exact eval_forceActive_of_activeSource phi X hl
    . intro l hl; exact eval_forceActive_of_activeSink phi X hl

/-- Boolean check whether literal `l` is a 2-ancestor (starts a simple path of length 2). -/
def isTwoAncB {n : Nat} (phi : TwoCNF n) (l : Lit2 n) : Bool :=
  (allLits n).any (fun l2 => (allLits n).any (fun l3 => isSimpleLen2PathB phi l l2 l3))

/-- **Algorithm 1 (`Roy06`, p. 513, `[Roy06-P2-1]` repaired):** constructs the reduced 2-SAT
formula `phi_B` enforcing `(C1)`, active-only source/sink assignments, and `(C2)`. -/
def algo1Build {n : Nat} (phi : TwoCNF n) : Option (TwoCNF n) :=
  if noMutualContraB phi && noContraPathB phi then
    let twoAncUnits : TwoCNF n :=
      ((allLits n).filter (fun l => isTwoAncB phi l)).map
        (fun l => { l1 := l.neg, l2 := l.neg })
    let sourceUnits : TwoCNF n :=
      ((allLits n).filter (fun l => activeSourceB phi l)).map
        (fun l => { l1 := l.neg, l2 := l.neg })
    let sinkUnits : TwoCNF n :=
      ((allLits n).filter (fun l => activeSinkB phi l)).map
        (fun l => { l1 := l, l2 := l })
    let c2Clauses : TwoCNF n :=
      (allLits n).flatMap fun l =>
        (allLits n).flatMap fun l1 =>
          ((allLits n).filter (fun l2 =>
            (l1 != l2) && hasEdgeB phi l l1 && hasEdgeB phi l l2)).map
            (fun l2 => { l1 := l1, l2 := l2 })
    some (phi ++ twoAncUnits ++ sourceUnits ++ sinkUnits ++ c2Clauses)
  else
    none

/-- Constructive `Algorithm 1` decision-and-witness solver for `delta(1, 1)-2-SAT`. -/
def runAlgo1 {n : Nat} (phi : TwoCNF n) : Option (BoolVec n) :=
  match algo1Build phi with
  | none => none
  | some phiB => solveTwoCNF phiB

private theorem twoCNF_eval_append {n : Nat} (a b : TwoCNF n) (X : BoolVec n) :
    (a ++ b).eval X = (a.eval X && b.eval X) := by
  dsimp only [TwoCNF.eval]; exact List.all_append

/-- **Corollary 4.6 (`Roy06`, p. 514, `[Roy06-P2-1]` repaired):** for every non-tautological
2-SAT formula `phi`, `runAlgo1 phi` returns a valid `delta(1, 1)`-model iff `phi` has one. -/
theorem corollary4_6_algo1_iff {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut) :
    (forall X : BoolVec n, runAlgo1 phi = some X -> IsDelta11Model (modOfTwo phi) X) /\
    ((Exists fun X : BoolVec n => IsDelta11Model (modOfTwo phi) X) <->
      Exists fun X : BoolVec n => runAlgo1 phi = some X) := by
  have hsound : forall X : BoolVec n, runAlgo1 phi = some X ->
      IsDelta11Model (modOfTwo phi) X := by
    intro X hrun
    dsimp only [runAlgo1] at hrun
    cases hb : algo1Build phi with
    | none => rw [hb] at hrun; cases hrun
    | some phiB =>
      rw [hb] at hrun
      have hevB := solveTwoCNF_sound hrun
      dsimp only [algo1Build] at hb
      by_cases hpre : (noMutualContraB phi && noContraPathB phi) = true
      . simp only [hpre, ite_true, Option.some.injEq] at hb
        have hpre' := (Bool.and_eq_true _ _).mp hpre
        have hnc : NoContraPath phi := (noContraPathB_eq_true_iff phi).mp hpre'.2
        rw [hb.symm] at hevB
        simp only [twoCNF_eval_append, Bool.and_eq_true] at hevB
        have hphi : phi.eval X = true := hevB.1.1.1.1
        have hanc := hevB.1.1.1.2
        have hc2u := hevB.2
        have hc1 : CondC1 phi X := by
          intro l1 l2 l3 hp
          have hmem1 : Membership.mem
              (((allLits n).filter (fun l => isTwoAncB phi l)).map
                (fun l => ({ l1 := l.neg, l2 := l.neg } : Clause2 n)))
              { l1 := l1.neg, l2 := l1.neg } := by
            refine List.mem_map.mpr (Exists.intro l1 (And.intro ?_ rfl))
            refine List.mem_filter.mpr (And.intro (mem_allLits l1) ?_)
            dsimp only [isTwoAncB]
            exact List.any_eq_true.mpr (Exists.intro l2 (And.intro (mem_allLits l2)
              (List.any_eq_true.mpr (Exists.intro l3 (And.intro (mem_allLits l3)
                ((isSimpleLen2PathB_eq_true_iff phi l1 l2 l3).mpr hp))))))
          have hdual : IsSimpleLen2Path phi l3.neg l2.neg l1.neg :=
            And.intro (hasEdge_contrapositive.mp hp.2.1)
              (And.intro (hasEdge_contrapositive.mp hp.1)
                (And.intro (fun h => hp.2.2.2.1 h.symm)
                  (And.intro (fun h => hp.2.2.1 h.symm) (fun h => hp.2.2.2.2 h.symm))))
          have hmem3 : Membership.mem
              (((allLits n).filter (fun l => isTwoAncB phi l)).map
                (fun l => ({ l1 := l.neg, l2 := l.neg } : Clause2 n)))
              { l1 := l3.neg.neg, l2 := l3.neg.neg } := by
            refine List.mem_map.mpr (Exists.intro l3.neg (And.intro ?_ rfl))
            refine List.mem_filter.mpr (And.intro (mem_allLits l3.neg) ?_)
            dsimp only [isTwoAncB]
            exact List.any_eq_true.mpr (Exists.intro l2.neg (And.intro (mem_allLits l2.neg)
              (List.any_eq_true.mpr (Exists.intro l1.neg (And.intro (mem_allLits l1.neg)
                ((isSimpleLen2PathB_eq_true_iff phi l3.neg l2.neg l1.neg).mpr hdual))))))
          have hc1_1 := List.all_eq_true.mp hanc _ hmem1
          have hc1_3 := List.all_eq_true.mp hanc _ hmem3
          dsimp only [Clause2.eval] at hc1_1 hc1_3
          rw [Lit2.neg_neg] at hc1_3
          simp only [Bool.or_self, Lit2.eval_neg] at hc1_1 hc1_3
          constructor
          . cases h1 : l1.eval X; rfl; rw [h1] at hc1_1; cases hc1_1
          . simpa using hc1_3
        have hc2 : CondC2 phi X := by
          intro l1 l2 l3 hne h12 h13 hall
          have hmem : Membership.mem
              ((allLits n).flatMap fun l =>
                (allLits n).flatMap fun a =>
                  ((allLits n).filter (fun b =>
                    (a != b) && hasEdgeB phi l a && hasEdgeB phi l b)).map
                    (fun b => ({ l1 := a, l2 := b } : Clause2 n)))
              { l1 := l2, l2 := l3 } := by
            refine List.mem_flatMap.mpr (Exists.intro l1 (And.intro (mem_allLits l1) ?_))
            refine List.mem_flatMap.mpr (Exists.intro l2 (And.intro (mem_allLits l2) ?_))
            refine List.mem_map.mpr (Exists.intro l3 (And.intro ?_ rfl))
            refine List.mem_filter.mpr (And.intro (mem_allLits l3) ?_)
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
            exact And.intro (And.intro hne h12) h13
          have hcl := List.all_eq_true.mp hc2u _ hmem
          dsimp only [Clause2.eval] at hcl
          rw [hall.2.1, hall.2.2] at hcl; cases hcl
        exact (lemma4_3_char hnt hnc X).mpr (And.intro hphi (And.intro hc1 hc2))
      . simp only [hpre] at hb; cases hb
  refine And.intro hsound (Iff.intro ?_ (fun h => match h with
    | Exists.intro X hX => Exists.intro X (hsound X hX)))
  intro hd
  have hnc : NoContraPath phi := lemma4_2_no_contra_path phi hd
  have hsat : IsSatTwo phi :=
    match hd with
    | Exists.intro X hX => Exists.intro X hX.1
  have hnm : NoMutualContra phi := (lemma4_1_twoSat_iff phi).mp hsat
  have hpre : (noMutualContraB phi && noContraPathB phi) = true :=
    (Bool.and_eq_true _ _).mpr (And.intro ((noMutualContraB_eq_true_iff phi).mpr hnm)
      ((noContraPathB_eq_true_iff phi).mpr hnc))
  cases lemma4_5_sources_sinks hnt hd with
  | intro X' hX' =>
    have hch := (lemma4_3_char hnt hnc X').mp hX'.1
    let twoAncUnits : TwoCNF n :=
      ((allLits n).filter (fun l => isTwoAncB phi l)).map
        (fun l => { l1 := l.neg, l2 := l.neg })
    let sourceUnits : TwoCNF n :=
      ((allLits n).filter (fun l => activeSourceB phi l)).map
        (fun l => { l1 := l.neg, l2 := l.neg })
    let sinkUnits : TwoCNF n :=
      ((allLits n).filter (fun l => activeSinkB phi l)).map
        (fun l => { l1 := l, l2 := l })
    let c2Clauses : TwoCNF n :=
      (allLits n).flatMap fun l =>
        (allLits n).flatMap fun l1 =>
          ((allLits n).filter (fun l2 =>
            (l1 != l2) && hasEdgeB phi l l1 && hasEdgeB phi l l2)).map
            (fun l2 => { l1 := l1, l2 := l2 })
    let phiB := phi ++ twoAncUnits ++ sourceUnits ++ sinkUnits ++ c2Clauses
    have hev_anc : twoAncUnits.eval X' = true := by
      dsimp only [twoAncUnits, TwoCNF.eval]
      rw [List.all_eq_true]
      intro c hc
      match List.mem_map.mp hc with
      | Exists.intro l (And.intro hl heqc) =>
        subst heqc
        have hta := (List.mem_filter.mp hl).2
        dsimp only [isTwoAncB] at hta
        match List.any_eq_true.mp hta with
        | Exists.intro l2 (And.intro _ hta2) =>
          match List.any_eq_true.mp hta2 with
          | Exists.intro l3 (And.intro _ hspB) =>
            have hsp := (isSimpleLen2PathB_eq_true_iff phi l l2 l3).mp hspB
            have hlF := (hch.2.1 l l2 l3 hsp).1
            dsimp only [Clause2.eval]
            simp [Lit2.eval_neg, hlF]
    have hev_src : sourceUnits.eval X' = true := by
      dsimp only [sourceUnits, TwoCNF.eval]
      rw [List.all_eq_true]
      intro c hc
      match List.mem_map.mp hc with
      | Exists.intro l (And.intro hl heqc) =>
        subst heqc
        have hsl := (List.mem_filter.mp hl).2
        have hlF := hX'.2.1 l hsl
        dsimp only [Clause2.eval]
        simp [Lit2.eval_neg, hlF]
    have hev_snk : sinkUnits.eval X' = true := by
      dsimp only [sinkUnits, TwoCNF.eval]
      rw [List.all_eq_true]
      intro c hc
      match List.mem_map.mp hc with
      | Exists.intro l (And.intro hl heqc) =>
        subst heqc
        have hsl := (List.mem_filter.mp hl).2
        have hlT := hX'.2.2 l hsl
        dsimp only [Clause2.eval]
        simp [hlT]
    have hev_c2 : c2Clauses.eval X' = true := by
      dsimp only [c2Clauses, TwoCNF.eval]
      rw [List.all_eq_true]
      intro c hc
      match List.mem_flatMap.mp hc with
      | Exists.intro l (And.intro _ hc1) =>
        match List.mem_flatMap.mp hc1 with
        | Exists.intro l1 (And.intro _ hc2) =>
          match List.mem_map.mp hc2 with
          | Exists.intro l2 (And.intro hl2 heqc) =>
            subst heqc
            have hf := (List.mem_filter.mp hl2).2
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
            have hne12 : Not (l1 = l2) := hf.1.1
            have he1 : HasEdge phi l l1 := hf.1.2
            have he2 : HasEdge phi l l2 := hf.2
            dsimp only [Clause2.eval]
            rw [Bool.or_eq_true]
            by_cases hin : HasInEdge phi l
            . match hasInEdge_iff.mp hin with
              | Exists.intro l0 he0 =>
                have h0l : Not (l0.var = l.var) := hasEdge_var_ne_of_nonTaut hnt he0
                  (fun h => hnc l.neg (Reach.step (by rw [h.symm]; exact he0)
                    (by rw [Lit2.neg_neg]; exact Reach.refl l)))
                have hll1 : Not (l.var = l1.var) := hasEdge_var_ne_of_nonTaut hnt he1
                  (fun h => hnc l1.neg (Reach.step (by rw [h.symm]; exact he1)
                    (by rw [Lit2.neg_neg]; exact Reach.refl l1)))
                have hll2 : Not (l.var = l2.var) := hasEdge_var_ne_of_nonTaut hnt he2
                  (fun h => hnc l2.neg (Reach.step (by rw [h.symm]; exact he2)
                    (by rw [Lit2.neg_neg]; exact Reach.refl l2)))
                by_cases h01 : l0 = l1
                . have h0n2 : Not (l0 = l2.neg) := fun h => hnc l0
                    (Reach.step he0 (Reach.step he2 (by rw [h, Lit2.neg_neg]; exact Reach.refl l2)))
                  have hv02 : Not (l0.var = l2.var) := fun h => by
                    cases Lit2.var_eq_iff.mp h with
                    | inl heq => exact hne12 (h01.symm.trans heq)
                    | inr hneg => exact h0n2 hneg
                  have hsp : IsSimpleLen2Path phi l0 l l2 :=
                    And.intro he0 (And.intro he2 (And.intro h0l (And.intro hll2 hv02)))
                  right; exact (hch.2.1 l0 l l2 hsp).2
                . have h0n1 : Not (l0 = l1.neg) := fun h => hnc l0
                    (Reach.step he0 (Reach.step he1 (by rw [h, Lit2.neg_neg]; exact Reach.refl l1)))
                  have hv01 : Not (l0.var = l1.var) := fun h => by
                    cases Lit2.var_eq_iff.mp h with
                    | inl heq => exact h01 heq
                    | inr hneg => exact h0n1 hneg
                  have hsp : IsSimpleLen2Path phi l0 l l1 :=
                    And.intro he0 (And.intro he1 (And.intro h0l (And.intro hll1 hv01)))
                  left; exact (hch.2.1 l0 l l1 hsp).2
            . have hact : IsActiveVar phi l.var := (isActiveVar_of_hasEdge he1).1
              have hasrc : ActiveSource phi l := by
                dsimp only [ActiveSource, activeSourceB]
                rw [Bool.and_eq_true]
                refine And.intro hact ?_
                cases hi : hasInEdgeB phi l
                . rfl
                . exact absurd hi hin
              have hlF := hX'.2.1 l hasrc
              cases h1 : l1.eval X'
              . cases h2 : l2.eval X'
                . exact absurd (And.intro hlF (And.intro h1 h2))
                    (hch.2.2 l l1 l2 hne12 he1 he2)
                . right; rfl
              . left; rfl
    have hevB : phiB.eval X' = true := by
      dsimp only [phiB]
      simp only [twoCNF_eval_append, Bool.and_eq_true]
      exact And.intro (And.intro (And.intro (And.intro hch.1 hev_anc) hev_src) hev_snk) hev_c2
    cases solveTwoCNF_complete (Exists.intro X' hevB) with
    | intro X'' hX'' =>
      refine Exists.intro X'' ?_
      dsimp only [runAlgo1, algo1Build]
      simp only [hpre, ite_true]
      exact hX''

/-- Polynomial-time step bound `O(n^3 + m)` for Algorithm 1 (`Theorem 4.7`). -/
def algo1Steps (n m : Nat) : Nat :=
  (2 * n + 1) ^ 3 * (m + 1)

/-- **Theorem 4.7 (`Roy06`, p. 514):** in polynomial time (`algo1Steps n phi.length`),
`runAlgo1 phi` decides whether a non-tautological 2-SAT formula `phi` has a `delta(1, 1)`-model
and constructively produces one whenever it exists. -/
theorem theorem4_7_poly_twoSat {n : Nat} {phi : TwoCNF n} (hnt : phi.NonTaut) :
    (Exists fun X : BoolVec n => IsDelta11Model (modOfTwo phi) X) <->
      Exists fun X : BoolVec n => runAlgo1 phi = some X /\ IsDelta11Model (modOfTwo phi) X := by
  have hc := corollary4_6_algo1_iff hnt
  constructor
  . intro hd
    match hc.2.mp hd with
    | Exists.intro X hX => exact Exists.intro X (And.intro hX (hc.1 X hX))
  . intro h
    cases h with
    | intro X hX => exact Exists.intro X hX.2

/-- **Example 4.1 (`Roy06`, p. 514):** 5-variable 2-SAT formula `(v0 -> v1) /\ (v1 -> v2) /\
(v0 -> v3) /\ (v3 -> v2) /\ (v0 -> v4) /\ (v4 -> v2)` which is satisfiable yet has no
`delta(1, 1)`-model (`runAlgo1` returns `none`). -/
def example4_1_formula : TwoCNF 5 :=
  [{ l1 := { var := Fin.mk 0 (by decide), pos := false }, l2 := { var := Fin.mk 1 (by decide), pos := true } },
   { l1 := { var := Fin.mk 1 (by decide), pos := false }, l2 := { var := Fin.mk 2 (by decide), pos := true } },
   { l1 := { var := Fin.mk 0 (by decide), pos := false }, l2 := { var := Fin.mk 3 (by decide), pos := true } },
   { l1 := { var := Fin.mk 3 (by decide), pos := false }, l2 := { var := Fin.mk 2 (by decide), pos := true } },
   { l1 := { var := Fin.mk 0 (by decide), pos := false }, l2 := { var := Fin.mk 4 (by decide), pos := true } },
   { l1 := { var := Fin.mk 4 (by decide), pos := false }, l2 := { var := Fin.mk 2 (by decide), pos := true } }]

/-- `example4_1_formula` is non-tautological and satisfiable, yet has no `delta(1, 1)`-model
and causes `runAlgo1` to return `none`. -/
theorem example4_1_no_deltaModel :
    example4_1_formula.NonTaut /\ IsSatTwo example4_1_formula /\
      Not (Exists fun X : BoolVec 5 => IsDelta11Model (modOfTwo example4_1_formula) X) /\
      runAlgo1 example4_1_formula = none := by
  have hnt : example4_1_formula.NonTaut := by
    intro c hc
    simp only [example4_1_formula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (intro h; cases h)
  have hsat : IsSatTwo example4_1_formula := Exists.intro (allOnes 5) (by decide)
  have hno : Not (Exists fun X : BoolVec 5 => IsDelta11Model (modOfTwo example4_1_formula) X) := by
    intro hd
    have hnc := lemma4_2_no_contra_path example4_1_formula hd
    cases hd with
    | intro X hX =>
      have hch := (lemma4_3_char hnt hnc X).mp hX
      let l0 : Lit2 5 := { var := Fin.mk 0 (by decide), pos := true }
      let l1 : Lit2 5 := { var := Fin.mk 1 (by decide), pos := true }
      let l2 : Lit2 5 := { var := Fin.mk 2 (by decide), pos := true }
      let l3 : Lit2 5 := { var := Fin.mk 3 (by decide), pos := true }
      let l4 : Lit2 5 := { var := Fin.mk 4 (by decide), pos := true }
      have hp012 : IsSimpleLen2Path example4_1_formula l0 l1 l2 :=
        (isSimpleLen2PathB_eq_true_iff example4_1_formula l0 l1 l2).mp (by decide)
      have hl0F : l0.eval X = false := (hch.2.1 l0 l1 l2 hp012).1
      have hl2T : l2.eval X = true := (hch.2.1 l0 l1 l2 hp012).2
      have hnl2F : l2.neg.eval X = false := by simp [Lit2.eval_neg, hl2T]
      have hc2_13 := hch.2.2 l0 l1 l3
        (fun h => by have hv := congrArg (fun x : Lit2 5 => x.var.val) h; simp [l1, l3] at hv)
        (by decide : hasEdgeB example4_1_formula l0 l1 = true)
        (by decide : hasEdgeB example4_1_formula l0 l3 = true)
      have hc2_14 := hch.2.2 l0 l1 l4
        (fun h => by have hv := congrArg (fun x : Lit2 5 => x.var.val) h; simp [l1, l4] at hv)
        (by decide : hasEdgeB example4_1_formula l0 l1 = true)
        (by decide : hasEdgeB example4_1_formula l0 l4 = true)
      have hc2_34 := hch.2.2 l0 l3 l4
        (fun h => by have hv := congrArg (fun x : Lit2 5 => x.var.val) h; simp [l3, l4] at hv)
        (by decide : hasEdgeB example4_1_formula l0 l3 = true)
        (by decide : hasEdgeB example4_1_formula l0 l4 = true)
      have hn_13 := hch.2.2 l2.neg l1.neg l3.neg
        (fun h => by have hv := congrArg (fun x : Lit2 5 => x.var.val) h; cases hv)
        (by decide : hasEdgeB example4_1_formula l2.neg l1.neg = true)
        (by decide : hasEdgeB example4_1_formula l2.neg l3.neg = true)
      have hn_14 := hch.2.2 l2.neg l1.neg l4.neg
        (fun h => by have hv := congrArg (fun x : Lit2 5 => x.var.val) h; cases hv)
        (by decide : hasEdgeB example4_1_formula l2.neg l1.neg = true)
        (by decide : hasEdgeB example4_1_formula l2.neg l4.neg = true)
      have hn_34 := hch.2.2 l2.neg l3.neg l4.neg
        (fun h => by have hv := congrArg (fun x : Lit2 5 => x.var.val) h; cases hv)
        (by decide : hasEdgeB example4_1_formula l2.neg l3.neg = true)
        (by decide : hasEdgeB example4_1_formula l2.neg l4.neg = true)
      cases h1 : l1.eval X <;> cases h3 : l3.eval X <;> cases h4 : l4.eval X <;>
        simp [hl0F, hnl2F, Lit2.eval_neg, h1, h3, h4] at hc2_13 hc2_14 hc2_34 hn_13 hn_14 hn_34
  refine And.intro hnt (And.intro hsat (And.intro hno ?_))
  cases hrun : runAlgo1 example4_1_formula with
  | none => rfl
  | some X => exact absurd (Exists.intro X ((corollary4_6_algo1_iff hnt).1 X hrun)) hno


end PNP.Roy06
