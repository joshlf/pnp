/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

/-!
# First-Order Terms, Reduction Orderings, Homeomorphic Embedding, and Simplification Orderings

This module develops the syntactic and order-theoretic foundations of Nachum Dershowitz,
*"Orderings for term-rewriting systems"*, *Theoretical Computer Science* **17**(3):279–301
(March 1982), `doi:10.1016/0304-3975(82)90026-3`.

## Contents

1. **First-order terms (`FTerm F V`):** Variables `var x` and varyadic function applications
   `app f args`, structural induction (`FTerm.ind`), term size (`FTerm.size`), computable
   structural equality (`DecidableEq`), fixed-arity well-formedness (`WellArity`), variable
   renaming, and immediate/proper subterms (`ImmediateSubterm`, `ProperSubterm`).
2. **Substitutions and one-hole contexts (`Subst`, `Ctxt`):** Substitution application and
   composition (`applySubst`, `compSubst`), one-hole contexts (`Ctxt.fill`, `Ctxt.comp`),
   and single-argument list replacement (`ListStep`) showing equivalence between context
   closure and argument monotonicity.
3. **Term-rewriting systems and strong normalization (`Rule`, `TRSStep`, `SN`):** One-step
   rewriting under arbitrary contexts and substitutions, strong normalization
   `SN R := WellFounded (flip (TRSStep R))`, and equivalence with the absence of infinite
   rewrite sequences.
4. **Reduction orderings and the Manna–Ness theorem (`ReductionOrdering`,
   `manna_ness_termination`, `sn_iff_exists_reductionOrdering`):** Strict, well-founded,
   context-closed, substitution-closed orderings are both sound and complete for strong
   normalization.
5. **Homeomorphic embedding and simplification orderings (`ListEmb`, `HomeoEmb`, `TreeEmb`,
   `SimplificationOrdering`, `FixedAritySimplificationOrdering`):** Higman subsequence
   embedding on lists, Kruskal–Dershowitz homeomorphic embedding on terms, varyadic
   simplification orderings (strict partial order with monotonicity, subterm, and deletion),
   fixed-arity simplification orderings (monotonicity and subterm without deletion), and the
   key embedding-compatibility lemmas (`treeEmb_le`) feeding Kruskal's Tree Theorem in
   `PNP.Dershowitz82KruskalAndSimplCore`.

## Prior Art and References

* Nachum Dershowitz (1982), *"Orderings for term-rewriting systems"*, *TCS* 17(3):279–301,
  `doi:10.1016/0304-3975(82)90026-3`.
* Zohar Manna and Stephen Ness (1970), *"On the termination of Markov algorithms"*.
* Franz Baader and Tobias Nipkow (1998), *Term Rewriting and All That*, Cambridge University
  Press.
* Prior mechanizations of term rewriting, homeomorphic embedding, and simplification
  orderings include `IsaFoR`/CeTA (Isabelle/HOL), `CoLoR` (Coq), and the Isabelle AFP entry
  `Well_Quasi_Orders`.
-/

namespace PNP.Dershowitz82TermOrderCore

/-! ## Section 1: First-Order Terms, Size, Equality, and Subterms -/

/-- First-order terms over function symbols `F` and variables `V` with varyadic argument
lists. Fixed-arity signatures are carved out by `WellArity`. -/
inductive FTerm (F V : Type) : Type where
  -- A term variable `x : V`.
  | var (x : V) : FTerm F V
  -- Application of function symbol `f : F` to a list of argument terms `args`.
  | app (f : F) (args : List (FTerm F V)) : FTerm F V
  deriving Repr

namespace FTerm

variable {F V W : Type}

/-- Structural induction principle for `FTerm F V` providing hypotheses on every immediate
argument of an application node. -/
theorem ind {P : FTerm F V → Prop}
    (hvar : ∀ x : V, P (.var x))
    (happ : ∀ (f : F) (args : List (FTerm F V)), (∀ t ∈ args, P t) → P (.app f args)) :
    ∀ t : FTerm F V, P t
  | .var x => hvar x
  | .app f args => happ f args (indList args)
where
  indList : ∀ (args : List (FTerm F V)), ∀ t ∈ args, P t
    | [], _, h => nomatch h
    | a :: as, t, h => by
      cases h with
      | head => exact ind hvar happ a
      | tail _ ht => exact indList as t ht

/-- Total number of nodes (variables and function applications) in a term. -/
def size : FTerm F V → Nat
  | .var _ => 1
  | .app _ args => 1 + listSize args
where
  -- Sum of `size` over a list of argument terms.
  listSize : List (FTerm F V) → Nat
    | [] => 0
    | t :: ts => size t + listSize ts

/-- Every term has strictly positive size. -/
theorem size_pos (t : FTerm F V) : 0 < t.size := by
  cases t with
  | var _ => exact Nat.zero_lt_one
  | app _ args => simp only [size]; omega

/-- `size.listSize` over `[]` is `0`. -/
@[simp] theorem listSize_nil : size.listSize ([] : List (FTerm F V)) = 0 := rfl

/-- `size.listSize` over `t :: ts` adds `t.size` and `listSize ts`. -/
@[simp] theorem listSize_cons (t : FTerm F V) (ts : List (FTerm F V)) :
    size.listSize (t :: ts) = t.size + size.listSize ts := rfl

/-- `size.listSize` distributes over list append. -/
@[simp] theorem listSize_append (xs ys : List (FTerm F V)) :
    size.listSize (xs ++ ys) = size.listSize xs + size.listSize ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- Each element of a list has size at most the list's total size. -/
theorem size_le_listSize {t : FTerm F V} {ts : List (FTerm F V)} (ht : t ∈ ts) :
    t.size ≤ size.listSize ts := by
  induction ts with
  | nil => cases ht
  | cons a as ih =>
    cases ht with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- Every immediate argument of `app f args` has strictly smaller size than `app f args`. -/
theorem size_lt_app {f : F} {args : List (FTerm F V)} {t : FTerm F V} (ht : t ∈ args) :
    t.size < (FTerm.app f args).size := by
  have h := size_le_listSize ht
  simp only [size]
  omega

/-- Pure structural Boolean equality on `FTerm F V` (kernel-reducible without `WellFounded.fix`). -/
def beq [DecidableEq F] [DecidableEq V] : FTerm F V → FTerm F V → Bool
  | .var x, .var y => decide (x = y)
  | .app f ss, .app g ts => decide (f = g) && beqList ss ts
  | _, _ => false
where
  -- Pure structural Boolean equality on argument lists.
  beqList : List (FTerm F V) → List (FTerm F V) → Bool
    | [], [] => true
    | s :: ss, t :: ts => beq s t && beqList ss ts
    | _, _ => false

/-- Soundness and completeness of `FTerm.beq` with respect to propositional equality. -/
theorem beq_eq_true_iff [DecidableEq F] [DecidableEq V] (s t : FTerm F V) :
    beq s t = true ↔ s = t := by
  induction s using FTerm.ind generalizing t with
  | hvar x =>
    cases t with
    | var y => simp [beq]
    | app _ _ => simp [beq]
  | happ f ss ih =>
    cases t with
    | var _ => simp [beq]
    | app g ts =>
      simp only [beq, Bool.and_eq_true, decide_eq_true_eq, app.injEq]
      suffices hlist : beq.beqList ss ts = true ↔ ss = ts by
        exact and_congr Iff.rfl hlist
      clear f g
      induction ss generalizing ts with
      | nil =>
        cases ts with
        | nil => simp [beq.beqList]
        | cons _ _ => simp [beq.beqList]
      | cons a as iha =>
        cases ts with
        | nil => simp [beq.beqList]
        | cons b bs =>
          simp only [beq.beqList, Bool.and_eq_true, List.cons.injEq]
          exact and_congr (ih a (List.mem_cons_self ..) b)
            (iha (fun u hu => ih u (List.mem_cons_of_mem _ hu)) bs)

/-- Computable structural `DecidableEq` instance for `FTerm F V`. -/
instance [DecidableEq F] [DecidableEq V] : DecidableEq (FTerm F V) := fun s t =>
  decidable_of_iff (beq s t = true) (beq_eq_true_iff s t)

/-- Fixed-arity well-formedness predicate: every `app f args` has `args.length = ar f`. -/
def WellArity (ar : F → Nat) : FTerm F V → Prop
  | .var _ => True
  | .app f args => args.length = ar f ∧ listWellArity args
where
  -- Pointwise fixed-arity well-formedness on argument lists.
  listWellArity : List (FTerm F V) → Prop
    | [] => True
    | t :: ts => WellArity ar t ∧ listWellArity ts

/-- Characterization of `WellArity.listWellArity` via universal quantification over members. -/
theorem listWellArity_iff (ar : F → Nat) (args : List (FTerm F V)) :
    WellArity.listWellArity ar args ↔ ∀ t ∈ args, WellArity ar t := by
  induction args with
  | nil => simp [WellArity.listWellArity]
  | cons a as ih =>
    simp only [WellArity.listWellArity, List.mem_cons, forall_eq_or_imp, ih]

/-- Unfolding lemma for `WellArity` on application nodes. -/
theorem wellArity_app_iff (ar : F → Nat) (f : F) (args : List (FTerm F V)) :
    WellArity ar (.app f args) ↔ args.length = ar f ∧ ∀ t ∈ args, WellArity ar t := by
  simp only [WellArity, listWellArity_iff]

/-- Map a variable renaming `ρ : V → W` across a term. -/
def mapVar (ρ : V → W) : FTerm F V → FTerm F W
  | .var x => .var (ρ x)
  | .app f args => .app f (mapVarList args)
where
  -- Map a variable renaming across a list of terms.
  mapVarList : List (FTerm F V) → List (FTerm F W)
    | [] => []
    | t :: ts => mapVar ρ t :: mapVarList ts

/-- `mapVar.mapVarList` agrees with `List.map (mapVar ρ)`. -/
theorem mapVarList_eq_map (ρ : V → W) (args : List (FTerm F V)) :
    mapVar.mapVarList ρ args = args.map (mapVar ρ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [mapVar.mapVarList, ih]

/-- Canonical embedding of a ground term `FTerm F Empty` into `FTerm F V`. -/
def groundToTerm : FTerm F Empty → FTerm F V := mapVar Empty.elim

/-- `mapVar` preserves term size. -/
theorem size_mapVar (ρ : V → W) (t : FTerm F V) : (mapVar ρ t).size = t.size := by
  induction t using FTerm.ind with
  | hvar _ => rfl
  | happ f args ih =>
    simp only [mapVar, size, mapVarList_eq_map]
    congr 1
    induction args with
    | nil => rfl
    | cons a as iha =>
      simp only [List.map_cons, listSize_cons, ih a (List.mem_cons_self ..)]
      exact congrArg _ (iha (fun u hu => ih u (List.mem_cons_of_mem _ hu)))

/-- `mapVar` preserves `WellArity`. -/
theorem wellArity_mapVar {ar : F → Nat} (ρ : V → W) {t : FTerm F V} (ht : WellArity ar t) :
    WellArity ar (mapVar ρ t) := by
  induction t using FTerm.ind with
  | hvar _ => trivial
  | happ f args ih =>
    rw [wellArity_app_iff] at ht
    rw [mapVar, mapVarList_eq_map, wellArity_app_iff]
    refine ⟨by simp [ht.1], ?_⟩
    intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    exact ih v hv (ht.2 v hv)

/-- `s` is an immediate subterm of `t` if `t = app f args` and `s ∈ args`. -/
def ImmediateSubterm (s t : FTerm F V) : Prop :=
  ∃ f args, t = .app f args ∧ s ∈ args

/-- Proper subterm relation: transitive closure of `ImmediateSubterm`. -/
def ProperSubterm : FTerm F V → FTerm F V → Prop :=
  Relation.TransGen ImmediateSubterm

/-- Reflexive-transitive subterm relation. -/
def Subterm : FTerm F V → FTerm F V → Prop :=
  Relation.ReflTransGen ImmediateSubterm

/-- Proper subterms strictly decrease `FTerm.size`. -/
theorem ProperSubterm.size_lt {s t : FTerm F V} (h : ProperSubterm s t) : s.size < t.size := by
  induction h with
  | single h1 =>
    rcases h1 with ⟨f, args, rfl, hmem⟩
    exact size_lt_app hmem
  | tail _ hstep ih =>
    rcases hstep with ⟨f, args, rfl, hmem⟩
    exact Nat.lt_trans ih (size_lt_app hmem)

/-- The proper subterm relation is well-founded. -/
theorem properSubterm_wf : WellFounded (@ProperSubterm F V) :=
  Subrelation.wf (fun h => ProperSubterm.size_lt h) (InvImage.wf size Nat.lt_wfRel.wf)

end FTerm

/-! ## Section 2: Substitutions and One-Hole Contexts -/

/-- A first-order substitution assigns a term to every variable. -/
abbrev Subst (F V : Type) := V → FTerm F V

/-- The identity substitution mapping each variable to itself. -/
def idSubst {F V : Type} : Subst F V := FTerm.var

/-- Apply a substitution `σ` homomorphically to a term. -/
def applySubst {F V : Type} (σ : Subst F V) : FTerm F V → FTerm F V
  | .var x => σ x
  | .app f args => .app f (applySubstList args)
where
  -- Apply a substitution `σ` across an argument list.
  applySubstList : List (FTerm F V) → List (FTerm F V)
    | [] => []
    | t :: ts => applySubst σ t :: applySubstList ts

/-- `applySubst.applySubstList` agrees with `List.map (applySubst σ)`. -/
theorem applySubstList_eq_map {F V : Type} (σ : Subst F V) (args : List (FTerm F V)) :
    applySubst.applySubstList σ args = args.map (applySubst σ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [applySubst.applySubstList, ih]

/-- Unfolding lemma for `applySubst` on application nodes. -/
@[simp] theorem applySubst_app {F V : Type} (σ : Subst F V) (f : F) (args : List (FTerm F V)) :
    applySubst σ (.app f args) = .app f (args.map (applySubst σ)) := by
  simp only [applySubst, applySubstList_eq_map]

/-- Unfolding lemma for `applySubst` on variables. -/
@[simp] theorem applySubst_var {F V : Type} (σ : Subst F V) (x : V) :
    applySubst σ (.var x) = σ x := rfl

/-- Composition of substitutions `(compSubst τ σ) x = applySubst τ (σ x)`. -/
def compSubst {F V : Type} (τ σ : Subst F V) : Subst F V :=
  fun x => applySubst τ (σ x)

/-- Applying the identity substitution leaves every term unchanged. -/
@[simp] theorem applySubst_id {F V : Type} (t : FTerm F V) :
    applySubst idSubst t = t := by
  induction t using FTerm.ind with
  | hvar _ => rfl
  | happ f args ih =>
    rw [applySubst_app]
    congr 1
    simpa [List.map_id] using List.map_congr_left (g := id) ih

/-- Substitution application is associative with respect to `compSubst`. -/
theorem applySubst_comp {F V : Type} (τ σ : Subst F V) (t : FTerm F V) :
    applySubst τ (applySubst σ t) = applySubst (compSubst τ σ) t := by
  induction t using FTerm.ind with
  | hvar _ => rfl
  | happ f args ih =>
    simp only [applySubst_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun u hu => ih u hu)

/-- Applying a well-arity substitution preserves `WellArity`. -/
theorem applySubst_wellArity {F V : Type} {ar : F → Nat} {σ : Subst F V}
    (hσ : ∀ x, FTerm.WellArity ar (σ x)) {t : FTerm F V} (ht : FTerm.WellArity ar t) :
    FTerm.WellArity ar (applySubst σ t) := by
  induction t using FTerm.ind with
  | hvar x => exact hσ x
  | happ f args ih =>
    rw [FTerm.wellArity_app_iff] at ht
    rw [applySubst_app, FTerm.wellArity_app_iff]
    refine ⟨by simp [ht.1], ?_⟩
    intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    exact ih v hv (ht.2 v hv)

/-- Map every variable to a ground term, collapsing `FTerm F V` into `FTerm F Empty`. -/
def groundEval {F V : Type} (ρ : V → FTerm F Empty) : FTerm F V → FTerm F Empty
  | .var x => ρ x
  | .app f args => .app f (groundEvalList args)
where
  -- Map `groundEval` across an argument list.
  groundEvalList : List (FTerm F V) → List (FTerm F Empty)
    | [] => []
    | t :: ts => groundEval ρ t :: groundEvalList ts

/-- `groundEval.groundEvalList` agrees with `List.map (groundEval ρ)`. -/
theorem groundEvalList_eq_map {F V : Type} (ρ : V → FTerm F Empty) (args : List (FTerm F V)) :
    groundEval.groundEvalList ρ args = args.map (groundEval ρ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [groundEval.groundEvalList, ih]

/-- Embedding `groundEval ρ t` back into `FTerm F V` equals `applySubst (groundToTerm ∘ ρ) t`. -/
theorem groundToTerm_groundEval {F V : Type} (ρ : V → FTerm F Empty) (t : FTerm F V) :
    FTerm.groundToTerm (groundEval ρ t) = applySubst (fun x => FTerm.groundToTerm (ρ x)) t := by
  induction t using FTerm.ind with
  | hvar _ => rfl
  | happ f args ih =>
    simp only [groundEval, groundEvalList_eq_map, FTerm.groundToTerm, FTerm.mapVar,
      FTerm.mapVarList_eq_map, applySubst_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun u hu => ih u hu)

/-- `groundEval` preserves `WellArity` when every `ρ x` is well-arity. -/
theorem groundEval_wellArity {F V : Type} {ar : F → Nat} {ρ : V → FTerm F Empty}
    (hρ : ∀ x, FTerm.WellArity ar (ρ x)) {t : FTerm F V} (ht : FTerm.WellArity ar t) :
    FTerm.WellArity ar (groundEval ρ t) := by
  induction t using FTerm.ind with
  | hvar x => exact hρ x
  | happ f args ih =>
    rw [FTerm.wellArity_app_iff] at ht
    rw [groundEval, groundEvalList_eq_map, FTerm.wellArity_app_iff]
    refine ⟨by simp [ht.1], ?_⟩
    intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    exact ih v hv (ht.2 v hv)

/-- One-hole term contexts over signature `F` and variables `V`. -/
inductive Ctxt (F V : Type) : Type where
  -- The empty context `□`.
  | hole : Ctxt F V
  -- Application context `f(left ++ [mid] ++ right)`.
  | app (f : F) (left : List (FTerm F V)) (mid : Ctxt F V) (right : List (FTerm F V)) : Ctxt F V
  deriving Repr

namespace Ctxt

variable {F V : Type}

/-- Plug a term `t` into the unique hole of context `C`. -/
def fill : Ctxt F V → FTerm F V → FTerm F V
  | .hole, t => t
  | .app f l mid r, t => .app f (l ++ mid.fill t :: r)

/-- Compose two contexts `C` and `D` so that `(C.comp D).fill t = C.fill (D.fill t)`. -/
def comp : Ctxt F V → Ctxt F V → Ctxt F V
  | .hole, D => D
  | .app f l mid r, D => .app f l (mid.comp D) r

/-- Context composition commutes with plugging. -/
@[simp] theorem fill_comp (C D : Ctxt F V) (t : FTerm F V) :
    (C.comp D).fill t = C.fill (D.fill t) := by
  induction C with
  | hole => rfl
  | app f l mid r ih => simp [comp, fill, ih]

/-- Apply a substitution `σ` to all sibling terms in context `C`. -/
def applySubst (σ : Subst F V) : Ctxt F V → Ctxt F V
  | .hole => .hole
  | .app f l mid r =>
      .app f (l.map (Dershowitz82TermOrderCore.applySubst σ)) (mid.applySubst σ)
        (r.map (Dershowitz82TermOrderCore.applySubst σ))

/-- Substitution commutes with plugging into a context. -/
theorem applySubst_fill (σ : Subst F V) (C : Ctxt F V) (t : FTerm F V) :
    Dershowitz82TermOrderCore.applySubst σ (C.fill t) =
      (C.applySubst σ).fill (Dershowitz82TermOrderCore.applySubst σ t) := by
  induction C with
  | hole => rfl
  | app f l mid r ih =>
    simp [fill, applySubst, ih, List.map_append]

/-- Fixed-arity well-formedness for a one-hole context `C`. -/
def WellArity (ar : F → Nat) : Ctxt F V → Prop
  | .hole => True
  | .app f l mid r =>
      l.length + 1 + r.length = ar f ∧
        (∀ u ∈ l, FTerm.WellArity ar u) ∧ mid.WellArity ar ∧
        (∀ u ∈ r, FTerm.WellArity ar u)

/-- Plugging a well-arity term into a well-arity context yields a well-arity term. -/
theorem fill_wellArity {ar : F → Nat} {C : Ctxt F V} (hC : C.WellArity ar)
    {t : FTerm F V} (ht : FTerm.WellArity ar t) :
    FTerm.WellArity ar (C.fill t) := by
  induction C with
  | hole => exact ht
  | app f l mid r ih =>
    rcases hC with ⟨hlen, hl, hmid, hr⟩
    rw [fill, FTerm.wellArity_app_iff]
    refine ⟨?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · intro u hu
      simp only [List.mem_append, List.mem_cons] at hu
      rcases hu with hu | rfl | hu
      · exact hl u hu
      · exact ih hmid
      · exact hr u hu

/-- If `C.fill s` is well-arity and `t` is well-arity, then `C` and `C.fill t` are well-arity. -/
theorem wellArity_of_fill {ar : F → Nat} {C : Ctxt F V} {s : FTerm F V}
    (h : FTerm.WellArity ar (C.fill s)) : C.WellArity ar ∧ FTerm.WellArity ar s := by
  induction C with
  | hole => exact ⟨trivial, h⟩
  | app f l mid r ih =>
    rw [fill, FTerm.wellArity_app_iff] at h
    rcases h with ⟨hlen, hall⟩
    have hmid : FTerm.WellArity ar (mid.fill s) :=
      hall _ (by simp)
    rcases ih hmid with ⟨hCmid, hs⟩
    refine ⟨⟨?_, ?_, hCmid, ?_⟩, hs⟩
    · simp only [List.length_append, List.length_cons] at hlen
      omega
    · intro u hu; exact hall u (by simp [hu])
    · intro u hu; exact hall u (by simp [hu])

end Ctxt

/-- Single-element replacement in a list: `l ++ a :: r` relates to `l ++ b :: r` when `R a b`. -/
def ListStep {α : Type} (R : α → α → Prop) (xs ys : List α) : Prop :=
  ∃ l a b r, xs = l ++ a :: r ∧ ys = l ++ b :: r ∧ R a b

/-- Context closure of a relation on `FTerm F V` is equivalent to single-argument monotonicity. -/
theorem ctxt_closed_iff_mono_arg {F V : Type} {R : FTerm F V → FTerm F V → Prop} :
    (∀ (C : Ctxt F V) {s t}, R s t → R (C.fill s) (C.fill t)) ↔
      (∀ (f : F) (l : List (FTerm F V)) {s t} (r : List (FTerm F V)),
        R s t → R (.app f (l ++ s :: r)) (.app f (l ++ t :: r))) := by
  constructor
  · intro hC f l s t r hst
    exact hC (.app f l .hole r) hst
  · intro hmono C
    induction C with
    | hole => intro _ _ h; exact h
    | app f l mid r ih =>
      intro s t hst
      exact hmono f l r (ih hst)

/-! ## Section 3: Rewrite Rules, One-Step Rewriting, and Strong Normalization -/

/-- A first-order term rewrite rule `lhs → rhs`. -/
structure Rule (F V : Type) : Type where
  -- Left-hand side pattern of the rewrite rule.
  lhs : FTerm F V
  -- Right-hand side replacement of the rewrite rule.
  rhs : FTerm F V
  deriving DecidableEq, Repr

/-- One-step rewriting under a term-rewriting system `R : Rule F V → Prop`:
`C[σ(lhs)] →_R C[σ(rhs)]` for some rule `⟨lhs, rhs⟩ ∈ R`, context `C`, and substitution `σ`. -/
inductive TRSStep {F V : Type} (R : Rule F V → Prop) : FTerm F V → FTerm F V → Prop where
  -- Apply rule `r` matching `R r` under context `C` and substitution `σ`.
  | mk (r : Rule F V) (hr : R r) (C : Ctxt F V) (σ : Subst F V) :
      TRSStep R (C.fill (applySubst σ r.lhs)) (C.fill (applySubst σ r.rhs))

/-- One-step rewriting for a finite list of rewrite rules. -/
abbrev TRSStepList {F V : Type} (rules : List (Rule F V)) : FTerm F V → FTerm F V → Prop :=
  TRSStep (· ∈ rules)

/-- A root rewrite step (`C = .hole`) is a `TRSStep`. -/
theorem TRSStep.root {F V : Type} {R : Rule F V → Prop} {r : Rule F V} (hr : R r)
    (σ : Subst F V) : TRSStep R (applySubst σ r.lhs) (applySubst σ r.rhs) :=
  TRSStep.mk r hr .hole σ

/-- `TRSStep` is closed under arbitrary one-hole contexts. -/
theorem TRSStep.ctxt {F V : Type} {R : Rule F V → Prop} (C : Ctxt F V) {s t : FTerm F V}
    (h : TRSStep R s t) : TRSStep R (C.fill s) (C.fill t) := by
  cases h with
  | mk r hr D σ =>
    rw [← Ctxt.fill_comp, ← Ctxt.fill_comp]
    exact TRSStep.mk r hr (C.comp D) σ

/-- `TRSStep` is closed under single-argument replacement inside `app`. -/
theorem TRSStep.app_arg {F V : Type} {R : Rule F V → Prop} (f : F) (l : List (FTerm F V))
    {s t : FTerm F V} (r : List (FTerm F V)) (h : TRSStep R s t) :
    TRSStep R (.app f (l ++ s :: r)) (.app f (l ++ t :: r)) :=
  h.ctxt (.app f l .hole r)

/-- `TRSStep` is closed under arbitrary substitutions. -/
theorem TRSStep.subst {F V : Type} {R : Rule F V → Prop} (τ : Subst F V) {s t : FTerm F V}
    (h : TRSStep R s t) : TRSStep R (applySubst τ s) (applySubst τ t) := by
  cases h with
  | mk r hr C σ =>
    rw [Ctxt.applySubst_fill, Ctxt.applySubst_fill, applySubst_comp, applySubst_comp]
    exact TRSStep.mk r hr (C.applySubst τ) (compSubst τ σ)

/-- Monotonicity of `TRSStep` with respect to inclusion of rule sets. -/
theorem TRSStep.mono {F V : Type} {R₁ R₂ : Rule F V → Prop} (hsub : ∀ r, R₁ r → R₂ r)
    {s t : FTerm F V} (h : TRSStep R₁ s t) : TRSStep R₂ s t := by
  cases h with
  | mk r hr C σ => exact TRSStep.mk r (hsub r hr) C σ

/-- Strong normalization (termination) of a TRS `R`: no infinite rewrite sequence
`t₀ →_R t₁ →_R t₂ →_R ...`, formalized as `WellFounded (flip (TRSStep R))`. -/
def SN {F V : Type} (R : Rule F V → Prop) : Prop :=
  WellFounded (flip (TRSStep R))

/-- Strong normalization for a finite list of rules. -/
abbrev SNList {F V : Type} (rules : List (Rule F V)) : Prop :=
  SN (· ∈ rules)

/-- A strongly normalizing TRS admits no infinite rewrite sequence. -/
theorem SN.no_infinite_chain {F V : Type} {R : Rule F V → Prop} (hsn : SN R) :
    ¬ ∃ seq : Nat → FTerm F V, ∀ n, TRSStep R (seq n) (seq (n + 1)) := by
  rintro ⟨seq, hseq⟩
  have hcontra : ∀ t, Acc (flip (TRSStep R)) t → ∀ n, seq n = t → False := by
    intro t ha
    induction ha with
    | intro x _ ih =>
      intro n hn
      subst hn
      exact ih (seq (n + 1)) (hseq n) (n + 1) rfl
  exact hcontra (seq 0) (hsn.apply (seq 0)) 0 rfl

/-- Classical converse: absence of infinite rewrite sequences implies strong normalization. -/
theorem SN.of_no_infinite_chain {F V : Type} {R : Rule F V → Prop}
    (hno : ¬ ∃ seq : Nat → FTerm F V, ∀ n, TRSStep R (seq n) (seq (n + 1))) : SN R := by
  classical
  refine ⟨fun t => ?_⟩
  by_contra hnot
  have hstep : ∀ s, ¬ Acc (flip (TRSStep R)) s →
      ∃ s', TRSStep R s s' ∧ ¬ Acc (flip (TRSStep R)) s' := by
    intro s hs
    by_contra hall
    exact hs (Acc.intro s fun y hy => Classical.byContradiction fun hny => hall ⟨y, hy, hny⟩)
  let seq : Nat → {s : FTerm F V // ¬ Acc (flip (TRSStep R)) s} :=
    Nat.rec ⟨t, hnot⟩ fun _ cur =>
      let h := hstep cur.1 cur.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  refine hno ⟨fun n => (seq n).1, fun n => ?_⟩
  exact (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1

/-- Well-arity preservation: if every rule's RHS is well-arity whenever its LHS is, and every
rule has well-arity LHS/RHS, then `TRSStep` preserves `WellArity` when applied to well-arity
substitutions (in particular, if every variable in `r.rhs` appears in `r.lhs` or all rules are
well-arity on ground/well-arity terms). Here we state the crisp sufficient condition where
`r.rhs` is well-arity and every variable of `r.rhs` occurs in `r.lhs`. -/
def TermVars {F V : Type} : FTerm F V → List V
  | .var x => [x]
  | .app _ args => termVarsList args
where
  -- Collect all variable occurrences from a list of terms.
  termVarsList : List (FTerm F V) → List V
    | [] => []
    | t :: ts => TermVars t ++ termVarsList ts

/-- If `x ∈ TermVars t` and `applySubst σ t` is well-arity, then `σ x` is well-arity. -/
theorem wellArity_subst_of_mem_vars {F V : Type} {ar : F → Nat} {σ : Subst F V}
    {t : FTerm F V} (ht : FTerm.WellArity ar (applySubst σ t)) {x : V} (hx : x ∈ TermVars t) :
    FTerm.WellArity ar (σ x) := by
  induction t using FTerm.ind with
  | hvar y =>
    simp only [TermVars, List.mem_singleton] at hx
    subst hx
    exact ht
  | happ f args ih =>
    rw [applySubst_app, FTerm.wellArity_app_iff] at ht
    simp only [TermVars] at hx
    have hargs : ∀ u ∈ args, FTerm.WellArity ar (applySubst σ u) := fun u hu =>
      ht.2 (applySubst σ u) (List.mem_map.mpr ⟨u, hu, rfl⟩)
    clear ht f
    induction args with
    | nil => cases hx
    | cons a as iha =>
      simp only [TermVars.termVarsList, List.mem_append] at hx
      rcases hx with ha | has
      · exact ih a (List.mem_cons_self ..) (hargs a (List.mem_cons_self ..)) ha
      · exact iha (fun u hu => ih u (List.mem_cons_of_mem _ hu)) has
          (fun u hu => hargs u (List.mem_cons_of_mem _ hu))

/-- If every rule in `R` has well-arity `rhs` and satisfies the standard TRS variable condition
`TermVars r.rhs ⊆ TermVars r.lhs`, then `TRSStep R` preserves `WellArity ar`. -/
theorem TRSStep.preserves_wellArity {F V : Type} {ar : F → Nat} {R : Rule F V → Prop}
    (hR : ∀ r, R r → FTerm.WellArity ar r.rhs ∧ ∀ x ∈ TermVars r.rhs, x ∈ TermVars r.lhs)
    {s t : FTerm F V} (hstep : TRSStep R s t) (hs : FTerm.WellArity ar s) :
    FTerm.WellArity ar t := by
  cases hstep with
  | mk r hr C σ =>
    rcases Ctxt.wellArity_of_fill hs with ⟨hC, hlhs⟩
    rcases hR r hr with ⟨hrhs, hvars⟩
    have hsub : ∀ u : FTerm F V, FTerm.WellArity ar u →
        (∀ x ∈ TermVars u, x ∈ TermVars r.lhs) → FTerm.WellArity ar (applySubst σ u) := by
      intro u hu huv
      induction u using FTerm.ind with
      | hvar x =>
        exact wellArity_subst_of_mem_vars hlhs (huv x (by simp [TermVars]))
      | happ f args ih =>
        rw [FTerm.wellArity_app_iff] at hu
        rw [applySubst_app, FTerm.wellArity_app_iff]
        refine ⟨by simp [hu.1], ?_⟩
        intro v hv
        rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        refine ih w hw (hu.2 w hw) (fun x hx => huv x ?_)
        simp only [TermVars]
        clear hu huv ih hlhs hC hv
        induction args with
        | nil => cases hw
        | cons a as iha =>
          simp only [TermVars.termVarsList, List.mem_append]
          cases hw with
          | head => exact Or.inl hx
          | tail _ hmem => exact Or.inr (iha hmem)
    exact Ctxt.fill_wellArity hC (hsub r.rhs hrhs hvars)

/-! ## Section 4: Reduction Orderings and the Manna–Ness Termination Theorem -/

/-- A reduction ordering on `FTerm F V`: a strict partial order that is well-founded,
closed under contexts (monotonicity), and closed under substitutions (stability). -/
structure ReductionOrdering (F V : Type) where
  -- Strict ordering `gt s t` (read `s > t`).
  gt : FTerm F V → FTerm F V → Prop
  -- Irreflexivity: no term is strictly greater than itself.
  irrefl : ∀ t, ¬ gt t t
  -- Transitivity of `gt`.
  trans : ∀ {s t u}, gt s t → gt t u → gt s u
  -- Well-foundedness of `flip gt`: no infinite strictly descending chain `t₀ > t₁ > ...`.
  wf : WellFounded (flip gt)
  -- Context closure (monotonicity): `s > t → C[s] > C[t]`.
  ctxt_closed : ∀ (C : Ctxt F V) {s t}, gt s t → gt (C.fill s) (C.fill t)
  -- Substitution closure (stability): `s > t → σ(s) > σ(t)`.
  subst_closed : ∀ (σ : Subst F V) {s t}, gt s t → gt (applySubst σ s) (applySubst σ t)

/-- Construct a `ReductionOrdering` from single-argument monotonicity instead of general
context closure. -/
def ReductionOrdering.ofMonoArg {F V : Type}
    (gt : FTerm F V → FTerm F V → Prop)
    (irrefl : ∀ t, ¬ gt t t)
    (trans : ∀ {s t u}, gt s t → gt t u → gt s u)
    (wf : WellFounded (flip gt))
    (mono_arg : ∀ (f : F) (l : List (FTerm F V)) {s t} (r : List (FTerm F V)),
      gt s t → gt (.app f (l ++ s :: r)) (.app f (l ++ t :: r)))
    (subst_closed : ∀ (σ : Subst F V) {s t}, gt s t → gt (applySubst σ s) (applySubst σ t)) :
    ReductionOrdering F V where
  gt := gt
  irrefl := irrefl
  trans := trans
  wf := wf
  ctxt_closed := ctxt_closed_iff_mono_arg.mpr mono_arg
  subst_closed := subst_closed

/-- **Manna–Ness / Reduction-Ordering Termination Theorem (Soundness):**
If every rule `l → r` of `R` is oriented strictly (`ord.gt l r`) by a reduction ordering `ord`,
then `R` is strongly normalizing (`SN R`). -/
theorem manna_ness_termination {F V : Type} (ord : ReductionOrdering F V)
    (R : Rule F V → Prop) (horient : ∀ r, R r → ord.gt r.lhs r.rhs) : SN R := by
  refine Subrelation.wf (fun {t s} hstep => ?_) ord.wf
  cases hstep with
  | mk r hr C σ =>
    exact ord.ctxt_closed C (ord.subst_closed σ (horient r hr))

/-- **Completeness of Reduction Orderings (Manna–Ness / Dershowitz):**
A TRS `R` is strongly normalizing if and only if there exists a reduction ordering orienting
every rule of `R`. -/
theorem sn_iff_exists_reductionOrdering {F V : Type} (R : Rule F V → Prop) :
    SN R ↔ ∃ ord : ReductionOrdering F V, ∀ r, R r → ord.gt r.lhs r.rhs := by
  constructor
  · intro hsn
    let gt : FTerm F V → FTerm F V → Prop := Relation.TransGen (TRSStep R)
    have hwf_flip : WellFounded (flip gt) := by
      have hsub : Subrelation (flip gt) (Relation.TransGen (flip (TRSStep R))) := by
        intro a b h
        exact Relation.transGen_swap.mp h
      exact Subrelation.wf hsub (WellFounded.transGen hsn)
    have hirrefl : ∀ t, ¬ gt t t := fun t ht =>
      (WellFounded.irrefl hwf_flip).irrefl t ht
    have hctxt : ∀ (C : Ctxt F V) {s t}, gt s t → gt (C.fill s) (C.fill t) := by
      intro C s t h
      induction h with
      | single h1 => exact Relation.TransGen.single (h1.ctxt C)
      | tail _ h1 ih => exact Relation.TransGen.tail ih (h1.ctxt C)
    have hsubst : ∀ (σ : Subst F V) {s t}, gt s t → gt (applySubst σ s) (applySubst σ t) := by
      intro σ s t h
      induction h with
      | single h1 => exact Relation.TransGen.single (h1.subst σ)
      | tail _ h1 ih => exact Relation.TransGen.tail ih (h1.subst σ)
    refine ⟨⟨gt, hirrefl, fun h1 h2 => Relation.TransGen.trans h1 h2, hwf_flip, hctxt, hsubst⟩,
      fun r hr => ?_⟩
    have hroot := TRSStep.root hr idSubst
    simp only [applySubst_id] at hroot
    exact Relation.TransGen.single hroot
  · rintro ⟨ord, horient⟩
    exact manna_ness_termination ord R horient

/-! ## Section 5: Homeomorphic Embedding and Simplification Orderings -/

/-- Higman's subsequence embedding on lists lifted along a base relation `R`:
`ListEmb R xs ys` holds when `xs` embeds order-preservingly into `ys` with pairwise `R`. -/
inductive ListEmb {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  -- The empty list embeds into the empty list.
  | nil : ListEmb R [] []
  -- Skip a head element `b` of the target list.
  | skip (b : α) {xs ys : List α} : ListEmb R xs ys → ListEmb R xs (b :: ys)
  -- Match head `a` with head `b` via `R a b` and continue on tails.
  | cons {a b : α} {xs ys : List α} : R a b → ListEmb R xs ys → ListEmb R (a :: xs) (b :: ys)

namespace ListEmb

variable {α : Type} {R S : α → α → Prop}

/-- The empty list embeds into every list. -/
theorem nil_left (ys : List α) : ListEmb R [] ys := by
  induction ys with
  | nil => exact .nil
  | cons b bs ih => exact .skip b ih

/-- Reflexivity of `ListEmb R` whenever `R` is reflexive. -/
theorem refl (hrefl : ∀ a, R a a) (xs : List α) : ListEmb R xs xs := by
  induction xs with
  | nil => exact .nil
  | cons a as ih => exact .cons (hrefl a) ih

/-- Transitivity of `ListEmb R` whenever `R` is transitive. -/
theorem trans (htrans : ∀ {a b c}, R a b → R b c → R a c)
    {xs ys zs : List α} (h1 : ListEmb R xs ys) (h2 : ListEmb R ys zs) :
    ListEmb R xs zs := by
  induction h2 generalizing xs with
  | nil => exact h1
  | skip c _ ih => exact .skip c (ih h1)
  | cons hbc _ ih =>
    cases h1 with
    | skip _ h1' => exact .skip _ (ih h1')
    | cons hab h1' => exact .cons (htrans hab hbc) (ih h1')

/-- Monotonicity of `ListEmb` in the underlying relation. -/
theorem mono (hsub : ∀ {a b}, R a b → S a b) {xs ys : List α} (h : ListEmb R xs ys) :
    ListEmb S xs ys := by
  induction h with
  | nil => exact .nil
  | skip b _ ih => exact .skip b ih
  | cons hab _ ih => exact .cons (hsub hab) ih

/-- `ListEmb R xs ys` implies `xs.length ≤ ys.length`. -/
theorem length_le {xs ys : List α} (h : ListEmb R xs ys) : xs.length ≤ ys.length := by
  induction h with
  | nil => exact Nat.le_refl 0
  | skip _ _ ih => exact Nat.le_succ_of_le ih
  | cons _ _ ih => exact Nat.succ_le_succ ih

/-- Equal-length `ListEmb` cannot skip any element, so it coincides with pointwise `List.Forall₂`. -/
theorem forall₂_of_length_eq {xs ys : List α} (h : ListEmb R xs ys) (hlen : xs.length = ys.length) :
    List.Forall₂ R xs ys := by
  induction h with
  | nil => exact .nil
  | skip _ h' _ =>
    have hle := h'.length_le
    simp only [List.length_cons] at hlen
    omega
  | cons hab _ ih =>
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact .cons hab (ih hlen)

/-- `List.Forall₂ R` implies `ListEmb R`. -/
theorem of_forall₂ {xs ys : List α} (h : List.Forall₂ R xs ys) : ListEmb R xs ys := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons hab ih

/-- Congruence of `ListEmb` under `List.append`. -/
theorem append {xs₁ xs₂ ys₁ ys₂ : List α} (h1 : ListEmb R xs₁ ys₁) (h2 : ListEmb R xs₂ ys₂) :
    ListEmb R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | skip b _ ih => exact .skip b ih
  | cons hab _ ih => exact .cons hab ih

/-- Every tail embeds into `a :: xs` via `skip` when `R` is reflexive. -/
theorem tail_self (hrefl : ∀ a, R a a) (a : α) (xs : List α) : ListEmb R xs (a :: xs) :=
  .skip a (refl hrefl xs)

/-- Mapping a relation-preserving function preserves `ListEmb`. -/
theorem map {β : Type} {R' : β → β → Prop} (f : α → β)
    (hf : ∀ {a b}, R a b → R' (f a) (f b)) {xs ys : List α} (h : ListEmb R xs ys) :
    ListEmb R' (xs.map f) (ys.map f) := by
  induction h with
  | nil => exact .nil
  | skip b _ ih => exact .skip (f b) ih
  | cons hab _ ih => exact .cons (hf hab) ih

end ListEmb

/-- Kruskal–Dershowitz homeomorphic embedding `HomeoEmb leF leV s t` on first-order terms
parameterized by quasi-orders `leF` on function symbols and `leV` on variables. -/
inductive HomeoEmb {F V : Type} (leF : F → F → Prop) (leV : V → V → Prop) :
    FTerm F V → FTerm F V → Prop where
  -- Variables embed when related by `leV`.
  | var {x y : V} : leV x y → HomeoEmb leF leV (.var x) (.var y)
  -- Subterm / diving rule: `s` embeds into `app f args` if `s` embeds into some argument `u`.
  | sub {s : FTerm F V} {f : F} {args : List (FTerm F V)} {u : FTerm F V} :
      u ∈ args → HomeoEmb leF leV s u → HomeoEmb leF leV s (.app f args)
  -- Coupling / deletion rule: `app f ss` embeds into `app g ts` when `leF f g` and `ss`
  -- embeds order-preservingly into `ts`.
  | couple {f g : F} {ss ts : List (FTerm F V)} :
      leF f g → ListEmb (HomeoEmb leF leV) ss ts → HomeoEmb leF leV (.app f ss) (.app g ts)

/-- Standard equality-label homeomorphic embedding `s ⊴_emb t` of Dershowitz (1982). -/
abbrev TreeEmb (F V : Type) : FTerm F V → FTerm F V → Prop :=
  HomeoEmb (@Eq F) (@Eq V)

namespace HomeoEmb

variable {F V : Type} {leF : F → F → Prop} {leV : V → V → Prop}

/-- Reflexivity of `HomeoEmb` whenever `leF` and `leV` are reflexive. -/
theorem refl (hF : ∀ f, leF f f) (hV : ∀ x, leV x x) (t : FTerm F V) :
    HomeoEmb leF leV t t := by
  induction t using FTerm.ind with
  | hvar x => exact .var (hV x)
  | happ f args ih =>
    refine .couple (hF f) ?_
    induction args with
    | nil => exact .nil
    | cons a as iha =>
      exact .cons (ih a (List.mem_cons_self ..)) (iha (fun u hu => ih u (List.mem_cons_of_mem _ hu)))

/-- Helper: membership-scoped transitivity for `ListEmb`. -/
private theorem ListEmb.trans_mem {α : Type} {R : α → α → Prop}
    {xs ys zs : List α} (h1 : ListEmb R xs ys) (h2 : ListEmb R ys zs)
    (htr : ∀ {a b c}, a ∈ xs → b ∈ ys → c ∈ zs → R a b → R b c → R a c) :
    ListEmb R xs zs := by
  induction h2 generalizing xs with
  | nil => exact h1
  | skip c _ ih =>
    exact .skip c (ih h1 (fun ha hb hc => htr ha hb (List.mem_cons_of_mem _ hc)))
  | cons hbc _ ih =>
    cases h1 with
    | skip _ h1' =>
      exact .skip _ (ih h1' (fun ha hb hc =>
        htr ha (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc)))
    | cons hab h1' =>
      refine .cons (htr (List.mem_cons_self ..) (List.mem_cons_self ..)
        (List.mem_cons_self ..) hab hbc) ?_
      exact ih h1' (fun ha hb hc =>
        htr (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc))

/-- Helper: given `u ∈ xs` and `ListEmb R xs ys`, there exists `v ∈ ys` with `R u v`. -/
private theorem ListEmb.exists_mem {α : Type} {R : α → α → Prop}
    {xs ys : List α} (h : ListEmb R xs ys) {u : α} (hu : u ∈ xs) :
    ∃ v ∈ ys, R u v := by
  induction h with
  | nil => cases hu
  | skip b _ ih =>
    rcases ih hu with ⟨v, hv, huv⟩
    exact ⟨v, List.mem_cons_of_mem _ hv, huv⟩
  | cons hab _ ih =>
    cases hu with
    | head => exact ⟨_, List.mem_cons_self .., hab⟩
    | tail _ hu' =>
      rcases ih hu' with ⟨v, hv, huv⟩
      exact ⟨v, List.mem_cons_of_mem _ hv, huv⟩

/-- Transitivity of `HomeoEmb` whenever `leF` and `leV` are transitive. -/
theorem trans (hF : ∀ {f g h}, leF f g → leF g h → leF f h)
    (hV : ∀ {x y z}, leV x y → leV y z → leV x z)
    {s t u : FTerm F V} (h1 : HomeoEmb leF leV s t) (h2 : HomeoEmb leF leV t u) :
    HomeoEmb leF leV s u := by
  suffices hmain : ∀ n (s t u : FTerm F V), t.size + u.size ≤ n →
      HomeoEmb leF leV s t → HomeoEmb leF leV t u → HomeoEmb leF leV s u by
    exact hmain (t.size + u.size) s t u (Nat.le_refl _) h1 h2
  intro n
  induction n with
  | zero =>
    intro s t u hle _ _
    have ht := FTerm.size_pos t
    omega
  | succ n ih =>
    intro s t u hle h1 h2
    cases h2 with
    | var hyz =>
      cases h1 with
      | var hxy => exact .var (hV hxy hyz)
    | @sub _ h args v hmem htv =>
      have hv : v.size < (FTerm.app h args).size := FTerm.size_lt_app hmem
      exact .sub hmem (ih s t v (by omega) h1 htv)
    | @couple g h ss ts hgh hlist2 =>
      cases h1 with
      | @sub _ _ _ v hmem hsv =>
        rcases ListEmb.exists_mem hlist2 hmem with ⟨w, hw, hvw⟩
        have hv : v.size < (FTerm.app g ss).size := FTerm.size_lt_app hmem
        have hw' : w.size < (FTerm.app h ts).size := FTerm.size_lt_app hw
        exact .sub hw (ih s v w (by omega) hsv hvw)
      | @couple f _ rs _ hfg hlist1 =>
        refine .couple (hF hfg hgh) (ListEmb.trans_mem hlist1 hlist2 ?_)
        intro a b c _ hb hc hab hbc
        have hb' : b.size < (FTerm.app g ss).size := FTerm.size_lt_app hb
        have hc' : c.size < (FTerm.app h ts).size := FTerm.size_lt_app hc
        exact ih a b c (by omega) hab hbc

/-- Homeomorphic embedding is monotone with respect to `FTerm.size`. -/
theorem size_le {s t : FTerm F V} (h : HomeoEmb leF leV s t) : s.size ≤ t.size := by
  suffices hmain : ∀ n (s t : FTerm F V), t.size ≤ n → HomeoEmb leF leV s t → s.size ≤ t.size by
    exact hmain t.size s t (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro s t hle _
    have ht := FTerm.size_pos t
    omega
  | succ n ih =>
    intro s t hle h
    cases h with
    | var _ => exact Nat.le_refl 1
    | @sub _ f args u hu hsu =>
      have hu' : u.size < (FTerm.app f args).size := FTerm.size_lt_app hu
      exact Nat.le_trans (ih s u (by omega) hsu) (Nat.le_of_lt hu')
    | @couple f g ss ts _ hlist =>
      simp only [FTerm.size]
      suffices hlist_le : ∀ {xs ys : List (FTerm F V)},
          ListEmb (HomeoEmb leF leV) xs ys →
          (∀ y ∈ ys, y.size ≤ n) →
          FTerm.size.listSize xs ≤ FTerm.size.listSize ys by
        have hys : ∀ y ∈ ts, y.size ≤ n := fun y hy => by
          have hy' := FTerm.size_lt_app (f := g) hy
          omega
        have hls := hlist_le hlist hys
        omega
      intro xs ys hl
      induction hl with
      | nil => intro _; exact Nat.le_refl 0
      | skip b _ ihl =>
        intro hys
        have hrec := ihl (fun y hy => hys y (List.mem_cons_of_mem _ hy))
        simp only [FTerm.listSize_cons]
        omega
      | cons hab _ ihl =>
        intro hys
        have ha := ih _ _ (hys _ (List.mem_cons_self ..)) hab
        have hrec := ihl (fun y hy => hys y (List.mem_cons_of_mem _ hy))
        simp only [FTerm.listSize_cons]
        omega

/-- Every proper subterm homeomorphically embeds into the parent term when `leF`, `leV` are
reflexive. -/
theorem of_properSubterm (hF : ∀ f, leF f f) (hV : ∀ x, leV x x)
    (hFtr : ∀ {f g h}, leF f g → leF g h → leF f h)
    (hVtr : ∀ {x y z}, leV x y → leV y z → leV x z)
    {s t : FTerm F V} (h : FTerm.ProperSubterm s t) : HomeoEmb leF leV s t := by
  induction h with
  | single h1 =>
    rcases h1 with ⟨f, args, rfl, hmem⟩
    exact .sub hmem (refl hF hV _)
  | tail _ hstep ih =>
    rcases hstep with ⟨f, args, rfl, hmem⟩
    exact @HomeoEmb.trans F V leF leV hFtr hVtr _ _ _ ih (.sub hmem (refl hF hV _))

/-- `TreeEmb` is reflexive. -/
theorem treeEmb_refl (t : FTerm F V) : TreeEmb F V t t :=
  refl (fun _ => rfl) (fun _ => rfl) t

/-- `TreeEmb` is transitive. -/
theorem treeEmb_trans {s t u : FTerm F V} (h1 : TreeEmb F V s t) (h2 : TreeEmb F V t u) :
    TreeEmb F V s u :=
  @HomeoEmb.trans F V (@Eq F) (@Eq V) (fun h1 h2 => Eq.trans h1 h2) (fun h1 h2 => Eq.trans h1 h2)
    s t u h1 h2

/-- Variable renaming `FTerm.mapVar` preserves `TreeEmb`. -/
theorem treeEmb_mapVar {W : Type} (ρ : V → W) {s t : FTerm F V} (h : TreeEmb F V s t) :
    TreeEmb F W (FTerm.mapVar ρ s) (FTerm.mapVar ρ t) := by
  suffices hmain : ∀ n (s t : FTerm F V), t.size ≤ n → TreeEmb F V s t →
      TreeEmb F W (FTerm.mapVar ρ s) (FTerm.mapVar ρ t) by
    exact hmain t.size s t (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro s t hle _
    have ht := FTerm.size_pos t
    omega
  | succ n ih =>
    intro s t hle h
    cases h with
    | var hxy => subst hxy; exact .var rfl
    | @sub _ f args u hu hsu =>
      have hu' : u.size < (FTerm.app f args).size := FTerm.size_lt_app hu
      rw [FTerm.mapVar, FTerm.mapVarList_eq_map]
      exact .sub (List.mem_map.mpr ⟨u, hu, rfl⟩) (ih s u (by omega) hsu)
    | @couple f g ss ts hfg hlist =>
      subst hfg
      rw [FTerm.mapVar, FTerm.mapVar, FTerm.mapVarList_eq_map, FTerm.mapVarList_eq_map]
      refine .couple rfl ?_
      have hys : ∀ y ∈ ts, y.size ≤ n := fun y hy => by
        have hy' := FTerm.size_lt_app (f := f) hy
        omega
      clear hle
      induction hlist with
      | nil => exact .nil
      | skip b _ ihl =>
        exact .skip (FTerm.mapVar ρ b) (ihl (fun y hy => hys y (List.mem_cons_of_mem _ hy)))
      | cons hab _ ihl =>
        exact .cons (ih _ _ (hys _ (List.mem_cons_self ..)) hab)
          (ihl (fun y hy => hys y (List.mem_cons_of_mem _ hy)))

end HomeoEmb

/-- **Varyadic Simplification Ordering (Dershowitz 1982):**
A strict partial order `gt` on `FTerm F V` satisfying single-argument monotonicity
(equivalently context closure), the subterm property `f(... t ...) > t`, and the deletion
property `f(l ++ t :: r) > f(l ++ r)`. -/
structure SimplificationOrdering (F V : Type) where
  -- Strict ordering `gt s t` (read `s > t`).
  gt : FTerm F V → FTerm F V → Prop
  -- Irreflexivity of `gt`.
  irrefl : ∀ t, ¬ gt t t
  -- Transitivity of `gt`.
  trans : ∀ {s t u}, gt s t → gt t u → gt s u
  -- Monotonicity (replacement): `s > t → f(l ++ s :: r) > f(l ++ t :: r)`.
  mono_arg : ∀ (f : F) (l : List (FTerm F V)) {s t} (r : List (FTerm F V)),
    gt s t → gt (.app f (l ++ s :: r)) (.app f (l ++ t :: r))
  -- Subterm property: every immediate argument is strictly smaller than the application.
  subterm : ∀ (f : F) (args : List (FTerm F V)) {t}, t ∈ args → gt (.app f args) t
  -- Deletion property: deleting an argument strictly decreases the application term.
  deletion : ∀ (f : F) (l : List (FTerm F V)) (t : FTerm F V) (r : List (FTerm F V)),
    gt (.app f (l ++ t :: r)) (.app f (l ++ r))

/-- Context closure derived from `SimplificationOrdering.mono_arg`. -/
theorem SimplificationOrdering.ctxt_closed {F V : Type} (ord : SimplificationOrdering F V)
    (C : Ctxt F V) {s t : FTerm F V} (h : ord.gt s t) : ord.gt (C.fill s) (C.fill t) :=
  ctxt_closed_iff_mono_arg.mpr ord.mono_arg C h

/-- Helper: reflexive closure `s = t ∨ ord.gt t s` lifts across `ListEmb` under `app f`
using `mono_arg` and `deletion`. -/
private theorem SimplificationOrdering.app_ge_of_listEmb {F V : Type}
    (ord : SimplificationOrdering F V) (f : F) {ss ts : List (FTerm F V)}
    (hl : ListEmb (fun a b => a = b ∨ ord.gt b a) ss ts) :
    FTerm.app f ss = FTerm.app f ts ∨ ord.gt (.app f ts) (.app f ss) := by
  suffices hgen : ∀ (pre : List (FTerm F V)) {xs ys : List (FTerm F V)},
      ListEmb (fun a b => a = b ∨ ord.gt b a) xs ys →
      FTerm.app f (pre ++ xs) = FTerm.app f (pre ++ ys) ∨
        ord.gt (.app f (pre ++ ys)) (.app f (pre ++ xs)) by
    simpa using hgen [] hl
  intro pre xs ys h
  induction h generalizing pre with
  | nil => exact Or.inl rfl
  | @skip b xs' ys' _ ih =>
    have hdel : ord.gt (.app f (pre ++ b :: ys')) (.app f (pre ++ ys')) :=
      ord.deletion f pre b ys'
    rcases ih pre with heq | hgt
    · exact Or.inr (heq ▸ hdel)
    · exact Or.inr (ord.trans hdel hgt)
  | @cons a b xs' ys' hab _ ih =>
    have hrec := ih (pre ++ [a])
    simp only [List.append_assoc, List.singleton_append] at hrec
    rcases hab with rfl | hba
    · exact hrec
    · have hstep : ord.gt (.app f (pre ++ b :: ys')) (.app f (pre ++ a :: ys')) :=
        ord.mono_arg f pre ys' hba
      rcases hrec with heq | hgt
      · exact Or.inr (heq ▸ hstep)
      · exact Or.inr (ord.trans hstep hgt)

/-- **Fundamental Simplification-Embedding Lemma (Dershowitz 1982, Lemma):**
Every varyadic simplification ordering contains the strict homeomorphic embedding relation:
`TreeEmb F V s t → s = t ∨ ord.gt t s`. -/
theorem SimplificationOrdering.treeEmb_le {F V : Type} (ord : SimplificationOrdering F V)
    {s t : FTerm F V} (h : TreeEmb F V s t) : s = t ∨ ord.gt t s := by
  suffices hmain : ∀ n (s t : FTerm F V), t.size ≤ n → TreeEmb F V s t →
      s = t ∨ ord.gt t s by
    exact hmain t.size s t (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro s t hle _
    have ht := FTerm.size_pos t
    omega
  | succ n ih =>
    intro s t hle h
    cases h with
    | var hxy => subst hxy; exact Or.inl rfl
    | @sub _ f args u hu hsu =>
      have hu' : u.size < (FTerm.app f args).size := FTerm.size_lt_app hu
      have hsub : ord.gt (.app f args) u := ord.subterm f args hu
      rcases ih s u (by omega) hsu with rfl | hgt
      · exact Or.inr hsub
      · exact Or.inr (ord.trans hsub hgt)
    | @couple f g ss ts hfg hlist =>
      subst hfg
      have hys : ∀ y ∈ ts, y.size ≤ n := fun y hy => by
        have hy' := FTerm.size_lt_app (f := f) hy
        omega
      have hl : ListEmb (fun a b => a = b ∨ ord.gt b a) ss ts := by
        clear hle
        induction hlist with
        | nil => exact .nil
        | skip b _ ihl =>
          exact .skip b (ihl (fun y hy => hys y (List.mem_cons_of_mem _ hy)))
        | cons hab _ ihl =>
          exact .cons (ih _ _ (hys _ (List.mem_cons_self ..)) hab)
            (ihl (fun y hy => hys y (List.mem_cons_of_mem _ hy)))
      exact ord.app_ge_of_listEmb f hl

/-- **Fixed-Arity Simplification Ordering (Dershowitz 1982):**
Over a fixed-arity signature `ar : F → Nat`, no deletion axiom is needed: strict partial
order, single-argument monotonicity, and the subterm property suffice for homeomorphic
embedding containment on all `WellArity ar` terms (covering `LPO` directly). -/
structure FixedAritySimplificationOrdering {F : Type} (ar : F → Nat) (V : Type) where
  -- Strict ordering `gt s t` (read `s > t`).
  gt : FTerm F V → FTerm F V → Prop
  -- Irreflexivity of `gt`.
  irrefl : ∀ t, ¬ gt t t
  -- Transitivity of `gt`.
  trans : ∀ {s t u}, gt s t → gt t u → gt s u
  -- Monotonicity (replacement): `s > t → f(l ++ s :: r) > f(l ++ t :: r)`.
  mono_arg : ∀ (f : F) (l : List (FTerm F V)) {s t} (r : List (FTerm F V)),
    gt s t → gt (.app f (l ++ s :: r)) (.app f (l ++ t :: r))
  -- Subterm property: every immediate argument is strictly smaller than the application.
  subterm : ∀ (f : F) (args : List (FTerm F V)) {t}, t ∈ args → gt (.app f args) t

/-- Context closure derived from `FixedAritySimplificationOrdering.mono_arg`. -/
theorem FixedAritySimplificationOrdering.ctxt_closed {F V : Type} {ar : F → Nat}
    (ord : FixedAritySimplificationOrdering ar V) (C : Ctxt F V) {s t : FTerm F V}
    (h : ord.gt s t) : ord.gt (C.fill s) (C.fill t) :=
  ctxt_closed_iff_mono_arg.mpr ord.mono_arg C h

/-- Every varyadic `SimplificationOrdering` restricts to a `FixedAritySimplificationOrdering`. -/
def SimplificationOrdering.toFixedArity {F V : Type} (ar : F → Nat)
    (ord : SimplificationOrdering F V) : FixedAritySimplificationOrdering ar V where
  gt := ord.gt
  irrefl := ord.irrefl
  trans := ord.trans
  mono_arg := ord.mono_arg
  subterm := ord.subterm

/-- Helper: `List.Forall₂ (fun a b => a = b ∨ ord.gt b a)` lifts under `app f` using only
`mono_arg` (no deletion). -/
private theorem FixedAritySimplificationOrdering.app_ge_of_forall₂ {F V : Type} {ar : F → Nat}
    (ord : FixedAritySimplificationOrdering ar V) (f : F) {ss ts : List (FTerm F V)}
    (hl : List.Forall₂ (fun a b => a = b ∨ ord.gt b a) ss ts) :
    FTerm.app f ss = FTerm.app f ts ∨ ord.gt (.app f ts) (.app f ss) := by
  suffices hgen : ∀ (pre : List (FTerm F V)) {xs ys : List (FTerm F V)},
      List.Forall₂ (fun a b => a = b ∨ ord.gt b a) xs ys →
      FTerm.app f (pre ++ xs) = FTerm.app f (pre ++ ys) ∨
        ord.gt (.app f (pre ++ ys)) (.app f (pre ++ xs)) by
    simpa using hgen [] hl
  intro pre xs ys h
  induction h generalizing pre with
  | nil => exact Or.inl rfl
  | @cons a b xs' ys' hab _ ih =>
    have hrec := ih (pre ++ [a])
    simp only [List.append_assoc, List.singleton_append] at hrec
    rcases hab with rfl | hba
    · exact hrec
    · have hstep : ord.gt (.app f (pre ++ b :: ys')) (.app f (pre ++ a :: ys')) :=
        ord.mono_arg f pre ys' hba
      rcases hrec with heq | hgt
      · exact Or.inr (heq ▸ hstep)
      · exact Or.inr (ord.trans hstep hgt)

/-- **Fixed-Arity Simplification-Embedding Lemma (Dershowitz 1982):**
On `WellArity ar` terms, equal-symbol coupling forces equal argument lengths, so every
`FixedAritySimplificationOrdering` contains strict homeomorphic embedding without needing
deletion: `WellArity ar s → WellArity ar t → TreeEmb F V s t → s = t ∨ ord.gt t s`. -/
theorem FixedAritySimplificationOrdering.treeEmb_le {F V : Type} {ar : F → Nat}
    (ord : FixedAritySimplificationOrdering ar V) {s t : FTerm F V}
    (hs : FTerm.WellArity ar s) (ht : FTerm.WellArity ar t) (h : TreeEmb F V s t) :
    s = t ∨ ord.gt t s := by
  suffices hmain : ∀ n (s t : FTerm F V), t.size ≤ n →
      FTerm.WellArity ar s → FTerm.WellArity ar t → TreeEmb F V s t →
      s = t ∨ ord.gt t s by
    exact hmain t.size s t (Nat.le_refl _) hs ht h
  intro n
  induction n with
  | zero =>
    intro s t hle _ _ _
    have ht' := FTerm.size_pos t
    omega
  | succ n ih =>
    intro s t hle hs ht h
    cases h with
    | var hxy => subst hxy; exact Or.inl rfl
    | @sub _ f args u hu hsu =>
      rw [FTerm.wellArity_app_iff] at ht
      have hu' : u.size < (FTerm.app f args).size := FTerm.size_lt_app hu
      have hsub : ord.gt (.app f args) u := ord.subterm f args hu
      rcases ih s u (by omega) hs (ht.2 u hu) hsu with rfl | hgt
      · exact Or.inr hsub
      · exact Or.inr (ord.trans hsub hgt)
    | @couple f g ss ts hfg hlist =>
      subst hfg
      rw [FTerm.wellArity_app_iff] at hs ht
      have hlen : ss.length = ts.length := hs.1.trans ht.1.symm
      have hf2 : List.Forall₂ (TreeEmb F V) ss ts := hlist.forall₂_of_length_eq hlen
      have hys : ∀ y ∈ ts, y.size ≤ n := fun y hy => by
        have hy' := FTerm.size_lt_app (f := f) hy
        omega
      have hl : List.Forall₂ (fun a b => a = b ∨ ord.gt b a) ss ts := by
        have hss := hs.2
        have hts := ht.2
        clear hle hlist hlen hs ht
        induction hf2 with
        | nil => exact .nil
        | cons hab _ ihl =>
          refine .cons (ih _ _ (hys _ (List.mem_cons_self ..))
            (hss _ (List.mem_cons_self ..)) (hts _ (List.mem_cons_self ..)) hab) ?_
          exact ihl (fun y hy => hys y (List.mem_cons_of_mem _ hy))
            (fun x hx => hss x (List.mem_cons_of_mem _ hx))
            (fun y hy => hts y (List.mem_cons_of_mem _ hy))
      exact ord.app_ge_of_forall₂ f hl

end PNP.Dershowitz82TermOrderCore

