/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Ordinal Tense Logic Syntax, Well-Order Semantics, and Cluster Hypersequents

Core syntactic and semantic foundations for David Baelde, Anthony Lick, and Sylvain Schmitz,
*"A Hypersequent Calculus with Clusters for Tense Logic over Ordinals"*,
*FSTTCS 2018*, LIPIcs Vol. 122, pp. 15:1-15:19 (`doi:10.4230/LIPIcs.FSTTCS.2018.15`).

## Contents

1. **Tense Logic Syntax (`TenseFormula`) and Subformula Utilities:**
   - Falsum `bot`, variables `var : Nat`, implication `imp`, future necessity `glob` (`G`),
     past necessity `hist` (`H`), and derived connectives.
   - Duplicate-free subformula closure (`subformulas`, `subformulaSize`) and pigeonhole bound.
2. **General Well-Ordered Frames (`WellOrderFrame`) and Initial Segments (`InitSeg`):**
   - Strict well-founded linear orders and downward-closed initial segments (`alpha + 1`),
     with `supSeg` supremum construction and `wf_min` well-founded minimum extraction.
3. **Concrete Periodic Ordinals below `omega^2` (`Ord2`):**
   - Lexicographic pairs `(k, m) : Prod Nat Nat` (`omega * k + m`), `ord2Add`, `Ord2Frame`.
4. **Annotated Hypersequents with Clusters (`Sequent`, `Cell`, `Hypersequent`, `RelPos`):**
   - Flat position indexing, non-reflexive `RelPos` on singleton cells, `WellFormed`, `oType`.
5. **Ordinal Hypersequent Semantics (`Embedding`, `AnnotationRespecting`, `Valid`, `IsCounterModelOf`):**
   - Limit-preserving monotone embeddings, annotation condition, and ordinal validity predicates.
-/

set_option autoImplicit false

namespace PNP.BaeldeLS18

universe u

/-! ## Section 1: Tense Formulas, Set Helpers, and Subformula Closure -/

/-- Pure ASCII list membership predicate. -/
abbrev MemL {alpha : Type} (x : alpha) (xs : List alpha) : Prop :=
  Membership.mem xs x

/-- Pure ASCII list non-membership predicate. -/
abbrev NotMemL {alpha : Type} (x : alpha) (xs : List alpha) : Prop :=
  Not (Membership.mem xs x)

/-- Rewrites an `if-then-else` expression to its true branch under a true guard. -/
theorem ite_eq_left {alpha : Type} {p : Prop} [h : Decidable p] {a b : alpha} (hp : p) :
    (if p then a else b) = a := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

/-- Rewrites an `if-then-else` expression to its false branch under a false guard. -/
theorem ite_eq_right {alpha : Type} {p : Prop} [h : Decidable p] {a b : alpha} (hnp : Not p) :
    (if p then a else b) = b := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

/-- Membership in a list via index lookup `xs[i]? = some x`. -/
theorem mem_iff_getElem?_some {alpha : Type} {x : alpha} {xs : List alpha} :
    MemL x xs <-> Exists fun i : Nat => xs[i]? = some x := by
  induction xs with
  | nil => refine Iff.intro (fun h => by simp [MemL] at h) (fun h => by cases h with | intro i hi => simp at hi)
  | cons y ys ih =>
    refine Iff.intro ?_ ?_
    . intro h
      cases List.mem_cons.mp h with
      | inl heq => subst heq; exact Exists.intro 0 rfl
      | inr htail => cases ih.mp htail with | intro i hi => exact Exists.intro (i + 1) hi
    . intro h
      cases h with | intro i hi => cases i with
      | zero => simp at hi; subst hi; exact List.mem_cons_self ..
      | succ k => exact List.mem_cons_of_mem y (ih.mpr (Exists.intro k hi))

/-- Tense logic formulas over countable propositional variables (`Nat`):
`bot`, `var p`, `imp lhs rhs`, `glob body` (`G`), and `hist body` (`H`). -/
inductive TenseFormula : Type where
  | bot : TenseFormula
  | var (p : Nat) : TenseFormula
  | imp (lhs rhs : TenseFormula) : TenseFormula
  | glob (body : TenseFormula) : TenseFormula
  | hist (body : TenseFormula) : TenseFormula
  deriving DecidableEq, Repr

namespace TenseFormula

/-- Classical negation `~phi := phi -> bot`. -/
def neg (phi : TenseFormula) : TenseFormula := .imp phi .bot

/-- Classical truth `top := ~bot`. -/
def top : TenseFormula := neg .bot

/-- Classical disjunction `phi \/ psi := (~phi) -> psi`. -/
def disj (phi psi : TenseFormula) : TenseFormula := .imp (neg phi) psi

/-- Classical conjunction `phi /\ psi := ~(phi -> ~psi)`. -/
def conj (phi psi : TenseFormula) : TenseFormula := neg (.imp phi (neg psi))

/-- Future possibility `F phi := ~G(~phi)`. -/
def fut (phi : TenseFormula) : TenseFormula := neg (.glob (neg phi))

/-- Past possibility `P phi := ~H(~phi)`. -/
def past (phi : TenseFormula) : TenseFormula := neg (.hist (neg phi))

/-- Raw pre-order list of all subformulas occurring in a tense formula (with duplicates). -/
def rawSubformulas : TenseFormula -> List TenseFormula
  | .bot => [.bot]
  | .var p => [.var p]
  | .imp a b => .imp a b :: (rawSubformulas a ++ rawSubformulas b)
  | .glob a => .glob a :: rawSubformulas a
  | .hist a => .hist a :: rawSubformulas a

/-- Every formula appears in its own `rawSubformulas` list. -/
theorem self_mem_rawSubformulas (phi : TenseFormula) : MemL phi (rawSubformulas phi) := by
  cases phi <;> simp [MemL, rawSubformulas]

/-- Transitivity of `rawSubformulas` containment. -/
theorem rawSubformulas_trans {x y c : TenseFormula}
    (hx : MemL x (rawSubformulas c)) (hy : MemL y (rawSubformulas x)) :
    MemL y (rawSubformulas c) := by
  induction c with
  | bot =>
    simp only [MemL, rawSubformulas, List.mem_singleton] at hx
    subst hx; exact hy
  | var p =>
    simp only [MemL, rawSubformulas, List.mem_singleton] at hx
    subst hx; exact hy
  | imp a b iha ihb =>
    simp only [MemL, rawSubformulas, List.mem_cons, List.mem_append] at hx
    simp only [MemL, rawSubformulas, List.mem_cons, List.mem_append]
    cases hx with
    | inl hEq =>
      subst hEq
      simp only [rawSubformulas, List.mem_cons, List.mem_append] at hy
      exact hy
    | inr hlr =>
      cases hlr with
      | inl ha => exact Or.inr (Or.inl (iha ha))
      | inr hb => exact Or.inr (Or.inr (ihb hb))
  | glob a ih =>
    simp only [MemL, rawSubformulas, List.mem_cons] at hx
    simp only [MemL, rawSubformulas, List.mem_cons]
    cases hx with
    | inl hEq => subst hEq; simp only [rawSubformulas, List.mem_cons] at hy; exact hy
    | inr ha => exact Or.inr (ih ha)
  | hist a ih =>
    simp only [MemL, rawSubformulas, List.mem_cons] at hx
    simp only [MemL, rawSubformulas, List.mem_cons]
    cases hx with
    | inl hEq => subst hEq; simp only [rawSubformulas, List.mem_cons] at hy; exact hy
    | inr ha => exact Or.inr (ih ha)

/-- Subformula closure of `rawSubformulas` under left implication child. -/
theorem rawSubformulas_imp_left {a b c : TenseFormula}
    (h : MemL (.imp a b) (rawSubformulas c)) : MemL a (rawSubformulas c) :=
  rawSubformulas_trans h (by simp [MemL, rawSubformulas, self_mem_rawSubformulas])

/-- Subformula closure of `rawSubformulas` under right implication child. -/
theorem rawSubformulas_imp_right {a b c : TenseFormula}
    (h : MemL (.imp a b) (rawSubformulas c)) : MemL b (rawSubformulas c) :=
  rawSubformulas_trans h (by simp [MemL, rawSubformulas, self_mem_rawSubformulas])

/-- Subformula closure of `rawSubformulas` under `glob` body. -/
theorem rawSubformulas_glob {a c : TenseFormula}
    (h : MemL (.glob a) (rawSubformulas c)) : MemL a (rawSubformulas c) :=
  rawSubformulas_trans h (by simp [MemL, rawSubformulas, self_mem_rawSubformulas])

/-- Subformula closure of `rawSubformulas` under `hist` body. -/
theorem rawSubformulas_hist {a c : TenseFormula}
    (h : MemL (.hist a) (rawSubformulas c)) : MemL a (rawSubformulas c) :=
  rawSubformulas_trans h (by simp [MemL, rawSubformulas, self_mem_rawSubformulas])

end TenseFormula

/-- Insert `x` into `xs` only when `x` is not already present. -/
def insUnique {alpha : Type} [DecidableEq alpha] (x : alpha) (xs : List alpha) : List alpha :=
  if xs.contains x then xs else x :: xs

/-- Membership characterization for `insUnique`. -/
theorem mem_insUnique {alpha : Type} [DecidableEq alpha] {x y : alpha} {xs : List alpha} :
    MemL y (insUnique x xs) <-> y = x \/ MemL y xs := by
  unfold insUnique MemL
  cases (inferInstance : Decidable (xs.contains x = true)) with
  | isTrue h =>
    rw [ite_eq_left h]
    have hx : Membership.mem xs x := List.contains_iff_mem.mp h
    refine Iff.intro (fun hy => Or.inr hy) (fun hy => ?_)
    cases hy with
    | inl heq => subst heq; exact hx
    | inr hy => exact hy
  | isFalse h =>
    rw [ite_eq_right h]
    exact List.mem_cons

/-- Deduplicate a list while preserving membership. -/
def dedupList {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs => insUnique x (dedupList xs)

/-- Membership characterization for `dedupList`. -/
theorem mem_dedupList {alpha : Type} [DecidableEq alpha] {y : alpha} {xs : List alpha} :
    MemL y (dedupList xs) <-> MemL y xs := by
  induction xs with
  | nil => simp [MemL, dedupList]
  | cons x xs ih =>
    simp only [dedupList, mem_insUnique]
    simp only [MemL] at ih
    simp only [MemL, List.mem_cons]
    exact Iff.intro
      (fun h => h.elim Or.inl (fun hm => Or.inr (ih.mp hm)))
      (fun h => h.elim Or.inl (fun hm => Or.inr (ih.mpr hm)))

/-- Duplicate-free predicate on a list. -/
def NoDup {alpha : Type} : List alpha -> Prop
  | [] => True
  | x :: xs => NotMemL x xs /\ NoDup xs

/-- `insUnique` preserves `NoDup`. -/
theorem noDup_insUnique {alpha : Type} [DecidableEq alpha] {x : alpha} {xs : List alpha}
    (h : NoDup xs) : NoDup (insUnique x xs) := by
  unfold insUnique
  cases (inferInstance : Decidable (xs.contains x = true)) with
  | isTrue hc => rw [ite_eq_left hc]; exact h
  | isFalse hc =>
    rw [ite_eq_right hc]
    exact And.intro (fun hm => hc (List.contains_iff_mem.mpr hm)) h

/-- `dedupList` always produces a `NoDup` list. -/
theorem noDup_dedupList {alpha : Type} [DecidableEq alpha] (xs : List alpha) :
    NoDup (dedupList xs) := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact noDup_insUnique ih

/-- Erase the first occurrence of `x` in `xs`. -/
def eraseFirst {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> List alpha
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseFirst x ys

/-- Length of `eraseFirst` when `MemL x xs`. -/
theorem length_eraseFirst {alpha : Type} [DecidableEq alpha] {x : alpha} {xs : List alpha}
    (hx : MemL x xs) : (eraseFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => simp [MemL] at hx
  | cons y ys ih =>
    unfold eraseFirst
    cases (inferInstance : Decidable (x = y)) with
    | isTrue heq => rw [ite_eq_left heq]; simp
    | isFalse hne =>
      rw [ite_eq_right hne]
      cases List.mem_cons.mp hx with
      | inl heq => exact False.elim (hne heq)
      | inr hmem => simp [List.length_cons, ih hmem]

/-- Membership in `eraseFirst` for elements distinct from `x`. -/
theorem mem_eraseFirst_of_ne {alpha : Type} [DecidableEq alpha] {x y : alpha} {xs : List alpha}
    (hne : Not (y = x)) (hy : MemL y xs) : MemL y (eraseFirst x xs) := by
  induction xs with
  | nil => simp [MemL] at hy
  | cons z zs ih =>
    unfold eraseFirst
    cases (inferInstance : Decidable (x = z)) with
    | isTrue heq =>
      rw [ite_eq_left heq]
      cases List.mem_cons.mp hy with
      | inl hxy => exact False.elim (hne (hxy.trans heq.symm))
      | inr hmem => exact hmem
    | isFalse hne2 =>
      rw [ite_eq_right hne2]
      cases List.mem_cons.mp hy with
      | inl hxy => subst hxy; exact List.mem_cons_self ..
      | inr hmem => exact List.mem_cons_of_mem z (ih hmem)

/-- Constructive pigeonhole bound: a duplicate-free list subset cannot exceed the superset length. -/
theorem noDup_length_le_of_subset {alpha : Type} [DecidableEq alpha]
    {xs ys : List alpha} (hnd : NoDup xs) (hsub : forall x, MemL x xs -> MemL x ys) :
    xs.length <= ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hxY : MemL x ys := hsub x (List.mem_cons_self ..)
    have hLen : (eraseFirst x ys).length + 1 = ys.length := length_eraseFirst hxY
    have hTailSub : forall z, MemL z xs -> MemL z (eraseFirst x ys) := by
      intro z hz
      have hne : Not (z = x) := fun heq => hnd.1 (Eq.subst heq hz)
      exact mem_eraseFirst_of_ne hne (hsub z (List.mem_cons_of_mem x hz))
    have hTailLe := ih hnd.2 hTailSub
    rw [hLen.symm, List.length_cons]
    exact Nat.succ_le_succ hTailLe

/-- Boolean subset check for lists. -/
def listSubset {alpha : Type} [DecidableEq alpha] (xs ys : List alpha) : Bool :=
  xs.all fun x => ys.contains x

/-- Specification of `listSubset`. -/
theorem listSubset_iff {alpha : Type} [DecidableEq alpha] {xs ys : List alpha} :
    listSubset xs ys = true <-> forall x, MemL x xs -> MemL x ys := by
  simp [MemL, listSubset, List.all_eq_true]

/-- Boolean set equality check for lists. -/
def listSetEq {alpha : Type} [DecidableEq alpha] (xs ys : List alpha) : Bool :=
  listSubset xs ys && listSubset ys xs

/-- Specification of `listSetEq`. -/
theorem listSetEq_iff {alpha : Type} [DecidableEq alpha] {xs ys : List alpha} :
    listSetEq xs ys = true <-> forall x, (MemL x xs <-> MemL x ys) := by
  simp only [listSetEq, Bool.and_eq_true, listSubset_iff]
  exact Iff.intro (fun h x => Iff.intro (h.1 x) (h.2 x))
    (fun h => And.intro (fun x hx => (h x).mp hx) (fun x hx => (h x).mpr hx))

/-- Duplicate-free list of subformulas of a single tense formula. -/
def subformulas (phi : TenseFormula) : List TenseFormula :=
  dedupList phi.rawSubformulas

/-- Number of distinct subformulas of a tense formula. -/
def subformulaSize (phi : TenseFormula) : Nat :=
  (subformulas phi).length

/-! ## Section 2: Well-Ordered Frames, Initial Segments, and Ordinal Semantics -/

/-- A general well-ordered Kripke frame over carrier `alpha`, given purely by a strict
well-founded linear order (`WellFounded lt`) with zero external dependencies. -/
structure WellOrderFrame (alpha : Type u) where
  -- Strict order relation `a < b`.
  lt : alpha -> alpha -> Prop
  -- Irreflexivity of `lt`.
  lt_irrefl : forall a, Not (lt a a)
  -- Transitivity of `lt`.
  lt_trans : forall a b c, lt a b -> lt b c -> lt a c
  -- Linear trichotomy of `lt`.
  lt_trich : forall a b, lt a b \/ a = b \/ lt b a
  -- Well-foundedness of `lt`.
  wf : WellFounded lt

namespace WellOrderFrame

/-- Non-strict order `a <= b` derived from `F.lt`. -/
def le {alpha : Type u} (F : WellOrderFrame alpha) (a b : alpha) : Prop :=
  F.lt a b \/ a = b

/-- Reflexivity of `F.le`. -/
theorem le_refl {alpha : Type u} (F : WellOrderFrame alpha) (a : alpha) : F.le a a :=
  Or.inr rfl

/-- Transitivity of `F.le`. -/
theorem le_trans {alpha : Type u} (F : WellOrderFrame alpha) {a b c : alpha}
    (hab : F.le a b) (hbc : F.le b c) : F.le a c := by
  cases hab with
  | inl hab =>
    cases hbc with
    | inl hbc => exact Or.inl (F.lt_trans a b c hab hbc)
    | inr heq => subst heq; exact Or.inl hab
  | inr heq => subst heq; exact hbc

/-- Antisymmetry of `F.le`. -/
theorem le_antisymm {alpha : Type u} (F : WellOrderFrame alpha) {a b : alpha}
    (hab : F.le a b) (hba : F.le b a) : a = b := by
  cases hab with
  | inl hab =>
    cases hba with
    | inl hba => exact False.elim (F.lt_irrefl a (F.lt_trans a b a hab hba))
    | inr heq => exact heq.symm
  | inr heq => exact heq

/-- Strict-then-nonstrict transitivity. -/
theorem lt_of_lt_of_le {alpha : Type u} (F : WellOrderFrame alpha) {a b c : alpha}
    (hab : F.lt a b) (hbc : F.le b c) : F.lt a c := by
  cases hbc with
  | inl hbc => exact F.lt_trans a b c hab hbc
  | inr heq => subst heq; exact hab

/-- Nonstrict-then-strict transitivity. -/
theorem lt_of_le_of_lt {alpha : Type u} (F : WellOrderFrame alpha) {a b c : alpha}
    (hab : F.le a b) (hbc : F.lt b c) : F.lt a c := by
  cases hab with
  | inl hab => exact F.lt_trans a b c hab hbc
  | inr heq => subst heq; exact hbc

/-- Negation of `F.lt` from `F.le`. -/
theorem not_lt_of_le {alpha : Type u} (F : WellOrderFrame alpha) {a b : alpha}
    (hab : F.le a b) : Not (F.lt b a) :=
  fun hba => F.lt_irrefl a (F.lt_of_le_of_lt hab hba)

/-- `F.le` from negation of `F.lt`. -/
theorem le_of_not_lt {alpha : Type u} (F : WellOrderFrame alpha) {a b : alpha}
    (h : Not (F.lt b a)) : F.le a b := by
  cases F.lt_trich a b with
  | inl hab => exact Or.inl hab
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inr heq
    | inr hba => exact False.elim (h hba)

/-- Existence of a least witness for any inhabited predicate over a `WellOrderFrame`. -/
theorem wf_min {alpha : Type u} (F : WellOrderFrame alpha) (P : alpha -> Prop)
    (hne : Exists fun x => P x) : Exists fun m => P m /\ forall y, F.lt y m -> Not (P y) := by
  cases hne with
  | intro x hx =>
    induction x using F.wf.induction with
    | h x ih =>
      cases Classical.em (Exists fun y => F.lt y x /\ P y) with
      | inl hex => cases hex with | intro y hy => exact ih y hy.1 hy.2
      | inr hnone =>
        refine Exists.intro x (And.intro hx ?_)
        intro y hyx hyP
        exact hnone (Exists.intro y (And.intro hyx hyP))

end WellOrderFrame

/-- A tense Kripke model `M = (frame, val)` over a well-ordered carrier `alpha`. -/
structure Model (alpha : Type u) where
  -- Underlying well-ordered time flow.
  frame : WellOrderFrame alpha
  -- Propositional variable valuation.
  val : Nat -> alpha -> Prop

/-- Satisfaction relation `M, w |= phi` for tense formulas over `WellOrderFrame`. -/
def eval {alpha : Type u} (M : Model alpha) (w : alpha) : TenseFormula -> Prop
  | .bot => False
  | .var p => M.val p w
  | .imp phi psi => eval M w phi -> eval M w psi
  | .glob phi => forall v, M.frame.lt w v -> eval M v phi
  | .hist phi => forall v, M.frame.lt v w -> eval M v phi

/-- Semantic characterization of negation. -/
theorem eval_neg {alpha : Type u} (M : Model alpha) (w : alpha) (phi : TenseFormula) :
    eval M w phi.neg <-> Not (eval M w phi) := Iff.rfl

/-- Semantic characterization of disjunction. -/
theorem eval_disj {alpha : Type u} (M : Model alpha) (w : alpha) (phi psi : TenseFormula) :
    eval M w (phi.disj psi) <-> (eval M w phi \/ eval M w psi) := by
  dsimp only [TenseFormula.disj, TenseFormula.neg]
  simp only [eval]
  refine Iff.intro ?_ ?_
  . intro h
    cases Classical.em (eval M w phi) with
    | inl hp => exact Or.inl hp
    | inr hnp => exact Or.inr (h hnp)
  . intro h hnp
    cases h with
    | inl hp => exact False.elim (hnp hp)
    | inr hq => exact hq

/-- Semantic characterization of conjunction. -/
theorem eval_conj {alpha : Type u} (M : Model alpha) (w : alpha) (phi psi : TenseFormula) :
    eval M w (phi.conj psi) <-> (eval M w phi /\ eval M w psi) := by
  dsimp only [TenseFormula.conj, TenseFormula.neg]
  simp only [eval]
  refine Iff.intro ?_ ?_
  . intro h
    refine And.intro ?_ ?_
    . cases Classical.em (eval M w phi) with
      | inl hp => exact hp
      | inr hnp => exact False.elim (h (fun hp => False.elim (hnp hp)))
    . cases Classical.em (eval M w psi) with
      | inl hq => exact hq
      | inr hnq => exact False.elim (h (fun _ hp => hnq hp))
  . intro hpq hImp
    exact hImp hpq.1 hpq.2

/-- Semantic characterization of `F phi`. -/
theorem eval_fut {alpha : Type u} (M : Model alpha) (w : alpha) (phi : TenseFormula) :
    eval M w phi.fut <-> Exists fun v => M.frame.lt w v /\ eval M v phi := by
  dsimp only [TenseFormula.fut, TenseFormula.neg]
  simp only [eval]
  refine Iff.intro ?_ ?_
  . intro h
    cases Classical.em (Exists fun v => M.frame.lt w v /\ eval M v phi) with
    | inl hex => exact hex
    | inr hnex => exact False.elim (h (fun v hwv hp => hnex (Exists.intro v (And.intro hwv hp))))
  . intro hex hAll
    cases hex with | intro v hv => exact hAll v hv.1 hv.2

/-- Semantic characterization of `P phi`. -/
theorem eval_past {alpha : Type u} (M : Model alpha) (w : alpha) (phi : TenseFormula) :
    eval M w phi.past <-> Exists fun v => M.frame.lt v w /\ eval M v phi := by
  dsimp only [TenseFormula.past, TenseFormula.neg]
  simp only [eval]
  refine Iff.intro ?_ ?_
  . intro h
    cases Classical.em (Exists fun v => M.frame.lt v w /\ eval M v phi) with
    | inl hex => exact hex
    | inr hnex => exact False.elim (h (fun v hvw hp => hnex (Exists.intro v (And.intro hvw hp))))
  . intro hex hAll
    cases hex with | intro v hv => exact hAll v hv.1 hv.2

/-- A downward-closed initial segment of `F`, representing an ordinal in `alpha + 1`. -/
structure InitSeg {alpha : Type u} (F : WellOrderFrame alpha) where
  -- Membership predicate on elements of `alpha`.
  mem : alpha -> Prop
  -- Downward closure under `F.lt`.
  down : forall {a b : alpha}, F.lt a b -> mem b -> mem a

/-- Extensionality for initial segments. -/
theorem InitSeg.ext {alpha : Type u} {F : WellOrderFrame alpha} {s1 s2 : InitSeg F}
    (h : forall x, s1.mem x <-> s2.mem x) : s1 = s2 := by
  cases s1 with
  | mk m1 _ =>
    cases s2 with
    | mk m2 _ =>
      have hFun : m1 = m2 := funext (fun x => propext (h x))
      subst hFun
      rfl

/-- Open initial segment `{x | x < w}` corresponding to ordinal `w`. -/
def segOf {alpha : Type u} (F : WellOrderFrame alpha) (w : alpha) : InitSeg F where
  mem := fun x => F.lt x w
  down := fun hab hbw => F.lt_trans _ _ _ hab hbw

/-- Closed initial segment `{x | x <= w}` corresponding to successor ordinal `w + 1`. -/
def segSuccOf {alpha : Type u} (F : WellOrderFrame alpha) (w : alpha) : InitSeg F where
  mem := fun x => F.le x w
  down := fun hab hbw => Or.inl (F.lt_of_lt_of_le hab hbw)

/-- Strict inclusion order on `InitSeg F`. -/
def segLt {alpha : Type u} {F : WellOrderFrame alpha} (s1 s2 : InitSeg F) : Prop :=
  Exists fun x : alpha => s2.mem x /\ Not (s1.mem x)

/-- Inclusion order on `InitSeg F`. -/
def segLe {alpha : Type u} {F : WellOrderFrame alpha} (s1 s2 : InitSeg F) : Prop :=
  forall x : alpha, s1.mem x -> s2.mem x

/-- Non-emptiness of an initial segment (`s != 0`). -/
def segNonempty {alpha : Type u} {F : WellOrderFrame alpha} (s : InitSeg F) : Prop :=
  Exists fun x : alpha => s.mem x

/-- Successor initial segment predicate (`s = w + 1` for some `w`). -/
def segIsSucc {alpha : Type u} (F : WellOrderFrame alpha) (s : InitSeg F) : Prop :=
  Exists fun w : alpha => s = segSuccOf F w

/-- Limit initial segment predicate: non-empty with no greatest element. -/
def segIsLimit {alpha : Type u} (F : WellOrderFrame alpha) (s : InitSeg F) : Prop :=
  segNonempty s /\ forall x : alpha, s.mem x -> Exists fun y : alpha => s.mem y /\ F.lt x y

/-- `segLt` implies `segLe`. -/
theorem segLe_of_segLt {alpha : Type u} {F : WellOrderFrame alpha} {s1 s2 : InitSeg F}
    (hlt : segLt s1 s2) : segLe s1 s2 := by
  cases hlt with
  | intro y hy =>
    intro x hx1
    cases F.lt_trich x y with
    | inl hxy => exact s2.down hxy hy.1
    | inr hrest =>
      cases hrest with
      | inl heq => subst heq; exact False.elim (hy.2 hx1)
      | inr hyx => exact False.elim (hy.2 (s1.down hyx hx1))

/-- Irreflexivity of `segLt`. -/
theorem segLt_irrefl {alpha : Type u} {F : WellOrderFrame alpha} (s : InitSeg F) :
    Not (segLt s s) := fun h => by cases h with | intro _ hx => exact hx.2 hx.1

/-- Transitivity of `segLt`. -/
theorem segLt_trans {alpha : Type u} {F : WellOrderFrame alpha} {s1 s2 s3 : InitSeg F}
    (h12 : segLt s1 s2) (h23 : segLt s2 s3) : segLt s1 s3 := by
  cases h23 with
  | intro x hx =>
    exact Exists.intro x (And.intro hx.1 (fun hx1 => hx.2 (segLe_of_segLt h12 x hx1)))

/-- Trichotomy of `segLt` via `Classical.em`. -/
theorem segLt_trich {alpha : Type u} {F : WellOrderFrame alpha} (s1 s2 : InitSeg F) :
    segLt s1 s2 \/ s1 = s2 \/ segLt s2 s1 := by
  cases Classical.em (Exists fun x => s2.mem x /\ Not (s1.mem x)) with
  | inl h12 => exact Or.inl h12
  | inr hn12 =>
    cases Classical.em (Exists fun x => s1.mem x /\ Not (s2.mem x)) with
    | inl h21 => exact Or.inr (Or.inr h21)
    | inr hn21 =>
      refine Or.inr (Or.inl (InitSeg.ext (fun x => Iff.intro ?_ ?_)))
      . intro hx1
        cases Classical.em (s2.mem x) with
        | inl hx2 => exact hx2
        | inr hnx2 => exact False.elim (hn21 (Exists.intro x (And.intro hx1 hnx2)))
      . intro hx2
        cases Classical.em (s1.mem x) with
        | inl hx1 => exact hx1
        | inr hnx1 => exact False.elim (hn12 (Exists.intro x (And.intro hx2 hnx1)))

/-- Every `segLe` is either `segLt` or equality. -/
theorem segLt_or_eq_of_segLe {alpha : Type u} {F : WellOrderFrame alpha} {s1 s2 : InitSeg F}
    (hle : segLe s1 s2) : segLt s1 s2 \/ s1 = s2 := by
  cases segLt_trich s1 s2 with
  | inl hlt => exact Or.inl hlt
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inr heq
    | inr hgt => cases hgt with | intro x hx => exact False.elim (hx.2 (hle x hx.1))

/-- Every non-empty initial segment is either a successor or a limit ordinal. -/
theorem seg_cases {alpha : Type u} (F : WellOrderFrame alpha) (s : InitSeg F)
    (hne : segNonempty s) : segIsSucc F s \/ segIsLimit F s := by
  cases Classical.em (Exists fun w : alpha => s.mem w /\ forall x : alpha, s.mem x -> F.le x w) with
  | inl hex =>
    cases hex with
    | intro w hw =>
      refine Or.inl (Exists.intro w (InitSeg.ext (fun x => Iff.intro (hw.2 x) ?_)))
      intro hx
      cases hx with
      | inl hxw => exact s.down hxw hw.1
      | inr heq => subst heq; exact hw.1
  | inr hno =>
    refine Or.inr (And.intro hne (fun x hx => ?_))
    cases Classical.em (Exists fun y : alpha => s.mem y /\ F.lt x y) with
    | inl hy => exact hy
    | inr hny =>
      exact False.elim (hno (Exists.intro x (And.intro hx
        (fun y hy => F.le_of_not_lt (fun hxy => hny (Exists.intro y (And.intro hy hxy)))))))

/-- Successor segment cannot be a limit segment. -/
theorem not_segIsLimit_of_segIsSucc {alpha : Type u} {F : WellOrderFrame alpha} {s : InitSeg F}
    (hs : segIsSucc F s) : Not (segIsLimit F s) := by
  intro hlim
  cases hs with
  | intro w hw =>
    subst hw
    cases hlim.2 w (F.le_refl w) with
    | intro _ hy => exact F.not_lt_of_le hy.1 hy.2

/-- Strict order between `segSuccOf` segments matches `F.lt`. -/
theorem segLt_segSuccOf_iff {alpha : Type u} (F : WellOrderFrame alpha) (a b : alpha) :
    segLt (segSuccOf F a) (segSuccOf F b) <-> F.lt a b := by
  refine Iff.intro ?_ (fun hab => Exists.intro b (And.intro (F.le_refl b)
    (fun hba => F.lt_irrefl a (F.lt_of_lt_of_le hab hba))))
  intro h
  cases h with
  | intro x hx =>
    have hax : F.lt a x := by
      cases F.lt_trich a x with
      | inl hax => exact hax
      | inr hrest =>
        cases hrest with
        | inl heq => subst heq; exact False.elim (hx.2 (F.le_refl a))
        | inr hxa => exact False.elim (hx.2 (Or.inl hxa))
    exact F.lt_of_lt_of_le hax hx.1

/-- Downward-closed supremum of a predicate `Q : alpha -> Prop`. -/
def supSeg {alpha : Type u} (F : WellOrderFrame alpha) (Q : alpha -> Prop) : InitSeg F where
  mem := fun x => Exists fun y => F.le x y /\ Q y
  down := fun hab h =>
    Exists.intro h.choose (And.intro (Or.inl (F.lt_of_lt_of_le hab h.choose_spec.1)) h.choose_spec.2)

/-- If `supSeg F Q` equals `segSuccOf F theta`, then `Q theta` holds. -/
theorem supSeg_succ_witness {alpha : Type u} {F : WellOrderFrame alpha} {Q : alpha -> Prop}
    {theta : alpha} (heq : supSeg F Q = segSuccOf F theta) : Q theta := by
  have hmem : (supSeg F Q).mem theta := by rw [heq]; exact F.le_refl theta
  cases hmem with
  | intro y hy =>
    have hyMem : (segSuccOf F theta).mem y := by
      rw [heq.symm]; exact Exists.intro y (And.intro (F.le_refl y) hy.2)
    have heqY : y = theta := F.le_antisymm hyMem hy.1
    subst heqY; exact hy.2

/-- If `supSeg F Q` is a limit segment, every member is strictly bounded by a `Q`-witness. -/
theorem supSeg_limit_witness {alpha : Type u} {F : WellOrderFrame alpha} {Q : alpha -> Prop}
    (hlim : segIsLimit F (supSeg F Q)) {x : alpha} (hx : (supSeg F Q).mem x) :
    Exists fun y : alpha => F.lt x y /\ (supSeg F Q).mem y /\ Q y := by
  cases hlim.2 x hx with
  | intro z hz =>
    cases hz.1 with
    | intro y hy =>
      exact Exists.intro y (And.intro (F.lt_of_lt_of_le hz.2 hy.1)
        (And.intro (Exists.intro y (And.intro (F.le_refl y) hy.2)) hy.2))

/-! ## Section 3: Concrete Periodic Ordinals below `omega^2` (`Ord2`) -/

/-- Ordinal `< omega^2` represented concretely as `(k, m) : Prod Nat Nat` (`omega * k + m`). -/
abbrev Ord2 : Type := Prod Nat Nat

/-- Strict lexicographic order on `Ord2`. -/
def ord2Lt (a b : Ord2) : Prop :=
  a.1 < b.1 \/ (a.1 = b.1 /\ a.2 < b.2)

/-- Non-strict lexicographic order on `Ord2`. -/
def ord2Le (a b : Ord2) : Prop :=
  ord2Lt a b \/ a = b

/-- Decidable `ord2Lt` check. -/
def ord2LtBool (a b : Ord2) : Bool :=
  (a.1 < b.1) || (a.1 == b.1 && a.2 < b.2)

/-- Equivalence between `ord2LtBool` and `ord2Lt`. -/
theorem ord2LtBool_iff {a b : Ord2} : ord2LtBool a b = true <-> ord2Lt a b := by
  simp [ord2LtBool, ord2Lt, Bool.or_eq_true, Bool.and_eq_true]

/-- Decidable instance for `ord2Lt`. -/
instance instDecidableOrd2Lt (a b : Ord2) : Decidable (ord2Lt a b) :=
  if h : ord2LtBool a b then isTrue (ord2LtBool_iff.mp h)
  else isFalse (fun hlt => h (ord2LtBool_iff.mpr hlt))

/-- Non-commutative ordinal addition on `Ord2`: finite terms on the left of `omega` absorb. -/
def ord2Add (a b : Ord2) : Ord2 :=
  if b.1 = 0 then (a.1, a.2 + b.2) else (a.1 + b.1, b.2)

/-- Irreflexivity of `ord2Lt`. -/
theorem ord2Lt_irrefl (a : Ord2) : Not (ord2Lt a a) := by
  intro h
  cases h with
  | inl h1 => exact Nat.lt_irrefl _ h1
  | inr h2 => exact Nat.lt_irrefl _ h2.2

/-- Transitivity of `ord2Lt`. -/
theorem ord2Lt_trans {a b c : Ord2} (hab : ord2Lt a b) (hbc : ord2Lt b c) : ord2Lt a c := by
  unfold ord2Lt at *
  cases hab with
  | inl h1 =>
    cases hbc with
    | inl h3 => exact Or.inl (Nat.lt_trans h1 h3)
    | inr h4 => rw [h4.1.symm]; exact Or.inl h1
  | inr h2 =>
    cases hbc with
    | inl h3 => rw [h2.1]; exact Or.inl h3
    | inr h4 => rw [h2.1]; exact Or.inr (And.intro h4.1 (Nat.lt_trans h2.2 h4.2))

/-- Trichotomy of `ord2Lt`. -/
theorem ord2Lt_trich (a b : Ord2) : ord2Lt a b \/ a = b \/ ord2Lt b a := by
  cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
  cases Nat.lt_trichotomy a1 b1 with
  | inl h1 => exact Or.inl (Or.inl h1)
  | inr hrest =>
    cases hrest with
    | inl heq1 =>
      subst heq1
      cases Nat.lt_trichotomy a2 b2 with
      | inl h2 => exact Or.inl (Or.inr (And.intro rfl h2))
      | inr hrest2 =>
        cases hrest2 with
        | inl heq2 => subst heq2; exact Or.inr (Or.inl rfl)
        | inr h2 => exact Or.inr (Or.inr (Or.inr (And.intro rfl h2)))
    | inr h1 => exact Or.inr (Or.inr (Or.inl h1))

/-- Reflexivity of `ord2Le`. -/
theorem ord2Le_refl (a : Ord2) : ord2Le a a := Or.inr rfl

/-- Transitivity of `ord2Le`. -/
theorem ord2Le_trans {a b c : Ord2} (hab : ord2Le a b) (hbc : ord2Le b c) : ord2Le a c := by
  cases hab with
  | inl hab => cases hbc with
    | inl hbc => exact Or.inl (ord2Lt_trans hab hbc)
    | inr heq => subst heq; exact Or.inl hab
  | inr heq => subst heq; exact hbc

/-- `ord2Le` implies left coordinate `<=`. -/
theorem ord2Le_fst {a b : Ord2} (h : ord2Le a b) : a.1 <= b.1 := by
  cases h with
  | inl hlt => cases hlt with | inl h1 => exact Nat.le_of_lt h1 | inr h2 => rw [h2.1]; exact Nat.le_refl _
  | inr heq => subst heq; exact Nat.le_refl _

/-- Right monotonicity of `ord2Add` in the right operand. -/
theorem ord2Le_add_right_mono {a b c : Ord2} (hbc : ord2Le b c) :
    ord2Le (ord2Add a b) (ord2Add a c) := by
  unfold ord2Add
  cases (inferInstance : Decidable (b.1 = 0)) with
  | isTrue hb =>
    rw [ite_eq_left hb]
    cases (inferInstance : Decidable (c.1 = 0)) with
    | isTrue hc =>
      rw [ite_eq_left hc]
      cases hbc with
      | inl hlt => cases hlt with
        | inl h1 => rw [hb, hc] at h1; exact False.elim (Nat.lt_irrefl 0 h1)
        | inr h2 => exact Or.inl (Or.inr (And.intro rfl (Nat.add_lt_add_left h2.2 a.2)))
      | inr heq => subst heq; exact Or.inr rfl
    | isFalse hc => rw [ite_eq_right hc]; exact Or.inl (Or.inl (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hc)))
  | isFalse hb =>
    rw [ite_eq_right hb]
    cases (inferInstance : Decidable (c.1 = 0)) with
    | isTrue hc => cases hbc with
      | inl hlt => cases hlt with
        | inl h1 => rw [hc] at h1; exact False.elim (Nat.not_lt_zero _ h1)
        | inr h2 => exact False.elim (hb (h2.1.trans hc))
      | inr heq => subst heq; exact False.elim (hb hc)
    | isFalse hc =>
      rw [ite_eq_right hc]
      cases hbc with
      | inl hlt => cases hlt with
        | inl h1 => exact Or.inl (Or.inl (Nat.add_lt_add_left h1 a.1))
        | inr h2 => exact Or.inl (Or.inr (And.intro (congrArg (a.1 + .) h2.1) h2.2))
      | inr heq => subst heq; exact Or.inr rfl

/-- Left monotonicity of `ord2Add` in the left operand. -/
theorem ord2Le_add_left_mono {a b c : Ord2} (hab : ord2Le a b) :
    ord2Le (ord2Add a c) (ord2Add b c) := by
  unfold ord2Add
  cases (inferInstance : Decidable (c.1 = 0)) with
  | isTrue hc =>
    rw [ite_eq_left hc, ite_eq_left hc]
    cases hab with
    | inl hlt => cases hlt with
      | inl h1 => exact Or.inl (Or.inl h1)
      | inr h2 => exact Or.inl (Or.inr (And.intro h2.1 (Nat.add_lt_add_right h2.2 c.2)))
    | inr heq => subst heq; exact Or.inr rfl
  | isFalse hc =>
    rw [ite_eq_right hc, ite_eq_right hc]
    cases hab with
    | inl hlt => cases hlt with
      | inl h1 => exact Or.inl (Or.inl (Nat.add_lt_add_right h1 c.1))
      | inr h2 => cases a with | mk _ _ => cases b with | mk _ _ => dsimp only at h2; rw [h2.1]; exact Or.inr rfl
    | inr heq => subst heq; exact Or.inr rfl

/-- Associativity of `ord2Add`. -/
theorem ord2Add_assoc (a b c : Ord2) : ord2Add (ord2Add a b) c = ord2Add a (ord2Add b c) := by
  unfold ord2Add
  cases (inferInstance : Decidable (b.1 = 0)) with
  | isTrue hb =>
    cases (inferInstance : Decidable (c.1 = 0)) with
    | isTrue hc => simp [hb, hc, Nat.add_assoc]
    | isFalse hc => simp [hb, hc]
  | isFalse hb =>
    cases (inferInstance : Decidable (c.1 = 0)) with
    | isTrue hc => simp [hb, hc]
    | isFalse hc =>
      have hbc : Not (b.1 + c.1 = 0) := fun h => hb (Nat.eq_zero_of_add_eq_zero_right h)
      rw [ite_eq_right hb, ite_eq_right hc, ite_eq_right hc, ite_eq_right hbc]
      simp [Nat.add_assoc]

/-- Concrete ordinal `< bound`, i.e., pairs `x : Ord2` with `ord2Lt x bound`. -/
abbrev Ord2Below (bound : Ord2) : Type :=
  { x : Ord2 // ord2Lt x bound }

/-- Accessibility helper for `ord2Lt`. -/
private theorem ord2Lt_acc : forall k m : Nat, Acc ord2Lt (k, m) := by
  intro k
  induction k using Nat.lt_wfRel.wf.induction with
  | h k ihk =>
    intro m
    induction m using Nat.lt_wfRel.wf.induction with
    | h m ihm =>
      refine Acc.intro (k, m) ?_
      intro x hlt
      cases x with
      | mk k' m' =>
        cases hlt with
        | inl hk => exact ihk k' hk m'
        | inr h2 =>
          have hk : k' = k := h2.1
          subst hk
          exact ihm m' h2.2

/-- Well-foundedness of `ord2Lt` on `Ord2`. -/
theorem ord2Lt_wf : WellFounded ord2Lt :=
  WellFounded.intro (fun x => ord2Lt_acc x.1 x.2)

/-- Well-foundedness of `ord2Lt` restricted to `Ord2Below bound`. -/
theorem ord2Below_wf (bound : Ord2) :
    WellFounded (fun a b : Ord2Below bound => ord2Lt a.1 b.1) :=
  InvImage.wf Subtype.val ord2Lt_wf

/-- Canonical `WellOrderFrame` for any concrete ordinal `bound < omega^2`. -/
def Ord2Frame (bound : Ord2) : WellOrderFrame (Ord2Below bound) where
  lt := fun a b => ord2Lt a.1 b.1
  lt_irrefl := fun a => ord2Lt_irrefl a.1
  lt_trans := fun _ _ _ => ord2Lt_trans
  lt_trich := fun a b => by
    cases ord2Lt_trich a.1 b.1 with
    | inl h => exact Or.inl h
    | inr hrest =>
      cases hrest with
      | inl h => exact Or.inr (Or.inl (Subtype.ext h))
      | inr h => exact Or.inr (Or.inr h)
  wf := ord2Below_wf bound

/-- Embedding predicate certifying that a `WellOrderFrame` has order type at most `bound : Ord2`. -/
def FrameLeOrd2 {alpha : Type u} (F : WellOrderFrame alpha) (bound : Ord2) : Prop :=
  Exists fun f : alpha -> Ord2 =>
    (forall a, ord2Lt (f a) bound) /\ (forall a b, F.lt a b -> ord2Lt (f a) (f b))

/-- Order-isomorphism predicate certifying that a `WellOrderFrame` has order type exactly `bound`. -/
def FrameIsoOrd2 {alpha : Type u} (F : WellOrderFrame alpha) (bound : Ord2) : Prop :=
  Exists fun toOrd : alpha -> Ord2Below bound =>
    Exists fun fromOrd : Ord2Below bound -> alpha =>
      (forall a, fromOrd (toOrd a) = a) /\
      (forall b, toOrd (fromOrd b) = b) /\
      (forall a b, F.lt a b <-> ord2Lt (toOrd a).1 (toOrd b).1)

/-- `Ord2Frame bound` trivially satisfies `FrameLeOrd2`. -/
theorem ord2Frame_le_self (bound : Ord2) : FrameLeOrd2 (Ord2Frame bound) bound :=
  Exists.intro Subtype.val (And.intro (fun a => a.2) (fun _ _ h => h))

/-- `Ord2Frame bound` trivially satisfies `FrameIsoOrd2`. -/
theorem ord2Frame_iso_self (bound : Ord2) : FrameIsoOrd2 (Ord2Frame bound) bound :=
  Exists.intro id (Exists.intro id (And.intro (fun _ => rfl) (And.intro (fun _ => rfl) (fun _ _ => Iff.rfl))))

/-! ## Section 4: Annotated Hypersequents with Clusters and `RelPos` -/

/-- An annotated sequent `lhs |- rhs (ann)` where `MemL phi ann` encodes annotation `(G phi)`. -/
structure Sequent : Type where
  -- Antecedent formulas `Gamma`.
  lhs : List TenseFormula
  -- Succedent formulas `Delta`.
  rhs : List TenseFormula
  -- Modal annotation bodies `phi` representing `(G phi)`.
  ann : List TenseFormula
  deriving DecidableEq, Repr

/-- A non-empty hypersequent cell: either a singleton sequent or a non-empty cluster `head || tail`. -/
inductive Cell : Type where
  | seq (s : Sequent) : Cell
  | cluster (head : Sequent) (tail : List Sequent) : Cell
  deriving DecidableEq, Repr

/-- A hypersequent is a list of cells separated by `;`. -/
abbrev Hypersequent : Type := List Cell

/-- List of sequents inside a single cell. -/
def Cell.seqs : Cell -> List Sequent
  | .seq s => [s]
  | .cluster h t => h :: t

/-- Whether a cell is a syntactic cluster `{Cl}`. -/
def Cell.isCluster : Cell -> Bool
  | .seq _ => false
  | .cluster _ _ => true

/-- Auxiliary flattening helper tracking cell indices. -/
def flatEntriesAux (cIdx : Nat) : List Cell -> List (Prod Nat (Prod Bool Sequent))
  | [] => []
  | c :: cs =>
    (c.seqs.map fun s => (cIdx, c.isCluster, s)) ++ flatEntriesAux (cIdx + 1) cs

/-- Flat list of `(cellIdx, isCluster, sequent)` entries for all positions in `H`. -/
def flatEntries (H : Hypersequent) : List (Prod Nat (Prod Bool Sequent)) :=
  flatEntriesAux 0 H

/-- Number of sequent positions `len(H) = |dom(H)|`. -/
def len (H : Hypersequent) : Nat := (flatEntries H).length

/-- Position entry lookup at `i`. -/
def entryAt (H : Hypersequent) (i : Nat) : Option (Prod Nat (Prod Bool Sequent)) :=
  (flatEntries H)[i]?

/-- Sequent at position `i`. -/
def seqAt (H : Hypersequent) (i : Nat) : Option Sequent :=
  (entryAt H i).map (fun e => e.2.2)

/-- Whether position `i` lies inside a syntactic cluster cell. -/
def isClusterAt (H : Hypersequent) (i : Nat) : Bool :=
  ((entryAt H i).map (fun e => e.2.1)).getD false

/-- Decidable `RelPos` check: `i <= j` in Definition 3.4, strictly non-reflexive on
non-cluster singleton cells (`ci < cj` or `ci = cj /\ isCluster`). -/
def relPosBool (H : Hypersequent) (i j : Nat) : Bool :=
  match entryAt H i, entryAt H j with
  | some ei, some ej => (ei.1 < ej.1) || (ei.1 == ej.1 && ei.2.1)
  | _, _ => false

/-- Decidable strict order `i < j` (`j` lies in a cell strictly to the right of `i`). -/
def strictRelPosBool (H : Hypersequent) (i j : Nat) : Bool :=
  match entryAt H i, entryAt H j with
  | some ei, some ej => ei.1 < ej.1
  | _, _ => false

/-- Decidable cluster equivalence `i ~ j` (`i` and `j` lie in the same cluster cell). -/
def sameClusterPosBool (H : Hypersequent) (i j : Nat) : Bool :=
  match entryAt H i, entryAt H j with
  | some ei, some ej => (ei.1 == ej.1) && ei.2.1
  | _, _ => false

/-- Propositional relation `i <= j` of Definition 3.4 (`RelPos H i j`), non-reflexive on non-clusters. -/
def RelPos (H : Hypersequent) (i j : Nat) : Prop := relPosBool H i j = true

/-- Strict right-of relation `i < j` (`StrictRelPos H i j`). -/
def StrictRelPos (H : Hypersequent) (i j : Nat) : Prop := strictRelPosBool H i j = true

/-- Same-cluster equivalence `i ~ j` (`SameClusterPos H i j`). -/
def SameClusterPos (H : Hypersequent) (i j : Nat) : Prop := sameClusterPosBool H i j = true

/-- Cell-head bound helper for `flatEntriesAux`. -/
private theorem flatEntriesAux_tail_gt {c0 : Nat} {cs : List Cell} {idx : Nat}
    {e : Prod Nat (Prod Bool Sequent)}
    (hget : (flatEntriesAux (c0 + 1) cs)[idx]? = some e) : c0 < e.1 := by
  induction cs generalizing c0 idx with
  | nil => simp [flatEntriesAux] at hget
  | cons d ds ihd =>
    simp only [flatEntriesAux] at hget
    rw [List.getElem?_append] at hget
    cases (inferInstance : Decidable (idx < (d.seqs.map (fun s => (c0 + 1, d.isCluster, s))).length)) with
    | isTrue hlt =>
      rw [ite_eq_left hlt] at hget
      have hmem := List.mem_of_getElem? hget
      simp only [List.mem_map] at hmem
      cases hmem with | intro _ hs => rw [hs.2.symm]; exact Nat.lt_succ_self c0
    | isFalse hge =>
      rw [ite_eq_right hge] at hget
      exact Nat.lt_trans (Nat.lt_succ_self c0) (ihd (c0 := c0 + 1) hget)

/-- Same cell implies same `isCluster` flag in `flatEntriesAux`. -/
theorem flatEntriesAux_same_cell_cluster {c0 : Nat} {H : Hypersequent}
    {i j : Nat} {ei ej : Prod Nat (Prod Bool Sequent)}
    (hi : (flatEntriesAux c0 H)[i]? = some ei)
    (hj : (flatEntriesAux c0 H)[j]? = some ej)
    (hsame : ei.1 = ej.1) : ei.2.1 = ej.2.1 := by
  induction H generalizing c0 i j with
  | nil => simp [flatEntriesAux] at hi
  | cons c cs ih =>
    simp only [flatEntriesAux] at hi hj
    rw [List.getElem?_append] at hi hj
    let pref := c.seqs.map (fun s => (c0, c.isCluster, s))
    have hpref : forall (idx : Nat) (e : Prod Nat (Prod Bool Sequent)),
        pref[idx]? = some e -> e.1 = c0 /\ e.2.1 = c.isCluster := by
      intro idx e hget
      have hmem := List.mem_of_getElem? hget
      simp only [pref, List.mem_map] at hmem
      cases hmem with | intro _ hs => rw [hs.2.symm]; exact And.intro rfl rfl
    cases (inferInstance : Decidable (i < pref.length)) with
    | isTrue hiLen =>
      rw [ite_eq_left hiLen] at hi
      have eiP := hpref i ei hi
      cases (inferInstance : Decidable (j < pref.length)) with
      | isTrue hjLen => rw [ite_eq_left hjLen] at hj; exact eiP.2.trans (hpref j ej hj).2.symm
      | isFalse hjLen =>
        rw [ite_eq_right hjLen] at hj
        have hlt := flatEntriesAux_tail_gt hj
        rw [eiP.1.symm, hsame] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
    | isFalse hiLen =>
      rw [ite_eq_right hiLen] at hi
      have hlti := flatEntriesAux_tail_gt hi
      cases (inferInstance : Decidable (j < pref.length)) with
      | isTrue hjLen =>
        rw [ite_eq_left hjLen] at hj
        rw [(hpref j ej hj).1.symm, hsame.symm] at hlti; exact False.elim (Nat.lt_irrefl _ hlti)
      | isFalse hjLen => rw [ite_eq_right hjLen] at hj; exact ih hi hj

/-- Non-reflexivity of `RelPos` on non-cluster singleton cells. -/
theorem relPos_nonrefl_of_not_cluster {H : Hypersequent} {i : Nat}
    (hnc : isClusterAt H i = false) : Not (RelPos H i i) := by
  unfold RelPos relPosBool isClusterAt at *
  cases h : entryAt H i with
  | none => simp
  | some ei =>
    simp only [h, Option.map_some, Option.getD_some] at hnc
    simp [hnc, Nat.lt_irrefl]

/-- Reflexivity of `RelPos` on cluster cells. -/
theorem relPos_refl_of_cluster {H : Hypersequent} {i : Nat}
    (hcl : isClusterAt H i = true) : RelPos H i i := by
  unfold RelPos relPosBool isClusterAt at *
  cases h : entryAt H i with
  | none => simp [h] at hcl
  | some ei =>
    simp only [h, Option.map_some, Option.getD_some] at hcl
    simp [hcl]

/-- Transitivity of `RelPos`. -/
theorem relPos_trans {H : Hypersequent} {i j k : Nat}
    (hij : RelPos H i j) (hjk : RelPos H j k) : RelPos H i k := by
  unfold RelPos relPosBool at *
  cases hi : entryAt H i with
  | none => simp [hi] at hij
  | some ei =>
    cases hj : entryAt H j with
    | none => simp [hi, hj] at hij
    | some ej =>
      cases hk : entryAt H k with
      | none => simp [hj, hk] at hjk
      | some ek =>
        simp only [hi, hj] at hij
        simp only [hj, hk] at hjk
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hij hjk
        show (ei.1 < ek.1 || (ei.1 == ek.1 && ei.2.1)) = true
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        cases hij with
        | inl hij_lt =>
          cases hjk with
          | inl hjk_lt => exact Or.inl (Nat.lt_trans hij_lt hjk_lt)
          | inr hjk_eq => rw [hjk_eq.1.symm]; exact Or.inl hij_lt
        | inr hij_eq =>
          cases hjk with
          | inl hjk_lt => rw [hij_eq.1]; exact Or.inl hjk_lt
          | inr hjk_eq => exact Or.inr (And.intro (hij_eq.1.trans hjk_eq.1) hij_eq.2)

/-- `StrictRelPos` holds iff `RelPos H i j /\ Not (RelPos H j i)`. -/
theorem strictRelPos_iff_relPos_not_symm {H : Hypersequent} {i j : Nat} :
    StrictRelPos H i j <-> RelPos H i j /\ Not (RelPos H j i) := by
  unfold StrictRelPos strictRelPosBool RelPos relPosBool
  cases hi : entryAt H i with
  | none => simp
  | some ei =>
    cases hj : entryAt H j with
    | none => simp
    | some ej =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine Iff.intro ?_ ?_
      . intro hlt
        refine And.intro (Or.inl hlt) ?_
        intro hsym
        cases hsym with
        | inl hgt => exact Nat.lt_irrefl _ (Nat.lt_trans hlt hgt)
        | inr heq => rw [heq.1] at hlt; exact Nat.lt_irrefl _ hlt
      . intro hp
        cases hp.1 with
        | inl hlt => exact hlt
        | inr heq =>
          have hjc := flatEntriesAux_same_cell_cluster hi hj heq.1
          rw [hjc] at heq
          exact False.elim (hp.2 (Or.inr (And.intro heq.1.symm heq.2)))

/-- `SameClusterPos` holds iff `RelPos H i j /\ RelPos H j i`. -/
theorem sameClusterPos_iff_relPos_symm {H : Hypersequent} {i j : Nat} :
    SameClusterPos H i j <-> RelPos H i j /\ RelPos H j i := by
  unfold SameClusterPos sameClusterPosBool RelPos relPosBool
  cases hi : entryAt H i with
  | none => simp
  | some ei =>
    cases hj : entryAt H j with
    | none => simp
    | some ej =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine Iff.intro ?_ ?_
      . intro heqc
        have hjc := flatEntriesAux_same_cell_cluster hi hj heqc.1
        have hjc' : ej.2.1 = true := hjc.symm.trans heqc.2
        exact And.intro (Or.inr (And.intro heqc.1 heqc.2)) (Or.inr (And.intro heqc.1.symm hjc'))
      . intro hp
        cases hp.1 with
        | inl hlt =>
          cases hp.2 with
          | inl hgt => exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hlt hgt))
          | inr heq => rw [heq.1] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
        | inr heq => exact heq

/-- Boolean check whether `G phi` annotates some sequent in `H`. -/
def hasAnnotationBool (H : Hypersequent) (phi : TenseFormula) : Bool :=
  H.any fun c => c.seqs.any fun s => s.ann.contains phi

/-- Propositional predicate whether `G phi` annotates some sequent in `H`. -/
def hasAnnotation (H : Hypersequent) (phi : TenseFormula) : Prop :=
  Exists fun i => Exists fun s => seqAt H i = some s /\ MemL phi s.ann

/-- `flatEntriesAux` member originates from some cell of `H`. -/
theorem mem_seqs_of_flatEntriesAux {c0 : Nat} {H : Hypersequent} {i : Nat}
    {e : Prod Nat (Prod Bool Sequent)} (h : (flatEntriesAux c0 H)[i]? = some e) :
    Exists fun c => MemL c H /\ MemL e.2.2 c.seqs /\ e.2.1 = c.isCluster := by
  induction H generalizing c0 i with
  | nil => simp [flatEntriesAux] at h
  | cons c cs ih =>
    simp only [flatEntriesAux] at h
    rw [List.getElem?_append] at h
    cases (inferInstance : Decidable (i < (c.seqs.map (fun s => (c0, c.isCluster, s))).length)) with
    | isTrue hlt =>
      rw [ite_eq_left hlt] at h
      have hmem := List.mem_of_getElem? h
      simp only [List.mem_map] at hmem
      cases hmem with
      | intro s hs => rw [hs.2.symm]; exact Exists.intro c (And.intro (List.mem_cons_self ..) (And.intro hs.1 rfl))
    | isFalse hge =>
      rw [ite_eq_right hge] at h
      cases ih h with | intro c' hc' => exact Exists.intro c' (And.intro (List.mem_cons_of_mem c hc'.1) hc'.2)

/-- Every sequent in a cell of `H` appears at some index of `flatEntriesAux`. -/
theorem exists_pos_of_mem_cell_aux {c0 : Nat} {H : Hypersequent} {c : Cell} {s : Sequent}
    (hc : MemL c H) (hs : MemL s c.seqs) :
    Exists fun i : Nat => Exists fun cIdx : Nat =>
      (flatEntriesAux c0 H)[i]? = some (cIdx, c.isCluster, s) := by
  induction H generalizing c0 with
  | nil => simp [MemL] at hc
  | cons d ds ih =>
    cases List.mem_cons.mp hc with
    | inl heq =>
      subst heq
      have hmem : MemL (c0, c.isCluster, s) (c.seqs.map (fun q => (c0, c.isCluster, q))) :=
        List.mem_map.mpr (Exists.intro s (And.intro hs rfl))
      cases mem_iff_getElem?_some.mp hmem with | intro i hi =>
      have hlt : i < (c.seqs.map (fun q => (c0, c.isCluster, q))).length := by
        cases List.getElem?_eq_some_iff.mp hi with | intro h _ => exact h
      refine Exists.intro i (Exists.intro c0 ?_)
      simp only [flatEntriesAux]; rw [List.getElem?_append_left hlt]; exact hi
    | inr hds =>
      cases ih (c0 := c0 + 1) hds with | intro i hi => cases hi with | intro cIdx hget =>
      let pref := d.seqs.map (fun q => (c0, d.isCluster, q))
      refine Exists.intro (pref.length + i) (Exists.intro cIdx ?_)
      simp only [flatEntriesAux]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hget

/-- Exact equivalence between `hasAnnotationBool` and `hasAnnotation`. -/
theorem hasAnnotationBool_iff {H : Hypersequent} {phi : TenseFormula} :
    hasAnnotationBool H phi = true <-> hasAnnotation H phi := by
  unfold hasAnnotationBool hasAnnotation MemL
  simp only [List.any_eq_true, List.contains_iff_mem]
  refine Iff.intro ?_ ?_
  . intro h
    cases h with | intro c hc => cases hc.2 with | intro s hs =>
    cases exists_pos_of_mem_cell_aux (c0 := 0) hc.1 hs.1 with | intro i hi =>
    cases hi with | intro _ hget =>
    exact Exists.intro i (Exists.intro s (And.intro (by simp [seqAt, entryAt, flatEntries, hget]) hs.2))
  . intro h
    cases h with | intro _ hi => cases hi with | intro s hs =>
    have hseq := hs.1
    simp only [seqAt, entryAt, flatEntries, Option.map_eq_some_iff] at hseq
    cases hseq with | intro e he =>
    cases mem_seqs_of_flatEntriesAux he.1 with | intro c hc =>
    rw [he.2.symm] at hs
    exact Exists.intro c (And.intro hc.1 (Exists.intro e.2.2 (And.intro hc.2.1 hs.2)))

/-- Sequent well-formedness (Definition 3.2): every annotation `phi` occurs on the RHS `rhs`. -/
def Sequent.WellFormed (s : Sequent) : Prop :=
  forall phi, MemL phi s.ann -> MemL phi s.rhs

/-- Hypersequent well-formedness (Definitions 3.1 and 3.2): non-empty list of cells,
`ann <= rhs`, and unique annotation occurrences across positions. -/
structure WellFormed (H : Hypersequent) : Prop where
  -- Hypersequent is non-empty (`len H >= 1`).
  nonempty : Not (H = [])
  -- Every sequent has annotations present in its RHS.
  ann_in_rhs : forall i s, seqAt H i = some s -> s.WellFormed
  -- Each annotation `(G phi)` appears at most once across all positions.
  unique_pos : forall i j s1 s2 phi,
    seqAt H i = some s1 -> seqAt H j = some s2 -> MemL phi s1.ann -> MemL phi s2.ann -> i = j
  -- No duplicate entries inside a single sequent's annotation list.
  nodup_ann : forall i s, seqAt H i = some s -> NoDup s.ann

/-- A well-formed hypersequent has `len H >= 1`. -/
theorem wellFormed_len_pos {H : Hypersequent} (hwf : WellFormed H) : 0 < len H := by
  cases H with
  | nil => exact False.elim (hwf.nonempty rfl)
  | cons c _ =>
    cases c with
    | seq _ => simp [len, flatEntries, flatEntriesAux, Cell.seqs]
    | cluster _ _ => simp [len, flatEntries, flatEntriesAux, Cell.seqs]

/-- Order type of a single cell (`o(S) = 1`, `o({Cl}) = omega`). -/
def oTypeCell : Cell -> Ord2
  | .seq _ => (0, 1)
  | .cluster _ _ => (1, 0)

/-- Order type `o(H) = omega * k + m` of a hypersequent (Definition 3.5). -/
def oType : Hypersequent -> Ord2
  | [] => (0, 0)
  | c :: cs => ord2Add (oTypeCell c) (oType cs)

/-- Order type of cell concatenation matches ordinal addition. -/
theorem oType_append (H1 H2 : Hypersequent) :
    oType (H1 ++ H2) = ord2Add (oType H1) (oType H2) := by
  induction H1 with
  | nil =>
    simp only [List.nil_append, oType, ord2Add]
    cases (inferInstance : Decidable ((oType H2).1 = 0)) with
    | isTrue h =>
      rw [ite_eq_left h]
      cases hp : oType H2 with
      | mk a b =>
        rw [hp] at h; dsimp only at h; subst h; simp
    | isFalse h =>
      rw [ite_eq_right h]
      cases hp : oType H2 with
      | mk a b => simp
  | cons c cs ih =>
    simp only [List.cons_append, oType, ih]
    exact (ord2Add_assoc _ _ _).symm

/-- Set-equality of two sequents (`lhs`, `rhs`, and `ann` agree as finite sets). -/
def seqSetEqBool (s1 s2 : Sequent) : Bool :=
  listSetEq s1.lhs s2.lhs && listSetEq s1.rhs s2.rhs && listSetEq s1.ann s2.ann

/-- Cell-level structural + set equality check. -/
def cellSetEqBool : Cell -> Cell -> Bool
  | .seq s1, .seq s2 => seqSetEqBool s1 s2
  | .cluster h1 t1, .cluster h2 t2 =>
    seqSetEqBool h1 h2 && (t1.length == t2.length) &&
      (List.zip t1 t2).all (fun p => seqSetEqBool p.1 p.2)
  | _, _ => false

/-- Hypersequent structural + set equality check (Definition 3.12 non-redundancy). -/
def hyperSetEqBool : Hypersequent -> Hypersequent -> Bool
  | [], [] => true
  | c1 :: cs1, c2 :: cs2 => cellSetEqBool c1 c2 && hyperSetEqBool cs1 cs2
  | _, _ => false

/-- Propositional wrapper for `hyperSetEqBool`. -/
def HyperSetEq (H1 H2 : Hypersequent) : Prop :=
  hyperSetEqBool H1 H2 = true

/-- Reflexivity of `seqSetEqBool`. -/
theorem seqSetEqBool_refl (s : Sequent) : seqSetEqBool s s = true := by
  simp [seqSetEqBool, listSetEq_iff]

/-- Reflexivity of `cellSetEqBool`. -/
theorem cellSetEqBool_refl (c : Cell) : cellSetEqBool c c = true := by
  cases c with
  | seq s => exact seqSetEqBool_refl s
  | cluster h t =>
    simp only [cellSetEqBool, seqSetEqBool_refl, beq_self_eq_true, Bool.true_and]
    rw [List.all_eq_true]
    intro p hp
    have heq : p.1 = p.2 := by
      clear h
      induction t with
      | nil => simp at hp
      | cons x xs ih =>
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        cases hp with | inl h => rw [h] | inr h => exact ih h
    rw [heq]
    exact seqSetEqBool_refl p.2

/-- Reflexivity of `HyperSetEq`. -/
theorem hyperSetEq_refl (H : Hypersequent) : HyperSetEq H H := by
  unfold HyperSetEq
  induction H with
  | nil => rfl
  | cons c cs ih => simp [hyperSetEqBool, cellSetEqBool_refl, ih]

/-- All formulas occurring directly in a sequent, including `glob phi` for annotations. -/
def seqFormulas (s : Sequent) : List TenseFormula :=
  s.lhs ++ s.rhs ++ s.ann.map .glob

/-- All formulas occurring directly in a hypersequent. -/
def hyperFormulas (H : Hypersequent) : List TenseFormula :=
  (H.flatMap Cell.seqs).flatMap seqFormulas

/-- Duplicate-free list of all distinct subformulas occurring in `H`. -/
def subformulasH (H : Hypersequent) : List TenseFormula :=
  dedupList ((hyperFormulas H).flatMap TenseFormula.rawSubformulas)

/-- Number of distinct subformulas `|H|` occurring in `H`. -/
def subformulaCount (H : Hypersequent) : Nat :=
  (subformulasH H).length

/-- Predicate asserting that every formula (and `glob` annotation) in `H'` lies in `U`. -/
def AllFormulasIn (U : List TenseFormula) (H' : Hypersequent) : Prop :=
  forall i s, seqAt H' i = some s ->
    (forall phi, MemL phi s.lhs -> MemL phi U) /\
    (forall phi, MemL phi s.rhs -> MemL phi U) /\
    (forall phi, MemL phi s.ann -> MemL (.glob phi) U)

/-- Every formula and annotation in `H` belongs to `subformulasH H`. -/
theorem self_allFormulasIn_subformulasH (H : Hypersequent) :
    AllFormulasIn (subformulasH H) H := by
  intro i s hseq
  simp only [seqAt, entryAt, flatEntries, Option.map_eq_some_iff] at hseq
  cases hseq with
  | intro e he =>
    cases mem_seqs_of_flatEntriesAux he.1 with
    | intro c hc =>
      have hs' : MemL s c.seqs := by rw [he.2.symm]; exact hc.2.1
      have hmemSeq : forall psi, MemL psi (seqFormulas s) -> MemL psi (hyperFormulas H) := by
        intro psi hpsi
        simp only [MemL, hyperFormulas, List.mem_flatMap]
        exact Exists.intro s (And.intro (Exists.intro c (And.intro hc.1 hs')) hpsi)
      have hraw : forall psi, MemL psi (seqFormulas s) -> MemL psi (subformulasH H) := by
        intro psi hpsi
        rw [subformulasH, mem_dedupList]
        simp only [MemL, List.mem_flatMap]
        exact Exists.intro psi (And.intro (hmemSeq psi hpsi) (TenseFormula.self_mem_rawSubformulas psi))
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro phi hphi; exact hraw phi (by simp [MemL, seqFormulas, hphi])
      . intro phi hphi; exact hraw phi (by simp [MemL, seqFormulas, hphi])
      . intro phi hphi; exact hraw (.glob phi) (by simp [MemL, seqFormulas, List.mem_map, hphi])

/-- If `subformulaCount H >= 1`, then some sequent in `H` has at least one formula in `lhs` or `rhs`. -/
theorem exists_initial_formula_of_subformulaCount_pos {H : Hypersequent}
    (hwf : WellFormed H) (hpos : 0 < subformulaCount H) :
    Exists fun i => Exists fun s =>
      seqAt H i = some s /\ ((Exists fun phi => MemL phi s.lhs) \/ (Exists fun phi => MemL phi s.rhs)) := by
  have hneSub : Not (subformulasH H = []) := fun heq => by simp [subformulaCount, heq] at hpos
  cases hSF : subformulasH H with
  | nil => exact False.elim (hneSub hSF)
  | cons x _ =>
    have hxMem : MemL x (subformulasH H) := by rw [hSF]; exact List.mem_cons_self ..
    rw [subformulasH, mem_dedupList] at hxMem
    simp only [MemL, List.mem_flatMap] at hxMem
    cases hxMem with
    | intro psi hpsi =>
      have hpsiH := hpsi.1
      simp only [hyperFormulas, List.mem_flatMap] at hpsiH
      cases hpsiH with
      | intro s hs =>
        cases hs.1 with
        | intro c hc =>
          cases exists_pos_of_mem_cell_aux (c0 := 0) hc.1 hc.2 with
          | intro i hi =>
            cases hi with
            | intro _ hget =>
              have hseq : seqAt H i = some s := by simp [seqAt, entryAt, flatEntries, hget]
              refine Exists.intro i (Exists.intro s (And.intro hseq ?_))
              have hpsiSeq := hs.2
              simp only [seqFormulas, List.mem_append, List.mem_map] at hpsiSeq
              cases hpsiSeq with
              | inl hlr =>
                cases hlr with
                | inl hl => exact Or.inl (Exists.intro psi hl)
                | inr hr => exact Or.inr (Exists.intro psi hr)
              | inr hann =>
                cases hann with | intro phi hphi =>
                exact Or.inr (Exists.intro phi (hwf.ann_in_rhs i s hseq phi hphi.1))

/-! ## Section 5: Ordinal Hypersequent Semantics (`Embedding`, `Valid`, `IsCounterModelOf`) -/

/-- Embedding `H ,->_mu F` (Definition 3.6): monotone map from positions of `H` to non-empty
initial segments of `F`, mapping cluster positions iff `mu(i)` is a limit ordinal. -/
structure Embedding {alpha : Type u} (H : Hypersequent) (F : WellOrderFrame alpha) where
  -- Assignment of non-empty initial segments to positions `i < len H`.
  mu : Nat -> InitSeg F
  -- Every position maps into `alpha + 1 \ {0}`.
  nonempty : forall i, i < len H -> segNonempty (mu i)
  -- Strict cell order preserves strict segment inclusion.
  mono_strict : forall i j, StrictRelPos H i j -> segLt (mu i) (mu j)
  -- Same-cluster positions map to the same limit segment.
  eq_cluster : forall i j, SameClusterPos H i j -> mu i = mu j
  -- Position `i` lies in a cluster iff `mu i` is a limit ordinal.
  cluster_iff_limit : forall i, i < len H -> (isClusterAt H i = true <-> segIsLimit F (mu i))

/-- Annotation-respecting condition (Definition 3.7): whenever `H(i)` carries `(G phi)`
and `M, w |= ~phi`, we have `w < mu(i)`. -/
def AnnotationRespecting {alpha : Type u} (M : Model alpha) (H : Hypersequent)
    (E : Embedding H M.frame) : Prop :=
  forall i s phi, i < len H -> seqAt H i = some s -> MemL phi s.ann ->
    forall w : alpha, Not (eval M w phi) -> (E.mu i).mem w

/-- Sequent satisfaction `M, w |= (Gamma |- Delta)` in a world `w`. -/
def satSequent {alpha : Type u} (M : Model alpha) (w : alpha) (s : Sequent) : Prop :=
  (forall phi, MemL phi s.lhs -> eval M w phi) -> Exists fun psi => MemL psi s.rhs /\ eval M w psi

/-- Classical characterization of sequent falsification `M, w |/= (Gamma |- Delta)`. -/
theorem not_satSequent_iff {alpha : Type u} (M : Model alpha) (w : alpha) (s : Sequent) :
    Not (satSequent M w s) <->
      (forall phi, MemL phi s.lhs -> eval M w phi) /\ (forall psi, MemL psi s.rhs -> Not (eval M w psi)) := by
  unfold satSequent
  refine Iff.intro ?_ ?_
  . intro hns
    refine And.intro ?_ ?_
    . intro phi hphi
      cases Classical.em (eval M w phi) with
      | inl hp => exact hp
      | inr hnp => exact False.elim (hns (fun hl => False.elim (hnp (hl phi hphi))))
    . intro psi hpsi hp
      exact hns (fun _ => Exists.intro psi (And.intro hpsi hp))
  . intro h hsat
    cases hsat h.1 with | intro psi hpsi => exact h.2 psi hpsi.1 hpsi.2

/-- Model satisfaction `(M, E) |= H` (Definition 3.7). -/
def IsModelOf {alpha : Type u} (M : Model alpha) (H : Hypersequent)
    (E : Embedding H M.frame) : Prop :=
  AnnotationRespecting M H E /\
  Exists fun i => Exists fun s => i < len H /\ seqAt H i = some s /\
    Exists fun beta => (E.mu i).mem beta /\ forall gamma, M.frame.le beta gamma -> (E.mu i).mem gamma ->
      satSequent M gamma s

/-- Counter-model condition `(M, E) |/= H` (Definition 3.7). -/
def IsCounterModelOf {alpha : Type u} (M : Model alpha) (H : Hypersequent)
    (E : Embedding H M.frame) : Prop :=
  AnnotationRespecting M H E /\
  forall i s, i < len H -> seqAt H i = some s ->
    forall beta, (E.mu i).mem beta -> Exists fun gamma =>
      M.frame.le beta gamma /\ (E.mu i).mem gamma /\ Not (satSequent M gamma s)

/-- `IsCounterModelOf` negates `IsModelOf`. -/
theorem isCounterModel_not_isModel {alpha : Type u} {M : Model alpha} {H : Hypersequent}
    {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E) : Not (IsModelOf M H E) := by
  intro hm
  cases hm.2 with | intro i hi =>
  cases hi with | intro s hs =>
  cases hs.2.2 with | intro beta hbeta =>
  cases hcm.2 i s hs.1 hs.2.1 beta hbeta.1 with
  | intro gamma hgamma => exact hgamma.2.2 (hbeta.2 gamma hgamma.1 hgamma.2.1)

/-- Classical equivalence between `Not (IsModelOf)` and `IsCounterModelOf`. -/
theorem not_isModel_iff_isCounterModel {alpha : Type u} {M : Model alpha} {H : Hypersequent}
    {E : Embedding H M.frame} (hann : AnnotationRespecting M H E) :
    Not (IsModelOf M H E) <-> IsCounterModelOf M H E := by
  refine Iff.intro ?_ isCounterModel_not_isModel
  intro hnm
  refine And.intro hann ?_
  intro i s hi hseq beta hbeta
  cases Classical.em (Exists fun gamma =>
      M.frame.le beta gamma /\ (E.mu i).mem gamma /\ Not (satSequent M gamma s)) with
  | inl hex => exact hex
  | inr hnex =>
    apply False.elim
    apply hnm
    refine And.intro hann (Exists.intro i (Exists.intro s (And.intro hi (And.intro hseq
      (Exists.intro beta (And.intro hbeta ?_))))))
    intro gamma hbg hgm
    cases Classical.em (satSequent M gamma s) with
    | inl hs => exact hs
    | inr hns => exact False.elim (hnex (Exists.intro gamma (And.intro hbg (And.intro hgm hns))))

/-- For a non-cluster position `i` (`mu(i) = theta + 1`), falsification holds at `theta`. -/
theorem counterModel_succ_falsifies {alpha : Type u} {M : Model alpha} {H : Hypersequent}
    {E : Embedding H M.frame} (hcm : IsCounterModelOf M H E) {i : Nat} {s : Sequent} {theta : alpha}
    (hi : i < len H) (hseq : seqAt H i = some s) (hmu : E.mu i = segSuccOf M.frame theta) :
    Not (satSequent M theta s) := by
  have hmem : (E.mu i).mem theta := by rw [hmu]; exact M.frame.le_refl theta
  cases hcm.2 i s hi hseq theta hmem with
  | intro gamma hgamma =>
    have hgt : M.frame.le gamma theta := by rw [hmu] at hgamma; exact hgamma.2.1
    have heq : gamma = theta := M.frame.le_antisymm hgt hgamma.1
    subst heq; exact hgamma.2.2

/-- General ordinal validity of a hypersequent over all well-ordered Kripke structures. -/
def Valid (H : Hypersequent) : Prop :=
  forall {alpha : Type} (M : Model alpha) (E : Embedding H M.frame),
    AnnotationRespecting M H E -> IsModelOf M H E

/-- Existence of a counter-model for `H`. -/
def HasCounterModel (H : Hypersequent) : Prop :=
  Exists fun alpha : Type => Exists fun M : Model alpha => Exists fun E : Embedding H M.frame =>
    IsCounterModelOf M H E

/-- `Not (Valid H) <-> HasCounterModel H`. -/
theorem not_valid_iff_hasCounterModel (H : Hypersequent) :
    Not (Valid H) <-> HasCounterModel H := by
  refine Iff.intro ?_ ?_
  . intro hnv
    cases Classical.em (HasCounterModel H) with
    | inl hcm => exact hcm
    | inr hncm =>
      apply False.elim
      apply hnv
      intro alpha M E hann
      cases Classical.em (IsModelOf M H E) with
      | inl hm => exact hm
      | inr hnm =>
        exact False.elim (hncm (Exists.intro alpha (Exists.intro M (Exists.intro E
          ((not_isModel_iff_isCounterModel hann).mp hnm)))))
  . intro hcm hval
    cases hcm with | intro _ h1 => cases h1 with | intro M h2 => cases h2 with | intro E h3 =>
    exact isCounterModel_not_isModel h3 (hval M E h3.1)

/-- Standard formula validity over all ordinal Kripke structures. -/
def FormulaValid (phi : TenseFormula) : Prop :=
  forall {alpha : Type} (M : Model alpha) (w : alpha), eval M w phi

/-- Equivalence between formula validity of `phi` and hypersequent validity of `|- phi`. -/
theorem formulaValid_iff_valid_singleton (phi : TenseFormula) :
    FormulaValid phi <-> Valid [Cell.seq (Sequent.mk [] [phi] [])] := by
  refine Iff.intro ?_ ?_
  . intro hv alpha M E hann
    refine And.intro hann (Exists.intro 0 (Exists.intro (Sequent.mk [] [phi] [])
      (And.intro (by simp [len, flatEntries, flatEntriesAux, Cell.seqs])
        (And.intro (by simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs]) ?_))))
    cases E.nonempty 0 (by simp [len, flatEntries, flatEntriesAux, Cell.seqs]) with
    | intro beta hbeta =>
      refine Exists.intro beta (And.intro hbeta ?_)
      intro gamma _ _ _
      exact Exists.intro phi (And.intro (List.mem_cons_self ..) (hv M gamma))
  . intro hv alpha M w
    let S0 : Sequent := Sequent.mk [] [phi] []
    let H : Hypersequent := [Cell.seq S0]
    let E : Embedding H M.frame := {
      mu := fun _ => segSuccOf M.frame w
      nonempty := fun _ _ => Exists.intro w (M.frame.le_refl w)
      mono_strict := fun i j hij => by
        unfold StrictRelPos strictRelPosBool at hij
        cases i <;> cases j <;> simp [H, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hij
      eq_cluster := fun i j hij => by
        unfold SameClusterPos sameClusterPosBool at hij
        cases i <;> cases j <;> simp [H, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster] at hij
      cluster_iff_limit := fun i hi => by
        have hi0 : i = 0 := by
          cases i with
          | zero => rfl
          | succ _ => simp [H, len, flatEntries, flatEntriesAux, Cell.seqs] at hi
        subst hi0
        refine Iff.intro
          (fun hcl => by
            simp [H, isClusterAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster] at hcl)
          (fun hlim => False.elim (not_segIsLimit_of_segIsSucc (Exists.intro w rfl) hlim))
    }
    have hann : AnnotationRespecting M H E := by
      intro i s psi _ hseq hpsi
      have hseq' : s = S0 := by
        cases i with
        | zero => simp [H, seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hseq; exact hseq.symm
        | succ _ => simp [H, seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hseq
      subst hseq'; simp [S0, MemL] at hpsi
    cases (hv M E hann).2 with | intro i hi => cases hi with | intro s hs =>
    have hi0 : i = 0 := by
      cases i with
      | zero => rfl
      | succ _ => have hiLt := hs.1; simp [len, flatEntries, flatEntriesAux, Cell.seqs] at hiLt
    subst hi0
    have hs0 : s = S0 := by
      have hseq := hs.2.1
      simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hseq
      exact hseq.symm
    subst hs0
    cases hs.2.2 with | intro beta hbeta =>
    cases hbeta.2 w hbeta.1 (M.frame.le_refl w) (fun _ hmem => by simp [S0, MemL] at hmem) with
    | intro psi hpsi =>
      simp [S0, MemL] at hpsi; rw [hpsi.1.symm]; exact hpsi.2

/-- Bounded ordinal validity over all frames of order type `<= bound`. -/
def ValidBelowOrd2 (bound : Ord2) (H : Hypersequent) : Prop :=
  forall {alpha : Type} (M : Model alpha) (E : Embedding H M.frame),
    FrameLeOrd2 M.frame bound -> AnnotationRespecting M H E -> IsModelOf M H E

/-- Formula validity at exact order type `bound = omega * k + m` (Proposition 4.4). -/
def ValidAtOrd2 (bound : Ord2) (phi : TenseFormula) : Prop :=
  forall {alpha : Type} (M : Model alpha), FrameIsoOrd2 M.frame bound -> forall w : alpha, eval M w phi

end PNP.BaeldeLS18
