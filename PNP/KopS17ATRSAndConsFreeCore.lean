/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore

/-!
# Higher-Order Cons-Free Applicative Term Rewriting Core (Kop & Simonsen 2017)

Self-contained Lean 4 formalization of the applicative term rewriting foundations,
cons-freeness, `B`-safety, and first-order constructor restriction from:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017` (extended version of *FSCD 2016*,
  `doi:10.4230/LIPIcs.FSCD.2016.23`, `arXiv:1611.10334`).

## Contents

1. **Simple Types and Type Order (Section 2.2, Definition 2.4):**
   - `SType S`, `SType.order`, `argTypes`/`targetSort`/`mkArr`, and `maxSeqLen`.
2. **Signatures, Applicative Terms, Typing, Subterms, and Substitutions (Definitions 2.5--2.8):**
   - `Sig`, `Term sig`, unique decidable typing `typeOf?`/`HasType`/`WellTyped`, applicative
     subterms `StrictSubterm`/`Subterm` (where `s1` is not a subterm of `s1 s2`), computable
     subterm lists, `NoDup`, and type-preserving substitutions `TypedSubst`.
3. **Constructor Rules, Patterns, Data Terms, and Cons-Free ATRSs (Definitions 2.11--2.12, 3.1):**
   - `IsPattern`, `IsData`, `IsBasic`, `Rule`, `RuleSet`, `Step` (anchored as an `ARS` in
     `PNP.Huet80AbstractRewritingCore`), unified `Step.mkApps_inv`, left-linearity, and
     cons-freeness.
4. **`B`-Safety and First-Order Constructor Restriction (Definitions 3.4--3.5, Lemmas 3.6 & 3.8):**
   - `ValidBSet`, `IsBSafe`, `bSafe_preserved_step` / `bSafe_preserved_redStar` (Lemma 3.6),
     computable `bList` with linear size bound `bList_length_le`, and `FirstOrderCtors` pruning
     (Lemma 3.8).
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 0: Core Arithmetic, List, and ARS Utilities -/

/-- Rewrites a non-dependent `if` to its true branch. -/
theorem ite_of_true {alpha : Type} {p : Prop} [Decidable p] {a b : alpha} (h : p) :
    (if p then a else b) = a := by simp [h]

/-- Rewrites a non-dependent `if` to its false branch. -/
theorem ite_of_false {alpha : Type} {p : Prop} [Decidable p] {a b : alpha} (h : Not p) :
    (if p then a else b) = b := by simp [h]

/-- Rewrites a dependent `dite` to its true branch. -/
theorem dite_of_true {alpha : Type} {p : Prop} [Decidable p]
    {t : p -> alpha} {e : Not p -> alpha} (h : p) :
    (if hp : p then t hp else e hp) = t h := by simp [h]

/-- Rewrites a dependent `dite` to its false branch. -/
theorem dite_of_false {alpha : Type} {p : Prop} [Decidable p]
    {t : p -> alpha} {e : Not p -> alpha} (h : Not p) :
    (if hp : p then t hp else e hp) = e h := by simp [h]

/-- Duplicate-free list predicate. -/
inductive NoDup {alpha : Type} : List alpha -> Prop where
  | nil : NoDup []
  | cons {x : alpha} {xs : List alpha} : Not (Membership.mem xs x) -> NoDup xs -> NoDup (x :: xs)

/-- `NoDup` distributes over list append with disjointness. -/
theorem noDup_append_iff {alpha : Type} :
    forall {xs ys : List alpha},
      NoDup (xs ++ ys) <-> NoDup xs /\ NoDup ys /\ (forall x, Membership.mem xs x -> Not (Membership.mem ys x))
  | [], ys =>
    Iff.intro
      (fun h => And.intro NoDup.nil (And.intro h (fun _ hx => False.elim (List.not_mem_nil hx))))
      (fun h => h.2.1)
  | x :: xs, ys => by
    constructor
    . intro h
      cases h with
      | cons hnot htail =>
        have ih := (noDup_append_iff (xs := xs) (ys := ys)).mp htail
        refine And.intro (NoDup.cons (fun hx => hnot (List.mem_append_left ys hx)) ih.1)
          (And.intro ih.2.1 (fun z hz => ?_))
        cases List.mem_cons.mp hz with
        | inl heq => subst heq; exact fun hy => hnot (List.mem_append_right xs hy)
        | inr hzs => exact ih.2.2 z hzs
    . intro h
      cases h.1 with
      | cons hnotxs hndxs =>
        refine NoDup.cons (fun hmem => ?_)
          ((noDup_append_iff (xs := xs) (ys := ys)).mpr
            (And.intro hndxs (And.intro h.2.1 (fun z hz => h.2.2 z (List.mem_cons_of_mem x hz)))))
        cases List.mem_append.mp hmem with
        | inl hxs => exact hnotxs hxs
        | inr hys => exact h.2.2 x (List.mem_cons_self ..) hys

/-- `NoDup` on a flattened list implies pairwise disjointness of distinct component lists. -/
theorem noDup_flatten_disjoint {alpha : Type} :
    forall {xss : List (List alpha)}, NoDup xss.flatten ->
      forall {i j : Nat} (hi : i < xss.length) (hj : j < xss.length),
        Not (i = j) -> forall x, Membership.mem (xss[i]'hi) x -> Not (Membership.mem (xss[j]'hj) x)
  | [], _, i, _, hi, _, _, _, _ => False.elim (Nat.not_lt_zero i hi)
  | _ :: _, _, 0, 0, _, _, hne, _, _ => False.elim (hne rfl)
  | xs :: xss, hnd, 0, j + 1, _, hj, _, x, hx => by
    have hs := (noDup_append_iff (xs := xs) (ys := xss.flatten)).mp hnd
    intro hxj
    exact hs.2.2 x hx (List.mem_flatten.mpr
      (Exists.intro (xss[j]'(Nat.lt_of_succ_lt_succ hj))
        (And.intro (List.getElem_mem _) hxj)))
  | xs :: xss, hnd, i + 1, 0, hi, _, _, x, hx => by
    have hs := (noDup_append_iff (xs := xs) (ys := xss.flatten)).mp hnd
    intro hxj
    exact hs.2.2 x hxj (List.mem_flatten.mpr
      (Exists.intro (xss[i]'(Nat.lt_of_succ_lt_succ hi))
        (And.intro (List.getElem_mem _) hx)))
  | xs :: xss, hnd, i + 1, j + 1, hi, hj, hne, x, hx => by
    have hs := (noDup_append_iff (xs := xs) (ys := xss.flatten)).mp hnd
    exact noDup_flatten_disjoint hs.2.1 (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) (fun e => hne (congrArg Nat.succ e)) x hx

/-- `Acc` lifts to the transitive closure `RedPlus` of any ARS. -/
theorem acc_redPlus_of_acc {alpha : Type} {R : ARS alpha} {x : alpha}
    (h : Acc (fun b a => R a b) x) : Acc (fun b a => RedPlus R a b) x := by
  induction h with
  | intro a _ ih =>
    apply Acc.intro
    intro b hab
    induction hab with
    | single hstep => exact ih _ hstep
    | tail _ hstep ih1 => exact Acc.inv ih1 (RedPlus.single hstep)

/-- One-step list replacement: exactly one list element takes an `R`-step. -/
inductive ListStep {alpha : Type} (R : ARS alpha) : List alpha -> List alpha -> Prop where
  | head {x y : alpha} {xs : List alpha} : R x y -> ListStep R (x :: xs) (y :: xs)
  | tail {x : alpha} {xs ys : List alpha} : ListStep R xs ys -> ListStep R (x :: xs) (x :: ys)

/-- `ListStep` preserves list length. -/
theorem ListStep.length_eq {alpha : Type} {R : ARS alpha} :
    forall {xs ys : List alpha}, ListStep R xs ys -> xs.length = ys.length
  | _, _, .head _ => rfl
  | _, _, .tail h => congrArg Nat.succ (ListStep.length_eq h)

/-- `ListStep` lifts across appending a trailing element on the left. -/
theorem ListStep.append_singleton {alpha : Type} {R : ARS alpha} (a : alpha) :
    forall {xs ys : List alpha}, ListStep R xs ys -> ListStep R (xs ++ [a]) (ys ++ [a])
  | _, _, .head h => ListStep.head h
  | _, _, .tail h => ListStep.tail (ListStep.append_singleton a h)

/-- Taking a step in the trailing element of `xs ++ [a]` is a `ListStep`. -/
theorem ListStep.append_right {alpha : Type} {R : ARS alpha} {a a' : alpha} (h : R a a') :
    forall xs : List alpha, ListStep R (xs ++ [a]) (xs ++ [a'])
  | [] => ListStep.head h
  | _ :: xs => ListStep.tail (ListStep.append_right h xs)

/-- Every index of a `ListStep` either stays equal or takes a single `R`-step. -/
theorem ListStep.getElem_eq_or_step {alpha : Type} {R : ARS alpha} :
    forall {xs ys : List alpha} (h : ListStep R xs ys) (i : Nat) (hi : i < xs.length),
      ys[i]'(by rw [<- h.length_eq]; exact hi) = xs[i]'hi \/
      R (xs[i]'hi) (ys[i]'(by rw [<- h.length_eq]; exact hi))
  | _, _, .head hst, 0, _ => Or.inr hst
  | _, _, .head _, _ + 1, _ => Or.inl rfl
  | _, _, .tail _, 0, _ => Or.inl rfl
  | _, _, .tail h, k + 1, hi => ListStep.getElem_eq_or_step h k (Nat.lt_of_succ_lt_succ hi)

/-- A `ListStep` implies some member of `xs` has an `R`-successor. -/
theorem ListStep.exists_step {alpha : Type} {R : ARS alpha} :
    forall {xs ys : List alpha}, ListStep R xs ys ->
      Exists fun a => Membership.mem xs a /\ Exists fun b => R a b
  | _, _, .head h => Exists.intro _ (And.intro (List.mem_cons_self ..) (Exists.intro _ h))
  | _, _, .tail h =>
    match ListStep.exists_step h with
    | Exists.intro a (And.intro hm hs) => Exists.intro a (And.intro (List.mem_cons_of_mem _ hm) hs)

/-- `ListStep` preserves pointwise `Acc`. -/
theorem ListStep.preserves_acc {alpha : Type} {R : ARS alpha} :
    forall {xs ys : List alpha}, ListStep R xs ys ->
      (forall a, Membership.mem xs a -> Acc (fun b a => R a b) a) ->
      forall b, Membership.mem ys b -> Acc (fun c d => R d c) b
  | _, _, .head hst, hall, b, hb => by
    cases List.mem_cons.mp hb with
    | inl heq => subst heq; exact Acc.inv (hall _ (List.mem_cons_self ..)) hst
    | inr hm => exact hall b (List.mem_cons_of_mem _ hm)
  | _, _, .tail ht, hall, b, hb => by
    cases List.mem_cons.mp hb with
    | inl heq => subst heq; exact hall _ (List.mem_cons_self ..)
    | inr hm => exact ListStep.preserves_acc ht (fun z hz => hall z (List.mem_cons_of_mem _ hz)) b hm

/-- Helper lifting accessibility across list cons for `ListStep R`. -/
theorem acc_listStep_cons {alpha : Type} {R : ARS alpha} {a : alpha}
    (ha : Acc (fun b a => R a b) a) :
    forall {bs : List alpha}, Acc (fun ys xs => ListStep R xs ys) bs ->
      Acc (fun ys xs => ListStep R xs ys) (a :: bs) := by
  induction ha with
  | intro a0 _ iha =>
    intro bs hbs
    induction hbs with
    | intro bs0 hbs0 ihbs =>
      apply Acc.intro
      intro ys hstep
      cases hstep with
      | head hxy => exact iha _ hxy (Acc.intro bs0 hbs0)
      | tail htail => exact ihbs _ htail

/-- If every element of `xs` is accessible under `R`, then `xs` is accessible under `ListStep R`. -/
theorem acc_listStep_of_forall {alpha : Type} {R : ARS alpha} :
    forall {xs : List alpha},
      (forall a, Membership.mem xs a -> Acc (fun b a => R a b) a) ->
      Acc (fun ys xs => ListStep R xs ys) xs
  | [], _ => Acc.intro [] (fun _ h => nomatch h)
  | x :: _, hall =>
    acc_listStep_cons (hall x (List.mem_cons_self ..))
      (acc_listStep_of_forall (fun a ha => hall a (List.mem_cons_of_mem x ha)))

/-! ## Section 1: Simple Types and Type Order (Definition 2.4) -/

/-- Simple types over a sort carrier `S` (Kop & Simonsen 2017, Definition 2.4). -/
inductive SType (S : Type) : Type where
  | base (s : S) : SType S
  | arr (dom cod : SType S) : SType S
  deriving DecidableEq, Repr

/-- Order of a simple type (Definition 2.4). -/
def SType.order {S : Type} : SType S -> Nat
  | .base _ => 0
  | .arr a b => Nat.max (a.order + 1) b.order

/-- List of top-level argument types of `a_1 => ... => a_n => s`. -/
def SType.argTypes {S : Type} : SType S -> List (SType S)
  | .base _ => []
  | .arr a b => a :: b.argTypes

/-- Target base sort `s` of `a_1 => ... => a_n => s`. -/
def SType.targetSort {S : Type} : SType S -> S
  | .base s => s
  | .arr _ b => b.targetSort

/-- Builds the curried arrow type `a_1 => ... => a_n => s`. -/
def SType.mkArr {S : Type} : List (SType S) -> S -> SType S
  | [], s => .base s
  | a :: as, s => .arr a (SType.mkArr as s)

/-- `mkArr` inverts `(argTypes, targetSort)`. -/
theorem SType.mkArr_argTypes_targetSort {S : Type} :
    forall t : SType S, SType.mkArr t.argTypes t.targetSort = t
  | .base _ => rfl
  | .arr a b => congrArg (SType.arr a) (SType.mkArr_argTypes_targetSort b)

/-- `argTypes` of `mkArr as s` is `as`. -/
theorem SType.argTypes_mkArr {S : Type} (as : List (SType S)) (s : S) :
    (SType.mkArr as s).argTypes = as := by
  induction as with | nil => rfl | cons _ _ ih => simp [SType.mkArr, SType.argTypes, ih]

/-- `targetSort` of `mkArr as s` is `s`. -/
theorem SType.targetSort_mkArr {S : Type} (as : List (SType S)) (s : S) :
    (SType.mkArr as s).targetSort = s := by
  induction as with | nil => rfl | cons _ _ ih => simp [SType.mkArr, SType.targetSort, ih]

/-- `foldr SType.arr (.base s)` coincides with `SType.mkArr`. -/
theorem SType.foldr_arr_base {S : Type} (as : List (SType S)) (s : S) :
    as.foldr SType.arr (.base s) = SType.mkArr as s := by
  induction as with | nil => rfl | cons _ _ ih => simp [SType.mkArr, ih]

/-- `argTypes` of `foldr SType.arr ty` equals `as ++ ty.argTypes`. -/
theorem SType.argTypes_foldr_arr {S : Type} (as : List (SType S)) (ty : SType S) :
    (as.foldr SType.arr ty).argTypes = as ++ ty.argTypes := by
  induction as with | nil => rfl | cons _ _ ih => simp [SType.argTypes, ih]

/-- `targetSort` of `foldr SType.arr ty` equals `ty.targetSort`. -/
theorem SType.targetSort_foldr_arr {S : Type} (as : List (SType S)) (ty : SType S) :
    (as.foldr SType.arr ty).targetSort = ty.targetSort := by
  induction as with | nil => rfl | cons _ _ ih => simp [SType.targetSort, ih]

/-- Order characterization for `mkArr as s`: `order <= K` iff every argument has `order + 1 <= K`. -/
theorem SType.order_mkArr_le_iff {S : Type} {K : Nat} :
    forall {as : List (SType S)} {s : S},
      (SType.mkArr as s).order <= K <-> (forall a, Membership.mem as a -> a.order + 1 <= K)
  | [], _ => by simp [SType.mkArr, SType.order]
  | a :: as, s => by
    simp only [SType.mkArr, SType.order, Nat.max_le]
    rw [SType.order_mkArr_le_iff]
    exact Iff.intro
      (fun h x hx => match List.mem_cons.mp hx with
        | Or.inl e => by subst e; exact h.1 | Or.inr hm => h.2 x hm)
      (fun h => And.intro (h a (List.mem_cons_self ..))
        (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Every top-level argument type of `t` has order strictly below `t.order`. -/
theorem SType.order_arg_lt {S : Type} {t a : SType S} (ha : Membership.mem t.argTypes a) :
    a.order + 1 <= t.order := by
  have h : (SType.mkArr t.argTypes t.targetSort).order <= t.order := by
    rw [SType.mkArr_argTypes_targetSort]; exact Nat.le_refl _
  exact (SType.order_mkArr_le_iff.mp h) a ha

/-- A type has order `0` iff it is a base sort. -/
theorem SType.order_eq_zero_iff {S : Type} {t : SType S} :
    t.order = 0 <-> Exists fun s => t = .base s := by
  cases t with
  | base s => exact Iff.intro (fun _ => Exists.intro s rfl) (fun _ => rfl)
  | arr a b =>
    exact Iff.intro
      (fun h => False.elim (Nat.not_succ_le_zero a.order (Nat.max_le.mp (Nat.le_of_eq h)).1))
      (fun h => match h with | Exists.intro _ e => nomatch e)

/-- Longest arrow-chain length `n + 1` occurring inside `t` (parameter `d` in Lemma 5.4). -/
def SType.maxSeqLen {S : Type} : SType S -> Nat
  | .base _ => 1
  | .arr a b => Nat.max (Nat.max a.maxSeqLen b.maxSeqLen) (b.argTypes.length + 2)

/-- Top-level sequence length `t.argTypes.length + 1` is bounded by `t.maxSeqLen`. -/
theorem SType.argTypes_length_succ_le_maxSeqLen {S : Type} :
    forall t : SType S, t.argTypes.length + 1 <= t.maxSeqLen
  | .base _ => Nat.le_refl 1
  | .arr _ _ => Nat.le_max_right _ _

/-- Every top-level argument type `a` of `t` satisfies `a.maxSeqLen <= t.maxSeqLen`. -/
theorem SType.maxSeqLen_arg_le {S : Type} :
    forall {t a : SType S}, Membership.mem t.argTypes a -> a.maxSeqLen <= t.maxSeqLen
  | .base _, _, h => False.elim (List.not_mem_nil h)
  | .arr _ _, _, h => by
    simp only [SType.maxSeqLen]
    cases List.mem_cons.mp h with
    | inl e => subst e; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    | inr hb =>
      exact Nat.le_trans (SType.maxSeqLen_arg_le hb)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

/-- `maxSeqLen` is always at least `1`. -/
theorem SType.one_le_maxSeqLen {S : Type} (t : SType S) : 1 <= t.maxSeqLen :=
  Nat.le_trans (Nat.le_add_left 1 t.argTypes.length) (SType.argTypes_length_succ_le_maxSeqLen t)

/-! ## Section 2: Signatures, Applicative Terms, Typing, Subterms, and Substitutions -/

/-- A partitioned higher-order applicative signature `F = C + D` over sorts `SortId`. -/
structure Sig where
  -- Sort identifiers.
  SortId : Type
  -- Decidable equality on sorts.
  decSort : DecidableEq SortId
  -- Function symbol identifiers.
  Sym : Type
  -- Decidable equality on function symbols.
  decSym : DecidableEq Sym
  -- Type assignment for each function symbol.
  symType : Sym -> SType SortId
  -- Constructor-vs-defined partition (`true` for constructors, `false` for defined symbols).
  isCtor : Sym -> Bool

attribute [instance] Sig.decSort Sig.decSym

/-- Typed variable identifier `(id, ty)` over a signature `sig`. -/
abbrev Var (sig : Sig) : Type := Prod Nat (SType sig.SortId)

/-- Applicative terms over signature `sig` (Kop & Simonsen 2017, Definition 2.5). -/
inductive Term (sig : Sig) : Type where
  | var (v : Var sig) : Term sig
  | sym (f : sig.Sym) : Term sig
  | app (fn arg : Term sig) : Term sig
  deriving DecidableEq

/-- Left-associative iterated application `mkApps h [a_1, ..., a_n]`. -/
def Term.mkApps {sig : Sig} (h : Term sig) (args : List (Term sig)) : Term sig :=
  args.foldl Term.app h

/-- Head of an applicative term. -/
def Term.head {sig : Sig} : Term sig -> Term sig
  | .var v => .var v
  | .sym f => .sym f
  | .app s _ => s.head

/-- Argument spine of an applicative term. -/
def Term.args {sig : Sig} : Term sig -> List (Term sig)
  | .var _ => []
  | .sym _ => []
  | .app s t => s.args ++ [t]

/-- Size (node count) of an applicative term. -/
def Term.size {sig : Sig} : Term sig -> Nat
  | .var _ => 1
  | .sym _ => 1
  | .app s t => s.size + t.size + 1

/-- List of all variable occurrences in a term (preserving multiplicity). -/
def Term.vars {sig : Sig} : Term sig -> List (Var sig)
  | .var v => [v]
  | .sym _ => []
  | .app s t => s.vars ++ t.vars

/-- Every term has positive size `1 <= t.size`. -/
theorem Term.size_pos {sig : Sig} : forall t : Term sig, 1 <= t.size
  | .var _ => Nat.le_refl 1
  | .sym _ => Nat.le_refl 1
  | .app _ _ => Nat.succ_le_succ (Nat.zero_le _)

/-- `Term.head` never returns an `.app` node. -/
theorem Term.head_not_app {sig : Sig} :
    forall (t a b : Term sig), Not (t.head = .app a b)
  | .var _, _, _, h => nomatch h
  | .sym _, _, _, h => nomatch h
  | .app s _, a, b, h => Term.head_not_app s a b h

/-- `t.head` always has empty `args`. -/
theorem Term.args_head_eq_nil {sig : Sig} : forall t : Term sig, t.head.args = []
  | .var _ => rfl
  | .sym _ => rfl
  | .app s _ => Term.args_head_eq_nil s

/-- `t.head.head = t.head`. -/
theorem Term.head_head {sig : Sig} : forall t : Term sig, t.head.head = t.head
  | .var _ => rfl
  | .sym _ => rfl
  | .app s _ => Term.head_head s

/-- `mkApps h [] = h`. -/
@[simp] theorem Term.mkApps_nil {sig : Sig} (h : Term sig) : Term.mkApps h [] = h := rfl

/-- `mkApps h (a :: as) = mkApps (app h a) as`. -/
@[simp] theorem Term.mkApps_cons {sig : Sig} (h a : Term sig) (as : List (Term sig)) :
    Term.mkApps h (a :: as) = Term.mkApps (.app h a) as := rfl

/-- `mkApps` distributes over list append. -/
theorem Term.mkApps_append {sig : Sig} (h : Term sig) (as bs : List (Term sig)) :
    Term.mkApps h (as ++ bs) = Term.mkApps (Term.mkApps h as) bs := List.foldl_append

/-- `mkApps h (as ++ [a]) = app (mkApps h as) a`. -/
theorem Term.mkApps_concat {sig : Sig} (h : Term sig) (as : List (Term sig)) (a : Term sig) :
    Term.mkApps h (as ++ [a]) = .app (Term.mkApps h as) a := by rw [Term.mkApps_append]; rfl

/-- Every term reconstructs from its head and argument spine. -/
theorem Term.mkApps_head_args {sig : Sig} : forall t : Term sig, Term.mkApps t.head t.args = t
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp only [Term.head, Term.args]; rw [Term.mkApps_concat, Term.mkApps_head_args s]

/-- Head of `mkApps h args` equals `h.head`. -/
theorem Term.head_mkApps {sig : Sig} (h : Term sig) (args : List (Term sig)) :
    (Term.mkApps h args).head = h.head := by
  induction args generalizing h with | nil => rfl | cons a as ih => exact ih (.app h a)

/-- Args of `mkApps h args` equals `h.args ++ args`. -/
theorem Term.args_mkApps {sig : Sig} (h : Term sig) (args : List (Term sig)) :
    (Term.mkApps h args).args = h.args ++ args := by
  induction args generalizing h with
  | nil => simp [Term.mkApps]
  | cons a as ih => simp only [Term.mkApps_cons]; rw [ih (.app h a)]; simp [Term.args, List.append_assoc]

/-- Injectivity of `mkApps` for atomic symbol heads. -/
theorem Term.mkApps_sym_inj {sig : Sig} {f g : sig.Sym} {as bs : List (Term sig)}
    (h : Term.mkApps (.sym f) as = Term.mkApps (.sym g) bs) : f = g /\ as = bs := by
  have hh := congrArg Term.head h
  have ha := congrArg Term.args h
  rw [Term.head_mkApps, Term.head_mkApps] at hh
  rw [Term.args_mkApps, Term.args_mkApps] at ha
  simp only [Term.head, Term.args, List.nil_append] at hh ha
  cases hh; exact And.intro rfl ha

/-- Variable-headed and symbol-headed `mkApps` terms are disjoint. -/
theorem Term.mkApps_var_ne_sym {sig : Sig} (v : Var sig) (f : sig.Sym) (as bs : List (Term sig)) :
    Not (Term.mkApps (.var v) as = Term.mkApps (.sym f) bs) := by
  intro h; have hh := congrArg Term.head h; rw [Term.head_mkApps, Term.head_mkApps] at hh; cases hh

/-- Variables of `mkApps h args` equal `h.vars ++ (args.map vars).flatten`. -/
theorem Term.vars_mkApps {sig : Sig} (h : Term sig) (args : List (Term sig)) :
    (Term.mkApps h args).vars = h.vars ++ (args.map Term.vars).flatten := by
  induction args generalizing h with
  | nil => simp [Term.mkApps]
  | cons a as ih =>
    simp only [Term.mkApps_cons, List.map_cons, List.flatten_cons]
    rw [ih (.app h a)]; simp [Term.vars, List.append_assoc]

/-- Unique intrinsic type inference for applicative terms (Definition 2.5). -/
def Term.typeOf? {sig : Sig} : Term sig -> Option (SType sig.SortId)
  | .var v => some v.2
  | .sym f => some (sig.symType f)
  | .app s t =>
    match s.typeOf?, t.typeOf? with
    | some (.arr a b), some a' => if a = a' then some b else none
    | _, _ => none

/-- Typing judgment `s : ty`. -/
def HasType {sig : Sig} (s : Term sig) (ty : SType sig.SortId) : Prop := s.typeOf? = some ty

/-- Well-typedness predicate. -/
def WellTyped {sig : Sig} (s : Term sig) : Prop := Exists fun ty => HasType s ty

/-- Typing is unique. -/
theorem HasType.unique {sig : Sig} {s : Term sig} {ty1 ty2 : SType sig.SortId}
    (h1 : HasType s ty1) (h2 : HasType s ty2) : ty1 = ty2 := Option.some.inj (h1.symm.trans h2)

/-- Typing rule for applications. -/
theorem HasType.app {sig : Sig} {s t : Term sig} {a b : SType sig.SortId}
    (hs : HasType s (.arr a b)) (ht : HasType t a) : HasType (.app s t) b := by
  unfold HasType at *; simp [Term.typeOf?, hs, ht]

/-- Typing inversion for applications. -/
theorem HasType.app_inv {sig : Sig} {s t : Term sig} {b : SType sig.SortId}
    (h : HasType (.app s t) b) : Exists fun a => HasType s (.arr a b) /\ HasType t a := by
  unfold HasType at h; simp only [Term.typeOf?] at h
  cases hs : s.typeOf? with
  | none => rw [hs] at h; cases h
  | some tyS =>
    rw [hs] at h
    cases ht : t.typeOf? with
    | none => rw [ht] at h; cases tyS <;> cases h
    | some tyT =>
      rw [ht] at h
      cases tyS with
      | base _ => cases h
      | arr a c =>
        by_cases heq : a = tyT
        . subst heq
          simp only [ite_true] at h
          cases Option.some.inj h
          exact Exists.intro a (And.intro hs ht)
        . simp only [heq, ite_false] at h; cases h

/-- Typing characterization of `mkApps h args`. -/
theorem HasType.mkApps_iff {sig : Sig} :
    forall {h : Term sig} {args : List (Term sig)} {ty : SType sig.SortId},
      HasType (Term.mkApps h args) ty <->
        Exists fun argTys : List (SType sig.SortId) =>
          Exists fun hlen : argTys.length = args.length =>
            HasType h (argTys.foldr SType.arr ty) /\
            forall i (hi : i < args.length),
              HasType (args[i]'hi) (argTys[i]'(by rw [hlen]; exact hi))
  | h, [], ty =>
    Iff.intro
      (fun ht => Exists.intro [] (Exists.intro rfl
        (And.intro ht (fun i hi => False.elim (Nat.not_lt_zero i hi)))))
      (fun hex => match hex with
        | Exists.intro [] (Exists.intro _ (And.intro ht _)) => ht
        | Exists.intro (_ :: _) (Exists.intro hl _) => nomatch hl)
  | h, a :: as, ty => by
    simp only [Term.mkApps_cons]; rw [HasType.mkApps_iff]
    constructor
    . intro hex
      match hex with
      | Exists.intro restTys (Exists.intro hlen (And.intro happ hrest)) =>
        match HasType.app_inv happ with
        | Exists.intro aTy (And.intro hs ha) =>
          refine Exists.intro (aTy :: restTys) (Exists.intro (congrArg Nat.succ hlen) (And.intro hs ?_))
          intro i hi
          cases i with | zero => exact ha | succ k => exact hrest k (Nat.lt_of_succ_lt_succ hi)
    . intro hex
      match hex with
      | Exists.intro [] (Exists.intro hl _) => cases hl
      | Exists.intro (aTy :: restTys) (Exists.intro hlen (And.intro hs hall)) =>
        have ha : HasType a aTy := hall 0 (Nat.zero_lt_succ _)
        refine Exists.intro restTys (Exists.intro (Nat.succ.inj hlen) (And.intro (HasType.app hs ha) ?_))
        intro i hi; exact hall (i + 1) (Nat.succ_lt_succ hi)

/-- A base-typed term cannot be applied to an argument while remaining well-typed. -/
theorem HasType.not_app_of_base {sig : Sig} {s t : Term sig} {iota : sig.SortId} {ty : SType sig.SortId}
    (hs : HasType s (.base iota)) (happ : HasType (.app s t) ty) : False :=
  match HasType.app_inv happ with
  | Exists.intro _ (And.intro ha _) => nomatch HasType.unique hs ha

/-- Strict applicative subterm relation (Definition 2.6; `s1` is NOT a subterm of `s1 s2`). -/
def StrictSubterm {sig : Sig} : Term sig -> Term sig -> Prop
  | .var _, _ => False
  | .sym _, _ => False
  | .app s1 s2, t => StrictSubterm s1 t \/ (s2 = t \/ StrictSubterm s2 t)

/-- Reflexive applicative subterm relation (Definition 2.6). -/
def Subterm {sig : Sig} (s t : Term sig) : Prop := s = t \/ StrictSubterm s t

/-- Computable list of strict applicative subterms of `s`. -/
def Term.strictSubterms {sig : Sig} : Term sig -> List (Term sig)
  | .var _ => []
  | .sym _ => []
  | .app s1 s2 => s1.strictSubterms ++ (s2 :: s2.strictSubterms)

/-- Computable list of all applicative subterms of `s`. -/
def Term.subterms {sig : Sig} (s : Term sig) : List (Term sig) := s :: s.strictSubterms

/-- Membership in `strictSubterms` coincides with `StrictSubterm`. -/
theorem mem_strictSubterms_iff {sig : Sig} :
    forall {s t : Term sig}, Membership.mem s.strictSubterms t <-> StrictSubterm s t
  | .var _, _ => by simp [Term.strictSubterms, StrictSubterm]
  | .sym _, _ => by simp [Term.strictSubterms, StrictSubterm]
  | .app s1 s2, t => by
    simp only [Term.strictSubterms, StrictSubterm, List.mem_append, List.mem_cons]
    rw [mem_strictSubterms_iff (s := s1), mem_strictSubterms_iff (s := s2)]
    exact Iff.intro
      (fun h => match h with
        | Or.inl h1 => Or.inl h1
        | Or.inr (Or.inl e) => Or.inr (Or.inl e.symm)
        | Or.inr (Or.inr h2) => Or.inr (Or.inr h2))
      (fun h => match h with
        | Or.inl h1 => Or.inl h1
        | Or.inr (Or.inl e) => Or.inr (Or.inl e.symm)
        | Or.inr (Or.inr h2) => Or.inr (Or.inr h2))

/-- Membership in `subterms` coincides with `Subterm`. -/
theorem mem_subterms_iff {sig : Sig} {s t : Term sig} : Membership.mem s.subterms t <-> Subterm s t := by
  simp only [Term.subterms, Subterm, List.mem_cons, mem_strictSubterms_iff]
  exact Iff.intro
    (fun h => match h with | Or.inl e => Or.inl e.symm | Or.inr hs => Or.inr hs)
    (fun h => match h with | Or.inl e => Or.inl e.symm | Or.inr hs => Or.inr hs)

/-- Length of `subterms` is bounded by `Term.size`. -/
theorem subterms_length_le_size {sig : Sig} : forall s : Term sig, s.subterms.length <= s.size
  | .var _ => Nat.le_refl 1
  | .sym _ => Nat.le_refl 1
  | .app s1 s2 => by
    have h1 := subterms_length_le_size s1
    have h2 := subterms_length_le_size s2
    simp only [Term.subterms, List.length_cons] at h1 h2
    simp only [Term.subterms, Term.strictSubterms, Term.size, List.length_cons, List.length_append]
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.le_trans (Nat.le_succ _) h1) h2)

/-- Strict subterms have strictly smaller `Term.size`. -/
theorem StrictSubterm.size_lt {sig : Sig} : forall {s t : Term sig}, StrictSubterm s t -> t.size < s.size
  | .var _, _, h => False.elim h
  | .sym _, _, h => False.elim h
  | .app s1 s2, _, Or.inl h1 =>
    Nat.lt_trans (StrictSubterm.size_lt h1) (Nat.lt_succ_of_le (Nat.le_add_right s1.size s2.size))
  | .app s1 s2, _, Or.inr (Or.inl rfl) => Nat.lt_succ_of_le (Nat.le_add_left s2.size s1.size)
  | .app s1 s2, _, Or.inr (Or.inr h3) =>
    Nat.lt_trans (StrictSubterm.size_lt h3) (Nat.lt_succ_of_le (Nat.le_add_left s2.size s1.size))

/-- Transitivity of `StrictSubterm` followed by `Subterm`. -/
theorem StrictSubterm.trans_subterm {sig : Sig} :
    forall {s t u : Term sig}, StrictSubterm s t -> Subterm t u -> StrictSubterm s u
  | .var _, _, _, h, _ => False.elim h
  | .sym _, _, _, h, _ => False.elim h
  | .app _ _, _, _, Or.inl h1, htu => Or.inl (StrictSubterm.trans_subterm h1 htu)
  | .app _ _, _, _, Or.inr (Or.inl rfl), htu => Or.inr htu
  | .app _ _, _, _, Or.inr (Or.inr h3), htu => Or.inr (Or.inr (StrictSubterm.trans_subterm h3 htu))

/-- Transitivity of `Subterm`. -/
theorem Subterm.trans {sig : Sig} {s t u : Term sig} (h1 : Subterm s t) (h2 : Subterm t u) :
    Subterm s u :=
  match h1 with
  | Or.inl e => by subst e; exact h2
  | Or.inr hs => Or.inr (StrictSubterm.trans_subterm hs h2)

/-- Strict subterms of `mkApps h args`. -/
theorem strictSubterm_mkApps_iff {sig : Sig} :
    forall {h : Term sig} {args : List (Term sig)} {t : Term sig},
      StrictSubterm (Term.mkApps h args) t <->
        StrictSubterm h t \/ Exists fun a => Membership.mem args a /\ Subterm a t
  | _, [], _ => by simp [Term.mkApps]
  | h, a :: as, t => by
    simp only [Term.mkApps_cons]; rw [strictSubterm_mkApps_iff (h := .app h a)]
    simp only [StrictSubterm, Subterm]
    exact Iff.intro
      (fun hd => match hd with
        | Or.inl (Or.inl hs) => Or.inl hs
        | Or.inl (Or.inr ha) => Or.inr (Exists.intro a (And.intro (List.mem_cons_self ..) ha))
        | Or.inr (Exists.intro b (And.intro hm hb)) =>
          Or.inr (Exists.intro b (And.intro (List.mem_cons_of_mem a hm) hb)))
      (fun hd => match hd with
        | Or.inl hs => Or.inl (Or.inl hs)
        | Or.inr (Exists.intro b (And.intro hm hb)) =>
          match List.mem_cons.mp hm with
          | Or.inl e => by subst e; exact Or.inl (Or.inr hb)
          | Or.inr hms => Or.inr (Exists.intro b (And.intro hms hb)))

/-- Well-typedness propagates to applicative subterms. -/
theorem WellTyped.of_subterm {sig : Sig} :
    forall {s t : Term sig}, WellTyped s -> Subterm s t -> WellTyped t
  | _, _, hs, Or.inl rfl => hs
  | .var _, _, _, Or.inr h => False.elim h
  | .sym _, _, _, Or.inr h => False.elim h
  | .app _ _, _, Exists.intro ty hty, Or.inr h =>
    match HasType.app_inv hty with
    | Exists.intro a (And.intro h1 h2) =>
      match h with
      | Or.inl hs1 => WellTyped.of_subterm (Exists.intro (.arr a ty) h1) (Or.inr hs1)
      | Or.inr hs2 => WellTyped.of_subterm (Exists.intro a h2) hs2

/-- Variables of a subterm belong to the parent term's variable list. -/
theorem mem_vars_of_subterm {sig : Sig} :
    forall {s t : Term sig}, Subterm s t -> forall {v : Var sig}, Membership.mem t.vars v -> Membership.mem s.vars v
  | _, _, Or.inl rfl, _, hv => hv
  | .var _, _, Or.inr h, _, _ => False.elim h
  | .sym _, _, Or.inr h, _, _ => False.elim h
  | .app _ s2, _, Or.inr (Or.inl h1), _, hv =>
    List.mem_append_left s2.vars (mem_vars_of_subterm (Or.inr h1) hv)
  | .app s1 _, _, Or.inr (Or.inr h2), _, hv =>
    List.mem_append_right s1.vars (mem_vars_of_subterm h2 hv)

/-- Substitutions map typed variables to terms. -/
abbrev Subst (sig : Sig) : Type := Var sig -> Term sig

/-- Identity substitution. -/
def Subst.id (sig : Sig) : Subst sig := fun v => .var v

/-- A substitution is type-preserving if `g v : v.2` for every variable `v`. -/
def TypedSubst {sig : Sig} (g : Subst sig) : Prop := forall v : Var sig, HasType (g v) v.2

/-- The identity substitution is type-preserving. -/
theorem typedSubst_id (sig : Sig) : TypedSubst (Subst.id sig) := fun _ => rfl

/-- Applies substitution `g` to a term. -/
def Term.subst {sig : Sig} (g : Subst sig) : Term sig -> Term sig
  | .var v => g v
  | .sym f => .sym f
  | .app s t => .app (s.subst g) (t.subst g)

/-- Identity substitution fixes every term. -/
theorem Term.subst_id {sig : Sig} : forall s : Term sig, s.subst (Subst.id sig) = s
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp [Term.subst, Term.subst_id s, Term.subst_id t]

/-- Substitution distributes over `mkApps`. -/
theorem Term.subst_mkApps {sig : Sig} (g : Subst sig) (h : Term sig) (args : List (Term sig)) :
    (Term.mkApps h args).subst g = Term.mkApps (h.subst g) (args.map (Term.subst g)) := by
  induction args generalizing h with | nil => rfl | cons a as ih => exact ih (.app h a)

/-- Substitution depends only on the values of `g` on `s.vars`. -/
theorem Term.subst_congr {sig : Sig} {g1 g2 : Subst sig} :
    forall {s : Term sig}, (forall v, Membership.mem s.vars v -> g1 v = g2 v) -> s.subst g1 = s.subst g2
  | .var v, h => h v (List.mem_cons_self ..)
  | .sym _, _ => rfl
  | .app s t, h => by
    simp only [Term.subst]
    rw [Term.subst_congr (fun v hv => h v (List.mem_append_left t.vars hv)),
      Term.subst_congr (fun v hv => h v (List.mem_append_right s.vars hv))]

/-- Ground terms are invariant under any substitution. -/
theorem Term.subst_of_ground {sig : Sig} {s : Term sig} (hg : s.vars = []) (g : Subst sig) :
    s.subst g = s :=
  (Term.subst_congr (g2 := Subst.id sig)
    (fun v hv => by rw [hg] at hv; exact False.elim (List.not_mem_nil hv))).trans (Term.subst_id s)

/-- Composition of substitutions. -/
theorem Term.subst_comp {sig : Sig} (g1 g2 : Subst sig) :
    forall s : Term sig, (s.subst g1).subst g2 = s.subst (fun v => (g1 v).subst g2)
  | .var _ => rfl
  | .sym _ => rfl
  | .app s t => by simp [Term.subst, Term.subst_comp g1 g2 s, Term.subst_comp g1 g2 t]

/-- Type-preserving substitutions preserve `HasType`. -/
theorem HasType.subst {sig : Sig} {g : Subst sig} (hg : TypedSubst g) :
    forall {s : Term sig} {ty : SType sig.SortId}, HasType s ty -> HasType (s.subst g) ty
  | .var v, _, h => by rw [<- Option.some.inj h]; exact hg v
  | .sym _, _, h => h
  | .app _ _, _, h =>
    match HasType.app_inv h with
    | Exists.intro _ (And.intro h1 h2) => HasType.app (HasType.subst hg h1) (HasType.subst hg h2)

/-- Strict subterm preservation under substitutions. -/
theorem StrictSubterm.subst {sig : Sig} (g : Subst sig) :
    forall {s t : Term sig}, StrictSubterm s t -> StrictSubterm (s.subst g) (t.subst g)
  | .var _, _, h => False.elim h
  | .sym _, _, h => False.elim h
  | .app _ _, _, Or.inl h1 => Or.inl (StrictSubterm.subst g h1)
  | .app _ _, _, Or.inr (Or.inl rfl) => Or.inr (Or.inl rfl)
  | .app _ _, _, Or.inr (Or.inr h2) => Or.inr (Or.inr (StrictSubterm.subst g h2))

/-- Subterm preservation under substitutions. -/
theorem Subterm.subst {sig : Sig} (g : Subst sig) {s t : Term sig} (h : Subterm s t) :
    Subterm (s.subst g) (t.subst g) :=
  match h with
  | Or.inl e => by subst e; exact Or.inl rfl
  | Or.inr hs => Or.inr (StrictSubterm.subst g hs)

/-- Decomposition of strict subterms of `s.subst g`. -/
theorem strictSubterm_subst_cases {sig : Sig} {g : Subst sig} :
    forall {s u : Term sig}, StrictSubterm (s.subst g) u ->
      (Exists fun v => Membership.mem s.vars v /\ Subterm (g v) u) \/
      (Exists fun s' => StrictSubterm s s' /\ Not (Exists fun v => s' = .var v) /\ u = s'.subst g)
  | .var v, u, h => Or.inl (Exists.intro v (And.intro (List.mem_cons_self ..) (Or.inr h)))
  | .sym _, _, h => False.elim h
  | .app s1 s2, u, Or.inl h1 =>
    match strictSubterm_subst_cases h1 with
    | Or.inl (Exists.intro v (And.intro hv hu)) =>
      Or.inl (Exists.intro v (And.intro (List.mem_append_left s2.vars hv) hu))
    | Or.inr (Exists.intro s' (And.intro hs' hr)) =>
      Or.inr (Exists.intro s' (And.intro (Or.inl hs') hr))
  | .app s1 s2, u, Or.inr (Or.inl heq) => by
    cases s2 with
    | var v =>
      exact Or.inl (Exists.intro v (And.intro
        (List.mem_append_right s1.vars (List.mem_cons_self ..)) (Or.inl heq)))
    | sym c =>
      exact Or.inr (Exists.intro (.sym c) (And.intro (Or.inr (Or.inl rfl))
        (And.intro (fun h => match h with | Exists.intro _ hc => nomatch hc) heq.symm)))
    | app a b =>
      exact Or.inr (Exists.intro (.app a b) (And.intro (Or.inr (Or.inl rfl))
        (And.intro (fun h => match h with | Exists.intro _ hc => nomatch hc) heq.symm)))
  | .app s1 s2, u, Or.inr (Or.inr h3) =>
    match strictSubterm_subst_cases h3 with
    | Or.inl (Exists.intro v (And.intro hv hu)) =>
      Or.inl (Exists.intro v (And.intro (List.mem_append_right s1.vars hv) hu))
    | Or.inr (Exists.intro s' (And.intro hs' hr)) =>
      Or.inr (Exists.intro s' (And.intro (Or.inr (Or.inr hs')) hr))

/-- Decomposition of subterms of `s.subst g`. -/
theorem subterm_subst_cases {sig : Sig} {g : Subst sig} {s u : Term sig}
    (h : Subterm (s.subst g) u) :
    (Exists fun v => Membership.mem s.vars v /\ Subterm (g v) u) \/
    (Exists fun s' => Subterm s s' /\ Not (Exists fun v => s' = .var v) /\ u = s'.subst g) := by
  cases h with
  | inl heq =>
    cases s with
    | var v => exact Or.inl (Exists.intro v (And.intro (List.mem_cons_self ..) (Or.inl heq)))
    | sym f =>
      exact Or.inr (Exists.intro (.sym f) (And.intro (Or.inl rfl)
        (And.intro (fun h => match h with | Exists.intro _ hc => nomatch hc) heq.symm)))
    | app s1 s2 =>
      exact Or.inr (Exists.intro (.app s1 s2) (And.intro (Or.inl rfl)
        (And.intro (fun h => match h with | Exists.intro _ hc => nomatch hc) heq.symm)))
  | inr hs =>
    match strictSubterm_subst_cases hs with
    | Or.inl hex => exact Or.inl hex
    | Or.inr (Exists.intro s' (And.intro hs' hr)) =>
      exact Or.inr (Exists.intro s' (And.intro (Or.inr hs') hr))

/-! ## Section 3: Patterns, Data Terms, Rules, Rewriting, and Cons-Freeness -/

/-- Patterns (Definition 2.11): variables or base-typed fully applied constructor terms of patterns. -/
inductive IsPattern {sig : Sig} : Term sig -> Prop where
  | var (v : Var sig) : IsPattern (.var v)
  | ctor (c : sig.Sym) (args : List (Term sig)) (iota : sig.SortId)
      (hc : sig.isCtor c = true)
      (hty : HasType (Term.mkApps (.sym c) args) (.base iota))
      (hargs : forall a, Membership.mem args a -> IsPattern a) :
      IsPattern (Term.mkApps (.sym c) args)

/-- Data terms (Definition 2.11) are ground patterns. -/
def IsData {sig : Sig} (t : Term sig) : Prop := IsPattern t /\ t.vars = []

/-- Basic terms (Definition 2.11) are base-typed applications of a defined symbol to data terms. -/
def IsBasic {sig : Sig} (t : Term sig) : Prop :=
  Exists fun f : sig.Sym => Exists fun args : List (Term sig) => Exists fun iota : sig.SortId =>
    sig.isCtor f = false /\ t = Term.mkApps (.sym f) args /\ HasType t (.base iota) /\
    forall a, Membership.mem args a -> IsData a

/-- Every data term has a base sort. -/
theorem IsData.base_type {sig : Sig} {d : Term sig} (hd : IsData d) :
    Exists fun iota => HasType d (.base iota) :=
  match hd.1 with
  | .var _ => False.elim (nomatch hd.2)
  | .ctor _ _ iota _ hty _ => Exists.intro iota hty

/-- Every data term is well-typed. -/
theorem IsData.wellTyped {sig : Sig} {d : Term sig} (hd : IsData d) : WellTyped d :=
  match hd.base_type with | Exists.intro iota h => Exists.intro (.base iota) h

/-- Every variable occurring in a pattern is an applicative subterm of that pattern. -/
theorem IsPattern.subterm_of_mem_vars {sig : Sig} {p : Term sig} (hp : IsPattern p) :
    forall {v : Var sig}, Membership.mem p.vars v -> Subterm p (.var v) := by
  induction hp with
  | var _ =>
    intro v hv
    cases List.mem_cons.mp hv with
    | inl e => subst e; exact Or.inl rfl
    | inr h => exact False.elim (List.not_mem_nil h)
  | ctor c args _ _ _ _ ih =>
    intro v hv
    rw [Term.vars_mkApps] at hv; simp only [Term.vars, List.nil_append] at hv
    match List.mem_flatten.mp hv with
    | Exists.intro vs (And.intro hvs hmem) =>
      match List.mem_map.mp hvs with
      | Exists.intro a (And.intro ha heq) =>
        exact Or.inr (strictSubterm_mkApps_iff.mpr
          (Or.inr (Exists.intro a (And.intro ha (ih a ha (by rw [heq]; exact hmem))))))

/-- If `v` occurs in pattern `p`, then `g v` is a subterm of `p.subst g`. -/
theorem IsPattern.subterm_subst_var {sig : Sig} {p : Term sig} (hp : IsPattern p)
    (g : Subst sig) {v : Var sig} (hv : Membership.mem p.vars v) : Subterm (p.subst g) (g v) :=
  Subterm.subst g (hp.subterm_of_mem_vars hv)

/-- Every subterm of a pattern is a pattern. -/
theorem IsPattern.of_subterm {sig : Sig} {p : Term sig} (hp : IsPattern p) :
    forall {u : Term sig}, Subterm p u -> IsPattern u := by
  induction hp with
  | var w => intro u hu; cases hu with | inl e => subst e; exact IsPattern.var w | inr h => exact False.elim h
  | ctor c args iota hc hty hargs ih =>
    intro u hu
    cases hu with
    | inl e => subst e; exact IsPattern.ctor c args iota hc hty hargs
    | inr hs =>
      cases strictSubterm_mkApps_iff.mp hs with
      | inl hsym => exact False.elim hsym
      | inr hex => match hex with | Exists.intro a (And.intro ha hsub) => exact ih a ha hsub

/-- Every subterm of a data term is a data term. -/
theorem IsData.of_subterm {sig : Sig} {d u : Term sig} (hd : IsData d) (hsub : Subterm d u) :
    IsData u := by
  refine And.intro (hd.1.of_subterm hsub) ?_
  cases hv : u.vars with
  | nil => rfl
  | cons v _ =>
    have hvd : Membership.mem d.vars v :=
      mem_vars_of_subterm hsub (by rw [hv]; exact List.mem_cons_self ..)
    rw [hd.2] at hvd; exact False.elim (List.not_mem_nil hvd)

/-- Every argument `a` of a ground `mkApps h args` term is ground. -/
theorem vars_nil_of_mem_args_ground {sig : Sig} {h : Term sig} {args : List (Term sig)}
    (hg : (Term.mkApps h args).vars = []) {a : Term sig} (ha : Membership.mem args a) : a.vars = [] := by
  cases hv : a.vars with
  | nil => rfl
  | cons v _ =>
    have hvm : Membership.mem (Term.mkApps h args).vars v := by
      rw [Term.vars_mkApps]
      exact List.mem_append_right _ (List.mem_flatten.mpr (Exists.intro a.vars
        (And.intro (List.mem_map.mpr (Exists.intro a (And.intro ha rfl)))
          (by rw [hv]; exact List.mem_cons_self ..))))
    rw [hg] at hvm; exact False.elim (List.not_mem_nil hvm)

/-- A rewrite rule `lhs -> rhs` (Definition 2.7). -/
structure Rule (sig : Sig) where
  -- Left-hand side.
  lhs : Term sig
  -- Right-hand side.
  rhs : Term sig
  deriving DecidableEq

/-- A set (predicate) of rewrite rules over `sig`. -/
abbrev RuleSet (sig : Sig) : Type := Rule sig -> Prop

/-- A rule is well-formed (Definition 2.7) if `lhs` and `rhs` share a type and
every variable in `rhs` occurs in `lhs`. -/
def Rule.Valid {sig : Sig} (rl : Rule sig) : Prop :=
  (Exists fun ty => HasType rl.lhs ty /\ HasType rl.rhs ty) /\
  (forall v, Membership.mem rl.rhs.vars v -> Membership.mem rl.lhs.vars v)

/-- A rule is a constructor rule (Definition 2.12). -/
def Rule.IsCtorRule {sig : Sig} (rl : Rule sig) : Prop :=
  Exists fun f : sig.Sym => Exists fun pats : List (Term sig) =>
    sig.isCtor f = false /\ rl.lhs = Term.mkApps (.sym f) pats /\
    forall p, Membership.mem pats p -> IsPattern p

/-- A rule is left-linear if no variable occurs more than once in `lhs`. -/
def Rule.IsLeftLinear {sig : Sig} (rl : Rule sig) : Prop := NoDup rl.lhs.vars

/-- A term has a constructor head if it equals `c t_1 ... t_m` with `c` a constructor. -/
def HasCtorHead {sig : Sig} (t : Term sig) : Prop :=
  Exists fun c : sig.Sym => Exists fun args : List (Term sig) =>
    sig.isCtor c = true /\ t = Term.mkApps (.sym c) args

/-- A rule is cons-free (Definition 3.1). -/
def Rule.IsConsFree {sig : Sig} (rl : Rule sig) : Prop :=
  forall s, Subterm rl.rhs s -> HasCtorHead s -> IsData s \/ StrictSubterm rl.lhs s

/-- A valid left-linear cons-free constructor ATRS rule set. -/
def ValidConsFreeATRS {sig : Sig} (R : RuleSet sig) : Prop :=
  forall rl, R rl -> rl.Valid /\ rl.IsCtorRule /\ rl.IsLeftLinear /\ rl.IsConsFree

/-- One-step applicative rewriting relation (Definition 2.7), anchored as an `ARS`. -/
inductive Step {sig : Sig} (R : RuleSet sig) : ARS (Term sig) where
  | rule {rl : Rule sig} (hrl : R rl) (g : Subst sig) (hg : TypedSubst g) :
      Step R (rl.lhs.subst g) (rl.rhs.subst g)
  | appL {s s' t : Term sig} : Step R s s' -> Step R (.app s t) (.app s' t)
  | appR {s t t' : Term sig} : Step R t t' -> Step R (.app s t) (.app s t')

/-- A finite ATRS packaged with its explicit rule list. -/
structure FinATRS (sig : Sig) where
  -- Explicit finite list of rewrite rules.
  rules : List (Rule sig)

/-- Rule-set predicate induced by a finite ATRS. -/
def FinATRS.toRuleSet {sig : Sig} (A : FinATRS sig) : RuleSet sig := fun rl => Membership.mem A.rules rl

/-- Maximum type order over an explicit finite symbol list. -/
def Sig.orderOfSyms {sig : Sig} (syms : List sig.Sym) : Nat :=
  syms.foldl (fun acc f => Nat.max acc (sig.symType f).order) 0

/-- Every symbol in `syms` has order `<= Sig.orderOfSyms syms`. -/
theorem Sig.order_le_orderOfSyms {sig : Sig} :
    forall {syms : List sig.Sym} {f : sig.Sym},
      Membership.mem syms f -> (sig.symType f).order <= Sig.orderOfSyms syms := by
  have hgen : forall (syms : List sig.Sym) (acc : Nat),
      acc <= syms.foldl (fun a g => Nat.max a (sig.symType g).order) acc /\
      forall f, Membership.mem syms f ->
        (sig.symType f).order <= syms.foldl (fun a g => Nat.max a (sig.symType g).order) acc := by
    intro syms
    induction syms with
    | nil => intro acc; exact And.intro (Nat.le_refl _) (fun _ h => False.elim (List.not_mem_nil h))
    | cons g gs ih =>
      intro acc
      have hrec := ih (Nat.max acc (sig.symType g).order)
      refine And.intro (Nat.le_trans (Nat.le_max_left _ _) hrec.1) (fun f hf => ?_)
      cases List.mem_cons.mp hf with
      | inl e => subst e; exact Nat.le_trans (Nat.le_max_right _ _) hrec.1
      | inr hm => exact hrec.2 f hm
  intro syms f hf; exact (hgen syms 0).2 f hf

/-- Subject reduction: `Step R` preserves `HasType`. -/
theorem Step.preserves_type {sig : Sig} {R : RuleSet sig} (hv : forall rl, R rl -> rl.Valid) :
    forall {s t : Term sig} {ty : SType sig.SortId}, Step R s t -> HasType s ty -> HasType t ty
  | _, _, _, .rule hrl g hg, hty =>
    match (hv _ hrl).1 with
    | Exists.intro _ (And.intro hl hr) => by
      have heq := HasType.unique (HasType.subst hg hl) hty; subst heq; exact HasType.subst hg hr
  | _, _, _, .appL hst, hty =>
    match HasType.app_inv hty with
    | Exists.intro _ (And.intro h1 h2) => HasType.app (Step.preserves_type hv hst h1) h2
  | _, _, _, .appR hst, hty =>
    match HasType.app_inv hty with
    | Exists.intro _ (And.intro h1 h2) => HasType.app h1 (Step.preserves_type hv hst h2)

/-- `RedStar (Step R)` preserves `HasType`. -/
theorem RedStar.preserves_type {sig : Sig} {R : RuleSet sig} (hv : forall rl, R rl -> rl.Valid)
    {s t : Term sig} {ty : SType sig.SortId} (hr : RedStar (Step R) s t) (ht : HasType s ty) :
    HasType t ty := by
  induction hr with | refl => exact ht | tail _ hs ih => exact Step.preserves_type hv hs ih

/-- Left congruence of `Step R` under `mkApps`. -/
theorem Step.mkApps_left {sig : Sig} {R : RuleSet sig} {s s' : Term sig} (h : Step R s s')
    (args : List (Term sig)) : Step R (Term.mkApps s args) (Term.mkApps s' args) := by
  induction args generalizing s s' with | nil => exact h | cons _ _ ih => exact ih (Step.appL h)

/-- Left congruence of `RedStar (Step R)` under `app`. -/
theorem RedStar.appL {sig : Sig} {R : RuleSet sig} {s s' : Term sig} (t : Term sig)
    (h : RedStar (Step R) s s') : RedStar (Step R) (.app s t) (.app s' t) := by
  induction h with | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.tail ih (Step.appL hs)

/-- Right congruence of `RedStar (Step R)` under `app`. -/
theorem RedStar.appR {sig : Sig} {R : RuleSet sig} (s : Term sig) {t t' : Term sig}
    (h : RedStar (Step R) t t') : RedStar (Step R) (.app s t) (.app s t') := by
  induction h with | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.tail ih (Step.appR hs)

/-- Left congruence of `RedStar (Step R)` under `mkApps`. -/
theorem RedStar.mkApps_left {sig : Sig} {R : RuleSet sig} {s s' : Term sig}
    (h : RedStar (Step R) s s') (args : List (Term sig)) :
    RedStar (Step R) (Term.mkApps s args) (Term.mkApps s' args) := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.tail ih (Step.mkApps_left hs args)

/-- Pointwise argument congruence of `RedStar (Step R)` under `mkApps`. -/
theorem RedStar.mkApps_args {sig : Sig} {R : RuleSet sig} :
    forall {h : Term sig} {as bs : List (Term sig)} (hlen : as.length = bs.length),
      (forall i (hi : i < as.length),
        RedStar (Step R) (as[i]'hi) (bs[i]'(by rw [<- hlen]; exact hi))) ->
      RedStar (Step R) (Term.mkApps h as) (Term.mkApps h bs)
  | h, [], [], _, _ => RedStar.refl h
  | _, [], _ :: _, hlen, _ => False.elim (nomatch hlen)
  | _, _ :: _, [], hlen, _ => False.elim (nomatch hlen)
  | h, _ :: as, _ :: _, hlen, hargs =>
    RedStar.trans
      (RedStar.mkApps_left (RedStar.appR h (hargs 0 (Nat.zero_lt_succ _))) as)
      (RedStar.mkApps_args (Nat.succ.inj hlen) (fun i hi => hargs (i + 1) (Nat.succ_lt_succ hi)))

/-- Pointwise substitution congruence for `RedStar (Step R)`. -/
theorem RedStar.subst_pointwise {sig : Sig} {R : RuleSet sig} {g1 g2 : Subst sig} :
    forall {s : Term sig},
      (forall v, Membership.mem s.vars v -> RedStar (Step R) (g1 v) (g2 v)) ->
      RedStar (Step R) (s.subst g1) (s.subst g2)
  | .var v, h => h v (List.mem_cons_self ..)
  | .sym _, _ => RedStar.refl _
  | .app s1 s2, h =>
    RedStar.trans
      (RedStar.appL (s2.subst g1)
        (RedStar.subst_pointwise (fun v hv => h v (List.mem_append_left s2.vars hv))))
      (RedStar.appR (s1.subst g2)
        (RedStar.subst_pointwise (fun v hv => h v (List.mem_append_right s1.vars hv))))

/-- Reverse (snoc) induction principle for lists. -/
theorem list_reverse_rec {alpha : Type} {P : List alpha -> Prop}
    (hnil : P []) (hsnoc : forall xs x, P xs -> P (xs ++ [x])) : forall xs, P xs := by
  intro xs
  have h : forall ys : List alpha, P ys.reverse := by
    intro ys
    induction ys with
    | nil => exact hnil
    | cons y _ ih => rw [List.reverse_cons]; exact hsnoc _ y ih
  rw [<- List.reverse_reverse xs]
  exact h xs.reverse

/-- Unified spine inversion for `Step R (mkApps h args) t` when `h` is atomic (`h.args = []`):
either one argument steps (`ListStep`), or a rule fires at a head prefix of length `k <= args.length`. -/
theorem Step.mkApps_inv {sig : Sig} {R : RuleSet sig} {h : Term sig} (hAtom : h.args = []) :
    forall {args : List (Term sig)} {t : Term sig},
      Step R (Term.mkApps h args) t ->
      (Exists fun args' => ListStep (Step R) args args' /\ t = Term.mkApps h args') \/
      (Exists fun rl : Rule sig => Exists fun g : Subst sig => Exists fun k : Nat =>
        R rl /\ TypedSubst g /\ k <= args.length /\
        Term.mkApps h (args.take k) = rl.lhs.subst g /\
        t = Term.mkApps (rl.rhs.subst g) (args.drop k)) := by
  intro args
  refine list_reverse_rec (P := fun xs => forall {t : Term sig},
      Step R (Term.mkApps h xs) t ->
      (Exists fun args' => ListStep (Step R) xs args' /\ t = Term.mkApps h args') \/
      (Exists fun rl : Rule sig => Exists fun g : Subst sig => Exists fun k : Nat =>
        R rl /\ TypedSubst g /\ k <= xs.length /\
        Term.mkApps h (xs.take k) = rl.lhs.subst g /\
        t = Term.mkApps (rl.rhs.subst g) (xs.drop k))) ?_ ?_ args
  . intro t hstep
    generalize hs0 : Term.mkApps h [] = s0 at hstep
    cases hstep with
    | rule hrl g hg =>
      exact Or.inr (Exists.intro _ (Exists.intro g (Exists.intro 0
        (And.intro hrl (And.intro hg (And.intro (Nat.le_refl 0) (And.intro hs0 rfl)))))))
    | appL _ => rw [Term.mkApps_nil] at hs0; rw [hs0] at hAtom; simp [Term.args] at hAtom
    | appR _ => rw [Term.mkApps_nil] at hs0; rw [hs0] at hAtom; simp [Term.args] at hAtom
  . intro as a ih t hstep
    rw [Term.mkApps_concat] at hstep
    generalize hs0 : Term.app (Term.mkApps h as) a = s0 at hstep
    cases hstep with
    | rule hrl g hg =>
      exact Or.inr (Exists.intro _ (Exists.intro g (Exists.intro (as ++ [a]).length
        (And.intro hrl (And.intro hg (And.intro (Nat.le_refl _)
          (And.intro (by rw [List.take_length, Term.mkApps_concat]; exact hs0)
            (by rw [List.drop_length]; rfl))))))))
    | appL hl =>
      cases hs0
      cases ih hl with
      | inl hex =>
        match hex with
        | Exists.intro as' (And.intro hls heq) =>
          exact Or.inl (Exists.intro (as' ++ [a])
            (And.intro (ListStep.append_singleton a hls) (by rw [Term.mkApps_concat, heq])))
      | inr hex =>
        match hex with
        | Exists.intro rl (Exists.intro g (Exists.intro k (And.intro hrl (And.intro hg
            (And.intro hk (And.intro hlhs ht)))))) =>
          exact Or.inr (Exists.intro rl (Exists.intro g (Exists.intro k
            (And.intro hrl (And.intro hg (And.intro (Nat.le_trans hk (by simp))
              (And.intro (by rw [List.take_append_of_le_length hk]; exact hlhs)
                (by rw [List.drop_append_of_le_length hk, Term.mkApps_concat, <- ht]))))))))
    | appR hr =>
      cases hs0
      exact Or.inl (Exists.intro (as ++ [_])
        (And.intro (ListStep.append_right hr as) (Term.mkApps_concat h as _).symm))

/-- In a constructor ATRS, no rule LHS matches a constructor-headed or variable-headed term. -/
theorem Step.ctor_or_var_mkApps_inv {sig : Sig} {R : RuleSet sig}
    (hctor : forall rl, R rl -> rl.IsCtorRule)
    {h : Term sig} (hAtom : h.args = [])
    (hNotDef : forall f, h = .sym f -> sig.isCtor f = true)
    {args : List (Term sig)} {t : Term sig} (hst : Step R (Term.mkApps h args) t) :
    Exists fun args' => ListStep (Step R) args args' /\ t = Term.mkApps h args' := by
  cases Step.mkApps_inv hAtom hst with
  | inl hex => exact hex
  | inr hex =>
    match hex with
    | Exists.intro rl (Exists.intro g (Exists.intro k (And.intro hrl (And.intro _
        (And.intro _ (And.intro hlhs _)))))) =>
      match hctor rl hrl with
      | Exists.intro f (Exists.intro pats (And.intro hf (And.intro hl _))) =>
        have hhd := congrArg Term.head hlhs
        rw [hl, Term.subst_mkApps, Term.head_mkApps, Term.head_mkApps] at hhd
        simp only [Term.subst, Term.head] at hhd
        cases h with
        | var _ => cases hhd
        | app _ _ => simp [Term.args] at hAtom
        | sym c =>
          simp only [Term.head] at hhd
          cases hhd
          have hc := hNotDef f rfl
          rw [hf] at hc; cases hc

/-- Every data term is a normal form in any constructor ATRS. -/
theorem IsData.isNormalForm {sig : Sig} {R : RuleSet sig}
    (hctor : forall rl, R rl -> rl.IsCtorRule) :
    forall {d : Term sig}, IsData d -> IsNormalForm (Step R) d := by
  intro d hd
  cases hd with
  | intro hpat hvars =>
    revert hvars
    induction hpat with
    | var _ => intro hvars; cases hvars
    | ctor c args _ hc _ _ ih =>
      intro hvars t hstep
      match Step.ctor_or_var_mkApps_inv hctor rfl (fun f e => by cases e; exact hc) hstep with
      | Exists.intro _ (And.intro hls _) =>
        match hls.exists_step with
        | Exists.intro a (And.intro ha (Exists.intro b hb)) =>
          exact ih a ha (vars_nil_of_mem_args_ground hvars ha) b hb

/-! ## Section 4: `B`-Safety and First-Order Constructor Restriction (Lemmas 3.6 & 3.8) -/

/-- Valid data universe `B` for `R` (Definition 3.5). -/
structure ValidBSet {sig : Sig} (R : RuleSet sig) (B : Term sig -> Prop) : Prop where
  -- Every member of `B` is a data term.
  is_data : forall t, B t -> IsData t
  -- `B` is closed under applicative subterms.
  subterm_closed : forall t u, B t -> Subterm t u -> B u
  -- `B` contains all data subterms of rule right-hand sides.
  rhs_data : forall rl, R rl -> forall t, Subterm rl.rhs t -> IsData t -> B t

/-- `B`-safety predicate (Definition 3.5). -/
def IsBSafe {sig : Sig} (B : Term sig -> Prop) (s : Term sig) : Prop :=
  forall t, Subterm s t -> HasCtorHead t -> B t

/-- `B`-safety propagates to applicative subterms. -/
theorem IsBSafe.of_subterm {sig : Sig} {B : Term sig -> Prop} {s u : Term sig}
    (hs : IsBSafe B s) (hsub : Subterm s u) : IsBSafe B u :=
  fun t htu hch => hs t (Subterm.trans hsub htu) hch

/-- Every basic term with arguments in `B` is `B`-safe. -/
theorem IsBSafe.of_basic {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop} (hB : ValidBSet R B)
    {f : sig.Sym} {args : List (Term sig)} (hf : sig.isCtor f = false)
    (hargs : forall a, Membership.mem args a -> B a) : IsBSafe B (Term.mkApps (.sym f) args) := by
  intro t hsub hch
  cases hsub with
  | inl e =>
    subst e
    match hch with
    | Exists.intro c (Exists.intro cargs (And.intro hc heq)) =>
      have hfc := (Term.mkApps_sym_inj heq).1; subst hfc; rw [hf] at hc; cases hc
  | inr hs =>
    cases strictSubterm_mkApps_iff.mp hs with
    | inl hsym => exact False.elim hsym
    | inr hex =>
      match hex with
      | Exists.intro a (And.intro ha hsub_a) => exact hB.subterm_closed a t (hargs a ha) hsub_a

/-- **Lemma 3.6 (`B`-Safety Preservation, Kop & Simonsen 2017):**
In a cons-free constructor ATRS, one-step reduction preserves `B`-safety on well-typed terms. -/
theorem bSafe_preserved_step {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hR : ValidConsFreeATRS R) (hB : ValidBSet R B) :
    forall {s t : Term sig}, WellTyped s -> IsBSafe B s -> Step R s t -> IsBSafe B t := by
  have hrule_prefix : forall (rl : Rule sig) (hrl : R rl) (g : Subst sig) (hg : TypedSubst g)
      (extra : List (Term sig)),
      WellTyped (Term.mkApps (rl.lhs.subst g) extra) ->
      IsBSafe B (Term.mkApps (rl.lhs.subst g) extra) ->
      IsBSafe B (Term.mkApps (rl.rhs.subst g) extra) := by
    intro rl hrl g hg extra hwt_m hsafe_m
    have hAll := hR rl hrl
    have hvar_sub : forall v, Membership.mem rl.rhs.vars v -> Subterm (Term.mkApps (rl.lhs.subst g) extra) (g v) := by
      intro v hv
      have hvl := hAll.1.2 v hv
      match hAll.2.1 with
      | Exists.intro f (Exists.intro pats (And.intro _ (And.intro hlhs hpats))) =>
        rw [hlhs, Term.vars_mkApps] at hvl; simp only [Term.vars, List.nil_append] at hvl
        match List.mem_flatten.mp hvl with
        | Exists.intro vs (And.intro hvs hmem) =>
          match List.mem_map.mp hvs with
          | Exists.intro p (And.intro hp heq) =>
            have hsub_p := (hpats p hp).subterm_subst_var g (by rw [heq]; exact hmem)
            have hsub_l : StrictSubterm (rl.lhs.subst g) (g v) := by
              rw [hlhs, Term.subst_mkApps]
              exact strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro (p.subst g)
                (And.intro (List.mem_map.mpr (Exists.intro p (And.intro hp rfl))) hsub_p)))
            exact Or.inr (strictSubterm_mkApps_iff.mpr (Or.inl hsub_l))
    have hrhs_safe : IsBSafe B (rl.rhs.subst g) := by
      intro u hu hch
      cases subterm_subst_cases hu with
      | inl hex =>
        match hex with
        | Exists.intro v (And.intro hv hgv) => exact hsafe_m u (Subterm.trans (hvar_sub v hv) hgv) hch
      | inr hex =>
        match hex with
        | Exists.intro r' (And.intro hr' (And.intro hnv hu_eq)) =>
          cases hhd : r'.head with
          | var v =>
            have hr'_eq := Term.mkApps_head_args r'; rw [hhd] at hr'_eq
            cases hargs : r'.args with
            | nil => rw [hargs] at hr'_eq; exact False.elim (hnv (Exists.intro v hr'_eq.symm))
            | cons a as =>
              have hu_m : u = Term.mkApps (g v) (r'.args.map (Term.subst g)) := by
                have hs1 := congrArg (Term.subst g) hr'_eq.symm
                rw [Term.subst_mkApps] at hs1
                exact hu_eq.trans hs1
              have hgv_ch : HasCtorHead (g v) :=
                match hch with
                | Exists.intro c (Exists.intro cargs (And.intro hc hce)) => by
                  have h1 := congrArg Term.head (hce.symm.trans hu_m)
                  rw [Term.head_mkApps, Term.head_mkApps] at h1; simp only [Term.head] at h1
                  exact Exists.intro c (Exists.intro (g v).args
                    (And.intro hc (by have hm := Term.mkApps_head_args (g v); rw [<- h1] at hm; exact hm.symm)))
              have hvin : Membership.mem rl.rhs.vars v :=
                mem_vars_of_subterm hr'
                  (by rw [<- hr'_eq, Term.vars_mkApps]; exact List.mem_append_left _ (List.mem_cons_self ..))
              have hgv_base := (hB.is_data (g v) (hsafe_m (g v) (hvar_sub v hvin) hgv_ch)).base_type
              have hwt_r' : WellTyped r' :=
                match hAll.1.1 with | Exists.intro ty hty => WellTyped.of_subterm (Exists.intro ty hty.2) hr'
              match hwt_r', hgv_base with
              | Exists.intro tyr htyr, Exists.intro iota hiota =>
                have hty_u : HasType u tyr := by rw [hu_eq]; exact HasType.subst hg htyr
                rw [hu_m, hargs, List.map_cons, Term.mkApps_cons] at hty_u
                match HasType.mkApps_iff.mp hty_u with
                | Exists.intro _ (Exists.intro _ (And.intro happ _)) =>
                  exact False.elim (HasType.not_app_of_base hiota happ)
          | sym f =>
            have hr'_eq := Term.mkApps_head_args r'; rw [hhd] at hr'_eq
            have hu_m : u = Term.mkApps (.sym f) (r'.args.map (Term.subst g)) := by
              have hs1 := congrArg (Term.subst g) hr'_eq.symm
              rw [Term.subst_mkApps] at hs1
              exact hu_eq.trans hs1
            have hfc : sig.isCtor f = true :=
              match hch with
              | Exists.intro c (Exists.intro cargs (And.intro hc hce)) => by
                have e := (Term.mkApps_sym_inj (hce.symm.trans hu_m)).1; subst e; exact hc
            cases hAll.2.2.2 r' hr' (Exists.intro f (Exists.intro r'.args (And.intro hfc hr'_eq.symm))) with
            | inl hdata =>
              rw [hu_eq, Term.subst_of_ground hdata.2 g]; exact hB.rhs_data rl hrl r' hr' hdata
            | inr hstr =>
              exact hsafe_m u (Or.inr (strictSubterm_mkApps_iff.mpr
                (Or.inl (by rw [hu_eq]; exact StrictSubterm.subst g hstr)))) hch
          | app a b => exact False.elim (Term.head_not_app r' a b hhd)
    intro u hu hch
    cases hu with
    | inl e =>
      subst e
      cases extra with
      | nil => exact hrhs_safe _ (Or.inl rfl) hch
      | cons e es =>
        have hrhs_ch : HasCtorHead (rl.rhs.subst g) :=
          match hch with
          | Exists.intro c (Exists.intro _ (And.intro hc hce)) => by
            have h1 := congrArg Term.head hce
            rw [Term.head_mkApps, Term.head_mkApps] at h1; simp only [Term.head] at h1
            exact Exists.intro c (Exists.intro (rl.rhs.subst g).args
              (And.intro hc (by have hm := Term.mkApps_head_args (rl.rhs.subst g); rw [h1] at hm; exact hm.symm)))
        have hbase := (hB.is_data _ (hrhs_safe _ (Or.inl rfl) hrhs_ch)).base_type
        match hwt_m, hbase with
        | Exists.intro tym htym, Exists.intro iota hiota =>
          have hty2 := Step.preserves_type (fun r hr => (hR r hr).1)
            (Step.mkApps_left (Step.rule hrl g hg) (e :: es)) htym
          rw [Term.mkApps_cons] at hty2
          match HasType.mkApps_iff.mp hty2 with
          | Exists.intro _ (Exists.intro _ (And.intro happ _)) =>
            exact False.elim (HasType.not_app_of_base hiota happ)
    | inr hs =>
      cases strictSubterm_mkApps_iff.mp hs with
      | inl h1 => exact hrhs_safe u (Or.inr h1) hch
      | inr hex =>
        match hex with
        | Exists.intro e he => exact hsafe_m u (Or.inr (strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro e he)))) hch
  have hgen : forall {s t : Term sig}, Step R s t -> forall (extra : List (Term sig)),
      WellTyped (Term.mkApps s extra) -> IsBSafe B (Term.mkApps s extra) ->
      IsBSafe B (Term.mkApps t extra) := by
    intro s t hstep
    induction hstep with
    | rule hrl g hg => intro extra hwt hs; exact hrule_prefix _ hrl g hg extra hwt hs
    | appL _ ih => intro extra hwt hs; exact ih (_ :: extra) hwt hs
    | appR hst ih =>
      rename_i s1 s2 s2'
      intro extra hwt hs
      have hsub2 : Subterm (Term.mkApps (.app s1 s2) extra) s2 :=
        Or.inr (strictSubterm_mkApps_iff.mpr (Or.inl (Or.inr (Or.inl rfl))))
      have hs2' := ih [] (WellTyped.of_subterm hwt hsub2) (hs.of_subterm hsub2)
      intro u hu hch
      cases hu with
      | inl e =>
        subst e
        have hch_orig : HasCtorHead (Term.mkApps (.app s1 s2) extra) :=
          match hch with
          | Exists.intro c (Exists.intro _ (And.intro hc hce)) => by
            have h1 := congrArg Term.head hce
            rw [Term.head_mkApps, Term.head_mkApps] at h1; simp only [Term.head] at h1
            have h2 : (Term.mkApps (.app s1 s2) extra).head = .sym c := by rw [Term.head_mkApps]; exact h1
            exact Exists.intro c (Exists.intro (Term.mkApps (.app s1 s2) extra).args
              (And.intro hc (by
                have hm := Term.mkApps_head_args (Term.mkApps (.app s1 s2) extra)
                rw [h2] at hm; exact hm.symm)))
        have hnf := (hB.is_data _ (hs _ (Or.inl rfl) hch_orig)).isNormalForm (fun r hr => (hR r hr).2.1)
        exact False.elim (hnf _ (Step.mkApps_left (Step.appR hst) extra))
      | inr hstr =>
        cases strictSubterm_mkApps_iff.mp hstr with
        | inl h0 =>
          cases h0 with
          | inl hs1 => exact hs u (Or.inr (strictSubterm_mkApps_iff.mpr (Or.inl (Or.inl hs1)))) hch
          | inr hs2 => exact hs2' u hs2 hch
        | inr hex => exact hs u (Or.inr (strictSubterm_mkApps_iff.mpr (Or.inr hex))) hch
  intro s t hwt hs hst; exact hgen hst [] hwt hs

/-- **Lemma 3.6 (Multi-Step `B`-Safety Preservation):** `RedStar` preserves `WellTyped` and `IsBSafe`. -/
theorem bSafe_preserved_redStar {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hR : ValidConsFreeATRS R) (hB : ValidBSet R B) {s t : Term sig}
    (hwt : WellTyped s) (hs : IsBSafe B s) (hr : RedStar (Step R) s t) :
    WellTyped t /\ IsBSafe B t := by
  induction hr with
  | refl => exact And.intro hwt hs
  | tail _ hstep ih =>
    match ih.1 with
    | Exists.intro ty hty =>
      exact And.intro (Exists.intro ty (Step.preserves_type (fun r hr => (hR r hr).1) hstep hty))
        (bSafe_preserved_step hR hB (Exists.intro ty hty) ih.2 hstep)

/-- Inversion lemma for `IsPattern`. -/
theorem IsPattern.inv {sig : Sig} {p : Term sig} (hp : IsPattern p) :
    (Exists fun v => p = .var v) \/
    (Exists fun c => Exists fun args => Exists fun iota =>
      p = Term.mkApps (.sym c) args /\ sig.isCtor c = true /\
      HasType p (.base iota) /\ forall a, Membership.mem args a -> IsPattern a) := by
  cases hp with
  | var v => exact Or.inl (Exists.intro v rfl)
  | ctor c args iota hc hty hargs =>
    exact Or.inr (Exists.intro c (Exists.intro args (Exists.intro iota
      (And.intro rfl (And.intro hc (And.intro hty hargs))))))

/-- Decidable pattern checker. -/
def Term.isPatternBool {sig : Sig} (t : Term sig) : Bool :=
  match t.head, t.typeOf? with
  | .var _, _ => t.args.isEmpty
  | .sym c, some (.base _) =>
    sig.isCtor c && t.args.attach.all (fun p => p.1.isPatternBool)
  | _, _ => false
termination_by t.size
decreasing_by
  have hsub0 : StrictSubterm (Term.mkApps t.head t.args) p.1 :=
    strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro p.1 (And.intro p.2 (Or.inl rfl))))
  have hsub : StrictSubterm t p.1 :=
    Eq.mp (congrArg (fun x => StrictSubterm x p.1) (Term.mkApps_head_args t)) hsub0
  exact StrictSubterm.size_lt hsub

/-- Decidable data-term checker. -/
def Term.isDataBool {sig : Sig} (t : Term sig) : Bool := t.isPatternBool && t.vars.isEmpty

/-- `isPatternBool t = true` iff `IsPattern t`. -/
theorem isPatternBool_eq_true_iff {sig : Sig} (t : Term sig) :
    t.isPatternBool = true <-> IsPattern t := by
  have hgen : forall n (u : Term sig), u.size <= n -> (u.isPatternBool = true <-> IsPattern u) := by
    intro n
    induction n with
    | zero => intro u hu; exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos u) hu))
    | succ k ih =>
      intro u hu
      cases u with
      | var v =>
        unfold Term.isPatternBool
        simp only [Term.head, Term.args, Term.typeOf?, List.isEmpty_nil]
        exact Iff.intro (fun _ => IsPattern.var v) (fun _ => True.intro)
      | sym c =>
        unfold Term.isPatternBool
        simp only [Term.head, Term.args, Term.typeOf?, List.attach_nil, List.all_nil, Bool.and_true]
        cases hty : sig.symType c with
        | base iota =>
          exact Iff.intro
            (fun hc => IsPattern.ctor c [] iota hc
              (by unfold HasType Term.mkApps Term.typeOf?; simp [hty])
              (fun _ h => False.elim (List.not_mem_nil h)))
            (fun hp =>
              match hp.inv with
              | Or.inl (Exists.intro _ e) => nomatch e
              | Or.inr (Exists.intro c' (Exists.intro args' (Exists.intro _ (And.intro heq (And.intro hc' _))))) => by
                have hcc := (Term.mkApps_sym_inj (as := []) (bs := args') heq).1
                subst hcc; exact hc')
        | arr _ _ =>
          exact Iff.intro (fun h => nomatch h) (fun hp =>
            match hp.inv with
            | Or.inl (Exists.intro _ e) => nomatch e
            | Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro _
                (And.intro _ (And.intro _ (And.intro hty' _)))))) => by
              unfold HasType Term.typeOf? at hty'; rw [hty] at hty'; cases Option.some.inj hty')
      | app s1 s2 =>
        unfold Term.isPatternBool
        constructor
        . intro h
          cases hhd : (Term.app s1 s2).head with
          | var _ =>
            rw [hhd] at h
            have hnil := List.isEmpty_iff.mp h
            have hlen := congrArg List.length hnil
            simp [Term.args] at hlen
          | app a b => exact False.elim (Term.head_not_app (.app s1 s2) a b hhd)
          | sym c =>
            rw [hhd] at h
            cases hty : (Term.app s1 s2).typeOf? with
            | none => rw [hty] at h; cases h
            | some ty =>
              rw [hty] at h
              cases ty with
              | arr _ _ => cases h
              | base iota =>
                have hb := Bool.and_eq_true_iff.mp h
                have heq := Term.mkApps_head_args (.app s1 s2); rw [hhd] at heq
                rw [<- heq]
                refine IsPattern.ctor c (Term.app s1 s2).args iota hb.1 (by rw [heq]; exact hty) ?_
                intro a ha
                have hsub : StrictSubterm (.app s1 s2) a := by
                  rw [<- heq]; exact strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a (And.intro ha (Or.inl rfl))))
                have hlt : a.size <= k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hsub) hu)
                exact (ih a hlt).mp (List.all_eq_true.mp hb.2 (Subtype.mk a ha) (List.mem_attach _ _))
        . intro hp
          match hp.inv with
          | Or.inl (Exists.intro _ e) => cases e
          | Or.inr (Exists.intro c (Exists.intro args (Exists.intro iota
              (And.intro heq_pat (And.intro hc (And.intro hty hargs)))))) =>
            have hhd : (Term.app s1 s2).head = .sym c := by rw [heq_pat, Term.head_mkApps]; rfl
            have harg_eq : (Term.app s1 s2).args = args := by rw [heq_pat, Term.args_mkApps]; rfl
            have hty_eq : (Term.app s1 s2).typeOf? = some (.base iota) := hty
            rw [hhd, hty_eq]
            apply Bool.and_eq_true_iff.mpr
            refine And.intro hc (List.all_eq_true.mpr (fun p _ => ?_))
            have ha : Membership.mem args p.1 := by rw [<- harg_eq]; exact p.2
            have hsub0 : StrictSubterm (Term.mkApps (.sym c) args) p.1 :=
              strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro p.1 (And.intro ha (Or.inl rfl))))
            have hsub : StrictSubterm (.app s1 s2) p.1 :=
              Eq.mp (congrArg (fun x => StrictSubterm x p.1) heq_pat.symm) hsub0
            exact (ih p.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hsub) hu))).mpr (hargs p.1 ha)
  exact hgen t.size t (Nat.le_refl _)

/-- `isDataBool t = true` iff `IsData t`. -/
theorem isDataBool_eq_true_iff {sig : Sig} (t : Term sig) : t.isDataBool = true <-> IsData t := by
  unfold Term.isDataBool IsData
  rw [Bool.and_eq_true_iff, isPatternBool_eq_true_iff, List.isEmpty_iff]

/-- Computable finite list `B_s` of data subterms of `s` and all rule RHSs (Definition 3.4). -/
def bList {sig : Sig} (A : FinATRS sig) (s : Term sig) : List (Term sig) :=
  (s.subterms ++ (A.rules.map (fun rl => rl.rhs.subterms)).flatten).filter Term.isDataBool

/-- Total RHS size across all rules of a finite ATRS. -/
def FinATRS.totalRhsSize {sig : Sig} (A : FinATRS sig) : Nat :=
  A.rules.foldl (fun acc rl => acc + rl.rhs.size) 0

/-- `bList A s` forms a valid `BSet` for `A.toRuleSet`. -/
theorem bList_validBSet {sig : Sig} (A : FinATRS sig) (s : Term sig) :
    ValidBSet A.toRuleSet (fun t => Membership.mem (bList A s) t) where
  is_data := fun t ht => (isDataBool_eq_true_iff t).mp (List.mem_filter.mp ht).2
  subterm_closed := fun t u ht htu => by
    have hm := List.mem_filter.mp ht
    refine List.mem_filter.mpr (And.intro ?_
      ((isDataBool_eq_true_iff u).mpr (((isDataBool_eq_true_iff t).mp hm.2).of_subterm htu)))
    cases List.mem_append.mp hm.1 with
    | inl hs => exact List.mem_append_left _ (mem_subterms_iff.mpr (Subterm.trans (mem_subterms_iff.mp hs) htu))
    | inr hr =>
      apply List.mem_append_right
      match List.mem_flatten.mp hr with
      | Exists.intro subs (And.intro hsubs hts) =>
        match List.mem_map.mp hsubs with
        | Exists.intro rl (And.intro hrl heq) =>
          exact List.mem_flatten.mpr (Exists.intro rl.rhs.subterms
            (And.intro (List.mem_map.mpr (Exists.intro rl (And.intro hrl rfl)))
              (mem_subterms_iff.mpr (Subterm.trans (mem_subterms_iff.mp (by rw [heq]; exact hts)) htu))))
  rhs_data := fun rl hrl t hsub hd =>
    List.mem_filter.mpr (And.intro
      (List.mem_append_right _ (List.mem_flatten.mpr (Exists.intro rl.rhs.subterms
        (And.intro (List.mem_map.mpr (Exists.intro rl (And.intro hrl rfl))) (mem_subterms_iff.mpr hsub)))))
      ((isDataBool_eq_true_iff t).mpr hd))

/-- Linear cardinality bound on `bList A s`: `|B_s| <= size(s) + totalRhsSize(A)`. -/
theorem bList_length_le {sig : Sig} (A : FinATRS sig) (s : Term sig) :
    (bList A s).length <= s.size + A.totalRhsSize := by
  have hfilt := List.length_filter_le Term.isDataBool
    (s.subterms ++ (A.rules.map (fun rl => rl.rhs.subterms)).flatten)
  rw [List.length_append] at hfilt
  have hmono : forall (l : List (Rule sig)) (a b : Nat), a <= b ->
      l.foldl (fun x r => x + r.rhs.size) a <= l.foldl (fun x r => x + r.rhs.size) b := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons r _ ih => intro a b h; exact ih _ _ (Nat.add_le_add_right h r.rhs.size)
  have hrules : forall (rs : List (Rule sig)) (acc : Nat),
      acc + (rs.map (fun rl => rl.rhs.subterms)).flatten.length <=
        rs.foldl (fun a rl => a + rl.rhs.size) acc := by
    intro rs
    induction rs with
    | nil => intro acc; simp
    | cons rl rs ih =>
      intro acc
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.foldl_cons]
      rw [<- Nat.add_assoc]
      exact Nat.le_trans (ih (acc + rl.rhs.subterms.length))
        (hmono rs _ _ (Nat.add_le_add_left (subterms_length_le_size rl.rhs) acc))
  have hr0 := hrules A.rules 0; rw [Nat.zero_add] at hr0
  exact Nat.le_trans hfilt (Nat.add_le_add (subterms_length_le_size s) hr0)

/-- Every basic term `s` is `bList A s`-safe. -/
theorem IsBasic.bSafe_bList {sig : Sig} (A : FinATRS sig) {s : Term sig} (hb : IsBasic s) :
    IsBSafe (fun t => Membership.mem (bList A s) t) s :=
  match hb with
  | Exists.intro f (Exists.intro args (Exists.intro _ (And.intro hf (And.intro heq (And.intro _ hargs))))) => by
    subst heq
    refine IsBSafe.of_basic (bList_validBSet A _) hf (fun a ha => List.mem_filter.mpr (And.intro ?_
      ((isDataBool_eq_true_iff a).mpr (hargs a ha))))
    exact List.mem_append_left _ (mem_subterms_iff.mpr
      (Or.inr (strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a (And.intro ha (Or.inl rfl)))))))

/-- All constructors in `sig` have order at most `1`. -/
def FirstOrderCtors (sig : Sig) : Prop :=
  forall c : sig.Sym, sig.isCtor c = true -> (sig.symType c).order <= 1

/-- Predicate stating that every constructor occurring in a term has order `<= 1`. -/
def UsesOnlyFOCtors {sig : Sig} : Term sig -> Prop
  | .var _ => True
  | .sym c => sig.isCtor c = true -> (sig.symType c).order <= 1
  | .app s t => UsesOnlyFOCtors s /\ UsesOnlyFOCtors t

/-- `UsesOnlyFOCtors` distributes over `mkApps`. -/
theorem usesOnlyFOCtors_mkApps_iff {sig : Sig} (h : Term sig) (args : List (Term sig)) :
    UsesOnlyFOCtors (Term.mkApps h args) <->
      UsesOnlyFOCtors h /\ (forall a, Membership.mem args a -> UsesOnlyFOCtors a) := by
  induction args generalizing h with
  | nil => simp [Term.mkApps]
  | cons a as ih =>
    simp only [Term.mkApps_cons]; rw [ih (.app h a)]; simp only [UsesOnlyFOCtors]
    exact Iff.intro
      (fun h1 => And.intro h1.1.1 (fun x hx => match List.mem_cons.mp hx with
        | Or.inl e => by subst e; exact h1.1.2 | Or.inr hm => h1.2 x hm))
      (fun h1 => And.intro (And.intro h1.1 (h1.2 a (List.mem_cons_self ..)))
        (fun x hx => h1.2 x (List.mem_cons_of_mem a hx)))

/-- **Lemma 3.8(a) (Data Terms Use Only First-Order Constructors, Kop & Simonsen 2017).** -/
theorem IsData.usesOnlyFOCtors {sig : Sig} : forall {d : Term sig}, IsData d -> UsesOnlyFOCtors d := by
  intro d hd
  cases hd with
  | intro hpat hvars =>
    revert hvars
    induction hpat with
    | var _ => intro hvars; cases hvars
    | ctor c args iota _ hty hargs ih =>
      intro hvars
      rw [usesOnlyFOCtors_mkApps_iff]
      refine And.intro (fun _ => ?_) (fun a ha => ih a ha (vars_nil_of_mem_args_ground hvars ha))
      match HasType.mkApps_iff.mp hty with
      | Exists.intro argTys (Exists.intro hlen (And.intro hsym hargTy)) =>
        have hcTy : sig.symType c = SType.mkArr argTys iota := by
          unfold HasType Term.typeOf? at hsym; rw [SType.foldr_arr_base] at hsym; exact Option.some.inj hsym
        rw [hcTy]; apply SType.order_mkArr_le_iff.mpr
        intro aTy haTy
        match List.mem_iff_getElem.mp haTy with
        | Exists.intro i (Exists.intro hi heq) =>
          have hi_a : i < args.length := by rw [<- hlen]; exact hi
          have hda : IsData (args[i]'hi_a) :=
            And.intro (hargs _ (List.getElem_mem hi_a)) (vars_nil_of_mem_args_ground hvars (List.getElem_mem hi_a))
          match hda.base_type with
          | Exists.intro s_a hs_a =>
            have hty_eq : aTy = .base s_a := by rw [<- heq]; exact HasType.unique (hargTy i hi_a) hs_a
            rw [hty_eq]; exact Nat.le_refl 1

/-- **Lemma 3.8(a) (`B`-Safe Terms Use Only First-Order Constructors).** -/
theorem IsBSafe.usesOnlyFOCtors {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hB : ValidBSet R B) : forall {s : Term sig}, IsBSafe B s -> UsesOnlyFOCtors s := by
  have hgen : forall n (u : Term sig), u.size <= n -> IsBSafe B u -> UsesOnlyFOCtors u := by
    intro n
    induction n with
    | zero => intro u hu _; exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans (Term.size_pos u) hu))
    | succ k ih =>
      intro u hu hsafe
      have heq := Term.mkApps_head_args u
      rw [<- heq, usesOnlyFOCtors_mkApps_iff]
      cases hhd : u.head with
      | var _ =>
        refine And.intro True.intro (fun a ha => ?_)
        have hsub : StrictSubterm u a := by
          rw [<- heq]; exact strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a (And.intro ha (Or.inl rfl))))
        exact ih a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hsub) hu))
          (hsafe.of_subterm (Or.inr hsub))
      | sym f =>
        by_cases hcf : sig.isCtor f = true
        . have hfo := (hB.is_data u (hsafe u (Or.inl rfl)
            (Exists.intro f (Exists.intro u.args (And.intro hcf (by rw [<- hhd, heq])))))).usesOnlyFOCtors
          rw [<- heq, hhd, usesOnlyFOCtors_mkApps_iff] at hfo; exact hfo
        . refine And.intro (fun hc => False.elim (hcf hc)) (fun a ha => ?_)
          have hsub : StrictSubterm u a := by
            rw [<- heq]; exact strictSubterm_mkApps_iff.mpr (Or.inr (Exists.intro a (And.intro ha (Or.inl rfl))))
          exact ih a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (StrictSubterm.size_lt hsub) hu))
            (hsafe.of_subterm (Or.inr hsub))
      | app a b => exact False.elim (Term.head_not_app u a b hhd)
  intro s hs; exact hgen s.size s (Nat.le_refl _) hs

/-- Pruned rule set `R'` excluding rules that mention higher-order constructors (Lemma 3.8). -/
def restrictFORules {sig : Sig} (R : RuleSet sig) : RuleSet sig :=
  fun rl => R rl /\ UsesOnlyFOCtors rl.lhs /\ UsesOnlyFOCtors rl.rhs

/-- `UsesOnlyFOCtors` transfers backward from `s.subst g` to `s`. -/
theorem usesOnlyFOCtors_of_subst {sig : Sig} {g : Subst sig} :
    forall {s : Term sig}, UsesOnlyFOCtors (s.subst g) -> UsesOnlyFOCtors s
  | .var _, _ => True.intro
  | .sym _, h => h
  | .app _ _, h => And.intro (usesOnlyFOCtors_of_subst h.1) (usesOnlyFOCtors_of_subst h.2)

/-- Lifts any `Step R` between `UsesOnlyFOCtors` terms into `Step (restrictFORules R)`. -/
theorem step_restrictFORules_of_fo {sig : Sig} {R : RuleSet sig} :
    forall {u v : Term sig},
      Step R u v -> UsesOnlyFOCtors u -> UsesOnlyFOCtors v -> Step (restrictFORules R) u v
  | _, _, .rule hrl g hg, hu, hv =>
    Step.rule (And.intro hrl (And.intro (usesOnlyFOCtors_of_subst hu) (usesOnlyFOCtors_of_subst hv))) g hg
  | _, _, .appL hst, hu, hv => Step.appL (step_restrictFORules_of_fo hst hu.1 hv.1)
  | _, _, .appR hst, hu, hv => Step.appR (step_restrictFORules_of_fo hst hu.2 hv.2)

/-- **Lemma 3.8(b) (Reduction Restriction to First-Order Constructors, Kop & Simonsen 2017).** -/
theorem lem38_restrict_redStar {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hR : ValidConsFreeATRS R) (hB : ValidBSet R B) {s t : Term sig}
    (hwt : WellTyped s) (hs : IsBSafe B s) (hr : RedStar (Step R) s t) :
    UsesOnlyFOCtors t /\ RedStar (Step (restrictFORules R)) s t := by
  induction hr with
  | refl => exact And.intro (hs.usesOnlyFOCtors hB) (RedStar.refl s)
  | tail hpre hstep ih =>
    have hst := bSafe_preserved_redStar hR hB hwt hs hpre
    have hpost := bSafe_preserved_step hR hB hst.1 hst.2 hstep
    exact And.intro (hpost.usesOnlyFOCtors hB)
      (RedStar.tail ih.2 (step_restrictFORules_of_fo hstep (hst.2.usesOnlyFOCtors hB) (hpost.usesOnlyFOCtors hB)))

end PNP.KopS17
