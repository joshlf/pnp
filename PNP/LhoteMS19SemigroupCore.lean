/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Finite Semigroups, Recognisable Languages, Pseudo-Varieties, and Delimiter Splitting

This module builds the zero-Mathlib (`ml = 0`, `R = 0`) algebraic and formal-language
foundations for Nathan Lhote, Vincent Michielini, and Michal Skrzypczak,
*"Uniformisation Gives the Full Strength of Regular Languages"* (*MFCS 2019*,
LIPIcs Vol. 138, Article 61, pp. 61:1-61:13, `doi:10.4230/LIPIcs.MFCS.2019.61`):

1. **Finite Alphabets and Pigeonhole (`FinType`):**
   - Decidable finite enumerations (`elems`, `nodup`, `complete`) closed under `Empty`,
     `Unit`, `Bool`, `Fin n`, `Option`, `Prod`, `Sum`, and decidable `Subtype`.
   - Constructive list pigeonhole (`exists_eq_of_length_gt_elems`, `fin_pigeonhole`).
2. **Positive Languages and Uniformisation (`PosLang`, `projLang`, `IsUniformisation`):**
   - Languages of nonempty words over finite alphabets, Boolean operations, left and right
     quotients, non-erasing homomorphism preimages, projections, functionality, and
     self-uniformisability.
3. **Finite Semigroups, Eilenberg Forward Closure, and Universal Idempotents:**
   - `FinSemigroup`, monoidal lifting `evalOpt` / `optMul`, universal idempotent exponent
     `idempExp S = (|S| + 1)!`, pseudo-varieties (`Definition 4`), forward closure of
     `Rec V` (`Theorem 5`), and lexicographic uniformisation for `REG`.
4. **Repaired Delimiter Projection Lemma (`Fact 16`):**
   - Requires fresh delimiter `bullet not in A` (modeled via `Option A`) and the explicit
     non-blankness condition `pi != replicate |u| blank` (`[LhoteMS19-P2-1]`).
-/

set_option autoImplicit false

namespace PNP.LhoteMS19

/-! ## Section 1: Finite Alphabets (`FinType`) and Constructive Pigeonhole -/

/-- A finite enumeration of all inhabitants of `alpha` without duplicates. -/
class FinType (alpha : Type) where
  elems : List alpha
  nodup : elems.Nodup
  complete : forall x : alpha, Membership.mem elems x

/-- Cardinality of a `FinType`. -/
def FinType.card (alpha : Type) [F : FinType alpha] : Nat := F.elems.length

/-- Removing an element from a list drops its length by `1` when present. -/
theorem length_erase_of_mem {alpha : Type} [DecidableEq alpha] {x : alpha} :
    forall {xs : List alpha}, Membership.mem xs x -> (xs.erase x).length + 1 = xs.length
  | [], h => absurd h List.not_mem_nil
  | a :: xs, h => by
      by_cases hax : a = x
      . subst hax
        simp [List.erase_cons_head]
      . have hx : Membership.mem xs x := by
          rcases List.mem_cons.mp h with rfl | hmem
          . exact absurd rfl hax
          . exact hmem
        have ih := length_erase_of_mem hx
        have hne : (a == x) = false := beq_false_of_ne hax
        simp [hne, ih]

/-- Any duplicate-free list contained in `ys` has length at most `ys.length`. -/
theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha] :
    forall {xs ys : List alpha}, xs.Nodup ->
      (forall x, Membership.mem xs x -> Membership.mem ys x) -> xs.length <= ys.length
  | [], ys, _, _ => Nat.zero_le ys.length
  | a :: xs, ys, hnd, hsub => by
      have hnd_parts := List.nodup_cons.mp hnd
      have ha_ys : Membership.mem ys a := hsub a List.mem_cons_self
      have hsub_erase : forall x, Membership.mem xs x -> Membership.mem (ys.erase a) x := by
        intro x hx
        have hne : Not (x = a) := fun heq => hnd_parts.1 (by rw [<- heq]; exact hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_length_le_of_subset hnd_parts.2 hsub_erase
      have her := length_erase_of_mem ha_ys
      simp only [List.length_cons]
      omega

/-- A non-`Nodup` list contains two equal elements at strictly increasing indices. -/
theorem exists_eq_of_not_nodup {alpha : Type} :
    forall {xs : List alpha}, Not xs.Nodup ->
      Exists fun i : Nat => Exists fun j : Nat => Exists fun hi : i < xs.length =>
        Exists fun hj : j < xs.length => i < j /\ xs[i]'hi = xs[j]'hj
  | [], hnd => absurd List.nodup_nil hnd
  | a :: xs, hnd => by
      by_cases ha : Membership.mem xs a
      . match List.getElem_of_mem ha with
        | Exists.intro j (Exists.intro hj hget) =>
          refine Exists.intro 0 (Exists.intro (j + 1) ?_)
          refine Exists.intro (Nat.zero_lt_succ _) (Exists.intro (Nat.succ_lt_succ hj) ?_)
          exact And.intro (Nat.zero_lt_succ j) (by simp [hget])
      . have hnd_xs : Not xs.Nodup := fun h => hnd (List.nodup_cons.mpr (And.intro ha h))
        match exists_eq_of_not_nodup hnd_xs with
        | Exists.intro i (Exists.intro j (Exists.intro hi (Exists.intro hj (And.intro hij hget)))) =>
          refine Exists.intro (i + 1) (Exists.intro (j + 1) ?_)
          refine Exists.intro (Nat.succ_lt_succ hi) (Exists.intro (Nat.succ_lt_succ hj) ?_)
          exact And.intro (Nat.succ_lt_succ hij) (by simpa using hget)

/-- Any list of elements from `F` longer than `F.card` contains a repeated entry (`i < j`). -/
theorem exists_eq_of_length_gt_elems {alpha : Type} [DecidableEq alpha]
    (F : FinType alpha) (xs : List alpha) (h : F.elems.length < xs.length) :
    Exists fun i : Nat => Exists fun j : Nat => Exists fun hi : i < xs.length =>
      Exists fun hj : j < xs.length => i < j /\ xs[i]'hi = xs[j]'hj := by
  apply exists_eq_of_not_nodup
  intro hnd
  exact Nat.not_le_of_gt h (nodup_length_le_of_subset hnd (fun x _ => F.complete x))

/-- Pigeonhole principle for `Fin (n + 1) -> alpha` when `F.elems.length <= n`. -/
theorem fin_pigeonhole {alpha : Type} [DecidableEq alpha] (F : FinType alpha)
    {n : Nat} (hle : F.elems.length <= n) (f : Nat -> alpha) :
    Exists fun i : Nat => Exists fun j : Nat => i < j /\ j <= n /\ f i = f j := by
  let xs : List alpha := (List.range (n + 1)).map f
  have hlen : xs.length = n + 1 := by simp [xs]
  have hgt : F.elems.length < xs.length := by omega
  match exists_eq_of_length_gt_elems F xs hgt with
  | Exists.intro i (Exists.intro j (Exists.intro hi (Exists.intro hj (And.intro hij hget)))) =>
    have hj' : j < n + 1 := by simpa [xs] using hj
    refine Exists.intro i (Exists.intro j (And.intro hij (And.intro (Nat.lt_succ_iff.mp hj') ?_)))
    simpa [xs] using hget

/-- Mapping an injective function preserves `List.Nodup`. -/
theorem nodup_map_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a b, f a = f b -> a = b) :
    forall {xs : List alpha}, xs.Nodup -> (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hnd => by
      have hp := List.nodup_cons.mp hnd
      apply List.nodup_cons.mpr
      constructor
      . intro hmem
        simp only [List.mem_map] at hmem
        match hmem with
        | Exists.intro b (And.intro hb hfab) => exact hp.1 (by rw [<- hinj b a hfab]; exact hb)
      . exact nodup_map_inj hinj hp.2

/-- Disjoint-output `flatMap` over a `Nodup` list preserves `List.Nodup`. -/
theorem nodup_flatMap_disjoint {alpha beta : Type} {f : alpha -> List beta} :
    forall {xs : List alpha}, xs.Nodup ->
      (forall a, Membership.mem xs a -> (f a).Nodup) ->
      (forall a b, Membership.mem xs a -> Membership.mem xs b -> Not (a = b) ->
        forall y, Membership.mem (f a) y -> Membership.mem (f b) y -> False) ->
      (xs.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: xs, hnd, hndf, hdisj => by
      have hp := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      apply List.nodup_append.mpr
      refine And.intro (hndf a List.mem_cons_self) ?_
      refine And.intro (nodup_flatMap_disjoint hp.2
        (fun b hb => hndf b (List.mem_cons_of_mem a hb))
        (fun b c hb hc => hdisj b c (List.mem_cons_of_mem a hb) (List.mem_cons_of_mem a hc))) ?_
      intro y hy1 z hz2 heq
      subst heq
      simp only [List.mem_flatMap] at hz2
      match hz2 with
      | Exists.intro b (And.intro hb hyb) =>
        have hne : Not (a = b) := fun h => hp.1 (by rw [h]; exact hb)
        exact hdisj a b List.mem_cons_self (List.mem_cons_of_mem a hb) hne y hy1 hyb

/-- Injective `filterMap` preserves `List.Nodup`. -/
theorem nodup_filterMap_inj {alpha beta : Type} {f : alpha -> Option beta}
    (hinj : forall a b y, f a = some y -> f b = some y -> a = b) :
    forall {xs : List alpha}, xs.Nodup -> (xs.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hnd => by
      have hp := List.nodup_cons.mp hnd
      have ih := nodup_filterMap_inj hinj hp.2
      cases hfa : f a with
      | none => simp [hfa, ih]
      | some y =>
          simp only [List.filterMap_cons, hfa]
          apply List.nodup_cons.mpr
          constructor
          . intro hmem
            simp only [List.mem_filterMap] at hmem
            match hmem with
            | Exists.intro b (And.intro hb hfb) => exact hp.1 (by rw [<- hinj b a y hfb hfa]; exact hb)
          . exact ih

/-- `FinType` instance for `Empty`. -/
instance instFinTypeEmpty : FinType Empty where
  elems := []
  nodup := List.nodup_nil
  complete := fun x => nomatch x

/-- `FinType` instance for `Unit`. -/
instance instFinTypeUnit : FinType Unit where
  elems := [()]
  nodup := by simp
  complete := fun x => by cases x; simp

/-- `FinType` instance for `Bool`. -/
instance instFinTypeBool : FinType Bool where
  elems := [false, true]
  nodup := by simp
  complete := fun b => by cases b <;> simp

/-- `FinType` instance for `Fin n`. -/
instance instFinTypeFin (n : Nat) : FinType (Fin n) where
  elems := List.finRange n
  nodup := List.nodup_finRange n
  complete := fun i => List.mem_finRange i

/-- `FinType` instance for `Option alpha`. -/
instance instFinTypeOption {alpha : Type} [F : FinType alpha] : FinType (Option alpha) where
  elems := none :: F.elems.map some
  nodup := by
    apply List.nodup_cons.mpr
    constructor
    . simp
    . exact nodup_map_inj (fun _ _ h => Option.some.inj h) F.nodup
  complete := fun x => by
    cases x with
    | none => simp
    | some a => simp [F.complete a]

/-- `FinType` instance for `Prod alpha beta`. -/
instance instFinTypeProd {alpha beta : Type} [F : FinType alpha] [G : FinType beta] :
    FinType (Prod alpha beta) where
  elems := F.elems.flatMap (fun a => G.elems.map (fun b => (a, b)))
  nodup := by
    apply nodup_flatMap_disjoint F.nodup
    . intro a _
      exact nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) G.nodup
    . intro a1 a2 _ _ hne p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      match hp1, hp2 with
      | Exists.intro b1 (And.intro _ h1), Exists.intro b2 (And.intro _ h2) =>
        rw [<- h1] at h2
        exact hne (Prod.mk.inj h2).1.symm
  complete := fun p => by
    simp only [List.mem_flatMap, List.mem_map]
    exact Exists.intro p.1 (And.intro (F.complete p.1) (Exists.intro p.2 (And.intro (G.complete p.2) rfl)))

/-- `FinType` instance for `Sum alpha beta`. -/
instance instFinTypeSum {alpha beta : Type} [F : FinType alpha] [G : FinType beta] :
    FinType (Sum alpha beta) where
  elems := F.elems.map Sum.inl ++ G.elems.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine And.intro (nodup_map_inj (fun _ _ h => Sum.inl.inj h) F.nodup) ?_
    refine And.intro (nodup_map_inj (fun _ _ h => Sum.inr.inj h) G.nodup) ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    match hx, hy with
    | Exists.intro a (And.intro _ ha), Exists.intro b (And.intro _ hb) =>
      intro h
      rw [<- ha, <- hb] at h
      cases h
  complete := fun x => by
    cases x with
    | inl a => simp [F.complete a]
    | inr b => simp [G.complete b]

/-- `FinType` instance for a decidable subtype `{ x : alpha // P x }`. -/
instance instFinTypeSubtype {alpha : Type} [F : FinType alpha] (P : alpha -> Prop) [DecidablePred P] :
    FinType { x : alpha // P x } where
  elems := F.elems.filterMap (fun x => if h : P x then some (Subtype.mk x h) else none)
  nodup := by
    apply nodup_filterMap_inj _ F.nodup
    intro a b y ha hb
    by_cases hpa : P a <;> by_cases hpb : P b <;> simp [hpa, hpb] at ha hb
    subst ha
    exact (congrArg Subtype.val hb).symm
  complete := fun p => by
    simp only [List.mem_filterMap]
    refine Exists.intro p.1 (And.intro (F.complete p.1) ?_)
    simp [p.2]

/-! ## Section 2: Positive Languages, Operations, and Uniformisation -/

/-- A language of nonempty words over an alphabet `A` (`L subset A^+`). -/
structure PosLang (A : Type) where
  mem : List A -> Prop
  nonempty : forall {w : List A}, mem w -> Not (w = [])

/-- Extensional equality on `PosLang A`. -/
theorem PosLang.ext {A : Type} {L1 L2 : PosLang A} (h : forall w, L1.mem w <-> L2.mem w) : L1 = L2 := by
  cases L1 with
  | mk m1 ne1 =>
      cases L2 with
      | mk m2 ne2 =>
          have hm : m1 = m2 := funext (fun w => propext (h w))
          subst hm
          rfl

/-- The empty language over `A`. -/
def emptyLang (A : Type) : PosLang A where
  mem := fun _ => False
  nonempty := fun h => False.elim h

/-- The full positive language `A^+` over `A`. -/
def fullLang (A : Type) : PosLang A where
  mem := fun w => Not (w = [])
  nonempty := fun h => h

/-- Union `L1 union L2`. -/
def unionLang {A : Type} (L1 L2 : PosLang A) : PosLang A where
  mem := fun w => L1.mem w \/ L2.mem w
  nonempty := fun h => Or.elim h L1.nonempty L2.nonempty

/-- Positive complement `A^+ \ L`. -/
def complLang {A : Type} (L : PosLang A) : PosLang A where
  mem := fun w => Not (w = []) /\ Not (L.mem w)
  nonempty := fun h => h.1

/-- Intersection `L1 inter L2`. -/
def interLang {A : Type} (L1 L2 : PosLang A) : PosLang A where
  mem := fun w => L1.mem w /\ L2.mem w
  nonempty := fun h => L1.nonempty h.1

/-- Set difference `L1 \ L2`. -/
def diffLang {A : Type} (L1 L2 : PosLang A) : PosLang A where
  mem := fun w => L1.mem w /\ Not (L2.mem w)
  nonempty := fun h => L1.nonempty h.1

/-- Finite union over a list of languages. -/
def listUnionLang (A : Type) : List (PosLang A) -> PosLang A
  | [] => emptyLang A
  | L :: Ls => unionLang L (listUnionLang A Ls)

/-- Membership characterization of `listUnionLang`. -/
theorem mem_listUnionLang {A : Type} :
    forall (Ls : List (PosLang A)) (w : List A),
      (listUnionLang A Ls).mem w <-> Exists fun L => Membership.mem Ls L /\ L.mem w
  | [], w => by
      simp [listUnionLang, emptyLang]
  | L :: Ls, w => by
      simp only [listUnionLang, unionLang, List.mem_cons]
      rw [mem_listUnionLang Ls w]
      constructor
      . intro h
        cases h with
        | inl hw => exact Exists.intro L (And.intro (Or.inl rfl) hw)
        | inr hrest =>
            match hrest with
            | Exists.intro L' (And.intro hmem hw) =>
              exact Exists.intro L' (And.intro (Or.inr hmem) hw)
      . intro h
        match h with
        | Exists.intro L' (And.intro hmem hw) =>
          cases hmem with
          | inl heq => subst heq; exact Or.inl hw
          | inr hmem' => exact Or.inr (Exists.intro L' (And.intro hmem' hw))

/-- Finite intersection inside `A^+` over a list of languages. -/
def listInterLang (A : Type) : List (PosLang A) -> PosLang A
  | [] => fullLang A
  | L :: Ls => interLang L (listInterLang A Ls)

/-- Membership characterization of `listInterLang`. -/
theorem mem_listInterLang {A : Type} :
    forall (Ls : List (PosLang A)) (w : List A),
      (listInterLang A Ls).mem w <-> (Not (w = []) /\ forall L, Membership.mem Ls L -> L.mem w)
  | [], w => by
      simp [listInterLang, fullLang]
  | L :: Ls, w => by
      simp only [listInterLang, interLang, List.mem_cons]
      rw [mem_listInterLang Ls w]
      constructor
      . intro h
        refine And.intro h.2.1 ?_
        intro L' hmem
        cases hmem with
        | inl heq => subst heq; exact h.1
        | inr hmem' => exact h.2.2 L' hmem'
      . intro h
        exact And.intro (h.2 L (Or.inl rfl))
          (And.intro h.1 (fun L' hmem => h.2 L' (Or.inr hmem)))

/-- Left quotient `u^{-1} * L = { w in A^+ | u ++ w in L }` for nonempty `u`. -/
def leftQuotLang {A : Type} (u : List A) (L : PosLang A) : PosLang A where
  mem := fun w => Not (w = []) /\ L.mem (u ++ w)
  nonempty := fun h => h.1

/-- Right quotient `L * u^{-1} = { w in A^+ | w ++ u in L }` for nonempty `u`. -/
def rightQuotLang {A : Type} (L : PosLang A) (u : List A) : PosLang A where
  mem := fun w => Not (w = []) /\ L.mem (w ++ u)
  nonempty := fun h => h.1

/-- Preimage of a language under a homomorphism `phi : A -> List B`. -/
def preimageHomLang {A B : Type} (phi : A -> List B) (L : PosLang B) : PosLang A where
  mem := fun w => Not (w = []) /\ L.mem (w.flatMap phi)
  nonempty := fun h => h.1

/-- Preimage of a language under a letter-to-letter map `f : A -> B`. -/
def preimageLetterLang {A B : Type} (f : A -> B) (L : PosLang B) : PosLang A where
  mem := fun w => L.mem (w.map f)
  nonempty := fun h hw => L.nonempty h (by simp [hw])

/-- Sub-alphabet language `subsetPlusLang P = { w in A^+ | forall a in w, P a }`. -/
def subsetPlusLang {A : Type} (P : A -> Prop) : PosLang A where
  mem := fun w => Not (w = []) /\ forall a, Membership.mem w a -> P a
  nonempty := fun h => h.1

/-- Embedded language along `iota : A1 -> A2`. -/
def embedLang {A1 A2 : Type} (iota : A1 -> A2) (L : PosLang A1) : PosLang A2 where
  mem := fun w => Exists fun u : List A1 => u.map iota = w /\ L.mem u
  nonempty := fun h hw => by
    match h with
    | Exists.intro u (And.intro hmap hu) =>
      rw [<- hmap] at hw
      exact L.nonempty hu (List.map_eq_nil_iff.mp hw)

/-- Projection `Pi(R)` of a binary word relation `R subset (A x B)^+` onto `A^+`. -/
def projLang {A B : Type} (R : PosLang (Prod A B)) : PosLang A where
  mem := fun w => Exists fun z : List (Prod A B) => R.mem z /\ z.map Prod.fst = w
  nonempty := fun h hw => by
    match h with
    | Exists.intro z (And.intro hz hmap) =>
      rw [<- hmap] at hw
      exact R.nonempty hz (List.map_eq_nil_iff.mp hw)

/-- Equivalent `zip`-based characterization of `projLang`. -/
theorem mem_projLang_iff_exists_zip {A B : Type} {R : PosLang (Prod A B)} {w : List A} :
    (projLang R).mem w <->
      Exists fun pi : List B => w.length = pi.length /\ R.mem (w.zip pi) := by
  constructor
  . intro h
    match h with
    | Exists.intro z (And.intro hz hw) =>
      subst hw
      refine Exists.intro (z.map Prod.snd) (And.intro (by simp) ?_)
      have hz_zip : (z.map Prod.fst).zip (z.map Prod.snd) = z := by
        clear hz h
        induction z with
        | nil => rfl
        | cons p ps ih => simp [ih]
      rw [hz_zip]
      exact hz
  . intro h
    match h with
    | Exists.intro pi (And.intro hlen hmem) =>
      refine Exists.intro (w.zip pi) (And.intro hmem ?_)
      exact List.map_fst_zip (Nat.le_of_eq hlen)

/-- A relation `F subset (A x B)^+` is functional if each `A`-word has at most one `B`-witness. -/
def IsFunctional {A B : Type} (F : PosLang (Prod A B)) : Prop :=
  forall z1 z2 : List (Prod A B), F.mem z1 -> F.mem z2 ->
    z1.map Prod.fst = z2.map Prod.fst -> z1 = z2

/-- `F` uniformises `R` iff `F subset R`, `Pi(F) = Pi(R)`, and `F` is functional. -/
def IsUniformisation {A B : Type} (F R : PosLang (Prod A B)) : Prop :=
  (forall z, F.mem z -> R.mem z) /\ projLang F = projLang R /\ IsFunctional F

/-- Class of positive languages parameterized over decidable finite alphabets. -/
abbrev LangClass : Type 1 :=
  forall {A : Type} [DecidableEq A] [FinType A], PosLang A -> Prop

/-- A class of languages `L` is self-uniformisable (`has the uniformisation property`)
    iff every relation `R in L` admits a uniformisation `F in L`. -/
def SelfUniformisable (L : LangClass) : Prop :=
  forall {A B : Type} [DecidableEq A] [FinType A] [DecidableEq B] [FinType B],
    forall R : PosLang (Prod A B), L R -> Exists fun F : PosLang (Prod A B) => L F /\ IsUniformisation F R

/-! ## Section 3: Finite Semigroups, Monoidal Lifting, and Universal Idempotent Exponent -/

/-- A nonempty finite semigroup (`|S| >= 1`). -/
structure FinSemigroup where
  carrier : Type
  decEq : DecidableEq carrier
  fin : FinType carrier
  mul : carrier -> carrier -> carrier
  mul_assoc : forall a b c, mul (mul a b) c = mul a (mul b c)
  nonempty : Not (fin.elems = [])

attribute [instance] FinSemigroup.decEq
attribute [instance] FinSemigroup.fin

/-- Adjoined identity multiplication on `Option S.carrier` (`S^1`). -/
def optMul (S : FinSemigroup) : Option S.carrier -> Option S.carrier -> Option S.carrier
  | none, y => y
  | x, none => x
  | some x, some y => some (S.mul x y)

/-- `optMul` is associative on `Option S.carrier`. -/
theorem optMul_assoc (S : FinSemigroup) :
    forall x y z : Option S.carrier, optMul S (optMul S x y) z = optMul S x (optMul S y z)
  | none, _, _ => rfl
  | some _, none, _ => rfl
  | some _, some _, none => rfl
  | some x, some y, some z => by simp [optMul, S.mul_assoc]

/-- `none` is a right identity for `optMul`. -/
theorem optMul_none (S : FinSemigroup) : forall x : Option S.carrier, optMul S x none = x
  | none => rfl
  | some _ => rfl

/-- Evaluate a word `w : List A` in `S^1` (`none` iff `w = []`). -/
def evalOpt (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) : List A -> Option S.carrier
  | [] => none
  | a :: w => optMul S (some (alpha a)) (evalOpt S alpha w)

/-- `evalOpt` returns `none` iff the input word is empty. -/
theorem evalOpt_eq_none_iff (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) :
    forall w : List A, evalOpt S alpha w = none <-> w = []
  | [] => by simp [evalOpt]
  | a :: w => by
      simp only [evalOpt]
      cases h : evalOpt S alpha w with
      | none => simp [optMul]
      | some s => simp [optMul]

/-- `evalOpt` is a monoid homomorphism from `List A` to `Option S.carrier`. -/
theorem evalOpt_append (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) :
    forall u v : List A, evalOpt S alpha (u ++ v) = optMul S (evalOpt S alpha u) (evalOpt S alpha v)
  | [], v => rfl
  | a :: u, v => by
      simp only [List.cons_append, evalOpt]
      rw [evalOpt_append S alpha u v, optMul_assoc]

/-- `evalOpt` commutes with letter-to-letter maps. -/
theorem evalOpt_map (S : FinSemigroup) {A B : Type} (f : A -> B) (alpha : B -> S.carrier) :
    forall w : List A, evalOpt S alpha (w.map f) = evalOpt S (fun a => alpha (f a)) w
  | [] => rfl
  | a :: w => by simp [evalOpt, evalOpt_map S f alpha w]

/-- Positive semigroup evaluation `evalNe S alpha w` when `w != []`. -/
def evalNe (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) (w : List A)
    (hw : Not (w = [])) : S.carrier :=
  match h : evalOpt S alpha w with
  | some s => s
  | none => False.elim (hw ((evalOpt_eq_none_iff S alpha w).mp h))

/-- `evalOpt` on a nonempty word equals `some (evalNe ...)`. -/
theorem evalOpt_eq_some_evalNe (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier)
    (w : List A) (hw : Not (w = [])) : evalOpt S alpha w = some (evalNe S alpha w hw) := by
  unfold evalNe
  split
  . next s hs => exact hs
  . next hs => exact False.elim (hw ((evalOpt_eq_none_iff S alpha w).mp hs))

/-- Characterization of `evalNe` on singletons and concatenations. -/
theorem evalNe_singleton (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) (a : A) :
    evalNe S alpha [a] (by simp) = alpha a := by
  have h := evalOpt_eq_some_evalNe S alpha [a] (by simp)
  simp [evalOpt, optMul] at h
  exact h.symm

/-- Multiplicativity of `evalNe` on concatenated nonempty words. -/
theorem evalNe_append (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier)
    {u v : List A} (hu : Not (u = [])) (hv : Not (v = []))
    (huv : Not (u ++ v = [])) :
    evalNe S alpha (u ++ v) huv = S.mul (evalNe S alpha u hu) (evalNe S alpha v hv) := by
  have h := evalOpt_eq_some_evalNe S alpha (u ++ v) huv
  rw [evalOpt_append, evalOpt_eq_some_evalNe S alpha u hu, evalOpt_eq_some_evalNe S alpha v hv] at h
  simp only [optMul] at h
  exact Option.some.inj h.symm

/-- Positive powers `powSucc S s k = s^(k + 1)` inside `S`. -/
def powSucc (S : FinSemigroup) (s : S.carrier) : Nat -> S.carrier
  | 0 => s
  | k + 1 => S.mul (powSucc S s k) s

/-- Exponent addition: `s^(a + b + 2) = s^(a + 1) * s^(b + 1)`. -/
theorem powSucc_add (S : FinSemigroup) (s : S.carrier) :
    forall a b : Nat, powSucc S s (a + b + 1) = S.mul (powSucc S s a) (powSucc S s b)
  | a, 0 => rfl
  | a, b + 1 => by
      have h1 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [h1]
      change S.mul (powSucc S s (a + b + 1)) s = S.mul (powSucc S s a) (S.mul (powSucc S s b) s)
      rw [powSucc_add S s a b, S.mul_assoc]

/-- Left-shift power formula: `s * s^(k + 1) = s^(k + 2)`. -/
theorem mul_powSucc (S : FinSemigroup) (s : S.carrier) :
    forall k : Nat, S.mul s (powSucc S s k) = powSucc S s (k + 1)
  | 0 => rfl
  | k + 1 => by
      change S.mul s (S.mul (powSucc S s k) s) = S.mul (powSucc S s (k + 1)) s
      rw [<- S.mul_assoc, mul_powSucc S s k]

/-- Evaluating a nonempty repetition `replicate (k + 1) a` gives `powSucc`. -/
theorem evalOpt_replicate_succ (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) (a : A) :
    forall k : Nat, evalOpt S alpha (List.replicate (k + 1) a) = some (powSucc S (alpha a) k)
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, evalOpt]
      rw [evalOpt_replicate_succ S alpha a k]
      simp only [optMul]
      exact congrArg some (mul_powSucc S (alpha a) k)

/-- Factorial function `n!` in zero-Mathlib `Init`. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- `1 <= fact n` for all `n`. -/
theorem fact_pos : forall n : Nat, 1 <= fact n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      simp only [fact]
      exact Nat.mul_pos (Nat.zero_lt_succ n) (fact_pos n)

/-- `n <= fact n` for all `n`. -/
theorem self_le_fact : forall n : Nat, n <= fact n
  | 0 => Nat.zero_le 1
  | n + 1 => by
      simp only [fact]
      have hpos : 1 <= fact n := fact_pos n
      calc n + 1 = (n + 1) * 1 := (Nat.mul_one (n + 1)).symm
        _ <= (n + 1) * fact n := Nat.mul_le_mul_left (n + 1) hpos

/-- Every `d` with `1 <= d <= n` divides `fact n`. -/
theorem dvd_fact : forall (n d : Nat), 1 <= d -> d <= n -> Exists fun m : Nat => fact n = d * m
  | 0, d, h1, h0 => absurd h0 (by omega)
  | n + 1, d, h1, hle => by
      simp only [fact]
      by_cases heq : d = n + 1
      . subst heq
        exact Exists.intro (fact n) rfl
      . have hlen : d <= n := by omega
        match dvd_fact n d h1 hlen with
        | Exists.intro m hm =>
          refine Exists.intro ((n + 1) * m) ?_
          rw [hm, Nat.mul_left_comm]

/-- Universal idempotent exponent `idempExp S = (|S| + 1)!`. -/
def idempExp (S : FinSemigroup) : Nat := fact (S.fin.elems.length + 1)

/-- `idempExp S >= 2` for every nonempty finite semigroup. -/
theorem idempExp_ge_two (S : FinSemigroup) : 2 <= idempExp S := by
  have hpos : 0 < S.fin.elems.length := List.length_pos_iff.mpr S.nonempty
  have hge2 : 2 <= S.fin.elems.length + 1 := by omega
  have hle : S.fin.elems.length + 1 <= fact (S.fin.elems.length + 1) := self_le_fact _
  exact Nat.le_trans hge2 hle

/-- Shifting a power identity `s^(i + 1) = s^(i + d + 1)` forward by `k`. -/
theorem powSucc_shift (S : FinSemigroup) (s : S.carrier) {i d : Nat}
    (heq : powSucc S s i = powSucc S s (i + d)) :
    forall k : Nat, powSucc S s (i + k) = powSucc S s (i + k + d)
  | 0 => by simpa using heq
  | k + 1 => by
      have ih := powSucc_shift S s heq k
      have h1 : i + (k + 1) = (i + k) + 1 := by omega
      have h2 : i + k + 1 + d = (i + k + d) + 1 := by omega
      rw [h1, h2]
      simp only [powSucc, ih]

/-- Iterating period `d` starting at any offset `i + k`. -/
theorem powSucc_period_mul (S : FinSemigroup) (s : S.carrier) {i d : Nat}
    (heq : powSucc S s i = powSucc S s (i + d)) (k : Nat) :
    forall m : Nat, powSucc S s (i + k) = powSucc S s (i + k + m * d)
  | 0 => by simp
  | m + 1 => by
      have ih := powSucc_period_mul S s heq k m
      have hsh := powSucc_shift S s heq (k + m * d)
      have h2 : i + (k + m * d) = i + k + m * d := by omega
      rw [h2] at hsh
      have h3 : i + k + m * d + d = i + k + (m + 1) * d := by
        simp only [Nat.succ_mul]
        omega
      rw [ih]
      have h4 : i + k + m * d + d = i + k + (m + 1) * d := h3
      rw [<- h4]
      exact hsh

/-- Universal idempotence: `s^(idempExp S)` is idempotent for every `s : S.carrier`. -/
theorem powSucc_idempExp_idem (S : FinSemigroup) (s : S.carrier) :
    S.mul (powSucc S s (idempExp S - 1)) (powSucc S s (idempExp S - 1)) =
      powSucc S s (idempExp S - 1) := by
  have hge2 := idempExp_ge_two S
  let n := S.fin.elems.length
  match fin_pigeonhole S.fin (Nat.le_refl n) (fun k => powSucc S s k) with
  | Exists.intro i (Exists.intro j (And.intro hij (And.intro hjn hpow))) =>
    let d := j - i
    have hd_pos : 1 <= d := by omega
    have hd_le : d <= n + 1 := by omega
    match dvd_fact (n + 1) d hd_pos hd_le with
    | Exists.intro m hm =>
      have hij_eq : i + d = j := by omega
      have heq : powSucc S s i = powSucc S s (i + d) := by rw [hij_eq]; exact hpow
      have hle_m : i <= idempExp S - 1 := by
        have h1 : n + 1 <= idempExp S := self_le_fact (n + 1)
        omega
      let k := (idempExp S - 1) - i
      have hik : i + k = idempExp S - 1 := by omega
      have hper := powSucc_period_mul S s heq k m
      rw [hik] at hper
      have hfact : m * d = idempExp S := by rw [Nat.mul_comm]; exact hm.symm
      have hadd_eq : (idempExp S - 1) + (idempExp S - 1) + 1 = (idempExp S - 1) + m * d := by
        rw [hfact]
        omega
      rw [<- powSucc_add, hadd_eq, <- hper]


/-! ## Section 4: Recognition, Pseudo-Varieties (Def 4), and Forward Closure (Thm 5) -/

/-- Acceptance predicate on `Option S.carrier`. -/
def optMem {S : FinSemigroup} (T : S.carrier -> Prop) : Option S.carrier -> Prop
  | none => False
  | some s => T s

/-- A finite semigroup `S` with homomorphism `alpha : A -> S` and accepting set `T`
    recognises `L subset A^+`. -/
def Recognises (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier)
    (T : S.carrier -> Prop) (L : PosLang A) : Prop :=
  forall w : List A, L.mem w <-> optMem T (evalOpt S alpha w)

/-- A positive language `L` is regular (`in REG`) iff recognised by some `FinSemigroup`. -/
def IsRegular {A : Type} [DecidableEq A] [FinType A] (L : PosLang A) : Prop :=
  Exists fun S : FinSemigroup => Exists fun alpha : A -> S.carrier =>
    Exists fun T : S.carrier -> Prop => Recognises S alpha T L

/-- The language class `Rec(V)` corresponding to a class `V` of finite semigroups. -/
def Rec (V : FinSemigroup -> Prop) : LangClass :=
  fun {A : Type} _ _ L =>
    Exists fun S : FinSemigroup => V S /\
      Exists fun alpha : A -> S.carrier => Exists fun T : S.carrier -> Prop => Recognises S alpha T L

/-- Nonempty sub-semigroup of `S` carved out by a multiplicatively closed decidable predicate `P`. -/
def subFinSemigroup (S : FinSemigroup) (P : S.carrier -> Prop) [DecidablePred P]
    (hclosed : forall a b, P a -> P b -> P (S.mul a b))
    (hne : Exists fun a : S.carrier => P a) : FinSemigroup where
  carrier := { a : S.carrier // P a }
  decEq := inferInstance
  fin := inferInstance
  mul := fun a b => Subtype.mk (S.mul a.1 b.1) (hclosed a.1 b.1 a.2 b.2)
  mul_assoc := fun a b c => Subtype.ext (S.mul_assoc a.1 b.1 c.1)
  nonempty := by
    match hne with
    | Exists.intro a ha =>
      intro hnil
      have hmem : Membership.mem (inferInstance : FinType { a : S.carrier // P a }).elems
          (Subtype.mk a ha) := FinType.complete (Subtype.mk a ha)
      rw [hnil] at hmem
      exact List.not_mem_nil hmem

/-- Direct product `S1 x S2` of two finite semigroups. -/
def prodFinSemigroup (S1 S2 : FinSemigroup) : FinSemigroup where
  carrier := Prod S1.carrier S2.carrier
  decEq := inferInstance
  fin := inferInstance
  mul := fun x y => (S1.mul x.1 y.1, S2.mul x.2 y.2)
  mul_assoc := fun x y z => Prod.ext (S1.mul_assoc x.1 y.1 z.1) (S2.mul_assoc x.2 y.2 z.2)
  nonempty := by
    have h1 := List.exists_mem_of_ne_nil S1.fin.elems S1.nonempty
    have h2 := List.exists_mem_of_ne_nil S2.fin.elems S2.nonempty
    match h1, h2 with
    | Exists.intro a _, Exists.intro b _ =>
      intro hnil
      have hmem : Membership.mem (inferInstance : FinType (Prod S1.carrier S2.carrier)).elems (a, b) :=
        FinType.complete (a, b)
      rw [hnil] at hmem
      exact List.not_mem_nil hmem

/-- **Definition 4 (Pseudo-variety of finite semigroups):** closed under nonempty
    sub-semigroups, binary products, and surjective homomorphic images. -/
structure PseudoVariety (V : FinSemigroup -> Prop) : Prop where
  sub : forall (S : FinSemigroup) (P : S.carrier -> Prop) [DecidablePred P]
      (hclosed : forall a b, P a -> P b -> P (S.mul a b))
      (hne : Exists fun a : S.carrier => P a),
    V S -> V (subFinSemigroup S P hclosed hne)
  prod : forall S1 S2, V S1 -> V S2 -> V (prodFinSemigroup S1 S2)
  quot : forall S1 S2 (phi : S1.carrier -> S2.carrier),
    (forall a b, phi (S1.mul a b) = S2.mul (phi a) (phi b)) ->
    (forall y : S2.carrier, Exists fun x : S1.carrier => phi x = y) ->
    V S1 -> V S2

/-- The two-element idempotent commutative semigroup `({false, true}, max)`. -/
def semigroup2Max : FinSemigroup where
  carrier := Bool
  decEq := inferInstance
  fin := inferInstance
  mul := Bool.or
  mul_assoc := Bool.or_assoc
  nonempty := by decide

/-- `Rec V` contains `emptyLang` whenever `V` is nonempty. -/
theorem rec_emptyLang {V : FinSemigroup -> Prop} (hV : Exists fun S => V S)
    {A : Type} [DecidableEq A] [FinType A] : Rec V (emptyLang A) := by
  match hV with
  | Exists.intro S hVS =>
    match List.exists_mem_of_ne_nil S.fin.elems S.nonempty with
    | Exists.intro s0 _ =>
      refine Exists.intro S (And.intro hVS (Exists.intro (fun _ => s0) (Exists.intro (fun _ => False) ?_)))
      intro w
      simp only [emptyLang]
      constructor
      . intro h; exact False.elim h
      . intro h
        cases h0 : evalOpt S (fun _ => s0) w <;> rw [h0] at h
        . exact h
        . exact h

/-- `Rec V` contains `fullLang` (`A^+`) whenever `V` is nonempty. -/
theorem rec_fullLang {V : FinSemigroup -> Prop} (hV : Exists fun S => V S)
    {A : Type} [DecidableEq A] [FinType A] : Rec V (fullLang A) := by
  match hV with
  | Exists.intro S hVS =>
    match List.exists_mem_of_ne_nil S.fin.elems S.nonempty with
    | Exists.intro s0 _ =>
      refine Exists.intro S (And.intro hVS (Exists.intro (fun _ => s0) (Exists.intro (fun _ => True) ?_)))
      intro w
      simp only [fullLang]
      constructor
      . intro hw
        rw [evalOpt_eq_some_evalNe S (fun _ => s0) w hw]
        trivial
      . intro h hw
        have hn := (evalOpt_eq_none_iff S (fun _ => s0) w).mpr hw
        rw [hn] at h
        exact h

/-- `Rec V` is closed under positive complement (`Theorem 5`, Boolean ops). -/
theorem rec_complLang {V : FinSemigroup -> Prop}
    {A : Type} [DecidableEq A] [FinType A] {L : PosLang A}
    (hL : Rec V L) : Rec V (complLang L) := by
  match hL with
  | Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec))) =>
    refine Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro (fun s => Not (T s)) ?_)))
    intro w
    simp only [complLang, hrec w]
    cases h : evalOpt S alpha w with
    | none =>
        have hw : w = [] := (evalOpt_eq_none_iff S alpha w).mp h
        simp [optMem, hw]
    | some s =>
        have hw : Not (w = []) := fun hnil => by
          have h1 := (evalOpt_eq_none_iff S alpha w).mpr hnil
          rw [h1] at h
          cases h
        simp [optMem, hw]

/-- Product evaluation decomposes cleanly into component evaluations. -/
theorem evalOpt_prod {S1 S2 : FinSemigroup} {A : Type}
    (a1 : A -> S1.carrier) (a2 : A -> S2.carrier) :
    forall w : List A,
      evalOpt (prodFinSemigroup S1 S2) (fun x => (a1 x, a2 x)) w =
        match evalOpt S1 a1 w, evalOpt S2 a2 w with
        | some s1, some s2 => some (s1, s2)
        | _, _ => none
  | [] => rfl
  | a :: w => by
      simp only [evalOpt]
      rw [evalOpt_prod a1 a2 w]
      cases h1 : evalOpt S1 a1 w with
      | none =>
          have hw : w = [] := (evalOpt_eq_none_iff S1 a1 w).mp h1
          have h2 : evalOpt S2 a2 w = none := (evalOpt_eq_none_iff S2 a2 w).mpr hw
          simp [h2, optMul, prodFinSemigroup]
      | some s1 =>
          cases h2 : evalOpt S2 a2 w with
          | none =>
              have hw : w = [] := (evalOpt_eq_none_iff S2 a2 w).mp h2
              have h1' : evalOpt S1 a1 w = none := (evalOpt_eq_none_iff S1 a1 w).mpr hw
              rw [h1'] at h1
              cases h1
          | some s2 => simp [optMul, prodFinSemigroup]

/-- `Rec V` is closed under union (`Theorem 5`, Boolean ops). -/
theorem rec_unionLang {V : FinSemigroup -> Prop} (hPV : PseudoVariety V)
    {A : Type} [DecidableEq A] [FinType A] {L1 L2 : PosLang A}
    (h1 : Rec V L1) (h2 : Rec V L2) : Rec V (unionLang L1 L2) := by
  match h1, h2 with
  | Exists.intro S1 (And.intro hVS1 (Exists.intro a1 (Exists.intro T1 hr1))),
    Exists.intro S2 (And.intro hVS2 (Exists.intro a2 (Exists.intro T2 hr2))) =>
    refine Exists.intro (prodFinSemigroup S1 S2) (And.intro (hPV.prod S1 S2 hVS1 hVS2) ?_)
    refine Exists.intro (fun x => (a1 x, a2 x)) (Exists.intro (fun p => T1 p.1 \/ T2 p.2) ?_)
    intro w
    simp only [unionLang, hr1 w, hr2 w]
    rw [evalOpt_prod a1 a2 w]
    cases e1 : evalOpt S1 a1 w with
    | none =>
        have hw : w = [] := (evalOpt_eq_none_iff S1 a1 w).mp e1
        have e2 : evalOpt S2 a2 w = none := (evalOpt_eq_none_iff S2 a2 w).mpr hw
        simp [e2, optMem]
    | some s1 =>
        cases e2 : evalOpt S2 a2 w with
        | none =>
            have hw : w = [] := (evalOpt_eq_none_iff S2 a2 w).mp e2
            have e1' : evalOpt S1 a1 w = none := (evalOpt_eq_none_iff S1 a1 w).mpr hw
            rw [e1'] at e1
            cases e1
        | some s2 => simp [optMem]

/-- `Rec V` is closed under intersection (`Theorem 5`, Boolean ops). -/
theorem rec_interLang {V : FinSemigroup -> Prop} (hPV : PseudoVariety V)
    {A : Type} [DecidableEq A] [FinType A] {L1 L2 : PosLang A}
    (h1 : Rec V L1) (h2 : Rec V L2) : Rec V (interLang L1 L2) := by
  match h1, h2 with
  | Exists.intro S1 (And.intro hVS1 (Exists.intro a1 (Exists.intro T1 hr1))),
    Exists.intro S2 (And.intro hVS2 (Exists.intro a2 (Exists.intro T2 hr2))) =>
    refine Exists.intro (prodFinSemigroup S1 S2) (And.intro (hPV.prod S1 S2 hVS1 hVS2) ?_)
    refine Exists.intro (fun x => (a1 x, a2 x)) (Exists.intro (fun p => T1 p.1 /\ T2 p.2) ?_)
    intro w
    simp only [interLang, hr1 w, hr2 w]
    rw [evalOpt_prod a1 a2 w]
    cases e1 : evalOpt S1 a1 w with
    | none =>
        have hw : w = [] := (evalOpt_eq_none_iff S1 a1 w).mp e1
        have e2 : evalOpt S2 a2 w = none := (evalOpt_eq_none_iff S2 a2 w).mpr hw
        simp [e2, optMem]
    | some s1 =>
        cases e2 : evalOpt S2 a2 w with
        | none =>
            have hw : w = [] := (evalOpt_eq_none_iff S2 a2 w).mp e2
            have e1' : evalOpt S1 a1 w = none := (evalOpt_eq_none_iff S1 a1 w).mpr hw
            rw [e1'] at e1
            cases e1
        | some s2 => simp [optMem]

/-- `Rec V` is closed under set difference. -/
theorem rec_diffLang {V : FinSemigroup -> Prop} (hPV : PseudoVariety V)
    {A : Type} [DecidableEq A] [FinType A] {L1 L2 : PosLang A}
    (h1 : Rec V L1) (h2 : Rec V L2) : Rec V (diffLang L1 L2) := by
  have heq : diffLang L1 L2 = interLang L1 (complLang L2) := by
    apply PosLang.ext
    intro w
    simp only [diffLang, interLang, complLang]
    constructor
    . intro h; exact And.intro h.1 (And.intro (L1.nonempty h.1) h.2)
    . intro h; exact And.intro h.1 h.2.2
  rw [heq]
  exact rec_interLang hPV h1 (rec_complLang h2)

/-- `Rec V` is closed under finite unions. -/
theorem rec_listUnionLang {V : FinSemigroup -> Prop} (hPV : PseudoVariety V) (hV : Exists fun S => V S)
    {A : Type} [DecidableEq A] [FinType A] :
    forall Ls : List (PosLang A), (forall L, Membership.mem Ls L -> Rec V L) -> Rec V (listUnionLang A Ls)
  | [], _ => rec_emptyLang hV
  | L :: Ls, h => rec_unionLang hPV (h L List.mem_cons_self)
      (rec_listUnionLang hPV hV Ls (fun L' hm => h L' (List.mem_cons_of_mem L hm)))

/-- `Rec V` is closed under finite intersections inside `A^+`. -/
theorem rec_listInterLang {V : FinSemigroup -> Prop} (hPV : PseudoVariety V) (hV : Exists fun S => V S)
    {A : Type} [DecidableEq A] [FinType A] :
    forall Ls : List (PosLang A), (forall L, Membership.mem Ls L -> Rec V L) -> Rec V (listInterLang A Ls)
  | [], _ => rec_fullLang hV
  | L :: Ls, h => rec_interLang hPV (h L List.mem_cons_self)
      (rec_listInterLang hPV hV Ls (fun L' hm => h L' (List.mem_cons_of_mem L hm)))

/-- `Rec V` is closed under left quotients (`Theorem 5`). -/
theorem rec_leftQuotLang {V : FinSemigroup -> Prop}
    {A : Type} [DecidableEq A] [FinType A] {u : List A} (hu : Not (u = [])) {L : PosLang A}
    (hL : Rec V L) : Rec V (leftQuotLang u L) := by
  match hL with
  | Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec))) =>
    let su := evalNe S alpha u hu
    refine Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro (fun s => T (S.mul su s)) ?_)))
    intro w
    simp only [leftQuotLang, hrec (u ++ w), evalOpt_append]
    rw [evalOpt_eq_some_evalNe S alpha u hu]
    cases hw : evalOpt S alpha w with
    | none =>
        have hnil := (evalOpt_eq_none_iff S alpha w).mp hw
        simp [optMem, hnil]
    | some sw =>
        have hwne : Not (w = []) := fun h => by
          have h1 := (evalOpt_eq_none_iff S alpha w).mpr h
          rw [h1] at hw
          cases hw
        simp [optMem, optMul, su, hwne]

/-- `Rec V` is closed under right quotients (`Theorem 5`). -/
theorem rec_rightQuotLang {V : FinSemigroup -> Prop}
    {A : Type} [DecidableEq A] [FinType A] {L : PosLang A} {u : List A} (hu : Not (u = []))
    (hL : Rec V L) : Rec V (rightQuotLang L u) := by
  match hL with
  | Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec))) =>
    let su := evalNe S alpha u hu
    refine Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro (fun s => T (S.mul s su)) ?_)))
    intro w
    simp only [rightQuotLang, hrec (w ++ u), evalOpt_append]
    rw [evalOpt_eq_some_evalNe S alpha u hu]
    cases hw : evalOpt S alpha w with
    | none =>
        have hnil := (evalOpt_eq_none_iff S alpha w).mp hw
        simp [optMem, hnil]
    | some sw =>
        have hwne : Not (w = []) := fun h => by
          have h1 := (evalOpt_eq_none_iff S alpha w).mpr h
          rw [h1] at hw
          cases hw
        simp [optMem, optMul, su, hwne]

/-- `evalOpt` commutes with non-erasing `flatMap` homomorphisms. -/
theorem evalOpt_flatMap (S : FinSemigroup) {A B : Type} (phi : A -> List B)
    (hphi : forall a, Not (phi a = [])) (alpha : B -> S.carrier) :
    forall w : List A,
      evalOpt S alpha (w.flatMap phi) = evalOpt S (fun a => evalNe S alpha (phi a) (hphi a)) w
  | [] => rfl
  | a :: w => by
      simp only [List.flatMap_cons, evalOpt_append, evalOpt]
      rw [evalOpt_flatMap S phi hphi alpha w, evalOpt_eq_some_evalNe S alpha (phi a) (hphi a)]

/-- `Rec V` is closed under preimages of non-erasing homomorphisms (`Theorem 5`). -/
theorem rec_preimageHomLang {V : FinSemigroup -> Prop}
    {A B : Type} [DecidableEq A] [FinType A] [DecidableEq B] [FinType B]
    (phi : A -> List B) (hphi : forall a, Not (phi a = [])) {L : PosLang B}
    (hL : Rec V L) : Rec V (preimageHomLang phi L) := by
  match hL with
  | Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec))) =>
    let beta : A -> S.carrier := fun a => evalNe S alpha (phi a) (hphi a)
    refine Exists.intro S (And.intro hVS (Exists.intro beta (Exists.intro T ?_)))
    intro w
    simp only [preimageHomLang, hrec (w.flatMap phi), evalOpt_flatMap S phi hphi alpha w]
    cases hw : evalOpt S beta w with
    | none =>
        have hnil := (evalOpt_eq_none_iff S beta w).mp hw
        simp [optMem, hnil]
    | some sw =>
        have hwne : Not (w = []) := fun h => by
          have h1 := (evalOpt_eq_none_iff S beta w).mpr h
          rw [h1] at hw
          cases hw
        simp [optMem, hwne]

/-- `Rec V` is closed under preimages of letter-to-letter maps. -/
theorem rec_preimageLetterLang {V : FinSemigroup -> Prop}
    {A B : Type} [DecidableEq A] [FinType A] [DecidableEq B] [FinType B]
    (f : A -> B) {L : PosLang B} (hL : Rec V L) : Rec V (preimageLetterLang f L) := by
  match hL with
  | Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec))) =>
    refine Exists.intro S (And.intro hVS (Exists.intro (fun a => alpha (f a)) (Exists.intro T ?_)))
    intro w
    simp only [preimageLetterLang, hrec (w.map f), evalOpt_map]

/-- Recognition transfers across extensional language equality. -/
theorem rec_of_ext {V : FinSemigroup -> Prop}
    {A : Type} [DecidableEq A] [FinType A] {L1 L2 : PosLang A}
    (h : forall w, L1.mem w <-> L2.mem w) (hL1 : Rec V L1) : Rec V L2 := by
  rw [<- PosLang.ext h]
  exact hL1

/-- The class of all finite semigroups forms a nonempty pseudo-variety (`Rec All = REG`). -/
def AllFinSemigroups : FinSemigroup -> Prop := fun _ => True

/-- `AllFinSemigroups` is a pseudo-variety. -/
theorem allFinSemigroups_pseudoVariety : PseudoVariety AllFinSemigroups where
  sub := fun _ _ _ _ _ _ => trivial
  prod := fun _ _ _ _ => trivial
  quot := fun _ _ _ _ _ _ => trivial

/-- `Rec AllFinSemigroups` coincides extensionally with `IsRegular`. -/
theorem rec_allFinSemigroups_iff_isRegular {A : Type} [DecidableEq A] [FinType A] (L : PosLang A) :
    Rec AllFinSemigroups L <-> IsRegular L := by
  constructor
  . intro h
    match h with
    | Exists.intro S (And.intro _ (Exists.intro a (Exists.intro T hr))) =>
      exact Exists.intro S (Exists.intro a (Exists.intro T hr))
  . intro h
    match h with
    | Exists.intro S (Exists.intro a (Exists.intro T hr)) =>
      exact Exists.intro S (And.intro trivial (Exists.intro a (Exists.intro T hr)))

/-! ## Section 5: Repaired Delimiter Projection Lemma (`Fact 16`, `[LhoteMS19-P2-1]`) -/

/-- Mapping an injective function over lists is injective. -/
theorem list_map_inj {A B : Type} {f : A -> B} (hinj : forall x y, f x = f y -> x = y) :
    forall {l1 l2 : List A}, l1.map f = l2.map f -> l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: l1, y :: l2, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hinj x y h.1, list_map_inj hinj h.2]

/-- Embed `Prod A B` pairs into `Prod (Option A) B` via `some`. -/
def liftWordSome {A B : Type} (u : List (Prod A B)) : List (Prod (Option A) B) :=
  u.map (fun p => (some p.1, p.2))

/-- Pair an `A`-word with a constant symbol `blankB` inside `Prod (Option A) B`. -/
def blankWord {A B : Type} (blankB : B) (v : List A) : List (Prod (Option A) B) :=
  v.map (fun a => (some a, blankB))

/-- `Prod.fst` projection of `liftWordSome u`. -/
theorem liftWordSome_map_fst {A B : Type} (u : List (Prod A B)) :
    (liftWordSome u).map Prod.fst = (u.map Prod.fst).map some := by
  induction u with
  | nil => rfl
  | cons p ps ih => simp [liftWordSome]

/-- `Prod.snd` projection of `liftWordSome u`. -/
theorem liftWordSome_map_snd {A B : Type} (u : List (Prod A B)) :
    (liftWordSome u).map Prod.snd = u.map Prod.snd := by
  induction u with
  | nil => rfl
  | cons p ps ih => simp [liftWordSome]

/-- `Prod.fst` projection of `blankWord blankB v`. -/
theorem blankWord_map_fst {A B : Type} (blankB : B) (v : List A) :
    (blankWord blankB v).map Prod.fst = v.map some := by
  induction v with
  | nil => rfl
  | cons a vs ih => simp [blankWord]

/-- `Prod.snd` projection of `blankWord blankB v`. -/
theorem blankWord_map_snd {A B : Type} (blankB : B) (v : List A) :
    (blankWord blankB v).map Prod.snd = List.replicate v.length blankB := by
  induction v with
  | nil => rfl
  | cons a vs ih =>
      simp only [blankWord, List.map_cons, List.length_cons, List.replicate_succ]
      exact congrArg (fun t => blankB :: t) ih

/-- Semigroup evaluation of `blankWord blankB v` matches `beta a = alpha (some a, blankB)`. -/
theorem evalOpt_blankWord (S : FinSemigroup) {A B : Type}
    (alpha : Prod (Option A) B -> S.carrier) (blankB : B) (v : List A) :
    evalOpt S alpha (blankWord blankB v) = evalOpt S (fun a => alpha (some a, blankB)) v := by
  simp [blankWord, evalOpt_map]

/-- Left-delimited relation `R * (bullet, bullet) * (A, blank)^*` over `Option A x B`. -/
def factR1 {A B : Type} (bulletB blankB : B) (R : PosLang (Prod A B)) :
    PosLang (Prod (Option A) B) where
  mem := fun z => Exists fun u : List (Prod A B) => Exists fun v : List A =>
    R.mem u /\ z = liftWordSome u ++ [(none, bulletB)] ++ blankWord blankB v
  nonempty := fun h hw => by
    match h with
    | Exists.intro u (Exists.intro v (And.intro _ hz)) =>
      rw [hz] at hw
      simp at hw

/-- Right-delimited relation `(A, blank)^* * (bullet, bullet) * R` over `Option A x B`. -/
def factR2 {A B : Type} (bulletB blankB : B) (R : PosLang (Prod A B)) :
    PosLang (Prod (Option A) B) where
  mem := fun z => Exists fun v : List A => Exists fun u : List (Prod A B) =>
    R.mem u /\ z = blankWord blankB v ++ [(none, bulletB)] ++ liftWordSome u
  nonempty := fun h hw => by
    match h with
    | Exists.intro v (Exists.intro u (And.intro _ hz)) =>
      rw [hz] at hw
      simp at hw

/-- Splitting at the unique fresh `none` delimiter in `Option A` is injective. -/
theorem split_none_unique {A : Type} :
    forall (l1 l2 r1 r2 : List A),
      l1.map some ++ [none] ++ r1.map some = l2.map some ++ [none] ++ r2.map some ->
      l1 = l2 /\ r1 = r2
  | [], [], _, _, h => by
      simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at h
      exact And.intro rfl (list_map_inj (fun _ _ he => Option.some.inj he) h.2)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a1 :: l1, a2 :: l2, r1, r2, h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      have ha : a1 = a2 := Option.some.inj h.1
      subst ha
      have ih := split_none_unique l1 l2 r1 r2 h.2
      exact And.intro (congrArg (fun t => a1 :: t) ih.1) ih.2

/-- Helper for `Fact 16`: contradiction when `z in factR1`. -/
theorem fact16_contra_r1 {S : FinSemigroup} {A B : Type}
    (alpha : Prod (Option A) B -> S.carrier) (T : S.carrier -> Prop)
    (bulletB blankB : B) (R : PosLang (Prod A B))
    (F : PosLang (Prod (Option A) B))
    (hsub : forall z, F.mem z -> (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)).mem z)
    (hproj : projLang F = projLang (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)))
    (hfunc : IsFunctional F)
    (hrec : Recognises S alpha T F)
    (hnonblank : forall z, R.mem z -> Not (z.map Prod.snd = List.replicate z.length blankB))
    {w1 w2 : List A} (hw1 : (projLang R).mem w1) (hw2 : Not ((projLang R).mem w2))
    (heval : evalOpt S (fun a => alpha (some a, blankB)) w1 =
             evalOpt S (fun a => alpha (some a, blankB)) w2)
    {u : List (Prod A B)} {v : List A} (hu : R.mem u)
    (hz_eq : w1.map some ++ [none] ++ w1.map some =
      (liftWordSome u ++ [(none, bulletB)] ++ blankWord blankB v).map Prod.fst)
    (hzF : F.mem (liftWordSome u ++ [(none, bulletB)] ++ blankWord blankB v)) : False := by
  have hz_split : (u.map Prod.fst).map some ++ [none] ++ v.map some =
      w1.map some ++ [none] ++ w1.map some := by
    simpa [List.map_append, liftWordSome_map_fst, blankWord_map_fst] using hz_eq.symm
  have hsp := split_none_unique (u.map Prod.fst) w1 v w1 hz_split
  have hufst : u.map Prod.fst = w1 := hsp.1
  match hw1 with
  | Exists.intro u0 (And.intro hu0 hu0fst) =>
    let z2w := blankWord blankB w2 ++ [(none, bulletB)] ++ liftWordSome u0
    have hz2P : (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)).mem z2w :=
      Or.inr (Exists.intro w2 (Exists.intro u0 (And.intro hu0 rfl)))
    have hw'P : (projLang (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R))).mem
        (z2w.map Prod.fst) :=
      Exists.intro z2w (And.intro hz2P rfl)
    rw [<- hproj] at hw'P
    match hw'P with
    | Exists.intro z' (And.intro hz'F hz'fst) =>
      have hw'fst : z2w.map Prod.fst = w2.map some ++ [none] ++ w1.map some := by
        simp [z2w, List.map_append, blankWord_map_fst, liftWordSome_map_fst, hu0fst]
      rw [hw'fst] at hz'fst
      cases hsub z' hz'F with
      | inl hz'1 =>
          match hz'1 with
          | Exists.intro u' (Exists.intro v' (And.intro hu' hz'eq)) =>
            rw [hz'eq] at hz'fst
            have hsp' : (u'.map Prod.fst).map some ++ [none] ++ v'.map some =
                w2.map some ++ [none] ++ w1.map some := by
              simpa [List.map_append, liftWordSome_map_fst, blankWord_map_fst] using hz'fst
            exact hw2 (Exists.intro u' (And.intro hu' (split_none_unique _ w2 v' w1 hsp').1))
      | inr hz'2 =>
          match hz'2 with
          | Exists.intro v' (Exists.intro u' (And.intro hu' hz'eq)) =>
            rw [hz'eq] at hz'fst
            have hsp' : v'.map some ++ [none] ++ (u'.map Prod.fst).map some =
                w2.map some ++ [none] ++ w1.map some := by
              simpa [List.map_append, blankWord_map_fst, liftWordSome_map_fst] using hz'fst
            have hsp2 := split_none_unique v' w2 (u'.map Prod.fst) w1 hsp'
            have hv' : v' = w2 := hsp2.1
            have hu'fst : u'.map Prod.fst = w1 := hsp2.2
            let z_alt := blankWord blankB w1 ++ [(none, bulletB)] ++ liftWordSome u'
            have heval_alt : evalOpt S alpha z_alt = evalOpt S alpha z' := by
              rw [hz'eq, hv']
              simp only [z_alt, evalOpt_append, evalOpt_blankWord, heval]
            have hz_altF : F.mem z_alt := by
              rw [hrec z_alt, heval_alt, <- hrec z']
              exact hz'F
            have hz_alt_fst : z_alt.map Prod.fst =
                (liftWordSome u ++ [(none, bulletB)] ++ blankWord blankB v).map Prod.fst := by
              rw [<- hz_eq]
              simp [z_alt, List.map_append, blankWord_map_fst, liftWordSome_map_fst, hu'fst]
            have hsnd := congrArg (List.map Prod.snd) (hfunc z_alt _ hz_altF hzF hz_alt_fst)
            simp only [z_alt, List.map_append, blankWord_map_snd, liftWordSome_map_snd,
              List.map_cons, List.map_nil] at hsnd
            have hlen : (List.replicate w1.length blankB).length = (u.map Prod.snd).length := by
              simp [<- hufst]
            have hpref := List.append_inj_left
              (by simpa [List.append_assoc] using hsnd) hlen
            have hlen_u : u.length = w1.length := by rw [<- hufst]; simp
            rw [<- hlen_u] at hpref
            exact hnonblank u hu hpref.symm

/-- Symmetric helper for `Fact 16`: contradiction when `z in factR2`. -/
theorem fact16_contra_r2 {S : FinSemigroup} {A B : Type}
    (alpha : Prod (Option A) B -> S.carrier) (T : S.carrier -> Prop)
    (bulletB blankB : B) (R : PosLang (Prod A B))
    (F : PosLang (Prod (Option A) B))
    (hsub : forall z, F.mem z -> (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)).mem z)
    (hproj : projLang F = projLang (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)))
    (hfunc : IsFunctional F)
    (hrec : Recognises S alpha T F)
    (hnonblank : forall z, R.mem z -> Not (z.map Prod.snd = List.replicate z.length blankB))
    {w1 w2 : List A} (hw1 : (projLang R).mem w1) (hw2 : Not ((projLang R).mem w2))
    (heval : evalOpt S (fun a => alpha (some a, blankB)) w1 =
             evalOpt S (fun a => alpha (some a, blankB)) w2)
    {v : List A} {u : List (Prod A B)} (hu : R.mem u)
    (hz_eq : w1.map some ++ [none] ++ w1.map some =
      (blankWord blankB v ++ [(none, bulletB)] ++ liftWordSome u).map Prod.fst)
    (hzF : F.mem (blankWord blankB v ++ [(none, bulletB)] ++ liftWordSome u)) : False := by
  have hz_split : v.map some ++ [none] ++ (u.map Prod.fst).map some =
      w1.map some ++ [none] ++ w1.map some := by
    simpa [List.map_append, blankWord_map_fst, liftWordSome_map_fst] using hz_eq.symm
  have hsp := split_none_unique v w1 (u.map Prod.fst) w1 hz_split
  have hv : v = w1 := hsp.1
  have hufst : u.map Prod.fst = w1 := hsp.2
  match hw1 with
  | Exists.intro u0 (And.intro hu0 hu0fst) =>
    let z1w := liftWordSome u0 ++ [(none, bulletB)] ++ blankWord blankB w2
    have hz1P : (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)).mem z1w :=
      Or.inl (Exists.intro u0 (Exists.intro w2 (And.intro hu0 rfl)))
    have hw'P : (projLang (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R))).mem
        (z1w.map Prod.fst) :=
      Exists.intro z1w (And.intro hz1P rfl)
    rw [<- hproj] at hw'P
    match hw'P with
    | Exists.intro z' (And.intro hz'F hz'fst) =>
      have hw'fst : z1w.map Prod.fst = w1.map some ++ [none] ++ w2.map some := by
        simp [z1w, List.map_append, liftWordSome_map_fst, blankWord_map_fst, hu0fst]
      rw [hw'fst] at hz'fst
      cases hsub z' hz'F with
      | inr hz'2 =>
          match hz'2 with
          | Exists.intro v' (Exists.intro u' (And.intro hu' hz'eq)) =>
            rw [hz'eq] at hz'fst
            have hsp' : v'.map some ++ [none] ++ (u'.map Prod.fst).map some =
                w1.map some ++ [none] ++ w2.map some := by
              simpa [List.map_append, blankWord_map_fst, liftWordSome_map_fst] using hz'fst
            exact hw2 (Exists.intro u' (And.intro hu' (split_none_unique v' w1 _ w2 hsp').2))
      | inl hz'1 =>
          match hz'1 with
          | Exists.intro u' (Exists.intro v' (And.intro hu' hz'eq)) =>
            rw [hz'eq] at hz'fst
            have hsp' : (u'.map Prod.fst).map some ++ [none] ++ v'.map some =
                w1.map some ++ [none] ++ w2.map some := by
              simpa [List.map_append, liftWordSome_map_fst, blankWord_map_fst] using hz'fst
            have hsp2 := split_none_unique (u'.map Prod.fst) w1 v' w2 hsp'
            have hu'fst : u'.map Prod.fst = w1 := hsp2.1
            have hv' : v' = w2 := hsp2.2
            let z_alt := liftWordSome u' ++ [(none, bulletB)] ++ blankWord blankB w1
            have heval_alt : evalOpt S alpha z_alt = evalOpt S alpha z' := by
              rw [hz'eq, hv']
              simp only [z_alt, evalOpt_append, evalOpt_blankWord, heval]
            have hz_altF : F.mem z_alt := by
              rw [hrec z_alt, heval_alt, <- hrec z']
              exact hz'F
            have hz_alt_fst : z_alt.map Prod.fst =
                (blankWord blankB v ++ [(none, bulletB)] ++ liftWordSome u).map Prod.fst := by
              rw [<- hz_eq]
              simp [z_alt, List.map_append, liftWordSome_map_fst, blankWord_map_fst, hu'fst]
            have hsnd := congrArg (List.map Prod.snd) (hfunc z_alt _ hz_altF hzF hz_alt_fst)
            simp only [z_alt, List.map_append, liftWordSome_map_snd, blankWord_map_snd,
              List.map_cons, List.map_nil] at hsnd
            have hlen_u' : u'.length = w1.length := by rw [<- hu'fst]; simp
            have hlen_left : (u'.map Prod.snd ++ [bulletB]).length =
                (List.replicate v.length blankB ++ [bulletB]).length := by
              simp [hv, hlen_u']
            have hsnd' : (u'.map Prod.snd ++ [bulletB]) ++ List.replicate w1.length blankB =
                (List.replicate v.length blankB ++ [bulletB]) ++ u.map Prod.snd := by
              simpa [List.append_assoc] using hsnd
            have hs_tail := List.append_inj_right hsnd' hlen_left
            have hlen_u : u.length = w1.length := by rw [<- hufst]; simp
            rw [<- hlen_u] at hs_tail
            exact hnonblank u hu hs_tail.symm

/-- **Fact 16 (Repaired Delimiter Projection, `[LhoteMS19-P2-1]`):**
    Assuming fresh `bullet` (`Option A`) and non-blankness of `R` (`pi != replicate |u| blank`),
    if `P = R1 union R2 in Rec V` and `Rec V` is self-uniformisable, then `Pi(R) in Rec V`. -/
theorem fact16_proj_in_rec {V : FinSemigroup -> Prop}
    (hunif : SelfUniformisable (Rec V))
    {A B : Type} [DecidableEq A] [FinType A] [DecidableEq B] [FinType B]
    (bulletB blankB : B) (R : PosLang (Prod A B))
    (hnonblank : forall z, R.mem z -> Not (z.map Prod.snd = List.replicate z.length blankB))
    (hP : Rec V (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R))) :
    Rec V (projLang R) := by
  let P := unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)
  match hunif P hP with
  | Exists.intro F (And.intro hrecF (And.intro hsub (And.intro hproj hfunc))) =>
    match hrecF with
    | Exists.intro S (And.intro hVS (Exists.intro alpha (Exists.intro T hrec))) =>
      let beta : A -> S.carrier := fun a => alpha (some a, blankB)
      let T' : S.carrier -> Prop := fun s =>
        Exists fun w : List A => (projLang R).mem w /\ evalOpt S beta w = some s
      refine Exists.intro S (And.intro hVS (Exists.intro beta (Exists.intro T' ?_)))
      intro w
      constructor
      . intro hw
        have hwne : Not (w = []) := (projLang R).nonempty hw
        rw [evalOpt_eq_some_evalNe S beta w hwne]
        exact Exists.intro w (And.intro hw (evalOpt_eq_some_evalNe S beta w hwne))
      . intro hopt
        cases hev : evalOpt S beta w with
        | none => rw [hev] at hopt; exact False.elim hopt
        | some sw =>
          rw [hev] at hopt
          change Exists fun w1 : List A => (projLang R).mem w1 /\ evalOpt S beta w1 = some sw at hopt
          match hopt with
          | Exists.intro w1 (And.intro hw1 hev1) =>
            by_cases hw_mem : (projLang R).mem w
            . exact hw_mem
            . exfalso
              have heval : evalOpt S beta w1 = evalOpt S beta w := by rw [hev1, hev]
              match hw1 with
              | Exists.intro u0 (And.intro hu0 hu0fst) =>
                let z0 := liftWordSome u0 ++ [(none, bulletB)] ++ blankWord blankB w1
                have hz0P : P.mem z0 := Or.inl (Exists.intro u0 (Exists.intro w1 (And.intro hu0 rfl)))
                have hmid_in_P : (projLang P).mem (w1.map some ++ [none] ++ w1.map some) := by
                  refine Exists.intro z0 (And.intro hz0P ?_)
                  simp [z0, List.map_append, liftWordSome_map_fst, blankWord_map_fst, hu0fst]
                rw [<- hproj] at hmid_in_P
                match hmid_in_P with
                | Exists.intro z (And.intro hzF hzfst) =>
                  cases hsub z hzF with
                  | inl hz1 =>
                      match hz1 with
                      | Exists.intro u (Exists.intro v (And.intro hu hzeq)) =>
                        rw [hzeq] at hzfst
                        exact fact16_contra_r1 alpha T bulletB blankB R F hsub hproj hfunc hrec
                          hnonblank (Exists.intro u0 (And.intro hu0 hu0fst)) hw_mem heval hu
                          hzfst.symm (by rw [<- hzeq]; exact hzF)
                  | inr hz2 =>
                      match hz2 with
                      | Exists.intro v (Exists.intro u (And.intro hu hzeq)) =>
                        rw [hzeq] at hzfst
                        exact fact16_contra_r2 alpha T bulletB blankB R F hsub hproj hfunc hrec
                          hnonblank (Exists.intro u0 (And.intro hu0 hu0fst)) hw_mem heval hu
                          hzfst.symm (by rw [<- hzeq]; exact hzF)

end PNP.LhoteMS19
