/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Lyndon Factorization, Non-Overlapping LZ77, and Domains Core

This module provides a self-contained, zero-Mathlib Lean 4 foundation for:
- Juha Karkkainen, Dominik Kempa, Yuto Nakashima, Simon J. Puglisi, and Arseny M. Shur,
  *"On the Size of Lempel-Ziv and Lyndon Factorizations"*,
  *STACS 2017*, LIPIcs Vol. 66, Article 45 (`doi:10.4230/LIPIcs.STACS.2017.45`,
  `arXiv:1611.08898v1`).

## Contents

1. **Decidable Strict Linear Order and Lexicographic Order (Section 1):**
   - `AlphabetOrder`, `alphaLt`, `lexLt`, `lexLe`, prefix and mismatch characterizations,
     and `lemma2_between` (Lemma 2: prefix trapping under lexicographic order).
2. **Lyndon Words and Chen-Fox-Lyndon Factorization (Section 2):**
   - `IsLyndon`, `isLyndon_append_of_lexLt`, constructive existence (`lyndonFact`),
     longest-Lyndon-prefix property, and uniqueness (`lyndonFact_unique`).
3. **Lyndon Runs and `Lemma 3` (Section 3):**
   - `repeatWord`, `LyndonRun`, `IsLyndonRuns`, constructive `lyndonRuns`,
     uniqueness (`lyndonRuns_unique`), and `lemma3_f_vs_F` (`j < i -> F_i < f_j`).
4. **Substrings, Run Offsets, Leftmost Occurrences, and `Lemma 4` (Section 4):**
   - `slice`, `OccursAt`, `IsLeftmostOcc`, `runStart`, `runBlock`, and `lemma4_prev_occ_part1`
     / `lemma4_prev_occ_part2`.
5. **Non-Overlapping LZ77 Factorization and Phrase Boundaries (Section 5):**
   - `IsLZ77No`, constructive greedy `lz77No`, uniqueness (`isLZ77No_unique`),
     `boundaryCount`, disjoint-interval superadditivity, and `no_boundary_implies_strict_prev_occ`.
6. **Domains, Extended Domains, and `Lemmas 6 and 8` (Section 6):**
   - `domStart`, `domSize`, `domInterval`, `extdomInterval`, `domAssocInterval`,
     `lemma6_domain_suffix`, `lemma6_domain_sub`, and `lemma8_domain_assoc_boundary`.
-/

set_option autoImplicit false

namespace PNP.KarkkainenKN17LyndonLZFoundationsCore

/-! ## Section 1: Strict Linear Order and Lexicographic Order -/

/-- A computable strict linear order on an alphabet type. -/
class AlphabetOrder (alpha : Type) where
  -- Boolean strict comparison on letters.
  ltBool : alpha -> alpha -> Bool
  -- Irreflexivity of strict letter order.
  lt_irrefl : forall a, ltBool a a = false
  -- Transitivity of strict letter order.
  lt_trans : forall a b c, ltBool a b = true -> ltBool b c = true -> ltBool a c = true
  -- Trichotomy of strict letter order.
  lt_trichotomy : forall a b, ltBool a b = true \/ a = b \/ ltBool b a = true

/-- Propositional strict comparison on alphabet letters. -/
def alphaLt {alpha : Type} [AlphabetOrder alpha] (a b : alpha) : Prop :=
  AlphabetOrder.ltBool a b = true

/-- Decidability of `alphaLt`. -/
instance instDecidableAlphaLt {alpha : Type} [AlphabetOrder alpha] (a b : alpha) :
    Decidable (alphaLt a b) :=
  inferInstanceAs (Decidable (AlphabetOrder.ltBool a b = true))

/-- Irreflexivity of `alphaLt`. -/
theorem alphaLt_irrefl {alpha : Type} [AlphabetOrder alpha] (a : alpha) : Not (alphaLt a a) := by
  unfold alphaLt
  rw [AlphabetOrder.lt_irrefl]
  intro h; cases h

/-- Transitivity of `alphaLt`. -/
theorem alphaLt_trans {alpha : Type} [AlphabetOrder alpha] {a b c : alpha}
    (h1 : alphaLt a b) (h2 : alphaLt b c) : alphaLt a c :=
  AlphabetOrder.lt_trans a b c h1 h2

/-- Strict lexicographic order on finite strings. -/
def lexLt {alpha : Type} [AlphabetOrder alpha] : List alpha -> List alpha -> Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | a :: u, b :: v => alphaLt a b \/ (a = b /\ lexLt u v)

/-- Computable decision procedure for `lexLt`. -/
def decLexLt {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] :
    (u v : List alpha) -> Decidable (lexLt u v)
  | [], [] => isFalse (fun h => h)
  | [], _ :: _ => isTrue trivial
  | _ :: _, [] => isFalse (fun h => h)
  | a :: u, b :: v =>
    match decLexLt u v with
    | isTrue huv =>
      if hlt : alphaLt a b then isTrue (Or.inl hlt)
      else if heq : a = b then isTrue (Or.inr (And.intro heq huv))
      else isFalse (fun h => h.elim hlt (fun hr => heq hr.1))
    | isFalse huv =>
      if hlt : alphaLt a b then isTrue (Or.inl hlt)
      else isFalse (fun h => h.elim hlt (fun hr => huv hr.2))

/-- Decidability instance for `lexLt`. -/
instance instDecidableLexLt {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] :
    DecidableRel (lexLt (alpha := alpha)) := decLexLt

/-- Non-strict lexicographic order on finite strings. -/
def lexLe {alpha : Type} [AlphabetOrder alpha] (u v : List alpha) : Prop :=
  lexLt u v \/ u = v

/-- Decidability instance for `lexLe`. -/
instance instDecidableLexLe {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] :
    DecidableRel (lexLe (alpha := alpha)) := fun u v => by
  unfold lexLe; exact inferInstance

/-- Predicate asserting that `u` is a prefix of `v`. -/
def IsPrefix {alpha : Type} (u v : List alpha) : Prop :=
  exists w, u ++ w = v

/-- Strict lexicographic order is irreflexive. -/
theorem lexLt_irrefl {alpha : Type} [AlphabetOrder alpha] (u : List alpha) : Not (lexLt u u) := by
  induction u with
  | nil => intro h; exact h
  | cons a u ih =>
    intro h; cases h with
    | inl hlt => exact alphaLt_irrefl a hlt
    | inr hr => exact ih hr.2

/-- Strict lexicographic order is transitive. -/
theorem lexLt_trans {alpha : Type} [AlphabetOrder alpha] {u v w : List alpha}
    (h1 : lexLt u v) (h2 : lexLt v w) : lexLt u w := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => exact False.elim h1
    | cons _ _ => cases w with | nil => exact False.elim h2 | cons _ _ => exact trivial
  | cons a u ih =>
    cases v with
    | nil => exact False.elim h1
    | cons b v =>
      cases w with
      | nil => exact False.elim h2
      | cons c w =>
        cases h1 with
        | inl hab =>
          cases h2 with
          | inl hbc => exact Or.inl (alphaLt_trans hab hbc)
          | inr hbc => rw [<- hbc.1]; exact Or.inl hab
        | inr hab =>
          cases h2 with
          | inl hbc => rw [hab.1]; exact Or.inl hbc
          | inr hbc => exact Or.inr (And.intro (Eq.trans hab.1 hbc.1) (ih hab.2 hbc.2))

/-- Strict lexicographic order is asymmetric. -/
theorem lexLt_asymm {alpha : Type} [AlphabetOrder alpha] {u v : List alpha}
    (h1 : lexLt u v) (h2 : lexLt v u) : False :=
  lexLt_irrefl u (lexLt_trans h1 h2)

/-- Strict lexicographic order is trichotomous. -/
theorem lexLt_trichotomy {alpha : Type} [AlphabetOrder alpha] (u v : List alpha) :
    lexLt u v \/ u = v \/ lexLt v u := by
  induction u generalizing v with
  | nil =>
    cases v with | nil => exact Or.inr (Or.inl rfl) | cons _ _ => exact Or.inl trivial
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr (Or.inr trivial)
    | cons b v =>
      cases AlphabetOrder.lt_trichotomy a b with
      | inl hab => exact Or.inl (Or.inl hab)
      | inr hrest =>
        cases hrest with
        | inl hab =>
          subst hab
          cases ih v with
          | inl huv => exact Or.inl (Or.inr (And.intro rfl huv))
          | inr hr =>
            cases hr with
            | inl heq => subst heq; exact Or.inr (Or.inl rfl)
            | inr hvu => exact Or.inr (Or.inr (Or.inr (And.intro rfl hvu)))
        | inr hba => exact Or.inr (Or.inr (Or.inl hba))

/-- Non-strict lexicographic order is reflexive. -/
theorem lexLe_refl {alpha : Type} [AlphabetOrder alpha] (u : List alpha) : lexLe u u :=
  Or.inr rfl

/-- Non-strict lexicographic order is transitive. -/
theorem lexLe_trans {alpha : Type} [AlphabetOrder alpha] {u v w : List alpha}
    (h1 : lexLe u v) (h2 : lexLe v w) : lexLe u w := by
  cases h1 with
  | inl h1 => cases h2 with | inl h2 => exact Or.inl (lexLt_trans h1 h2) | inr h2 => subst h2; exact Or.inl h1
  | inr h1 => subst h1; exact h2

/-- Combining `lexLt` and `lexLe` yields `lexLt`. -/
theorem lexLt_of_lexLt_of_lexLe {alpha : Type} [AlphabetOrder alpha] {u v w : List alpha}
    (h1 : lexLt u v) (h2 : lexLe v w) : lexLt u w := by
  cases h2 with | inl h2 => exact lexLt_trans h1 h2 | inr h2 => subst h2; exact h1

/-- Combining `lexLe` and `lexLt` yields `lexLt`. -/
theorem lexLt_of_lexLe_of_lexLt {alpha : Type} [AlphabetOrder alpha] {u v w : List alpha}
    (h1 : lexLe u v) (h2 : lexLt v w) : lexLt u w := by
  cases h1 with | inl h1 => exact lexLt_trans h1 h2 | inr h1 => subst h1; exact h2

/-- Prepending a common prefix preserves and reflects `lexLt`. -/
theorem lexLt_append_left {alpha : Type} [AlphabetOrder alpha] (p u v : List alpha) :
    lexLt (p ++ u) (p ++ v) <-> lexLt u v := by
  induction p with
  | nil => exact Iff.rfl
  | cons a p ih =>
    constructor
    . intro h; cases h with | inl hlt => exact False.elim (alphaLt_irrefl a hlt) | inr hr => exact ih.mp hr.2
    . intro h; exact Or.inr (And.intro rfl (ih.mpr h))

/-- Transitivity of `IsPrefix`. -/
theorem isPrefix_trans {alpha : Type} {u v w : List alpha}
    (h1 : IsPrefix u v) (h2 : IsPrefix v w) : IsPrefix u w := by
  cases h1 with
  | intro x hx =>
    cases h2 with
    | intro y hy =>
      exact Exists.intro (x ++ y) (by rw [<- List.append_assoc, hx, hy])

/-- Prefix implies length inequality. -/
theorem isPrefix_length_le {alpha : Type} {u v : List alpha} (h : IsPrefix u v) :
    u.length <= v.length := by
  cases h with | intro w hw => rw [<- hw, List.length_append]; omega

/-- A prefix is lexicographically `<=` the whole string. -/
theorem lexLe_of_isPrefix {alpha : Type} [AlphabetOrder alpha] {u v : List alpha}
    (h : IsPrefix u v) : lexLe u v := by
  cases h with
  | intro w hw =>
    rw [<- hw]
    cases w with
    | nil => simp [lexLe]
    | cons c cs =>
      left
      have h1 := (lexLt_append_left u [] (c :: cs)).mpr trivial
      simpa using h1

/-- If `u < v` and `u` is not a prefix of `v`, appending any suffixes preserves `lexLt`. -/
theorem lexLt_mismatch_append {alpha : Type} [AlphabetOrder alpha] {u v : List alpha}
    (hlt : lexLt u v) (hnp : Not (IsPrefix u v)) (w1 w2 : List alpha) :
    lexLt (u ++ w1) (v ++ w2) := by
  induction u generalizing v with
  | nil => exact False.elim (hnp (Exists.intro v rfl))
  | cons a u ih =>
    cases v with
    | nil => exact False.elim hlt
    | cons b v =>
      cases hlt with
      | inl hab => exact Or.inl hab
      | inr hab =>
        cases hab with
        | intro heq huv =>
          subst heq
          have hnp' : Not (IsPrefix u v) := fun hp =>
            match hp with | Exists.intro r hr => hnp (Exists.intro r (by simp [hr]))
          exact Or.inr (And.intro rfl (ih huv hnp'))

/-- Explicit mismatch witness when `u < v` and `u` is not a prefix of `v`. -/
theorem exists_mismatch_of_lexLt_not_prefix {alpha : Type} [AlphabetOrder alpha] {u v : List alpha}
    (hlt : lexLt u v) (hnp : Not (IsPrefix u v)) :
    exists p a b u' v', u = p ++ a :: u' /\ v = p ++ b :: v' /\ alphaLt a b := by
  induction u generalizing v with
  | nil => exact False.elim (hnp (Exists.intro v rfl))
  | cons a u ih =>
    cases v with
    | nil => exact False.elim hlt
    | cons b v =>
      cases hlt with
      | inl hab => exact Exists.intro [] (Exists.intro a (Exists.intro b
          (Exists.intro u (Exists.intro v (And.intro rfl (And.intro rfl hab))))))
      | inr hab =>
        cases hab with
        | intro heq huv =>
          subst heq
          have hnp' : Not (IsPrefix u v) := fun hp =>
            match hp with | Exists.intro r hr => hnp (Exists.intro r (by simp [hr]))
          cases ih huv hnp' with
          | intro p hp =>
            cases hp with
            | intro c hc =>
              cases hc with
              | intro d hd =>
                cases hd with
                | intro u' hu' =>
                  cases hu' with
                  | intro v' hv' =>
                    exact Exists.intro (a :: p) (Exists.intro c (Exists.intro d
                      (Exists.intro u' (Exists.intro v'
                        (And.intro (by simp [hv'.1]) (And.intro (by simp [hv'.2.1]) hv'.2.2))))))

/-- Lemma 2 of Karkkainen et al. (STACS 2017): if `u ++ w1 < v < u ++ w2`,
then `u` is a prefix of `v`. -/
theorem lemma2_between {alpha : Type} [AlphabetOrder alpha] {u v w1 w2 : List alpha}
    (h1 : lexLt (u ++ w1) v) (h2 : lexLt v (u ++ w2)) : IsPrefix u v := by
  induction u generalizing v with
  | nil => exact Exists.intro v rfl
  | cons a u ih =>
    cases v with
    | nil => exact False.elim h1
    | cons b v =>
      have hab : a = b := by
        cases h1 with
        | inl hlt1 =>
          cases h2 with
          | inl hlt2 => exact False.elim (alphaLt_irrefl a (alphaLt_trans hlt1 hlt2))
          | inr heq2 => exact False.elim (alphaLt_irrefl a (by rw [heq2.1] at hlt1; exact hlt1))
        | inr heq1 => exact heq1.1
      subst hab
      have h1' : lexLt (u ++ w1) v := by
        cases h1 with | inl hlt => exact False.elim (alphaLt_irrefl a hlt) | inr hr => exact hr.2
      have h2' : lexLt v (u ++ w2) := by
        cases h2 with | inl hlt => exact False.elim (alphaLt_irrefl a hlt) | inr hr => exact hr.2
      cases ih h1' h2' with
      | intro r hr => exact Exists.intro r (by simp [hr])

/-! ## Section 2: Lyndon Words and Chen-Fox-Lyndon Factorization -/

/-- A string is a Lyndon word if it is non-empty and strictly smaller than every non-empty
proper suffix. -/
def IsLyndon {alpha : Type} [AlphabetOrder alpha] (w : List alpha) : Prop :=
  Not (w = []) /\ forall u v, Not (u = []) -> Not (v = []) -> u ++ v = w -> lexLt w v

/-- Every single-character string is a Lyndon word. -/
theorem isLyndon_singleton {alpha : Type} [AlphabetOrder alpha] (a : alpha) : IsLyndon [a] := by
  refine And.intro (by intro h; cases h) ?_
  intro u v hu hv huv
  have hlen := congrArg List.length huv
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons _ _ =>
    cases v with
    | nil => exact False.elim (hv rfl)
    | cons _ _ => simp at hlen

/-- Concatenating two Lyndon words with `u < v` yields a Lyndon word. -/
theorem isLyndon_append_of_lexLt {alpha : Type} [AlphabetOrder alpha] {u v : List alpha}
    (hu : IsLyndon u) (hv : IsLyndon v) (huv : lexLt u v) : IsLyndon (u ++ v) := by
  have huv_lt_v : lexLt (u ++ v) v := by
    by_cases hp : IsPrefix u v
    . cases hp with
      | intro r hr =>
        have hrne : Not (r = []) := by
          intro hnil; subst hnil; simp at hr; subst hr; exact lexLt_irrefl u huv
        have h2 : lexLt (u ++ v) (u ++ r) := (lexLt_append_left u v r).mpr (hv.2 u r hu.1 hrne hr)
        rwa [hr] at h2
    . simpa using lexLt_mismatch_append huv hp v []
  refine And.intro (fun h => hu.1 (List.append_eq_nil_iff.mp h).1) ?_
  intro x y hx hy hxy
  by_cases hlen : x.length < u.length
  . have htake : u.take x.length = x := by
      have h1 := congrArg (List.take x.length) hxy
      rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlen)] at h1
      exact h1.symm
    have hu_split : x ++ u.drop x.length = u := by
      have h := List.take_append_drop x.length u
      rwa [htake] at h
    have hu2ne : Not (u.drop x.length = []) := by
      intro hnil; have := congrArg List.length hnil; simp at this; omega
    have hy_eq : y = u.drop x.length ++ v := by
      have h1 : x ++ y = x ++ (u.drop x.length ++ v) := by
        rw [hxy, <- List.append_assoc, hu_split]
      exact List.append_cancel_left h1
    have hlt_u : lexLt u (u.drop x.length) := hu.2 x (u.drop x.length) hx hu2ne hu_split
    have hnp : Not (IsPrefix u (u.drop x.length)) := by
      intro hp
      have h1 := isPrefix_length_le hp
      simp at h1
      cases x with | nil => exact False.elim (hx rfl) | cons _ _ => simp at h1; omega
    rw [hy_eq]
    exact lexLt_mismatch_append hlt_u hnp v v
  . have hle : u.length <= x.length := Nat.le_of_not_lt hlen
    by_cases heq : x.length = u.length
    . have hxu : x = u := by
        have h1 := congrArg (List.take u.length) hxy
        rw [List.take_left, <- heq, List.take_left] at h1
        exact h1
      subst hxu
      have hyv : y = v := List.append_cancel_left hxy
      subst hyv
      exact huv_lt_v
    . have htake : x.take u.length = u := by
        have h1 := congrArg (List.take u.length) hxy
        rw [List.take_left, List.take_append_of_le_length hle] at h1
        exact h1
      have hv_split : x.drop u.length ++ y = v := by
        have hxsp : u ++ x.drop u.length = x := by
          have hsp := List.take_append_drop u.length x; rwa [htake] at hsp
        have h1 : u ++ (x.drop u.length ++ y) = u ++ v := by
          rw [<- List.append_assoc, hxsp, hxy]
        exact List.append_cancel_left h1
      have hxdne : Not (x.drop u.length = []) := by
        intro hnil; have := congrArg List.length hnil; simp at this; omega
      exact lexLt_trans huv_lt_v (hv.2 (x.drop u.length) y hxdne hy hv_split)

/-- Lexicographically non-increasing list of strings. -/
def IsNonIncLex {alpha : Type} [AlphabetOrder alpha] : List (List alpha) -> Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => lexLe v u /\ IsNonIncLex (v :: rest)

/-- Every element in the tail of a non-increasing list is `<=` the head. -/
theorem isNonIncLex_head_ge {alpha : Type} [AlphabetOrder alpha] {u : List alpha}
    {rest : List (List alpha)} (h : IsNonIncLex (u :: rest)) :
    forall v, Membership.mem rest v -> lexLe v u := by
  induction rest generalizing u with
  | nil => intro v hv; cases hv
  | cons w ws ih =>
    intro v hv
    cases hv with
    | head => exact h.1
    | tail _ hmem => exact lexLe_trans (ih h.2 v hmem) h.1

/-- Tail of a non-increasing list is non-increasing. -/
theorem isNonIncLex_tail {alpha : Type} [AlphabetOrder alpha] {u : List alpha}
    {rest : List (List alpha)} (h : IsNonIncLex (u :: rest)) : IsNonIncLex rest := by
  cases rest with | nil => trivial | cons _ _ => exact h.2

/-- Specification of a flat Chen-Fox-Lyndon factorization of `s`. -/
def IsLyndonFact {alpha : Type} [AlphabetOrder alpha] (s : List alpha)
    (L : List (List alpha)) : Prop :=
  L.flatten = s /\ (forall w, Membership.mem L w -> IsLyndon w) /\ IsNonIncLex L

/-- Merge the first strictly increasing adjacent pair of words, if any. -/
def mergeFirstAsc {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] :
    List (List alpha) -> Option (List (List alpha))
  | [] => none
  | [_] => none
  | u :: v :: rest =>
    if lexLt u v then some ((u ++ v) :: rest)
    else match mergeFirstAsc (v :: rest) with
      | none => none
      | some rest' => some (u :: rest')

/-- `mergeFirstAsc L = none` implies `IsNonIncLex L`. -/
theorem mergeFirstAsc_none_imp_nonInc {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    (L : List (List alpha)) (h : mergeFirstAsc L = none) : IsNonIncLex L := by
  induction L with
  | nil => trivial
  | cons u rest ih =>
    cases rest with
    | nil => trivial
    | cons v ws =>
      unfold mergeFirstAsc at h
      by_cases hlt : lexLt u v
      . simp only [hlt, ite_true] at h; cases h
      . simp only [hlt, ite_false] at h
        have hvu : lexLe v u := by
          cases lexLt_trichotomy u v with
          | inl h1 => exact False.elim (hlt h1)
          | inr hr => cases hr with | inl h2 => exact Or.inr h2.symm | inr h3 => exact Or.inl h3
        cases hrec : mergeFirstAsc (v :: ws) with
        | none => exact And.intro hvu (ih hrec)
        | some rest' => rw [hrec] at h; cases h

/-- `mergeFirstAsc L = some L'` preserves `flatten`, Lyndon words, and decreases length. -/
theorem mergeFirstAsc_some_props {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    (L L' : List (List alpha)) (h : mergeFirstAsc L = some L')
    (hlyn : forall w, Membership.mem L w -> IsLyndon w) :
    L'.flatten = L.flatten /\
    (forall w, Membership.mem L' w -> IsLyndon w) /\
    L'.length < L.length := by
  induction L generalizing L' with
  | nil => cases h
  | cons u rest ih =>
    cases rest with
    | nil => cases h
    | cons v ws =>
      unfold mergeFirstAsc at h
      by_cases hlt : lexLt u v
      . simp only [hlt, ite_true, Option.some.injEq] at h
        subst h
        refine And.intro (by simp [List.append_assoc]) (And.intro ?_ (by simp))
        intro w hw
        cases hw with
        | head =>
          exact isLyndon_append_of_lexLt (hlyn u List.mem_cons_self)
            (hlyn v (List.mem_cons_of_mem u List.mem_cons_self)) hlt
        | tail _ hmem =>
          exact hlyn w (List.mem_cons_of_mem u (List.mem_cons_of_mem v hmem))
      . simp only [hlt, ite_false] at h
        cases hrec : mergeFirstAsc (v :: ws) with
        | none => rw [hrec] at h; cases h
        | some rest' =>
          rw [hrec] at h; injection h with hEq; subst hEq
          have hsub := ih rest' hrec (fun w hw => hlyn w (List.mem_cons_of_mem u hw))
          refine And.intro (by simp [hsub.1]) (And.intro ?_ (by simp; have := hsub.2.2; omega))
          intro w hw
          cases hw with
          | head => exact hlyn u List.mem_cons_self
          | tail _ hmem => exact hsub.2.1 w hmem

/-- Recursive merging loop terminating on `L.length`. -/
def lyndonMergeLoop {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    (L : List (List alpha)) : List (List alpha) :=
  match mergeFirstAsc L with
  | none => L
  | some L' => if _hlen : L'.length < L.length then lyndonMergeLoop L' else L
termination_by L.length

/-- Correctness of `lyndonMergeLoop`. -/
theorem lyndonMergeLoop_spec {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    (L : List (List alpha)) (hlyn : forall w, Membership.mem L w -> IsLyndon w) :
    IsLyndonFact L.flatten (lyndonMergeLoop L) := by
  induction hn : L.length using Nat.strongRecOn generalizing L with
  | ind n ih =>
    unfold lyndonMergeLoop
    cases h : mergeFirstAsc L with
    | none => exact And.intro rfl (And.intro hlyn (mergeFirstAsc_none_imp_nonInc L h))
    | some L' =>
      have hprops := mergeFirstAsc_some_props L L' h hlyn
      have hlen : L'.length < L.length := hprops.2.2
      simp only [hlen, dite_true]
      have hres := ih L'.length (by omega) L' hprops.2.1 rfl
      exact And.intro (hres.1.trans hprops.1) hres.2

/-- Constructive Chen-Fox-Lyndon factorization of any string. -/
def lyndonFact {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    (s : List alpha) : List (List alpha) :=
  lyndonMergeLoop (s.map (fun a => [a]))

/-- Existence of Chen-Fox-Lyndon factorization via `lyndonFact`. -/
theorem lyndonFact_spec {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] (s : List alpha) :
    IsLyndonFact s (lyndonFact s) := by
  have hflat : (s.map (fun a => [a])).flatten = s := by
    induction s with | nil => rfl | cons a s ih => simp [ih]
  have hlyn : forall w, Membership.mem (s.map (fun a => [a])) w -> IsLyndon w := by
    intro w hw
    cases List.mem_map.mp hw with
    | intro a ha => rw [<- ha.2]; exact isLyndon_singleton a
  have h := lyndonMergeLoop_spec (s.map (fun a => [a])) hlyn
  simpa [lyndonFact, hflat] using h

/-- A non-empty prefix of `L.flatten` ends with a non-empty prefix of some element of `L`. -/
theorem prefix_of_flatten_split {alpha : Type} {L : List (List alpha)} {p : List alpha}
    (hp : Not (p = [])) (hpre : IsPrefix p L.flatten)
    (hne : forall x, Membership.mem L x -> Not (x = [])) :
    exists x pref q, Membership.mem L x /\ pref ++ q = p /\ Not (q = []) /\ IsPrefix q x := by
  induction L generalizing p with
  | nil =>
    cases hpre with | intro w hw => simp at hw; exact False.elim (hp hw.1)
  | cons a rest ih =>
    by_cases hle : p.length <= a.length
    . have hpa : IsPrefix p a := by
        cases hpre with
        | intro w hw =>
          have h1 := congrArg (List.take p.length) hw
          rw [List.take_left, List.flatten_cons, List.take_append_of_le_length hle] at h1
          have hsp := List.take_append_drop p.length a; rw [<- h1] at hsp
          exact Exists.intro (a.drop p.length) hsp
      exact Exists.intro a (Exists.intro [] (Exists.intro p
        (And.intro List.mem_cons_self (And.intro rfl (And.intro hp hpa)))))
    . have hgt : a.length < p.length := Nat.lt_of_not_ge hle
      cases hpre with
      | intro w hw =>
        rw [List.flatten_cons] at hw
        have ha_pre : p.take a.length = a := by
          have h1 := congrArg (List.take a.length) hw
          rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hgt)] at h1
          exact h1
        have hpsp : a ++ p.drop a.length = p := by
          have hsp := List.take_append_drop a.length p; rwa [ha_pre] at hsp
        have hp' : Not (p.drop a.length = []) := by
          intro hnil; have := congrArg List.length hnil; simp at this; omega
        have hpre' : IsPrefix (p.drop a.length) rest.flatten := by
          refine Exists.intro w ?_
          have h1 : a ++ (p.drop a.length ++ w) = a ++ rest.flatten := by
            rw [<- List.append_assoc, hpsp, hw]
          exact List.append_cancel_left h1
        cases ih hp' hpre' (fun x hx => hne x (List.mem_cons_of_mem a hx)) with
        | intro x hx =>
          cases hx with
          | intro pref hpref =>
            cases hpref with
            | intro q hq =>
              refine Exists.intro x (Exists.intro (a ++ pref) (Exists.intro q
                (And.intro (List.mem_cons_of_mem a hq.1) (And.intro ?_ hq.2.2))))
              rw [List.append_assoc, hq.2.1, hpsp]

/-- The first factor of a Lyndon factorization is at least as long as every Lyndon prefix. -/
theorem lyndonFact_longest_prefix {alpha : Type} [AlphabetOrder alpha] {s w p : List alpha}
    {rest : List (List alpha)} (hf : IsLyndonFact s (w :: rest))
    (hp : IsLyndon p) (hpre : IsPrefix p s) : p.length <= w.length := by
  by_cases hle : p.length <= w.length
  . exact hle
  . exfalso
    have hgt : w.length < p.length := Nat.lt_of_not_ge hle
    cases hpre with
    | intro rem hrem =>
      have hflat : w ++ rest.flatten = s := hf.1
      rw [<- hflat] at hrem
      have hw_eq : p.take w.length = w := by
        have h1 := congrArg (List.take w.length) hrem
        rw [List.take_append_of_le_length (Nat.le_of_lt hgt), List.take_left] at h1
        exact h1
      have hpsp : w ++ p.drop w.length = p := by
        have hsp := List.take_append_drop w.length p; rwa [hw_eq] at hsp
      have hw_pre_p : IsPrefix w p := Exists.intro (p.drop w.length) hpsp
      have hp'_ne : Not (p.drop w.length = []) := by
        intro hnil; have := congrArg List.length hnil; simp at this; omega
      have hp'_pre : IsPrefix (p.drop w.length) rest.flatten := by
        refine Exists.intro rem ?_
        have h1 : w ++ (p.drop w.length ++ rem) = w ++ rest.flatten := by
          rw [<- List.append_assoc, hpsp, hrem]
        exact List.append_cancel_left h1
      cases prefix_of_flatten_split hp'_ne hp'_pre
          (fun x hx => (hf.2.1 x (List.mem_cons_of_mem w hx)).1) with
      | intro x hx =>
        cases hx with
        | intro pref hpref =>
          cases hpref with
          | intro q hq =>
            have hwp_ne : Not (w ++ pref = []) := fun hnil =>
              (hf.2.1 w List.mem_cons_self).1 (List.append_eq_nil_iff.mp hnil).1
            have hsplit_p : (w ++ pref) ++ q = p := by
              rw [List.append_assoc, hq.2.1, hpsp]
            have h1 : lexLe w p := lexLe_of_isPrefix hw_pre_p
            have h2 : lexLt p q := hp.2 (w ++ pref) q hwp_ne hq.2.2.1 hsplit_p
            have h3 : lexLe q x := lexLe_of_isPrefix hq.2.2.2
            have h4 : lexLe x w := isNonIncLex_head_ge hf.2.2 x hq.1
            exact lexLt_irrefl w (lexLt_of_lexLt_of_lexLe (lexLt_of_lexLe_of_lexLt h1 h2) (lexLe_trans h3 h4))

/-- Uniqueness of the Chen-Fox-Lyndon factorization. -/
theorem lyndonFact_unique {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {L1 L2 : List (List alpha)} (h1 : IsLyndonFact s L1) (h2 : IsLyndonFact s L2) : L1 = L2 := by
  induction L1 generalizing s L2 with
  | nil =>
    have hs : s = [] := h1.1.symm; subst hs
    cases L2 with
    | nil => rfl
    | cons w rest =>
      have hf := h2.1; simp at hf
      exact False.elim ((h2.2.1 w List.mem_cons_self).1 hf.1)
  | cons w1 rest1 ih =>
    cases L2 with
    | nil =>
      have hs : s = [] := h2.1.symm; subst hs
      have hf := h1.1; simp at hf
      exact False.elim ((h1.2.1 w1 List.mem_cons_self).1 hf.1)
    | cons w2 rest2 =>
      have hle1 := lyndonFact_longest_prefix h2 (h1.2.1 w1 List.mem_cons_self)
        (Exists.intro rest1.flatten h1.1)
      have hle2 := lyndonFact_longest_prefix h1 (h2.2.1 w2 List.mem_cons_self)
        (Exists.intro rest2.flatten h2.1)
      have hlen : w1.length = w2.length := Nat.le_antisymm hle1 hle2
      have hw_eq : w1 = w2 := by
        have h1' := congrArg (List.take w1.length) h1.1
        have h2' := congrArg (List.take w2.length) h2.1
        rw [List.flatten_cons, List.take_left] at h1' h2'
        rw [hlen] at h1'
        exact h1'.trans h2'.symm
      subst hw_eq
      have hrest_flat : rest1.flatten = rest2.flatten := by
        have h1' := h1.1; have h2' := h2.1
        rw [List.flatten_cons] at h1' h2'
        exact List.append_cancel_left (h1'.trans h2'.symm)
      rw [ih (And.intro rfl (And.intro (fun w hw => h1.2.1 w (List.mem_cons_of_mem w1 hw))
              (isNonIncLex_tail h1.2.2)))
            (And.intro hrest_flat.symm (And.intro (fun w hw => h2.2.1 w (List.mem_cons_of_mem w1 hw))
              (isNonIncLex_tail h2.2.2)))]

/-! ## Section 3: Lyndon Runs and Lemma 3 -/

/-- Concatenate `k` copies of a word (`w^k`). -/
def repeatWord {alpha : Type} (w : List alpha) : Nat -> List alpha
  | 0 => []
  | k + 1 => w ++ repeatWord w k

/-- Length of `repeatWord w k`. -/
theorem repeatWord_length {alpha : Type} (w : List alpha) (k : Nat) :
    (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, ih, Nat.succ_mul]; omega

/-- Additive law for `repeatWord`. -/
theorem repeatWord_add {alpha : Type} (w : List alpha) (a b : Nat) :
    repeatWord w (a + b) = repeatWord w a ++ repeatWord w b := by
  induction a with
  | zero => simp [repeatWord]
  | succ a ih => rw [Nat.succ_add, repeatWord, ih, repeatWord, List.append_assoc]

/-- Right-unfolding of `repeatWord w (k + 1)`. -/
theorem repeatWord_succ_right {alpha : Type} (w : List alpha) (k : Nat) :
    repeatWord w (k + 1) = repeatWord w k ++ w := by
  simpa [repeatWord] using repeatWord_add w k 1

/-- `repeatWord w k` is non-empty when `w` is non-empty and `1 <= k`. -/
theorem repeatWord_ne_nil {alpha : Type} {w : List alpha} {k : Nat}
    (hw : Not (w = [])) (hk : 1 <= k) : Not (repeatWord w k = []) := by
  cases k with
  | zero => omega
  | succ k => intro h; exact hw (List.append_eq_nil_iff.mp h).1

/-- `w` is a prefix of `repeatWord w k` for `1 <= k`. -/
theorem isPrefix_repeatWord {alpha : Type} (w : List alpha) {k : Nat} (hk : 1 <= k) :
    IsPrefix w (repeatWord w k) := by
  cases k with
  | zero => omega
  | succ k => exact Exists.intro (repeatWord w k) rfl

/-- A grouped Lyndon run `f^e` in the run-length Lyndon factorization. -/
structure LyndonRun (alpha : Type) where
  -- Underlying Lyndon word `f`.
  word : List alpha
  -- Positive exponent `e >= 1`.
  exp : Nat
  deriving DecidableEq

/-- Expanded string `f^e` of a Lyndon run. -/
def LyndonRun.expand {alpha : Type} (r : LyndonRun alpha) : List alpha :=
  repeatWord r.word r.exp

/-- Flatten a list of Lyndon runs into the underlying string. -/
def flattenRuns {alpha : Type} (R : List (LyndonRun alpha)) : List alpha :=
  (R.map LyndonRun.expand).flatten

/-- Strictly decreasing condition on adjacent Lyndon runs. -/
def IsStrictDecRuns {alpha : Type} [AlphabetOrder alpha] : List (LyndonRun alpha) -> Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: rest => lexLt r2.word r1.word /\ IsStrictDecRuns (r2 :: rest)

/-- Specification of grouped Lyndon runs `s = f_1^{e_1} ... f_m^{e_m}`. -/
def IsLyndonRuns {alpha : Type} [AlphabetOrder alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) : Prop :=
  flattenRuns R = s /\
    (forall r, Membership.mem R r -> IsLyndon r.word /\ 1 <= r.exp) /\
    IsStrictDecRuns R

/-- Strictly decreasing order across arbitrary indices `j < i` in a run list. -/
theorem isStrictDecRuns_get {alpha : Type} [AlphabetOrder alpha] {R : List (LyndonRun alpha)}
    (h : IsStrictDecRuns R) :
    forall j i (hj : j < R.length) (hi : i < R.length),
      j < i -> lexLt (R[i]'hi).word (R[j]'hj).word := by
  induction R with
  | nil => intro j _ hj; simp at hj
  | cons r1 rest ih =>
    intro j i hj hi hji
    cases rest with
    | nil => simp at hi; omega
    | cons r2 ws =>
      cases j with
      | zero =>
        cases i with
        | zero => omega
        | succ i' =>
          cases i' with
          | zero => exact h.1
          | succ i'' =>
            have hi_sub : i'' + 1 < (r2 :: ws).length := by rw [List.length_cons] at hi; omega
            exact lexLt_trans (ih h.2 0 (i'' + 1) (by simp) hi_sub (by omega)) h.1
      | succ j' =>
        cases i with
        | zero => omega
        | succ i' =>
          exact ih h.2 j' i' (by simp at hj; omega) (by simp at hi; omega) (by omega)

/-- Group consecutive identical words into `LyndonRun` entries. -/
def groupRuns {alpha : Type} [DecidableEq alpha] : List (List alpha) -> List (LyndonRun alpha)
  | [] => []
  | w :: rest =>
    match groupRuns rest with
    | [] => [{ word := w, exp := 1 }]
    | r :: rs =>
      if r.word = w then { word := r.word, exp := r.exp + 1 } :: rs
      else { word := w, exp := 1 } :: r :: rs

/-- Expand a run list back into a flat list of Lyndon factors. -/
def expandRunsToFact {alpha : Type} (R : List (LyndonRun alpha)) : List (List alpha) :=
  (R.map (fun r => List.replicate r.exp r.word)).flatten

/-- Flattening `expandRunsToFact` coincides with `flattenRuns`. -/
theorem expandRunsToFact_flatten {alpha : Type} (R : List (LyndonRun alpha)) :
    (expandRunsToFact R).flatten = flattenRuns R := by
  induction R with
  | nil => rfl
  | cons r rest ih =>
    have hrep : forall k (w : List alpha), (List.replicate k w).flatten = repeatWord w k := by
      intro k w; induction k with | zero => rfl | succ k ihk => simp [List.replicate, repeatWord, ihk]
    change (List.replicate r.exp r.word ++ expandRunsToFact rest).flatten =
      repeatWord r.word r.exp ++ flattenRuns rest
    rw [List.flatten_append, hrep, ih]

/-- `groupRuns` preserves flattening. -/
theorem groupRuns_flatten {alpha : Type} [DecidableEq alpha] (L : List (List alpha)) :
    flattenRuns (groupRuns L) = L.flatten := by
  induction L with
  | nil => rfl
  | cons w rest ih =>
    unfold groupRuns
    cases h : groupRuns rest with
    | nil =>
      rw [h] at ih
      have hrest : rest.flatten = [] := by simpa [flattenRuns] using ih.symm
      simp [flattenRuns, LyndonRun.expand, repeatWord, hrest]
    | cons r rs =>
      rw [h] at ih
      by_cases heq : r.word = w
      . simp only [heq, ite_true]
        simp only [flattenRuns, List.map_cons, List.flatten_cons, LyndonRun.expand, repeatWord] at ih |-
        rw [heq] at ih
        rw [List.append_assoc, ih]
      . simp only [heq, ite_false]
        simp only [flattenRuns, List.map_cons, List.flatten_cons, LyndonRun.expand, repeatWord] at ih |-
        rw [List.append_nil, ih]

/-- Every run emitted by `groupRuns` has word in `L` and exponent `>= 1`. -/
theorem groupRuns_mem {alpha : Type} [DecidableEq alpha] (L : List (List alpha)) :
    forall r, Membership.mem (groupRuns L) r -> Membership.mem L r.word /\ 1 <= r.exp := by
  induction L with
  | nil => intro r hr; cases hr
  | cons w rest ih =>
    unfold groupRuns
    cases h : groupRuns rest with
    | nil =>
      intro r hr; cases hr with
      | head => exact And.intro List.mem_cons_self (Nat.le_refl 1)
      | tail _ hn => cases hn
    | cons r0 rs =>
      by_cases heq : r0.word = w
      . simp only [heq, ite_true]; intro r hr; cases hr with
        | head => exact And.intro List.mem_cons_self (by dsimp only; omega)
        | tail _ hmem =>
          have hs := ih r (by rw [h]; exact List.mem_cons_of_mem r0 hmem)
          exact And.intro (List.mem_cons_of_mem w hs.1) hs.2
      . simp only [heq, ite_false]; intro r hr; cases hr with
        | head => exact And.intro List.mem_cons_self (Nat.le_refl 1)
        | tail _ hmem =>
          have hs := ih r (by rw [h]; exact hmem)
          exact And.intro (List.mem_cons_of_mem w hs.1) hs.2

/-- The head run of `groupRuns (w :: rest)` has word `w`. -/
theorem groupRuns_head_word {alpha : Type} [DecidableEq alpha] (w : List alpha)
    (rest : List (List alpha)) :
    exists r rs, groupRuns (w :: rest) = r :: rs /\ r.word = w := by
  unfold groupRuns
  cases h : groupRuns rest with
  | nil => exact Exists.intro { word := w, exp := 1 } (Exists.intro [] (And.intro rfl rfl))
  | cons r0 rs =>
    by_cases heq : r0.word = w
    . simp only [heq, ite_true]
      exact Exists.intro { word := w, exp := r0.exp + 1 } (Exists.intro rs (And.intro rfl rfl))
    . simp only [heq, ite_false]
      exact Exists.intro { word := w, exp := 1 } (Exists.intro (r0 :: rs) (And.intro rfl rfl))

/-- `groupRuns` maps non-increasing lists to strictly decreasing runs. -/
theorem groupRuns_strictDec {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    (L : List (List alpha)) (hni : IsNonIncLex L) : IsStrictDecRuns (groupRuns L) := by
  induction L with
  | nil => trivial
  | cons w rest ih =>
    cases rest with
    | nil => trivial
    | cons v ws =>
      have htail := ih hni.2
      cases groupRuns_head_word v ws with
      | intro r0 hr0 =>
        cases hr0 with
        | intro rs hrs =>
          unfold groupRuns; rw [hrs.1]; rw [hrs.1] at htail
          by_cases heq : r0.word = w
          . simp only [heq, ite_true]
            cases rs with
            | nil => trivial
            | cons r1 rs' => exact And.intro (by simpa [heq] using htail.1) htail.2
          . simp only [heq, ite_false]
            have hlt : lexLt r0.word w := by
              rw [hrs.2]
              cases hni.1 with
              | inl h => exact h
              | inr h => exact False.elim (heq (hrs.2.trans h))
            exact And.intro hlt htail

/-- Constructive grouped Lyndon run factorization of `s`. -/
def lyndonRuns {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    (s : List alpha) : List (LyndonRun alpha) :=
  groupRuns (lyndonFact s)

/-- Existence of grouped Lyndon run factorization via `lyndonRuns`. -/
theorem lyndonRuns_spec {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] (s : List alpha) :
    IsLyndonRuns s (lyndonRuns s) := by
  have hf := lyndonFact_spec s
  refine And.intro ((groupRuns_flatten _).trans hf.1) (And.intro ?_ (groupRuns_strictDec _ hf.2.2))
  intro r hr
  have hm := groupRuns_mem (lyndonFact s) r hr
  exact And.intro (hf.2.1 r.word hm.1) hm.2

/-- Expanding a valid `IsLyndonRuns` produces a valid `IsLyndonFact`. -/
theorem expandRunsToFact_isLyndonFact {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) :
    IsLyndonFact s (expandRunsToFact R) := by
  refine And.intro ((expandRunsToFact_flatten R).trans hR.1) (And.intro ?_ ?_)
  . intro w hw
    cases List.mem_flatten.mp hw with
    | intro blk hblk =>
      cases List.mem_map.mp hblk.1 with
      | intro r hr =>
        have hwblk := hblk.2; rw [<- hr.2] at hwblk
        have heq := List.eq_of_mem_replicate hwblk; subst heq
        exact (hR.2.1 r hr.1).1
  . have hmem := hR.2.1; have hdec := hR.2.2; clear hR s
    induction R with
    | nil => trivial
    | cons r rest ih =>
      have hrest_dec : IsStrictDecRuns rest := by
        cases rest with | nil => trivial | cons _ _ => exact hdec.2
      have hrest_ni := ih (fun x hx => hmem x (List.mem_cons_of_mem r hx)) hrest_dec
      have hrep_app : forall k (w : List alpha) (xs : List (List alpha)),
          IsNonIncLex xs -> (forall y, xs.head? = some y -> lexLe y w) ->
          IsNonIncLex (List.replicate k w ++ xs) := by
        intro k w xs hxs hhd
        induction k with
        | zero => simpa using hxs
        | succ k ihk =>
          cases k with
          | zero => cases xs with | nil => trivial | cons y ys => exact And.intro (hhd y rfl) hxs
          | succ _ => exact And.intro (lexLe_refl w) ihk
      unfold expandRunsToFact; simp only [List.map_cons, List.flatten_cons]
      apply hrep_app r.exp r.word (expandRunsToFact rest) hrest_ni
      intro y hy
      cases rest with
      | nil => simp [expandRunsToFact] at hy
      | cons r2 ws =>
        have hr2e : 1 <= r2.exp := (hmem r2 (List.mem_cons_of_mem r List.mem_cons_self)).2
        cases hr2k : r2.exp with
        | zero => omega
        | succ k' => simp [expandRunsToFact, hr2k, List.replicate] at hy; subst hy; exact Or.inl hdec.1

/-- `groupRuns` is a left inverse to `expandRunsToFact` on strictly decreasing positive runs. -/
theorem groupRuns_expandRunsToFact {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    (R : List (LyndonRun alpha))
    (hpos : forall r, Membership.mem R r -> 1 <= r.exp) (hdec : IsStrictDecRuns R) :
    groupRuns (expandRunsToFact R) = R := by
  induction R with
  | nil => rfl
  | cons r rest ih =>
    have hre : 1 <= r.exp := hpos r List.mem_cons_self
    have hrest_dec : IsStrictDecRuns rest := by
      cases rest with | nil => trivial | cons _ _ => exact hdec.2
    have ih' := ih (fun x hx => hpos x (List.mem_cons_of_mem r hx)) hrest_dec
    have hstep : forall k (w : List alpha) (L : List (List alpha)),
        (forall r0 rs, groupRuns L = r0 :: rs -> Not (r0.word = w)) ->
        groupRuns (List.replicate (k + 1) w ++ L) = { word := w, exp := k + 1 } :: groupRuns L := by
      intro k w L hne
      induction k with
      | zero =>
        simp only [List.replicate, List.cons_append, List.nil_append]
        rw [groupRuns]
        cases h : groupRuns L with
        | nil => rfl
        | cons r0 rs => simp [hne r0 rs h]
      | succ k ihk =>
        change groupRuns (w :: (List.replicate (k + 1) w ++ L)) = _
        rw [groupRuns, ihk]; simp
    cases hre_eq : r.exp with
    | zero => omega
    | succ k =>
      change groupRuns (List.replicate r.exp r.word ++ expandRunsToFact rest) = _
      rw [hre_eq, hstep k r.word (expandRunsToFact rest)]
      . rw [ih']; cases r; dsimp only at hre_eq; subst hre_eq; rfl
      . intro r0 rs hgr; rw [ih'] at hgr
        cases rest with
        | nil => cases hgr
        | cons r2 ws =>
          injection hgr with hr0 _; subst hr0; intro heq
          have hlt := hdec.1; rw [heq] at hlt; exact lexLt_irrefl r.word hlt

/-- Uniqueness of grouped Lyndon runs (`IsLyndonRuns`). -/
theorem lyndonRuns_unique {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] {s : List alpha}
    {R1 R2 : List (LyndonRun alpha)} (h1 : IsLyndonRuns s R1) (h2 : IsLyndonRuns s R2) :
    R1 = R2 := by
  have hfact := lyndonFact_unique (expandRunsToFact_isLyndonFact h1) (expandRunsToFact_isLyndonFact h2)
  have hg1 := groupRuns_expandRunsToFact R1 (fun r hr => (h1.2.1 r hr).2) h1.2.2
  have hg2 := groupRuns_expandRunsToFact R2 (fun r hr => (h2.2.1 r hr).2) h2.2.2
  rw [<- hg1, <- hg2, hfact]

/-- Lemma 3 (general form): if `u` is Lyndon, `v` is non-empty, and `v < u`, then `v^k < u`
for every `k >= 1`. -/
theorem lemma3_repeat_lt_lyndon {alpha : Type} [AlphabetOrder alpha] {u v : List alpha}
    (hu : IsLyndon u) (hv : Not (v = [])) (hvu : lexLt v u) :
    forall k, 1 <= k -> lexLt (repeatWord v k) u := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [repeatWord] using hvu
    | succ k' =>
      have hk1 : 1 <= k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
      have hprev := ih hk1
      rw [repeatWord_succ_right]
      by_cases hp : IsPrefix (repeatWord v (k' + 1)) u
      . cases hp with
        | intro x hx =>
          have hxne : Not (x = []) := by
            intro hnil; subst hnil; simp at hx; subst hx; exact lexLt_irrefl _ hprev
          have hux := hu.2 (repeatWord v (k' + 1)) x (repeatWord_ne_nil hv hk1) hxne hx
          rw [<- hx]
          exact (lexLt_append_left (repeatWord v (k' + 1)) v x).mpr (lexLt_trans hvu hux)
      . simpa using lexLt_mismatch_append hprev hp v []

/-- Lemma 3 of Karkkainen et al. (STACS 2017): in a Lyndon factorization, `j < i` implies
`F_i < f_j`. -/
theorem lemma3_f_vs_F {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {j i : Nat}
    (hj : j < R.length) (hi : i < R.length) (hji : j < i) :
    lexLt (R[i]'hi).expand (R[j]'hj).word := by
  have hj_lyn := (hR.2.1 (R[j]'hj) (List.getElem_mem hj)).1
  have hi_props := hR.2.1 (R[i]'hi) (List.getElem_mem hi)
  exact lemma3_repeat_lt_lyndon hj_lyn hi_props.1.1
    (isStrictDecRuns_get hR.2.2 j i hj hi hji) (R[i]'hi).exp hi_props.2

/-! ## Section 4: Substrings, Run Offsets, Leftmost Occurrences, and Lemma 4 -/

/-- Half-open substring `s[a..b)`. -/
def slice {alpha : Type} (s : List alpha) (a b : Nat) : List alpha :=
  (s.drop a).take (b - a)

/-- Length of `slice s a b` when `b <= s.length`. -/
theorem slice_length {alpha : Type} (s : List alpha) {a b : Nat} (hb : b <= s.length) :
    (slice s a b).length = b - a := by
  unfold slice; rw [List.length_take, List.length_drop]; omega

/-- Concatenation of adjacent slices `s[a..b) ++ s[b..c) = s[a..c)`. -/
theorem slice_append {alpha : Type} (s : List alpha) {a b c : Nat}
    (hab : a <= b) (hbc : b <= c) : slice s a b ++ slice s b c = slice s a c := by
  unfold slice
  have h1 : s.drop b = (s.drop a).drop (b - a) := by rw [List.drop_drop]; congr 1; omega
  rw [h1, show c - a = (b - a) + (c - b) by omega, List.take_add]

/-- Slicing `p ++ u ++ q` at `p.length` extracts `u`. -/
theorem slice_middle {alpha : Type} (p u q : List alpha) :
    slice (p ++ u ++ q) p.length (p.length + u.length) = u := by
  unfold slice; rw [List.append_assoc, List.drop_left]
  rw [show p.length + u.length - p.length = u.length by omega, List.take_left]

/-- Exact occurrence of word `u` starting at 0-based position `pos` in `s`. -/
def OccursAt {alpha : Type} (s u : List alpha) (pos : Nat) : Prop :=
  pos + u.length <= s.length /\ slice s pos (pos + u.length) = u

/-- Decidability of `OccursAt`. -/
instance instDecidableOccursAt {alpha : Type} [DecidableEq alpha] (s u : List alpha) (pos : Nat) :
    Decidable (OccursAt s u pos) := by
  unfold OccursAt; exact inferInstance

/-- Predicate asserting `u` occurs as a contiguous factor of `t`. -/
def OccursIn {alpha : Type} (u t : List alpha) : Prop :=
  exists pos, OccursAt t u pos

/-- Decidability of `OccursIn`. -/
instance instDecidableOccursIn {alpha : Type} [DecidableEq alpha] (u t : List alpha) :
    Decidable (OccursIn u t) := by
  have hiff : OccursIn u t <-> exists pos, Membership.mem (List.range (t.length + 1)) pos /\
      OccursAt t u pos := by
    constructor
    . intro h; cases h with
      | intro pos hp => exact Exists.intro pos (And.intro (List.mem_range.mpr (by have := hp.1; omega)) hp)
    . intro h; cases h with | intro pos hp => exact Exists.intro pos hp.2
  exact decidable_of_iff _ hiff.symm

/-- Predicate asserting `pos` is the leftmost occurrence of `u` in `s`. -/
def IsLeftmostOcc {alpha : Type} (s u : List alpha) (pos : Nat) : Prop :=
  OccursAt s u pos /\ forall q, q < pos -> Not (OccursAt s u q)

/-- Computable leftmost occurrence position of `u` in `s` (or `s.length` if absent). -/
def leftmostOcc {alpha : Type} [DecidableEq alpha] (s u : List alpha) : Nat :=
  match (List.range (s.length + 1)).find? (fun p => decide (OccursAt s u p)) with
  | some p => p
  | none => s.length

/-- If `u` occurs in `s`, then `leftmostOcc s u` is its leftmost occurrence. -/
theorem isLeftmostOcc_leftmostOcc {alpha : Type} [DecidableEq alpha] {s u : List alpha} {pos : Nat}
    (hocc : OccursAt s u pos) : IsLeftmostOcc s u (leftmostOcc s u) := by
  unfold leftmostOcc
  cases hf : (List.range (s.length + 1)).find? (fun p => decide (OccursAt s u p)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf pos (List.mem_range.mpr (by have := hocc.1; omega))
    simp [hocc] at hnone
  | some p =>
    dsimp only
    have hp := List.find?_some hf; simp only [decide_eq_true_eq] at hp
    refine And.intro hp ?_
    intro q hqp hqocc
    have hpred := List.find?_eq_some_iff_append.mp hf
    cases hpred.2 with
    | intro as has =>
      cases has with
      | intro bs hbs =>
        have hlen_as : as.length = p := by
          have h1 := congrArg (fun l => l[as.length]?) hbs.1
          have hal : as.length < (List.range (s.length + 1)).length := by
            rw [hbs.1]; simp
          have hal2 : as.length < (as ++ p :: bs).length := by simp
          rw [List.getElem?_eq_getElem hal, List.getElem?_eq_getElem hal2,
            List.getElem_range, List.getElem_append_right (Nat.le_refl _)] at h1
          simp at h1; exact h1
        have hq_as : Membership.mem as q := by
          have hq_lt : q < as.length := by omega
          have hget : as[q]'hq_lt = q := by
            have h1 := congrArg (fun l => l[q]?) hbs.1
            have hql1 : q < (List.range (s.length + 1)).length := by simp; have := hqocc.1; omega
            have hql2 : q < (as ++ p :: bs).length := by simp; omega
            rw [List.getElem?_eq_getElem hql1, List.getElem?_eq_getElem hql2,
              List.getElem_range, List.getElem_append_left hq_lt] at h1
            injection h1 with heq; exact heq.symm
          rw [<- hget]; exact List.getElem_mem hq_lt
        have hnot := hbs.2 q hq_as
        simp [hqocc] at hnot

/-- Uniqueness of leftmost occurrence position. -/
theorem isLeftmostOcc_unique {alpha : Type} {s u : List alpha} {p1 p2 : Nat}
    (h1 : IsLeftmostOcc s u p1) (h2 : IsLeftmostOcc s u p2) : p1 = p2 := by
  by_cases hlt : p1 < p2
  . exact False.elim (h2.2 p1 hlt h1.1)
  . by_cases hgt : p2 < p1
    . exact False.elim (h1.2 p2 hgt h2.1)
    . omega

/-- `leftmostOcc s u` is at most any occurrence position of `u`. -/
theorem leftmostOcc_le_of_occursAt {alpha : Type} [DecidableEq alpha] {s u : List alpha} {pos : Nat}
    (hocc : OccursAt s u pos) : leftmostOcc s u <= pos := by
  have hlm := isLeftmostOcc_leftmostOcc hocc
  by_cases hle : leftmostOcc s u <= pos
  . exact hle
  . exact False.elim (hlm.2 pos (Nat.lt_of_not_ge hle) hocc)

/-- A prefix of an occurring word occurs at the same position. -/
theorem occursAt_of_prefix {alpha : Type} {s u v : List alpha} {pos : Nat}
    (hocc : OccursAt s v pos) (hpre : IsPrefix u v) : OccursAt s u pos := by
  cases hpre with
  | intro w hw =>
    rw [<- hw] at hocc
    refine And.intro (by have := hocc.1; simp at this; omega) ?_
    have h1 := congrArg (List.take u.length) hocc.2
    rw [List.take_left] at h1
    unfold slice at h1 |-
    rw [List.take_take] at h1
    have hmin : min u.length (pos + (u ++ w).length - pos) = u.length := by
      rw [List.length_append]; omega
    rw [hmin] at h1
    rwa [show pos + u.length - pos = u.length by omega]

/-- Interior substring of an occurrence occurs at the shifted position. -/
theorem occursAt_of_sub {alpha : Type} {s p u q : List alpha} {pos : Nat}
    (hocc : OccursAt s (p ++ u ++ q) pos) : OccursAt s u (pos + p.length) := by
  have hle' : pos + p.length + u.length <= s.length := by have := hocc.1; simp at this; omega
  refine And.intro hle' ?_
  have h1 : slice s pos (pos + p.length) ++ slice s (pos + p.length) (pos + p.length + u.length) ++
      slice s (pos + p.length + u.length) (pos + (p ++ u ++ q).length) = p ++ u ++ q := by
    rw [slice_append s (by omega) (by omega), slice_append s (by omega) (by simp; omega)]
    exact hocc.2
  have hpl : (slice s pos (pos + p.length)).length = p.length := by rw [slice_length s (by omega)]; omega
  have hul : (slice s (pos + p.length) (pos + p.length + u.length)).length = u.length := by
    rw [slice_length s (by omega)]; omega
  have hdrop := congrArg (fun l => (l.drop p.length).take u.length) h1
  rw [List.append_assoc, List.drop_left' hpl, List.take_left' hul] at hdrop
  rw [List.append_assoc, List.drop_left, List.take_left] at hdrop
  exact hdrop

/-- Starting 0-based position of Lyndon run `i` in `flattenRuns R`. -/
def runStart {alpha : Type} (R : List (LyndonRun alpha)) (i : Nat) : Nat :=
  (flattenRuns (R.take i)).length

/-- Concatenation `F_i ... F_{i+d-1}` of `d` consecutive Lyndon runs starting at `i`. -/
def runBlock {alpha : Type} (R : List (LyndonRun alpha)) (i d : Nat) : List alpha :=
  flattenRuns ((R.drop i).take d)

/-- `flattenRuns` distributes over append. -/
theorem flattenRuns_append {alpha : Type} (R1 R2 : List (LyndonRun alpha)) :
    flattenRuns (R1 ++ R2) = flattenRuns R1 ++ flattenRuns R2 := by
  simp [flattenRuns, List.map_append, List.flatten_append]

/-- `runStart R 0 = 0`. -/
theorem runStart_zero {alpha : Type} (R : List (LyndonRun alpha)) : runStart R 0 = 0 := by
  simp [runStart, flattenRuns]

/-- `runStart R R.length = (flattenRuns R).length`. -/
theorem runStart_length {alpha : Type} (R : List (LyndonRun alpha)) :
    runStart R R.length = (flattenRuns R).length := by
  simp [runStart]

/-- `runStart R (i + 1) = runStart R i + R[i].expand.length`. -/
theorem runStart_succ {alpha : Type} (R : List (LyndonRun alpha)) {i : Nat} (hi : i < R.length) :
    runStart R (i + 1) = runStart R i + (R[i]'hi).expand.length := by
  unfold runStart
  rw [List.take_succ_eq_append_getElem hi, flattenRuns_append]
  simp [flattenRuns]

/-- Every Lyndon run in a valid run list has positive expanded length. -/
theorem run_expand_length_pos {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i : Nat} (hi : i < R.length) :
    0 < (R[i]'hi).expand.length := by
  have h := hR.2.1 (R[i]'hi) (List.getElem_mem hi)
  have hne := repeatWord_ne_nil h.1.1 h.2
  cases heq : (R[i]'hi).expand with
  | nil => exact False.elim (hne heq)
  | cons _ _ => simp

/-- `runStart` is strictly increasing on `0 .. R.length`. -/
theorem runStart_strictMono {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i j : Nat}
    (hij : i < j) (hj : j <= R.length) : runStart R i < runStart R j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj_lt : j < R.length := by omega
    rw [runStart_succ R hj_lt]
    have hpos := run_expand_length_pos hR hj_lt
    by_cases heq : i = j
    . subst heq; omega
    . have := ih (by omega) (by omega); omega

/-- `runStart` is monotone on `0 .. R.length`. -/
theorem runStart_mono {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i j : Nat}
    (hij : i <= j) (hj : j <= R.length) : runStart R i <= runStart R j := by
  by_cases heq : i = j
  . subst heq; exact Nat.le_refl _
  . exact Nat.le_of_lt (runStart_strictMono hR (by omega) hj)

/-- `runStart` is injective on `0 .. R.length`. -/
theorem runStart_inj {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i j : Nat}
    (hi : i <= R.length) (hj : j <= R.length) (heq : runStart R i = runStart R j) : i = j := by
  by_cases h1 : i < j
  . have := runStart_strictMono hR h1 hj; omega
  . by_cases h2 : j < i
    . have := runStart_strictMono hR h2 hi; omega
    . omega

/-- `runBlock R i 0 = []`. -/
theorem runBlock_zero {alpha : Type} (R : List (LyndonRun alpha)) (i : Nat) :
    runBlock R i 0 = [] := by
  simp [runBlock, flattenRuns]

/-- `runBlock R i 1 = R[i].expand`. -/
theorem runBlock_one {alpha : Type} (R : List (LyndonRun alpha)) {i : Nat} (hi : i < R.length) :
    runBlock R i 1 = (R[i]'hi).expand := by
  unfold runBlock
  have htake : (R.drop i).take 1 = [R[i]'hi] := by rw [<- List.getElem_cons_drop hi]; rfl
  rw [htake]; simp [flattenRuns]

/-- Concatenation law for `runBlock`. -/
theorem runBlock_add {alpha : Type} (R : List (LyndonRun alpha)) (i d1 d2 : Nat) :
    runBlock R i (d1 + d2) = runBlock R i d1 ++ runBlock R (i + d1) d2 := by
  unfold runBlock; rw [List.take_add, flattenRuns_append, List.drop_drop, Nat.add_comm i d1]

/-- `runStart R i + (runBlock R i d).length = runStart R (i + d)`. -/
theorem runStart_add_runBlock {alpha : Type} (R : List (LyndonRun alpha)) {i d : Nat} :
    runStart R i + (runBlock R i d).length = runStart R (i + d) := by
  unfold runStart runBlock
  rw [<- List.length_append, <- flattenRuns_append, <- List.take_add]

/-- `runBlock R i d` has positive length when `1 <= d` and `i + d <= R.length`. -/
theorem runBlock_length_pos {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length) : 0 < (runBlock R i d).length := by
  have h1 := runStart_add_runBlock R (i := i) (d := d)
  have h2 := runStart_strictMono hR (show i < i + d by omega) hid
  omega

/-- Slice between `runStart R i` and `runStart R (i + d)` equals `runBlock R i d`. -/
theorem slice_runStart_eq_runBlock {alpha : Type} {s : List alpha} {R : List (LyndonRun alpha)}
    (hflat : flattenRuns R = s) {i d : Nat} :
    slice s (runStart R i) (runStart R (i + d)) = runBlock R i d := by
  have hsplit : R = R.take i ++ (R.drop i).take d ++ R.drop (i + d) := by
    rw [<- List.take_add, List.take_append_drop]
  have hs : s = flattenRuns (R.take i) ++ runBlock R i d ++ flattenRuns (R.drop (i + d)) := by
    rw [<- hflat]; conv => lhs; rw [hsplit]
    rw [flattenRuns_append, flattenRuns_append]; rfl
  rw [<- runStart_add_runBlock R (i := i) (d := d), hs]
  exact slice_middle (flattenRuns (R.take i)) (runBlock R i d) (flattenRuns (R.drop (i + d)))

/-- Trivial occurrence of `runBlock R i d` at `runStart R i`. -/
theorem occursAt_runBlock_trivial {alpha : Type} {s : List alpha} {R : List (LyndonRun alpha)}
    (hflat : flattenRuns R = s) {i d : Nat} :
    OccursAt s (runBlock R i d) (runStart R i) := by
  have h1 := runStart_add_runBlock R (i := i) (d := d)
  have hle : runStart R (i + d) <= s.length := by
    rw [<- hflat]
    unfold runStart
    have hsp : flattenRuns R = flattenRuns (R.take (i + d)) ++ flattenRuns (R.drop (i + d)) := by
      rw [<- flattenRuns_append, List.take_append_drop]
    rw [hsp, List.length_append]; omega
  refine And.intro (by omega) ?_
  rw [h1]; exact slice_runStart_eq_runBlock hflat

/-- Locate the unique run `j < i` containing a position `pos < runStart R i`. -/
theorem exists_run_containing {alpha : Type} {R : List (LyndonRun alpha)} {i pos : Nat}
    (hpos : pos < runStart R i) :
    exists j, j < i /\ runStart R j <= pos /\ pos < runStart R (j + 1) := by
  induction i with
  | zero => rw [runStart_zero] at hpos; omega
  | succ i ih =>
    by_cases hlt : pos < runStart R i
    . cases ih hlt with
      | intro j hj => exact Exists.intro j (And.intro (by omega) hj.2)
    . exact Exists.intro i (And.intro (by omega) (And.intro (Nat.le_of_not_lt hlt) hpos))

/-- Every factor copy `c < R[j].exp` of `R[j].word` occurs inside `s`. -/
theorem occursAt_run_copy {alpha : Type} {s : List alpha} {R : List (LyndonRun alpha)}
    (hflat : flattenRuns R = s) {j c : Nat} (hj : j < R.length) (hc : c < (R[j]'hj).exp) :
    OccursAt s (R[j]'hj).word (runStart R j + c * (R[j]'hj).word.length) := by
  have hrun : OccursAt s (R[j]'hj).expand (runStart R j) := by
    have h := occursAt_runBlock_trivial hflat (i := j) (d := 1)
    rwa [runBlock_one R hj] at h
  have hexp : (R[j]'hj).expand =
      repeatWord (R[j]'hj).word c ++ (R[j]'hj).word ++
      repeatWord (R[j]'hj).word ((R[j]'hj).exp - c - 1) := by
    unfold LyndonRun.expand
    have hsum : (R[j]'hj).exp = c + (1 + ((R[j]'hj).exp - c - 1)) := by omega
    conv => lhs; rw [hsum]
    rw [repeatWord_add, repeatWord_add, List.append_assoc]; simp [repeatWord]
  rw [hexp] at hrun
  have hsub := occursAt_of_sub hrun
  rwa [repeatWord_length] at hsub

/-- Decomposition of `L.flatten` at a cut `0 < t <= L.flatten.length`. -/
theorem flatten_cut_straddle {alpha : Type} {L : List (List alpha)} {t : Nat}
    (ht0 : 0 < t) (htL : t <= L.flatten.length) :
    exists P w Q, L.flatten = P ++ w ++ Q /\ Membership.mem L w /\
      P.length < t /\ t <= P.length + w.length := by
  induction L generalizing t with
  | nil => simp at htL; omega
  | cons a rest ih =>
    by_cases hle : t <= a.length
    . exact Exists.intro [] (Exists.intro a (Exists.intro rest.flatten
        (And.intro (by simp) (And.intro List.mem_cons_self (And.intro (by simp; omega) (by simp; omega))))))
    . have ht' : t - a.length <= rest.flatten.length := by
        rw [List.flatten_cons, List.length_append] at htL; omega
      cases ih (by omega) ht' with
      | intro P hP =>
        cases hP with
        | intro w hw =>
          cases hw with
          | intro Q hQ =>
            exact Exists.intro (a ++ P) (Exists.intro w (Exists.intro Q
              (And.intro (by simp [hQ.1, List.append_assoc])
                (And.intro (List.mem_cons_of_mem a hQ.2.1)
                  (And.intro (by simp; omega) (by simp; omega))))))

/-- Decomposition of `L.flatten` at a position `t < L.flatten.length`. -/
theorem flatten_pos_split {alpha : Type} {L : List (List alpha)} {t : Nat}
    (htL : t < L.flatten.length) :
    exists P w Q, L.flatten = P ++ w ++ Q /\ Membership.mem L w /\
      P.length <= t /\ t < P.length + w.length := by
  induction L generalizing t with
  | nil => simp at htL
  | cons a rest ih =>
    by_cases hlt : t < a.length
    . exact Exists.intro [] (Exists.intro a (Exists.intro rest.flatten
        (And.intro (by simp) (And.intro List.mem_cons_self (And.intro (by simp) (by simp; omega))))))
    . have ht' : t - a.length < rest.flatten.length := by
        rw [List.flatten_cons, List.length_append] at htL; omega
      cases ih ht' with
      | intro P hP =>
        cases hP with
        | intro w hw =>
          cases hw with
          | intro Q hQ =>
            exact Exists.intro (a ++ P) (Exists.intro w (Exists.intro Q
              (And.intro (by simp [hQ.1, List.append_assoc])
                (And.intro (List.mem_cons_of_mem a hQ.2.1)
                  (And.intro (by simp; omega) (by simp; omega))))))

/-- Every word in `expandRunsToFact ((R.drop i).take d)` equals `R[i'].word` for `i <= i' < i + d`. -/
theorem mem_expand_runBlock {alpha : Type} {R : List (LyndonRun alpha)} {i d : Nat}
    (hid : i + d <= R.length) {w : List alpha}
    (hw : Membership.mem (expandRunsToFact ((R.drop i).take d)) w) :
    exists i', exists (hi' : i' < R.length), i <= i' /\ i' < i + d /\ w = (R[i']'hi').word := by
  cases List.mem_flatten.mp hw with
  | intro blk hblk =>
    cases List.mem_map.mp hblk.1 with
    | intro r hr =>
      have hwblk := hblk.2; rw [<- hr.2] at hwblk
      have heq := List.eq_of_mem_replicate hwblk; subst heq
      cases List.mem_iff_getElem.mp hr.1 with
      | intro k hk =>
        cases hk with
        | intro hklt hrk =>
          have hlen_sub : ((R.drop i).take d).length = d := by
            rw [List.length_take, List.length_drop]; omega
          have hik : i + k < R.length := by omega
          refine Exists.intro (i + k) (Exists.intro hik (And.intro (by omega) (And.intro (by omega) ?_)))
          rw [<- hrk, List.getElem_take, List.getElem_drop]

/-- Lemma 4 Part 1 of Karkkainen et al. (STACS 2017): if `F_i ... F_{i+d-1}` has an
occurrence strictly to the left of `runStart R i`, its leftmost occurrence starts at
`runStart R j` for some `j < i` and is a prefix of `f_j`. -/
theorem lemma4_prev_occ_part1 {alpha : Type} [AlphabetOrder alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d pos0 : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length) (hleft : pos0 < runStart R i)
    (hlm : IsLeftmostOcc s (runBlock R i d) pos0) :
    exists j, exists (hj : j < R.length), j < i /\
      pos0 = runStart R j /\ IsPrefix (runBlock R i d) (R[j]'hj).word := by
  cases exists_run_containing hleft with
  | intro j hj_all =>
    have hji : j < i := hj_all.1
    have hpos_ge : runStart R j <= pos0 := hj_all.2.1
    have hpos_lt : pos0 < runStart R (j + 1) := hj_all.2.2
    have hj : j < R.length := by omega
    have hj_props := hR.2.1 (R[j]'hj) (List.getElem_mem hj)
    have hfj_pos : 0 < (R[j]'hj).word.length := by
      cases h : (R[j]'hj).word with | nil => exact False.elim (hj_props.1.1 h) | cons _ _ => simp
    have hsucc : runStart R (j + 1) = runStart R j + (R[j]'hj).exp * (R[j]'hj).word.length := by
      rw [runStart_succ R hj]
      exact congrArg (fun n => runStart R j + n) (repeatWord_length _ _)
    let wlen := (R[j]'hj).word.length
    let c := (pos0 - runStart R j) / wlen
    have hc_lt : c < (R[j]'hj).exp :=
      Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]
        change pos0 - runStart R j < (R[j]'hj).exp * (R[j]'hj).word.length
        omega)
    let copyStart := runStart R j + c * wlen
    let copyEnd := copyStart + wlen
    have hcopy_le : copyStart <= pos0 := by
      have hdm := Nat.div_mul_le_self (pos0 - runStart R j) wlen
      dsimp only [copyStart, c]; omega
    have hcopy_lt : pos0 < copyEnd := by
      have hmod : (pos0 - runStart R j) % wlen < wlen := Nat.mod_lt _ hfj_pos
      have hdiv := Nat.div_add_mod (pos0 - runStart R j) wlen
      have hmul : wlen * c = c * wlen := Nat.mul_comm wlen c
      dsimp only [copyEnd, copyStart, c] at hmul |-; omega
    have hcopy_occ : OccursAt s (R[j]'hj).word copyStart := occursAt_run_copy hR.1 hj hc_lt
    let blk := runBlock R i d
    let Lblk := expandRunsToFact ((R.drop i).take d)
    have hLblk_flat : Lblk.flatten = blk := expandRunsToFact_flatten _
    -- Step 1a: occurrence lies inside `[copyStart, copyEnd)`.
    have hcontained : pos0 + blk.length <= copyEnd := by
      by_cases hle : pos0 + blk.length <= copyEnd
      . exact hle
      . exfalso
        cases flatten_cut_straddle (L := Lblk) (t := copyEnd - pos0) (by omega)
            (by rw [hLblk_flat]; omega) with
        | intro P hP =>
          cases hP with
          | intro w hw =>
            cases hw with
            | intro Q hQ =>
              cases mem_expand_runBlock hid hQ.2.1 with
              | intro i' hi'_ex =>
                cases hi'_ex with
                | intro hi' hi'_all =>
                  have hw_eq : w = (R[i']'hi').word := hi'_all.2.2
                  subst hw_eq
                  let uStart := pos0 + P.length
                  have hu_suf : slice s copyStart uStart ++ slice s uStart copyEnd = (R[j]'hj).word :=
                    (slice_append s (by omega) (by omega)).trans hcopy_occ.2
                  have hu_pre : IsPrefix (slice s uStart copyEnd) (R[i']'hi').word := by
                    refine Exists.intro (slice s copyEnd (uStart + (R[i']'hi').word.length)) ?_
                    rw [slice_append s (by omega) (by omega)]
                    have hocc_blk : OccursAt s (P ++ (R[i']'hi').word ++ Q) pos0 := by
                      rw [<- hQ.1, hLblk_flat]; exact hlm.1
                    exact (occursAt_of_sub hocc_blk).2
                  have hlt_f := isStrictDecRuns_get hR.2.2 j i' hj hi' (by have := hi'_all.1; omega)
                  have hu_le := lexLe_of_isPrefix hu_pre
                  by_cases hcs : copyStart = uStart
                  . have hfj_eq : slice s uStart copyEnd = (R[j]'hj).word := by
                      rw [<- hcs]; exact hcopy_occ.2
                    rw [hfj_eq] at hu_le
                    exact lexLt_irrefl _ (lexLt_of_lexLe_of_lexLt hu_le hlt_f)
                  . have hv_ne : Not (slice s copyStart uStart = []) := by
                      intro hnil; have := congrArg List.length hnil
                      rw [slice_length s (by have := hcopy_occ.1; omega)] at this; simp at this; omega
                    have hu_ne : Not (slice s uStart copyEnd = []) := by
                      intro hnil; have := congrArg List.length hnil
                      rw [slice_length s (by have := hcopy_occ.1; omega)] at this; simp at this; omega
                    have hfj_lt := hj_props.1.2 _ _ hv_ne hu_ne hu_suf
                    exact lexLt_irrefl _ (lexLt_trans (lexLt_of_lexLt_of_lexLe hfj_lt hu_le) hlt_f)
    -- Step 1b: `pos0 = copyStart`.
    have hpos_eq_copy : pos0 = copyStart := by
      by_cases heq : pos0 = copyStart
      . exact heq
      . exfalso
        let v := slice s copyStart pos0
        let w := slice s (pos0 + blk.length) copyEnd
        have hfj_decomp : v ++ (blk ++ w) = (R[j]'hj).word := by
          rw [<- List.append_assoc]
          have h1 : v ++ blk = slice s copyStart (pos0 + blk.length) := by
            have hb : slice s pos0 (pos0 + blk.length) = blk := hlm.1.2
            calc v ++ blk
                = slice s copyStart pos0 ++ slice s pos0 (pos0 + blk.length) := by rw [hb]
              _ = slice s copyStart (pos0 + blk.length) := slice_append s hcopy_le (Nat.le_add_right _ _)
          rw [h1]; exact (slice_append s (by omega) hcontained).trans hcopy_occ.2
        have hv_ne : Not (v = []) := by
          intro hnil; have := congrArg List.length hnil
          rw [slice_length s (by have := hcopy_occ.1; omega)] at this; simp at this; omega
        have hblk_pos : 0 < blk.length := runBlock_length_pos hR hd hid
        have hbw_ne : Not (blk ++ w = []) := by
          intro hnil; have := congrArg List.length hnil
          rw [List.length_append, List.length_nil] at this; omega
        have hfj_lt_bw := hj_props.1.2 v (blk ++ w) hv_ne hbw_ne hfj_decomp
        have hcs_lt : copyStart < pos0 := Nat.lt_of_le_of_ne hcopy_le (Ne.symm heq)
        have hnot_pre_blk : Not (IsPrefix blk (R[j]'hj).word) := fun hp =>
          hlm.2 copyStart hcs_lt (occursAt_of_prefix hcopy_occ hp)
        have hnot_pre_fj : Not (IsPrefix (R[j]'hj).word (blk ++ w)) := by
          intro hp
          have hlen := isPrefix_length_le hp
          have hfj_len := congrArg List.length hfj_decomp
          have hv_pos : 0 < v.length := by
            cases h : v with | nil => exact False.elim (hv_ne h) | cons _ _ => simp
          simp at hfj_len hlen; omega
        cases exists_mismatch_of_lexLt_not_prefix hfj_lt_bw hnot_pre_fj with
        | intro p hp =>
          cases hp with
          | intro a ha =>
            cases ha with
            | intro b hb =>
              cases hb with
              | intro u' hu' =>
                cases hu' with
                | intro v' hv' =>
                  have hfj_p : (R[j]'hj).word = p ++ a :: u' := hv'.1
                  have hbw_p : blk ++ w = p ++ b :: v' := hv'.2.1
                  have hab : alphaLt a b := hv'.2.2
                  have hp_lt_blk : p.length < blk.length := by
                    by_cases hlt : p.length < blk.length
                    . exact hlt
                    . exfalso
                      have hblk_eq : p.take blk.length = blk := by
                        have h1 := congrArg (List.take blk.length) hbw_p
                        rw [List.take_left, List.take_append_of_le_length (Nat.le_of_not_lt hlt)] at h1
                        exact h1.symm
                      have hpsp : blk ++ p.drop blk.length = p := by
                        have hsp := List.take_append_drop blk.length p; rwa [hblk_eq] at hsp
                      exact hnot_pre_blk (Exists.intro (p.drop blk.length ++ a :: u')
                        (by rw [<- List.append_assoc, hpsp, <- hfj_p]))
                  cases flatten_pos_split (L := Lblk) (t := p.length) (by rw [hLblk_flat]; exact hp_lt_blk) with
                  | intro P hP =>
                    cases hP with
                    | intro g hg =>
                      cases hg with
                      | intro Q hQ =>
                        cases mem_expand_runBlock hid hQ.2.1 with
                        | intro i' hi'_ex =>
                          cases hi'_ex with
                          | intro hi' hi'_all =>
                            have hg_eq : g = (R[i']'hi').word := hi'_all.2.2
                            subst hg_eq
                            have h1blk : P ++ (R[i']'hi').word ++ Q = blk := by rw [<- hQ.1, hLblk_flat]
                            have h2eq : P ++ ((R[i']'hi').word ++ Q ++ w) = p ++ (b :: v') := by
                              rw [<- hbw_p, <- h1blk]; simp [List.append_assoc]
                            have hP_take : p.take P.length = P := by
                              have h3 := congrArg (List.take P.length) h2eq
                              rw [List.take_left, List.take_append_of_le_length hQ.2.2.1] at h3
                              exact h3.symm
                            let r := p.drop P.length
                            have hr : P ++ r = p := by
                              have := List.take_append_drop P.length p; rwa [hP_take] at this
                            have hfj_P : (R[j]'hj).word = P ++ (r ++ a :: u') := by
                              rw [hfj_p, <- hr, List.append_assoc]
                            have h3 : (R[i']'hi').word ++ (Q ++ w) = r ++ (b :: v') := by
                              have h2' : P ++ ((R[i']'hi').word ++ (Q ++ w)) = P ++ (r ++ (b :: v')) := by
                                calc P ++ ((R[i']'hi').word ++ (Q ++ w))
                                    = P ++ ((R[i']'hi').word ++ Q ++ w) := by simp [List.append_assoc]
                                  _ = p ++ (b :: v') := h2eq
                                  _ = P ++ (r ++ (b :: v')) := by rw [<- hr, List.append_assoc]
                              exact List.append_cancel_left h2'
                            have hr_lt : r.length < (R[i']'hi').word.length := by
                              have := congrArg List.length hr; simp at this; omega
                            have htake_r1 : (R[i']'hi').word.take (r.length + 1) = r ++ [b] := by
                              have h4 := congrArg (List.take (r.length + 1)) h3
                              rw [List.take_append_of_le_length (by omega)] at h4
                              have hrb : (r ++ b :: v').take (r.length + 1) = r ++ [b] := by
                                rw [List.take_append, List.take_of_length_le (by omega)]
                                rw [show r.length + 1 - r.length = 1 by omega]; rfl
                              exact h4.trans hrb
                            have hg_r : (R[i']'hi').word =
                                r ++ b :: (R[i']'hi').word.drop (r.length + 1) := by
                              have hsp := (List.take_append_drop (r.length + 1) (R[i']'hi').word).symm
                              rwa [htake_r1, List.append_assoc] at hsp
                            have hx_lt_fi' : lexLt (r ++ a :: u') (R[i']'hi').word := by
                              rw [hg_r]; exact (lexLt_append_left r (a :: u') _).mpr (Or.inl hab)
                            have hx_lt_fj := lexLt_trans hx_lt_fi'
                              (isStrictDecRuns_get hR.2.2 j i' hj hi' (by have := hi'_all.1; omega))
                            by_cases hPnil : P = []
                            . subst hPnil; simp at hfj_P; rw [<- hfj_P] at hx_lt_fj
                              exact lexLt_irrefl _ hx_lt_fj
                            . have hx_ne : Not (r ++ a :: u' = []) := by
                                intro hnil; have := congrArg List.length hnil; simp at this
                              exact lexLt_asymm (hj_props.1.2 P (r ++ a :: u') hPnil hx_ne hfj_P.symm) hx_lt_fj
    -- Step 1c: `blk <+: f_j` and `c = 0`.
    have hpre : IsPrefix blk (R[j]'hj).word := by
      refine Exists.intro (slice s (pos0 + blk.length) copyEnd) ?_
      rw [hpos_eq_copy] at hcontained |-
      have h1 : slice s copyStart (copyStart + blk.length) = blk := by rw [<- hpos_eq_copy]; exact hlm.1.2
      calc blk ++ slice s (copyStart + blk.length) copyEnd
          = slice s copyStart (copyStart + blk.length) ++ slice s (copyStart + blk.length) copyEnd := by rw [h1]
        _ = slice s copyStart copyEnd := slice_append s (by omega) hcontained
        _ = (R[j]'hj).word := hcopy_occ.2
    have hc0 : c = 0 := by
      by_cases hcz : c = 0
      . exact hcz
      . exfalso
        have hocc0 : OccursAt s (R[j]'hj).word (runStart R j) := by
          simpa using occursAt_run_copy hR.1 hj (show 0 < (R[j]'hj).exp by have := hj_props.2; omega)
        have hmul_pos : 0 < c * wlen := Nat.mul_pos (Nat.pos_of_ne_zero hcz) hfj_pos
        exact hlm.2 (runStart R j) (by omega) (occursAt_of_prefix hocc0 hpre)
    exact Exists.intro j (Exists.intro hj (And.intro hji
      (And.intro (by rw [hpos_eq_copy]; simp [copyStart, hc0]) hpre)))

/-- Lemma 4 Part 2 of Karkkainen et al. (STACS 2017): if `F_i ... F_{i+d-1}` has leftmost
occurrence `runStart R j` with `j < i`, then it is a prefix of `f_k` for all `j < k < i`. -/
theorem lemma4_prev_occ_part2 {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) :
    forall d i j, j < R.length ->
      1 <= d -> i + d <= R.length -> j < i ->
      IsLeftmostOcc s (runBlock R i d) (runStart R j) ->
      forall k (hk : k < R.length), j < k -> k < i ->
        IsPrefix (runBlock R i d) (R[k]'hk).word := by
  intro d
  induction d with
  | zero => intro _ _ _ hd; omega
  | succ d' ih =>
    intro i j hj _ hid hji hlm k hk hjk hki
    cases lemma4_prev_occ_part1 hR (show 1 <= d' + 1 by omega) hid
        (runStart_strictMono hR hji (by omega)) hlm with
    | intro j0 hj0_ex =>
      cases hj0_ex with
      | intro hj0 hj0_all =>
        have hjj0 : j = j0 := runStart_inj hR (by omega) (by omega) hj0_all.2.1
        subst hjj0
        have hpre_j : IsPrefix (runBlock R i (d' + 1)) (R[j]'hj).word := hj0_all.2.2
        cases d' with
        | zero =>
          have hFi_lt_fk : lexLt (runBlock R i 1 ++ []) (R[k]'hk).word := by
            rw [List.append_nil, runBlock_one R (by omega)]; exact lemma3_f_vs_F hR hk (by omega) hki
          have hfk_lt_fj := isStrictDecRuns_get hR.2.2 j k hj hk hjk
          cases hpre_j with
          | intro y hy =>
            rw [<- hy] at hfk_lt_fj
            exact lemma2_between hFi_lt_fk hfk_lt_fj
        | succ d'' =>
          let Fi := runBlock R i 1
          let beta := runBlock R (i + 1) (d'' + 1)
          have hblk_split : runBlock R i (d'' + 2) = Fi ++ beta := by
            rw [show d'' + 2 = 1 + (d'' + 1) by omega]; exact runBlock_add R i 1 (d'' + 1)
          have hFi_occ : OccursAt s Fi (runStart R j) :=
            occursAt_of_prefix hlm.1 (Exists.intro beta hblk_split.symm)
          have hFi_lm := isLeftmostOcc_leftmostOcc hFi_occ
          have hFi_lt_i : leftmostOcc s Fi < runStart R i :=
            Nat.lt_of_le_of_lt (leftmostOcc_le_of_occursAt hFi_occ) (runStart_strictMono hR hji (by omega))
          cases lemma4_prev_occ_part1 hR (Nat.le_refl 1) (by omega) hFi_lt_i hFi_lm with
          | intro j1 hj1_ex =>
            cases hj1_ex with
            | intro hj1 hj1_all =>
              have hj1_le_j : j1 <= j := by
                have hle := leftmostOcc_le_of_occursAt hFi_occ
                rw [hj1_all.2.1] at hle
                by_cases h1 : j1 <= j
                . exact h1
                . have := runStart_strictMono hR (Nat.lt_of_not_ge h1) (by omega); omega
              have hFi_pre_fk : IsPrefix Fi (R[k]'hk).word := by
                have hFi_lt_fk : lexLt (Fi ++ []) (R[k]'hk).word := by
                  rw [List.append_nil, show Fi = (R[i]'(by omega)).expand from runBlock_one R (by omega)]
                  exact lemma3_f_vs_F hR hk (by omega) hki
                have hfk_lt_fj1 := isStrictDecRuns_get hR.2.2 j1 k hj1 hk (by omega)
                cases hj1_all.2.2 with
                | intro y1 hy1 =>
                  rw [<- hy1] at hfk_lt_fj1
                  exact lemma2_between hFi_lt_fk hfk_lt_fj1
              have hbeta_occ : OccursAt s beta (runStart R j + Fi.length) := by
                have h0 : OccursAt s (Fi ++ beta ++ []) (runStart R j) := by
                  rw [List.append_nil, <- hblk_split]; exact hlm.1
                exact occursAt_of_sub h0
              have hbeta_lm := isLeftmostOcc_leftmostOcc hbeta_occ
              have hFi_lt_fj : Fi.length < (R[j]'hj).word.length := by
                have hle := isPrefix_length_le hpre_j
                have hpb : 0 < beta.length :=
                  runBlock_length_pos hR (by omega) (show (i + 1) + (d'' + 1) <= R.length by omega)
                rw [hblk_split, List.length_append] at hle; omega
              have hfj_le_Fj := isPrefix_length_le (isPrefix_repeatWord (R[j]'hj).word
                (hR.2.1 (R[j]'hj) (List.getElem_mem hj)).2)
              have hbeta_lt_j1 : leftmostOcc s beta < runStart R (j + 1) := by
                have hle := leftmostOcc_le_of_occursAt hbeta_occ
                rw [runStart_succ R hj]; unfold LyndonRun.expand at *; omega
              have hbeta_lt_i1 : leftmostOcc s beta < runStart R (i + 1) :=
                Nat.lt_of_lt_of_le hbeta_lt_j1 (runStart_mono hR (by omega) (by omega))
              cases lemma4_prev_occ_part1 hR (by omega) (show (i + 1) + (d'' + 1) <= R.length by omega)
                  hbeta_lt_i1 hbeta_lm with
              | intro j2 hj2_ex =>
                cases hj2_ex with
                | intro hj2 hj2_all =>
                  have hj2_le_j : j2 <= j := by
                    have hlt := hbeta_lt_j1; rw [hj2_all.2.1] at hlt
                    by_cases h2 : j2 <= j
                    . exact h2
                    . have := runStart_mono hR (show j + 1 <= j2 by omega) (by omega); omega
                  have hbeta_lm2 : IsLeftmostOcc s beta (runStart R j2) := by
                    rw [<- hj2_all.2.1]; exact hbeta_lm
                  have hbeta_pre_fk := ih (i + 1) j2 hj2 (by omega) (by omega) (by omega) hbeta_lm2
                    k hk (by omega) (by omega)
                  cases hpre_j with
                  | intro y hy =>
                    cases hFi_pre_fk with
                    | intro z hz =>
                      cases hbeta_pre_fk with
                      | intro y' hy' =>
                        have hfk_lt_fj := isStrictDecRuns_get hR.2.2 j k hj hk hjk
                        have hz_lt : lexLt z (beta ++ y) := by
                          rw [<- hz, <- hy, hblk_split, List.append_assoc] at hfk_lt_fj
                          exact (lexLt_append_left Fi z (beta ++ y)).mp hfk_lt_fj
                        have hFi_ne : Not (Fi = []) := by
                          intro hnil
                          have hp : 0 < Fi.length :=
                            runBlock_length_pos hR (Nat.le_refl 1) (show i + 1 <= R.length by omega)
                          rw [hnil] at hp; simp at hp
                        have hz_ne : Not (z = []) := by
                          intro hnil; subst hnil; simp at hz
                          have hlt := lemma3_f_vs_F hR hk (by omega) hki
                          rw [<- runBlock_one R (by omega), show runBlock R i 1 = Fi from rfl, hz] at hlt
                          exact lexLt_irrefl _ hlt
                        have hfk_lt_z : lexLt (beta ++ y') z := by
                          rw [hy']; exact (hR.2.1 (R[k]'hk) (List.getElem_mem hk)).1.2 Fi z hFi_ne hz_ne hz
                        cases lemma2_between hfk_lt_z hz_lt with
                        | intro r hr => exact Exists.intro r (by rw [hblk_split, List.append_assoc, hr, hz])

/-! ## Section 5: Non-Overlapping LZ77 Factorization and Phrase Boundaries -/

/-- Specification of the greedy non-overlapping LZ77 factorization `s = p_1 ... p_z`. -/
def IsLZ77No {alpha : Type} (s : List alpha) (P : List (List alpha)) : Prop :=
  P.flatten = s /\
    (forall p, Membership.mem P p -> Not (p = [])) /\
    forall t (ht : t < P.length),
      let pref := (P.take t).flatten
      let rem := (P.drop t).flatten
      let p := P[t]'ht
      (p.length = 1 /\ Not (OccursIn p pref)) \/
      (OccursIn p pref /\ forall q, IsPrefix q rem -> p.length < q.length -> Not (OccursIn q pref))

/-- Search downward from `k` for the largest `len <= k` such that `rem.take len` occurs in `pref`. -/
def longestMatchAux {alpha : Type} [DecidableEq alpha] (pref rem : List alpha) : Nat -> Nat
  | 0 => 0
  | k + 1 => if OccursIn (rem.take (k + 1)) pref then k + 1 else longestMatchAux pref rem k

/-- Upper bound `longestMatchAux pref rem k <= k`. -/
theorem longestMatchAux_le {alpha : Type} [DecidableEq alpha] (pref rem : List alpha) (k : Nat) :
    longestMatchAux pref rem k <= k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold longestMatchAux
    by_cases h : OccursIn (rem.take (k + 1)) pref
    . simp [h]
    . simp only [h, ite_false]; omega

/-- Positive output of `longestMatchAux` witnesses an occurrence in `pref`. -/
theorem longestMatchAux_occurs {alpha : Type} [DecidableEq alpha] (pref rem : List alpha) (k : Nat)
    (hpos : 0 < longestMatchAux pref rem k) :
    OccursIn (rem.take (longestMatchAux pref rem k)) pref := by
  induction k with
  | zero => simp [longestMatchAux] at hpos
  | succ k ih =>
    unfold longestMatchAux at hpos |-
    by_cases h : OccursIn (rem.take (k + 1)) pref
    . simp [h]
    . simp only [h, ite_false] at hpos |-; exact ih hpos

/-- No longer prefix up to `k` occurs in `pref`. -/
theorem longestMatchAux_max {alpha : Type} [DecidableEq alpha] (pref rem : List alpha) (k m : Nat)
    (hgt : longestMatchAux pref rem k < m) (hle : m <= k) : Not (OccursIn (rem.take m) pref) := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold longestMatchAux at hgt
    by_cases h : OccursIn (rem.take (k + 1)) pref
    . simp only [h, ite_true] at hgt; omega
    . simp only [h, ite_false] at hgt
      by_cases heq : m = k + 1
      . subst heq; exact h
      . exact ih hgt (by omega)

/-- Length of the greedy non-overlapping LZ77 phrase starting at offset `pos`. -/
def lzStepLen {alpha : Type} [DecidableEq alpha] (s : List alpha) (pos : Nat) : Nat :=
  let pref := s.take pos
  let rem := s.drop pos
  let m := longestMatchAux pref rem rem.length
  if m = 0 then 1 else m

/-- Fuel-bounded greedy non-overlapping LZ77 loop starting from offset `pos`. -/
def lz77NoFuel {alpha : Type} [DecidableEq alpha] (s : List alpha) :
    Nat -> Nat -> List (List alpha)
  | 0, _ => []
  | fuel + 1, pos =>
    if pos < s.length then
      let len := lzStepLen s pos
      (s.drop pos).take len :: lz77NoFuel s fuel (pos + len)
    else []

/-- Constructive greedy non-overlapping LZ77 factorization of `s`. -/
def lz77No {alpha : Type} [DecidableEq alpha] (s : List alpha) : List (List alpha) :=
  lz77NoFuel s s.length 0

/-- Inductive specification of `lz77NoFuel`. -/
theorem lz77NoFuel_spec {alpha : Type} [DecidableEq alpha] (s : List alpha) (fuel pos : Nat)
    (hle : pos <= s.length) (hfuel : s.length - pos <= fuel) :
    (lz77NoFuel s fuel pos).flatten = s.drop pos /\
    (forall p, Membership.mem (lz77NoFuel s fuel pos) p -> Not (p = [])) /\
    forall t (ht : t < (lz77NoFuel s fuel pos).length),
      let pref := s.take pos ++ ((lz77NoFuel s fuel pos).take t).flatten
      let rem := ((lz77NoFuel s fuel pos).drop t).flatten
      let p := (lz77NoFuel s fuel pos)[t]'ht
      (p.length = 1 /\ Not (OccursIn p pref)) \/
      (OccursIn p pref /\ forall q, IsPrefix q rem -> p.length < q.length -> Not (OccursIn q pref)) := by
  induction fuel generalizing pos with
  | zero =>
    have hpeq : pos = s.length := by omega
    subst hpeq
    refine And.intro (by simp [lz77NoFuel])
      (And.intro (fun _ hp => by cases hp) (fun _ ht => by simp [lz77NoFuel] at ht))
  | succ fuel ih =>
    unfold lz77NoFuel
    by_cases hlt : pos < s.length
    . simp only [hlt, ite_true]
      let pref0 := s.take pos
      let rem0 := s.drop pos
      let m := longestMatchAux pref0 rem0 rem0.length
      let len := lzStepLen s pos
      have hlen_def : len = if m = 0 then 1 else m := rfl
      have hlen_pos : 1 <= len := by
        rw [hlen_def]; by_cases hm : m = 0
        . simp [hm]
        . simp only [hm, ite_false]; omega
      have hlen_le : len <= rem0.length := by
        rw [hlen_def]; by_cases hm : m = 0
        . simp only [hm, ite_true, rem0, List.length_drop]; omega
        . simp only [hm, ite_false]; exact longestMatchAux_le pref0 rem0 rem0.length
      have hpos_len : pos + len <= s.length := by simp only [rem0, List.length_drop] at hlen_le; omega
      have hrec := ih (pos + len) hpos_len (by omega)
      have hflat : (rem0.take len :: lz77NoFuel s fuel (pos + len)).flatten = rem0 := by
        have hd : s.drop (pos + len) = rem0.drop len := by simp [rem0, List.drop_drop]
        simp [hrec.1, hd, List.take_append_drop]
      have hp0_len : (rem0.take len).length = len := by rw [List.length_take]; omega
      have hp0_ne : Not (rem0.take len = []) := by
        intro hnil; have := congrArg List.length hnil; rw [hp0_len] at this; simp at this; omega
      refine And.intro hflat (And.intro ?_ ?_)
      . intro p hp; cases hp with | head => exact hp0_ne | tail _ hmem => exact hrec.2.1 p hmem
      . intro t ht
        cases t with
        | zero =>
          simp only [List.take_zero, List.flatten_nil, List.append_nil, List.drop_zero, List.getElem_cons_zero]
          change ((rem0.take len).length = 1 /\ Not (OccursIn (rem0.take len) pref0)) \/
            (OccursIn (rem0.take len) pref0 /\
              forall q, IsPrefix q (rem0.take len :: lz77NoFuel s fuel (pos + len)).flatten ->
                (rem0.take len).length < q.length -> Not (OccursIn q pref0))
          rw [hflat, hp0_len]
          by_cases hm : m = 0
          . left; have hlen1 : len = 1 := by rw [hlen_def]; simp [hm]
            refine And.intro hlen1 ?_
            rw [hlen1]
            exact longestMatchAux_max pref0 rem0 rem0.length 1 (by omega) (by rw [<- hlen1]; exact hlen_le)
          . right; have hlenm : len = m := by rw [hlen_def]; simp [hm]
            refine And.intro (by rw [hlenm]; exact longestMatchAux_occurs pref0 rem0 rem0.length (by omega)) ?_
            intro q hqpre hqlen
            have hq_eq : q = rem0.take q.length := by
              cases hqpre with | intro r hr =>
                have h1 := congrArg (List.take q.length) hr; rwa [List.take_left] at h1
            rw [hq_eq]
            exact longestMatchAux_max pref0 rem0 rem0.length q.length (by omega) (isPrefix_length_le hqpre)
        | succ t' =>
          have ht' : t' < (lz77NoFuel s fuel (pos + len)).length := by
            change t' + 1 < (rem0.take len :: lz77NoFuel s fuel (pos + len)).length at ht
            rw [List.length_cons] at ht; omega
          have hsub := hrec.2.2 t' ht'
          have hpref_eq : s.take pos ++ (rem0.take len :: (lz77NoFuel s fuel (pos + len)).take t').flatten =
              s.take (pos + len) ++ ((lz77NoFuel s fuel (pos + len)).take t').flatten := by
            simp only [List.flatten_cons, <- List.append_assoc]
            congr 1; simp only [rem0, <- List.take_add]
          dsimp only at hsub |-
          rw [List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ]
          rwa [hpref_eq]
    . simp only [hlt, ite_false]
      have hdrop : s.drop pos = [] := List.drop_eq_nil_iff.mpr (by omega)
      refine And.intro hdrop.symm (And.intro (fun _ hp => by cases hp) (fun _ ht => by simp at ht))

/-- Correctness of `lz77No`. -/
theorem lz77No_spec {alpha : Type} [DecidableEq alpha] (s : List alpha) : IsLZ77No s (lz77No s) := by
  have h := lz77NoFuel_spec s s.length 0 (Nat.zero_le _) (by omega)
  refine And.intro (by simpa [lz77No] using h.1) (And.intro h.2.1 ?_)
  intro t ht
  have hs := h.2.2 t ht
  dsimp only at hs |-
  rw [List.take_zero, List.nil_append] at hs
  exact hs

/-- Uniqueness of the greedy non-overlapping LZ77 factorization. -/
theorem isLZ77No_unique {alpha : Type} {s : List alpha} {P1 P2 : List (List alpha)}
    (h1 : IsLZ77No s P1) (h2 : IsLZ77No s P2) : P1 = P2 := by
  have hprefix_eq : forall t, P1.take t = P2.take t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hdrop_pos : forall {P : List (List alpha)}, IsLZ77No s P -> t < P.length ->
          (P.take t).flatten.length < s.length := by
        intro P hP ht
        have hsp : (P.take t).flatten ++ (P.drop t).flatten = s := by
          rw [<- List.flatten_append, List.take_append_drop, hP.1]
        have hlen := congrArg List.length hsp
        have hdne : Not ((P.drop t).flatten = []) := by
          rw [<- List.getElem_cons_drop ht]
          intro hnil; exact hP.2.1 _ (List.getElem_mem ht) (List.append_eq_nil_iff.mp hnil).1
        cases hd : (P.drop t).flatten with
        | nil => exact False.elim (hdne hd)
        | cons _ _ => rw [hd, List.length_append, List.length_cons] at hlen; omega
      by_cases ht1 : t < P1.length
      . by_cases ht2 : t < P2.length
        . have hrem_eq : (P1.drop t).flatten = (P2.drop t).flatten := by
            have h1s : (P1.take t).flatten ++ (P1.drop t).flatten = s := by
              rw [<- List.flatten_append, List.take_append_drop, h1.1]
            have h2s : (P2.take t).flatten ++ (P2.drop t).flatten = s := by
              rw [<- List.flatten_append, List.take_append_drop, h2.1]
            rw [ih] at h1s; exact List.append_cancel_left (h1s.trans h2s.symm)
          have hp1_pre : IsPrefix (P1[t]'ht1) (P2.drop t).flatten := by
            rw [<- hrem_eq, <- List.getElem_cons_drop ht1]
            exact Exists.intro (P1.drop (t + 1)).flatten rfl
          have hp2_pre : IsPrefix (P2[t]'ht2) (P2.drop t).flatten := by
            rw [<- List.getElem_cons_drop ht2]
            exact Exists.intro (P2.drop (t + 1)).flatten rfl
          have hs1 := h1.2.2 t ht1; have hs2 := h2.2.2 t ht2
          dsimp only at hs1 hs2; rw [ih, hrem_eq] at hs1
          have hpre_of_len : forall {u v w : List alpha},
              IsPrefix u w -> IsPrefix v w -> u.length <= v.length -> IsPrefix u v := by
            intro u v w hu hv hle
            cases hu with | intro r1 hr1 =>
              cases hv with | intro r2 hr2 =>
                have h := congrArg (List.take u.length) (hr1.trans hr2.symm)
                rw [List.take_left, List.take_append_of_le_length hle] at h
                have hsp := List.take_append_drop u.length v; rw [<- h] at hsp
                exact Exists.intro (v.drop u.length) hsp
          have hlen_eq : (P1[t]'ht1).length = (P2[t]'ht2).length := by
            cases hs1 with
            | inl ha =>
              cases hs2 with
              | inl hb => omega
              | inr hb =>
                have hp2pos : 1 <= (P2[t]'ht2).length := by
                  cases h : P2[t]'ht2 with
                  | nil => exact False.elim (h2.2.1 _ (List.getElem_mem ht2) h)
                  | cons _ _ => simp
                cases hb.1 with | intro pos hpos =>
                  exact False.elim (ha.2 (Exists.intro pos
                    (occursAt_of_prefix hpos (hpre_of_len hp1_pre hp2_pre (by omega)))))
            | inr ha =>
              cases hs2 with
              | inl hb =>
                have hp1pos : 1 <= (P1[t]'ht1).length := by
                  cases h : P1[t]'ht1 with
                  | nil => exact False.elim (h1.2.1 _ (List.getElem_mem ht1) h)
                  | cons _ _ => simp
                cases ha.1 with | intro pos hpos =>
                  exact False.elim (hb.2 (Exists.intro pos
                    (occursAt_of_prefix hpos (hpre_of_len hp2_pre hp1_pre (by omega)))))
              | inr hb =>
                by_cases h12 : (P1[t]'ht1).length < (P2[t]'ht2).length
                . exact False.elim (ha.2 _ hp2_pre h12 hb.1)
                . by_cases h21 : (P2[t]'ht2).length < (P1[t]'ht1).length
                  . exact False.elim (hb.2 _ hp1_pre h21 ha.1)
                  . omega
          have hp_eq : P1[t]'ht1 = P2[t]'ht2 := by
            cases hp1_pre with | intro r1 hr1 =>
              cases hp2_pre with | intro r2 hr2 =>
                have h := congrArg (List.take (P1[t]'ht1).length) (hr1.trans hr2.symm)
                rw [List.take_left, hlen_eq, List.take_left] at h; exact h
          rw [List.take_succ_eq_append_getElem ht1, List.take_succ_eq_append_getElem ht2, ih, hp_eq]
        . exfalso
          have h1lt := hdrop_pos h1 ht1
          rw [ih, List.take_of_length_le (Nat.le_of_not_lt ht2), h2.1] at h1lt; omega
      . by_cases ht2 : t < P2.length
        . exfalso
          have h2lt := hdrop_pos h2 ht2
          rw [<- ih, List.take_of_length_le (Nat.le_of_not_lt ht1), h1.1] at h2lt; omega
        . rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at ih |-; exact ih
  have h := hprefix_eq (Nat.max P1.length P2.length)
  rwa [List.take_of_length_le (Nat.le_max_left _ _), List.take_of_length_le (Nat.le_max_right _ _)] at h

/-- 0-based start position of phrase `t` in factorization `P`. -/
def phraseStart {alpha : Type} (P : List (List alpha)) (t : Nat) : Nat :=
  (P.take t).flatten.length

/-- `phraseStart P 0 = 0`. -/
theorem phraseStart_zero {alpha : Type} (P : List (List alpha)) : phraseStart P 0 = 0 := by
  simp [phraseStart]

/-- `phraseStart P P.length = P.flatten.length`. -/
theorem phraseStart_length {alpha : Type} (P : List (List alpha)) :
    phraseStart P P.length = P.flatten.length := by
  simp [phraseStart]

/-- `phraseStart P (t + 1) = phraseStart P t + P[t].length`. -/
theorem phraseStart_succ {alpha : Type} (P : List (List alpha)) {t : Nat} (ht : t < P.length) :
    phraseStart P (t + 1) = phraseStart P t + (P[t]'ht).length := by
  unfold phraseStart; rw [List.take_succ_eq_append_getElem ht, List.flatten_append]; simp

/-- Predicate asserting some phrase of `P` starts in `[a, b)`. -/
def HasBoundaryIn {alpha : Type} (P : List (List alpha)) (a b : Nat) : Prop :=
  exists t, t < P.length /\ a <= phraseStart P t /\ phraseStart P t < b

/-- Number of distinct phrases of `P` starting in `[a, b)`. -/
def boundaryCount {alpha : Type} (P : List (List alpha)) (a b : Nat) : Nat :=
  ((List.range P.length).filter (fun t => decide (a <= phraseStart P t /\ phraseStart P t < b))).length

/-- Full-string boundary count equals `P.length`. -/
theorem boundaryCount_full {alpha : Type} {s : List alpha} {P : List (List alpha)}
    (hflat : P.flatten = s) (hne : forall p, Membership.mem P p -> Not (p = [])) :
    boundaryCount P 0 s.length = P.length := by
  unfold boundaryCount
  have hall : (List.range P.length).filter
      (fun t => decide (0 <= phraseStart P t /\ phraseStart P t < s.length)) = List.range P.length := by
    apply List.filter_eq_self.mpr
    intro t ht
    have htl : t < P.length := List.mem_range.mp ht
    simp only [decide_eq_true_eq]
    refine And.intro (Nat.zero_le _) ?_
    have hsp : (P.take t).flatten ++ (P.drop t).flatten = s := by
      rw [<- List.flatten_append, List.take_append_drop, hflat]
    have hdp : 0 < (P.drop t).flatten.length := by
      rw [<- List.getElem_cons_drop htl, List.flatten_cons, List.length_append]
      cases h : P[t]'htl with
      | nil => exact False.elim (hne _ (List.getElem_mem htl) h)
      | cons _ _ => simp; omega
    have hlen := congrArg List.length hsp
    rw [List.length_append] at hlen; unfold phraseStart; omega
  rw [hall, List.length_range]

/-- Having a boundary in `[a, b)` gives `1 <= boundaryCount P a b`. -/
theorem boundaryCount_pos_of_hasBoundary {alpha : Type} {P : List (List alpha)} {a b : Nat}
    (h : HasBoundaryIn P a b) : 1 <= boundaryCount P a b := by
  cases h with
  | intro t ht =>
    unfold boundaryCount
    have hmem : Membership.mem ((List.range P.length).filter
        (fun t => decide (a <= phraseStart P t /\ phraseStart P t < b))) t :=
      List.mem_filter.mpr (And.intro (List.mem_range.mpr ht.1) (by simp [ht.2.1, ht.2.2]))
    cases hf : (List.range P.length).filter
        (fun t => decide (a <= phraseStart P t /\ phraseStart P t < b)) with
    | nil => rw [hf] at hmem; cases hmem
    | cons _ _ => simp

/-- General filter counting bound for pairwise disjoint Boolean predicates. -/
theorem sum_filter_le_of_disjoint {beta : Type} (xs : List beta) (Q : beta -> Bool)
    (Ps : List (beta -> Bool))
    (hsub : forall p, Membership.mem Ps p -> forall x, p x = true -> Q x = true)
    (hdisj : forall i j (hi : i < Ps.length) (hj : j < Ps.length),
      Not (i = j) -> forall x, (Ps[i]'hi) x = true -> (Ps[j]'hj) x = false) :
    (Ps.map (fun p => (xs.filter p).length)).sum <= (xs.filter Q).length := by
  induction xs with
  | nil =>
    have hzero : (Ps.map (fun _ => 0)).sum = 0 := by
      clear hsub hdisj; induction Ps with | nil => rfl | cons _ _ ih => simpa using ih
    simpa [List.filter] using hzero
  | cons x xs ih =>
    have hstep : (Ps.map (fun p => ((x :: xs).filter p).length)).sum =
        (Ps.map (fun p => if p x then 1 else 0)).sum + (Ps.map (fun p => (xs.filter p).length)).sum := by
      clear ih hsub hdisj
      induction Ps with
      | nil => simp
      | cons p rest ihp =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihp]
        simp only [List.filter_cons]
        cases p x <;> simp <;> omega
    rw [hstep]
    have hind : (Ps.map (fun p => if p x then 1 else 0)).sum <= if Q x then 1 else 0 := by
      have hgen : forall (Qs : List (beta -> Bool)),
          (forall p, Membership.mem Qs p -> p x = true -> Q x = true) ->
          (forall i j (hi : i < Qs.length) (hj : j < Qs.length),
            Not (i = j) -> (Qs[i]'hi) x = true -> (Qs[j]'hj) x = false) ->
          (Qs.map (fun p => if p x then 1 else 0)).sum <= if Q x then 1 else 0 := by
        intro Qs; induction Qs with
        | nil => intros; simp
        | cons p rest ihq =>
          intro hsub' hdisj'
          simp only [List.map_cons, List.sum_cons]
          cases hpx : p x with
          | false =>
            simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
            exact ihq (fun q hq => hsub' q (List.mem_cons_of_mem p hq))
              (fun i j hi hj hne => hdisj' (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega))
          | true =>
            have hQx := hsub' p List.mem_cons_self hpx
            have hall_false : forall q, Membership.mem rest q -> q x = false := by
              intro q hq
              cases List.mem_iff_getElem.mp hq with
              | intro j hj =>
                cases hj with
                | intro hjlt hqj =>
                  rw [<- hqj]
                  exact hdisj' 0 (j + 1) (by simp) (by simp; omega) (by omega) hpx
            have hrz : (rest.map (fun q => if q x then 1 else 0)).sum = 0 := by
              clear ihq hsub' hdisj' hpx hQx
              induction rest with
              | nil => rfl
              | cons q qs ihqs =>
                simp [hall_false q List.mem_cons_self,
                  ihqs (fun r hr => hall_false r (List.mem_cons_of_mem q hr))]
            simp [hQx, hrz]
      exact hgen Ps (fun p hp hpx => hsub p hp x hpx)
        (fun i j hi hj hne hix => hdisj i j hi hj hne x hix)
    simp only [List.filter_cons]
    cases hQx : Q x <;> simp [hQx] at hind |- <;> omega

/-- Monotonicity of `boundaryCount` under interval inclusion. -/
theorem boundaryCount_mono {alpha : Type} (P : List (List alpha)) {a1 b1 a2 b2 : Nat}
    (ha : a2 <= a1) (hb : b1 <= b2) : boundaryCount P a1 b1 <= boundaryCount P a2 b2 := by
  unfold boundaryCount
  have h := sum_filter_le_of_disjoint (List.range P.length)
    (fun t => decide (a2 <= phraseStart P t /\ phraseStart P t < b2))
    [fun t => decide (a1 <= phraseStart P t /\ phraseStart P t < b1)]
    (fun p hp x hpx => by
      cases hp with
      | head => simp only [decide_eq_true_eq] at hpx |-; omega
      | tail _ hn => cases hn)
    (fun i j hi hj hne => by simp at hi hj; omega)
  simpa using h

/-- Additivity of `boundaryCount` on adjacent intervals `[a, b)` and `[b, c)`. -/
theorem boundaryCount_add_adjacent {alpha : Type} (P : List (List alpha)) {a b c : Nat}
    (hab : a <= b) (hbc : b <= c) :
    boundaryCount P a b + boundaryCount P b c = boundaryCount P a c := by
  unfold boundaryCount
  have hgen : forall (xs : List Nat),
      (xs.filter (fun t => decide (a <= phraseStart P t /\ phraseStart P t < b))).length +
      (xs.filter (fun t => decide (b <= phraseStart P t /\ phraseStart P t < c))).length =
      (xs.filter (fun t => decide (a <= phraseStart P t /\ phraseStart P t < c))).length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases h1 : a <= phraseStart P x /\ phraseStart P x < b
      . have h2 : Not (b <= phraseStart P x /\ phraseStart P x < c) := by omega
        have h3 : a <= phraseStart P x /\ phraseStart P x < c := by omega
        have hd1 : decide (a <= phraseStart P x /\ phraseStart P x < b) = true := decide_eq_true h1
        have hd2 : decide (b <= phraseStart P x /\ phraseStart P x < c) = false := decide_eq_false h2
        have hd3 : decide (a <= phraseStart P x /\ phraseStart P x < c) = true := decide_eq_true h3
        rw [hd1, hd2, hd3]; simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]; omega
      . by_cases h2 : b <= phraseStart P x /\ phraseStart P x < c
        . have h3 : a <= phraseStart P x /\ phraseStart P x < c := by omega
          have hd1 : decide (a <= phraseStart P x /\ phraseStart P x < b) = false := decide_eq_false h1
          have hd2 : decide (b <= phraseStart P x /\ phraseStart P x < c) = true := decide_eq_true h2
          have hd3 : decide (a <= phraseStart P x /\ phraseStart P x < c) = true := decide_eq_true h3
          rw [hd1, hd2, hd3]; simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]; omega
        . have h3 : Not (a <= phraseStart P x /\ phraseStart P x < c) := by omega
          have hd1 : decide (a <= phraseStart P x /\ phraseStart P x < b) = false := decide_eq_false h1
          have hd2 : decide (b <= phraseStart P x /\ phraseStart P x < c) = false := decide_eq_false h2
          have hd3 : decide (a <= phraseStart P x /\ phraseStart P x < c) = false := decide_eq_false h3
          rw [hd1, hd2, hd3]; simp only [Bool.false_eq_true, ite_false]; omega
  exact hgen (List.range P.length)

/-- Superadditivity of `boundaryCount` across any finite list of pairwise non-overlapping
intervals contained in `[L, R)`. -/
theorem boundaryCount_disjoint_list_le {alpha : Type} (P : List (List alpha)) (L R : Nat)
    (Is : List (Prod Nat Nat))
    (hsub : forall I, Membership.mem Is I -> L <= I.1 /\ I.2 <= R)
    (hdisj : forall i j (hi : i < Is.length) (hj : j < Is.length),
      Not (i = j) -> (Is[i]'hi).2 <= (Is[j]'hj).1 \/ (Is[j]'hj).2 <= (Is[i]'hi).1) :
    (Is.map (fun I => boundaryCount P I.1 I.2)).sum <= boundaryCount P L R := by
  let Ps := Is.map (fun I => fun t => decide (I.1 <= phraseStart P t /\ phraseStart P t < I.2))
  have hsum_eq : (Ps.map (fun p => ((List.range P.length).filter p).length)).sum =
      (Is.map (fun I => boundaryCount P I.1 I.2)).sum := by
    simp only [Ps, boundaryCount, List.map_map]; rfl
  rw [<- hsum_eq]; unfold boundaryCount
  apply sum_filter_le_of_disjoint
  . intro p hp x hpx
    cases List.mem_map.mp hp with
    | intro I hI =>
      have hIR := hsub I hI.1; rw [<- hI.2] at hpx
      simp only [decide_eq_true_eq] at hpx |-; omega
  . intro i j hi hj hne x hix
    have hi' : i < Is.length := by simpa [Ps] using hi
    have hj' : j < Is.length := by simpa [Ps] using hj
    have hd := hdisj i j hi' hj' hne
    simp only [Ps, List.getElem_map, decide_eq_true_eq] at hix
    simp only [Ps, List.getElem_map, decide_eq_false_iff_not]; omega

/-- Locate the unique phrase `t` of `P` containing position `a < s.length`. -/
theorem exists_phrase_containing {alpha : Type} {s : List alpha} {P : List (List alpha)}
    (hflat : P.flatten = s) {a : Nat} (ha : a < s.length) :
    exists t, t < P.length /\ phraseStart P t <= a /\ a < phraseStart P (t + 1) := by
  have hgen : forall k, k <= P.length -> a < phraseStart P k ->
      exists t, t < P.length /\ phraseStart P t <= a /\ a < phraseStart P (t + 1) := by
    intro k; induction k with
    | zero => intro _ h; rw [phraseStart_zero] at h; omega
    | succ k ih =>
      intro hk hlt
      by_cases hprev : a < phraseStart P k
      . exact ih (by omega) hprev
      . exact Exists.intro k (And.intro (by omega) (And.intro (Nat.le_of_not_lt hprev) hlt))
  exact hgen P.length (Nat.le_refl _) (by rw [phraseStart_length, hflat]; exact ha)

/-- Key property of non-overlapping LZ77: if `s[a..b)` contains no phrase boundary,
then it occurs ending strictly before `a`. -/
theorem no_boundary_implies_strict_prev_occ {alpha : Type} {s : List alpha} {P : List (List alpha)}
    (hP : IsLZ77No s P) {a b : Nat} (hab : a < b) (hb : b <= s.length)
    (hno : Not (HasBoundaryIn P a b)) :
    exists q, q + (b - a) < a /\ OccursAt s (slice s a b) q := by
  cases exists_phrase_containing hP.1 (show a < s.length by omega) with
  | intro t ht_all =>
    have ht : t < P.length := ht_all.1
    have hta : phraseStart P t <= a := ht_all.2.1
    have hat1 : a < phraseStart P (t + 1) := ht_all.2.2
    have hstart_lt : phraseStart P t < a := by
      by_cases heq : phraseStart P t = a
      . exact False.elim (hno (Exists.intro t (And.intro ht (And.intro (by omega) (by omega)))))
      . omega
    have hb_le_end : b <= phraseStart P (t + 1) := by
      by_cases hle : b <= phraseStart P (t + 1)
      . exact hle
      . exfalso
        have ht1_lt : t + 1 < P.length := by
          by_cases hlt : t + 1 < P.length
          . exact hlt
          . have heq : t + 1 = P.length := by omega
            rw [heq, phraseStart_length, hP.1] at hle; omega
        exact hno (Exists.intro (t + 1) (And.intro ht1_lt (And.intro (by omega) (by omega))))
    have hps_succ := phraseStart_succ P ht
    have hpt_occ : OccursIn (P[t]'ht) (P.take t).flatten := by
      cases hP.2.2 t ht with | inl hf => omega | inr hr => exact hr.1
    cases hpt_occ with
    | intro q0 hq0 =>
      have hpref_eq : (P.take t).flatten = s.take (phraseStart P t) := by
        have hsp : (P.take t).flatten ++ (P.drop t).flatten = s := by
          rw [<- List.flatten_append, List.take_append_drop, hP.1]
        have h1 := congrArg (List.take (phraseStart P t)) hsp
        rwa [List.take_left' (show (P.take t).flatten.length = phraseStart P t from rfl)] at h1
      have hq0_le : q0 + (P[t]'ht).length <= phraseStart P t := hq0.1
      have hq0_in_s : OccursAt s (P[t]'ht) q0 := by
        refine And.intro (by omega) ?_
        have hq0_sl := hq0.2; rw [hpref_eq] at hq0_sl
        have hsl : slice (s.take (phraseStart P t)) q0 (q0 + (P[t]'ht).length) =
            slice s q0 (q0 + (P[t]'ht).length) := by
          unfold slice; rw [List.drop_take, List.take_take]; congr 1; omega
        rwa [<- hsl]
      have hpt_at_t : slice s (phraseStart P t) (phraseStart P (t + 1)) = P[t]'ht := by
        have hsp : s = (P.take t).flatten ++ (P[t]'ht) ++ (P.drop (t + 1)).flatten := by
          rw [<- hP.1]
          conv => lhs; rw [<- List.take_append_drop t P, <- List.getElem_cons_drop ht]
          rw [List.flatten_append, List.flatten_cons, List.append_assoc]
        rw [hps_succ, hsp]; exact slice_middle (P.take t).flatten (P[t]'ht) (P.drop (t + 1)).flatten
      have hpt_decomp : P[t]'ht =
          slice s (phraseStart P t) a ++ slice s a b ++ slice s b (phraseStart P (t + 1)) := by
        rw [slice_append s (by omega) (by omega), slice_append s (by omega) hb_le_end, hpt_at_t]
      rw [hpt_decomp] at hq0_in_s
      have hsub := occursAt_of_sub hq0_in_s
      have hdl : (slice s (phraseStart P t) a).length = a - phraseStart P t :=
        slice_length s (by omega)
      rw [hdl] at hsub
      exact Exists.intro (q0 + (a - phraseStart P t)) (And.intro (by omega) hsub)

/-! ## Section 6: Domains, Extended Domains, and Lemmas 6 and 8 -/

/-- Starting run index `j <= i` of the `d`-domain `dom_d(F_i) = F_j ... F_{i-1}` (Definition 5). -/
def domStart {alpha : Type} [DecidableEq alpha] (s : List alpha) (R : List (LyndonRun alpha))
    (i d : Nat) : Nat :=
  match (List.range (i + 1)).find? (fun j => decide (runStart R j = leftmostOcc s (runBlock R i d))) with
  | some j => j
  | none => i

/-- Size `i - j` of `dom_d(F_i)`. -/
def domSize {alpha : Type} [DecidableEq alpha] (s : List alpha) (R : List (LyndonRun alpha))
    (i d : Nat) : Nat :=
  i - domStart s R i d

/-- Character interval `[runStart R j, runStart R i)` of `dom_d(F_i)`. -/
def domInterval {alpha : Type} [DecidableEq alpha] (s : List alpha) (R : List (LyndonRun alpha))
    (i d : Nat) : Prod Nat Nat :=
  (runStart R (domStart s R i d), runStart R i)

/-- Character interval `[runStart R j, runStart R (i + d))` of `extdom_d(F_i)`. -/
def extdomInterval {alpha : Type} [DecidableEq alpha] (s : List alpha) (R : List (LyndonRun alpha))
    (i d : Nat) : Prod Nat Nat :=
  (runStart R (domStart s R i d), runStart R (i + d))

/-- Character interval of the leftmost occurrence of `F_i ... F_{i+d-1}` associated with
`dom_d(F_i)` (Definition 7). -/
def domAssocInterval {alpha : Type} [DecidableEq alpha] (s : List alpha)
    (R : List (LyndonRun alpha)) (i d : Nat) : Prod Nat Nat :=
  (runStart R (domStart s R i d), runStart R (domStart s R i d) + (runBlock R i d).length)

/-- Fundamental specification of `domStart`. -/
theorem domStart_spec {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha] {s : List alpha}
    {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length) :
    domStart s R i d <= i /\
    runStart R (domStart s R i d) = leftmostOcc s (runBlock R i d) /\
    IsLeftmostOcc s (runBlock R i d) (runStart R (domStart s R i d)) := by
  have htriv := occursAt_runBlock_trivial hR.1 (i := i) (d := d)
  have hlm := isLeftmostOcc_leftmostOcc htriv
  have hle := leftmostOcc_le_of_occursAt htriv
  have hex : exists j, j <= i /\ runStart R j = leftmostOcc s (runBlock R i d) := by
    by_cases hlt : leftmostOcc s (runBlock R i d) < runStart R i
    . cases lemma4_prev_occ_part1 hR hd hid hlt hlm with
      | intro j hj_ex =>
        cases hj_ex with
        | intro _ hj => exact Exists.intro j (And.intro (by have := hj.1; omega) hj.2.1.symm)
    . exact Exists.intro i (And.intro (Nat.le_refl i) (by omega))
  unfold domStart
  cases hf : (List.range (i + 1)).find?
      (fun j => decide (runStart R j = leftmostOcc s (runBlock R i d))) with
  | none =>
    cases hex with
    | intro j hj =>
      have hnone := List.find?_eq_none.mp hf j (List.mem_range.mpr (by omega))
      simp [hj.2] at hnone
  | some j =>
    have hj_pred := List.find?_some hf; simp only [decide_eq_true_eq] at hj_pred
    have hj_le : j <= i := by have := List.mem_range.mp (List.mem_of_find?_eq_some hf); omega
    exact And.intro hj_le (And.intro hj_pred (by rw [hj_pred]; exact hlm))

/-- Uniqueness characterization of `domStart`. -/
theorem domStart_eq_of_isLeftmostOcc {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d j : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length) (hj : j <= i)
    (hlm : IsLeftmostOcc s (runBlock R i d) (runStart R j)) : domStart s R i d = j := by
  have hds := domStart_spec hR hd hid
  exact runStart_inj hR (by omega) (by omega) (isLeftmostOcc_unique hds.2.2 hlm)

/-- If `domStart s R i d <= k < i`, then `runBlock R i d` is a prefix of `f_k`. -/
theorem runBlock_prefix_of_domStart_le {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d k : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length)
    (hjk : domStart s R i d <= k) (hki : k < i) :
    IsPrefix (runBlock R i d) (R[k]'(by omega)).word := by
  have hds := domStart_spec hR hd hid
  let j := domStart s R i d
  have hj_lt : j < i := by omega
  by_cases heq : j = k
  . subst heq
    cases lemma4_prev_occ_part1 hR hd hid (runStart_strictMono hR hj_lt (by omega)) hds.2.2 with
    | intro j0 hj0_ex =>
      cases hj0_ex with
      | intro _ hj0 =>
        have hjj0 : j = j0 := runStart_inj hR (by omega) (by omega) hj0.2.1
        subst hjj0; exact hj0.2.2
  . exact lemma4_prev_occ_part2 hR d i j (by omega) hd hid hj_lt hds.2.2 k (by omega) (by omega) hki

/-- Lemma 6 Part 1 of Karkkainen et al. (STACS 2017): for `d <= d'`, `dom_{d'}(F_i)` is a
suffix of `dom_d(F_i)`. -/
theorem lemma6_domain_suffix {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d d' : Nat}
    (hd : 1 <= d) (hdd' : d <= d') (hid' : i + d' <= R.length) :
    domStart s R i d <= domStart s R i d' := by
  have h1 := domStart_spec hR hd (show i + d <= R.length by omega)
  have h2 := domStart_spec hR (show 1 <= d' by omega) hid'
  have hpre : IsPrefix (runBlock R i d) (runBlock R i d') := by
    rw [show d' = d + (d' - d) by omega, runBlock_add]
    exact Exists.intro (runBlock R (i + d) (d' - d)) rfl
  have hle_pos : runStart R (domStart s R i d) <= runStart R (domStart s R i d') := by
    rw [h1.2.1]; exact leftmostOcc_le_of_occursAt (occursAt_of_prefix h2.2.2.1 hpre)
  by_cases hle : domStart s R i d <= domStart s R i d'
  . exact hle
  . have := runStart_strictMono hR (Nat.lt_of_not_ge hle) (by omega); omega

/-- Lemma 6 Part 2 of Karkkainen et al. (STACS 2017): if `domStart s R i d <= k < i`, then
`dom_{d'}(F_k)` is a substring of `dom_d(F_i)`. -/
theorem lemma6_domain_sub {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d k d' : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length)
    (hjk : domStart s R i d <= k) (hki : k < i)
    (hd' : 1 <= d') (hkd' : k + d' <= R.length) :
    domStart s R i d <= domStart s R k d' := by
  by_cases hle : domStart s R i d <= domStart s R k d'
  . exact hle
  . exfalso
    let j := domStart s R i d
    let j' := domStart s R k d'
    have hj'j : j' < j := Nat.lt_of_not_ge hle
    have hblk_pre_fk := runBlock_prefix_of_domStart_le hR hd hid hjk hki
    have hfk_pre_Fk := isPrefix_repeatWord (R[k]'(by omega)).word
      (hR.2.1 (R[k]'(by omega)) (List.getElem_mem (by omega))).2
    have hFk_pre_blkk : IsPrefix (R[k]'(by omega)).expand (runBlock R k d') := by
      rw [show d' = 1 + (d' - 1) by omega, runBlock_add, runBlock_one R (by omega)]
      exact Exists.intro (runBlock R (k + 1) (d' - 1)) rfl
    have hblkk_pre_fj' := runBlock_prefix_of_domStart_le hR hd' hkd' (Nat.le_refl j') (by omega)
    have hblk_pre_fj' :=
      isPrefix_trans hblk_pre_fk (isPrefix_trans hfk_pre_Fk (isPrefix_trans hFk_pre_blkk hblkk_pre_fj'))
    have hfj'_occ : OccursAt s (R[j']'(by omega)).word (runStart R j') := by
      simpa using occursAt_run_copy hR.1 (show j' < R.length by omega)
        (show 0 < (R[j']'(by omega)).exp by
          have := (hR.2.1 (R[j']'(by omega)) (List.getElem_mem (by omega))).2; omega)
    exact (domStart_spec hR hd hid).2.2.2 (runStart R j')
      (runStart_strictMono hR hj'j (by omega)) (occursAt_of_prefix hfj'_occ hblk_pre_fj')

/-- When `dom_d(F_i)` is non-empty (`domStart s R i d < i`), its associated substring lies
inside `F_j` (`[runStart R j, runStart R (j + 1))`). -/
theorem domAssocInterval_in_first_run {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length) (hne : domStart s R i d < i) :
    (domAssocInterval s R i d).2 <= runStart R (domStart s R i d + 1) := by
  let j := domStart s R i d
  have hj : j < R.length := by omega
  have hpre := runBlock_prefix_of_domStart_le hR hd hid (Nat.le_refl j) hne
  have hlen1 := isPrefix_length_le hpre
  have hlen2 := isPrefix_length_le (isPrefix_repeatWord (R[j]'hj).word (hR.2.1 (R[j]'hj) (List.getElem_mem hj)).2)
  have hsucc := runStart_succ R hj
  dsimp only [domAssocInterval]
  change runStart R j + (runBlock R i d).length <= runStart R (j + 1)
  unfold LyndonRun.expand at hsucc; omega

/-- The domain-associated interval lies inside `extdom_d(F_i)`. -/
theorem domAssocInterval_sub_extdom {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} (hR : IsLyndonRuns s R) {i d : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length) :
    (extdomInterval s R i d).1 <= (domAssocInterval s R i d).1 /\
    (domAssocInterval s R i d).2 <= (extdomInterval s R i d).2 := by
  have hds := domStart_spec hR hd hid
  refine And.intro (Nat.le_refl _) ?_
  dsimp only [domAssocInterval, extdomInterval]
  by_cases heq : domStart s R i d = i
  . rw [heq, runStart_add_runBlock R (i := i) (d := d)]; exact Nat.le_refl _
  . have hlt : domStart s R i d < i := by omega
    have hin := domAssocInterval_in_first_run hR hd hid hlt
    have hmono := runStart_mono hR (show domStart s R i d + 1 <= i + d by omega) hid
    dsimp only [domAssocInterval] at hin; omega

/-- Lemma 8 of Karkkainen et al. (STACS 2017): every substring associated with a domain
contains at least one non-overlapping LZ77 phrase boundary. -/
theorem lemma8_domain_assoc_boundary {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
    {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)}
    (hR : IsLyndonRuns s R) (hP : IsLZ77No s P) {i d : Nat}
    (hd : 1 <= d) (hid : i + d <= R.length) :
    1 <= boundaryCount P (domAssocInterval s R i d).1 (domAssocInterval s R i d).2 := by
  apply boundaryCount_pos_of_hasBoundary
  have hlm := (domStart_spec hR hd hid).2.2
  have hpos := runBlock_length_pos hR hd hid
  by_cases hhas : HasBoundaryIn P (domAssocInterval s R i d).1 (domAssocInterval s R i d).2
  . exact hhas
  . exfalso
    cases no_boundary_implies_strict_prev_occ hP
        (show (domAssocInterval s R i d).1 < (domAssocInterval s R i d).2 by
          dsimp only [domAssocInterval]; omega) hlm.1.1 hhas with
    | intro q hq =>
      have hqlt := hq.1; have hqocc := hq.2
      dsimp only [domAssocInterval] at hqlt hqocc
      rw [hlm.1.2] at hqocc
      exact hlm.2 q (by omega) hqocc

end PNP.KarkkainenKN17LyndonLZFoundationsCore
