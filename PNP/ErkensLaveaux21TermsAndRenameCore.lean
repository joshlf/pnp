/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.OlkhovskyO21LinConjGrammarCore

/-!
# Erkens and Laveaux (2021) Module 1: Terms, Positions, Prefixes, and Pattern Renaming

Lean-core-only foundation (zero external library dependencies) for Rick Erkens and Maurice Laveaux,
*"Adaptive Non-linear Pattern Matching Automata"* (*Logical Methods in Computer Science*,
Vol. 17, Issue 4, 21:1-21:31, Dec. 2021, `doi:10.46298/lmcs-17(4:21)2021`, `arXiv:2011.13752`),
anchored on `PNP.Huet80AbstractRewritingCore`, `PNP.SaitoHirokawa24TermsAndSemLabCore`, and
`PNP.OlkhovskyO21LinConjGrammarCore`.

## Main Components

1. **Positions, Prefix Orders, and Canonical Unordered Pairs (`Section 1`):**
   - `Pos` (`List Nat`), `Pos.prefix`, `Pos.strictPrefix`, `Pos.parallel`, computable
     lexicographic comparison `posCmp`, and canonical unordered pairs `PosPair` (`p != q`).
2. **Subterms, Replacement, Fringe, Matching, and Modulo-Variables Equality (`Section 2`):**
   - `1`-indexed `termSubterm?`, `termReplace`, `termPositions`, `termFringe`, `termHeadFun?`,
     `TermEqModVar`, polymorphic matching `TermMatches` (`Def. 2.1`), and Proposition 3.1
     (`prop3_1_altmatching`) for well-arity linear patterns.
3. **Position-Annotated Terms and Prefix Terms with Forbidden-Head `BOT` (`Section 3`):**
   - `IsPosAnnotated`, `PrefTerm` with explicit `bot pos forbidden` nodes (rejecting only
     heads in `forbidden`, avoiding unsound constant-`BOT` merges), `PrefSat`, and
     `prefUnifiesB` soundness/completeness.
4. **Consistency Classes, Partitions, and `renameTerm` (`Section 4`, Def. 4.1-4.2, Lem. 4.3-4.4):**
   - `ConClass`, `ConPartition`, `ConsistentPartition`, `rename1`, `renamePartition`,
     `renameTerm`, Lemma 4.3 (`lem4_3_rename`), and Lemma 4.4 (`lem4_4_consistency_check`).
-/

set_option autoImplicit false

namespace PNP.ErkensLaveaux21

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Positions, Prefix Orders, and Canonical Unordered Pairs -/

/-- A tree position is a finite path of `1`-based child indices (`[]` is root). -/
abbrev Pos : Type := List Nat

/-- The root position `epsilon`. -/
def Pos.root : Pos := []

/-- Prefix order on positions (`p <= q` in the tree hierarchy): `p` is an ancestor of `q`. -/
def Pos.prefix (p q : Pos) : Prop := Exists fun r : Pos => p ++ r = q

/-- Strict prefix order on positions (`p < q` in the tree hierarchy). -/
def Pos.strictPrefix (p q : Pos) : Prop := Pos.prefix p q /\ Not (p = q)

/-- Parallel (incomparable) positions: neither is a prefix of the other. -/
def Pos.parallel (p q : Pos) : Prop := Not (Pos.prefix p q) /\ Not (Pos.prefix q p)

/-- Decidable Boolean prefix check on positions. -/
def Pos.isPrefix : Pos -> Pos -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | i :: p, j :: q => (i == j) && Pos.isPrefix p q

/-- `Pos.isPrefix p q = true` holds if and only if `Pos.prefix p q`. -/
theorem Pos.isPrefix_iff_prefix (p q : Pos) :
    Pos.isPrefix p q = true <-> Pos.prefix p q := by
  induction p generalizing q with
  | nil =>
    simp only [Pos.isPrefix, Pos.prefix, List.nil_append]
    exact Iff.intro (fun _ => Exists.intro q rfl) (fun _ => trivial)
  | cons i p ih =>
    cases q with
    | nil =>
      simp only [Pos.isPrefix, Pos.prefix]
      constructor
      . intro h; cases h
      . intro h; cases h with | intro r hr => cases hr
    | cons j q =>
      simp only [Pos.isPrefix, Bool.and_eq_true, beq_iff_eq, ih q, Pos.prefix]
      constructor
      . intro h
        cases h with | intro hij hr =>
          cases hr with | intro r hpr =>
            subst hij
            exact Exists.intro r (by simp [hpr])
      . intro h
        cases h with | intro r hr =>
          have h1 : i = j := (List.cons.inj hr).1
          have h2 : p ++ r = q := (List.cons.inj hr).2
          exact And.intro h1 (Exists.intro r h2)

/-- Decidability of `Pos.prefix`. -/
instance (p q : Pos) : Decidable (Pos.prefix p q) :=
  if h : Pos.isPrefix p q = true then
    isTrue ((Pos.isPrefix_iff_prefix p q).mp h)
  else
    isFalse (fun hp => h ((Pos.isPrefix_iff_prefix p q).mpr hp))

/-- Reflexivity of `Pos.prefix`. -/
theorem Pos.prefix_refl (p : Pos) : Pos.prefix p p :=
  Exists.intro [] (List.append_nil p)

/-- Transitivity of `Pos.prefix`. -/
theorem Pos.prefix_trans {p q r : Pos} (hpq : Pos.prefix p q) (hqr : Pos.prefix q r) :
    Pos.prefix p r := by
  cases hpq with | intro s hs =>
    cases hqr with | intro t ht =>
      refine Exists.intro (s ++ t) ?_
      rw [<- List.append_assoc, hs, ht]

/-- Antisymmetry of `Pos.prefix`. -/
theorem Pos.prefix_antisymm {p q : Pos} (hpq : Pos.prefix p q) (hqp : Pos.prefix q p) :
    p = q := by
  cases hpq with | intro r hr =>
    cases hqp with | intro s hs =>
      have hlen : p.length + r.length = q.length := by rw [<- List.length_append, hr]
      have hlen2 : q.length + s.length = p.length := by rw [<- List.length_append, hs]
      have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hr0, List.append_nil] at hr
      exact hr

/-- Prefix comparability when an extension of `p` prefixes an extension of `q`. -/
theorem Pos.prefix_or_of_append_prefix {p q r s : Pos}
    (h : Pos.prefix (p ++ r) (q ++ s)) : Pos.prefix p q \/ Pos.prefix q p := by
  induction p generalizing q with
  | nil => exact Or.inl (Exists.intro q rfl)
  | cons i p ih =>
    cases q with
    | nil => exact Or.inr (Exists.intro (i :: p) rfl)
    | cons j q =>
      cases h with | intro t ht =>
        simp only [List.cons_append] at ht
        have hij : i = j := (List.cons.inj ht).1
        subst hij
        have hsub : Pos.prefix (p ++ r) (q ++ s) := Exists.intro t (List.cons.inj ht).2
        cases ih hsub with
        | inl hpq =>
          cases hpq with | intro u hu => exact Or.inl (Exists.intro u (by simp [hu]))
        | inr hqp =>
          cases hqp with | intro u hu => exact Or.inr (Exists.intro u (by simp [hu]))

/-- Symmetry of `Pos.parallel`. -/
theorem Pos.parallel_symm {p q : Pos} (h : Pos.parallel p q) : Pos.parallel q p :=
  And.intro h.2 h.1

/-- Extending parallel positions preserves parallelism. -/
theorem Pos.parallel_append {p q r s : Pos} (h : Pos.parallel p q) :
    Pos.parallel (p ++ r) (q ++ s) := by
  constructor
  . intro hp
    cases Pos.prefix_or_of_append_prefix hp with
    | inl hpq => exact h.1 hpq
    | inr hqp => exact h.2 hqp
  . intro hq
    cases Pos.prefix_or_of_append_prefix hq with
    | inl hqp => exact h.2 hqp
    | inr hpq => exact h.1 hpq

/-- Distinct child indices produce parallel single-step positions. -/
theorem Pos.parallel_cons_of_ne {i j : Nat} (hne : Not (i = j)) (p q : Pos) :
    Pos.parallel (i :: p) (j :: q) := by
  constructor
  . intro h; cases h with | intro r hr => exact hne (List.cons.inj hr).1
  . intro h; cases h with | intro r hr => exact hne (List.cons.inj hr).1.symm

/-- Decidable lexicographic three-way comparison on positions. -/
def posCmp : Pos -> Pos -> Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | i :: p, j :: q =>
    if i < j then .lt
    else if j < i then .gt
    else posCmp p q

/-- `posCmp p q = .eq` holds if and only if `p = q`. -/
theorem posCmp_eq_iff (p q : Pos) : posCmp p q = .eq <-> p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [posCmp]
    | cons _ _ => simp [posCmp]
  | cons i p ih =>
    cases q with
    | nil => simp [posCmp]
    | cons j q =>
      simp only [posCmp]
      by_cases hij : i < j
      . simp only [hij, ite_true]
        constructor
        . intro h; cases h
        . intro heq; cases heq; omega
      . by_cases hji : j < i
        . simp only [hij, hji, ite_false, ite_true]
          constructor
          . intro h; cases h
          . intro heq; cases heq; omega
        . have heq : i = j := by omega
          subst heq
          simp only [Nat.lt_irrefl, ite_false, ih q, List.cons.injEq, true_and]

/-- `posCmp` flips `.lt` and `.gt` when swapping arguments. -/
theorem posCmp_swap_lt (p q : Pos) : posCmp p q = .gt -> posCmp q p = .lt := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [posCmp]
    | cons _ _ => simp [posCmp]
  | cons i p ih =>
    cases q with
    | nil => simp [posCmp]
    | cons j q =>
      simp only [posCmp]
      by_cases hij : i < j
      . simp [hij]
      . by_cases hji : j < i
        . simp [hij, hji]
        . have heq : i = j := by omega
          subst heq
          simp only [Nat.lt_irrefl, ite_false]
          exact ih q

/-- `posCmp p q = .lt` implies `Not (posCmp q p = .lt)`. -/
theorem posCmp_lt_asymm (p q : Pos) (h1 : posCmp p q = .lt) : Not (posCmp q p = .lt) := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => cases h1
    | cons _ _ => simp [posCmp]
  | cons i p ih =>
    cases q with
    | nil => cases h1
    | cons j q =>
      simp only [posCmp] at h1 |-
      by_cases hij : i < j
      . have hnot : Not (j < i) := by omega
        simp [hij, hnot]
      . by_cases hji : j < i
        . simp [hij, hji] at h1
        . have heq : i = j := by omega
          subst heq
          simp only [Nat.lt_irrefl, ite_false] at h1 |-
          exact ih q h1

/-- Canonical unordered pair of distinct positions `{p, q}` normalized by `posCmp fst snd = .lt`. -/
structure PosPair : Type where
  -- Lexicographically smaller position of the pair.
  fst : Pos
  -- Lexicographically larger position of the pair.
  snd : Pos
  -- Strict ordering proof guaranteeing `Not (fst = snd)` and canonical orientation.
  isLt : posCmp fst snd = .lt

/-- Extensionality for `PosPair` from equality of `fst` and `snd`. -/
theorem PosPair.ext {a b : PosPair} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

/-- Decidable equality on `PosPair`. -/
instance : DecidableEq PosPair := fun a b =>
  if h1 : a.fst = b.fst then
    if h2 : a.snd = b.snd then
      isTrue (PosPair.ext h1 h2)
    else
      isFalse (fun heq => h2 (congrArg PosPair.snd heq))
  else
    isFalse (fun heq => h1 (congrArg PosPair.fst heq))

/-- Canonical unordered pair constructor returning `none` when `p = q`. -/
def mkPosPair? (p q : Pos) : Option PosPair :=
  if h1 : posCmp p q = .lt then some { fst := p, snd := q, isLt := h1 }
  else if h2 : posCmp p q = .gt then some { fst := q, snd := p, isLt := posCmp_swap_lt p q h2 }
  else none

/-- Endpoints of any `PosPair` are distinct. -/
theorem PosPair.fst_ne_snd (pr : PosPair) : Not (pr.fst = pr.snd) := by
  intro heq
  have h1 := pr.isLt
  have h2 : posCmp pr.fst pr.snd = .eq := (posCmp_eq_iff pr.fst pr.snd).mpr heq
  rw [h2] at h1
  cases h1

/-- Endpoints of `mkPosPair? p q = some pr` match `{p, q}` as an unordered set. -/
theorem mkPosPair?_mem_iff {p q : Pos} {pr : PosPair} (h : mkPosPair? p q = some pr) :
    (pr.fst = p /\ pr.snd = q) \/ (pr.fst = q /\ pr.snd = p) := by
  unfold mkPosPair? at h
  by_cases h1 : posCmp p q = .lt
  . simp only [h1, dite_true] at h
    cases h; exact Or.inl (And.intro rfl rfl)
  . by_cases h2 : posCmp p q = .gt
    . simp only [h2, dite_true] at h
      cases h; exact Or.inr (And.intro rfl rfl)
    . simp only [h1, h2, dite_false] at h
      cases h

/-- `mkPosPair? p q` equals `some pr` if and only if `{pr.fst, pr.snd} = {p, q}`. -/
theorem mkPosPair?_eq_some_iff {p q : Pos} {pr : PosPair} :
    mkPosPair? p q = some pr <->
      ((pr.fst = p /\ pr.snd = q) \/ (pr.fst = q /\ pr.snd = p)) := by
  constructor
  . exact mkPosPair?_mem_iff
  . intro hmem
    unfold mkPosPair?
    cases hmem with
    | inl h =>
      cases h with | intro hp hq =>
        have hlt : posCmp p q = .lt := by rw [<- hp, <- hq]; exact pr.isLt
        simp only [hlt, dite_true]
        exact congrArg some (PosPair.ext hp.symm hq.symm)
    | inr h =>
      cases h with | intro hq hp =>
        have hlt : posCmp q p = .lt := by rw [<- hq, <- hp]; exact pr.isLt
        have hnot_lt : Not (posCmp p q = .lt) := posCmp_lt_asymm q p hlt
        have hgt : posCmp p q = .gt := by
          cases hc : posCmp p q with
          | lt => exact False.elim (hnot_lt hc)
          | gt => rfl
          | eq =>
            have heq := (posCmp_eq_iff p q).mp hc
            subst heq; exact False.elim (hnot_lt hlt)
        simp only [hgt, dite_true]
        exact congrArg some (PosPair.ext hq.symm hp.symm)

/-- If `Not (p = q)`, then `mkPosPair? p q` produces a valid `PosPair`. -/
theorem mkPosPair?_of_ne {p q : Pos} (hne : Not (p = q)) :
    Exists fun pr : PosPair => mkPosPair? p q = some pr := by
  unfold mkPosPair?
  by_cases h1 : posCmp p q = .lt
  . simp only [h1, dite_true]; exact Exists.intro _ rfl
  . by_cases h2 : posCmp p q = .gt
    . simp only [h2, dite_true]; exact Exists.intro _ rfl
    . exfalso; apply hne
      apply (posCmp_eq_iff p q).mp
      cases hc : posCmp p q with
      | lt => exact False.elim (h1 hc)
      | gt => exact False.elim (h2 hc)
      | eq => rfl

/-- `mkPosPair?` is symmetric in its two position arguments. -/
theorem mkPosPair?_symm (p q : Pos) : mkPosPair? p q = mkPosPair? q p := by
  by_cases hpq : p = q
  . subst hpq; rfl
  . cases h1 : mkPosPair? p q with
    | none =>
      cases mkPosPair?_of_ne hpq with | intro pr hpr =>
        rw [h1] at hpr; cases hpr
    | some pr =>
      have hmem := mkPosPair?_mem_iff h1
      have hmem_sw : (pr.fst = q /\ pr.snd = p) \/ (pr.fst = p /\ pr.snd = q) := by
        cases hmem with | inl h => exact Or.inr h | inr h => exact Or.inl h
      exact ((mkPosPair?_eq_some_iff (p := q) (q := p) (pr := pr)).mpr hmem_sw).symm

/-! ## Section 2: `1`-Indexed Subterms, Replacement, Fringe, and Matching -/

/-- `1`-indexed child access in a list (`0` returns `none`). -/
def getChild1? {alpha : Type} (xs : List alpha) : Nat -> Option alpha
  | 0 => none
  | i + 1 => xs[i]?

/-- `1`-indexed child replacement in a list (`0` is a no-op). -/
def setChild1 {alpha : Type} (xs : List alpha) : Nat -> alpha -> List alpha
  | 0, _ => xs
  | i + 1, v => xs.set i v

/-- `getChild1? xs i = some x` implies `x` belongs to `xs`. -/
theorem mem_of_getChild1?_eq_some {alpha : Type} {xs : List alpha} {i : Nat} {x : alpha}
    (h : getChild1? xs i = some x) : Membership.mem xs x := by
  cases i with
  | zero => cases h
  | succ k => exact List.mem_of_getElem? h

/-- `getChild1? xs i = some x` implies `1 <= i` and `i <= xs.length`. -/
theorem bounds_of_getChild1?_eq_some {alpha : Type} {xs : List alpha} {i : Nat} {x : alpha}
    (h : getChild1? xs i = some x) : 1 <= i /\ i <= xs.length := by
  cases i with
  | zero => cases h
  | succ k =>
    have hlt : k < xs.length := Nat.lt_of_not_ge (fun hge => by
      simp only [getChild1?] at h
      rw [List.getElem?_eq_none hge] at h
      cases h)
    omega

/-- `1 <= i` and `i <= xs.length` imply `getChild1? xs i` is `some`. -/
theorem getChild1?_of_bounds {alpha : Type} {xs : List alpha} {i : Nat}
    (h1 : 1 <= i) (h2 : i <= xs.length) : Exists fun x => getChild1? xs i = some x := by
  cases i with
  | zero => omega
  | succ k =>
    have hlt : k < xs.length := by omega
    exact Exists.intro xs[k] (List.getElem?_eq_getElem hlt)

/-- Length is preserved by `setChild1`. -/
theorem length_setChild1 {alpha : Type} (xs : List alpha) (i : Nat) (v : alpha) :
    (setChild1 xs i v).length = xs.length := by
  cases i with
  | zero => rfl
  | succ k => exact List.length_set ..

/-- Reading back the modified child from `setChild1` when `getChild1?` was `some`. -/
theorem getChild1?_setChild1_self {alpha : Type} {xs : List alpha} {i : Nat} {a v : alpha}
    (h : getChild1? xs i = some a) : getChild1? (setChild1 xs i v) i = some v := by
  cases i with
  | zero => cases h
  | succ k =>
    have hlt : k < xs.length := Nat.lt_of_not_ge (fun hge => by
      simp only [getChild1?] at h
      rw [List.getElem?_eq_none hge] at h
      cases h)
    simp only [getChild1?, setChild1, List.getElem?_set_self hlt]

/-- Reading another index after `setChild1` preserves the original element. -/
theorem getChild1?_setChild1_ne {alpha : Type} (xs : List alpha) {i j : Nat}
    (hne : Not (i = j)) (v : alpha) :
    getChild1? (setChild1 xs i v) j = getChild1? xs j := by
  cases i with
  | zero => rfl
  | succ k =>
    cases j with
    | zero => rfl
    | succ m =>
      have hkm : Not (k = m) := fun he => hne (congrArg Nat.succ he)
      simp only [getChild1?, setChild1, List.getElem?_set_ne hkm]

/-- `getChild1?` commutes with `List.map`. -/
theorem getChild1?_map {alpha beta : Type} (f : alpha -> beta) (xs : List alpha) (i : Nat) :
    getChild1? (xs.map f) i = (getChild1? xs i).map f := by
  cases i with
  | zero => rfl
  | succ k => simp [getChild1?, List.getElem?_map]

/-- Replacing one element in a `ListRel` preserves `ListRel`. -/
theorem ListRel.setChild1 {alpha beta : Type} {R : alpha -> beta -> Prop}
    {xs : List alpha} {ys : List beta} (hrel : ListRel R xs ys)
    {i : Nat} {a : alpha} {a' : alpha} {b : beta}
    (ha : getChild1? xs i = some a) (hb : getChild1? ys i = some b) (hr : R a' b) :
    ListRel R (setChild1 xs i a') ys := by
  induction hrel generalizing i with
  | nil => cases i with | zero => cases ha | succ _ => cases ha
  | cons hr0 hrest ih =>
    cases i with
    | zero => cases ha
    | succ k =>
      cases k with
      | zero =>
        cases hb; exact ListRel.cons hr hrest
      | succ m =>
        exact ListRel.cons hr0 (ih (i := m + 1) ha hb)

/-- Extracting the `i`-th element proof from a `ListRel`. -/
theorem ListRel.getChild1? {alpha beta : Type} {R : alpha -> beta -> Prop}
    {xs : List alpha} {ys : List beta} (hrel : ListRel R xs ys)
    {i : Nat} {a : alpha} {b : beta}
    (ha : getChild1? xs i = some a) (hb : getChild1? ys i = some b) : R a b := by
  induction hrel generalizing i with
  | nil => cases i with | zero => cases ha | succ _ => cases ha
  | cons hr0 hrest ih =>
    cases i with
    | zero => cases ha
    | succ k =>
      cases k with
      | zero =>
        cases ha; cases hb; exact hr0
      | succ m =>
        exact ih (i := m + 1) ha hb

/-- Subterm of `t` at `1`-indexed position `p` (`t[p]`). -/
def termSubterm? {F V : Type} (t : Term F V) (p : Pos) : Option (Term F V) :=
  match p with
  | [] => some t
  | i :: p' =>
    match t with
    | .var _ => none
    | .app _ ts =>
      match getChild1? ts i with
      | none => none
      | some c => termSubterm? c p'

/-- Replacing the subterm at position `p` in `t` with `u` (`t[p/u]`). -/
def termReplace {F V : Type} (t : Term F V) (p : Pos) (u : Term F V) : Term F V :=
  match p with
  | [] => u
  | i :: p' =>
    match t with
    | .var x => .var x
    | .app f ts =>
      match getChild1? ts i with
      | none => .app f ts
      | some c => .app f (setChild1 ts i (termReplace c p' u))

/-- Subterm lookup at concatenated positions `p ++ q`. -/
theorem termSubterm?_append {F V : Type} (t : Term F V) (p q : Pos) :
    termSubterm? t (p ++ q) =
      match termSubterm? t p with
      | none => none
      | some s => termSubterm? s q := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | var _ => rfl
    | app f ts =>
      simp only [List.cons_append, termSubterm?]
      cases hc : getChild1? ts i with
      | none => rfl
      | some c => exact ih c

/-- Replacing at position `p` preserves `WellArity` when `t` and `u` are well-arity. -/
theorem termReplace_wellArity {F V : Type} {ar : F -> Nat} {t u : Term F V} {p : Pos}
    (ht : t.WellArity ar) (hu : u.WellArity ar) : (termReplace t p u).WellArity ar := by
  induction p generalizing t with
  | nil => exact hu
  | cons i p ih =>
    cases t with
    | var _ => exact ht
    | app f ts =>
      cases ht with
      | app hlen hts =>
        simp only [termReplace]
        cases hc : getChild1? ts i with
        | none => exact Term.WellArity.app hlen hts
        | some c =>
          refine Term.WellArity.app (by rw [length_setChild1, hlen]) (fun v hv => ?_)
          have hmem : Membership.mem ts c := mem_of_getChild1?_eq_some hc
          have hcw : c.WellArity ar := hts c hmem
          have ihc := ih hcw
          cases i with
          | zero => cases hc
          | succ k =>
            simp only [setChild1] at hv
            rcases List.mem_or_eq_of_mem_set hv with hvt | rfl
            . exact hts v hvt
            . exact ihc

/-- Subterm of a well-arity term is well-arity. -/
theorem termSubterm?_wellArity {F V : Type} {ar : F -> Nat} {t s : Term F V} {p : Pos}
    (ht : t.WellArity ar) (hs : termSubterm? t p = some s) : s.WellArity ar := by
  induction p generalizing t with
  | nil => cases hs; exact ht
  | cons i p ih =>
    cases t with
    | var _ => cases hs
    | app f ts =>
      cases ht with
      | app _ hts =>
        simp only [termSubterm?] at hs
        cases hc : getChild1? ts i with
        | none => rw [hc] at hs; cases hs
        | some c =>
          rw [hc] at hs
          exact ih (hts c (mem_of_getChild1?_eq_some hc)) hs

/-- Reading back position `p` after replacing at defined position `p` yields `u`. -/
theorem termSubterm?_replace_self {F V : Type} {t s : Term F V} {p : Pos} (u : Term F V)
    (hs : termSubterm? t p = some s) : termSubterm? (termReplace t p u) p = some u := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    cases t with
    | var _ => cases hs
    | app f ts =>
      simp only [termSubterm?] at hs
      cases hc : getChild1? ts i with
      | none => rw [hc] at hs; cases hs
      | some c =>
        rw [hc] at hs
        simp only [termReplace, hc, termSubterm?, getChild1?_setChild1_self hc]
        exact ih hs

/-- Replacing at `p` leaves any parallel position `q` untouched. -/
theorem termSubterm?_replace_parallel {F V : Type} (t u : Term F V) {p q : Pos}
    (hpar : Pos.parallel p q) : termSubterm? (termReplace t p u) q = termSubterm? t q := by
  induction p generalizing t q with
  | nil => exact False.elim (hpar.1 (Exists.intro q rfl))
  | cons i p ih =>
    cases q with
    | nil => exact False.elim (hpar.2 (Exists.intro (i :: p) rfl))
    | cons j q' =>
      cases t with
      | var _ => rfl
      | app f ts =>
        simp only [termReplace]
        cases hc : getChild1? ts i with
        | none => rfl
        | some c =>
          simp only [termSubterm?]
          by_cases hij : i = j
          . subst hij
            rw [getChild1?_setChild1_self hc, hc]
            have hpar' : Pos.parallel p q' := by
              constructor
              . intro hr; cases hr with | intro r hr =>
                  exact hpar.1 (Exists.intro r (congrArg (fun x => i :: x) hr))
              . intro hr; cases hr with | intro r hr =>
                  exact hpar.2 (Exists.intro r (congrArg (fun x => i :: x) hr))
            exact ih c hpar'
          . rw [getChild1?_setChild1_ne ts hij]

/-- Strict descendant inequality: a term `t[p]` is never equal to `t[p ++ i :: r]` (`r` arbitrary).
This formalizes the core subterm-inequality observation of Section 5.2 (`t[p.r] != t[p]`). -/
theorem termSubterm?_ne_strict_descendant {F V : Type} (t : Term F V) (p : Pos) (i : Nat)
    (r : Pos) (s : Term F V)
    (h1 : termSubterm? t p = some s)
    (h2 : termSubterm? t (p ++ i :: r) = some s) : False := by
  rw [termSubterm?_append, h1] at h2
  have hlt : forall (a b : Term F V) (q : Pos), q != [] ->
      termSubterm? a q = some b -> b.size < a.size := by
    intro a b q hne hs
    induction q generalizing a with
    | nil => simp at hne
    | cons k q' ih =>
      cases a with
      | var _ => cases hs
      | app f ts =>
        simp only [termSubterm?] at hs
        cases hc : getChild1? ts k with
        | none => rw [hc] at hs; cases hs
        | some c =>
          rw [hc] at hs
          have hmem : Membership.mem ts c := mem_of_getChild1?_eq_some hc
          have hcs : c.size < (Term.app f ts).size := Term.size_lt_app hmem
          cases q' with
          | nil => cases hs; exact hcs
          | cons k' q'' =>
            have hltc := ih c (by simp) hs
            exact Nat.lt_trans hltc hcs
  have hlt_s := hlt s s (i :: r) (by simp) h2
  exact Nat.lt_irrefl _ hlt_s

/-- Polymorphic substitution application `t^sigma` mapping variables `V` to `Term F W`. -/
def termSubstTo {F V W : Type} (sigma : V -> Term F W) : Term F V -> Term F W
  | .var x => sigma x
  | .app f ts => .app f (ts.map (termSubstTo sigma))

/-- `termSubstTo` equals `Term.subst` when source and target variable types coincide. -/
theorem termSubstTo_eq_subst {F V : Type} (sigma : Subst F V) (t : Term F V) :
    termSubstTo sigma t = t.subst sigma := by
  induction t using Term.ind with
  | hvar x => simp [termSubstTo]
  | happ f ts ih =>
    simp only [termSubstTo, Term.subst_app]
    exact congrArg (Term.app f) (List.map_congr_left ih)

/-- `termSubstTo` agrees when two substitutions agree on all variables of `t`. -/
theorem termSubstTo_congr {F V W : Type} {sigma tau : V -> Term F W} {t : Term F V}
    (h : forall x, t.hasVar x -> sigma x = tau x) : termSubstTo sigma t = termSubstTo tau t := by
  induction t using Term.ind with
  | hvar x => simp only [termSubstTo]; exact h x (by simp [Term.hasVar])
  | happ f ts ih =>
    simp only [termSubstTo]
    refine congrArg (Term.app f) (List.map_congr_left (fun u hu => ih u hu (fun x hx => h x ?_)))
    simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
    exact Exists.intro u (And.intro hu hx)

/-- `termSubstTo` preserves `WellArity`. -/
theorem termSubstTo_wellArity {F V W : Type} {ar : F -> Nat} {sigma : V -> Term F W}
    {t : Term F V} (ht : t.WellArity ar) (hsig : forall x, t.hasVar x -> (sigma x).WellArity ar) :
    (termSubstTo sigma t).WellArity ar := by
  induction t using Term.ind with
  | hvar x => simp only [termSubstTo]; exact hsig x (by simp [Term.hasVar])
  | happ f ts ih =>
    cases ht with
    | app hlen hts =>
      simp only [termSubstTo]
      refine Term.WellArity.app (by simp [hlen]) (fun u hu => ?_)
      simp only [List.mem_map] at hu
      cases hu with | intro v hv =>
        cases hv with | intro hvm hve =>
          subst hve
          exact ih v hvm (hts v hvm) (fun x hx => hsig x (by
            simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
            exact Exists.intro v (And.intro hvm hx)))

/-- Subterm at a non-variable position under substitution `sigma`. -/
theorem termSubterm?_substTo_of_nonvar {F V W : Type} {ell : Term F V} {p : Pos}
    {f : F} {args : List (Term F V)} (sigma : V -> Term F W)
    (hsub : termSubterm? ell p = some (.app f args)) :
    termSubterm? (termSubstTo sigma ell) p = some (.app f (args.map (termSubstTo sigma))) := by
  induction p generalizing ell with
  | nil => cases hsub; simp only [termSubstTo, termSubterm?]
  | cons i p ih =>
    cases ell with
    | var _ => cases hsub
    | app g ts =>
      simp only [termSubterm?] at hsub
      cases hc : getChild1? ts i with
      | none => rw [hc] at hsub; cases hsub
      | some c =>
        rw [hc] at hsub
        simp only [termSubstTo, termSubterm?, getChild1?_map, hc, Option.map_some]
        exact ih hsub

/-- Subterm at a variable position `ell[p] = var x` under substitution `sigma` is `(sigma x)[q]`. -/
theorem termSubterm?_substTo_append_of_var {F V W : Type} {ell : Term F V} {p q : Pos} {x : V}
    (sigma : V -> Term F W) (hsub : termSubterm? ell p = some (.var x)) :
    termSubterm? (termSubstTo sigma ell) (p ++ q) = termSubterm? (sigma x) q := by
  induction p generalizing ell with
  | nil => cases hsub; simp only [List.nil_append, termSubstTo]
  | cons i p ih =>
    cases ell with
    | var _ => cases hsub
    | app f ts =>
      simp only [termSubterm?] at hsub
      cases hc : getChild1? ts i with
      | none => rw [hc] at hsub; cases hsub
      | some c =>
        rw [hc] at hsub
        simp only [List.cons_append, termSubstTo, termSubterm?, getChild1?_map, hc, Option.map_some]
        exact ih hsub

/-- If `ell.substTo sigma = t` and `t[p]` is defined, then either `ell[p]` is defined or `ell`
has a variable at a strict prefix `p' < p`. -/
theorem exists_var_prefix_of_matches_defined {F V W : Type} {ell : Term F V} {t : Term F W}
    {p : Pos} (hmatch : Exists fun sigma : V -> Term F W => termSubstTo sigma ell = t)
    (hdef : (termSubterm? t p).isSome = true) :
    (termSubterm? ell p).isSome = true \/
      Exists fun p' : Pos => Exists fun x : V =>
        Pos.strictPrefix p' p /\ termSubterm? ell p' = some (.var x) := by
  cases hmatch with | intro sigma hsig =>
    subst hsig
    induction p generalizing ell with
    | nil => exact Or.inl rfl
    | cons i p ih =>
      cases ell with
      | var x =>
        refine Or.inr (Exists.intro [] (Exists.intro x (And.intro ?_ rfl)))
        exact And.intro (Exists.intro (i :: p) rfl) (fun h => by cases h)
      | app f ts =>
        simp only [termSubstTo, termSubterm?, getChild1?_map] at hdef |-
        cases hc : getChild1? ts i with
        | none => rw [hc] at hdef; simp at hdef
        | some c =>
          rw [hc] at hdef
          simp only [Option.map_some] at hdef
          cases ih hdef with
          | inl hsub => exact Or.inl hsub
          | inr hpref =>
            cases hpref with | intro p' rest =>
              cases rest with | intro x hpx =>
                cases hpx with | intro hstrict hvar =>
                  refine Or.inr (Exists.intro (i :: p') (Exists.intro x (And.intro ?_ (by
                    simp only [termSubterm?, hc]; exact hvar))))
                  cases hstrict with | intro hpre hne =>
                    cases hpre with | intro r hr =>
                      exact And.intro (Exists.intro r (by simp [hr]))
                        (fun he => hne (List.cons.inj he).2)

/-- Pattern matching relation `ell <= t`: `t` is an instance of `ell`. -/
def TermMatches {F V W : Type} (ell : Term F V) (t : Term F W) : Prop :=
  Exists fun sigma : V -> Term F W => termSubstTo sigma ell = t

/-- Non-variable pattern predicate: `t` has the form `f(t_1, ..., t_n)`. -/
def TermIsPattern {F V : Type} (t : Term F V) : Prop := t.isVar = false

/-- Linear term predicate: every variable occurs at most once in `t`. -/
def TermIsLinear {F V : Type} (t : Term F V) : Prop := t.varList.Nodup

/-- Function symbol at position `p` in `t`, if `t[p]` is a non-variable term. -/
def termHeadFun? {F V : Type} (t : Term F V) (p : Pos) : Option F :=
  match termSubterm? t p with
  | some (.app f _) => some f
  | _ => none

/-- Matching function specification (`Def. 2.1`): `fn t` equals `{ell in L | ell <= t}`. -/
def IsMatchingFn {F V W : Type} (L : List (Term F V)) (fn : Term F W -> List (Term F V)) : Prop :=
  forall t : Term F W, forall ell : Term F V,
    Membership.mem (fn t) ell <-> Membership.mem L ell /\ TermMatches ell t

/-- Indexed matching function specification preserving pattern indices. -/
def IsIndexedMatchingFn {F V W I : Type} (L : List (Prod (Term F V) I))
    (fn : Term F W -> List (Prod (Term F V) I)) : Prop :=
  forall t : Term F W, forall pr : Prod (Term F V) I,
    Membership.mem (fn t) pr <-> Membership.mem L pr /\ TermMatches pr.1 t

/-- Equality modulo variables (`=_\omega`) across two variable types `V1` and `V2`. -/
inductive TermEqModVar {F V1 V2 : Type} : Term F V1 -> Term F V2 -> Prop where
  | var (x : V1) (y : V2) : TermEqModVar (.var x) (.var y)
  | app {f : F} {ts1 : List (Term F V1)} {ts2 : List (Term F V2)} :
      ListRel TermEqModVar ts1 ts2 -> TermEqModVar (.app f ts1) (.app f ts2)

/-- Reflexivity of `TermEqModVar`. -/
theorem TermEqModVar.refl {F V : Type} (t : Term F V) : TermEqModVar t t := by
  induction t using Term.ind with
  | hvar x => exact TermEqModVar.var x x
  | happ f ts ih =>
    refine TermEqModVar.app ?_
    induction ts with
    | nil => exact ListRel.nil
    | cons a as iha =>
      exact ListRel.cons (ih a (by simp)) (iha (fun b hb => ih b (by simp [hb])))

/-- Symmetry of `TermEqModVar`. -/
theorem TermEqModVar.symm {F V1 V2 : Type} {s : Term F V1} {t : Term F V2}
    (h : TermEqModVar s t) : TermEqModVar t s := by
  induction s using Term.ind generalizing t with
  | hvar x => cases h with | var _ y => exact TermEqModVar.var y x
  | happ f ts ih =>
    cases h with
    | app hrel =>
      refine TermEqModVar.app ?_
      induction hrel with
      | nil => exact ListRel.nil
      | @cons a b as bs hab hrest ihr =>
        exact ListRel.cons (ih a (by simp) hab) (ihr (fun u hu => ih u (by simp [hu])))

/-- Transitivity of `TermEqModVar`. -/
theorem TermEqModVar.trans {F V1 V2 V3 : Type}
    {s : Term F V1} {t : Term F V2} {u : Term F V3}
    (h1 : TermEqModVar s t) (h2 : TermEqModVar t u) : TermEqModVar s u := by
  induction s using Term.ind generalizing t u with
  | hvar x =>
    cases h1 with | var _ y =>
      cases h2 with | var _ z => exact TermEqModVar.var x z
  | happ f ts ih =>
    cases h1 with
    | app hrel1 =>
      cases h2 with
      | @app _ _ ts3 hrel2 =>
        refine TermEqModVar.app ?_
        induction hrel1 generalizing ts3 with
        | nil => cases hrel2; exact ListRel.nil
        | @cons a b as bs hab hrest ihr =>
          cases hrel2 with
          | @cons _ c _ cs hbc hrest2 =>
            exact ListRel.cons (ih a (by simp) hab hbc)
              (ihr (fun v hv => ih v (by simp [hv])) hrest2)

mutual
  /-- All valid positions in a term `t`. -/
  def termPositions {F V : Type} : Term F V -> List Pos
    | .var _ => [[]]
    | .app _ ts => [] :: termPositionsList 1 ts

  /-- Child-list helper for `termPositions`. -/
  def termPositionsList {F V : Type} (idx : Nat) : List (Term F V) -> List Pos
    | [] => []
    | t :: ts => (termPositions t).map (fun p => idx :: p) ++ termPositionsList (idx + 1) ts
end

mutual
  /-- Fringe `F(t)`: list of all variable positions in `t`. -/
  def termFringe {F V : Type} : Term F V -> List Pos
    | .var _ => [[]]
    | .app _ ts => termFringeList 1 ts

  /-- Child-list helper for `termFringe`. -/
  def termFringeList {F V : Type} (idx : Nat) : List (Term F V) -> List Pos
    | [] => []
    | t :: ts => (termFringe t).map (fun p => idx :: p) ++ termFringeList (idx + 1) ts
end

/-- Membership in `termPositionsList` aligns with `getChild1?`. -/
theorem mem_termPositionsList_iff {F V : Type} (idx : Nat) (ts : List (Term F V))
    (i : Nat) (q : Pos) :
    Membership.mem (termPositionsList idx ts) (i :: q) <->
      idx <= i /\ Exists fun c =>
        getChild1? ts (i - idx + 1) = some c /\ Membership.mem (termPositions c) q := by
  induction ts generalizing idx with
  | nil =>
    simp only [termPositionsList, List.not_mem_nil, false_iff]
    intro h; cases h with | intro _ rest =>
      cases rest with | intro c hc => cases (i - idx + 1) <;> cases hc.1
  | cons t ts ih =>
    simp only [termPositionsList, List.mem_append, List.mem_map, ih (idx + 1)]
    constructor
    . intro h
      cases h with
      | inl hm =>
        cases hm with | intro p hp =>
          have hi : idx = i := (List.cons.inj hp.2).1
          have hqp : p = q := (List.cons.inj hp.2).2
          subst hi hqp
          simp only [Nat.sub_self, getChild1?, List.getElem?_cons_zero]
          exact And.intro (Nat.le_refl idx) (Exists.intro t (And.intro rfl hp.1))
      | inr hm =>
        cases hm with | intro hle rest =>
          cases rest with | intro c hc =>
            refine And.intro (by omega) (Exists.intro c (And.intro ?_ hc.2))
            have hpos : i - idx = (i - (idx + 1)) + 1 := by omega
            rw [hpos]; exact hc.1
    . intro h
      cases h with | intro hle rest =>
        cases rest with | intro c hc =>
          by_cases heq : idx = i
          . subst heq
            have h0 : getChild1? (t :: ts) (0 + 1) = some c := by
              simpa [Nat.sub_self] using hc.1
            simp only [getChild1?, List.getElem?_cons_zero] at h0
            cases h0
            exact Or.inl (Exists.intro q (And.intro hc.2 rfl))
          . refine Or.inr (And.intro (by omega) (Exists.intro c (And.intro ?_ hc.2)))
            have hpos : i - idx = (i - (idx + 1)) + 1 := by omega
            rw [hpos] at hc; exact hc.1

/-- Membership in `termPositions t` coincides with defined subterms. -/
theorem mem_termPositions_iff {F V : Type} (t : Term F V) (p : Pos) :
    Membership.mem (termPositions t) p <-> (termSubterm? t p).isSome = true := by
  induction p generalizing t with
  | nil => cases t <;> simp [termPositions, termSubterm?]
  | cons i p ih =>
    cases t with
    | var x =>
      simp only [termPositions, termSubterm?, List.mem_singleton]
      constructor
      . intro h; cases h
      . intro h; cases h
    | app f ts =>
      simp only [termPositions, List.mem_cons, termSubterm?]
      constructor
      . intro h
        cases h with
        | inl hnil => cases hnil
        | inr hmem =>
          have hmt := (mem_termPositionsList_iff 1 ts i p).mp hmem
          cases hmt with | intro hle rest =>
            cases rest with | intro c hc =>
              have hsub : i - 1 + 1 = i := by omega
              have hci : getChild1? ts i = some c := by rw [<- hsub]; exact hc.1
              rw [hci]
              exact (ih c).mp hc.2
      . intro hs
        cases hc : getChild1? ts i with
        | none => rw [hc] at hs; cases hs
        | some c =>
          rw [hc] at hs
          refine Or.inr ((mem_termPositionsList_iff 1 ts i p).mpr ?_)
          have hge1 : 1 <= i := (bounds_of_getChild1?_eq_some hc).1
          refine And.intro hge1 (Exists.intro c (And.intro ?_ ((ih c).mpr hs)))
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub]; exact hc

/-- Helper: `termFringeList` never produces `[]`. -/
theorem not_nil_mem_termFringeList {F V : Type} (idx : Nat) (ts : List (Term F V)) :
    Not (Membership.mem (termFringeList idx ts) []) := by
  induction ts generalizing idx with
  | nil => intro h; cases h
  | cons t ts ih =>
    intro hm
    simp only [termFringeList, List.mem_append, List.mem_map] at hm
    cases hm with
    | inl hmap => cases hmap with | intro _ hp => cases hp.2
    | inr hrest => exact ih (idx + 1) hrest

/-- Membership in `termFringeList` aligns with `getChild1?`. -/
theorem mem_termFringeList_iff {F V : Type} (idx : Nat) (ts : List (Term F V))
    (i : Nat) (q : Pos) :
    Membership.mem (termFringeList idx ts) (i :: q) <->
      idx <= i /\ Exists fun c =>
        getChild1? ts (i - idx + 1) = some c /\ Membership.mem (termFringe c) q := by
  induction ts generalizing idx with
  | nil =>
    simp only [termFringeList, List.not_mem_nil, false_iff]
    intro h; cases h with | intro _ rest =>
      cases rest with | intro c hc => cases (i - idx + 1) <;> cases hc.1
  | cons t ts ih =>
    simp only [termFringeList, List.mem_append, List.mem_map, ih (idx + 1)]
    constructor
    . intro h
      cases h with
      | inl hm =>
        cases hm with | intro p hp =>
          have hi : idx = i := (List.cons.inj hp.2).1
          have hqp : p = q := (List.cons.inj hp.2).2
          subst hi hqp
          simp only [Nat.sub_self, getChild1?, List.getElem?_cons_zero]
          exact And.intro (Nat.le_refl idx) (Exists.intro t (And.intro rfl hp.1))
      | inr hm =>
        cases hm with | intro hle rest =>
          cases rest with | intro c hc =>
            refine And.intro (by omega) (Exists.intro c (And.intro ?_ hc.2))
            have hpos : i - idx = (i - (idx + 1)) + 1 := by omega
            rw [hpos]; exact hc.1
    . intro h
      cases h with | intro hle rest =>
        cases rest with | intro c hc =>
          by_cases heq : idx = i
          . subst heq
            have h0 : getChild1? (t :: ts) (0 + 1) = some c := by
              simpa [Nat.sub_self] using hc.1
            simp only [getChild1?, List.getElem?_cons_zero] at h0
            cases h0
            exact Or.inl (Exists.intro q (And.intro hc.2 rfl))
          . refine Or.inr (And.intro (by omega) (Exists.intro c (And.intro ?_ hc.2)))
            have hpos : i - idx = (i - (idx + 1)) + 1 := by omega
            rw [hpos] at hc; exact hc.1

/-- Membership in `termFringe t` coincides with variable subterms. -/
theorem mem_termFringe_iff {F V : Type} (t : Term F V) (p : Pos) :
    Membership.mem (termFringe t) p <-> Exists fun x => termSubterm? t p = some (.var x) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | var x => simp [termFringe, termSubterm?]
    | app f ts =>
      simp only [termFringe, termSubterm?]
      constructor
      . intro h; exact False.elim (not_nil_mem_termFringeList 1 ts h)
      . intro h; cases h with | intro _ hx => cases hx
  | cons i p ih =>
    cases t with
    | var x =>
      simp only [termFringe, termSubterm?, List.mem_singleton]
      constructor
      . intro h; cases h
      . intro h; cases h with | intro _ hx => cases hx
    | app f ts =>
      simp only [termFringe, termSubterm?]
      constructor
      . intro hmem
        have hmt := (mem_termFringeList_iff 1 ts i p).mp hmem
        cases hmt with | intro _ rest =>
          cases rest with | intro c hc =>
            have hsub : i - 1 + 1 = i := by omega
            have hci : getChild1? ts i = some c := by rw [<- hsub]; exact hc.1
            rw [hci]
            exact (ih c).mp hc.2
      . intro hx
        cases hx with | intro x hvar =>
          cases hc : getChild1? ts i with
          | none => rw [hc] at hvar; cases hvar
          | some c =>
            rw [hc] at hvar
            refine (mem_termFringeList_iff 1 ts i p).mpr ?_
            have hge1 : 1 <= i := (bounds_of_getChild1?_eq_some hc).1
            refine And.intro hge1 (Exists.intro c (And.intro ?_ ((ih c).mpr (Exists.intro x hvar))))
            have hsub : i - 1 + 1 = i := by omega
            rw [hsub]; exact hc

/-- Combining matching substitutions over disjoint-variable argument lists. -/
theorem termSubstTo_list_combine {F V W : Type} [DecidableEq V]
    (fallback : Term F W)
    (args : List (Term F V)) (ts : List (Term F W))
    (hnd : (args.flatMap Term.varList).Nodup)
    (hlen : args.length = ts.length)
    (hchild : forall i (hi : i < args.length) (hi2 : i < ts.length),
      TermMatches (args[i]) (ts[i])) :
    Exists fun sigma : V -> Term F W => args.map (termSubstTo sigma) = ts := by
  induction args generalizing ts with
  | nil =>
    cases ts with
    | nil => exact Exists.intro (fun _ => fallback) rfl
    | cons _ _ => cases hlen
  | cons a as ih =>
    cases ts with
    | nil => cases hlen
    | cons u us =>
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      have hdisj := hnd.2.2
      have h_a : TermMatches a u := hchild 0 (by simp) (by simp)
      cases h_a with | intro sigma_a hsa =>
        have h_as : Exists fun sigma_as : V -> Term F W =>
            as.map (termSubstTo sigma_as) = us := by
          refine ih us hnd.2.1 (by simpa using hlen) (fun i hi hi2 => ?_)
          exact hchild (i + 1) (by simp [hi]) (by simp [hi2])
        cases h_as with | intro sigma_as hsas =>
          refine Exists.intro (fun x => if Membership.mem a.varList x then sigma_a x else sigma_as x) ?_
          simp only [List.map_cons, List.cons.injEq]
          constructor
          . rw [<- hsa]
            refine termSubstTo_congr (fun x hx => ?_)
            have hmem : Membership.mem a.varList x := hx
            simp [hmem]
          . rw [<- hsas]
            refine List.map_congr_left (fun b hb => termSubstTo_congr (fun x hx => ?_))
            have hmem_as : Membership.mem (as.flatMap Term.varList) x :=
              List.mem_flatMap.mpr (Exists.intro b (And.intro hb hx))
            have hnot_a : Not (Membership.mem a.varList x) := fun hma =>
              hdisj x hma x hmem_as rfl
            simp [hnot_a]

/-- Proposition 3.1 (`prop3_1_altmatching`): a well-arity linear pattern matches a well-arity
term if and only if they share every function symbol at the pattern's non-variable positions. -/
theorem prop3_1_altmatching {F V W : Type} [DecidableEq V] {ar : F -> Nat}
    {ell : Term F V} {t : Term F W}
    (hlin : TermIsLinear ell) (hwellL : ell.WellArity ar) (hwellT : t.WellArity ar) :
    TermMatches ell t <->
      (forall p f, termHeadFun? ell p = some f -> termHeadFun? t p = some f) := by
  constructor
  . intro hmatch p f hf
    cases hmatch with | intro sigma hsig =>
      subst hsig
      simp only [termHeadFun?] at hf |-
      cases hsub : termSubterm? ell p with
      | none => rw [hsub] at hf; cases hf
      | some s =>
        rw [hsub] at hf
        cases s with
        | var _ => cases hf
        | app g args =>
          cases hf
          rw [termSubterm?_substTo_of_nonvar sigma hsub]
  . intro hagree
    induction ell using Term.ind generalizing t with
    | hvar x => exact Exists.intro (fun _ => t) (by simp [termSubstTo])
    | happ f args ih =>
      have hroot : termHeadFun? t [] = some f := hagree [] f rfl
      cases t with
      | var _ => cases hroot
      | app g ts =>
        simp only [termHeadFun?, termSubterm?] at hroot
        cases hroot
        cases hwellL with | app hlenL hargsL =>
          cases hwellT with | app hlenT htsT =>
            have hlen : args.length = ts.length := by rw [hlenL, hlenT]
            have hnd : (args.flatMap Term.varList).Nodup := by
              simpa [TermIsLinear, Term.varList_app] using hlin
            have hchild : forall i (hi : i < args.length) (hi2 : i < ts.length),
                TermMatches args[i] ts[i] := by
              intro i hi hi2
              have hlini : TermIsLinear args[i] := by
                have hsplit : forall (xs : List (Term F V)) a,
                    Membership.mem xs a -> (xs.flatMap Term.varList).Nodup ->
                    a.varList.Nodup := by
                  intro xs a hm hn
                  induction xs with
                  | nil => cases hm
                  | cons b bs ihb =>
                    simp only [List.flatMap_cons, List.nodup_append] at hn
                    cases hm with
                    | head => exact hn.1
                    | tail _ hm2 => exact ihb hm2 hn.2.1
                exact hsplit args args[i] (List.getElem_mem hi) hnd
              refine ih args[i] (List.getElem_mem hi) hlini
                (hargsL args[i] (List.getElem_mem hi))
                (htsT ts[i] (List.getElem_mem hi2)) ?_
              intro p fn hfn
              have hfull := hagree ((i + 1) :: p) fn (by
                simp only [termHeadFun?, termSubterm?, getChild1?, List.getElem?_eq_getElem hi]
                exact hfn)
              simp only [termHeadFun?, termSubterm?, getChild1?, List.getElem?_eq_getElem hi2] at hfull
              exact hfull
            cases termSubstTo_list_combine (.app f ts) args ts hnd hlen hchild with
            | intro sigma hmap =>
              exact Exists.intro sigma (by simp [termSubstTo, hmap])

/-! ## Section 3: Position-Annotated Terms and Prefix Terms with Forbidden-Head `BOT` -/

/-- A term over position variables `Pos` is position-annotated relative to base `base`
if every variable at relative position `p` equals `base ++ p`. -/
def IsPosAnnotatedAt {F : Type} (base : Pos) (t : Term F Pos) : Prop :=
  forall p x, termSubterm? t p = some (.var x) -> x = base ++ p

/-- A term `t : Term F Pos` is position-annotated if every variable at `p` is `p`. -/
def IsPosAnnotated {F : Type} (t : Term F Pos) : Prop := IsPosAnnotatedAt [] t

/-- Helper: every variable in `t.varList` has `base` as a prefix under `IsPosAnnotatedAt base t`. -/
theorem prefix_of_mem_varList_posAnnotatedAt {F : Type} {base : Pos} {t : Term F Pos}
    (hpa : IsPosAnnotatedAt base t) {x : Pos} (hx : Membership.mem t.varList x) :
    Pos.prefix base x := by
  induction t using Term.ind generalizing base with
  | hvar y =>
    simp only [Term.varList_var, List.mem_singleton] at hx
    subst hx
    have heq := hpa [] x rfl
    simp only [List.append_nil] at heq
    rw [<- heq]; exact Pos.prefix_refl x
  | happ f ts ih =>
    simp only [Term.varList_app, List.mem_flatMap] at hx
    cases hx with | intro c hc =>
      cases List.mem_iff_getElem.mp hc.1 with | intro i hi_eq =>
      cases hi_eq with | intro hi hce =>
      subst hce
      have hc_pa : IsPosAnnotatedAt (base ++ [i + 1]) ts[i] := by
        intro p y hy
        have := hpa ((i + 1) :: p) y (by
          simp only [termSubterm?, getChild1?, List.getElem?_eq_getElem hi]; exact hy)
        simpa [List.append_assoc] using this
      have hpref := ih ts[i] (List.getElem_mem hi) hc_pa hc.2
      exact Pos.prefix_trans (Exists.intro [i + 1] rfl) hpref

/-- Helper: child-list `PosAnnotatedAt` implies `Nodup` of `varList`. -/
theorem nodup_flatMap_posAnnotated {F : Type} (base : Pos) (idx : Nat) (ts : List (Term F Pos))
    (hpa : forall k (hk : k < ts.length), IsPosAnnotatedAt (base ++ [idx + k]) ts[k])
    (hlin : forall k (hk : k < ts.length), (ts[k]).varList.Nodup) :
    (ts.flatMap Term.varList).Nodup := by
  induction ts generalizing idx with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.nodup_append]
    refine And.intro (hlin 0 (by simp)) (And.intro ?_ ?_)
    . refine ih (idx + 1) ?_ ?_
      . intro k hk
        have h1 := hpa (k + 1) (by simp [hk])
        have hidx : idx + (k + 1) = (idx + 1) + k := by omega
        rw [hidx] at h1
        exact h1
      . intro k hk; exact hlin (k + 1) (by simp [hk])
    . intro x hx1 y hy2 heq
      subst heq
      have hpx : Pos.prefix (base ++ [idx]) x := by
        have h0 := hpa 0 (by simp)
        simp only [Nat.add_zero] at h0
        exact prefix_of_mem_varList_posAnnotatedAt h0 hx1
      simp only [List.mem_flatMap] at hy2
      cases hy2 with | intro d hd =>
        cases List.mem_iff_getElem.mp hd.1 with | intro k hk_eq =>
        cases hk_eq with | intro hk hde =>
        subst hde
        have hdk : IsPosAnnotatedAt (base ++ [idx + 1 + k]) cs[k] := by
          have h1 := hpa (k + 1) (by simp [hk])
          have hidx : base ++ [idx + (k + 1)] = base ++ [idx + 1 + k] := by
            congr 1; congr 1; omega
          rw [<- hidx]; exact h1
        have hpy : Pos.prefix (base ++ [idx + 1 + k]) x :=
          prefix_of_mem_varList_posAnnotatedAt hdk hd.2
        cases hpx with | intro rx hrx =>
          cases hpy with | intro ry hry =>
            have heq2 : base ++ ([idx] ++ rx) = base ++ ([idx + 1 + k] ++ ry) := by
              simpa [List.append_assoc] using hrx.trans hry.symm
            have heq3 := append_cancel_left heq2
            have hnum : idx = idx + 1 + k := (List.cons.inj heq3).1
            omega

/-- Position-annotated terms are linear (`Nodup varList`). -/
theorem isPosAnnotated_isLinear {F : Type} {t : Term F Pos} (hpa : IsPosAnnotated t) :
    TermIsLinear t := by
  have gen : forall (u : Term F Pos) (base : Pos),
      IsPosAnnotatedAt base u -> u.varList.Nodup := by
    intro u
    induction u using Term.ind with
    | hvar y =>
      intro _ _
      simp only [Term.varList_var]
      exact List.nodup_cons.mpr (And.intro (by simp) List.nodup_nil)
    | happ f ts ih =>
      intro base hpa_u
      simp only [Term.varList_app]
      refine nodup_flatMap_posAnnotated base 1 ts ?_ ?_
      . intro k hk p x hsub
        have hsub' := hpa_u ((k + 1) :: p) x (by
          simp only [termSubterm?, getChild1?, List.getElem?_eq_getElem hk]; exact hsub)
        have hidx : 1 + k = k + 1 := by omega
        rw [hidx]; simpa [List.append_assoc] using hsub'
      . intro k hk
        refine ih ts[k] (List.getElem_mem hk) (base ++ [1 + k]) (fun p x hsub => ?_)
        have hsub' := hpa_u ((k + 1) :: p) x (by
          simp only [termSubterm?, getChild1?, List.getElem?_eq_getElem hk]; exact hsub)
        have hidx : 1 + k = k + 1 := by omega
        rw [hidx]; simpa [List.append_assoc] using hsub'
  exact gen t [] hpa

/-- Prefix tree terms with explicit forbidden-head `bot` nodes (`[ErkensLaveaux21-P2-1]`):
- `var p`: uninspected position `p`,
- `bot pos forbidden`: inspected position `pos` where the term's head is NOT in `forbidden`,
- `app f args`: inspected function symbol `f` with argument prefixes `args`. -/
inductive PrefTerm (F : Type) : Type where
  | var : Pos -> PrefTerm F
  | bot : Pos -> List F -> PrefTerm F
  | app : F -> List (PrefTerm F) -> PrefTerm F

/-- Arity well-formedness for `PrefTerm F`. -/
inductive PrefTerm.WellArity {F : Type} (ar : F -> Nat) : PrefTerm F -> Prop where
  | var (p : Pos) : PrefTerm.WellArity ar (.var p)
  | bot (pos : Pos) (fs : List F) : PrefTerm.WellArity ar (.bot pos fs)
  | app {f : F} {args : List (PrefTerm F)} :
      args.length = ar f -> (forall a, Membership.mem args a -> PrefTerm.WellArity ar a) ->
      PrefTerm.WellArity ar (.app f args)

/-- Generate `[.var (pos ++ [1]), ..., .var (pos ++ [n])]` for `PrefTerm`. -/
def prefVars {F : Type} (pos : Pos) (n : Nat) : List (PrefTerm F) :=
  (List.range n).map (fun i => .var (pos ++ [i + 1]))

/-- Length of `prefVars pos n` is `n`. -/
theorem prefVars_length {F : Type} (pos : Pos) (n : Nat) :
    (prefVars (F := F) pos n).length = n := by
  simp [prefVars]

/-- Every element of `prefVars pos n` satisfies `PrefTerm.WellArity ar`. -/
theorem prefVars_wellArity {F : Type} (ar : F -> Nat) (pos : Pos) (n : Nat) :
    forall a, Membership.mem (prefVars (F := F) pos n) a -> PrefTerm.WellArity ar a := by
  intro a ha
  simp only [prefVars, List.mem_map] at ha
  cases ha with | intro i hi =>
    rw [<- hi.2]; exact PrefTerm.WellArity.var _

/-- Subterm of a `PrefTerm` at `1`-indexed position `p`. -/
def prefSubterm? {F : Type} (pref : PrefTerm F) (p : Pos) : Option (PrefTerm F) :=
  match p with
  | [] => some pref
  | i :: p' =>
    match pref with
    | .var _ => none
    | .bot _ _ => none
    | .app _ ps =>
      match getChild1? ps i with
      | none => none
      | some c => prefSubterm? c p'

/-- Replace the subterm at position `p` in `pref` with `u`. -/
def prefReplace {F : Type} (pref : PrefTerm F) (p : Pos) (u : PrefTerm F) : PrefTerm F :=
  match p with
  | [] => u
  | i :: p' =>
    match pref with
    | .var q => .var q
    | .bot q fs => .bot q fs
    | .app f ps =>
      match getChild1? ps i with
      | none => .app f ps
      | some c => .app f (setChild1 ps i (prefReplace c p' u))

/-- Subterm lookup at concatenated positions in `PrefTerm`. -/
theorem prefSubterm?_append {F : Type} (pref : PrefTerm F) (p q : Pos) :
    prefSubterm? pref (p ++ q) =
      match prefSubterm? pref p with
      | none => none
      | some s => prefSubterm? s q := by
  induction p generalizing pref with
  | nil => rfl
  | cons i p ih =>
    cases pref with
    | var _ => rfl
    | bot _ _ => rfl
    | app f ps =>
      simp only [List.cons_append, prefSubterm?]
      cases hc : getChild1? ps i with
      | none => rfl
      | some c => exact ih c

mutual
  /-- Fringe `F(pref)`: list of all variable positions in `pref`. -/
  def prefFringe {F : Type} : PrefTerm F -> List Pos
    | .var _ => [[]]
    | .bot _ _ => []
    | .app _ ps => prefFringeList 1 ps

  /-- Child-list helper for `prefFringe`. -/
  def prefFringeList {F : Type} (idx : Nat) : List (PrefTerm F) -> List Pos
    | [] => []
    | p :: ps => (prefFringe p).map (fun q => idx :: q) ++ prefFringeList (idx + 1) ps
end

/-- Helper: `prefFringeList` never emits `[]`. -/
theorem not_nil_mem_prefFringeList {F : Type} (idx : Nat) (ps : List (PrefTerm F)) :
    Not (Membership.mem (prefFringeList idx ps) []) := by
  induction ps generalizing idx with
  | nil => intro h; cases h
  | cons p ps ih =>
    intro hm
    simp only [prefFringeList, List.mem_append, List.mem_map] at hm
    cases hm with
    | inl hmap => cases hmap with | intro _ hp => cases hp.2
    | inr hrest => exact ih (idx + 1) hrest

/-- Membership in `prefFringeList` aligns with `getChild1?`. -/
theorem mem_prefFringeList_iff {F : Type} (idx : Nat) (ps : List (PrefTerm F))
    (i : Nat) (q : Pos) :
    Membership.mem (prefFringeList idx ps) (i :: q) <->
      idx <= i /\ Exists fun c =>
        getChild1? ps (i - idx + 1) = some c /\ Membership.mem (prefFringe c) q := by
  induction ps generalizing idx with
  | nil =>
    simp only [prefFringeList, List.not_mem_nil, false_iff]
    intro h; cases h with | intro _ rest =>
      cases rest with | intro c hc => cases (i - idx + 1) <;> cases hc.1
  | cons p ps ih =>
    simp only [prefFringeList, List.mem_append, List.mem_map, ih (idx + 1)]
    constructor
    . intro h
      cases h with
      | inl hm =>
        cases hm with | intro r hr =>
          have hi : idx = i := (List.cons.inj hr.2).1
          have hqr : r = q := (List.cons.inj hr.2).2
          subst hi hqr
          simp only [Nat.sub_self, getChild1?, List.getElem?_cons_zero]
          exact And.intro (Nat.le_refl idx) (Exists.intro p (And.intro rfl hr.1))
      | inr hm =>
        cases hm with | intro hle rest =>
          cases rest with | intro c hc =>
            refine And.intro (by omega) (Exists.intro c (And.intro ?_ hc.2))
            have hpos : i - idx = (i - (idx + 1)) + 1 := by omega
            rw [hpos]; exact hc.1
    . intro h
      cases h with | intro hle rest =>
        cases rest with | intro c hc =>
          by_cases heq : idx = i
          . subst heq
            have h0 : getChild1? (p :: ps) (0 + 1) = some c := by
              simpa [Nat.sub_self] using hc.1
            simp only [getChild1?, List.getElem?_cons_zero] at h0
            cases h0
            exact Or.inl (Exists.intro q (And.intro hc.2 rfl))
          . refine Or.inr (And.intro (by omega) (Exists.intro c (And.intro ?_ hc.2)))
            have hpos : i - idx = (i - (idx + 1)) + 1 := by omega
            rw [hpos] at hc; exact hc.1

/-- Membership in `prefFringe pref` coincides with variable subterms of `pref`. -/
theorem mem_prefFringe_iff {F : Type} (pref : PrefTerm F) (p : Pos) :
    Membership.mem (prefFringe pref) p <-> Exists fun q => prefSubterm? pref p = some (.var q) := by
  induction p generalizing pref with
  | nil =>
    cases pref with
    | var q => simp [prefFringe, prefSubterm?]
    | bot _ _ =>
      simp only [prefFringe, prefSubterm?, List.not_mem_nil, false_iff]
      intro h; cases h with | intro _ hx => cases hx
    | app _ ps =>
      simp only [prefFringe, prefSubterm?]
      constructor
      . intro h; exact False.elim (not_nil_mem_prefFringeList 1 ps h)
      . intro h; cases h with | intro _ hx => cases hx
  | cons i p ih =>
    cases pref with
    | var q =>
      simp only [prefFringe, prefSubterm?, List.mem_singleton]
      constructor
      . intro h; cases h
      . intro h; cases h with | intro _ hx => cases hx
    | bot _ _ =>
      simp only [prefFringe, prefSubterm?, List.not_mem_nil, false_iff]
      intro h; cases h with | intro _ hx => cases hx
    | app f ps =>
      simp only [prefFringe, prefSubterm?]
      constructor
      . intro hmem
        have hmt := (mem_prefFringeList_iff 1 ps i p).mp hmem
        cases hmt with | intro _ rest =>
          cases rest with | intro c hc =>
            have hsub : i - 1 + 1 = i := by omega
            have hci : getChild1? ps i = some c := by rw [<- hsub]; exact hc.1
            rw [hci]
            exact (ih c).mp hc.2
      . intro hx
        cases hx with | intro q hvar =>
          cases hc : getChild1? ps i with
          | none => rw [hc] at hvar; cases hvar
          | some c =>
            rw [hc] at hvar
            refine (mem_prefFringeList_iff 1 ps i p).mpr ?_
            have hge1 : 1 <= i := (bounds_of_getChild1?_eq_some hc).1
            refine And.intro hge1 (Exists.intro c (And.intro ?_ ((ih c).mpr (Exists.intro q hvar))))
            have hsub : i - 1 + 1 = i := by omega
            rw [hsub]; exact hc

/-- Boolean check whether `pref[p]` is a non-variable (`app` or `bot`) node. -/
def prefIsNonVarAt {F : Type} (pref : PrefTerm F) (p : Pos) : Bool :=
  match prefSubterm? pref p with
  | some (.app _ _) => true
  | some (.bot _ _) => true
  | _ => false

/-- `prefReplace` preserves `WellArity`. -/
theorem prefReplace_wellArity {F : Type} {ar : F -> Nat} {pref u : PrefTerm F} {p : Pos}
    (hp : PrefTerm.WellArity ar pref) (hu : PrefTerm.WellArity ar u) :
    PrefTerm.WellArity ar (prefReplace pref p u) := by
  induction p generalizing pref with
  | nil => exact hu
  | cons i p ih =>
    cases pref with
    | var _ => exact hp
    | bot _ _ => exact hp
    | app f ps =>
      cases hp with | app hlen hps =>
        simp only [prefReplace]
        cases hc : getChild1? ps i with
        | none => exact PrefTerm.WellArity.app hlen hps
        | some c =>
          refine PrefTerm.WellArity.app (by rw [length_setChild1, hlen]) (fun v hv => ?_)
          have hmem : Membership.mem ps c := mem_of_getChild1?_eq_some hc
          have ihc := ih (hps c hmem)
          cases i with
          | zero => cases hc
          | succ k =>
            simp only [setChild1] at hv
            rcases List.mem_or_eq_of_mem_set hv with hvt | rfl
            . exact hps v hvt
            . exact ihc

/-- `prefSubterm?` preserves `WellArity`. -/
theorem prefSubterm?_wellArity {F : Type} {ar : F -> Nat} {pref sub : PrefTerm F} {p : Pos}
    (hp : PrefTerm.WellArity ar pref) (hs : prefSubterm? pref p = some sub) :
    PrefTerm.WellArity ar sub := by
  induction p generalizing pref with
  | nil => cases hs; exact hp
  | cons i p ih =>
    cases pref with
    | var _ => cases hs
    | bot _ _ => cases hs
    | app f ps =>
      cases hp with | app _ hps =>
        simp only [prefSubterm?] at hs
        cases hc : getChild1? ps i with
        | none => rw [hc] at hs; cases hs
        | some c => rw [hc] at hs; exact ih (hps c (mem_of_getChild1?_eq_some hc)) hs

/-- Reading back `p` after `prefReplace` at a defined position returns `u`. -/
theorem prefSubterm?_replace_self {F : Type} {pref s : PrefTerm F} {p : Pos} (u : PrefTerm F)
    (hs : prefSubterm? pref p = some s) :
    prefSubterm? (prefReplace pref p u) p = some u := by
  induction p generalizing pref with
  | nil => rfl
  | cons i p ih =>
    cases pref with
    | var _ => cases hs
    | bot _ _ => cases hs
    | app f ps =>
      simp only [prefSubterm?] at hs
      cases hc : getChild1? ps i with
      | none => rw [hc] at hs; cases hs
      | some c =>
        rw [hc] at hs
        simp only [prefReplace, hc, prefSubterm?, getChild1?_setChild1_self hc]
        exact ih hs

/-- Replacing at a `.var` leaf preserves `prefIsNonVarAt` on every position. -/
theorem prefIsNonVarAt_replace_of_var {F : Type} {pref : PrefTerm F} {pos : Pos} {vp : Pos}
    {u : PrefTerm F} (hvar : prefSubterm? pref pos = some (.var vp)) :
    forall q : Pos, prefIsNonVarAt pref q = true ->
      prefIsNonVarAt (prefReplace pref pos u) q = true := by
  induction pos generalizing pref with
  | nil =>
    cases hvar
    intro q hq
    cases q <;> simp [prefIsNonVarAt, prefSubterm?] at hq
  | cons i pos ih =>
    cases pref with
    | var _ => cases hvar
    | bot _ _ => cases hvar
    | app f ps =>
      simp only [prefSubterm?] at hvar
      cases hc : getChild1? ps i with
      | none => rw [hc] at hvar; cases hvar
      | some c =>
        rw [hc] at hvar
        intro q hq
        cases q with
        | nil => simp [prefIsNonVarAt, prefReplace, hc, prefSubterm?]
        | cons j q' =>
          simp only [prefIsNonVarAt, prefReplace, hc, prefSubterm?] at hq |-
          by_cases hij : i = j
          . subst hij
            rw [getChild1?_setChild1_self hc]
            rw [hc] at hq
            exact ih hvar q' hq
          . rw [getChild1?_setChild1_ne ps hij]
            exact hq

/-- Replacing a `.var` position `pos` leaves every parallel position `q` untouched in `pref`. -/
theorem prefSubterm?_replace_parallel {F : Type} (pref u : PrefTerm F) {p q : Pos}
    (hpar : Pos.parallel p q) : prefSubterm? (prefReplace pref p u) q = prefSubterm? pref q := by
  induction p generalizing pref q with
  | nil => exact False.elim (hpar.1 (Exists.intro q rfl))
  | cons i p ih =>
    cases q with
    | nil => exact False.elim (hpar.2 (Exists.intro (i :: p) rfl))
    | cons j q' =>
      cases pref with
      | var _ => rfl
      | bot _ _ => rfl
      | app f ps =>
        simp only [prefReplace]
        cases hc : getChild1? ps i with
        | none => rfl
        | some c =>
          simp only [prefSubterm?]
          by_cases hij : i = j
          . subst hij
            rw [getChild1?_setChild1_self hc, hc]
            have hpar' : Pos.parallel p q' := by
              constructor
              . intro hr; cases hr with | intro r hr =>
                  exact hpar.1 (Exists.intro r (congrArg (fun x => i :: x) hr))
              . intro hr; cases hr with | intro r hr =>
                  exact hpar.2 (Exists.intro r (congrArg (fun x => i :: x) hr))
            exact ih c hpar'
          . rw [getChild1?_setChild1_ne ps hij]

/-- Replacing `.var vp` at `pos` with `u` preserves `isSome` at every previously defined position. -/
theorem isSome_prefSubterm?_replace_of_var {F : Type} {pref u : PrefTerm F} {pos q : Pos}
    {vp : Pos} (hvar : prefSubterm? pref pos = some (.var vp))
    (hq : (prefSubterm? pref q).isSome = true) :
    (prefSubterm? (prefReplace pref pos u) q).isSome = true := by
  induction pos generalizing pref q with
  | nil =>
    cases hvar
    cases q with
    | nil => rfl
    | cons _ _ => simp [prefSubterm?] at hq
  | cons i pos ih =>
    cases pref with
    | var _ => cases hvar
    | bot _ _ => cases hvar
    | app f ps =>
      simp only [prefSubterm?] at hvar
      cases hc : getChild1? ps i with
      | none => rw [hc] at hvar; cases hvar
      | some c =>
        rw [hc] at hvar
        cases q with
        | nil => simp [prefReplace, hc, prefSubterm?]
        | cons j q' =>
          simp only [prefReplace, hc, prefSubterm?] at hq |-
          by_cases hij : i = j
          . subst hij
            rw [getChild1?_setChild1_self hc]
            rw [hc] at hq
            exact ih hvar hq
          . rw [getChild1?_setChild1_ne ps hij]
            exact hq

/-- Semantic satisfaction of a prefix term `pref` by an actual term `t : Term F W`
under forbidden-head `BOT` semantics: `.bot pos fs` rejects ONLY heads in `fs`. -/
inductive PrefSat {F W : Type} : PrefTerm F -> Term F W -> Prop where
  | var (p : Pos) (t : Term F W) : PrefSat (.var p) t
  | bot_var (pos : Pos) (fs : List F) (x : W) : PrefSat (.bot pos fs) (.var x)
  | bot_app (pos : Pos) (fs : List F) (f : F) (ts : List (Term F W)) :
      Not (Membership.mem fs f) -> PrefSat (.bot pos fs) (.app f ts)
  | app (f : F) (ps : List (PrefTerm F)) (ts : List (Term F W)) :
      ListRel PrefSat ps ts -> PrefSat (.app f ps) (.app f ts)

/-- If `PrefSat pref t` and `pref[p] = some sub`, then `t[p] = some u` and `PrefSat sub u`. -/
theorem prefSat_subterm {F W : Type} {pref sub : PrefTerm F} {t : Term F W} {p : Pos}
    (hsat : PrefSat pref t) (hsub : prefSubterm? pref p = some sub) :
    Exists fun u : Term F W => termSubterm? t p = some u /\ PrefSat sub u := by
  induction p generalizing pref t with
  | nil => cases hsub; exact Exists.intro t (And.intro rfl hsat)
  | cons i p ih =>
    cases pref with
    | var _ => cases hsub
    | bot _ _ => cases hsub
    | app f ps =>
      cases hsat with
      | app _ _ ts hrel =>
        simp only [prefSubterm?] at hsub
        cases hc : getChild1? ps i with
        | none => rw [hc] at hsub; cases hsub
        | some c =>
          rw [hc] at hsub
          have hbounds := bounds_of_getChild1?_eq_some hc
          have hb1 := hbounds.1
          have hb2 := hbounds.2
          have hlen := ListRel.length_eq hrel
          rw [hlen] at hb2
          cases getChild1?_of_bounds hb1 hb2 with | intro u hu =>
            have hsat_cu : PrefSat c u := ListRel.getChild1? hrel hc hu
            simp only [termSubterm?]
            rw [hu]
            exact ih hsat_cu hsub

/-- Updating `pref` at `.var vp` position `pos` to `u` preserves `PrefSat` whenever
`t[pos] = some s` and `PrefSat u s`. -/
theorem prefSat_replace {F W : Type} {pref u : PrefTerm F} {t s : Term F W} {pos : Pos}
    {vp : Pos} (hsat : PrefSat pref t) (hvar : prefSubterm? pref pos = some (.var vp))
    (hs : termSubterm? t pos = some s) (hu : PrefSat u s) :
    PrefSat (prefReplace pref pos u) t := by
  induction pos generalizing pref t with
  | nil => cases hvar; cases hs; exact hu
  | cons i pos ih =>
    cases pref with
    | var _ => cases hvar
    | bot _ _ => cases hvar
    | app f ps =>
      cases hsat with
      | app _ _ ts hrel =>
        simp only [prefSubterm?] at hvar
        cases hc : getChild1? ps i with
        | none => rw [hc] at hvar; cases hvar
        | some c =>
          rw [hc] at hvar
          simp only [termSubterm?] at hs
          cases hct : getChild1? ts i with
          | none => rw [hct] at hs; cases hs
          | some ct =>
            rw [hct] at hs
            simp only [prefReplace, hc]
            refine PrefSat.app f (setChild1 ps i (prefReplace c pos u)) ts ?_
            have hsat_ct : PrefSat c ct := ListRel.getChild1? hrel hc hct
            have ih_c := ih hsat_ct hvar hs
            exact ListRel.setChild1 hrel hc hct ih_c

/-- Decidable unification/compatibility check between a term `ell : Term F Pos` and
a `PrefTerm F` under forbidden-head `BOT` semantics. -/
def prefUnifiesB {F : Type} [DecidableEq F] : Term F Pos -> PrefTerm F -> Bool
  | .var _, _ => true
  | _, .var _ => true
  | .app f _, .bot _ fs => !(fs.elem f)
  | .app f ts, .app g ps => (f == g) && (ts.length == ps.length) && prefUnifiesListB ts ps
where
  -- Child-list helper for `prefUnifiesB`.
  prefUnifiesListB : List (Term F Pos) -> List (PrefTerm F) -> Bool
    | [], [] => true
    | t :: ts, p :: ps => prefUnifiesB t p && prefUnifiesListB ts ps
    | _, _ => false

/-- `prefUnifiesListB ts ps = true` implies equal lengths and pointwise `prefUnifiesB`. -/
theorem prefUnifiesListB_iff {F : Type} [DecidableEq F]
    (ts : List (Term F Pos)) (ps : List (PrefTerm F)) :
    prefUnifiesB.prefUnifiesListB ts ps = true <->
      ts.length = ps.length /\ forall i (hi1 : i < ts.length) (hi2 : i < ps.length),
        prefUnifiesB ts[i] ps[i] = true := by
  induction ts generalizing ps with
  | nil =>
    cases ps with
    | nil => simp [prefUnifiesB.prefUnifiesListB]
    | cons _ _ =>
      simp only [prefUnifiesB.prefUnifiesListB, List.length_nil, List.length_cons]
      constructor
      . intro h; cases h
      . intro h; exact False.elim (Nat.zero_ne_add_one _ h.1)
  | cons t ts ih =>
    cases ps with
    | nil =>
      simp only [prefUnifiesB.prefUnifiesListB, List.length_cons, List.length_nil]
      constructor
      . intro h; cases h
      . intro h; exact False.elim (Nat.add_one_ne_zero _ h.1)
    | cons p ps =>
      simp only [prefUnifiesB.prefUnifiesListB, Bool.and_eq_true, ih ps, List.length_cons]
      constructor
      . intro h
        refine And.intro (by omega) (fun i hi1 hi2 => ?_)
        cases i with
        | zero => exact h.1
        | succ k => exact h.2.2 k (by omega) (by omega)
      . intro h
        refine And.intro (h.2 0 (by simp) (by simp)) (And.intro (by omega) (fun k hk1 hk2 => ?_))
        exact h.2 (k + 1) (by simp [hk1]) (by simp [hk2])

/-- Helper: `fs.elem f = false` implies `Not (Membership.mem fs f)`. -/
theorem not_mem_of_elem_false {F : Type} [DecidableEq F] {fs : List F} {f : F}
    (h : fs.elem f = false) : Not (Membership.mem fs f) := by
  induction fs with
  | nil => intro hm; cases hm
  | cons a as ih =>
    intro hm
    by_cases hfa : f = a
    . subst hfa; simp [List.elem] at h
    . have hbe : (f == a) = false := beq_false_of_ne hfa
      have hrest : as.elem f = false := by
        simpa [List.elem, hbe] using h
      cases hm with
      | head => exact hfa rfl
      | tail _ hm2 => exact ih hrest hm2

/-- Completeness of `prefUnifiesB`: if `ell <= t` and `PrefSat pref t`, then
`prefUnifiesB ell pref = true`. -/
theorem prefUnifiesB_complete {F W : Type} [DecidableEq F]
    (ell : Term F Pos) (pref : PrefTerm F) (t : Term F W)
    (hmatch : TermMatches ell t) (hsat : PrefSat pref t) :
    prefUnifiesB ell pref = true := by
  induction ell using Term.ind generalizing pref t with
  | hvar _ => cases pref <;> simp [prefUnifiesB]
  | happ f ts ih =>
    cases hmatch with | intro sigma hsig =>
      subst hsig
      cases pref with
      | var _ => simp [prefUnifiesB]
      | bot _ fs =>
        simp only [prefUnifiesB, Bool.not_eq_true']
        simp only [termSubstTo] at hsat
        cases hsat with
        | bot_app _ _ _ _ hnot =>
          cases hfe : fs.elem f with
          | false => rfl
          | true =>
            exfalso; apply hnot
            clear hnot
            induction fs with
            | nil => cases hfe
            | cons a as iha =>
              by_cases hfa : f = a
              . subst hfa; exact List.mem_cons_self
              . have hbe : (f == a) = false := beq_false_of_ne hfa
                have hrest : as.elem f = true := by simpa [List.elem, hbe] using hfe
                exact List.mem_cons_of_mem _ (iha hrest)
      | app g ps =>
        simp only [termSubstTo] at hsat
        cases hsat with
        | app _ _ ws hrel =>
          have hlen : ts.length = ps.length := by
            have h1 := ListRel.length_eq hrel
            simpa using h1.symm
          simp only [prefUnifiesB, beq_self_eq_true, Bool.true_and, beq_iff_eq.mpr hlen]
          refine (prefUnifiesListB_iff ts ps).mpr (And.intro hlen (fun i hi1 hi2 => ?_))
          have hlen_w : (ts.map (termSubstTo sigma)).length = ts.length := List.length_map ..
          have hsat_i : PrefSat ps[i] ((ts.map (termSubstTo sigma))[i]'(by omega)) :=
            ListRel.getChild1? hrel (i := i + 1)
              (by simp only [getChild1?, List.getElem?_eq_getElem hi2])
              (by simp only [getChild1?, List.getElem?_eq_getElem (by omega : i < (ts.map (termSubstTo sigma)).length)])
          have hmi : TermMatches ts[i] ((ts.map (termSubstTo sigma))[i]'(by omega)) := by
            refine Exists.intro sigma ?_
            exact (List.getElem_map (termSubstTo sigma)).symm
          exact ih ts[i] (List.getElem_mem hi1) ps[i] _ hmi hsat_i

/-- Helper: replace all variables of `Term F Pos` with a default `Term.var w0`. -/
def termFillDefault {F W : Type} (w0 : W) : Term F Pos -> Term F W
  | .var _ => .var w0
  | .app f ts => .app f (ts.map (termFillDefault w0))

/-- `termFillDefault w0` equals `termSubstTo (fun _ => .var w0)`. -/
theorem termFillDefault_eq_substTo {F W : Type} (w0 : W) (t : Term F Pos) :
    termFillDefault w0 t = termSubstTo (fun _ => .var w0) t := by
  induction t using Term.ind with
  | hvar _ => simp [termFillDefault, termSubstTo]
  | happ f ts ih =>
    simp only [termFillDefault, termSubstTo]
    exact congrArg (Term.app f) (List.map_congr_left ih)

/-- Structural induction principle for `PrefTerm F`. -/
theorem PrefTerm.ind {F : Type} {P : PrefTerm F -> Prop}
    (hvar : forall p, P (.var p))
    (hbot : forall pos fs, P (.bot pos fs))
    (happ : forall f ps, (forall p, Membership.mem ps p -> P p) -> P (.app f ps)) :
    forall pref, P pref
  | .var p => hvar p
  | .bot pos fs => hbot pos fs
  | .app f ps => happ f ps (fun p hp =>
      have : sizeOf p < sizeOf (PrefTerm.app f ps) := by
        have h1 := List.sizeOf_lt_of_mem hp
        simp only [PrefTerm.app.sizeOf_spec]
        omega
      PrefTerm.ind hvar hbot happ p)
termination_by pref => sizeOf pref

/-- Helper: replace all `.var` and `.bot` leaves of `PrefTerm F` with `.var w0`. -/
def prefFillDefault {F W : Type} (w0 : W) : PrefTerm F -> Term F W
  | .var _ => .var w0
  | .bot _ _ => .var w0
  | .app f ps => .app f (ps.map (prefFillDefault w0))

/-- `prefFillDefault` preserves `WellArity` and satisfies `PrefSat`. -/
theorem prefFillDefault_spec {F W : Type} {ar : F -> Nat} (w0 : W) (pref : PrefTerm F)
    (hwell : PrefTerm.WellArity ar pref) :
    (prefFillDefault w0 pref).WellArity ar /\ PrefSat pref (prefFillDefault w0 pref) := by
  refine PrefTerm.ind (P := fun pr => PrefTerm.WellArity ar pr ->
      (prefFillDefault w0 pr).WellArity ar /\ PrefSat pr (prefFillDefault w0 pr)) ?_ ?_ ?_ pref hwell
  . intro _ _; simp only [prefFillDefault]; exact And.intro (Term.WellArity.var w0) (PrefSat.var _ _)
  . intro pos fs _; simp only [prefFillDefault]; exact And.intro (Term.WellArity.var w0) (PrefSat.bot_var pos fs w0)
  . intro f ps ih hw
    cases hw with | app hlen hps =>
      simp only [prefFillDefault]
      refine And.intro ?_ (PrefSat.app f ps (ps.map (prefFillDefault w0)) ?_)
      . refine Term.WellArity.app (by simp [hlen]) (fun u hu => ?_)
        simp only [List.mem_map] at hu
        cases hu with | intro p hp =>
          have hpe : prefFillDefault w0 p = u := hp.2
          subst hpe
          exact (ih p hp.1 (hps p hp.1)).1
      . clear hlen
        induction ps with
        | nil => exact ListRel.nil
        | cons p ps ihp =>
          refine ListRel.cons (ih p (by simp) (hps p (by simp))).2 ?_
          exact ihp (fun q hq hqw => ih q (by simp [hq]) hqw) (fun q hq => hps q (by simp [hq]))

/-- Soundness of `prefUnifiesB` for linear well-arity patterns: constructs an explicit
well-arity witness term `t : Term F W` satisfying both `TermMatches ell t` and `PrefSat pref t`. -/
theorem prefUnifiesB_sound {F W : Type} [DecidableEq F] {ar : F -> Nat} (w0 : W)
    {ell : Term F Pos} {pref : PrefTerm F}
    (hlin : TermIsLinear ell) (hwellL : ell.WellArity ar) (hwellP : PrefTerm.WellArity ar pref)
    (hunif : prefUnifiesB ell pref = true) :
    Exists fun t : Term F W => t.WellArity ar /\ TermMatches ell t /\ PrefSat pref t := by
  induction ell using Term.ind generalizing pref with
  | hvar x =>
    have hspec := prefFillDefault_spec (ar := ar) w0 pref hwellP
    refine Exists.intro (prefFillDefault w0 pref) (And.intro hspec.1 (And.intro ?_ hspec.2))
    exact Exists.intro (fun _ => prefFillDefault w0 pref) (by simp [termSubstTo])
  | happ f ts ih =>
    cases hwellL with | app hlenL htsL =>
      have hnd : (ts.flatMap Term.varList).Nodup := by
        simpa [TermIsLinear, Term.varList_app] using hlin
      cases pref with
      | var vp =>
        refine Exists.intro (.app f (ts.map (termFillDefault w0)))
          (And.intro ?_ (And.intro ?_ (PrefSat.var vp _)))
        . refine Term.WellArity.app (by simp [hlenL]) (fun u hu => ?_)
          rw [List.mem_map] at hu
          cases hu with | intro c hc =>
            have hce : termFillDefault w0 c = u := hc.2
            subst hce
            rw [termFillDefault_eq_substTo]
            exact termSubstTo_wellArity (htsL c hc.1) (fun _ _ => Term.WellArity.var w0)
        . refine Exists.intro (fun _ => .var w0) ?_
          simp only [termSubstTo, Term.app.injEq, true_and]
          exact List.map_congr_left (fun c _ => (termFillDefault_eq_substTo w0 c).symm)
      | bot pos fs =>
        simp only [prefUnifiesB, Bool.not_eq_true'] at hunif
        refine Exists.intro (.app f (ts.map (termFillDefault w0))) (And.intro ?_ (And.intro ?_ ?_))
        . refine Term.WellArity.app (by simp [hlenL]) (fun u hu => ?_)
          rw [List.mem_map] at hu
          cases hu with | intro c hc =>
            have hce : termFillDefault w0 c = u := hc.2
            subst hce
            rw [termFillDefault_eq_substTo]
            exact termSubstTo_wellArity (htsL c hc.1) (fun _ _ => Term.WellArity.var w0)
        . refine Exists.intro (fun _ => .var w0) ?_
          simp only [termSubstTo, Term.app.injEq, true_and]
          exact List.map_congr_left (fun c _ => (termFillDefault_eq_substTo w0 c).symm)
        . exact PrefSat.bot_app pos fs f _ (not_mem_of_elem_false hunif)
      | app g ps =>
        cases hwellP with | app hlenP hpsP =>
          simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif
          have hfg : f = g := hunif.1.1
          have hlen : ts.length = ps.length := hunif.1.2
          subst hfg
          have hlist := (prefUnifiesListB_iff ts ps).mp hunif.2
          have hchild_ex : forall i (hi1 : i < ts.length) (hi2 : i < ps.length),
              Exists fun u : Term F W =>
                u.WellArity ar /\ TermMatches ts[i] u /\ PrefSat ps[i] u := by
            intro i hi1 hi2
            have hlini : TermIsLinear ts[i] := by
              have hsplit : forall (xs : List (Term F Pos)) a,
                  Membership.mem xs a -> (xs.flatMap Term.varList).Nodup -> a.varList.Nodup := by
                intro xs a hm hn
                induction xs with
                | nil => cases hm
                | cons b bs ihb =>
                  simp only [List.flatMap_cons, List.nodup_append] at hn
                  cases hm with | head => exact hn.1 | tail _ hm2 => exact ihb hm2 hn.2.1
              exact hsplit ts ts[i] (List.getElem_mem hi1) hnd
            exact ih ts[i] (List.getElem_mem hi1) hlini (htsL ts[i] (List.getElem_mem hi1))
              (hpsP ps[i] (List.getElem_mem hi2)) (hlist.2 i hi1 hi2)
          -- Extract witness term list `ws` by induction on `ts` and `ps`.
          have hws : Exists fun ws : List (Term F W) =>
              ws.length = ts.length /\
              (forall u, Membership.mem ws u -> u.WellArity ar) /\
              ListRel PrefSat ps ws /\
              (forall i (hi1 : i < ts.length) (hi2 : i < ws.length),
                TermMatches ts[i] ws[i]) := by
            have helper : forall (as : List (Term F Pos)) (bs : List (PrefTerm F)),
                as.length = bs.length ->
                (forall i (hi1 : i < as.length) (hi2 : i < bs.length),
                  Exists fun u : Term F W => u.WellArity ar /\ TermMatches as[i] u /\ PrefSat bs[i] u) ->
                Exists fun ws : List (Term F W) =>
                  ws.length = as.length /\
                  (forall u, Membership.mem ws u -> u.WellArity ar) /\
                  ListRel PrefSat bs ws /\
                  (forall i (hi1 : i < as.length) (hi2 : i < ws.length),
                    TermMatches as[i] ws[i]) := by
              intro as bs hlen_ab hch
              induction as generalizing bs with
              | nil =>
                cases bs with
                | nil => exact Exists.intro [] (And.intro rfl (And.intro (fun _ h => by cases h)
                    (And.intro ListRel.nil (fun _ hi => by cases hi))))
                | cons _ _ => cases hlen_ab
              | cons a0 as0 iha =>
                cases bs with
                | nil => cases hlen_ab
                | cons b0 bs0 =>
                  have hw0 := hch 0 (by simp) (by simp)
                  cases hw0 with | intro w0_t hw0_spec =>
                    have hrest := iha bs0 (by simpa using hlen_ab)
                      (fun i hi1 hi2 => hch (i + 1) (by simp [hi1]) (by simp [hi2]))
                    cases hrest with | intro ws_t hws_spec =>
                      refine Exists.intro (w0_t :: ws_t) (And.intro (by simp [hws_spec.1])
                        (And.intro ?_ (And.intro (ListRel.cons hw0_spec.2.2 hws_spec.2.2.1) ?_)))
                      . intro u hu
                        cases hu with | head => exact hw0_spec.1 | tail _ hm => exact hws_spec.2.1 u hm
                      . intro i hi1 hi2
                        cases i with
                        | zero => exact hw0_spec.2.1
                        | succ k => exact hws_spec.2.2.2 k (by simp at hi1; omega) (by simp at hi2; omega)
            exact helper ts ps hlen hchild_ex
          cases hws with | intro ws hws_spec =>
            refine Exists.intro (.app f ws) (And.intro ?_ (And.intro ?_ ?_))
            . exact Term.WellArity.app (by rw [hws_spec.1, hlenL]) hws_spec.2.1
            . cases termSubstTo_list_combine (.app f ws) ts ws hnd hws_spec.1.symm
                  hws_spec.2.2.2 with | intro sigma hmap =>
                exact Exists.intro sigma (by simp [termSubstTo, hmap])
            . exact PrefSat.app f ps ws hws_spec.2.2.1

/-- Monotonicity of `prefUnifiesB` under replacing a `.var` leaf in `pref`. -/
theorem prefUnifiesB_replace_mono {F : Type} [DecidableEq F]
    {ell : Term F Pos} {pref u : PrefTerm F} {pos vp : Pos}
    (hvar : prefSubterm? pref pos = some (.var vp))
    (hunif : prefUnifiesB ell (prefReplace pref pos u) = true) :
    prefUnifiesB ell pref = true := by
  induction pos generalizing ell pref with
  | nil =>
    cases hvar
    cases ell with
    | var _ => simp [prefUnifiesB]
    | app _ _ => simp [prefUnifiesB]
  | cons i pos ih =>
    cases pref with
    | var _ => cases hvar
    | bot _ _ => cases hvar
    | app f ps =>
      simp only [prefSubterm?] at hvar
      cases hc : getChild1? ps i with
      | none => rw [hc] at hvar; cases hvar
      | some c =>
        rw [hc] at hvar
        cases ell with
        | var _ => simp [prefUnifiesB]
        | app g ts =>
          simp only [prefReplace] at hunif
          rw [hc] at hunif
          dsimp only at hunif
          simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif |-
          have hfg : g = f := hunif.1.1
          have hlen : ts.length = (setChild1 ps i (prefReplace c pos u)).length := hunif.1.2
          rw [length_setChild1] at hlen
          refine And.intro (And.intro hfg hlen) ?_
          have hlist := (prefUnifiesListB_iff ts (setChild1 ps i (prefReplace c pos u))).mp hunif.2
          refine (prefUnifiesListB_iff ts ps).mpr (And.intro hlen (fun k hk1 hk2 => ?_))
          have hmem := hlist.2 k hk1 (by rw [length_setChild1]; exact hk2)
          by_cases heq : k + 1 = i
          . rw [<- heq] at hmem hc
            have hset : (setChild1 ps (k + 1) (prefReplace c pos u))[k]'(by
                rw [length_setChild1]; exact hk2) = prefReplace c pos u := by
              simp [setChild1]
            have hps : ps[k] = c := by
              simp only [getChild1?, List.getElem?_eq_getElem hk2] at hc
              exact Option.some.inj hc
            rw [hset] at hmem
            rw [hps]
            exact ih hvar hmem
          . have hset : (setChild1 ps i (prefReplace c pos u))[k]'(by
                rw [length_setChild1]; exact hk2) = ps[k] := by
              cases i with
              | zero => cases hc
              | succ m =>
                have hkm : Not (m = k) := fun e => heq (congrArg Nat.succ e.symm)
                simp [setChild1, List.getElem_set_ne hkm]
            rw [hset] at hmem
            exact hmem

/-- Matching completeness at final prefix: if `ell` is linear well-arity, `pref` is well-arity,
`PrefSat pref t`, `prefUnifiesB ell pref = true`, and `ell` has no function symbol at any
variable position or `.bot` position of `pref`, then `TermMatches ell t`. -/
theorem matches_of_prefSat_of_no_fun_unobs {F W : Type} [DecidableEq F] {ar : F -> Nat}
    {ell : Term F Pos} {pref : PrefTerm F} {t : Term F W}
    (hlin : TermIsLinear ell) (hwellL : ell.WellArity ar)
    (hwellP : PrefTerm.WellArity ar pref) (hwellT : t.WellArity ar)
    (hsat : PrefSat pref t) (hunif : prefUnifiesB ell pref = true)
    (hnoFun : forall p, Membership.mem (prefFringe pref) p -> termHeadFun? ell p = none)
    (hbotNone : forall p q fs, prefSubterm? pref p = some (.bot q fs) ->
      termHeadFun? ell p = none) :
    TermMatches ell t := by
  induction ell using Term.ind generalizing pref t with
  | hvar x => exact Exists.intro (fun _ => t) (by simp [termSubstTo])
  | happ f ts ih =>
    cases pref with
    | var vp =>
      have hbad := hnoFun [] (by simp [prefFringe])
      simp [termHeadFun?, termSubterm?] at hbad
    | bot q fs =>
      have hbad := hbotNone [] q fs rfl
      simp [termHeadFun?, termSubterm?] at hbad
    | app g ps =>
      cases hsat with
      | app _ _ ws hrel =>
        cases hwellL with | app hlenL htsL =>
          cases hwellP with | app hlenP hpsP =>
            cases hwellT with | app hlenT hwsT =>
                simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif
                have hfg : f = g := hunif.1.1
                subst hfg
                have hlen_tw : ts.length = ws.length := by rw [hlenL, hlenT]
                have hlen_tp : ts.length = ps.length := hunif.1.2
                have hlist := (prefUnifiesListB_iff ts ps).mp hunif.2
                have hnd : (ts.flatMap Term.varList).Nodup := by
                  simpa [TermIsLinear, Term.varList_app] using hlin
                have hchild : forall i (hi1 : i < ts.length) (hi2 : i < ws.length),
                    TermMatches ts[i] ws[i] := by
                  intro i hi1 hi2
                  have hip : i < ps.length := by omega
                  have hlini : TermIsLinear ts[i] := by
                    have hsplit : forall (xs : List (Term F Pos)) a,
                        Membership.mem xs a -> (xs.flatMap Term.varList).Nodup ->
                        a.varList.Nodup := by
                      intro xs a hm hn
                      induction xs with
                      | nil => cases hm
                      | cons b bs ihb =>
                        simp only [List.flatMap_cons, List.nodup_append] at hn
                        cases hm with | head => exact hn.1 | tail _ hm2 => exact ihb hm2 hn.2.1
                    exact hsplit ts ts[i] (List.getElem_mem hi1) hnd
                  have hsat_i : PrefSat ps[i] ws[i] :=
                    ListRel.getChild1? hrel (i := i + 1)
                      (by simp only [getChild1?, List.getElem?_eq_getElem hip])
                      (by simp only [getChild1?, List.getElem?_eq_getElem hi2])
                  refine ih ts[i] (List.getElem_mem hi1) hlini (htsL ts[i] (List.getElem_mem hi1))
                    (hpsP ps[i] (List.getElem_mem hip)) (hwsT ws[i] (List.getElem_mem hi2))
                    hsat_i (hlist.2 i hi1 hip) ?_ ?_
                  . intro p hp
                    have hfull := hnoFun ((i + 1) :: p) ((mem_prefFringe_iff (.app f ps) ((i + 1) :: p)).mpr (by
                      cases (mem_prefFringe_iff ps[i] p).mp hp with | intro q hq =>
                        refine Exists.intro q ?_
                        simp only [prefSubterm?, getChild1?, List.getElem?_eq_getElem hip]
                        exact hq))
                    simp only [termHeadFun?, termSubterm?, getChild1?, List.getElem?_eq_getElem hi1] at hfull
                    exact hfull
                  . intro p q fs hp
                    have hfull := hbotNone ((i + 1) :: p) q fs (by
                      simp only [prefSubterm?, getChild1?, List.getElem?_eq_getElem hip]; exact hp)
                    simp only [termHeadFun?, termSubterm?, getChild1?, List.getElem?_eq_getElem hi1] at hfull
                    exact hfull
                cases termSubstTo_list_combine (.app f ws) ts ws hnd hlen_tw hchild with
                | intro sigma hmap =>
                  exact Exists.intro sigma (by simp [termSubstTo, hmap])

/-- Same ancestor/parallel `.var` witness lemma for `prefUnifiesB ell pref = true`: if `pref[p]`
is defined (`isSome = true`), then either `ell[p]` is defined or `ell` has a variable at some
strict prefix `p' < p`. -/
theorem exists_var_prefix_of_prefUnifies_defined {F : Type} [DecidableEq F]
    {ell : Term F Pos} {pref : PrefTerm F} {p : Pos}
    (hunif : prefUnifiesB ell pref = true) (hdef : (prefSubterm? pref p).isSome = true) :
    (termSubterm? ell p).isSome = true \/
      Exists fun p' : Pos => Exists fun x : Pos =>
        Pos.strictPrefix p' p /\ termSubterm? ell p' = some (.var x) := by
  induction p generalizing ell pref with
  | nil => exact Or.inl rfl
  | cons i p ih =>
    cases ell with
    | var x =>
      refine Or.inr (Exists.intro [] (Exists.intro x (And.intro ?_ rfl)))
      exact And.intro (Exists.intro (i :: p) rfl) (fun h => by cases h)
    | app f ts =>
      cases pref with
      | var _ => simp [prefSubterm?] at hdef
      | bot _ _ => simp [prefSubterm?] at hdef
      | app g ps =>
        simp only [prefUnifiesB, Bool.and_eq_true, beq_iff_eq] at hunif
        have hlen := hunif.1.2
        have hlist := (prefUnifiesListB_iff ts ps).mp hunif.2
        simp only [prefSubterm?] at hdef
        cases hc : getChild1? ps i with
        | none => rw [hc] at hdef; cases hdef
        | some c =>
          rw [hc] at hdef
          have hb := bounds_of_getChild1?_eq_some hc
          have hb1 := hb.1
          have hb2 := hb.2
          cases getChild1?_of_bounds (xs := ts) hb1 (by omega) with | intro t_c htc =>
          have hik : i - 1 < ts.length /\ i - 1 < ps.length := by omega
          have ht_eq : ts[i - 1] = t_c := by
            cases i with
            | zero => omega
            | succ m =>
              rw [getChild1?, List.getElem?_eq_getElem (by omega : m < ts.length)] at htc
              exact Option.some.inj htc
          have hp_eq : ps[i - 1] = c := by
            cases i with
            | zero => omega
            | succ m =>
              rw [getChild1?, List.getElem?_eq_getElem (by omega : m < ps.length)] at hc
              exact Option.some.inj hc
          have hunif_c : prefUnifiesB t_c c = true := by
            rw [<- ht_eq, <- hp_eq]; exact hlist.2 (i - 1) hik.1 hik.2
          simp only [termSubterm?]
          rw [htc]
          cases ih hunif_c hdef with
          | inl hs => exact Or.inl hs
          | inr hpre =>
            cases hpre with | intro p' rest =>
              cases rest with | intro x hpx =>
                cases hpx with | intro hstr hvar =>
                  refine Or.inr (Exists.intro (i :: p') (Exists.intro x (And.intro ?_ (by
                    simp only [termSubterm?, htc]; exact hvar))))
                  cases hstr with | intro hpr hne =>
                    cases hpr with | intro r hr =>
                      exact And.intro (Exists.intro r (by simp [hr]))
                        (fun he => hne (List.cons.inj he).2)

/-! ## Section 4: Consistency Classes, Partitions, and `renameTerm` (Def. 4.1-4.2, Lem. 4.3-4.4) -/

/-- A consistency class is a finite list of positions constrained to hold equal subterms. -/
abbrev ConClass : Type := List Pos

/-- A consistency partition is a finite list of consistency classes. -/
abbrev ConPartition : Type := List ConClass

/-- Two defined subterms at `p` and `q` in `t` are syntactically equal (`t[p] = t[q]`). -/
def termSubtermEq {F W : Type} (t : Term F W) (p q : Pos) : Prop :=
  Exists fun u : Term F W => termSubterm? t p = some u /\ termSubterm? t q = some u

/-- Decidable Boolean check for `termSubtermEq t p q`. -/
def termSubtermEqB {F W : Type} [DecidableEq F] [DecidableEq W]
    (t : Term F W) (p q : Pos) : Bool :=
  match termSubterm? t p, termSubterm? t q with
  | some u, some v => u == v
  | _, _ => false

/-- `termSubtermEqB t p q = true` holds if and only if `termSubtermEq t p q`. -/
theorem termSubtermEqB_iff {F W : Type} [DecidableEq F] [DecidableEq W]
    (t : Term F W) (p q : Pos) : termSubtermEqB t p q = true <-> termSubtermEq t p q := by
  unfold termSubtermEqB termSubtermEq
  cases hp : termSubterm? t p with
  | none =>
    constructor
    . intro h; cases h
    . intro h; cases h with | intro u hu => cases hu.1
  | some u =>
    cases hq : termSubterm? t q with
    | none =>
      constructor
      . intro h; cases h
      . intro h; cases h with | intro w hw => cases hw.2
    | some v =>
      simp only [beq_iff_eq]
      constructor
      . intro heq; subst heq; exact Exists.intro u (And.intro rfl rfl)
      . intro h; cases h with | intro w hw => cases hw.1; cases hw.2; rfl

/-- Term `t` is consistent with respect to class `C` (`Def. 4.1`): all distinct `p, q` in `C`
satisfy `t[p] = t[q]`. -/
def ConsistentClass {F W : Type} (t : Term F W) (C : ConClass) : Prop :=
  forall p q : Pos, Membership.mem C p -> Membership.mem C q -> Not (p = q) ->
    termSubtermEq t p q

/-- Term `t` is consistent with respect to partition `P` iff consistent w.r.t. each `C in P`. -/
def ConsistentPartition {F W : Type} (t : Term F W) (P : ConPartition) : Prop :=
  forall C : ConClass, Membership.mem P C -> ConsistentClass t C

/-- Collect all pairs `{p, q}` (`p != q`) formed from elements of a single class `C`. -/
def classPairs (C : ConClass) : List PosPair :=
  dedupList (C.flatMap (fun p => C.filterMap (fun q => mkPosPair? p q)))

/-- Collect all unique position pairs occurring in a consistency partition `P`. -/
def partitionPairs (P : ConPartition) : List PosPair :=
  dedupList (P.flatMap classPairs)

/-- Membership in `classPairs C` iff `pr` pairs two distinct positions of `C`. -/
theorem mem_classPairs_iff {C : ConClass} {pr : PosPair} :
    Membership.mem (classPairs C) pr <->
      Membership.mem C pr.fst /\ Membership.mem C pr.snd := by
  unfold classPairs
  rw [mem_dedupList, List.mem_flatMap]
  constructor
  . intro h
    cases h with | intro p hp =>
      rw [List.mem_filterMap] at hp
      cases hp.2 with | intro q hq =>
        cases mkPosPair?_mem_iff hq.2 with
        | inl he => rw [he.1, he.2]; exact And.intro hp.1 hq.1
        | inr he => rw [he.1, he.2]; exact And.intro hq.1 hp.1
  . intro h
    refine Exists.intro pr.fst (And.intro h.1 ?_)
    rw [List.mem_filterMap]
    refine Exists.intro pr.snd (And.intro h.2 ?_)
    exact (mkPosPair?_eq_some_iff).mpr (Or.inl (And.intro rfl rfl))

/-- Membership in `partitionPairs P` iff `pr` lies in some class of `P`. -/
theorem mem_partitionPairs_iff {P : ConPartition} {pr : PosPair} :
    Membership.mem (partitionPairs P) pr <->
      Exists fun C => Membership.mem P C /\ Membership.mem C pr.fst /\ Membership.mem C pr.snd := by
  unfold partitionPairs
  rw [mem_dedupList, List.mem_flatMap]
  constructor
  . intro h
    cases h with | intro C hC =>
      exact Exists.intro C (And.intro hC.1 (mem_classPairs_iff.mp hC.2))
  . intro h
    cases h with | intro C hC =>
      exact Exists.intro C (And.intro hC.1 (mem_classPairs_iff.mpr hC.2))

/-- `ConsistentPartition t P` holds iff `t` satisfies every pair in `partitionPairs P`. -/
theorem consistentPartition_iff_forall_pair {F W : Type} (t : Term F W) (P : ConPartition) :
    ConsistentPartition t P <->
      forall pr : PosPair, Membership.mem (partitionPairs P) pr -> termSubtermEq t pr.fst pr.snd := by
  constructor
  . intro hcon pr hpr
    cases mem_partitionPairs_iff.mp hpr with | intro C hC =>
      exact hcon C hC.1 pr.fst pr.snd hC.2.1 hC.2.2 pr.fst_ne_snd
  . intro hpair C hCP p q hp hq hne
    cases mkPosPair?_of_ne hne with | intro pr hpr =>
    have hm := mem_partitionPairs_iff.mpr (Exists.intro C (And.intro hCP (by
      cases mkPosPair?_mem_iff hpr with
      | inl h => rw [h.1, h.2]; exact And.intro hp hq
      | inr h => rw [h.1, h.2]; exact And.intro hq hp)))
    have hsat := hpair pr hm
    cases mkPosPair?_mem_iff hpr with
    | inl h => rw [<- h.1, <- h.2]; exact hsat
    | inr h =>
      rw [<- h.1, <- h.2]
      cases hsat with | intro u hu => exact Exists.intro u (And.intro hu.2 hu.1)

/-- Decidable Boolean consistency checker `isConsistentB t P`. -/
def isConsistentB {F W : Type} [DecidableEq F] [DecidableEq W]
    (t : Term F W) (P : ConPartition) : Bool :=
  (partitionPairs P).all (fun pr => termSubtermEqB t pr.fst pr.snd)

/-- `isConsistentB t P = true` holds if and only if `ConsistentPartition t P`. -/
theorem isConsistentB_iff {F W : Type} [DecidableEq F] [DecidableEq W]
    (t : Term F W) (P : ConPartition) :
    isConsistentB t P = true <-> ConsistentPartition t P := by
  unfold isConsistentB
  rw [List.all_eq_true]
  simp only [termSubtermEqB_iff]
  exact (consistentPartition_iff_forall_pair t P).symm

/-- `rename1 t base` (`Def. 4.2`): replaces every variable occurrence at relative position `p`
with the position variable `.var (base ++ p)`. -/
def rename1 {F V : Type} : Term F V -> Pos -> Term F Pos
  | .var _, p => .var p
  | .app f ts, p => .app f (rename1List ts p 1)
where
  -- Child-list helper for `rename1`.
  rename1List : List (Term F V) -> Pos -> Nat -> List (Term F Pos)
    | [], _, _ => []
    | t :: ts, p, idx => rename1 t (p ++ [idx]) :: rename1List ts p (idx + 1)

/-- Length of `rename1List` matches input list length. -/
theorem length_rename1List {F V : Type} (ts : List (Term F V)) (p : Pos) (idx : Nat) :
    (rename1.rename1List ts p idx).length = ts.length := by
  induction ts generalizing idx with
  | nil => rfl
  | cons _ _ ih => simp [rename1.rename1List, ih (idx + 1)]

/-- `getChild1?` on `rename1List`. -/
theorem getChild1?_rename1List {F V : Type} (ts : List (Term F V)) (base : Pos) (idx i : Nat) :
    getChild1? (rename1.rename1List ts base idx) i =
      (getChild1? ts i).map (fun c => rename1 c (base ++ [idx + i - 1])) := by
  induction ts generalizing idx i with
  | nil => cases i <;> rfl
  | cons t ts ih =>
    cases i with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        simp only [rename1.rename1List, getChild1?, List.getElem?_cons_zero, Option.map_some]
        have heq : idx + 1 - 1 = idx := by omega
        rw [heq]
      | succ m =>
        simp only [rename1.rename1List, getChild1?, List.getElem?_cons_succ]
        have h1 := ih (idx + 1) (m + 1)
        simp only [getChild1?] at h1
        have heq : (idx + 1) + (m + 1) - 1 = idx + (m + 1 + 1) - 1 := by omega
        rw [h1, heq]

/-- `rename1` produces a position-annotated term relative to `base`. -/
theorem rename1_isPosAnnotatedAt {F V : Type} (t : Term F V) (base : Pos) :
    IsPosAnnotatedAt base (rename1 t base) := by
  induction t using Term.ind generalizing base with
  | hvar _ =>
    intro p x hp
    cases p with
    | nil => cases hp; simp
    | cons _ _ => cases hp
  | happ f ts ih =>
    intro p x hp
    cases p with
    | nil => cases hp
    | cons i p' =>
      simp only [rename1, termSubterm?, getChild1?_rename1List] at hp
      cases hc : getChild1? ts i with
      | none => rw [hc] at hp; cases hp
      | some c =>
        rw [hc] at hp
        simp only [Option.map_some] at hp
        have hi : 1 <= i := (bounds_of_getChild1?_eq_some hc).1
        have hadd : 1 + i - 1 = i := by omega
        rw [hadd] at hp
        have hsub := ih c (mem_of_getChild1?_eq_some hc) (base ++ [i]) p' x hp
        simpa [List.append_assoc] using hsub

/-- `rename1 t []` is position-annotated (`IsPosAnnotated`). -/
theorem rename1_isPosAnnotated {F V : Type} (t : Term F V) : IsPosAnnotated (rename1 t []) :=
  rename1_isPosAnnotatedAt t []

/-- `rename1 t base` preserves `TermEqModVar`. -/
theorem rename1_eqModVar {F V : Type} (t : Term F V) (base : Pos) :
    TermEqModVar t (rename1 t base) := by
  induction t using Term.ind generalizing base with
  | hvar x => exact TermEqModVar.var x base
  | happ f ts ih =>
    refine TermEqModVar.app ?_
    have gen : forall (us : List (Term F V)) (idx : Nat),
        (forall u, Membership.mem us u -> forall b, TermEqModVar u (rename1 u b)) ->
        ListRel TermEqModVar us (rename1.rename1List us base idx) := by
      intro us idx hus
      induction us generalizing idx with
      | nil => exact ListRel.nil
      | cons u us ihu =>
        exact ListRel.cons (hus u (by simp) (base ++ [idx]))
          (ihu (idx + 1) (fun v hv => hus v (by simp [hv])))
    exact gen ts 1 ih

/-- `rename1` preserves `WellArity`. -/
theorem rename1_wellArity {F V : Type} {ar : F -> Nat} {t : Term F V} (base : Pos)
    (ht : t.WellArity ar) : (rename1 t base).WellArity ar := by
  induction t using Term.ind generalizing base with
  | hvar _ => exact Term.WellArity.var base
  | happ f ts ih =>
    cases ht with | app hlen hts =>
      refine Term.WellArity.app (by simp only [length_rename1List, hlen]) ?_
      have gen : forall (us : List (Term F V)) (idx : Nat),
          (forall u, Membership.mem us u -> forall b, u.WellArity ar -> (rename1 u b).WellArity ar) ->
          (forall u, Membership.mem us u -> u.WellArity ar) ->
          forall w, Membership.mem (rename1.rename1List us base idx) w -> w.WellArity ar := by
        intro us idx hih hu w hw
        induction us generalizing idx with
        | nil => cases hw
        | cons u us ihu =>
          cases hw with
          | head => exact hih u (by simp) (base ++ [idx]) (hu u (by simp))
          | tail _ hm =>
            exact ihu (idx + 1) (fun v hv => hih v (by simp [hv]))
              (fun v hv => hu v (by simp [hv])) hm
      exact gen ts 1 ih hts

/-- `rename1` preserves `TermIsPattern`. -/
theorem rename1_isPattern {F V : Type} {t : Term F V} (base : Pos) (hp : TermIsPattern t) :
    TermIsPattern (rename1 t base) := by
  cases t with
  | var _ => cases hp
  | app _ _ => rfl

/-- Exact correspondence between variable subterms of `t` and `rename1 t base`. -/
theorem termSubterm?_rename1_var_iff {F V : Type} (t : Term F V) (base p : Pos) :
    (Exists fun y => termSubterm? t p = some (.var y)) <->
      termSubterm? (rename1 t base) p = some (.var (base ++ p)) := by
  induction p generalizing t base with
  | nil =>
    cases t with
    | var y => simp [rename1, termSubterm?]
    | app f ts =>
      simp only [rename1, termSubterm?]
      constructor
      . intro h; cases h with | intro _ hy => cases hy
      . intro h; cases h
  | cons i p ih =>
    cases t with
    | var y =>
      simp only [rename1, termSubterm?]
      constructor
      . intro h; cases h with | intro _ hy => cases hy
      . intro h; cases h
    | app f ts =>
      simp only [rename1, termSubterm?, getChild1?_rename1List]
      cases hc : getChild1? ts i with
      | none =>
        simp only [Option.map_none]
        constructor
        . intro h; cases h with | intro _ hy => cases hy
        . intro h; cases h
      | some c =>
        simp only [Option.map_some]
        have hi : 1 <= i := (bounds_of_getChild1?_eq_some hc).1
        have hadd : 1 + i - 1 = i := by omega
        rw [hadd]
        simpa [List.append_assoc] using ih c (base ++ [i])

/-- All positions in `t` where variable `x` occurs. -/
def varPositions {F V : Type} [DecidableEq V] (t : Term F V) (x : V) : ConClass :=
  (termFringe t).filter (fun p =>
    match termSubterm? t p with
    | some (.var y) => y == x
    | _ => false)

/-- Membership in `varPositions t x` holds iff `t[p] = some (.var x)`. -/
theorem mem_varPositions_iff {F V : Type} [DecidableEq V] (t : Term F V) (x : V) (p : Pos) :
    Membership.mem (varPositions t x) p <-> termSubterm? t p = some (.var x) := by
  unfold varPositions
  rw [List.mem_filter, mem_termFringe_iff]
  constructor
  . intro h
    cases h.1 with | intro y hy =>
      rw [hy] at h
      simp only [beq_iff_eq] at h
      rw [h.2] at hy
      exact hy
  . intro hp
    refine And.intro (Exists.intro x hp) ?_
    rw [hp]
    simp

/-- Consistency partition extracted from `t` (`Def. 4.2`). -/
def renamePartition {F V : Type} [DecidableEq V] (t : Term F V) : ConPartition :=
  (dedupList t.varList).map (varPositions t)

/-- `renameTerm t` (`Def. 4.2`): pairs `rename1 t []` with `renamePartition t`. -/
def renameTerm {F V : Type} [DecidableEq V] (t : Term F V) : Prod (Term F Pos) ConPartition :=
  (rename1 t [], renamePartition t)

/-- Helper: every `x` appearing at some position `p` belongs to `t.varList`. -/
theorem mem_varList_of_termSubterm?_var {F V : Type} {t : Term F V} {p : Pos} {x : V}
    (h : termSubterm? t p = some (.var x)) : Membership.mem t.varList x := by
  induction p generalizing t with
  | nil => cases h; simp only [Term.varList_var, List.mem_singleton]
  | cons i p ih =>
    cases t with
    | var _ => cases h
    | app f ts =>
      simp only [termSubterm?] at h
      cases hc : getChild1? ts i with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        simp only [Term.varList_app, List.mem_flatMap]
        exact Exists.intro c (And.intro (mem_of_getChild1?_eq_some hc) (ih h))

/-- Helper: substitution transfer between `rename1 t base` and `t`. -/
theorem substTo_rename1_eq_of_agree {F V W : Type} {t : Term F V} {base : Pos}
    {sigma : V -> Term F W} {tau : Pos -> Term F W}
    (h : forall p x, termSubterm? t p = some (.var x) -> tau (base ++ p) = sigma x) :
    termSubstTo tau (rename1 t base) = termSubstTo sigma t := by
  induction t using Term.ind generalizing base with
  | hvar x =>
    have heq := h [] x rfl
    simp only [List.append_nil] at heq
    simp [rename1, termSubstTo, heq]
  | happ f ts ih =>
    simp only [rename1, termSubstTo, Term.app.injEq, true_and]
    have gen : forall (us : List (Term F V)) (idx : Nat),
        (forall u, Membership.mem us u -> forall b,
          (forall p x, termSubterm? u p = some (.var x) -> tau (b ++ p) = sigma x) ->
          termSubstTo tau (rename1 u b) = termSubstTo sigma u) ->
        (forall u, Membership.mem us u -> forall k,
          getChild1? us k = some u ->
          forall p x, termSubterm? u p = some (.var x) ->
          tau (base ++ [idx + k - 1] ++ p) = sigma x) ->
        (rename1.rename1List us base idx).map (termSubstTo tau) = us.map (termSubstTo sigma) := by
      intro us idx hih hu
      induction us generalizing idx with
      | nil => rfl
      | cons u us ihu =>
        simp only [rename1.rename1List, List.map_cons, List.cons.injEq]
        constructor
        . refine hih u (by simp) (base ++ [idx]) (fun p x hsub => ?_)
          have h1 := hu u (by simp) 1 rfl p x hsub
          have hidx : idx + 1 - 1 = idx := by omega
          rw [hidx] at h1
          simpa [List.append_assoc] using h1
        . refine ihu (idx + 1) (fun v hv => hih v (by simp [hv])) (fun v hv k hk p x hsub => ?_)
          have hk' : getChild1? (u :: us) (k + 1) = some v := by
            cases k with
            | zero => cases hk
            | succ m => exact hk
          have h1 := hu v (by simp [hv]) (k + 1) hk' p x hsub
          have hk1 : 1 <= k := (bounds_of_getChild1?_eq_some hk).1
          have hidx : idx + (k + 1) - 1 = (idx + 1) + k - 1 := by omega
          rw [hidx] at h1
          exact h1
    refine gen ts 1 ih (fun u hu k hk p x hsub => ?_)
    have hk1 : 1 <= k := (bounds_of_getChild1?_eq_some hk).1
    have hidx : 1 + k - 1 = k := by omega
    rw [hidx]
    simpa [List.append_assoc] using h (k :: p) x (by simp only [termSubterm?, hk]; exact hsub)

/-- Lemma 4.3 (`lem4_3_rename`): properties of `renameTerm t = (t', P)`.
1. `TermEqModVar t t'`,
2. `IsPosAnnotated t'` (hence `t'[p] = .var p` for all `p in fringe t`),
3. For every `u`, `TermMatches t u <-> TermMatches t' u /\ ConsistentPartition u P`. -/
theorem lem4_3_rename {F V W : Type} [DecidableEq V] (t : Term F V) :
    let rp := renameTerm t
    TermEqModVar t rp.1 /\
    IsPosAnnotated rp.1 /\
    (forall p x, termSubterm? t p = some (.var x) -> termSubterm? rp.1 p = some (.var p)) /\
    (forall u : Term F W,
      TermMatches t u <-> TermMatches rp.1 u /\ ConsistentPartition u rp.2) := by
  dsimp only [renameTerm]
  refine And.intro (rename1_eqModVar t []) (And.intro (rename1_isPosAnnotated t)
    (And.intro ?_ ?_))
  . intro p x hx
    exact (termSubterm?_rename1_var_iff t [] p).mp (Exists.intro x hx)
  . intro u
    constructor
    . intro hmatch
      cases hmatch with | intro sigma hsig =>
        subst hsig
        constructor
        . refine Exists.intro (fun p =>
            match termSubterm? (termSubstTo sigma t) p with
            | some s => s
            | none => termSubstTo sigma t) ?_
          refine substTo_rename1_eq_of_agree (fun p x hsub => ?_)
          simp only [List.nil_append]
          have hsub_u := termSubterm?_substTo_append_of_var (q := []) sigma hsub
          simp only [List.append_nil] at hsub_u
          rw [hsub_u]
          rfl
        . intro C hCP p q hp hq _
          simp only [renamePartition, List.mem_map, mem_dedupList] at hCP
          cases hCP with | intro x hx =>
            rw [<- hx.2] at hp hq
            have htp := (mem_varPositions_iff t x p).mp hp
            have htq := (mem_varPositions_iff t x q).mp hq
            have hup := termSubterm?_substTo_append_of_var (q := []) sigma htp
            have huq := termSubterm?_substTo_append_of_var (q := []) sigma htq
            simp only [List.append_nil] at hup huq
            exact Exists.intro (sigma x) (And.intro hup huq)
    . intro hboth
      cases hboth with | intro hm' hcon =>
        cases hm' with | intro tau htau =>
          subst htau
          let sigma : V -> Term F W := fun x =>
            match varPositions t x with
            | p0 :: _ => tau p0
            | [] => termSubstTo tau (rename1 t [])
          refine Exists.intro sigma ?_
          refine (substTo_rename1_eq_of_agree (base := []) (sigma := sigma) (tau := tau) ?_).symm
          intro p x htp
          simp only [List.nil_append]
          have hmem_p : Membership.mem (varPositions t x) p :=
            (mem_varPositions_iff t x p).mpr htp
          have hx_var : Membership.mem t.varList x := mem_varList_of_termSubterm?_var htp
          have hC_mem : Membership.mem (renamePartition t) (varPositions t x) := by
            simp only [renamePartition, List.mem_map, mem_dedupList]
            exact Exists.intro x (And.intro hx_var rfl)
          dsimp only [sigma]
          cases hvp : varPositions t x with
          | nil => rw [hvp] at hmem_p; cases hmem_p
          | cons p0 rest =>
            have hp0 : Membership.mem (varPositions t x) p0 := by rw [hvp]; simp
            have htp0 : termSubterm? t p0 = some (.var x) :=
              (mem_varPositions_iff t x p0).mp hp0
            by_cases heq : p = p0
            . rw [heq]
            . have heq_u : termSubtermEq (termSubstTo tau (rename1 t [])) p p0 :=
                hcon (varPositions t x) hC_mem p p0 hmem_p hp0 heq
              have hrp := (termSubterm?_rename1_var_iff t [] p).mp (Exists.intro x htp)
              have hrp0 := (termSubterm?_rename1_var_iff t [] p0).mp (Exists.intro x htp0)
              simp only [List.nil_append] at hrp hrp0
              have hup := termSubterm?_substTo_append_of_var (q := []) tau hrp
              have hup0 := termSubterm?_substTo_append_of_var (q := []) tau hrp0
              simp only [List.append_nil] at hup hup0
              cases heq_u with | intro w hw =>
              have hw1 := hw.1
              have hw2 := hw.2
              rw [hup] at hw1
              rw [hup0] at hw2
              simp only [termSubterm?] at hw1 hw2
              exact Option.some.inj (hw1.trans hw2.symm)

/-- Indexed pattern `(ell, idx)`. -/
abbrev IndexedPattern (F V I : Type) : Type := Prod (Term F V) I

/-- Renamed indexed pattern `((ell', P), idx)` produced by `renameIndexed`. -/
abbrev RenamedPattern (F I : Type) : Type := Prod (Prod (Term F Pos) ConPartition) I

/-- Rename an indexed pattern family while preserving indices (`Sec. 4.1`). -/
def renameIndexed {F V I : Type} [DecidableEq V]
    (L : List (IndexedPattern F V I)) : List (RenamedPattern F I) :=
  L.map (fun pr => (renameTerm pr.1, pr.2))

/-- Two-phase non-linear matching (`Lem. 4.4`) combining a linear matcher with `isConsistentB`. -/
def twoPhaseMatch {F V W I : Type} [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (linearMatch : List (Prod (Term F Pos) I) -> Term F W -> List (Prod (Term F Pos) I))
    (L : List (IndexedPattern F V I)) (t : Term F W) : List (IndexedPattern F V I) :=
  let Lr := renameIndexed L
  let linMatches := linearMatch (Lr.map (fun r => (r.1.1, r.2))) t
  L.filter (fun pr =>
    Lr.any (fun r =>
      (r.2 == pr.2) &&
      (r.1.1 == rename1 pr.1 []) &&
      linMatches.any (fun m => m.2 == r.2 && m.1 == r.1.1) &&
      isConsistentB t r.1.2))

/-- Lemma 4.4 (`lem4_4_consistency_check`): if `linearMatch` is a sound and complete
indexed linear matching function, then `twoPhaseMatch linearMatch L` is a matching function
for non-linear indexed patterns `L` (under unique indices in `L`). -/
theorem lem4_4_consistency_check {F V W I : Type}
    [DecidableEq F] [DecidableEq V] [DecidableEq W] [DecidableEq I]
    (linearMatch : List (Prod (Term F Pos) I) -> Term F W -> List (Prod (Term F Pos) I))
    (hlin_spec : forall Llin : List (Prod (Term F Pos) I),
      IsIndexedMatchingFn Llin (linearMatch Llin))
    (L : List (IndexedPattern F V I))
    (huniq : forall p q : IndexedPattern F V I,
      Membership.mem L p -> Membership.mem L q -> p.2 = q.2 -> p = q) :
    IsIndexedMatchingFn L (twoPhaseMatch linearMatch L) := by
  intro t pr
  simp only [twoPhaseMatch, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  . intro h
    refine And.intro h.1 ?_
    cases h.2 with | intro r hr =>
      cases hr with | intro hr_mem hr_cond =>
        simp only [renameIndexed, List.mem_map] at hr_mem
        cases hr_mem with | intro pr0 hpr0 =>
          have hidx : pr0.2 = pr.2 := by rw [<- hpr0.2] at hr_cond; exact hr_cond.1.1.1
          have hpeq : pr0 = pr := huniq pr0 pr hpr0.1 h.1 hidx
          subst hpeq
          have hsub : r = (renameTerm pr0.1, pr0.2) := hpr0.2.symm
          subst hsub
          cases hr_cond.1.2 with | intro m hm =>
            have hspec := (hlin_spec _ t m).mp hm.1
            have hmatch' : TermMatches (renameTerm pr0.1).1 t := by
              rw [<- hm.2.2]; exact hspec.2
            have hcon : ConsistentPartition t (renameTerm pr0.1).2 :=
              (isConsistentB_iff t _).mp hr_cond.2
            exact ((lem4_3_rename pr0.1).2.2.2 t).mpr (And.intro hmatch' hcon)
  . intro h
    refine And.intro h.1 ?_
    have hlem := ((lem4_3_rename pr.1).2.2.2 t).mp h.2
    refine Exists.intro (renameTerm pr.1, pr.2) (And.intro ?_ ?_)
    . simp only [renameIndexed, List.mem_map]
      exact Exists.intro pr (And.intro h.1 rfl)
    . refine And.intro (And.intro (And.intro rfl rfl) ?_) ?_
      . refine Exists.intro ((renameTerm pr.1).1, pr.2) (And.intro ?_ (And.intro rfl rfl))
        refine (hlin_spec _ t ((renameTerm pr.1).1, pr.2)).mpr (And.intro ?_ hlem.1)
        simp only [List.mem_map, renameIndexed]
        exact Exists.intro (renameTerm pr.1, pr.2)
          (And.intro (Exists.intro pr (And.intro h.1 rfl)) rfl)
      . exact (isConsistentB_iff t _).mpr hlem.2

end PNP.ErkensLaveaux21
