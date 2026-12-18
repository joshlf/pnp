/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20ReplacementLemmasCore

/-!
# Influencing Consequences, Equalizing Schemes, and Suffix Congruence (Praveen 2020)

Formalizes Sections 4.1-4.2 and Appendices C.1-C.2 of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Equalizing Schemes Foundation (`Definition 13`):**
   - `FiniteIndex`, `ClassSystem` (`classSystemOfFiniteIndex`, `classSystem_repOf_eq_iff`),
     and `equivF_infl_bound`.
   - Constructive `EqualizingScheme` (`exists_equalizingScheme`), equalized prefix helper
     (`EqualizingScheme.eqWord`), `eqWord_equivF`, `eqWord_ifl_getElem`,
     `canon0_not_mem_ifl`, and `eqWord_aifl_eq_of_equivF`.
2. **Equalized Middle-Output Transfer & Influencing-Value SSRT (`Lemma 47`, `Construction 14`,
   `Lemma 12`):**
   - `lemma47_equivF_eqWord_fOutMid` (with `WithoutDataPeeking`).
   - `IflState`, `ssrtIfl` (`Construction 14`), `ssrtIfl_step_spec`, and `lemma12_ssrtIfl`.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 3: Equalizing Schemes and `S_{ifl}` (`Definition 13`, `Construction 14`, `Lemmas 12, 47`) -/

section EqualizingAndIflSSRT

/-- A relation `Rel` on `alpha` has finite index if a finite list of representatives covers all
    elements of `alpha`. -/
def FiniteIndex {alpha : Type} (Rel : alpha -> alpha -> Prop) : Prop :=
  Exists fun reps : List alpha => forall x : alpha, Exists fun r : alpha => LMem r reps /\ Rel x r

/-- Canonical finite class-representative structure for a finite-index equivalence relation. -/
structure ClassSystem {alpha : Type} (Rel : alpha -> alpha -> Prop) where
  -- Canonical list of pairwise-inequivalent class representatives.
  reps : List alpha
  -- Distinctness of `reps`.
  reps_nodup : reps.Nodup
  -- Nonemptiness of `reps`.
  nonempty : 0 < reps.length
  -- Distinct indices in `reps` are inequivalent under `Rel`.
  pairwise_ne : forall i j : Fin reps.length, Rel (reps[i]) (reps[j]) -> i = j
  -- Total representative index map.
  repOf : alpha -> Fin reps.length
  -- Every element is equivalent to its chosen representative.
  repOf_spec : forall x : alpha, Rel x (reps[repOf x])

/-- For an equivalence relation, `repOf` equality characterizes `Rel` equivalence. -/
theorem classSystem_repOf_eq_iff {alpha : Type} {Rel : alpha -> alpha -> Prop}
    (heqv : Equivalence Rel) (C : ClassSystem Rel) (x y : alpha) :
    C.repOf x = C.repOf y <-> Rel x y := by
  constructor
  . intro h
    have hx := C.repOf_spec x
    have hy := C.repOf_spec y
    have hrep : C.reps[C.repOf x] = C.reps[C.repOf y] := congrArg (fun k => C.reps[k]) h
    rw [hrep] at hx
    exact heqv.trans hx (heqv.symm hy)
  . intro h
    have hx := C.repOf_spec x
    have hy := C.repOf_spec y
    exact C.pairwise_ne (C.repOf x) (C.repOf y) (heqv.trans (heqv.symm hx) (heqv.trans h hy))

-- Helper: filter a representative list down to pairwise `Rel`-inequivalent elements.
private noncomputable def distinctMod {alpha : Type} (Rel : alpha -> alpha -> Prop) :
    List alpha -> List alpha
  | [] => []
  | x :: xs =>
      let rest := distinctMod Rel xs
      if @decide (Exists fun r => LMem r rest /\ Rel x r) (Classical.propDecidable _) then
        rest
      else
        x :: rest

/-- Helper: `distinctMod` preserves coverage up to equivalence. -/
private theorem distinctMod_covers {alpha : Type} {Rel : alpha -> alpha -> Prop}
    (heqv : Equivalence Rel) (xs : List alpha) (x : alpha)
    (hx : Exists fun r => LMem r xs /\ Rel x r) :
    Exists fun r => LMem r (distinctMod Rel xs) /\ Rel x r := by
  induction xs with
  | nil => cases hx with | intro r hr => cases hr.1
  | cons a xs ih =>
      simp only [distinctMod]
      cases hx with | intro r hr =>
      cases List.mem_cons.mp hr.1 with
      | inl hEq =>
          rw [hEq] at hr
          by_cases hcov : Exists fun s => LMem s (distinctMod Rel xs) /\ Rel a s
          . simp only [@decide_eq_true _ (Classical.propDecidable _) hcov, ite_true]
            cases hcov with | intro s hs =>
            exact Exists.intro s (And.intro hs.1 (heqv.trans hr.2 hs.2))
          . simp only [@decide_eq_false _ (Classical.propDecidable _) hcov, Bool.false_eq_true, ite_false]
            exact Exists.intro a (And.intro (List.mem_cons_self ..) hr.2)
      | inr hMem =>
          have hrec := ih (Exists.intro r (And.intro hMem hr.2))
          by_cases hcov : Exists fun s => LMem s (distinctMod Rel xs) /\ Rel a s
          . simp only [@decide_eq_true _ (Classical.propDecidable _) hcov, ite_true]
            exact hrec
          . simp only [@decide_eq_false _ (Classical.propDecidable _) hcov, Bool.false_eq_true, ite_false]
            cases hrec with | intro s hs =>
            exact Exists.intro s (And.intro (List.mem_cons_of_mem _ hs.1) hs.2)

/-- Helper: `distinctMod` skips `a` when an equivalent element already appears in `distinctMod Rel xs`. -/
private theorem distinctMod_cons_pos {alpha : Type} (Rel : alpha -> alpha -> Prop) (a : alpha)
    (xs : List alpha) (h : Exists fun r => LMem r (distinctMod Rel xs) /\ Rel a r) :
    distinctMod Rel (a :: xs) = distinctMod Rel xs := by
  dsimp only [distinctMod]
  have hd : @decide (Exists fun r => LMem r (distinctMod Rel xs) /\ Rel a r)
      (Classical.propDecidable _) = true := by
    rw [@decide_eq_true _ (Classical.propDecidable _) h]
  rw [hd]; rfl

/-- Helper: `distinctMod` retains `a` when no equivalent element appears in `distinctMod Rel xs`. -/
private theorem distinctMod_cons_neg {alpha : Type} (Rel : alpha -> alpha -> Prop) (a : alpha)
    (xs : List alpha) (h : Not (Exists fun r => LMem r (distinctMod Rel xs) /\ Rel a r)) :
    distinctMod Rel (a :: xs) = a :: distinctMod Rel xs := by
  dsimp only [distinctMod]
  have hd : @decide (Exists fun r => LMem r (distinctMod Rel xs) /\ Rel a r)
      (Classical.propDecidable _) = false := by
    rw [@decide_eq_false _ (Classical.propDecidable _) h]
  rw [hd]; rfl

/-- Helper: elements of `distinctMod Rel xs` at distinct indices are inequivalent under `Rel`. -/
private theorem distinctMod_pairwise_nat {alpha : Type} {Rel : alpha -> alpha -> Prop}
    (heqv : Equivalence Rel) (xs : List alpha) :
    forall (i j : Nat) (hi : i < (distinctMod Rel xs).length) (hj : j < (distinctMod Rel xs).length),
      Rel ((distinctMod Rel xs)[i]'hi) ((distinctMod Rel xs)[j]'hj) -> i = j := by
  induction xs with
  | nil => intro i _ hi; cases hi
  | cons a xs ih =>
      by_cases hcov : Exists fun s => LMem s (distinctMod Rel xs) /\ Rel a s
      . have hdef := distinctMod_cons_pos Rel a xs hcov
        intro i j hi hj hrel
        have hi' : i < (distinctMod Rel xs).length := by rw [<- hdef]; exact hi
        have hj' : j < (distinctMod Rel xs).length := by rw [<- hdef]; exact hj
        have hrel' : Rel ((distinctMod Rel xs)[i]'hi') ((distinctMod Rel xs)[j]'hj') := by
          simp only [hdef] at hrel; exact hrel
        exact ih i j hi' hj' hrel'
      . have hdef := distinctMod_cons_neg Rel a xs hcov
        intro i j hi hj hrel
        have hi0 : i < (a :: distinctMod Rel xs).length := by rw [<- hdef]; exact hi
        have hj0 : j < (a :: distinctMod Rel xs).length := by rw [<- hdef]; exact hj
        have hrel0 : Rel ((a :: distinctMod Rel xs)[i]'hi0) ((a :: distinctMod Rel xs)[j]'hj0) := by
          simp only [hdef] at hrel; exact hrel
        cases i with
        | zero =>
            cases j with
            | zero => rfl
            | succ j' =>
                exfalso; apply hcov
                have hj' : j' < (distinctMod Rel xs).length := Nat.lt_of_succ_lt_succ hj0
                exact Exists.intro ((distinctMod Rel xs)[j']'hj')
                  (And.intro (List.getElem_mem hj') hrel0)
        | succ i' =>
            cases j with
            | zero =>
                exfalso; apply hcov
                have hi' : i' < (distinctMod Rel xs).length := Nat.lt_of_succ_lt_succ hi0
                exact Exists.intro ((distinctMod Rel xs)[i']'hi')
                  (And.intro (List.getElem_mem hi') (heqv.symm hrel0))
            | succ j' =>
                have hi' : i' < (distinctMod Rel xs).length := Nat.lt_of_succ_lt_succ hi0
                have hj' : j' < (distinctMod Rel xs).length := Nat.lt_of_succ_lt_succ hj0
                exact congrArg Nat.succ (ih i' j' hi' hj' hrel0)

/-- Helper: elements of `distinctMod Rel xs` are pairwise inequivalent under `Rel`. -/
private theorem distinctMod_pairwise {alpha : Type} {Rel : alpha -> alpha -> Prop}
    (heqv : Equivalence Rel) (xs : List alpha) :
    forall i j : Fin (distinctMod Rel xs).length,
      Rel ((distinctMod Rel xs)[i]) ((distinctMod Rel xs)[j]) -> i = j := fun i j hrel =>
  Fin.ext (distinctMod_pairwise_nat heqv xs i.val j.val i.isLt j.isLt hrel)

/-- Helper: `distinctMod Rel xs` has no duplicates when `Rel` is reflexive. -/
private theorem distinctMod_nodup {alpha : Type} {Rel : alpha -> alpha -> Prop}
    (heqv : Equivalence Rel) (xs : List alpha) : (distinctMod Rel xs).Nodup := by
  induction xs with
  | nil => simp [distinctMod]
  | cons a xs ih =>
      by_cases hcov : Exists fun s => LMem s (distinctMod Rel xs) /\ Rel a s
      . rw [distinctMod_cons_pos Rel a xs hcov]
        exact ih
      . rw [distinctMod_cons_neg Rel a xs hcov]
        refine List.nodup_cons.mpr (And.intro ?_ ih)
        intro hm
        exact hcov (Exists.intro a (And.intro hm (heqv.refl a)))

-- Helper: index of the first element in `rs` related to `x` by `Rel`.
private noncomputable def findRepIdx {alpha : Type} (Rel : alpha -> alpha -> Prop) (x : alpha) :
    List alpha -> Nat
  | [] => 0
  | r :: rs =>
      if @decide (Rel x r) (Classical.propDecidable _) then 0
      else findRepIdx Rel x rs + 1

/-- Helper: `findRepIdx` returns a valid index whose representative is `Rel`-related to `x`. -/
private theorem findRepIdx_spec {alpha : Type} {Rel : alpha -> alpha -> Prop}
    (x : alpha) (rs : List alpha) (h : Exists fun r => LMem r rs /\ Rel x r) :
    Exists fun hi : findRepIdx Rel x rs < rs.length => Rel x (rs[findRepIdx Rel x rs]'hi) := by
  induction rs with
  | nil => cases h with | intro r hr => cases hr.1
  | cons r rs ih =>
      by_cases hxr : Rel x r
      . have hdef : findRepIdx Rel x (r :: rs) = 0 := by
          dsimp only [findRepIdx]
          have hd : @decide (Rel x r) (Classical.propDecidable _) = true := by
            rw [@decide_eq_true _ (Classical.propDecidable _) hxr]
          rw [hd]; rfl
        have hlt : findRepIdx Rel x (r :: rs) < (r :: rs).length := by
          rw [hdef]; exact Nat.zero_lt_succ _
        refine Exists.intro hlt ?_
        have hget : (r :: rs)[findRepIdx Rel x (r :: rs)]'hlt = r := by
          simp [hdef]
        rw [hget]; exact hxr
      . have hdef : findRepIdx Rel x (r :: rs) = findRepIdx Rel x rs + 1 := by
          dsimp only [findRepIdx]
          have hd : @decide (Rel x r) (Classical.propDecidable _) = false := by
            rw [@decide_eq_false _ (Classical.propDecidable _) hxr]
          rw [hd]; rfl
        have htail : Exists fun s => LMem s rs /\ Rel x s := by
          cases h with | intro s hs =>
          cases List.mem_cons.mp hs.1 with
          | inl heq => rw [heq] at hs; exact absurd hs.2 hxr
          | inr hm => exact Exists.intro s (And.intro hm hs.2)
        cases ih htail with | intro hk hrk =>
        have hlt : findRepIdx Rel x (r :: rs) < (r :: rs).length := by
          rw [hdef]; exact Nat.succ_lt_succ hk
        refine Exists.intro hlt ?_
        have hget : (r :: rs)[findRepIdx Rel x (r :: rs)]'hlt = rs[findRepIdx Rel x rs]'hk := by
          simp [hdef]
        rw [hget]; exact hrk

/-- Helper: any list containing a member has positive length. -/
private theorem length_pos_of_lmem {alpha : Type} {a : alpha} :
    forall {xs : List alpha}, LMem a xs -> 0 < xs.length
  | _ :: _, _ => Nat.zero_lt_succ _

/-- Construct a `ClassSystem` from any `FiniteIndex` equivalence relation on an inhabited type. -/
noncomputable def classSystemOfFiniteIndex {alpha : Type} {Rel : alpha -> alpha -> Prop}
    [Inhabited alpha] (heqv : Equivalence Rel) (hfin : FiniteIndex Rel) : ClassSystem Rel :=
  let raw := Classical.choose hfin
  let hraw := Classical.choose_spec hfin
  let reps := distinctMod Rel raw
  have hcov : forall x : alpha, Exists fun r => LMem r reps /\ Rel x r := fun x =>
    distinctMod_covers heqv raw x (hraw x)
  have hne : 0 < reps.length := by
    cases hcov default with | intro r hr =>
    exact length_pos_of_lmem hr.1
  { reps := reps
    reps_nodup := distinctMod_nodup heqv raw
    nonempty := hne
    pairwise_ne := distinctMod_pairwise heqv raw
    repOf := fun x => Fin.mk (findRepIdx Rel x reps) (findRepIdx_spec x reps (hcov x)).1
    repOf_spec := fun x => (findRepIdx_spec x reps (hcov x)).2 }

/-- Maximum helper over a list of naturals. -/
def listMaxNat (xs : List Nat) : Nat := xs.foldl Nat.max 0

/-- Helper: `foldl Nat.max` never drops below its initial accumulator. -/
private theorem foldl_max_ge_init (xs : List Nat) (acc : Nat) :
    acc <= xs.foldl Nat.max acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons b bs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left acc b) (ih (Nat.max acc b))

/-- Every element of `xs` is at most `xs.foldl Nat.max acc`. -/
theorem le_foldl_max (xs : List Nat) (acc x : Nat) (hx : LMem x xs) :
    x <= xs.foldl Nat.max acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons a as ih =>
      simp only [List.foldl_cons]
      cases List.mem_cons.mp hx with
      | inl heq =>
          rw [heq]
          exact Nat.le_trans (Nat.le_max_right acc a) (foldl_max_ge_init as (Nat.max acc a))
      | inr hm => exact ih (Nat.max acc a) hm

/-- Uniform upper bound on the number of `f`-influencing values across all prefixes, derived from
    a finite `EquivF` class system. -/
theorem equivF_infl_bound {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (C : ClassSystem (EquivF f)) :
    let maxInfl := listMaxNat (C.reps.map (fun w => (ifl f w).length))
    forall u : Dataword Sigma D, (ifl f u).length <= maxInfl := by
  intro maxInfl u
  have heq := C.repOf_spec u
  cases heq with | intro pi hpi =>
  have hlen : (ifl f u).length = (ifl f (C.reps[C.repOf u])).length := by
    rw [<- map_fst_aifl f u, <- hpi.2.1, map_fst_aifl, ifl_perm hinv, List.length_map]
  rw [hlen]
  exact le_foldl_max _ 0 _ (List.mem_map.mpr (Exists.intro (C.reps[C.repOf u])
    (And.intro (List.getElem_mem _) rfl)))

/-- `Definition 13` (Equalizing scheme): assigns a canonical injective sequence `canon : Nat -> D`
    (with `canon 0` reserved as `delta_0` for fresh extensions) and a permutation `perm u` sending
    `u`'s `i`-th influencing value to `canon (i + 1)`. -/
structure EqualizingScheme {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) where
  -- Canonical injective data sequence (`canon 0 = delta_0`, `canon (i+1)` for `ifl[i]`).
  canon : Nat -> D
  -- Injectivity of `canon`.
  canon_inj : forall i j : Nat, canon i = canon j -> i = j
  -- Equalizing permutation for any prefix `u`.
  perm : Dataword Sigma D -> DataPerm D
  -- `perm u` aligns `(ifl f u)[i]` with `canon (i + 1)`.
  perm_ifl : forall (u : Dataword Sigma D) (i : Nat) (hi : i < (ifl f u).length),
    (perm u).toFun ((ifl f u)[i]'hi) = canon (i + 1)

/-- The equalized data word produced by `E` on `u`. -/
def EqualizingScheme.eqWord {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (E : EqualizingScheme f) (u : Dataword Sigma D) :
    Dataword Sigma D :=
  permWord (E.perm u) u

-- Helper: prefix list `[freshStream 0, ..., freshStream (n - 1)]`.
private noncomputable def freshPrefix {D : Type} [Infinite D] : Nat -> List D
  | 0 => []
  | n + 1 => freshPrefix n ++ [Infinite.fresh (freshPrefix n)]

-- Constructive infinite injective stream over `[Infinite D]`.
private noncomputable def freshStream {D : Type} [Infinite D] (n : Nat) : D :=
  Infinite.fresh (freshPrefix n)

/-- Helper: every earlier `freshStream i` appears in `freshPrefix j`. -/
private theorem mem_freshPrefix_of_lt {D : Type} [Infinite D] {i j : Nat} (hij : i < j) :
    LMem (freshStream (D := D) i) (freshPrefix j) := by
  induction j with
  | zero => cases hij
  | succ k ih =>
      simp only [freshPrefix, LMem, List.mem_append, List.mem_singleton]
      by_cases hlt : i < k
      . exact Or.inl (ih hlt)
      . have heq : i = k := Nat.le_antisymm (Nat.lt_succ_iff.mp hij) (Nat.not_lt.mp hlt)
        rw [heq]; exact Or.inr rfl

/-- `freshStream` never collides at smaller indices. -/
private theorem freshStream_lt_ne {D : Type} [Infinite D] {i j : Nat} (hij : i < j) :
    Not (freshStream (D := D) i = freshStream j) := by
  intro heq
  have hnot := Infinite.fresh_not_mem (freshPrefix (D := D) j)
  apply hnot
  change LMem (freshStream (D := D) j) (freshPrefix j)
  rw [<- heq]
  exact mem_freshPrefix_of_lt hij

/-- `freshStream` is injective. -/
private theorem freshStream_inj {D : Type} [Infinite D] (i j : Nat)
    (heq : freshStream (D := D) i = freshStream j) : i = j := by
  by_cases hlt : i < j
  . exact absurd heq (freshStream_lt_ne hlt)
  . by_cases hgt : j < i
    . exact absurd heq.symm (freshStream_lt_ne hgt)
    . omega

/-- Helper: an injective map preserves `List.Nodup`. -/
private theorem nodup_map_of_inj {alpha beta : Type} (g : alpha -> beta)
    (hinj : forall x y, g x = g y -> x = y) :
    forall xs : List alpha, xs.Nodup -> (xs.map g).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hxs := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro ?_ (nodup_map_of_inj g hinj xs hxs.2))
      intro hm
      cases List.mem_map.mp hm with | intro y hy =>
      exact hxs.1 (by rw [<- hinj y x hy.2]; exact hy.1)

/-- Constructive existence of an `EqualizingScheme` for any transduction over an infinite domain. -/
theorem exists_equalizingScheme {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    (f : Transduction Sigma Gamma D) : Nonempty (EqualizingScheme f) := by
  refine Nonempty.intro ?_
  have hperm : forall u : Dataword Sigma D, Exists fun pi : DataPerm D =>
      forall (i : Nat) (hi : i < (ifl f u).length),
        pi.toFun ((ifl f u)[i]'hi) = freshStream (i + 1) := by
    intro u
    let g : Nat -> D := fun i => freshStream (D := D) (i + 1)
    let ys := (List.range (ifl f u).length).map g
    have hginj : forall i j, g i = g j -> i = j := fun i j heq =>
      Nat.succ_inj.mp (freshStream_inj (i + 1) (j + 1) heq)
    have hnd_y : ys.Nodup := nodup_map_of_inj g hginj (List.range (ifl f u).length) List.nodup_range
    have hlen : (ifl f u).length = ys.length := by simp [ys]
    cases DataPerm.extendBij (ifl f u) ys (nodup_ifl f u) hnd_y hlen with | intro pi hpi =>
    refine Exists.intro pi (fun i hi => ?_)
    cases hpi.1 i hi with | intro hy heq =>
    have hy' : i < ys.length := by rw [<- hlen]; exact hi
    simpa [ys, g] using heq
  exact
    { canon := freshStream
      canon_inj := freshStream_inj
      perm := fun u => Classical.choose (hperm u)
      perm_ifl := fun u => Classical.choose_spec (hperm u) }

/-- `E.eqWord u` is `EquivF`-equivalent to `u`. -/
theorem eqWord_equivF {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (E : EqualizingScheme f) (u : Dataword Sigma D) :
    EquivF f (E.eqWord u) u :=
  equivF_perm f (E.perm u) u

/-- The influencing values of `E.eqWord u` are given directly by `E.canon (i + 1)`. -/
theorem eqWord_ifl_getElem {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (E : EqualizingScheme f) (u : Dataword Sigma D)
    (i : Nat) (hi : i < (ifl f (E.eqWord u)).length) :
    (ifl f (E.eqWord u))[i]'hi = E.canon (i + 1) := by
  have hi' : i < ((ifl f u).map (E.perm u).toFun).length := by
    simpa [EqualizingScheme.eqWord, ifl_perm hinv] using hi
  have hi0 : i < (ifl f u).length := by simpa using hi'
  have h1 : (ifl f (E.eqWord u))[i]'hi = ((ifl f u).map (E.perm u).toFun)[i]'hi' := by
    congr 1; exact ifl_perm hinv (E.perm u) u
  rw [h1, List.getElem_map]
  exact E.perm_ifl u i hi0

/-- `E.canon 0` never appears as an `f`-influencing value of any equalized prefix `E.eqWord u`. -/
theorem canon0_not_mem_ifl {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (E : EqualizingScheme f) (u : Dataword Sigma D) :
    Not (LMem (E.canon 0) (ifl f (E.eqWord u))) := by
  intro hm
  cases List.getElem_of_mem hm with | intro i hi =>
  have heq := (eqWord_ifl_getElem hinv E u i hi.1).symm.trans hi.2
  have h0 := E.canon_inj (i + 1) 0 heq
  cases h0

/-- For equalized `EquivF`-equivalent words, `aifl` lists agree identically. -/
theorem eqWord_aifl_eq_of_equivF {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (E : EqualizingScheme f) {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2) :
    aifl f (E.eqWord u1) = aifl f (E.eqWord u2) := by
  have heq' : EquivF f (E.eqWord u1) (E.eqWord u2) :=
    equivF_trans hinv (eqWord_equivF f E u1)
      (equivF_trans hinv heq (equivF_symm hinv (eqWord_equivF f E u2)))
  cases heq' with | intro pi hpi =>
  have hfix : forall d, LMem d (ifl f (E.eqWord u2)) -> pi.toFun d = d := by
    intro d hmem2
    cases List.getElem_of_mem hmem2 with | intro i hi =>
    have hlen : (ifl f (E.eqWord u2)).length = (ifl f (E.eqWord u1)).length := by
      rw [<- map_fst_aifl f (E.eqWord u1), <- hpi.2.1, map_fst_aifl, ifl_perm hinv, List.length_map]
    have hi1 : i < (ifl f (E.eqWord u1)).length := by rw [<- hlen]; exact hi.1
    have hpi_ifl : (ifl f (E.eqWord u2)).map pi.toFun = ifl f (E.eqWord u1) := by
      rw [<- ifl_perm hinv, <- map_fst_aifl f (permWord pi (E.eqWord u2)), hpi.2.1, map_fst_aifl]
    have hpi_i : ((ifl f (E.eqWord u2)).map pi.toFun)[i]'(by simpa using hi.1) =
        (ifl f (E.eqWord u1))[i]'hi1 := by
      congr 1
    rw [List.getElem_map, hi.2, eqWord_ifl_getElem hinv E u1 i hi1] at hpi_i
    rw [hpi_i, <- hi.2, eqWord_ifl_getElem hinv E u2 i hi.1]
  have hpi_aifl : permAifl pi (aifl f (E.eqWord u2)) = aifl f (E.eqWord u2) := by
    unfold permAifl aifl
    rw [List.map_map]
    refine List.map_congr_left (fun d hd => Prod.ext (hfix d hd) rfl)
  rw [<- lemma39_aifl_perm hinv pi (E.eqWord u2), hpi.2.1] at hpi_aifl
  exact hpi_aifl

/-- Helper: `ifl` lists agree identically on equalized `EquivF`-equivalent words. -/
theorem eqWord_ifl_eq_of_equivF {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (E : EqualizingScheme f) {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2) :
    ifl f (E.eqWord u1) = ifl f (E.eqWord u2) := by
  rw [<- map_fst_aifl f (E.eqWord u1), <- map_fst_aifl f (E.eqWord u2),
    eqWord_aifl_eq_of_equivF hinv E heq]

/-- Helper: any `f`-influencing value of `u` occurs in `ifl f u`. -/
theorem mem_ifl_of_influencing {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {u : Dataword Sigma D} {d : D} (hd : Influencing f d u) : LMem d (ifl f u) := by
  rw [mem_ifl_iff]
  refine And.intro ?_ hd
  rcases hd with hm | hv
  . exact memorable_mem_dataVals hm
  . exact lemma40_vulnerable_mem hinv hn hv

/-- Lemma 47: for permutation-invariant `f` without data peeking, `u1 ~_f u2` implies
    `f(E(u1)(u1)_bar | v | w_bar) = f_z(E(u2)(u2)_bar | v | w_bar)` where `z = |u1| - |u2|`. -/
theorem lemma47_equivF_eqWord_fOutMid {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) {u1 u2 : Dataword Sigma D} (heq : EquivF f u1 u2)
    (v w : Dataword Sigma D) :
    fOutMid f (E.eqWord u1) v w =
      fOutMidz f ((u1.length : Int) - (u2.length : Int)) (E.eqWord u2) v w := by
  have heq' : EquivF f (E.eqWord u1) (E.eqWord u2) :=
    equivF_trans hinv (eqWord_equivF f E u1)
      (equivF_trans hinv heq (equivF_symm hinv (eqWord_equivF f E u2)))
  cases heq' with | intro pi hpi =>
  have hfix : forall d, Influencing f d (E.eqWord u2) -> pi.toFun d = d := by
    intro d hd
    have hmem := mem_ifl_of_influencing hinv hn hd
    cases List.getElem_of_mem hmem with | intro i hi =>
    have hlen : (ifl f (E.eqWord u2)).length = (ifl f (E.eqWord u1)).length := by
      rw [eqWord_ifl_eq_of_equivF hinv E heq]
    have hi1 : i < (ifl f (E.eqWord u1)).length := by rw [<- hlen]; exact hi.1
    have hpi_ifl : (ifl f (E.eqWord u2)).map pi.toFun = ifl f (E.eqWord u1) := by
      rw [<- ifl_perm hinv, <- map_fst_aifl f (permWord pi (E.eqWord u2)), hpi.2.1, map_fst_aifl]
    have hpi_i : ((ifl f (E.eqWord u2)).map pi.toFun)[i]'(by simpa using hi.1) =
        (ifl f (E.eqWord u1))[i]'hi1 := by
      congr 1
    rw [List.getElem_map, hi.2, eqWord_ifl_getElem hinv E u1 i hi1] at hpi_i
    rw [hpi_i, <- hi.2, eqWord_ifl_getElem hinv E u2 i hi.1]
  have h41 := (lemma41_perm_non_infl hinv hn hfix).1 (v ++ w)
  have hlen1 : (E.eqWord u1).length = u1.length := permWord_length (E.perm u1) u1
  have hlen2 : (E.eqWord u2).length = u2.length := permWord_length (E.perm u2) u2
  have hL : fOutL f (E.eqWord u1) (v ++ w) =
      fOutLz f (((E.eqWord u1).length : Int) - ((E.eqWord u2).length : Int))
        (E.eqWord u2) (v ++ w) := by
    rw [<- hpi.1 (v ++ w)]
    unfold fOutLz
    rw [h41]
  have hmid := lemma43_part1 f hL
  simpa only [fOutMidz, hlen1, hlen2] using hmid

/-- Helper: in any deterministic `SSRT`, any transition in `S.transitions` matching
    `(q, sym, d, regVal)` is uniquely selected by `findTransition`. -/
theorem findTransition_eq_some_of_mem {Sigma Gamma : Type} [DecidableEq Sigma]
    (S : SSRT Sigma Gamma) {D : Type} [DecidableEq D]
    {t : SSRTTransition Sigma Gamma S.Q S.R S.X} (ht : LMem t S.transitions)
    {q : S.Q} {sym : Sigma} {d : D} {regVal : S.R -> Option D}
    (hsrc : t.src = q) (hsym : t.sym = sym) (hg : evalGuard d regVal t.guard = true) :
    findTransition S.transitions q sym d regVal = some t := by
  cases List.getElem_of_mem ht with | intro i hi =>
  have hsome : (findTransition S.transitions q sym d regVal).isSome := by
    by_cases hnone : findTransition S.transitions q sym d regVal = none
    . exfalso
      have hall := List.find?_eq_none.mp hnone t ht
      simp only [hsrc, hsym, beq_self_eq_true, hg, Bool.and_self] at hall
      exact absurd trivial hall
    . exact Option.isSome_iff_ne_none.mpr hnone
  cases hf : findTransition S.transitions q sym d regVal with
  | none => rw [hf] at hsome; cases hsome
  | some t' =>
      have hspec := findTransition_mem_iff hf
      cases List.getElem_of_mem hspec.1 with | intro j hj =>
      have hij : i = j := by
        by_cases heq : i = j
        . exact heq
        . exfalso
          refine S.deterministic D i j hi.1 hj.1 (by simp [heq])
            (by rw [hi.2, hj.2, hsrc, hspec.2.1])
            (by rw [hi.2, hj.2, hsym, hspec.2.2.1])
            d regVal (And.intro (by rw [hi.2]; exact hg) (by rw [hj.2]; exact hspec.2.2.2))
      subst hij
      rw [<- hi.2, <- hj.2]

/-- Helper: mapping a function injective on list elements preserves `Nodup`. -/
theorem nodup_map_of_inj_on {alpha beta : Type} (g : alpha -> beta) :
    forall xs : List alpha, xs.Nodup ->
      (forall x y, LMem x xs -> LMem y xs -> g x = g y -> x = y) ->
      (xs.map g).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
      have hnd' := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro ?_ (nodup_map_of_inj_on g xs hnd'.2
        (fun a b ha hb => hinj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))))
      intro hm
      cases List.mem_map.mp hm with | intro y hy =>
      exact hnd'.1 (by
        rw [<- hinj y x (List.mem_cons_of_mem _ hy.1) (List.mem_cons_self ..) hy.2]
        exact hy.1)

/-- Helper: `flatMap` over a `Nodup` list with pairwise disjoint `Nodup` segments is `Nodup`. -/
theorem nodup_flatMap_of_disjoint {alpha beta : Type} {xs : List alpha}
    {f : alpha -> List beta} (hnd : xs.Nodup)
    (hf : forall a, LMem a xs -> (f a).Nodup)
    (hdisj : forall a1 a2 b, LMem a1 xs -> LMem a2 xs -> Not (a1 = a2) ->
      LMem b (f a1) -> Not (LMem b (f a2))) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr (And.intro (hf a (List.mem_cons_self ..)) (And.intro ?_ ?_))
      . exact ih hnd'.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
          (fun a1 a2 b ha1 ha2 => hdisj a1 a2 b (List.mem_cons_of_mem _ ha1)
            (List.mem_cons_of_mem _ ha2))
      . intro b hb1 c hc2 heq
        subst heq
        simp only [List.mem_flatMap] at hc2
        cases hc2 with | intro a2 ha2 =>
        have hne : Not (a = a2) := fun heq => hnd'.1 (by rw [heq]; exact ha2.1)
        exact hdisj a a2 b (List.mem_cons_self ..) (List.mem_cons_of_mem _ ha2.1) hne hb1 ha2.2

/-- Helper: two distinct positions in `xs.flatMap f` sharing an outer-tag predicate `Same`
    must originate from the same element `a` in `xs` at distinct inner positions. -/
theorem flatMap_getElem_split {alpha beta : Type}
    (xs : List alpha) (f : alpha -> List beta) (Same : beta -> beta -> Prop)
    (hnd : xs.Nodup)
    (hsame : forall a1 a2 b1 b2, LMem a1 xs -> LMem a2 xs -> LMem b1 (f a1) -> LMem b2 (f a2) ->
      Same b1 b2 -> a1 = a2)
    {i j : Nat} (hi : i < (xs.flatMap f).length) (hj : j < (xs.flatMap f).length)
    (hne : Not (i = j))
    (hs : Same ((xs.flatMap f)[i]'hi) ((xs.flatMap f)[j]'hj)) :
    Exists fun a => LMem a xs /\ Exists fun i0 : Nat => Exists fun j0 : Nat =>
      Exists fun hi0 : i0 < (f a).length => Exists fun hj0 : j0 < (f a).length =>
        Not (i0 = j0) /\ (xs.flatMap f)[i]'hi = (f a)[i0]'hi0 /\
          (xs.flatMap f)[j]'hj = (f a)[j0]'hj0 := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      by_cases hi_a : i < (f a).length
      . by_cases hj_a : j < (f a).length
        . refine Exists.intro a (And.intro (List.mem_cons_self ..)
            (Exists.intro i (Exists.intro j (Exists.intro hi_a (Exists.intro hj_a
              (And.intro hne (And.intro ?_ ?_)))))))
          . simp [List.getElem_append_left hi_a]
          . simp [List.getElem_append_left hj_a]
        . exfalso
          have hj_tail : j - (f a).length < (xs.flatMap f).length := by
            simp only [List.flatMap_cons, List.length_append] at hj; omega
          have hmem_j := List.mem_flatMap.mp (List.getElem_mem hj_tail)
          cases hmem_j with | intro a2 ha2 =>
          have hget_i : ((a :: xs).flatMap f)[i]'hi = (f a)[i]'hi_a := by
            simp [List.getElem_append_left hi_a]
          have hget_j : ((a :: xs).flatMap f)[j]'hj = (xs.flatMap f)[j - (f a).length]'hj_tail := by
            simp [List.getElem_append_right (Nat.not_lt.mp hj_a)]
          rw [hget_i, hget_j] at hs
          have heqa := hsame a a2 ((f a)[i]'hi_a) ((xs.flatMap f)[j - (f a).length]'hj_tail)
            (List.mem_cons_self ..) (List.mem_cons_of_mem _ ha2.1)
            (List.getElem_mem hi_a) ha2.2 hs
          exact hnd'.1 (by rw [heqa]; exact ha2.1)
      . by_cases hj_a : j < (f a).length
        . exfalso
          have hi_tail : i - (f a).length < (xs.flatMap f).length := by
            simp only [List.flatMap_cons, List.length_append] at hi; omega
          have hmem_i := List.mem_flatMap.mp (List.getElem_mem hi_tail)
          cases hmem_i with | intro a1 ha1 =>
          have hget_i : ((a :: xs).flatMap f)[i]'hi = (xs.flatMap f)[i - (f a).length]'hi_tail := by
            simp [List.getElem_append_right (Nat.not_lt.mp hi_a)]
          have hget_j : ((a :: xs).flatMap f)[j]'hj = (f a)[j]'hj_a := by
            simp [List.getElem_append_left hj_a]
          rw [hget_i, hget_j] at hs
          have heqa := hsame a1 a ((xs.flatMap f)[i - (f a).length]'hi_tail) ((f a)[j]'hj_a)
            (List.mem_cons_of_mem _ ha1.1) (List.mem_cons_self ..)
            ha1.2 (List.getElem_mem hj_a) hs
          exact hnd'.1 (by rw [<- heqa]; exact ha1.1)
        . have hi_tail : i - (f a).length < (xs.flatMap f).length := by
            simp only [List.flatMap_cons, List.length_append] at hi; omega
          have hj_tail : j - (f a).length < (xs.flatMap f).length := by
            simp only [List.flatMap_cons, List.length_append] at hj; omega
          have hget_i : ((a :: xs).flatMap f)[i]'hi = (xs.flatMap f)[i - (f a).length]'hi_tail := by
            simp [List.getElem_append_right (Nat.not_lt.mp hi_a)]
          have hget_j : ((a :: xs).flatMap f)[j]'hj = (xs.flatMap f)[j - (f a).length]'hj_tail := by
            simp [List.getElem_append_right (Nat.not_lt.mp hj_a)]
          rw [hget_i, hget_j] at hs
          have hrec := ih hnd'.2
            (fun a1 a2 b1 b2 ha1 ha2 => hsame a1 a2 b1 b2
              (List.mem_cons_of_mem _ ha1) (List.mem_cons_of_mem _ ha2))
            hi_tail hj_tail (by omega) hs
          cases hrec with | intro ax hax =>
          cases hax.2 with | intro i0 hi0 =>
          cases hi0 with | intro j0 hj0 =>
          cases hj0 with | intro h0i h1j =>
          cases h1j with | intro h0j hres =>
          refine Exists.intro ax (And.intro (List.mem_cons_of_mem _ hax.1)
            (Exists.intro i0 (Exists.intro j0 (Exists.intro h0i (Exists.intro h0j
              (And.intro hres.1 (And.intro ?_ ?_)))))))
          . rw [hget_i]; exact hres.2.1
          . rw [hget_j]; exact hres.2.2

-- Helper: enumerate all duplicate-free `List (Fin I)` of length `n` together with proofs.
private def allNodupFinListsWithProof (I : Nat) :
    (n : Nat) -> List { xs : List (Fin I) // xs.length = n /\ xs.Nodup }
  | 0 => [Subtype.mk [] (And.intro rfl List.nodup_nil)]
  | n + 1 =>
      (allNodupFinListsWithProof I n).flatMap (fun st =>
        (List.finRange I).filterMap (fun r =>
          if h : memListB r st.val = true then none
          else some (Subtype.mk (r :: st.val) (And.intro (by simp [st.property.1])
            (List.nodup_cons.mpr (And.intro
              (fun hm => h ((memListB_eq_true_iff r st.val).mpr hm)) st.property.2))))))

/-- Helper: `allNodupFinListsWithProof I n` contains every `xs` of length `n` with `Nodup`. -/
private theorem mem_allNodupFinListsWithProof {I n : Nat} (xs : List (Fin I))
    (hlen : xs.length = n) (hnd : xs.Nodup) :
    LMem (Subtype.mk xs (And.intro hlen hnd)) (allNodupFinListsWithProof I n) := by
  induction n generalizing xs with
  | zero =>
      cases xs with
      | nil => simp [allNodupFinListsWithProof, LMem]
      | cons _ _ => cases hlen
  | succ n ih =>
      cases xs with
      | nil => cases hlen
      | cons r rest =>
          have hnd' := List.nodup_cons.mp hnd
          have hlen' : rest.length = n := by simp at hlen; exact hlen
          have hbase := ih rest hlen' hnd'.2
          simp only [allNodupFinListsWithProof, LMem, List.mem_flatMap, List.mem_filterMap]
          refine Exists.intro (Subtype.mk rest (And.intro hlen' hnd'.2)) (And.intro hbase ?_)
          refine Exists.intro r (And.intro (List.mem_finRange r) ?_)
          have hnot : Not (memListB r rest = true) := fun hm =>
            hnd'.1 ((memListB_eq_true_iff r rest).mp hm)
          simp [hnot]

-- Helper: `Nodup` implies injectivity of `getElem`.
private theorem getElem_inj_of_nodup {alpha : Type} {xs : List alpha} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              exfalso
              have heq' : x = xs[j]'(Nat.lt_of_succ_lt_succ hj) := heq
              exact hnd'.1 (by rw [heq']; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
      | succ i =>
          cases j with
          | zero =>
              exfalso
              have heq' : xs[i]'(Nat.lt_of_succ_lt_succ hi) = x := heq
              exact hnd'.1 (by rw [<- heq']; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
          | succ j =>
              exact congrArg Nat.succ (ih hnd'.2 (Nat.lt_of_succ_lt_succ hi)
                (Nat.lt_of_succ_lt_succ hj) heq)

/-- Helper: `allNodupFinListsWithProof I n` has no duplicates. -/
private theorem allNodupFinListsWithProof_nodup (I n : Nat) :
    (allNodupFinListsWithProof I n).Nodup := by
  induction n with
  | zero => simp [allNodupFinListsWithProof]
  | succ n ih =>
      simp only [allNodupFinListsWithProof]
      refine nodup_flatMap_of_disjoint ih (fun st _ => ?_) ?_
      . clear ih
        suffices h : forall rs : List (Fin I), rs.Nodup ->
            (rs.filterMap (fun r =>
              if h : memListB r st.val = true then none
              else some (Subtype.mk (r :: st.val) (And.intro
                (congrArg Nat.succ st.property.1)
                (List.nodup_cons.mpr (And.intro (fun hm =>
                  h ((memListB_eq_true_iff r st.val).mpr hm)) st.property.2)))))).Nodup from
          h (List.finRange I) (List.nodup_finRange I)
        intro rs hrs
        induction rs with
        | nil => exact List.nodup_nil
        | cons r rs ihr =>
            have hnd_r' := List.nodup_cons.mp hrs
            simp only [List.filterMap_cons]
            by_cases hmb : memListB r st.val = true
            . simp only [eq_true hmb, dite_true]; exact ihr hnd_r'.2
            . simp only [eq_false hmb, dite_false]
              refine List.nodup_cons.mpr (And.intro ?_ (ihr hnd_r'.2))
              intro hmem
              simp only [List.mem_filterMap] at hmem
              cases hmem with | intro r2 hr2 =>
              by_cases hmb2 : memListB r2 st.val = true
              . simp only [eq_true hmb2, dite_true] at hr2; cases hr2.2
              . simp only [eq_false hmb2, dite_false, Option.some.injEq, Subtype.mk.injEq] at hr2
                have heq_r : r2 = r := (List.cons.inj hr2.2).1
                exact hnd_r'.1 (by rw [<- heq_r]; exact hr2.1)
      . intro a1 a2 b _ _ hne hm1 hm2
        cases a1 with | mk xs1 hxs1 =>
        cases a2 with | mk xs2 hxs2 =>
        simp only [List.mem_filterMap] at hm1 hm2
        cases hm1 with | intro r1 hr1 =>
        cases hm2 with | intro r2 hr2 =>
        by_cases hmb1 : memListB r1 xs1 = true
        . simp only [eq_true hmb1, dite_true] at hr1; cases hr1.2
        . by_cases hmb2 : memListB r2 xs2 = true
          . simp only [eq_true hmb2, dite_true] at hr2; cases hr2.2
          . simp only [eq_false hmb1, dite_false, Option.some.injEq] at hr1
            simp only [eq_false hmb2, dite_false, Option.some.injEq] at hr2
            have heq_sub : r1 :: xs1 = r2 :: xs2 :=
              (congrArg Subtype.val hr1.2).trans (congrArg Subtype.val hr2.2).symm
            have hxs_eq : xs1 = xs2 := (List.cons.inj heq_sub).2
            exact hne (Subtype.ext hxs_eq)

/-- Control state `(cls, ptr)` for Construction 14 (`S_{ifl}`), storing the `EquivF` class index
    and duplicate-free register pointers for the current influencing values. -/
structure IflState (K I : Nat) (clsLen : Fin K -> Nat) where
  -- Index of the `EquivF` class representative.
  cls : Fin K
  -- Register pointers `[r_1, ..., r_m]` ordered freshest-first matching `ifl`.
  ptr : List (Fin I)
  -- Distinctness of register pointers.
  ptr_nodup : ptr.Nodup
  -- Length matches the number of `f`-influencing values in the class representative.
  ptr_len : ptr.length = clsLen cls

-- `DecidableEq` instance for `IflState` by comparing `cls` and `ptr`.
instance instDecidableEqIflState {K I : Nat} {clsLen : Fin K -> Nat} :
    DecidableEq (IflState K I clsLen) := fun a b =>
  if hc : a.cls = b.cls then
    if hp : a.ptr = b.ptr then
      isTrue (by cases a; cases b; simp only at hc hp; subst hc; subst hp; rfl)
    else
      isFalse (fun h => hp (by cases h; rfl))
  else
    isFalse (fun h => hc (by cases h; rfl))

-- Helper: enumerate all `IflState K I clsLen` values.
private def allIflStates (K I : Nat) (clsLen : Fin K -> Nat) : List (IflState K I clsLen) :=
  (List.finRange K).flatMap (fun c =>
    (allNodupFinListsWithProof I (clsLen c)).map (fun st =>
      { cls := c, ptr := st.val, ptr_nodup := st.property.2, ptr_len := st.property.1 }))

/-- Helper: `allIflStates` has no duplicates. -/
private theorem allIflStates_nodup (K I : Nat) (clsLen : Fin K -> Nat) :
    (allIflStates K I clsLen).Nodup := by
  unfold allIflStates
  refine nodup_flatMap_of_disjoint (List.nodup_finRange K) (fun c _ => ?_) ?_
  . refine nodup_map_of_inj_on _ _ (allNodupFinListsWithProof_nodup I (clsLen c))
      (fun x y _ _ h => Subtype.ext (congrArg IflState.ptr h))
  . intro c1 c2 s _ _ hne hm1 hm2
    simp only [List.mem_map] at hm1 hm2
    cases hm1 with | intro x1 hx1 =>
    cases hm2 with | intro x2 hx2 =>
    exact hne (congrArg IflState.cls (hx1.2.trans hx2.2.symm))

/-- Helper: every `s : IflState K I clsLen` belongs to `allIflStates K I clsLen`. -/
private theorem mem_allIflStates {K I : Nat} {clsLen : Fin K -> Nat}
    (s : IflState K I clsLen) : LMem s (allIflStates K I clsLen) := by
  simp only [allIflStates, LMem, List.mem_flatMap, List.mem_map]
  refine Exists.intro s.cls (And.intro (List.mem_finRange s.cls) ?_)
  refine Exists.intro (Subtype.mk s.ptr (And.intro s.ptr_len s.ptr_nodup))
    (And.intro (mem_allNodupFinListsWithProof s.ptr s.ptr_len s.ptr_nodup) ?_)
  cases s; rfl

-- Helper: conjunction of a list of register guards.
private def andGuardList {R : Type} : List (RegGuard R) -> RegGuard R
  | [] => .tt
  | g :: gs => .andG g (andGuardList gs)

/-- Helper: `andGuardList` evaluates to `true` iff every guard in the list does. -/
theorem evalGuard_andGuardList {R D : Type} [DecidableEq D] (d : D) (regVal : R -> Option D)
    (gs : List (RegGuard R)) :
    evalGuard d regVal (andGuardList gs) = true <->
      (forall g, LMem g gs -> evalGuard d regVal g = true) := by
  induction gs with
  | nil => simp [andGuardList, evalGuard, LMem]
  | cons g gs ih =>
      simp only [andGuardList, evalGuard, Bool.and_eq_true, ih, LMem, List.mem_cons]
      constructor
      . intro h x hx
        rcases hx with rfl | hx
        . exact h.1
        . exact h.2 x hx
      . intro h
        exact And.intro (h g (Or.inl rfl)) (fun x hx => h x (Or.inr hx))

/-- Helper: guard for Construction 14 from pointer list `ptr` and branch index `idx`.
    `idx.val = 0` matches values distinct from all `ptr[j]`; `idx.val = k + 1` matches `ptr[k]`
    and disagrees with all `ptr[j]` for `j != k`. -/
def iflBranchGuard {I : Nat} (ptr : List (Fin I)) (idx : Fin (ptr.length + 1)) :
    RegGuard (Fin I) :=
  match idx.val with
  | 0 => andGuardList (ptr.map .neReg)
  | k + 1 =>
      if hk : k < ptr.length then
        andGuardList ((List.finRange ptr.length).map (fun j =>
          if j.val = k then .eqReg (ptr[j]) else .neReg (ptr[j])))
      else
        .ff

/-- Helper: distinct indices `idx1 != idx2` in `Fin (ptr.length + 1)` give mutually exclusive
    `iflBranchGuard` guards under every register valuation `regVal`. -/
theorem iflBranchGuard_disjoint {I : Nat} {D : Type} [DecidableEq D]
    (ptr : List (Fin I)) (idx1 idx2 : Fin (ptr.length + 1)) (hne : Not (idx1 = idx2))
    (d : D) (regVal : Fin I -> Option D)
    (h1 : evalGuard d regVal (iflBranchGuard ptr idx1) = true)
    (h2 : evalGuard d regVal (iflBranchGuard ptr idx2) = true) : False := by
  have ne_val : Not (idx1.val = idx2.val) := fun h => hne (Fin.ext h)
  have contra_eq_ne : forall r : Fin I,
      evalGuard d regVal (.eqReg r) = true -> evalGuard d regVal (.neReg r) = true -> False := by
    intro r heq hne_r
    simp only [evalGuard] at heq hne_r
    cases hrv : regVal r with
    | none => rw [hrv] at heq; cases heq
    | some v =>
        rw [hrv] at heq hne_r
        simp only [beq_iff_eq] at heq
        simp only [bne, Bool.not_eq_true'] at hne_r
        rw [heq] at hne_r
        simp at hne_r
  have check_zero_pos : forall (k : Nat) (hk : k < ptr.length),
      evalGuard d regVal (andGuardList (ptr.map .neReg)) = true ->
      evalGuard d regVal (andGuardList ((List.finRange ptr.length).map (fun j =>
        if j.val = k then .eqReg (ptr[j]) else .neReg (ptr[j])))) = true -> False := by
    intro k hk ha hb
    rw [evalGuard_andGuardList] at ha hb
    have hne_k := ha (.neReg (ptr[k]'hk)) (List.mem_map.mpr (Exists.intro (ptr[k]'hk)
      (And.intro (List.getElem_mem hk) rfl)))
    have heq_k := hb (.eqReg (ptr[k]'hk)) (List.mem_map.mpr (Exists.intro (Fin.mk k hk)
      (And.intro (List.mem_finRange (Fin.mk k hk)) (by simp))))
    exact contra_eq_ne (ptr[k]'hk) heq_k hne_k
  cases h1v : idx1.val with
  | zero =>
      cases h2v : idx2.val with
      | zero => exact ne_val (h1v.trans h2v.symm)
      | succ k =>
          have hk : k < ptr.length := by have := idx2.isLt; omega
          simp only [iflBranchGuard, h1v] at h1
          simp only [iflBranchGuard, h2v, hk, dite_true] at h2
          exact check_zero_pos k hk h1 h2
  | succ k1 =>
      have hk1 : k1 < ptr.length := by have := idx1.isLt; omega
      cases h2v : idx2.val with
      | zero =>
          simp only [iflBranchGuard, h1v, hk1, dite_true] at h1
          simp only [iflBranchGuard, h2v] at h2
          exact check_zero_pos k1 hk1 h2 h1
      | succ k2 =>
          have hk2 : k2 < ptr.length := by have := idx2.isLt; omega
          have hnek : Not (k1 = k2) := fun h => ne_val (by omega)
          simp only [iflBranchGuard, h1v, hk1, dite_true] at h1
          simp only [iflBranchGuard, h2v, hk2, dite_true] at h2
          rw [evalGuard_andGuardList] at h1 h2
          have heq_k1 := h1 (.eqReg (ptr[k1]'hk1)) (List.mem_map.mpr (Exists.intro (Fin.mk k1 hk1)
            (And.intro (List.mem_finRange (Fin.mk k1 hk1)) (by simp))))
          have hne_k1 := h2 (.neReg (ptr[k1]'hk1)) (List.mem_map.mpr (Exists.intro (Fin.mk k1 hk1)
            (And.intro (List.mem_finRange (Fin.mk k1 hk1)) (by simp [hnek]))))
          exact contra_eq_ne (ptr[k1]'hk1) heq_k1 hne_k1

-- Helper: look up the `0`-based index of `x` in `canon 1 .. canon m`, if present.
private noncomputable def findCanonIdx {D : Type} [DecidableEq D] (canon : Nat -> D) :
    Nat -> D -> Option Nat
  | 0, _ => none
  | m + 1, x =>
      if x = canon (m + 1) then some m else findCanonIdx canon m x

/-- Helper: `findCanonIdx canon m x` returns `some k` iff `k < m` and `x = canon (k + 1)`. -/
private theorem findCanonIdx_spec {D : Type} [DecidableEq D] (canon : Nat -> D)
    (m : Nat) (x : D) :
    (forall k, findCanonIdx canon m x = some k -> k < m /\ x = canon (k + 1)) /\
    (findCanonIdx canon m x = none -> forall k, k < m -> Not (x = canon (k + 1))) := by
  induction m with
  | zero =>
      refine And.intro (fun k hk => by cases hk) (fun _ k hk => by cases hk)
  | succ m ih =>
      by_cases hx : x = canon (m + 1)
      . refine And.intro (fun k hk => ?_) (fun hn => ?_)
        . simp only [findCanonIdx, hx, ite_true, Option.some.injEq] at hk
          subst hk; exact And.intro (Nat.lt_succ_self m) hx
        . simp only [findCanonIdx, hx, ite_true] at hn; cases hn
      . refine And.intro (fun k hk => ?_) (fun hn k hk => ?_)
        . simp only [findCanonIdx, hx, ite_false] at hk
          have hsub := ih.1 k hk
          exact And.intro (Nat.lt_succ_of_lt hsub.1) hsub.2
        . simp only [findCanonIdx, hx, ite_false] at hn
          by_cases hkm : k = m
          . rw [hkm]; exact hx
          . exact ih.2 hn k (by omega)

/-- Helper: if `x = canon (k + 1)` with `k < m` and `canon` is injective, `findCanonIdx` returns
    `some k`. -/
private theorem findCanonIdx_eq_some {D : Type} [DecidableEq D] {canon : Nat -> D}
    (hinj : forall i j, canon i = canon j -> i = j) {m k : Nat} (hk : k < m) :
    findCanonIdx canon m (canon (k + 1)) = some k := by
  cases h : findCanonIdx canon m (canon (k + 1)) with
  | none => exact absurd rfl ((findCanonIdx_spec canon m (canon (k + 1))).2 h k hk)
  | some k' =>
      have hk' := (findCanonIdx_spec canon m (canon (k + 1))).1 k' h
      have heq : k' = k := Nat.succ_inj.mp (hinj (k' + 1) (k + 1) hk'.2.symm)
      rw [heq]

-- Helper: `keptRegs` for Construction 14: old registers `ptr[k]` whose `canon (k + 1)` remains
-- influencing in `iflNext`.
private noncomputable def iflKeptRegs {I : Nat} {D : Type} [DecidableEq D]
    (canon : Nat -> D) (ptr : List (Fin I)) (iflNext : List D) : List (Fin I) :=
  (List.finRange ptr.length).filterMap (fun k =>
    if memListB (canon (k.val + 1)) iflNext then some (ptr[k]) else none)

-- Helper: free registers not in `keptRegs`.
private noncomputable def iflFreeRegs {I : Nat} {D : Type} [DecidableEq D]
    (canon : Nat -> D) (ptr : List (Fin I)) (iflNext : List D) : List (Fin I) :=
  (List.finRange I).filter (fun r => !memListB r (iflKeptRegs canon ptr iflNext))

-- Helper: map an element of `iflNext` to its register pointer in `Fin I`.
private noncomputable def iflPtrOfElem {I : Nat} {D : Type} [DecidableEq D]
    (canon : Nat -> D) (ptr : List (Fin I)) (iflNext : List D) (hpos : 0 < I) (x : D) : Fin I :=
  match findCanonIdx canon ptr.length x with
  | some k =>
      if hk : k < ptr.length then ptr[k]'hk
      else match iflFreeRegs canon ptr iflNext with | r :: _ => r | [] => Fin.mk 0 hpos
  | none =>
      match iflFreeRegs canon ptr iflNext with
      | r :: _ => r
      | [] => Fin.mk 0 hpos

/-- Helper: every element of `ifl f (E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)])`
    is either `E.canon 0` (possible only when `idx.val = 0`) or `E.canon (k + 1)` for some
    `k < q.ptr.length`. -/
private theorem iflNext_mem_cases {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    {I : Nat} (q : IflState C.reps.length I (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) {x : D}
    (hx : LMem x (ifl f (E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)]))) :
    (idx.val = 0 /\ x = E.canon 0) \/ Exists fun k : Nat => k < q.ptr.length /\ x = E.canon (k + 1) := by
  let u0q := E.eqWord C.reps[q.cls]
  let uNext := u0q ++ [(sigma, E.canon idx.val)]
  have hinf : Influencing f x uNext := (mem_ifl_iff.mp hx).2
  have hinf_step : Influencing f x u0q \/ x = E.canon idx.val := by
    rcases hinf with hm | hv
    . rcases lemma10_ext_memorable hm with h1 | h2
      . exact Or.inl (Or.inl h1)
      . simp only [LMem, dataVals, List.map_cons, List.map_nil, List.mem_singleton] at h2
        exact Or.inr h2
    . rcases lemma10_ext_vulnerable hv with h1 | h2
      . exact Or.inl (Or.inr h1)
      . simp only [LMem, dataVals, List.map_cons, List.map_nil, List.mem_singleton] at h2
        exact Or.inr h2
  rcases hinf_step with h1 | h2
  . have hx_u0q := mem_ifl_of_influencing hinv hn h1
    cases List.getElem_of_mem hx_u0q with | intro k hk =>
    have hlen_u0q : (ifl f u0q).length = q.ptr.length := by
      have heq_u0q := eqWord_equivF f E C.reps[q.cls]
      cases heq_u0q with | intro pi0 hpi0 =>
      have hlen0 : (ifl f u0q).length = (ifl f C.reps[q.cls]).length := by
        rw [<- map_fst_aifl f u0q, <- hpi0.2.1, map_fst_aifl, ifl_perm hinv, List.length_map]
      rw [hlen0, q.ptr_len]
    have hk' : k < q.ptr.length := by rw [<- hlen_u0q]; exact hk.1
    refine Or.inr (Exists.intro k (And.intro hk' ?_))
    rw [<- hk.2]; exact eqWord_ifl_getElem hinv E C.reps[q.cls] k hk.1
  . rw [h2]
    cases hidx : idx.val with
    | zero => exact Or.inl (And.intro rfl rfl)
    | succ k =>
        have hk' : k < q.ptr.length := by have := idx.isLt; omega
        exact Or.inr (Exists.intro k (And.intro hk' rfl))

/-- Helper: `iflKeptRegs` contains no duplicates when `ptr` has no duplicates. -/
private theorem iflKeptRegs_nodup {I : Nat} {D : Type} [DecidableEq D]
    (canon : Nat -> D) (ptr : List (Fin I)) (hnd : ptr.Nodup) (iflNext : List D) :
    (iflKeptRegs canon ptr iflNext).Nodup := by
  unfold iflKeptRegs
  suffices h : forall ks : List (Fin ptr.length), ks.Nodup ->
      (ks.filterMap (fun k =>
        if memListB (canon (k.val + 1)) iflNext then some (ptr[k]) else none)).Nodup from
    h (List.finRange ptr.length) (List.nodup_finRange ptr.length)
  intro ks hks
  induction ks with
  | nil => simp
  | cons k ks ih =>
      have hnd' := List.nodup_cons.mp hks
      simp only [List.filterMap_cons]
      cases hmb : memListB (canon (k.val + 1)) iflNext with
      | true =>
          simp only [ite_true]
          refine List.nodup_cons.mpr (And.intro ?_ (ih hnd'.2))
          intro hmem
          simp only [List.mem_filterMap] at hmem
          cases hmem with | intro k2 hk2 =>
          cases hmb2 : memListB (canon (k2.val + 1)) iflNext with
          | true =>
              simp only [hmb2, ite_true, Option.some.injEq] at hk2
              have hidx_eq : k2.val = k.val := getElem_inj_of_nodup hnd k2.isLt k.isLt hk2.2
              exact hnd'.1 (by rw [<- Fin.ext hidx_eq]; exact hk2.1)
          | false => simp [hmb2] at hk2
      | false => simp only [Bool.false_eq_true, ite_false]; exact ih hnd'.2

/-- Helper: length of a `Nodup` list mapped injectively into `xs` is at most `xs.length`. -/
private theorem nodup_length_le_of_inj_image {alpha beta : Type} [DecidableEq beta]
    (rs : List alpha) (xs : List beta) (f : beta -> alpha) (hnd : rs.Nodup)
    (himg : forall r, LMem r rs -> Exists fun x => LMem x xs /\ f x = r) :
    rs.length <= xs.length := by
  induction rs generalizing xs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
      have hnd' := List.nodup_cons.mp hnd
      cases himg r (List.mem_cons_self ..) with | intro x hx =>
      have hrec := ih (xs.erase x) hnd'.2 (fun r' hr' => by
        cases himg r' (List.mem_cons_of_mem _ hr') with | intro x' hx' =>
        have hne : Not (x' = x) := fun heq => by
          have hr_eq : r' = r := by rw [<- hx'.2, heq, hx.2]
          rw [hr_eq] at hr'
          exact hnd'.1 hr'
        exact Exists.intro x' (And.intro ((List.mem_erase_of_ne hne).mpr hx'.1) hx'.2))
      have hlen_er := List.length_erase_of_mem hx.1
      have hpos_x : 0 < xs.length := length_pos_of_lmem hx.1
      simp only [List.length_cons]
      omega

/-- Helper: whenever `E.canon 0` belongs to `iflNext`, `iflFreeRegs` is nonempty and its head
    does not belong to `iflKeptRegs`. -/
private theorem iflFreeRegs_head_of_canon0 {Sigma Gamma D : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    {ptr : List (Fin (listMaxNat (C.reps.map (fun w => (ifl f w).length))))} (hnd : ptr.Nodup)
    (uNext : Dataword Sigma D) (hc0 : LMem (E.canon 0) (ifl f uNext)) :
    let I := listMaxNat (C.reps.map (fun w => (ifl f w).length))
    Exists fun _hpos : 0 < I => Exists fun r : Fin I =>
      (iflFreeRegs E.canon ptr (ifl f uNext)).head? = some r /\
      Not (LMem r (iflKeptRegs E.canon ptr (ifl f uNext))) := by
  intro I
  let iflNext := ifl f uNext
  have hlen_bound : iflNext.length <= I := equivF_infl_bound hinv C uNext
  have hpos : 0 < I := by
    have hl : 0 < iflNext.length := length_pos_of_lmem hc0
    omega
  refine Exists.intro hpos ?_
  have hfilt_ne : Not (iflFreeRegs E.canon ptr iflNext = []) := by
    intro hempty
    unfold iflFreeRegs at hempty
    have hcov : forall r : Fin I, LMem r (iflKeptRegs E.canon ptr iflNext) := by
      intro r
      have hnot := List.filter_eq_nil_iff.mp hempty r (List.mem_finRange r)
      simp only [Bool.not_eq_true'] at hnot
      by_cases hm : memListB r (iflKeptRegs E.canon ptr iflNext) = true
      . exact (memListB_eq_true_iff r _).mp hm
      . exfalso; exact hnot (Bool.eq_false_iff.mpr hm)
    have hkept_len : I <= (iflKeptRegs E.canon ptr iflNext).length := by
      have hsub := nodup_length_le_of_inj_image (List.finRange I)
        (iflKeptRegs E.canon ptr iflNext) id (List.nodup_finRange I)
        (fun r _ => Exists.intro r (And.intro (hcov r) rfl))
      simpa [List.length_finRange] using hsub
    have hkept_le : (iflKeptRegs E.canon ptr iflNext).length <= (iflNext.erase (E.canon 0)).length := by
      refine nodup_length_le_of_inj_image (iflKeptRegs E.canon ptr iflNext)
        (iflNext.erase (E.canon 0)) (iflPtrOfElem E.canon ptr iflNext hpos)
        (iflKeptRegs_nodup E.canon ptr hnd iflNext) (fun r hr => ?_)
      simp only [iflKeptRegs, LMem, List.mem_filterMap] at hr
      cases hr with | intro k hk =>
      cases hmem : memListB (E.canon (k.val + 1)) iflNext with
      | true =>
          simp only [hmem, ite_true, Option.some.injEq] at hk
          have hne0 : Not (E.canon (k.val + 1) = E.canon 0) := fun heq => by
            have h0 := E.canon_inj (k.val + 1) 0 heq; cases h0
          refine Exists.intro (E.canon (k.val + 1))
            (And.intro ((List.mem_erase_of_ne hne0).mpr ((memListB_eq_true_iff _ _).mp hmem)) ?_)
          simp only [iflPtrOfElem, findCanonIdx_eq_some E.canon_inj k.isLt]
          have hklt : k.val < ptr.length := k.isLt
          simp only [hklt, dite_true]
          exact hk.2
      | false => simp [hmem] at hk
    have hl_er := List.length_erase_of_mem hc0
    have hpos_ifl : 0 < iflNext.length := length_pos_of_lmem hc0
    dsimp only [I, iflNext] at *
    rw [hl_er] at hkept_le
    omega
  cases hfr : iflFreeRegs E.canon ptr iflNext with
  | nil => exact absurd hfr hfilt_ne
  | cons r rs =>
      refine Exists.intro r (And.intro rfl ?_)
      have hmem_fr : LMem r (iflFreeRegs E.canon ptr iflNext) := by
        rw [hfr]; exact List.mem_cons_self ..
      unfold iflFreeRegs at hmem_fr
      simp only [LMem, List.mem_filter, Bool.not_eq_true'] at hmem_fr
      intro hmk
      have hb := (memListB_eq_true_iff r _).mpr hmk
      rw [hb] at hmem_fr; cases hmem_fr.2

-- Helper: next pointer list for Construction 14 (`ptr'` before packaging into `IflState`).
private noncomputable def mkIflNextPtrList {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (hinv : PermInvariant f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) :
    List (Fin (listMaxNat (C.reps.map (fun w => (ifl f w).length)))) :=
  let I := listMaxNat (C.reps.map (fun w => (ifl f w).length))
  let uNext := E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)]
  let iflNext := ifl f uNext
  match hlen : iflNext.length with
  | 0 => []
  | n + 1 =>
      have hpos : 0 < I := by
        have hle : iflNext.length <= I := equivF_infl_bound hinv C uNext
        have hn_pos : 0 < iflNext.length := by rw [hlen]; exact Nat.zero_lt_succ n
        exact Nat.lt_of_lt_of_le hn_pos hle
      iflNext.map (iflPtrOfElem E.canon q.ptr iflNext hpos)

-- Helper: assigned registers for Construction 14 (`R'`).
private noncomputable def mkIflAssignRegs {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) :
    List (Fin (listMaxNat (C.reps.map (fun w => (ifl f w).length)))) :=
  let uNext := E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)]
  let iflNext := ifl f uNext
  if idx.val = 0 && memListB (E.canon 0) iflNext then
    match iflFreeRegs E.canon q.ptr iflNext with | r :: _ => [r] | [] => []
  else []

-- Helper: `mkIflAssignRegs` when `idx.val = 0` and `E.canon 0` is in `iflNext`.
private theorem mkIflAssignRegs_zero_of_canon0 {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1))
    (h0 : idx.val = 0)
    (hm : memListB (E.canon 0) (ifl f (E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)])) = true) :
    mkIflAssignRegs f C E q sigma idx =
      match iflFreeRegs E.canon q.ptr
        (ifl f (E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)])) with
      | r :: _ => [r]
      | [] => [] := by
  unfold mkIflAssignRegs
  dsimp only
  rw [hm, h0]
  simp

-- Helper: `mkIflAssignRegs` when `idx.val = 0` and `E.canon 0` is not in `iflNext`.
private theorem mkIflAssignRegs_zero_of_not_canon0 {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1))
    (hm : memListB (E.canon 0) (ifl f (E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)])) = false) :
    mkIflAssignRegs f C E q sigma idx = [] := by
  unfold mkIflAssignRegs
  simp only [hm, Bool.and_false, Bool.false_eq_true, ite_false]

/-- Helper: length of `mkIflNextPtrList` equals `(ifl f uNext).length = clsLen cls'`. -/
private theorem mkIflNextPtrList_len {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (hinv : PermInvariant f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) :
    let uNext := E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)]
    (mkIflNextPtrList f hinv C E q sigma idx).length = (ifl f C.reps[C.repOf uNext]).length := by
  intro uNext
  have heqv := C.repOf_spec uNext
  cases heqv with | intro pi hpi =>
  have hrep : (ifl f uNext).length = (ifl f C.reps[C.repOf uNext]).length := by
    rw [<- map_fst_aifl f uNext, <- hpi.2.1, map_fst_aifl, ifl_perm hinv, List.length_map]
  rw [<- hrep]
  dsimp only [mkIflNextPtrList]
  split
  . next h0 => exact h0.symm
  . exact List.length_map ..

/-- Helper: element `j` of `mkIflNextPtrList` equals `iflPtrOfElem` applied to `ifl f uNext[j]`. -/
private theorem mkIflNextPtrList_getElem {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (hinv : PermInvariant f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) (j : Nat)
    (hj1 : j < (mkIflNextPtrList f hinv C E q sigma idx).length)
    (hj2 : j < (ifl f (E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)])).length) :
    let uNext := E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)]
    (mkIflNextPtrList f hinv C E q sigma idx)[j]'hj1 =
      iflPtrOfElem E.canon q.ptr (ifl f uNext)
        (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le j) hj2) (equivF_infl_bound hinv C uNext))
        ((ifl f uNext)[j]'hj2) := by
  intro uNext
  have heq_list : mkIflNextPtrList f hinv C E q sigma idx =
      (ifl f uNext).map (iflPtrOfElem E.canon q.ptr (ifl f uNext)
        (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le j) hj2) (equivF_infl_bound hinv C uNext))) := by
    dsimp only [mkIflNextPtrList]
    split
    . next h0 => rw [h0] at hj2; cases hj2
    . rfl
  simp only [heq_list, List.getElem_map]

/-- Helper: `mkIflNextPtrList` has no duplicates. -/
private theorem mkIflNextPtrList_nodup {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) :
    (mkIflNextPtrList f hinv C E q sigma idx).Nodup := by
  dsimp only [mkIflNextPtrList]
  split
  . exact List.nodup_nil
  . next n hlen =>
    let I := listMaxNat (C.reps.map (fun w => (ifl f w).length))
    let uNext := E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)]
    let iflNext := ifl f uNext
    have hpos : 0 < I := by
      have hle : iflNext.length <= I := equivF_infl_bound hinv C uNext
      have hn_pos : 0 < iflNext.length := by rw [hlen]; exact Nat.zero_lt_succ n
      exact Nat.lt_of_lt_of_le hn_pos hle
    let ptrOf := iflPtrOfElem E.canon q.ptr iflNext hpos
    refine nodup_map_of_inj_on ptrOf iflNext (nodup_ifl f uNext) (fun x y hx hy hxy => ?_)
    rcases iflNext_mem_cases hinv hn C E q sigma idx hx with hx0 | hxk
    . rcases iflNext_mem_cases hinv hn C E q sigma idx hy with hy0 | hyk
      . rw [hx0.2, hy0.2]
      . exfalso
        cases hyk with | intro k hk =>
        have hfn_x : findCanonIdx E.canon q.ptr.length x = none := by
          by_cases hnone : findCanonIdx E.canon q.ptr.length x = none
          . exact hnone
          . exfalso
            cases hs : findCanonIdx E.canon q.ptr.length x with
            | none => exact hnone hs
            | some kx =>
                have hkx := (findCanonIdx_spec E.canon q.ptr.length x).1 kx hs
                rw [hx0.2] at hkx
                have h0 := E.canon_inj 0 (kx + 1) hkx.2; cases h0
        have hfn_y : findCanonIdx E.canon q.ptr.length y = some k := by
          rw [hk.2]; exact findCanonIdx_eq_some E.canon_inj hk.1
        have hfree := iflFreeRegs_head_of_canon0 hinv C E q.ptr_nodup uNext (by rw [<- hx0.2]; exact hx)
        cases hfree with | intro _ hfr =>
        cases hfr with | intro r hr =>
        have hpx : ptrOf x = r := by
          simp only [ptrOf, iflPtrOfElem, hfn_x]
          cases hfl : iflFreeRegs E.canon q.ptr iflNext with
          | nil => rw [hfl] at hr; cases hr.1
          | cons r0 _ => rw [hfl] at hr; exact Option.some.inj hr.1
        have hpy : ptrOf y = q.ptr[k]'hk.1 := by
          simp only [ptrOf, iflPtrOfElem, hfn_y, hk.1, dite_true]
        rw [hpx, hpy] at hxy
        apply hr.2
        simp only [iflKeptRegs, LMem, List.mem_filterMap]
        refine Exists.intro (Fin.mk k hk.1) (And.intro (List.mem_finRange (Fin.mk k hk.1)) ?_)
        dsimp only
        have hmb : memListB (E.canon (k + 1)) iflNext = true :=
          (memListB_eq_true_iff _ _).mpr (by rw [<- hk.2]; exact hy)
        rw [hmb]
        simp only [ite_true]
        exact congrArg some hxy.symm
    . rcases iflNext_mem_cases hinv hn C E q sigma idx hy with hy0 | hyk
      . exfalso
        cases hxk with | intro k hk =>
        have hfn_y : findCanonIdx E.canon q.ptr.length y = none := by
          by_cases hnone : findCanonIdx E.canon q.ptr.length y = none
          . exact hnone
          . exfalso
            cases hs : findCanonIdx E.canon q.ptr.length y with
            | none => exact hnone hs
            | some ky =>
                have hky := (findCanonIdx_spec E.canon q.ptr.length y).1 ky hs
                rw [hy0.2] at hky
                have h0 := E.canon_inj 0 (ky + 1) hky.2; cases h0
        have hfn_x : findCanonIdx E.canon q.ptr.length x = some k := by
          rw [hk.2]; exact findCanonIdx_eq_some E.canon_inj hk.1
        have hfree := iflFreeRegs_head_of_canon0 hinv C E q.ptr_nodup uNext (by rw [<- hy0.2]; exact hy)
        cases hfree with | intro _ hfr =>
        cases hfr with | intro r hr =>
        have hpy : ptrOf y = r := by
          simp only [ptrOf, iflPtrOfElem, hfn_y]
          cases hfl : iflFreeRegs E.canon q.ptr iflNext with
          | nil => rw [hfl] at hr; cases hr.1
          | cons r0 _ => rw [hfl] at hr; exact Option.some.inj hr.1
        have hpx : ptrOf x = q.ptr[k]'hk.1 := by
          simp only [ptrOf, iflPtrOfElem, hfn_x, hk.1, dite_true]
        rw [hpx, hpy] at hxy
        apply hr.2
        simp only [iflKeptRegs, LMem, List.mem_filterMap]
        refine Exists.intro (Fin.mk k hk.1) (And.intro (List.mem_finRange (Fin.mk k hk.1)) ?_)
        dsimp only
        have hmb : memListB (E.canon (k + 1)) iflNext = true :=
          (memListB_eq_true_iff _ _).mpr (by rw [<- hk.2]; exact hx)
        rw [hmb]
        simp only [ite_true]
        exact congrArg some hxy
      . cases hxk with | intro kx hkx =>
        cases hyk with | intro ky hky =>
        have hfn_x : findCanonIdx E.canon q.ptr.length x = some kx := by
          rw [hkx.2]; exact findCanonIdx_eq_some E.canon_inj hkx.1
        have hfn_y : findCanonIdx E.canon q.ptr.length y = some ky := by
          rw [hky.2]; exact findCanonIdx_eq_some E.canon_inj hky.1
        have hpx : ptrOf x = q.ptr[kx]'hkx.1 := by
          simp only [ptrOf, iflPtrOfElem, hfn_x, hkx.1, dite_true]
        have hpy : ptrOf y = q.ptr[ky]'hky.1 := by
          simp only [ptrOf, iflPtrOfElem, hfn_y, hky.1, dite_true]
        rw [hpx, hpy] at hxy
        have keq : kx = ky := getElem_inj_of_nodup q.ptr_nodup hkx.1 hky.1 hxy
        rw [hkx.2, hky.2, keq]

-- Helper: next state `(cls', ptr')` for Construction 14.
private noncomputable def mkIflNextState {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) :
    IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length) :=
  let uNext := E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)]
  { cls := C.repOf uNext
    ptr := mkIflNextPtrList f hinv C E q sigma idx
    ptr_nodup := mkIflNextPtrList_nodup f hinv hn C E q sigma idx
    ptr_len := mkIflNextPtrList_len f hinv C E q sigma idx }

-- Helper: single transition of `ssrtIfl` for `(q, sigma, idx)`.
private noncomputable def mkIflTransition {Sigma Gamma D : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
      (fun c => (ifl f C.reps[c]).length))
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) :
    SSRTTransition Sigma Gamma
      (IflState C.reps.length (listMaxNat (C.reps.map (fun w => (ifl f w).length)))
        (fun c => (ifl f C.reps[c]).length))
      (Fin (listMaxNat (C.reps.map (fun w => (ifl f w).length)))) Empty :=
  { src := q
    sym := sigma
    guard := iflBranchGuard q.ptr idx
    dst := mkIflNextState f hinv hn C E q sigma idx
    assignRegs := mkIflAssignRegs f C E q sigma idx
    ud := fun x => Empty.elim x }

/-- Construction 14 (`S_{ifl}`): deterministic copyless SSRT tracking the `EquivF` equivalence class
    and the `f`-influencing data values in its registers. -/
noncomputable def ssrtIfl {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D)
    (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f) : SSRT Sigma Gamma :=
  let I := listMaxNat (C.reps.map (fun w => (ifl f w).length))
  let clsLen : Fin C.reps.length -> Nat := fun c => (ifl f C.reps[c]).length
  let q0cls := C.repOf []
  have hq0_len : clsLen q0cls = 0 := by
    have heqv := C.repOf_spec ([] : Dataword Sigma D)
    cases heqv with | intro pi hpi =>
    have hlen : (ifl f ([] : Dataword Sigma D)).length = clsLen q0cls := by
      rw [<- map_fst_aifl f [], <- hpi.2.1, map_fst_aifl, ifl_perm hinv, List.length_map]
    rw [<- hlen]; simp [ifl, uniqRevData, dataVals, dedupList]
  let q0 : IflState C.reps.length I clsLen :=
    { cls := q0cls, ptr := [], ptr_nodup := List.nodup_nil, ptr_len := hq0_len.symm }
  let states := allIflStates C.reps.length I clsLen
  let transitions := states.flatMap (fun q =>
    (FiniteAlpha.elems (alpha := Sigma)).flatMap (fun sigma =>
      (List.finRange (q.ptr.length + 1)).map (fun idx =>
        mkIflTransition f hinv hn C E q sigma idx)))
  { Q := IflState C.reps.length I clsLen
    R := Fin I
    X := Empty
    decQ := instDecidableEqIflState
    decR := inferInstance
    decX := inferInstance
    states := states
    states_nodup := allIflStates_nodup C.reps.length I clsLen
    mem_states := mem_allIflStates
    regs := List.finRange I
    regs_nodup := List.nodup_finRange I
    mem_regs := List.mem_finRange
    vars := []
    vars_nodup := List.nodup_nil
    mem_vars := fun x => Empty.elim x
    q0 := q0
    q0_mem := mem_allIflStates q0
    output := fun _ => none
    init_output_vars_only := fun _ h => by cases h
    output_copyless := fun _ _ _ h => by cases h
    transitions := transitions
    transitions_regs_mem := fun _ r _ _ => List.mem_finRange r
    transitions_copyless := fun _ x _ => by simp [countVarInUpdate]
    deterministic := by
      intro D' _ i j hi hj hne hsrc hsym d regVal hgs
      let fQ := fun q => (FiniteAlpha.elems (alpha := Sigma)).flatMap (fun sigma =>
        (List.finRange (q.ptr.length + 1)).map (fun idx =>
          mkIflTransition f hinv hn C E q sigma idx))
      have hsplit1 := flatMap_getElem_split states fQ (fun t1 t2 => t1.src = t2.src)
        (allIflStates_nodup C.reps.length I clsLen) (fun q1 q2 t1 t2 _ _ ht1 ht2 hsame => by
          simp only [fQ, List.mem_flatMap, List.mem_map] at ht1 ht2
          cases ht1 with | intro s1 hs1 =>
          cases hs1.2 with | intro idx1 hidx1 =>
          cases ht2 with | intro s2 hs2 =>
          cases hs2.2 with | intro idx2 hidx2 =>
          rw [<- hidx1.2, <- hidx2.2] at hsame
          exact hsame)
        hi hj (by simp only [bne_iff_ne, ne_eq] at hne; exact hne) hsrc
      cases hsplit1 with | intro q hq =>
      cases hq.2 with | intro i1 hi1 =>
      cases hi1 with | intro j1 hj1 =>
      cases hj1 with | intro hi1_lt hj1' =>
      cases hj1' with | intro hj1_lt hq_rest =>
      let fS := fun sigma => (List.finRange (q.ptr.length + 1)).map (fun idx =>
        mkIflTransition f hinv hn C E q sigma idx)
      have hsym' : ((fQ q)[i1]'hi1_lt).sym = ((fQ q)[j1]'hj1_lt).sym := by
        rw [<- hq_rest.2.1, <- hq_rest.2.2]; exact hsym
      have hsplit2 := flatMap_getElem_split (FiniteAlpha.elems (alpha := Sigma)) fS
        (fun t1 t2 => t1.sym = t2.sym) FiniteAlpha.elems_nodup
        (fun s1 s2 t1 t2 _ _ ht1 ht2 hsame => by
          simp only [fS, List.mem_map] at ht1 ht2
          cases ht1 with | intro idx1 hidx1 =>
          cases ht2 with | intro idx2 hidx2 =>
          rw [<- hidx1.2, <- hidx2.2] at hsame
          exact hsame)
        hi1_lt hj1_lt hq_rest.1 hsym'
      cases hsplit2 with | intro sigma hs =>
      cases hs.2 with | intro i2 hi2 =>
      cases hi2 with | intro j2 hj2 =>
      cases hj2 with | intro hi2_lt hj2' =>
      cases hj2' with | intro hj2_lt hs_rest =>
      have hi2' : i2 < (List.finRange (q.ptr.length + 1)).length := by simpa [fS] using hi2_lt
      have hj2' : j2 < (List.finRange (q.ptr.length + 1)).length := by simpa [fS] using hj2_lt
      have ht_i : transitions[i]'hi = mkIflTransition f hinv hn C E q sigma
          ((List.finRange (q.ptr.length + 1))[i2]'hi2') := by
        rw [hq_rest.2.1, hs_rest.2.1]; simp [fS]
      have ht_j : transitions[j]'hj = mkIflTransition f hinv hn C E q sigma
          ((List.finRange (q.ptr.length + 1))[j2]'hj2') := by
        rw [hq_rest.2.2, hs_rest.2.2]; simp [fS]
      have hne_idx : Not ((List.finRange (q.ptr.length + 1))[i2]'hi2' =
          (List.finRange (q.ptr.length + 1))[j2]'hj2') := fun heq =>
        hs_rest.1 (getElem_inj_of_nodup (List.nodup_finRange (q.ptr.length + 1)) hi2' hj2' heq)
      have hg1 := hgs.1
      have hg2 := hgs.2
      rw [ht_i] at hg1
      rw [ht_j] at hg2
      exact iflBranchGuard_disjoint q.ptr _ _ hne_idx d regVal hg1 hg2 }

/-- Helper for Lemma 12: replacing a non-influencing `d` in `u` by a fresh `e1` and swapping
    preserves `Influencing` on all elements of `ifl f u` and sends `d` to `e1`. -/
private theorem ifl_ext_swap_fresh {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {u : Dataword Sigma D} {sigma : Sigma} {d e1 : D}
    (hd : Not (Influencing f d u)) (hne_e1d : Not (e1 = d)) (hne_e1u : Not (LMem e1 (dataVals u))) :
    (Influencing f d (u ++ [(sigma, d)]) <-> Influencing f e1 (u ++ [(sigma, e1)])) /\
    (forall x, LMem x (ifl f u) ->
      (Influencing f x (u ++ [(sigma, d)]) <-> Influencing f x (u ++ [(sigma, e1)]))) := by
  have hs : SafeReplacement d e1 (u ++ [(sigma, d)]) := by
    refine safeReplacement_of_not_mem (fun hm => ?_)
    simp only [LMem, dataVals, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | h2
    . exact hne_e1u h1
    . exact hne_e1d h2
  let tau := DataPerm.swap d e1
  have htau_idem : permWord tau (permWord tau u) = u := permWord_symm_apply tau u
  have hperm_eq : permWord tau (substData d e1 u ++ [(sigma, d)]) = u ++ [(sigma, e1)] := by
    rw [permWord_append, <- permWord_swap_eq_substData hne_e1u, htau_idem]
    simp [permWord, tau, DataPerm.swap_left]
  refine And.intro ?_ ?_
  . have h1 : Influencing f d (u ++ [(sigma, d)]) <-> Influencing f d (substData d e1 u ++ [(sigma, d)]) := by
      simp only [Influencing, lemma52_memorable_ext hinv hd hs, lemma53_vulnerable_ext hinv hn hd hs]
    have h2 : Influencing f d (substData d e1 u ++ [(sigma, d)]) <->
        Influencing f (tau.toFun d) (permWord tau (substData d e1 u ++ [(sigma, d)])) := by
      simp only [Influencing, memorable_perm_iff hinv, vulnerable_perm_iff hinv]
    rw [hperm_eq, DataPerm.swap_left] at h2
    exact h1.trans h2
  . intro x hx
    have hxd : Not (x = d) := fun h => hd (by rw [<- h]; exact (mem_ifl_iff.mp hx).2)
    have hxe1 : Not (x = e1) := fun h => hne_e1u (by rw [<- h]; exact (mem_ifl_iff.mp hx).1)
    have h1 : Influencing f x (u ++ [(sigma, d)]) <-> Influencing f x (substData d e1 u ++ [(sigma, d)]) := by
      simp only [Influencing, lemma52_memorable_ext hinv hd hs, lemma53_vulnerable_ext hinv hn hd hs]
    have h2 : Influencing f x (substData d e1 u ++ [(sigma, d)]) <->
        Influencing f (tau.toFun x) (permWord tau (substData d e1 u ++ [(sigma, d)])) := by
      simp only [Influencing, memorable_perm_iff hinv, vulnerable_perm_iff hinv]
    rw [hperm_eq, DataPerm.swap_other hxd hxe1] at h2
    exact h1.trans h2

/-- Helper for Lemma 12: when `d` is not influencing in `u` and `d0` is not influencing in `u0q`,
    extending `u` with `(sigma, d)` and `u0q` with `(sigma, d0)` produces matching `ifl` lists
    under `fun z => if z = d0 then d else pi.toFun z`. -/
private theorem ifl_ext_fresh_sync {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    {u u0q : Dataword Sigma D} {pi : DataPerm D} {sigma : Sigma} {d d0 : D}
    (hL : forall v, fOutLz f ((u.length : Int) - (u0q.length : Int)) (permWord pi u0q) v = fOutL f u v)
    (haifl : aifl f (permWord pi u0q) = aifl f u)
    (hR : forall w v1 v2, fOutR f (u ++ w) v1 = fOutR f (u ++ w) v2 <->
      fOutR f (permWord pi u0q ++ w) v1 = fOutR f (permWord pi u0q ++ w) v2)
    (hd : Not (Influencing f d u)) (hd0 : Not (Influencing f d0 u0q)) :
    ifl f (u ++ [(sigma, d)]) =
      (ifl f (u0q ++ [(sigma, d0)])).map (fun z => if z = d0 then d else pi.toFun z) := by
  let avoid := d :: d0 :: pi.toFun d0 :: (dataVals u ++ dataVals u0q ++ (dataVals u0q).map pi.toFun)
  let e1 := Infinite.fresh avoid
  have he1_not : Not (LMem e1 avoid) := Infinite.fresh_not_mem avoid
  have he1_d : Not (e1 = d) := fun h => he1_not (by simp [avoid, h])
  have he1_pid0 : Not (e1 = pi.toFun d0) := fun h => he1_not (by simp [avoid, h])
  have he1_u : Not (LMem e1 (dataVals u)) := fun h => he1_not (by simp [avoid, h])
  have he1_piu0q : Not (LMem e1 ((dataVals u0q).map pi.toFun)) := fun h =>
    he1_not (by simp [avoid, h])
  let e2 := pi.invFun e1
  have he2_d0 : Not (e2 = d0) := fun h => he1_pid0 (by rw [<- h]; exact (pi.right_inv e1).symm)
  have he2_u0q : Not (LMem e2 (dataVals u0q)) := fun h => he1_piu0q (by
    refine List.mem_map.mpr (Exists.intro e2 (And.intro h (pi.right_inv e1))))
  have hs1 := ifl_ext_swap_fresh hinv hn (sigma := sigma) hd he1_d he1_u
  have hs2 := ifl_ext_swap_fresh hinv hn (sigma := sigma) hd0 he2_d0 he2_u0q
  have h11 := lemma11_part1_with hinv hn hL haifl hR [(sigma, e1)]
  have haifl11 : aifl f (permWord pi (u0q ++ [(sigma, e2)])) = aifl f (u ++ [(sigma, e1)]) := by
    simpa [permWord, e2, DataPerm.symm, pi.right_inv] using h11.2.1
  have hifl11 : (ifl f (u0q ++ [(sigma, e2)])).map pi.toFun = ifl f (u ++ [(sigma, e1)]) := by
    rw [<- map_fst_aifl f (u ++ [(sigma, e1)]), <- haifl11, map_fst_aifl, ifl_perm hinv]
  have hinf11 : forall z,
      (z = e2 \/ LMem z (ifl f u0q)) ->
      (Influencing f (pi.toFun z) (u ++ [(sigma, e1)]) <->
        Influencing f z (u0q ++ [(sigma, e2)])) := by
    intro z hz
    have hmem_z : LMem z (dataVals (u0q ++ [(sigma, e2)])) := by
      simp only [LMem, dataVals, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton]
      rcases hz with rfl | hzu
      . exact Or.inr rfl
      . exact Or.inl (mem_ifl_iff.mp hzu).1
    have hmem_piz : LMem (pi.toFun z) (dataVals (u ++ [(sigma, e1)])) := by
      simp only [LMem, dataVals, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_singleton]
      rcases hz with rfl | hzu
      . exact Or.inr (pi.right_inv e1)
      . have hifl_u : (ifl f u0q).map pi.toFun = ifl f u := by
          rw [<- map_fst_aifl f u, <- haifl, map_fst_aifl, ifl_perm hinv]
        have hm_u : LMem (pi.toFun z) (ifl f u) := by
          rw [<- hifl_u]; exact List.mem_map.mpr (Exists.intro z (And.intro hzu rfl))
        exact Or.inl (mem_ifl_iff.mp hm_u).1
    constructor
    . intro hinf
      have hm1 := mem_ifl_iff.mpr (And.intro hmem_piz hinf)
      rw [<- hifl11] at hm1
      cases List.mem_map.mp hm1 with | intro w hw =>
      rw [pi.toFun_inj hw.2] at hw
      exact (mem_ifl_iff.mp hw.1).2
    . intro hinf
      have hm2 := mem_ifl_iff.mpr (And.intro hmem_z hinf)
      have hm1 : LMem (pi.toFun z) (ifl f (u ++ [(sigma, e1)])) := by
        rw [<- hifl11]; exact List.mem_map.mpr (Exists.intro z (And.intro hm2 rfl))
      exact (mem_ifl_iff.mp hm1).2
  have hsync_d : Influencing f d (u ++ [(sigma, d)]) <-> Influencing f d0 (u0q ++ [(sigma, d0)]) := by
    have h1 := hs1.1
    have h2 := hinf11 e2 (Or.inl rfl)
    rw [pi.right_inv e1] at h2
    exact h1.trans (h2.trans hs2.1.symm)
  have hifl_u : (ifl f u0q).map pi.toFun = ifl f u := by
    rw [<- map_fst_aifl f u, <- haifl, map_fst_aifl, ifl_perm hinv]
  have hsync_x : forall x, LMem x (ifl f u0q) ->
      (Influencing f (pi.toFun x) (u ++ [(sigma, d)]) <-> Influencing f x (u0q ++ [(sigma, d0)])) := by
    intro x hx
    have hpix : LMem (pi.toFun x) (ifl f u) := by
      rw [<- hifl_u]; exact List.mem_map.mpr (Exists.intro x (And.intro hx rfl))
    exact (hs1.2 (pi.toFun x) hpix).trans ((hinf11 x (Or.inr hx)).trans (hs2.2 x hx).symm)
  have hnd_u : Not (LMem d (ifl f u)) := fun h => hd (mem_ifl_iff.mp h).2
  have hnd_u0q : Not (LMem d0 (ifl f u0q)) := fun h => hd0 (mem_ifl_iff.mp h).2
  let stepFn : D -> D := fun z => if z = d0 then d else pi.toFun z
  have htail : (ifl f u).filter (fun z => !decide (z = d) &&
        @decide (Influencing f z (u ++ [(sigma, d)])) (Classical.propDecidable _)) =
      ((ifl f u0q).filter (fun z => !decide (z = d0) &&
        @decide (Influencing f z (u0q ++ [(sigma, d0)])) (Classical.propDecidable _))).map stepFn := by
    rw [<- hifl_u, List.filter_map]
    have hcongr_map : ((ifl f u0q).filter (fun z => !decide (z = d0) &&
          @decide (Influencing f z (u0q ++ [(sigma, d0)])) (Classical.propDecidable _))).map stepFn =
        ((ifl f u0q).filter (fun z => !decide (z = d0) &&
          @decide (Influencing f z (u0q ++ [(sigma, d0)])) (Classical.propDecidable _))).map pi.toFun := by
      refine List.map_congr_left (fun z hz => ?_)
      have hz0 : LMem z (ifl f u0q) := (List.mem_filter.mp hz).1
      have hne0 : Not (z = d0) := fun heq => hnd_u0q (by rw [<- heq]; exact hz0)
      simp [stepFn, hne0]
    rw [hcongr_map]
    congr 1
    refine List.filter_congr (fun z hz => ?_)
    have hne0 : Not (z = d0) := fun heq => hnd_u0q (by rw [<- heq]; exact hz)
    have hnep : Not (pi.toFun z = d) := fun heq => hnd_u (by
      rw [<- heq, <- hifl_u]; exact List.mem_map.mpr (Exists.intro z (And.intro hz rfl)))
    simp only [Function.comp_def, hne0, hnep, decide_false, Bool.not_false, Bool.true_and]
    by_cases hinf_z : Influencing f z (u0q ++ [(sigma, d0)])
    . have hinf_pz := (hsync_x z hz).mpr hinf_z
      rw [@decide_eq_true _ (Classical.propDecidable _) hinf_pz,
          @decide_eq_true _ (Classical.propDecidable _) hinf_z]
    . have hinf_pz : Not (Influencing f (pi.toFun z) (u ++ [(sigma, d)])) :=
        fun h => hinf_z ((hsync_x z hz).mp h)
      rw [@decide_eq_false _ (Classical.propDecidable _) hinf_pz,
          @decide_eq_false _ (Classical.propDecidable _) hinf_z]
  rw [ifl_append_singleton, ifl_append_singleton, htail]
  by_cases hinf_d : Influencing f d (u ++ [(sigma, d)])
  . have hinf_d0 := hsync_d.mp hinf_d
    rw [@decide_eq_true _ (Classical.propDecidable _) hinf_d,
        @decide_eq_true _ (Classical.propDecidable _) hinf_d0]
    simp [stepFn]
  . have hinf_d0 : Not (Influencing f d0 (u0q ++ [(sigma, d0)])) := fun h => hinf_d (hsync_d.mpr h)
    rw [@decide_eq_false _ (Classical.propDecidable _) hinf_d,
        @decide_eq_false _ (Classical.propDecidable _) hinf_d0]
    simp [stepFn]

/-- Single-step invariant of Construction 14 (`S_{ifl}`). -/
theorem ssrtIfl_step_spec {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D)
    (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (q : (ssrtIfl f hinv hn C E).Q)
    (val : SSRTVal (ssrtIfl f hinv hn C E).R (ssrtIfl f hinv hn C E).X Gamma D)
    (u : Dataword Sigma D) (sigma : Sigma) (d : D)
    (hcls : q.cls = C.repOf u)
    (hlen : q.ptr.length = (ifl f u).length)
    (hreg : forall (k : Nat) (hk1 : k < q.ptr.length) (hk2 : k < (ifl f u).length),
      val.reg (q.ptr[k]'hk1) = some ((ifl f u)[k]'hk2)) :
    Exists fun q' : (ssrtIfl f hinv hn C E).Q =>
    Exists fun val' : SSRTVal (ssrtIfl f hinv hn C E).R (ssrtIfl f hinv hn C E).X Gamma D =>
      stepSSRT (ssrtIfl f hinv hn C E) (q, val, u.length) (sigma, d) =
        some (q', val', u.length + 1) /\
      q'.cls = C.repOf (u ++ [(sigma, d)]) /\
      q'.ptr.length = (ifl f (u ++ [(sigma, d)])).length /\
      (forall (j : Nat) (hj1 : j < q'.ptr.length) (hj2 : j < (ifl f (u ++ [(sigma, d)])).length),
        val'.reg (q'.ptr[j]'hj1) = some ((ifl f (u ++ [(sigma, d)]))[j]'hj2)) := by
  let S := ssrtIfl f hinv hn C E
  let I := listMaxNat (C.reps.map (fun w => (ifl f w).length))
  let clsLen : Fin C.reps.length -> Nat := fun c => (ifl f C.reps[c]).length
  let u0q := E.eqWord C.reps[q.cls]
  have heqv_u_rep : EquivF f u C.reps[q.cls] := by
    rw [congrArg (fun c => C.reps[c]) hcls]
    exact C.repOf_spec u
  have heqv_u_u0q : EquivF f u u0q :=
    equivF_trans hinv heqv_u_rep (equivF_symm hinv (eqWord_equivF f E C.reps[q.cls]))
  cases heqv_u_u0q with | intro pi hpi =>
  have hlen_u0q : (ifl f u0q).length = (ifl f u).length := by
    rw [<- map_fst_aifl f u, <- hpi.2.1, map_fst_aifl, ifl_perm hinv, List.length_map]
  have hifl_map : (ifl f u0q).map pi.toFun = ifl f u := by
    rw [<- map_fst_aifl f u, <- hpi.2.1, map_fst_aifl, ifl_perm hinv]
  have hpi_elem : forall r (hr : r < (ifl f u).length),
      pi.toFun (E.canon (r + 1)) = (ifl f u)[r]'hr := by
    intro r hr
    have hr0 : r < (ifl f u0q).length := by rw [hlen_u0q]; exact hr
    rw [<- eqWord_ifl_getElem hinv E C.reps[q.cls] r hr0]
    have hget_congr : forall (l : List D) (hl : l = ifl f u) (h1 : r < l.length) (h2 : r < (ifl f u).length),
        l[r]'h1 = (ifl f u)[r]'h2 := by
      intro l hl h1 h2; subst hl; rfl
    have hm : ((ifl f u0q).map pi.toFun)[r]'(by rw [List.length_map, hlen_u0q]; exact hr) =
        (ifl f u)[r]'hr := hget_congr _ hifl_map _ hr
    have hm_map : ((ifl f u0q).map pi.toFun)[r]'(by rw [List.length_map, hlen_u0q]; exact hr) =
        pi.toFun ((ifl f u0q)[r]'hr0) := List.getElem_map ..
    rw [hm_map] at hm
    exact hm
  have htrans_mem : forall idx : Fin (q.ptr.length + 1),
      LMem (mkIflTransition f hinv hn C E q sigma idx) S.transitions := by
    intro idx
    simp only [S, ssrtIfl, LMem, List.mem_flatMap, List.mem_map]
    refine Exists.intro q (And.intro (mem_allIflStates q) ?_)
    refine Exists.intro sigma (And.intro (FiniteAlpha.mem_elems sigma) ?_)
    exact Exists.intro idx (And.intro (List.mem_finRange idx) rfl)
  by_cases hd_mem : LMem d (ifl f u)
  . cases List.getElem_of_mem hd_mem with | intro k hk =>
    have hk1 : k < (ifl f u).length := hk.1
    let idx : Fin (q.ptr.length + 1) := Fin.mk (k + 1) (by omega)
    let t := mkIflTransition f hinv hn C E q sigma idx
    have hguard : evalGuard d val.reg t.guard = true := by
      change evalGuard d (val.reg : Fin I -> Option D) (iflBranchGuard q.ptr idx) = true
      have hk_ptr : k < q.ptr.length := by omega
      dsimp only [iflBranchGuard, idx]
      have h_ite : (if hk : k < q.ptr.length then
            andGuardList ((List.finRange q.ptr.length).map (fun j =>
              if j.val = k then .eqReg (q.ptr[j]) else .neReg (q.ptr[j])))
          else .ff) =
          andGuardList ((List.finRange q.ptr.length).map (fun j =>
            if j.val = k then .eqReg (q.ptr[j]) else .neReg (q.ptr[j]))) := by
        simp only [hk_ptr, dite_true]
      rw [h_ite]
      refine (@evalGuard_andGuardList (Fin I) D _ d val.reg _).mpr ?_
      intro g hg
      simp only [List.mem_map] at hg
      cases hg with | intro j hj =>
      have hj_lt : j.val < q.ptr.length := j.isLt
      have hj_ifl : j.val < (ifl f u).length := by omega
      have hj_reg := hreg j.val j.isLt hj_ifl
      by_cases hjk : j.val = k
      . simp only [hjk, ite_true] at hj
        rw [<- hj.2]
        simp only [evalGuard]
        have hreg_j : val.reg (q.ptr[j]) = some ((ifl f u)[j.val]'hj_ifl) := hj_reg
        rw [hreg_j]
        simp only [beq_iff_eq, hjk]
        exact hk.2.symm
      . simp only [hjk, ite_false] at hj
        rw [<- hj.2]
        simp only [evalGuard]
        have hreg_j : val.reg (q.ptr[j]) = some ((ifl f u)[j.val]'hj_ifl) := hj_reg
        rw [hreg_j]
        have hne_d : Not (d = (ifl f u)[j.val]'hj_ifl) := by
          intro heq
          rw [<- hk.2] at heq
          have keq := getElem_inj_of_nodup (nodup_ifl f u) hk.1 hj_ifl heq
          exact hjk keq.symm
        simp [bne, beq_false_of_ne hne_d]
    have hfind : findTransition S.transitions q sigma d val.reg = some t :=
      findTransition_eq_some_of_mem S (htrans_mem idx) rfl rfl hguard
    have hstep : stepSSRT S (q, val, u.length) (sigma, d) =
        some (applyTransition t u.length d val) := by
      simp only [stepSSRT, hfind]
      have hall : allVarsDefinedB S.vars u.length d val t.ud = true := rfl
      rw [hall]; rfl
    let q' := mkIflNextState f hinv hn C E q sigma idx
    let val' := (applyTransition t u.length d val).2.1
    let uNext := u0q ++ [(sigma, E.canon (k + 1))]
    have h11 := lemma11_part1_with hinv hn hpi.1 hpi.2.1 hpi.2.2 [(sigma, d)]
    have hpi_d : pi.symm.toFun d = E.canon (k + 1) := by
      rw [<- hk.2, <- hpi_elem k hk.1]; exact pi.left_inv _
    have hp_sd : permWord pi.symm [(sigma, d)] = [(sigma, E.canon (k + 1))] := by
      change [(sigma, pi.symm.toFun d)] = [(sigma, E.canon (k + 1))]
      rw [hpi_d]
    have heqv_next : EquivF f (u ++ [(sigma, d)]) uNext := by
      refine Exists.intro pi ?_
      have h11' := h11
      rw [hp_sd] at h11'
      exact h11'
    have haifl_next : aifl f (permWord pi uNext) = aifl f (u ++ [(sigma, d)]) := by
      have h11' := h11.2.1
      rw [hp_sd] at h11'
      exact h11'
    have hifl_next : (ifl f uNext).map pi.toFun = ifl f (u ++ [(sigma, d)]) := by
      rw [<- map_fst_aifl f (u ++ [(sigma, d)]), <- haifl_next, map_fst_aifl, ifl_perm hinv]
    have hlen_next : (ifl f uNext).length = (ifl f (u ++ [(sigma, d)])).length := by
      rw [<- hifl_next, List.length_map]
    have hcls_q' : q'.cls = C.repOf uNext := rfl
    have hlen_rep : (ifl f uNext).length = (ifl f C.reps[C.repOf uNext]).length := by
      have heqv_rep := C.repOf_spec uNext
      cases heqv_rep with | intro pir hpir =>
      rw [<- map_fst_aifl f uNext, <- hpir.2.1, map_fst_aifl, ifl_perm hinv, List.length_map]
    refine Exists.intro q' (Exists.intro val' (And.intro hstep (And.intro ?_ (And.intro ?_ ?_))))
    . have hrep_eq : C.repOf (u ++ [(sigma, d)]) = C.repOf uNext :=
        (classSystem_repOf_eq_iff (lemma8_equivF_equivalence hinv) C (u ++ [(sigma, d)]) uNext).mpr
          heqv_next
      exact hcls_q'.trans hrep_eq.symm
    . rw [q'.ptr_len, congrArg (fun c => (ifl f C.reps[c]).length) hcls_q', <- hlen_rep, hlen_next]
    . intro j hj1 hj2
      have hj_next : j < (ifl f uNext).length := by rw [hlen_next]; exact hj2
      have hx_mem : LMem ((ifl f uNext)[j]'hj_next) (ifl f uNext) := List.getElem_mem hj_next
      have hcases := iflNext_mem_cases hinv hn C E q sigma idx hx_mem
      have hr : Exists fun r : Nat => r < q.ptr.length /\
          (ifl f uNext)[j]'hj_next = E.canon (r + 1) := by
        rcases hcases with h0 | hr
        . cases h0.1
        . exact hr
      cases hr with | intro r hr =>
      have hr1 : r < q.ptr.length := hr.1
      have hr_u : r < (ifl f u).length := by omega
      have hptr_j : q'.ptr[j]'hj1 = q.ptr[r]'hr.1 := by
        have hget : q'.ptr[j]'hj1 = iflPtrOfElem E.canon q.ptr (ifl f uNext)
            (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_next)
              (equivF_infl_bound hinv C uNext))
            ((ifl f uNext)[j]'hj_next) :=
          mkIflNextPtrList_getElem f hinv C E q sigma idx j hj1 hj_next
        rw [hget]
        simp only [iflPtrOfElem, hr.2, findCanonIdx_eq_some E.canon_inj hr.1]
        simp only [hr1, dite_true]
      have hassign_nil : t.assignRegs = [] := by
        simp [t, mkIflTransition, mkIflAssignRegs, idx]
      have hval'_reg : val'.reg (q.ptr[r]'hr.1) = val.reg (q.ptr[r]'hr.1) := by
        simp only [val', applyTransition, hassign_nil, memListB, List.any_nil, Bool.false_eq_true,
          ite_false]
      rw [hptr_j, hval'_reg, hreg r hr.1 hr_u]
      congr 1
      have hm_j : ((ifl f uNext).map pi.toFun)[j]'(by simpa using hj_next) =
          (ifl f (u ++ [(sigma, d)]))[j]'hj2 := by congr 1
      rw [List.getElem_map, hr.2, hpi_elem r hr_u] at hm_j
      exact hm_j
  . let idx : Fin (q.ptr.length + 1) := Fin.mk 0 (Nat.zero_lt_succ _)
    let t := mkIflTransition f hinv hn C E q sigma idx
    have hguard : evalGuard d val.reg t.guard = true := by
      change evalGuard d (val.reg : Fin I -> Option D) (iflBranchGuard q.ptr idx) = true
      dsimp only [iflBranchGuard, idx]
      refine (@evalGuard_andGuardList (Fin I) D _ d val.reg _).mpr ?_
      intro g hg
      simp only [List.mem_map] at hg
      cases hg with | intro ptr_j hptr_j =>
      cases List.getElem_of_mem hptr_j.1 with | intro j hj =>
      have hj1 : j < q.ptr.length := hj.1
      have hj_ifl : j < (ifl f u).length := by omega
      have hreg_j := hreg j hj.1 hj_ifl
      rw [<- hptr_j.2]
      simp only [evalGuard]
      have hj_val : val.reg ptr_j = some ((ifl f u)[j]'hj_ifl) := by
        rw [<- hj.2]; exact hreg_j
      rw [hj_val]
      have hne_d : Not (d = (ifl f u)[j]'hj_ifl) := fun heq =>
        hd_mem (by rw [heq]; exact List.getElem_mem hj_ifl)
      simp [bne, beq_false_of_ne hne_d]
    have hfind : findTransition S.transitions q sigma d val.reg = some t :=
      findTransition_eq_some_of_mem S (htrans_mem idx) rfl rfl hguard
    have hstep : stepSSRT S (q, val, u.length) (sigma, d) =
        some (applyTransition t u.length d val) := by
      simp only [stepSSRT, hfind]
      have hall : allVarsDefinedB S.vars u.length d val t.ud = true := rfl
      rw [hall]; rfl
    let q' := mkIflNextState f hinv hn C E q sigma idx
    let val' := (applyTransition t u.length d val).2.1
    have hnot_d : Not (Influencing f d u) := fun h => hd_mem (mem_ifl_of_influencing hinv hn h)
    have hnot_c0 : Not (Influencing f (E.canon 0) u0q) := by
      intro h
      exact canon0_not_mem_ifl hinv E C.reps[q.cls] (mem_ifl_of_influencing hinv hn h)
    let uNext := u0q ++ [(sigma, E.canon 0)]
    have heqv_next : EquivF f (u ++ [(sigma, d)]) uNext :=
      lemma11_part2 hinv hn (Exists.intro pi hpi) hnot_d hnot_c0
    have hifl_sync := ifl_ext_fresh_sync hinv hn hpi.1 hpi.2.1 hpi.2.2 hnot_d hnot_c0
      (sigma := sigma)
    have hlen_next : (ifl f uNext).length = (ifl f (u ++ [(sigma, d)])).length := by
      rw [hifl_sync, List.length_map]
    have hcls_q' : q'.cls = C.repOf uNext := rfl
    have hlen_rep : (ifl f uNext).length = (ifl f C.reps[C.repOf uNext]).length := by
      have heqv_rep := C.repOf_spec uNext
      cases heqv_rep with | intro pir hpir =>
      rw [<- map_fst_aifl f uNext, <- hpir.2.1, map_fst_aifl, ifl_perm hinv, List.length_map]
    refine Exists.intro q' (Exists.intro val' (And.intro hstep (And.intro ?_ (And.intro ?_ ?_))))
    . have hrep_eq : C.repOf (u ++ [(sigma, d)]) = C.repOf uNext :=
        (classSystem_repOf_eq_iff (lemma8_equivF_equivalence hinv) C (u ++ [(sigma, d)]) uNext).mpr
          heqv_next
      exact hcls_q'.trans hrep_eq.symm
    . rw [q'.ptr_len, congrArg (fun c => (ifl f C.reps[c]).length) hcls_q', <- hlen_rep, hlen_next]
    . intro j hj1 hj2
      have hj_next : j < (ifl f uNext).length := by rw [hlen_next]; exact hj2
      have hx_mem : LMem ((ifl f uNext)[j]'hj_next) (ifl f uNext) := List.getElem_mem hj_next
      have hm_j : ((ifl f uNext).map (fun z => if z = E.canon 0 then d else pi.toFun z))[j]'(by
            simpa using hj_next) = (ifl f (u ++ [(sigma, d)]))[j]'hj2 := by
        congr 1; exact hifl_sync.symm
      rw [List.getElem_map] at hm_j
      rcases iflNext_mem_cases hinv hn C E q sigma idx hx_mem with h0 | hr
      . have hfree := iflFreeRegs_head_of_canon0 hinv C E q.ptr_nodup uNext (by rw [<- h0.2]; exact hx_mem)
        cases hfree with | intro _ hfr =>
        cases hfr with | intro r_reuse hr_reuse =>
        have hfn_c0 : findCanonIdx E.canon q.ptr.length ((ifl f uNext)[j]'hj_next) = none := by
          by_cases hnone : findCanonIdx E.canon q.ptr.length ((ifl f uNext)[j]'hj_next) = none
          . exact hnone
          . exfalso
            cases hs : findCanonIdx E.canon q.ptr.length ((ifl f uNext)[j]'hj_next) with
            | none => exact hnone hs
            | some kx =>
                have hkx := (findCanonIdx_spec E.canon q.ptr.length _).1 kx hs
                rw [h0.2] at hkx
                have hc := E.canon_inj 0 (kx + 1) hkx.2; cases hc
        have hptr_j : q'.ptr[j]'hj1 = r_reuse := by
          have hget : q'.ptr[j]'hj1 = iflPtrOfElem E.canon q.ptr (ifl f uNext)
              (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_next)
                (equivF_infl_bound hinv C uNext))
              ((ifl f uNext)[j]'hj_next) :=
            mkIflNextPtrList_getElem f hinv C E q sigma idx j hj1 hj_next
          rw [hget]
          simp only [iflPtrOfElem, hfn_c0]
          cases hfl : iflFreeRegs E.canon q.ptr (ifl f uNext) with
          | nil => rw [hfl] at hr_reuse; cases hr_reuse.1
          | cons r0 _ => rw [hfl] at hr_reuse; exact Option.some.inj hr_reuse.1
        have hassign_eq : t.assignRegs = [r_reuse] := by
          have hmb : memListB (E.canon 0) (ifl f uNext) = true :=
            (memListB_eq_true_iff _ _).mpr (by rw [<- h0.2]; exact hx_mem)
          change mkIflAssignRegs f C E q sigma idx = [r_reuse]
          rw [mkIflAssignRegs_zero_of_canon0 f C E q sigma idx rfl hmb]
          cases hfl : iflFreeRegs E.canon q.ptr (ifl f uNext) with
          | nil => rw [hfl] at hr_reuse; cases hr_reuse.1
          | cons r0 _ => rw [hfl] at hr_reuse; rw [Option.some.inj hr_reuse.1]
        have hval'_r : val'.reg r_reuse = some d := by
          simp only [val', applyTransition, hassign_eq, memListB, List.any_cons, List.any_nil,
            beq_self_eq_true, Bool.or_false, ite_true]
        rw [hptr_j, hval'_r]
        have hd_eq : (ifl f (u ++ [(sigma, d)]))[j]'hj2 = d := by
          rw [<- hm_j, h0.2]; simp
        rw [hd_eq]
      . cases hr with | intro r hr =>
        have hr1 : r < q.ptr.length := hr.1
        have hr_u : r < (ifl f u).length := by omega
        have hptr_j : q'.ptr[j]'hj1 = q.ptr[r]'hr.1 := by
          have hget : q'.ptr[j]'hj1 = iflPtrOfElem E.canon q.ptr (ifl f uNext)
              (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_next)
                (equivF_infl_bound hinv C uNext))
              ((ifl f uNext)[j]'hj_next) :=
            mkIflNextPtrList_getElem f hinv C E q sigma idx j hj1 hj_next
          rw [hget]
          simp only [iflPtrOfElem, hr.2, findCanonIdx_eq_some E.canon_inj hr.1]
          simp only [hr1, dite_true]
        have hnot_mem_assign : Not (LMem (q.ptr[r]'hr.1) t.assignRegs) := by
          intro hmem_a
          change LMem (q.ptr[r]'hr.1) (mkIflAssignRegs f C E q sigma idx) at hmem_a
          cases hc0_b : memListB (E.canon 0) (ifl f uNext) with
          | true =>
              have hc0_mem : LMem (E.canon 0) (ifl f uNext) := (memListB_eq_true_iff _ _).mp hc0_b
              have hfree := iflFreeRegs_head_of_canon0 hinv C E q.ptr_nodup uNext hc0_mem
              cases hfree with | intro _ hfr =>
              cases hfr with | intro r_reuse hr_reuse =>
              rw [mkIflAssignRegs_zero_of_canon0 f C E q sigma idx rfl hc0_b] at hmem_a
              cases hfl : iflFreeRegs E.canon q.ptr (ifl f uNext) with
              | nil => rw [hfl] at hr_reuse; cases hr_reuse.1
              | cons r0 _ =>
                  have hfl' : iflFreeRegs E.canon q.ptr
                      (ifl f (E.eqWord C.reps[q.cls] ++ [(sigma, E.canon idx.val)])) = r0 :: _ := hfl
                  rw [hfl'] at hmem_a
                  rw [hfl] at hr_reuse
                  have heq_r : q.ptr[r]'hr.1 = r_reuse := by
                    simp only [List.mem_singleton] at hmem_a
                    rw [hmem_a]; exact Option.some.inj hr_reuse.1
                  apply hr_reuse.2
                  rw [<- heq_r]
                  simp only [iflKeptRegs, LMem, List.mem_filterMap]
                  refine Exists.intro (Fin.mk r hr.1) (And.intro (List.mem_finRange (Fin.mk r hr.1)) ?_)
                  have hmb : memListB (E.canon (r + 1)) (ifl f uNext) = true :=
                    (memListB_eq_true_iff _ _).mpr (by rw [<- hr.2]; exact hx_mem)
                  simp only [hmb, ite_true, Option.some.injEq]
                  rfl
          | false =>
              rw [mkIflAssignRegs_zero_of_not_canon0 f C E q sigma idx hc0_b] at hmem_a
              cases hmem_a
        have hmb_false : memListB (q.ptr[r]'hr.1) t.assignRegs = false := by
          by_cases hm : memListB (q.ptr[r]'hr.1) t.assignRegs = true
          . exact absurd ((memListB_eq_true_iff _ _).mp hm) hnot_mem_assign
          . exact Bool.eq_false_iff.mpr hm
        have hval'_r : val'.reg (q.ptr[r]'hr.1) = val.reg (q.ptr[r]'hr.1) := by
          simp only [val', applyTransition, hmb_false, Bool.false_eq_true, ite_false]
        rw [hptr_j, hval'_r, hreg r hr.1 hr_u]
        congr 1
        have hne_0 : Not (E.canon (r + 1) = E.canon 0) := fun h => by
          have hc := E.canon_inj (r + 1) 0 h; cases hc
        rw [hr.2] at hm_j
        simp only [hne_0, ite_false] at hm_j
        rw [<- hpi_elem r hr_u, hm_j]

-- Helper: reverse (`snoc`) induction principle on lists.
private theorem list_snoc_ind {alpha : Type} (P : List alpha -> Prop)
    (hbase : P []) (hstep : forall xs x, P xs -> P (xs ++ [x])) : forall xs, P xs := by
  intro xs
  rw [<- List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact hbase
  | cons y ys ih =>
      rw [List.reverse_cons]
      exact hstep ys.reverse y ih

/-- Lemma 12: on any input word `u`, `ssrtIfl` reaches `(q, val, |u|)` such that `q.cls = C.repOf u`
    and `val.reg (q.ptr[k]) = some ((ifl f u)[k])` for every `k < |ifl_f(u)|`. -/
theorem lemma12_ssrtIfl {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D)
    (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (C : ClassSystem (EquivF f)) (E : EqualizingScheme f) (u : Dataword Sigma D) :
    Exists fun q : (ssrtIfl f hinv hn C E).Q =>
    Exists fun val : SSRTVal (ssrtIfl f hinv hn C E).R (ssrtIfl f hinv hn C E).X Gamma D =>
      runSSRT (ssrtIfl f hinv hn C E) u = some (q, val, u.length) /\
      q.cls = C.repOf u /\
      q.ptr.length = (ifl f u).length /\
      (forall (k : Nat) (hk1 : k < q.ptr.length) (hk2 : k < (ifl f u).length),
        val.reg (q.ptr[k]'hk1) = some ((ifl f u)[k]'hk2)) := by
  let S := ssrtIfl f hinv hn C E
  refine list_snoc_ind (fun w => Exists fun q : S.Q =>
    Exists fun val : SSRTVal S.R S.X Gamma D =>
      runSSRT S w = some (q, val, w.length) /\ q.cls = C.repOf w /\
      q.ptr.length = (ifl f w).length /\
      (forall (k : Nat) (hk1 : k < q.ptr.length) (hk2 : k < (ifl f w).length),
        val.reg (q.ptr[k]'hk1) = some ((ifl f w)[k]'hk2))) ?_ ?_ u
  . refine Exists.intro S.q0 (Exists.intro initSSRTVal (And.intro rfl (And.intro rfl (And.intro ?_ ?_))))
    . simp [S, ssrtIfl, ifl, uniqRevData, dataVals, dedupList]
    . intro k hk1 _; simp [S, ssrtIfl] at hk1
  . intro w sd ih
    cases sd with | mk sigma d =>
    cases ih with | intro q hq =>
    cases hq with | intro val hval =>
    have hstep := ssrtIfl_step_spec f hinv hn C E q val w sigma d hval.2.1 hval.2.2.1 hval.2.2.2
    cases hstep with | intro q' hq' =>
    cases hq' with | intro val' hval' =>
    refine Exists.intro q' (Exists.intro val' (And.intro ?_ hval'.2))
    simp only [runSSRT] at hval |-
    rw [runSSRTFrom_append, hval.1]
    dsimp only [runSSRTFrom]
    rw [hval'.1]
    simp only [List.length_append, List.length_singleton]

end EqualizingAndIflSSRT

end PNP.Praveen20

