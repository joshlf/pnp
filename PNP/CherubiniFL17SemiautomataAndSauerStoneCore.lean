/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hart78LogSpaceTransducerAndPadCore
import PNP.BaudruDLMRT22RationallyAdditiveCore
import PNP.OlkhovskyO21LinConjGrammarCore

/-!
# Binary Semiautomata, Missing State Automata, Sauer-Stone Fullness, and Prop 4 (Cherubini et al. 2017)

Pure-Lean (`ml = 0`, `R = 0`) foundation for:
- Alessandra Cherubini, Achille Frigeri, and Zuhua Liu,
  *"Composing short 3-compressing words on a 2-letter alphabet"*,
  *DMTCS* Vol. 19:1, Article 17 (2017), `doi:10.23638/dmtcs-19-1-17`, `arXiv:1406.1413`.

## Contents

1. **Binary Words, Factor Predicates, and Complete Semiautomata (`Definitions 1, 5, 6, 7`):**
   - `BinWord` pinned to `PNP.Hart78LogSpaceTransducerAndPadCore.Word`, `BinSemiAut` pinned to
     `PNP.Baudru21.FinAlpha`, `PNP.Baudru21.FinDFA`, and `PNP.Baudru21.FinDFA.run`, and image/missing
     lists backed by `PNP.OlkhovskyO21LinConjGrammarCore.dedupList`.
   - Exact identity `deficiency A w = (missingList A w).length` and factor monotonicity of deficiency.
   - Explicit `|Q| >= 4` guard: `not_3compressible_of_stateCount_le_3` and `stateCount_ge_4_of_3compressible`.
2. **Missing-Set Transition Calculus (`mStep` and `mRun`, `Definition 5` & `3MSA`):**
   - Inductive `mStep` / `mRun` calculus characterizing `M(Q1, w) = Q \ ((Q \ Q1) * w)` together with
     `not_3compressible_of_missing_invariant` (3MSA soundness) and `deficiency_ge_3_of_triple` (P3MSA).
3. **Letter Classification (`Definitions 2-3`) and Uniform `mStep` Laws:**
   - `IsPerm`, `IsType1`, `IsType2`, `IsType3`, `IsType4`, `LetterClass`, and single-letter `mStep` rules.
4. **Constructive Sauer-Stone (1991) `3`-Fullness (`kmp3DFA`, `collapsing3_imp_full3`):**
   - Explicit 4-state KMP factor DFA over `Fin 4` proving every `3`-collapsing word is `3`-full.
5. **Properness Classification (`Proposition 4`):**
   - Constructive collision-count decomposition (`df = 0, 1, 2`) proving every proper `3`-compressible
     semiautomaton has every letter in `LetterClass` (and not both permutations).
-/

set_option autoImplicit false

namespace PNP.CherubiniFL17

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.Baudru21
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Binary Words, Factor Matching, and Complete Semiautomata -/

/-- Binary words over `{a, b}` represented as `List Bool` (`false = a`, `true = b`). -/
abbrev BinWord := PNP.Hart78LogSpaceTransducerAndPadCore.Word

/-- Letter `a` in the binary alphabet `{a, b}`. -/
abbrev symA : Bool := false

/-- Letter `b` in the binary alphabet `{a, b}`. -/
abbrev symB : Bool := true

/-- Pure-ASCII list membership predicate. -/
abbrev LMem {alpha : Type} (x : alpha) (xs : List alpha) : Prop := Membership.mem xs x

/-- Dualize a binary symbol (`a <-> b`). -/
def dualSym (c : Bool) : Bool := !c

/-- Dualize a binary word (`a <-> b` letterwise). -/
def dualWord (w : BinWord) : BinWord := w.map dualSym

/-- `dualSym` is an involution. -/
@[simp] theorem dualSym_dualSym (c : Bool) : dualSym (dualSym c) = c := by
  cases c <;> rfl

/-- `dualWord` is an involution. -/
@[simp] theorem dualWord_dualWord (w : BinWord) : dualWord (dualWord w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      simp only [dualWord, List.map_cons, dualSym_dualSym]
      exact congrArg (List.cons c) ih

/-- `dualWord` distributes over append. -/
theorem dualWord_append (u v : BinWord) : dualWord (u ++ v) = dualWord u ++ dualWord v := by
  simp [dualWord, List.map_append]

/-- Contiguous factor relation: `u` occurs as a contiguous subword of `w`. -/
def IsFactor (u w : BinWord) : Prop :=
  Exists fun p : BinWord => Exists fun s : BinWord => w = p ++ u ++ s

/-- Decidable prefix checker on binary words. -/
def isPrefixBool : BinWord -> BinWord -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && isPrefixBool xs ys

/-- Exact specification of `isPrefixBool`. -/
theorem isPrefixBool_eq_true_iff (u w : BinWord) :
    isPrefixBool u w = true <-> Exists fun s : BinWord => w = u ++ s := by
  induction u generalizing w with
  | nil =>
      refine Iff.intro (fun _ => Exists.intro w rfl) (fun _ => rfl)
  | cons x xs ih =>
      cases w with
      | nil =>
          refine Iff.intro (fun h => by cases h) (fun h => by
            match h with | Exists.intro s hs => cases hs)
      | cons y ys =>
          simp only [isPrefixBool, Bool.and_eq_true, beq_iff_eq]
          refine Iff.intro ?_ ?_
          . intro h; match h with
            | And.intro hxy hpre =>
              subst hxy
              match (ih ys).mp hpre with
              | Exists.intro s hs => exact Exists.intro s (by rw [hs]; rfl)
          . intro h; match h with
            | Exists.intro s hs =>
            have hcons : y :: ys = x :: (xs ++ s) := hs
            injection hcons with hxy htl
            refine And.intro hxy.symm ((ih ys).mpr (Exists.intro s htl))

/-- Decidable contiguous factor checker on binary words. -/
def hasFactor : BinWord -> BinWord -> Bool
  | u, [] => u.isEmpty
  | u, y :: ys => isPrefixBool u (y :: ys) || hasFactor u ys

/-- Exact specification of `hasFactor`. -/
theorem hasFactor_eq_true_iff (u w : BinWord) : hasFactor u w = true <-> IsFactor u w := by
  induction w with
  | nil =>
      cases u with
      | nil =>
          refine Iff.intro (fun _ => Exists.intro [] (Exists.intro [] rfl)) (fun _ => rfl)
      | cons _ _ =>
          refine Iff.intro (fun h => by cases h) (fun h => by
            match h with
            | Exists.intro p (Exists.intro s hps) =>
              cases p with
              | nil => cases hps
              | cons _ _ => cases hps)
  | cons y ys ih =>
      simp only [hasFactor, Bool.or_eq_true, isPrefixBool_eq_true_iff, ih]
      refine Iff.intro ?_ ?_
      . intro h
        rcases h with Exists_s | Exists_ps
        . match Exists_s with
          | Exists.intro s hs => exact Exists.intro [] (Exists.intro s hs)
        . match Exists_ps with
          | Exists.intro p (Exists.intro s hps) =>
            exact Exists.intro (y :: p) (Exists.intro s (by simp [hps]))
      . intro h
        match h with
        | Exists.intro p (Exists.intro s hps) =>
        cases p with
        | nil => exact Or.inl (Exists.intro s (by simpa using hps))
        | cons z zs =>
            have hcons : y :: ys = z :: (zs ++ u ++ s) := by simpa [List.append_assoc] using hps
            injection hcons with _ htl
            exact Or.inr (Exists.intro zs (Exists.intro s (by simpa [List.append_assoc] using htl)))

/-- Transitivity of `IsFactor`. -/
theorem isFactor_trans {u v w : BinWord} (huv : IsFactor u v) (hvw : IsFactor v w) :
    IsFactor u w := by
  match huv, hvw with
  | Exists.intro p1 (Exists.intro s1 hv), Exists.intro p2 (Exists.intro s2 hw) =>
    refine Exists.intro (p2 ++ p1) (Exists.intro (s1 ++ s2) ?_)
    rw [hw, hv]
    simp [List.append_assoc]

/-- `IsFactor` is preserved by `dualWord`. -/
theorem isFactor_dual {u w : BinWord} (h : IsFactor u w) : IsFactor (dualWord u) (dualWord w) := by
  match h with
  | Exists.intro p (Exists.intro s hw) =>
    refine Exists.intro (dualWord p) (Exists.intro (dualWord s) ?_)
    rw [hw, dualWord_append, dualWord_append]

/-- A binary word is `3`-full if it contains every length-`3` binary word as a factor. -/
def Is3Full (w : BinWord) : Prop :=
  forall p0 p1 p2 : Bool, IsFactor [p0, p1, p2] w

/-- Complete deterministic binary semiautomaton `(Q, {a, b}, delta)`. -/
structure BinSemiAut where
  -- Finite state type.
  Q : Type
  -- Exhaustive duplicate-free state listing.
  [finQ : FinAlpha Q]
  -- Decidable state equality.
  [decQ : DecidableEq Q]
  -- Transition function `delta : Q -> Bool -> Q`.
  step : Q -> Bool -> Q

attribute [instance] BinSemiAut.finQ BinSemiAut.decQ

/-- Embed a `BinSemiAut` into `PNP.Baudru21.FinDFA Bool` with given start state. -/
def BinSemiAut.toFinDFA (A : BinSemiAut) (q0 : A.Q) : FinDFA Bool where
  Q := A.Q
  start := q0
  step := A.step
  accept _ := true

/-- Extract the underlying semiautomaton of a `PNP.Baudru21.FinDFA Bool`. -/
def ofFinDFA (d : FinDFA Bool) : BinSemiAut where
  Q := d.Q
  step := d.step

/-- Word action `q * w` executed via `PNP.Baudru21.FinDFA.run`. -/
def BinSemiAut.act (A : BinSemiAut) (q : A.Q) (w : BinWord) : A.Q :=
  (A.toFinDFA q).run q w

private theorem toFinDFA_run_indep (A : BinSemiAut) (q1 q2 s : A.Q) (w : BinWord) :
    (A.toFinDFA q1).run s w = (A.toFinDFA q2).run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Empty word acts trivially. -/
@[simp] theorem BinSemiAut.act_nil (A : BinSemiAut) (q : A.Q) : A.act q [] = q := rfl

/-- Single-step unfolding of `BinSemiAut.act`. -/
@[simp] theorem BinSemiAut.act_cons (A : BinSemiAut) (q : A.Q) (c : Bool) (w : BinWord) :
    A.act q (c :: w) = A.act (A.step q c) w := by
  change (A.toFinDFA q).run (A.step q c) w = (A.toFinDFA (A.step q c)).run (A.step q c) w
  exact toFinDFA_run_indep A q (A.step q c) (A.step q c) w

/-- Word action decomposes across concatenation via `FinDFA.run_append`. -/
theorem BinSemiAut.act_append (A : BinSemiAut) (q : A.Q) (u v : BinWord) :
    A.act q (u ++ v) = A.act (A.act q u) v := by
  change (A.toFinDFA q).run q (u ++ v) = (A.toFinDFA (A.act q u)).run (A.act q u) v
  rw [FinDFA.run_append (A.toFinDFA q) q u v]
  exact toFinDFA_run_indep A q (A.act q u) ((A.toFinDFA q).run q u) v

/-- Action of `ofFinDFA d` equals `d.run`. -/
theorem ofFinDFA_act (d : FinDFA Bool) (q : d.Q) (w : BinWord) :
    (ofFinDFA d).act q w = d.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
      have h1 : (ofFinDFA d).act q (c :: w) = (ofFinDFA d).act ((ofFinDFA d).step q c) w :=
        BinSemiAut.act_cons (ofFinDFA d) q c w
      rw [h1]
      exact ih (d.step q c)

/-- Dual semiautomaton obtained by exchanging `a` and `b`. -/
def dualAut (A : BinSemiAut) : BinSemiAut where
  Q := A.Q
  step q c := A.step q (dualSym c)

/-- `dualAut` runs `dualWord` identically to `A`. -/
theorem dualAut_act (A : BinSemiAut) (q : A.Q) (w : BinWord) :
    (dualAut A).act q (dualWord w) = A.act q w := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
      rw [dualWord, List.map_cons,
        BinSemiAut.act_cons (dualAut A) q (dualSym c) (List.map dualSym w),
        BinSemiAut.act_cons A q c w]
      have hst : (dualAut A).step q (dualSym c) = A.step q c := by
        cases c <;> rfl
      rw [hst]
      exact ih (A.step q c)

/-- Number of states `|Q|` of a binary semiautomaton. -/
def BinSemiAut.stateCount (A : BinSemiAut) : Nat :=
  (FinAlpha.univ : List A.Q).length

/-- Deduplicated image `S * w` using `PNP.OlkhovskyO21LinConjGrammarCore.dedupList`. -/
def BinSemiAut.imageList (A : BinSemiAut) (S : List A.Q) (w : BinWord) : List A.Q :=
  dedupList (S.map (fun q => A.act q w))

/-- Full image `Q * w` of the state set under word `w`. -/
def BinSemiAut.fullImage (A : BinSemiAut) (w : BinWord) : List A.Q :=
  A.imageList FinAlpha.univ w

/-- Missing set `M(w) = Q \ (Q * w)`. -/
def BinSemiAut.missingList (A : BinSemiAut) (w : BinWord) : List A.Q :=
  (FinAlpha.univ : List A.Q).filter (fun q => !(decide (LMem q (A.fullImage w))))

/-- Deficiency `df_A(w) = |Q| - |Q * w|` (`Definition 1`). -/
def BinSemiAut.deficiency (A : BinSemiAut) (w : BinWord) : Nat :=
  A.stateCount - (A.fullImage w).length

/-- Membership characterization for `BinSemiAut.imageList`. -/
theorem BinSemiAut.mem_imageList (A : BinSemiAut) (S : List A.Q) (w : BinWord) (y : A.Q) :
    LMem y (A.imageList S w) <-> Exists fun q : A.Q => LMem q S /\ A.act q w = y := by
  simp only [imageList, mem_dedupList, List.mem_map]

/-- `BinSemiAut.imageList` is duplicate-free. -/
theorem BinSemiAut.nodup_imageList (A : BinSemiAut) (S : List A.Q) (w : BinWord) :
    (A.imageList S w).Nodup :=
  nodup_dedupList _

/-- Membership characterization for `BinSemiAut.fullImage`. -/
theorem BinSemiAut.mem_fullImage (A : BinSemiAut) (w : BinWord) (y : A.Q) :
    LMem y (A.fullImage w) <-> Exists fun q : A.Q => A.act q w = y := by
  simp only [fullImage, mem_imageList]
  refine Iff.intro ?_ ?_
  . intro h; match h with | Exists.intro q (And.intro _ hq) => exact Exists.intro q hq
  . intro h; match h with | Exists.intro q hq => exact Exists.intro q (And.intro (FinAlpha.mem_univ q) hq)

/-- `BinSemiAut.fullImage` is duplicate-free. -/
theorem BinSemiAut.nodup_fullImage (A : BinSemiAut) (w : BinWord) :
    (A.fullImage w).Nodup :=
  A.nodup_imageList FinAlpha.univ w

/-- Membership characterization for `BinSemiAut.missingList`. -/
theorem BinSemiAut.mem_missingList (A : BinSemiAut) (w : BinWord) (y : A.Q) :
    LMem y (A.missingList w) <-> Not (LMem y (A.fullImage w)) := by
  simp only [missingList, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  refine Iff.intro (fun h => h.2) (fun h => And.intro (FinAlpha.mem_univ y) h)

private theorem nodup_filter {alpha : Type} (p : alpha -> Bool) {xs : List alpha}
    (hnd : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      have hna := (List.nodup_cons.mp hnd).1
      have hnd' := (List.nodup_cons.mp hnd).2
      simp only [List.filter_cons]
      cases p a with
      | false => exact ih hnd'
      | true =>
          refine List.nodup_cons.mpr (And.intro (fun hm => hna (List.mem_filter.mp hm).1) (ih hnd'))

/-- `BinSemiAut.missingList` is duplicate-free. -/
theorem BinSemiAut.nodup_missingList (A : BinSemiAut) (w : BinWord) :
    (A.missingList w).Nodup :=
  nodup_filter _ FinAlpha.nodup_univ

private theorem filter_compl_length {alpha : Type} (p : alpha -> Bool) (xs : List alpha) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.filter_cons]
      cases h : p a with
      | true => simp; omega
      | false => simp; omega

private theorem length_filter_mem_eq_of_nodup {alpha : Type} [DecidableEq alpha]
    {xs ys : List alpha} (hx : xs.Nodup) (hy : ys.Nodup)
    (hsub : forall a : alpha, LMem a xs -> LMem a ys) :
    (ys.filter (fun a => decide (LMem a xs))).length = xs.length := by
  have hnod : (ys.filter (fun a => decide (LMem a xs))).Nodup := nodup_filter _ hy
  have h1 : (ys.filter (fun a => decide (LMem a xs))).length <= xs.length := by
    refine nodup_length_le_of_subset hnod (fun a ha => ?_)
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact ha.2
  have h2 : xs.length <= (ys.filter (fun a => decide (LMem a xs))).length := by
    refine nodup_length_le_of_subset hx (fun a ha => ?_)
    simp only [List.mem_filter, decide_eq_true_eq]
    exact And.intro (hsub a ha) ha
  omega

private theorem nodup_map_of_injOn {alpha beta : Type} [DecidableEq alpha] [DecidableEq beta]
    {xs : List alpha} {f : alpha -> beta}
    (hnd : xs.Nodup)
    (hinj : forall x y : alpha, LMem x xs -> LMem y xs -> f x = f y -> x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      have hna := (List.nodup_cons.mp hnd).1
      have hnd' := (List.nodup_cons.mp hnd).2
      refine List.nodup_cons.mpr (And.intro ?_ (ih hnd' (fun x y hx hy hxy =>
        hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy)))
      intro hmem
      rw [List.mem_map] at hmem
      match hmem with
      | Exists.intro b (And.intro hb hba) =>
        have hab : b = a := hinj b a (List.mem_cons_of_mem a hb) List.mem_cons_self hba
        subst hab
        exact hna hb

private theorem mem_of_nodup_subset_length_ge {alpha : Type} [DecidableEq alpha]
    {l1 l2 : List alpha} (h1 : l1.Nodup) (_h2 : l2.Nodup)
    (hsub : forall x : alpha, LMem x l1 -> LMem x l2)
    (hlen : l2.length <= l1.length) :
    forall y : alpha, LMem y l2 -> LMem y l1 := by
  intro y hy
  exact Classical.byContradiction (fun hny => by
    have hnd' : (y :: l1).Nodup := List.nodup_cons.mpr (And.intro hny h1)
    have hsub' : forall x : alpha, LMem x (y :: l1) -> LMem x l2 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      . exact hy
      . exact hsub x hx'
    have hle := nodup_length_le_of_subset hnd' hsub'
    simp only [List.length_cons] at hle
    omega)

/-- Exact complement cardinality: `|Q * w| + |M(w)| = |Q|`. -/
theorem BinSemiAut.fullImage_add_missingList_length (A : BinSemiAut) (w : BinWord) :
    (A.fullImage w).length + (A.missingList w).length = A.stateCount := by
  have hlen := length_filter_mem_eq_of_nodup (A.nodup_fullImage w)
    (FinAlpha.nodup_univ : (FinAlpha.univ : List A.Q).Nodup) (fun a _ => FinAlpha.mem_univ a)
  have hpart := filter_compl_length (fun q : A.Q => decide (LMem q (A.fullImage w))) FinAlpha.univ
  change (FinAlpha.univ.filter (fun a : A.Q => decide (LMem a (A.fullImage w)))).length +
      (A.missingList w).length = A.stateCount at hpart
  omega

/-- Exact deficiency identity `df_A(w) = |M(w)|`. -/
theorem BinSemiAut.deficiency_eq_missingList_length (A : BinSemiAut) (w : BinWord) :
    A.deficiency w = (A.missingList w).length := by
  have h := A.fullImage_add_missingList_length w
  simp only [BinSemiAut.deficiency]
  omega

/-- Image size never exceeds `|Q|`. -/
theorem BinSemiAut.fullImage_length_le (A : BinSemiAut) (w : BinWord) :
    (A.fullImage w).length <= A.stateCount := by
  have h := A.fullImage_add_missingList_length w
  omega

/-- Deduplicating a list never increases its length. -/
theorem dedupList_length_le {alpha : Type} [DecidableEq alpha] (xs : List alpha) :
    (dedupList xs).length <= xs.length := by
  induction xs with
  | nil => simp [dedupList]
  | cons a xs ih =>
      simp only [dedupList]
      by_cases h : LMem a (dedupList xs)
      . simp only [h, ite_true, List.length_cons]; omega
      . simp only [h, ite_false, List.length_cons]; omega

/-- `dedupList xs` has the same length as `xs` iff `xs` is duplicate-free. -/
theorem length_dedupList_eq_iff_nodup {alpha : Type} [DecidableEq alpha] (xs : List alpha) :
    (dedupList xs).length = xs.length <-> xs.Nodup := by
  induction xs with
  | nil => simp [dedupList]
  | cons a xs ih =>
      simp only [dedupList, List.length_cons, List.nodup_cons]
      by_cases h : LMem a (dedupList xs)
      . simp only [h, ite_true]
        have hmem : LMem a xs := mem_dedupList.mp h
        have hle := dedupList_length_le xs
        refine Iff.intro (fun heq => by omega) (fun hpair => absurd hmem hpair.1)
      . simp only [h, ite_false]
        have hna : Not (LMem a xs) := fun hm => h (mem_dedupList.mpr hm)
        refine Iff.intro (fun heq => And.intro hna (ih.mp (Nat.succ_inj.mp heq)))
          (fun hpair => congrArg Nat.succ (ih.mpr hpair.2))

/-- Deficiency is monotone under right extension (`df(u) <= df(u ++ v)`). -/
theorem BinSemiAut.deficiency_le_append_left (A : BinSemiAut) (u v : BinWord) :
    A.deficiency u <= A.deficiency (u ++ v) := by
  have hsub : (A.fullImage (u ++ v)).length <= (A.fullImage u).length := by
    let mapped := (A.fullImage u).map (fun q => A.act q v)
    have h1 : (A.fullImage (u ++ v)).length <= (dedupList mapped).length := by
      refine nodup_length_le_of_subset (A.nodup_fullImage (u ++ v)) (fun y hy => ?_)
      simp only [BinSemiAut.mem_fullImage] at hy
      match hy with
      | Exists.intro q hq =>
        dsimp only at hq
        rw [BinSemiAut.act_append] at hq
        simp only [mem_dedupList, mapped, List.mem_map]
        exact Exists.intro (A.act q u)
          (And.intro ((A.mem_fullImage u _).mpr (Exists.intro q rfl)) hq)
    have h2 : (dedupList mapped).length <= mapped.length := dedupList_length_le mapped
    have h3 : mapped.length = (A.fullImage u).length := List.length_map _
    omega
  simp only [BinSemiAut.deficiency]
  omega

/-- Deficiency is monotone under left extension (`df(v) <= df(u ++ v)`). -/
theorem BinSemiAut.deficiency_le_append_right (A : BinSemiAut) (u v : BinWord) :
    A.deficiency v <= A.deficiency (u ++ v) := by
  have hsub : (A.fullImage (u ++ v)).length <= (A.fullImage v).length := by
    refine nodup_length_le_of_subset (A.nodup_fullImage (u ++ v)) (fun y hy => ?_)
    simp only [BinSemiAut.mem_fullImage] at hy
    match hy with
    | Exists.intro q hq =>
      dsimp only at hq
      rw [BinSemiAut.act_append] at hq
      exact (A.mem_fullImage v y).mpr (Exists.intro (A.act q u) hq)
  simp only [BinSemiAut.deficiency]
  omega

/-- Deficiency is monotone under contiguous factor inclusion (`IsFactor u v -> df(u) <= df(v)`). -/
theorem BinSemiAut.deficiency_le_of_factor (A : BinSemiAut) {u v : BinWord} (hf : IsFactor u v) :
    A.deficiency u <= A.deficiency v := by
  match hf with
  | Exists.intro p (Exists.intro s hv) =>
    rw [hv]
    exact Nat.le_trans (A.deficiency_le_append_right p u) (A.deficiency_le_append_left (p ++ u) s)

/-- Deficiency is preserved under dualizing both the automaton and the word. -/
theorem dualAut_deficiency (A : BinSemiAut) (w : BinWord) :
    (dualAut A).deficiency (dualWord w) = A.deficiency w := by
  have hlen1 : ((dualAut A).fullImage (dualWord w)).length <= (A.fullImage w).length := by
    refine nodup_length_le_of_subset ((dualAut A).nodup_fullImage (dualWord w)) (fun y hy => ?_)
    simp only [BinSemiAut.mem_fullImage] at hy
    match hy with
    | Exists.intro q hq =>
      dsimp only at hq
      rw [dualAut_act A q w] at hq
      exact (A.mem_fullImage w y).mpr (Exists.intro q hq)
  have hlen2 : (A.fullImage w).length <= ((dualAut A).fullImage (dualWord w)).length := by
    refine nodup_length_le_of_subset (A.nodup_fullImage w) (fun y hy => ?_)
    simp only [BinSemiAut.mem_fullImage] at hy
    match hy with
    | Exists.intro q hq =>
      dsimp only at hq
      refine ((dualAut A).mem_fullImage (dualWord w) y).mpr (Exists.intro q ?_)
      rw [dualAut_act]
      exact hq
  have hsc : (dualAut A).stateCount = A.stateCount := rfl
  simp only [BinSemiAut.deficiency, hsc]
  omega

/-- `k`-compressibility (`Definition 1`): there exists a nonempty word of deficiency `>= k`. -/
def IsKCompressible (A : BinSemiAut) (k : Nat) : Prop :=
  Exists fun w : BinWord => Not (w = []) /\ k <= A.deficiency w

/-- Universal `k`-collapsibility (`Definition 1`): `w` `k`-compresses every `k`-compressible automaton. -/
def IsKCollapsing (k : Nat) (w : BinWord) : Prop :=
  Not (w = []) /\ forall A : BinSemiAut, IsKCompressible A k -> k <= A.deficiency w

/-- `k`-synchronizing word (`Definition 1`): `k`-compresses every `(k + 1)`-state `k`-compressible automaton. -/
def IsKSynchronizing (k : Nat) (w : BinWord) : Prop :=
  Not (w = []) /\
    forall A : BinSemiAut, A.stateCount = k + 1 -> IsKCompressible A k -> k <= A.deficiency w

/-- Every `k`-collapsing word is `k`-synchronizing. -/
theorem collapsing_imp_synchronizing (k : Nat) (w : BinWord) (h : IsKCollapsing k w) :
    IsKSynchronizing k w :=
  And.intro h.1 (fun A _ hcomp => h.2 A hcomp)

/-- Proper `3`-compressibility: `3`-compressible and not `3`-compressed by any word of length `<= 3`. -/
def IsProper3Compressible (A : BinSemiAut) : Prop :=
  IsKCompressible A 3 /\ forall w : BinWord, w.length <= 3 -> A.deficiency w < 3

/-- Dualizing preserves `k`-compressibility. -/
theorem dualAut_isKCompressible (A : BinSemiAut) (k : Nat) (h : IsKCompressible A k) :
    IsKCompressible (dualAut A) k := by
  match h with
  | Exists.intro w (And.intro hne hdf) =>
    refine Exists.intro (dualWord w) (And.intro ?_ ?_)
    . cases w with | nil => exact absurd rfl hne | cons _ _ => intro h0; cases h0
    . rw [dualAut_deficiency]; exact hdf

/-- Dualizing preserves proper `3`-compressibility. -/
theorem dualAut_isProper3Compressible (A : BinSemiAut) (h : IsProper3Compressible A) :
    IsProper3Compressible (dualAut A) := by
  refine And.intro (dualAut_isKCompressible A 3 h.1) (fun w hlen => ?_)
  have hlen' : (dualWord w).length <= 3 := by simp [dualWord, List.length_map]; exact hlen
  have hle := h.2 (dualWord w) hlen'
  have hdf : (dualAut A).deficiency w = A.deficiency (dualWord w) := by
    have heq := dualAut_deficiency A (dualWord w)
    rw [dualWord_dualWord] at heq
    exact heq
  rw [hdf]
  exact hle

/-- Guard (`|Q| <= 3`): no semiautomaton with at most `3` states is `3`-compressible. -/
theorem not_3compressible_of_stateCount_le_3 (A : BinSemiAut) (hle : A.stateCount <= 3) :
    Not (IsKCompressible A 3) := by
  intro hcomp
  match hcomp with
  | Exists.intro w (And.intro _ hdf) =>
    cases hsc : A.stateCount with
    | zero =>
        have : A.deficiency w = 0 := by simp [BinSemiAut.deficiency, hsc]
        omega
    | succ _ =>
        have hne : Not ((FinAlpha.univ : List A.Q) = []) := by
          intro hnil
          have : A.stateCount = 0 := by simp [BinSemiAut.stateCount, hnil]
          omega
        cases huniv : (FinAlpha.univ : List A.Q) with
        | nil => exact absurd huniv hne
        | cons q0 _ =>
            have hmem : LMem (A.act q0 w) (A.fullImage w) :=
              (A.mem_fullImage w _).mpr (Exists.intro q0 rfl)
            have hpos : 1 <= (A.fullImage w).length := by
              cases hfi : A.fullImage w with
              | nil => rw [hfi] at hmem; cases hmem
              | cons _ _ => simp
            simp only [BinSemiAut.deficiency] at hdf
            omega

/-- Every `3`-compressible semiautomaton has at least `4` states (`|Q| >= 4`). -/
theorem stateCount_ge_4_of_3compressible (A : BinSemiAut) (h : IsKCompressible A 3) :
    4 <= A.stateCount := by
  by_cases hle : A.stateCount <= 3
  . exact False.elim (not_3compressible_of_stateCount_le_3 A hle h)
  . omega

/-! ## Section 2: Missing-Set Transition Calculus (`mStep` and `mRun`) -/

/-- Empty missing set predicate. -/
def MEmpty {Q : Type} : Q -> Prop := fun _ => False

/-- Singleton missing set `{x}`. -/
def MSing {Q : Type} (x : Q) : Q -> Prop := fun q => q = x

/-- Pair missing set `{x, y}`. -/
def MPair {Q : Type} (x y : Q) : Q -> Prop := fun q => q = x \/ q = y

/-- Symmetry of `MPair`. -/
theorem MPair_symm {Q : Type} (x y q : Q) : MPair x y q <-> MPair y x q :=
  Iff.intro (fun h => h.elim Or.inr Or.inl) (fun h => h.elim Or.inr Or.inl)

/-- One-letter missing-set step `M(Q1, c) = { y | forall q, step q c = y -> Q1 q }`. -/
def mStep (A : BinSemiAut) (Q1 : A.Q -> Prop) (c : Bool) (y : A.Q) : Prop :=
  forall q : A.Q, A.step q c = y -> Q1 q

/-- Multi-letter missing-set evolution `M(Q1, w)`. -/
def mRun (A : BinSemiAut) (Q1 : A.Q -> Prop) : BinWord -> A.Q -> Prop
  | [], y => Q1 y
  | c :: w, y => mRun A (mStep A Q1 c) w y

/-- `mRun` decomposes over word concatenation. -/
theorem mRun_append (A : BinSemiAut) (Q1 : A.Q -> Prop) (u v : BinWord) (y : A.Q) :
    mRun A Q1 (u ++ v) y = mRun A (mRun A Q1 u) v y := by
  induction u generalizing Q1 with
  | nil => rfl
  | cons c u ih => exact ih (mStep A Q1 c)

/-- `mStep` respects predicate extensionality. -/
theorem mStep_congr (A : BinSemiAut) {P1 P2 : A.Q -> Prop} (h : forall q, P1 q <-> P2 q)
    (c : Bool) (y : A.Q) : mStep A P1 c y <-> mStep A P2 c y :=
  Iff.intro (fun hp q hq => (h q).mp (hp q hq)) (fun hp q hq => (h q).mpr (hp q hq))

/-- `mRun` respects predicate extensionality. -/
theorem mRun_congr (A : BinSemiAut) {P1 P2 : A.Q -> Prop} (h : forall q, P1 q <-> P2 q)
    (w : BinWord) (y : A.Q) : mRun A P1 w y <-> mRun A P2 w y := by
  induction w generalizing P1 P2 with
  | nil => exact h y
  | cons c w ih => exact ih (mStep_congr A h c)

/-- Exact characterization of `mRun A Q1 w`: `y` has every `w`-preimage inside `Q1`. -/
theorem mRun_iff_preimage (A : BinSemiAut) (Q1 : A.Q -> Prop) (w : BinWord) (y : A.Q) :
    mRun A Q1 w y <-> forall q : A.Q, A.act q w = y -> Q1 q := by
  induction w generalizing Q1 with
  | nil =>
      refine Iff.intro (fun h q hq => by
        simp only [BinSemiAut.act_nil] at hq
        rw [hq]; exact h)
        (fun h => h y rfl)
  | cons c w ih =>
      refine Iff.intro ?_ ?_
      . intro h q hq
        simp only [BinSemiAut.act_cons] at hq
        have h1 := (ih (mStep A Q1 c)).mp h (A.step q c) hq
        exact h1 q rfl
      . intro h
        refine (ih (mStep A Q1 c)).mpr (fun q' hq' q hstep => ?_)
        apply h q
        simp only [BinSemiAut.act_cons, hstep, hq']

/-- Equivalence of `mStep` with `Definition 5`. -/
theorem mStep_iff_def5 (A : BinSemiAut) (Q1 : A.Q -> Prop) (c : Bool) (y : A.Q) :
    mStep A Q1 c y <->
      (forall q : A.Q, Not (A.step q c = y)) \/
        Exists fun q : A.Q => Q1 q /\ A.step q c = y /\ forall q' : A.Q, Not (Q1 q') -> Not (A.step q' c = y) := by
  classical
  refine Iff.intro ?_ ?_
  . intro hm
    by_cases hex : Exists fun q : A.Q => A.step q c = y
    . match hex with
      | Exists.intro q hq =>
        refine Or.inr (Exists.intro q (And.intro (hm q hq) (And.intro hq (fun q' hnq' hstep => hnq' (hm q' hstep)))))
    . exact Or.inl (fun q hq => hex (Exists.intro q hq))
  . intro hm q hstep
    rcases hm with hmiss | hex
    . exact False.elim (hmiss q hstep)
    . match hex with
      | Exists.intro _ (And.intro _ (And.intro _ huniq)) =>
        by_cases hq : Q1 q
        . exact hq
        . exact False.elim (huniq q hq hstep)

/-- `mRun A MEmpty w y` holds iff `y` belongs to `A.missingList w`. -/
theorem mRun_empty_iff_mem_missingList (A : BinSemiAut) (w : BinWord) (y : A.Q) :
    mRun A MEmpty w y <-> LMem y (A.missingList w) := by
  rw [mRun_iff_preimage, A.mem_missingList, A.mem_fullImage]
  refine Iff.intro (fun h hex => match hex with | Exists.intro q hq => h q hq)
    (fun h q hq => h (Exists.intro q hq))

/-- Predicate has cardinality at most `2`. -/
def HasCardLe2 (A : BinSemiAut) (P : A.Q -> Prop) : Prop :=
  Exists fun q1 : A.Q => Exists fun q2 : A.Q => forall y : A.Q, P y -> y = q1 \/ y = q2

/-- `MEmpty` has cardinality at most `2` provided `Q` is nonempty. -/
theorem hasCardLe2_mEmpty (A : BinSemiAut) (q0 : A.Q) : HasCardLe2 A MEmpty :=
  Exists.intro q0 (Exists.intro q0 (fun _ hy => False.elim hy))

/-- `MSing x` has cardinality at most `2`. -/
theorem hasCardLe2_mSing (A : BinSemiAut) (x : A.Q) : HasCardLe2 A (MSing x) :=
  Exists.intro x (Exists.intro x (fun _ hy => Or.inl hy))

/-- `MPair x y` has cardinality at most `2`. -/
theorem hasCardLe2_mPair (A : BinSemiAut) (x y : A.Q) : HasCardLe2 A (MPair x y) :=
  Exists.intro x (Exists.intro y (fun _ h => h))

/-- `HasCardLe2` bounds `A.deficiency w <= 2` when `mRun A MEmpty w` satisfies it. -/
theorem deficiency_le_2_of_hasCardLe2 (A : BinSemiAut) (w : BinWord)
    (hle : HasCardLe2 A (mRun A MEmpty w)) : A.deficiency w <= 2 := by
  rw [A.deficiency_eq_missingList_length]
  match hle with
  | Exists.intro q1 (Exists.intro q2 hq) =>
    have hqlen : ([q1, q2] : List A.Q).length <= 2 := by simp
    refine Nat.le_trans (nodup_length_le_of_subset (A.nodup_missingList w) (fun y hy => ?_)) hqlen
    have hm : mRun A MEmpty w y := (mRun_empty_iff_mem_missingList A w y).mpr hy
    rcases hq y hm with rfl | rfl
    . exact List.mem_cons_self
    . exact List.mem_cons_of_mem _ List.mem_cons_self

/-- `3MSA` soundness: any missing-set invariant of size `<= 2` refutes `3`-compressibility. -/
theorem not_3compressible_of_missing_invariant (A : BinSemiAut)
    (Inv : (A.Q -> Prop) -> Prop)
    (h0 : Inv MEmpty)
    (hstep : forall P : A.Q -> Prop, forall c : Bool, Inv P -> Inv (mStep A P c))
    (hle2 : forall P : A.Q -> Prop, Inv P -> HasCardLe2 A P) :
    Not (IsKCompressible A 3) := by
  have hrun : forall w : BinWord, forall P : A.Q -> Prop, Inv P -> Inv (mRun A P w) := by
    intro w
    induction w with
    | nil => intro P hP; exact hP
    | cons c w ih => intro P hP; exact ih (mStep A P c) (hstep P c hP)
  intro hcomp
  match hcomp with
  | Exists.intro w (And.intro _ hdf) =>
    have hle := deficiency_le_2_of_hasCardLe2 A w (hle2 _ (hrun w MEmpty h0))
    omega

/-- `P3MSA` soundness: `3` distinct states in `mRun A MEmpty w` prove `A.deficiency w >= 3`. -/
theorem deficiency_ge_3_of_triple (A : BinSemiAut) (w : BinWord) {x y z : A.Q}
    (hxy : Not (x = y)) (hxz : Not (x = z)) (hyz : Not (y = z))
    (hx : mRun A MEmpty w x) (hy : mRun A MEmpty w y) (hz : mRun A MEmpty w z) :
    3 <= A.deficiency w := by
  rw [A.deficiency_eq_missingList_length]
  have hnod : ([x, y, z] : List A.Q).Nodup := by
    refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr (And.intro ?_ (by simp))))
    . intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      . exact hxy rfl
      . rcases List.mem_singleton.mp hm' with rfl; exact hxz rfl
    . intro hm
      rcases List.mem_singleton.mp hm with rfl; exact hyz rfl
  refine Nat.le_trans (by simp : 3 <= ([x, y, z] : List A.Q).length)
    (nodup_length_le_of_subset hnod (fun q hq => ?_))
  have hm : mRun A MEmpty w q := by
    rcases List.mem_cons.mp hq with rfl | hq'
    . exact hx
    . rcases List.mem_cons.mp hq' with rfl | hq''
      . exact hy
      . rcases List.mem_singleton.mp hq'' with rfl; exact hz
  exact (mRun_empty_iff_mem_missingList A w q).mp hm

/-! ## Section 3: Letter Classification (`Definitions 2-3`) and `mStep` Calculus -/

/-- Letter `f` is a permutation (`df = 0`). -/
def IsPerm {Q : Type} (f : Q -> Q) : Prop :=
  (forall x y : Q, f x = f y -> x = y) /\ (forall y : Q, Exists fun x : Q => f x = y)

/-- Letter `f` has type `1` (`[x, y, z] \ x, y`). -/
def IsType1 {Q : Type} (f : Q -> Q) (x y z : Q) : Prop :=
  Not (x = y) /\ Not (x = z) /\ Not (y = z) /\
    f x = f y /\ f y = f z /\
    (forall q : Q, Not (f q = x) /\ Not (f q = y)) /\
    (forall q1 q2 : Q, f q1 = f q2 -> q1 = q2 \/ (LMem q1 [x, y, z] /\ LMem q2 [x, y, z]))

/-- Letter `f` has type `2` (`[x, y][z, v] \ x, z`). -/
def IsType2 {Q : Type} (f : Q -> Q) (x y z v : Q) : Prop :=
  Not (x = y) /\ Not (x = z) /\ Not (x = v) /\ Not (y = z) /\ Not (y = v) /\ Not (z = v) /\
    f x = f y /\ f z = f v /\ Not (f x = f z) /\
    (forall q : Q, Not (f q = x) /\ Not (f q = z)) /\
    (forall q1 q2 : Q, f q1 = f q2 ->
      q1 = q2 \/ (LMem q1 [x, y] /\ LMem q2 [x, y]) \/ (LMem q1 [z, v] /\ LMem q2 [z, v]))

/-- Letter `f` has type `3` (`[x, y] \ x`). -/
def IsType3 {Q : Type} (f : Q -> Q) (x y : Q) : Prop :=
  Not (x = y) /\ f x = f y /\
    (forall q : Q, Not (f q = x)) /\
    (forall q1 q2 : Q, f q1 = f q2 -> q1 = q2 \/ (LMem q1 [x, y] /\ LMem q2 [x, y]))

/-- Letter `f` has type `4` (`[x, y] \ z` with `f z = x`). -/
def IsType4 {Q : Type} (f : Q -> Q) (x y z : Q) : Prop :=
  Not (x = y) /\ Not (x = z) /\ Not (y = z) /\
    f x = f y /\ f z = x /\
    (forall q : Q, Not (f q = z)) /\
    (forall q1 q2 : Q, f q1 = f q2 -> q1 = q2 \/ (LMem q1 [x, y] /\ LMem q2 [x, y]))

/-- Disjoint union of all proper letter classes (`perm` and types `1..4`). -/
inductive LetterClass {Q : Type} (f : Q -> Q) : Prop
  | perm : IsPerm f -> LetterClass f
  | type1 (x y z : Q) : IsType1 f x y z -> LetterClass f
  | type2 (x y z v : Q) : IsType2 f x y z v -> LetterClass f
  | type3 (x y : Q) : IsType3 f x y -> LetterClass f
  | type4 (x y z : Q) : IsType4 f x y z -> LetterClass f

/-- Uniform surjectivity onto `Q \ miss` given an injective representative list `reps`. -/
theorem surj_compl_of_inj_reps {Q : Type} [FinAlpha Q] [DecidableEq Q]
    (f : Q -> Q) (reps miss : List Q)
    (hrep_nd : reps.Nodup)
    (hmiss_nd : miss.Nodup)
    (hdisj : forall q : Q, Not (LMem (f q) miss))
    (hinj : forall r1 r2 : Q, LMem r1 reps -> LMem r2 reps -> f r1 = f r2 -> r1 = r2)
    (hlen : (FinAlpha.univ : List Q).length <= reps.length + miss.length) :
    forall w : Q, Not (LMem w miss) -> Exists fun q : Q => LMem q reps /\ f q = w := by
  let compl := (FinAlpha.univ : List Q).filter (fun u => !(decide (LMem u miss)))
  have hcompl_nd : compl.Nodup := nodup_filter _ FinAlpha.nodup_univ
  have hmap_nd : (reps.map f).Nodup := nodup_map_of_injOn hrep_nd hinj
  have hsub : forall y : Q, LMem y (reps.map f) -> LMem y compl := by
    intro y hy
    simp only [LMem, List.mem_map] at hy
    match hy with
    | Exists.intro r (And.intro _ hr) =>
      simp only [LMem, compl, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      exact And.intro (FinAlpha.mem_univ y) (fun hm => hdisj r (by rw [hr]; exact hm))
  have hmiss_len := length_filter_mem_eq_of_nodup hmiss_nd
    (FinAlpha.nodup_univ : (FinAlpha.univ : List Q).Nodup) (fun m _ => FinAlpha.mem_univ m)
  have hpart := filter_compl_length (fun u : Q => decide (LMem u miss)) FinAlpha.univ
  have hcompl_len : compl.length <= (reps.map f).length := by
    have hml : (reps.map f).length = reps.length := List.length_map _
    change (FinAlpha.univ.filter (fun u : Q => !(decide (LMem u miss)))).length <= (reps.map f).length
    omega
  intro w hw
  have hw_c : LMem w compl := by
    simp only [LMem, compl, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    exact And.intro (FinAlpha.mem_univ w) hw
  have hw_m := mem_of_nodup_subset_length_ge hmap_nd hcompl_nd hsub hcompl_len w hw_c
  simp only [LMem, List.mem_map] at hw_m
  exact hw_m

/-- Any injective function on a finite type `[FinAlpha Q]` is a permutation. -/
theorem isPerm_of_inj {Q : Type} [FinAlpha Q] [DecidableEq Q] {f : Q -> Q}
    (hinj : forall x y : Q, f x = f y -> x = y) : IsPerm f := by
  refine And.intro hinj (fun y => ?_)
  have hs := surj_compl_of_inj_reps f FinAlpha.univ [] FinAlpha.nodup_univ List.nodup_nil
    (fun _ h => by cases h) (fun x y _ _ h => hinj x y h) (by simp) y (fun h => by cases h)
  match hs with
  | Exists.intro x (And.intro _ hx) => exact Exists.intro x hx

/-- Surjectivity onto `Q \ {x, y}` for `IsType1`. -/
theorem isType1_surj_compl {Q : Type} [FinAlpha Q] [DecidableEq Q] {f : Q -> Q} {x y z : Q}
    (ht : IsType1 f x y z) (w : Q) (hwx : Not (w = x)) (hwy : Not (w = y)) :
    Exists fun q : Q => f q = w := by
  let rest := (FinAlpha.univ : List Q).filter
    (fun u => !(decide (u = x)) && !(decide (u = y)) && !(decide (u = z)))
  have hrep_nd : (x :: rest).Nodup := by
    refine List.nodup_cons.mpr (And.intro ?_ (nodup_filter _ FinAlpha.nodup_univ))
    intro hm
    simp [rest] at hm
  have hmiss_nd : ([x, y] : List Q).Nodup :=
    List.nodup_cons.mpr (And.intro (fun h => ht.1 (List.mem_singleton.mp h)) (by simp))
  have hinj : forall r1 r2 : Q, LMem r1 (x :: rest) -> LMem r2 (x :: rest) -> f r1 = f r2 -> r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    rcases ht.2.2.2.2.2.2 r1 r2 heq with hsame | hm
    . exact hsame
    . have hm1 := hm.1; have hm2 := hm.2
      have hr_not_in : forall r : Q, LMem r rest -> Not (LMem r [x, y, z]) := by
        intro r hr hm
        simp only [rest, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hr
        rcases List.mem_cons.mp hm with rfl | hm'
        . exact hr.2.1.1 rfl
        . rcases List.mem_cons.mp hm' with rfl | hm''
          . exact hr.2.1.2 rfl
          . rcases List.mem_singleton.mp hm'' with rfl; exact hr.2.2 rfl
      rcases List.mem_cons.mp hr1 with rfl | hr1'
      . rcases List.mem_cons.mp hr2 with rfl | hr2'
        . rfl
        . exact False.elim (hr_not_in r2 hr2' hm2)
      . exact False.elim (hr_not_in r1 hr1' hm1)
  have hxyz_nd : ([x, y, z] : List Q).Nodup := by
    refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr (And.intro ?_ (by simp))))
    . intro hm; rcases List.mem_cons.mp hm with rfl | hm'
      . exact ht.1 rfl
      . rcases List.mem_singleton.mp hm' with rfl; exact ht.2.1 rfl
    . intro hm; rcases List.mem_singleton.mp hm with rfl; exact ht.2.2.1 rfl
  have hxyz_len := length_filter_mem_eq_of_nodup hxyz_nd
    (FinAlpha.nodup_univ : (FinAlpha.univ : List Q).Nodup) (fun a _ => FinAlpha.mem_univ a)
  have hpart := filter_compl_length (fun u : Q => decide (LMem u [x, y, z])) FinAlpha.univ
  have hrest_eq : rest = (FinAlpha.univ : List Q).filter (fun u => !(decide (LMem u [x, y, z]))) := by
    refine congrArg (fun p => (FinAlpha.univ : List Q).filter p) (funext fun u => ?_)
    by_cases hux : u = x <;> by_cases huy : u = y <;> by_cases huz : u = z <;> simp [hux, huy, huz]
  have hlen : (FinAlpha.univ : List Q).length <= (x :: rest).length + ([x, y] : List Q).length := by
    have hrl : rest.length + 3 = (FinAlpha.univ : List Q).length := by
      have hp2 : (FinAlpha.univ.filter (fun u : Q => decide (LMem u [x, y, z]))).length + rest.length =
          (FinAlpha.univ : List Q).length := by
        rw [hrest_eq]; exact hpart
      have h3 : ([x, y, z] : List Q).length = 3 := rfl
      rw [h3] at hxyz_len
      rw [<- hxyz_len]
      omega
    simp only [List.length_cons, List.length_nil]
    omega
  have hs := surj_compl_of_inj_reps f (x :: rest) [x, y] hrep_nd hmiss_nd
    (fun q hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      . exact (ht.2.2.2.2.2.1 q).1 rfl
      . rcases List.mem_singleton.mp hm' with rfl; exact (ht.2.2.2.2.2.1 q).2 rfl)
    hinj hlen w (fun hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      . exact hwx rfl
      . rcases List.mem_singleton.mp hm' with rfl; exact hwy rfl)
  match hs with
  | Exists.intro q (And.intro _ hq) => exact Exists.intro q hq

/-- Surjectivity onto `Q \ {x, z}` for `IsType2`. -/
theorem isType2_surj_compl {Q : Type} [FinAlpha Q] [DecidableEq Q] {f : Q -> Q} {x y z v : Q}
    (ht : IsType2 f x y z v) (w : Q) (hwx : Not (w = x)) (hwz : Not (w = z)) :
    Exists fun q : Q => f q = w := by
  let rest := (FinAlpha.univ : List Q).filter (fun u => !(decide (LMem u [x, y, z, v])))
  have hrep_nd : (x :: z :: rest).Nodup := by
    refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr (And.intro ?_ (nodup_filter _ FinAlpha.nodup_univ))))
    . intro hm
      rcases List.mem_cons.mp hm with hxz | hxr
      . exact ht.2.1 hxz
      . simp only [rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hxr
        exact hxr.2 List.mem_cons_self
    . intro hzr
      simp only [rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hzr
      exact hzr.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hmiss_nd : ([x, z] : List Q).Nodup :=
    List.nodup_cons.mpr (And.intro (fun h => ht.2.1 (List.mem_singleton.mp h)) (by simp))
  have hinj : forall r1 r2 : Q, LMem r1 (x :: z :: rest) -> LMem r2 (x :: z :: rest) ->
      f r1 = f r2 -> r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hnot_rest : forall r : Q, LMem r rest ->
        Not (LMem r [x, y]) /\ Not (LMem r [z, v]) := by
      intro r hr
      simp only [rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hr
      refine And.intro (fun hm => ?_) (fun hm => ?_)
      . rcases List.mem_cons.mp hm with rfl | hm'
        . exact hr.2 List.mem_cons_self
        . rcases List.mem_singleton.mp hm' with rfl
          exact hr.2 (List.mem_cons_of_mem _ List.mem_cons_self)
      . rcases List.mem_cons.mp hm with rfl | hm'
        . exact hr.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        . rcases List.mem_singleton.mp hm' with rfl
          exact hr.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rcases ht.2.2.2.2.2.2.2.2.2.2 r1 r2 heq with hsame | hpair1 | hpair2
    . exact hsame
    . have h1 := hpair1.1; have h2 := hpair1.2
      rcases List.mem_cons.mp hr1 with rfl | hr1'
      . rcases List.mem_cons.mp hr2 with rfl | hr2'
        . rfl
        . rcases List.mem_cons.mp hr2' with rfl | hr2''
          . rcases List.mem_cons.mp h2 with hzx | h2'
            . exact False.elim (ht.2.1 hzx.symm)
            . rcases List.mem_singleton.mp h2' with hzy; exact False.elim (ht.2.2.2.1 hzy.symm)
          . exact False.elim ((hnot_rest r2 hr2'').1 h2)
      . rcases List.mem_cons.mp hr1' with rfl | hr1''
        . rcases List.mem_cons.mp hpair1.1 with hzx | h1'
          . exact False.elim (ht.2.1 hzx.symm)
          . rcases List.mem_singleton.mp h1' with hzy; exact False.elim (ht.2.2.2.1 hzy.symm)
        . exact False.elim ((hnot_rest r1 hr1'').1 hpair1.1)
    . have h1 := hpair2.1; have h2 := hpair2.2
      rcases List.mem_cons.mp hr1 with rfl | hr1'
      . rcases List.mem_cons.mp h1 with hxz | h1'
        . exact False.elim (ht.2.1 hxz)
        . rcases List.mem_singleton.mp h1' with hxv; exact False.elim (ht.2.2.1 hxv)
      . rcases List.mem_cons.mp hr1' with rfl | hr1''
        . rcases List.mem_cons.mp hr2 with rfl | hr2'
          . rcases List.mem_cons.mp h2 with hxz | h2'
            . exact False.elim (ht.2.1 hxz)
            . rcases List.mem_singleton.mp h2' with hxv; exact False.elim (ht.2.2.1 hxv)
          . rcases List.mem_cons.mp hr2' with rfl | hr2''
            . rfl
            . exact False.elim ((hnot_rest r2 hr2'').2 h2)
        . exact False.elim ((hnot_rest r1 hr1'').2 h1)
  have h4_nd : ([x, y, z, v] : List Q).Nodup := by
    refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr (And.intro ?_
      (List.nodup_cons.mpr (And.intro ?_ (by simp))))))
    . intro hm
      rcases List.mem_cons.mp hm with rfl | hm'; exact ht.1 rfl
      rcases List.mem_cons.mp hm' with rfl | hm''; exact ht.2.1 rfl
      rcases List.mem_singleton.mp hm'' with rfl; exact ht.2.2.1 rfl
    . intro hm
      rcases List.mem_cons.mp hm with rfl | hm'; exact ht.2.2.2.1 rfl
      rcases List.mem_singleton.mp hm' with rfl; exact ht.2.2.2.2.1 rfl
    . intro hm
      rcases List.mem_singleton.mp hm with rfl; exact ht.2.2.2.2.2.1 rfl
  have h4_len := length_filter_mem_eq_of_nodup h4_nd
    (FinAlpha.nodup_univ : (FinAlpha.univ : List Q).Nodup) (fun a _ => FinAlpha.mem_univ a)
  have hpart := filter_compl_length (fun u : Q => decide (LMem u [x, y, z, v])) FinAlpha.univ
  have hlen : (FinAlpha.univ : List Q).length <= (x :: z :: rest).length + ([x, z] : List Q).length := by
    have hrl : rest.length + 4 = (FinAlpha.univ : List Q).length := by
      have h4eq : ([x, y, z, v] : List Q).length = 4 := rfl
      rw [h4eq] at h4_len
      change (FinAlpha.univ.filter (fun u : Q => decide (LMem u [x, y, z, v]))).length + rest.length =
        (FinAlpha.univ : List Q).length at hpart
      omega
    simp only [List.length_cons, List.length_nil]
    omega
  have hs := surj_compl_of_inj_reps f (x :: z :: rest) [x, z] hrep_nd hmiss_nd
    (fun q hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      . exact (ht.2.2.2.2.2.2.2.2.2.1 q).1 rfl
      . rcases List.mem_singleton.mp hm' with rfl; exact (ht.2.2.2.2.2.2.2.2.2.1 q).2 rfl)
    hinj hlen w (fun hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      . exact hwx rfl
      . rcases List.mem_singleton.mp hm' with rfl; exact hwz rfl)
  match hs with
  | Exists.intro q (And.intro _ hq) => exact Exists.intro q hq

/-- Surjectivity onto `Q \ {z}` for `IsType3` (`z = x`) and `IsType4` (`z != x, y`). -/
theorem isType34_surj_compl {Q : Type} [FinAlpha Q] [DecidableEq Q] {f : Q -> Q} {x y z : Q}
    (hxy : Not (x = y))
    (hmiss : forall q : Q, Not (f q = z))
    (hinj_f : forall q1 q2 : Q, f q1 = f q2 -> q1 = q2 \/ (LMem q1 [x, y] /\ LMem q2 [x, y]))
    (w : Q) (hwz : Not (w = z)) :
    Exists fun q : Q => f q = w := by
  let rest := (FinAlpha.univ : List Q).filter (fun u => !(decide (LMem u [x, y])))
  have hrep_nd : (x :: rest).Nodup := by
    refine List.nodup_cons.mpr (And.intro ?_ (nodup_filter _ FinAlpha.nodup_univ))
    intro hm
    simp only [rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hm
    exact hm.2 List.mem_cons_self
  have hmiss_nd : ([z] : List Q).Nodup := by simp
  have hinj : forall r1 r2 : Q, LMem r1 (x :: rest) -> LMem r2 (x :: rest) -> f r1 = f r2 -> r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hnot : forall r : Q, LMem r rest -> Not (LMem r [x, y]) := by
      intro r hr hm
      simp only [rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hr
      exact hr.2 hm
    rcases hinj_f r1 r2 heq with hsame | hpair
    . exact hsame
    . have h1 := hpair.1; have h2 := hpair.2
      rcases List.mem_cons.mp hr1 with rfl | hr1'
      . rcases List.mem_cons.mp hr2 with rfl | hr2'
        . rfl
        . exact False.elim (hnot r2 hr2' h2)
      . exact False.elim (hnot r1 hr1' h1)
  have h2_nd : ([x, y] : List Q).Nodup :=
    List.nodup_cons.mpr (And.intro (fun h => hxy (List.mem_singleton.mp h)) (by simp))
  have h2_len := length_filter_mem_eq_of_nodup h2_nd
    (FinAlpha.nodup_univ : (FinAlpha.univ : List Q).Nodup) (fun a _ => FinAlpha.mem_univ a)
  have hpart := filter_compl_length (fun u : Q => decide (LMem u [x, y])) FinAlpha.univ
  have hlen : (FinAlpha.univ : List Q).length <= (x :: rest).length + ([z] : List Q).length := by
    have hrl : rest.length + 2 = (FinAlpha.univ : List Q).length := by
      have h2eq : ([x, y] : List Q).length = 2 := rfl
      rw [h2eq] at h2_len
      change (FinAlpha.univ.filter (fun u : Q => decide (LMem u [x, y]))).length + rest.length =
        (FinAlpha.univ : List Q).length at hpart
      omega
    simp only [List.length_cons, List.length_nil]
    omega
  have hs := surj_compl_of_inj_reps f (x :: rest) [z] hrep_nd hmiss_nd
    (fun q hm => by rcases List.mem_singleton.mp hm with rfl; exact hmiss q rfl)
    hinj hlen w (fun hm => by rcases List.mem_singleton.mp hm with rfl; exact hwz rfl)
  match hs with
  | Exists.intro q (And.intro _ hq) => exact Exists.intro q hq

/-- Surjectivity onto `Q \ {x}` for `IsType3`. -/
theorem isType3_surj_compl {Q : Type} [FinAlpha Q] [DecidableEq Q] {f : Q -> Q} {x y : Q}
    (ht : IsType3 f x y) (w : Q) (hwx : Not (w = x)) : Exists fun q : Q => f q = w :=
  isType34_surj_compl ht.1 ht.2.2.1 ht.2.2.2 w hwx

/-- Surjectivity onto `Q \ {z}` for `IsType4`. -/
theorem isType4_surj_compl {Q : Type} [FinAlpha Q] [DecidableEq Q] {f : Q -> Q} {x y z : Q}
    (ht : IsType4 f x y z) (w : Q) (hwz : Not (w = z)) : Exists fun q : Q => f q = w :=
  isType34_surj_compl ht.1 ht.2.2.2.2.2.1 ht.2.2.2.2.2.2 w hwz

/-- A permutation step preserves `MEmpty`. -/
theorem mStep_perm_empty {A : BinSemiAut} {c : Bool} (hp : IsPerm (fun q => A.step q c))
    (y : A.Q) : mStep A MEmpty c y <-> MEmpty y := by
  refine Iff.intro (fun h => ?_) (fun h => False.elim h)
  match hp.2 y with
  | Exists.intro q hq => exact h q hq

/-- A permutation step maps `MSing x` to `MSing (step x c)`. -/
theorem mStep_perm_sing {A : BinSemiAut} {c : Bool} (hp : IsPerm (fun q => A.step q c))
    (x y : A.Q) : mStep A (MSing x) c y <-> MSing (A.step x c) y := by
  refine Iff.intro (fun h => ?_) (fun h q hq => ?_)
  . match hp.2 y with
    | Exists.intro q hq =>
      have hqx : q = x := h q hq
      subst hqx
      exact hq.symm
  . subst h
    exact hp.1 q x hq

/-- A permutation step maps `MPair x z` to `MPair (step x c) (step z c)`. -/
theorem mStep_perm_pair {A : BinSemiAut} {c : Bool} (hp : IsPerm (fun q => A.step q c))
    (x z y : A.Q) : mStep A (MPair x z) c y <-> MPair (A.step x c) (A.step z c) y := by
  refine Iff.intro (fun h => ?_) (fun h q hq => ?_)
  . match hp.2 y with
    | Exists.intro q hq =>
      rcases h q hq with rfl | rfl
      . exact Or.inl hq.symm
      . exact Or.inr hq.symm
  . rcases h with rfl | rfl
    . exact Or.inl (hp.1 q x hq)
    . exact Or.inr (hp.1 q z hq)

/-- Type 1 step from `MEmpty` gives `MPair x y`. -/
theorem mStep_t1_empty {A : BinSemiAut} {c : Bool} {x y z : A.Q}
    (ht : IsType1 (fun q => A.step q c) x y z) (q : A.Q) :
    mStep A MEmpty c q <-> MPair x y q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . by_cases hqy : q = y
      . exact Or.inr hqy
      . match isType1_surj_compl ht q hqx hqy with
        | Exists.intro q' hq' => exact False.elim (h q' hq')
  . rcases h with rfl | rfl
    . exact False.elim ((ht.2.2.2.2.2.1 q').1 hq')
    . exact False.elim ((ht.2.2.2.2.2.1 q').2 hq')

/-- Type 1 step from `MPair x y` stays at `MPair x y`. -/
theorem mStep_t1_pair_xy {A : BinSemiAut} {c : Bool} {x y z : A.Q}
    (ht : IsType1 (fun q => A.step q c) x y z) (q : A.Q) :
    mStep A (MPair x y) c q <-> MPair x y q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . by_cases hqy : q = y
      . exact Or.inr hqy
      . match isType1_surj_compl ht q hqx hqy with
        | Exists.intro q' hq' =>
          have hmem := h q' hq'
          rcases hmem with rfl | rfl
          . have hxz : A.step z c = A.step q' c := (ht.2.2.2.1.trans ht.2.2.2.2.1).symm
            rcases h z (hxz.trans hq') with hzx | hzy
            . exact False.elim (ht.2.1 hzx.symm)
            . exact False.elim (ht.2.2.1 hzy.symm)
          . have hyz : A.step z c = A.step q' c := ht.2.2.2.2.1.symm
            rcases h z (hyz.trans hq') with hzx | hzy
            . exact False.elim (ht.2.1 hzx.symm)
            . exact False.elim (ht.2.2.1 hzy.symm)
  . rcases h with rfl | rfl
    . exact False.elim ((ht.2.2.2.2.2.1 q').1 hq')
    . exact False.elim ((ht.2.2.2.2.2.1 q').2 hq')

/-- Type 1 step from any `MPair u v` with `{u, v} <= {x, y, z}` produces `MPair x y`. -/
theorem mStep_t1_pair_sub {A : BinSemiAut} {c : Bool} {x y z u v : A.Q}
    (ht : IsType1 (fun q => A.step q c) x y z)
    (hu : LMem u [x, y, z]) (hv : LMem v [x, y, z]) (q : A.Q) :
    mStep A (MPair u v) c q <-> MPair x y q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . by_cases hqy : q = y
      . exact Or.inr hqy
      . match isType1_surj_compl ht q hqx hqy with
        | Exists.intro q' hq' =>
          have hq'_mem : LMem q' [x, y, z] := by
            rcases h q' hq' with rfl | rfl <;> assumption
          -- Pick the third element `w in {x, y, z} \ {u, v}`!
          have hex_w : Exists fun w : A.Q => LMem w [x, y, z] /\ Not (w = u) /\ Not (w = v) := by
            by_cases hxu : x = u
            . by_cases hyv : y = v
              . exact Exists.intro z (And.intro (by simp) (And.intro (by rw [<- hxu]; exact Ne.symm ht.2.1)
                  (by rw [<- hyv]; exact Ne.symm ht.2.2.1)))
              . by_cases hyu : y = u
                . exact False.elim (ht.1 (hxu.trans hyu.symm))
                . exact Exists.intro y (And.intro (by simp) (And.intro hyu hyv))
            . by_cases hxv : x = v
              . by_cases hyu : y = u
                . exact Exists.intro z (And.intro (by simp) (And.intro (by rw [<- hyu]; exact Ne.symm ht.2.2.1)
                    (by rw [<- hxv]; exact Ne.symm ht.2.1)))
                . by_cases hyv : y = v
                  . exact False.elim (ht.1 (hxv.trans hyv.symm))
                  . exact Exists.intro y (And.intro (by simp) (And.intro hyu hyv))
              . exact Exists.intro x (And.intro (by simp) (And.intro hxu hxv))
          match hex_w with
          | Exists.intro w (And.intro hw (And.intro hwu hwv)) =>
            have hstep_eq : A.step w c = A.step q' c := by
              have hfx : forall t : A.Q, LMem t [x, y, z] -> A.step t c = A.step x c := by
                intro t htm
                rcases List.mem_cons.mp htm with rfl | htm'
                . rfl
                . rcases List.mem_cons.mp htm' with rfl | htm''
                  . exact ht.2.2.2.1.symm
                  . rcases List.mem_singleton.mp htm'' with rfl
                    exact (ht.2.2.2.1.trans ht.2.2.2.2.1).symm
              rw [hfx w hw, hfx q' hq'_mem]
            rcases h w (hstep_eq.trans hq') with rfl | rfl
            . exact False.elim (hwu rfl)
            . exact False.elim (hwv rfl)
  . rcases h with rfl | rfl
    . exact False.elim ((ht.2.2.2.2.2.1 q').1 hq')
    . exact False.elim ((ht.2.2.2.2.2.1 q').2 hq')

/-- Type 1 step from `MPair u v` when `u in {x, y}` and `v notin {x, y, z}` reaches `df >= 3`. -/
theorem mStep_t1_pair_out {A : BinSemiAut} {c : Bool} {x y z u v : A.Q}
    (ht : IsType1 (fun q => A.step q c) x y z)
    (_hu : LMem u [x, y, z]) (hv : Not (LMem v [x, y, z])) :
    Not (x = y) /\ Not (x = A.step v c) /\ Not (y = A.step v c) /\
      mStep A (MPair u v) c x /\ mStep A (MPair u v) c y /\ mStep A (MPair u v) c (A.step v c) := by
  refine And.intro ht.1 (And.intro (fun h => (ht.2.2.2.2.2.1 v).1 h.symm)
    (And.intro (fun h => (ht.2.2.2.2.2.1 v).2 h.symm) (And.intro ?_ (And.intro ?_ ?_))))
  . intro q hq; exact False.elim ((ht.2.2.2.2.2.1 q).1 hq)
  . intro q hq; exact False.elim ((ht.2.2.2.2.2.1 q).2 hq)
  . intro q hq
    rcases ht.2.2.2.2.2.2 q v hq with rfl | hp
    . exact Or.inr rfl
    . exact False.elim (hv hp.2)

/-- Type 2 step from `MEmpty` gives `MPair x z`. -/
theorem mStep_t2_empty {A : BinSemiAut} {c : Bool} {x y z v : A.Q}
    (ht : IsType2 (fun q => A.step q c) x y z v) (q : A.Q) :
    mStep A MEmpty c q <-> MPair x z q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . by_cases hqz : q = z
      . exact Or.inr hqz
      . match isType2_surj_compl ht q hqx hqz with
        | Exists.intro q' hq' => exact False.elim (h q' hq')
  . rcases h with rfl | rfl
    . exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q').1 hq')
    . exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q').2 hq')

/-- Type 2 step from `MPair u w` when `u in {x, y}` and `w in {z, v}` stays at `MPair x z`. -/
theorem mStep_t2_pair_split {A : BinSemiAut} {c : Bool} {x y z v u w : A.Q}
    (ht : IsType2 (fun q => A.step q c) x y z v)
    (hu : LMem u [x, y]) (hw : LMem w [z, v]) (q : A.Q) :
    mStep A (MPair u w) c q <-> MPair x z q := by
  have hfa_xy : forall t : A.Q, LMem t [x, y] -> A.step t c = A.step x c := fun t htm => by
    rcases List.mem_cons.mp htm with htx | htm'
    . rw [htx]
    . rw [List.mem_singleton.mp htm']; exact ht.2.2.2.2.2.2.1.symm
  have hfa_zv : forall t : A.Q, LMem t [z, v] -> A.step t c = A.step z c := fun t htm => by
    rcases List.mem_cons.mp htm with htz | htm'
    . rw [htz]
    . rw [List.mem_singleton.mp htm']; exact ht.2.2.2.2.2.2.2.1.symm
  have hdisj : forall a b : A.Q, LMem a [x, y] -> LMem b [z, v] -> Not (a = b) := fun a b ha hb hab => by
    rcases List.mem_cons.mp ha with hax | ha'
    . rcases List.mem_cons.mp hb with hbz | hb'
      . exact ht.2.1 (hax.symm.trans (hab.trans hbz))
      . exact ht.2.2.1 (hax.symm.trans (hab.trans (List.mem_singleton.mp hb')))
    . have hay := List.mem_singleton.mp ha'
      rcases List.mem_cons.mp hb with hbz | hb'
      . exact ht.2.2.2.1 (hay.symm.trans (hab.trans hbz))
      . exact ht.2.2.2.2.1 (hay.symm.trans (hab.trans (List.mem_singleton.mp hb')))
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . by_cases hqz : q = z
      . exact Or.inr hqz
      . match isType2_surj_compl ht q hqx hqz with
        | Exists.intro q' hq' =>
          rcases h q' hq' with hqu | hqw
          . have hq'_xy : LMem q' [x, y] := by rw [hqu]; exact hu
            have hxy_p : Exists fun p : A.Q => LMem p [x, y] /\ Not (p = q') := by
              rcases List.mem_cons.mp hq'_xy with hqx' | hq'_y
              . exact Exists.intro y (And.intro (by simp) (fun hpy => ht.1 (hpy.trans hqx').symm))
              . have hqy' := List.mem_singleton.mp hq'_y
                exact Exists.intro x (And.intro (by simp) (fun hpx => ht.1 (hpx.trans hqy')))
            match hxy_p with
            | Exists.intro p (And.intro hp hne) =>
              have hpeq : A.step p c = A.step q' c := (hfa_xy p hp).trans (hfa_xy q' hq'_xy).symm
              rcases h p (hpeq.trans hq') with hpu | hpw
              . exact False.elim (hne (hpu.trans hqu.symm))
              . exact False.elim (hdisj p w hp hw hpw)
          . have hq'_zv : LMem q' [z, v] := by rw [hqw]; exact hw
            have hzv_p : Exists fun p : A.Q => LMem p [z, v] /\ Not (p = q') := by
              rcases List.mem_cons.mp hq'_zv with hqz' | hq'_v
              . exact Exists.intro v (And.intro (by simp) (fun hpv => ht.2.2.2.2.2.1 (hpv.trans hqz').symm))
              . have hqv' := List.mem_singleton.mp hq'_v
                exact Exists.intro z (And.intro (by simp) (fun hpz => ht.2.2.2.2.2.1 (hpz.trans hqv')))
            match hzv_p with
            | Exists.intro p (And.intro hp hne) =>
              have hpeq : A.step p c = A.step q' c := (hfa_zv p hp).trans (hfa_zv q' hq'_zv).symm
              rcases h p (hpeq.trans hq') with hpu | hpw
              . exact False.elim (hdisj u p hu hp hpu.symm)
              . exact False.elim (hne (hpw.trans hqw.symm))
  . rcases h with rfl | rfl
    . exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q').1 hq')
    . exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q').2 hq')

/-- Type 2 step from `MPair u w` when `u = x, w = y` (or `u = z, w = v`) yields `df >= 3`. -/
theorem mStep_t2_pair_same {A : BinSemiAut} {c : Bool} {x y z v : A.Q}
    (ht : IsType2 (fun q => A.step q c) x y z v) :
    (Not (x = z) /\ Not (x = A.step x c) /\ Not (z = A.step x c) /\
      mStep A (MPair x y) c x /\ mStep A (MPair x y) c z /\ mStep A (MPair x y) c (A.step x c)) /\
    (Not (x = z) /\ Not (x = A.step z c) /\ Not (z = A.step z c) /\
      mStep A (MPair z v) c x /\ mStep A (MPair z v) c z /\ mStep A (MPair z v) c (A.step z c)) := by
  refine And.intro ?_ ?_
  . refine And.intro ht.2.1 (And.intro (fun h => (ht.2.2.2.2.2.2.2.2.2.1 x).1 h.symm)
      (And.intro (fun h => (ht.2.2.2.2.2.2.2.2.2.1 x).2 h.symm) (And.intro ?_ (And.intro ?_ ?_))))
    . intro q hq; exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q).1 hq)
    . intro q hq; exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q).2 hq)
    . intro q hq
      rcases ht.2.2.2.2.2.2.2.2.2.2 q x hq with rfl | hp | hp
      . exact Or.inl rfl
      . rcases List.mem_cons.mp hp.1 with rfl | hqm'
        . exact Or.inl rfl
        . rcases List.mem_singleton.mp hqm' with rfl; exact Or.inr rfl
      . rcases List.mem_cons.mp hp.2 with hxz | hxv
        . exact False.elim (ht.2.1 hxz)
        . rcases List.mem_singleton.mp hxv with hxv'; exact False.elim (ht.2.2.1 hxv')
  . refine And.intro ht.2.1 (And.intro (fun h => (ht.2.2.2.2.2.2.2.2.2.1 z).1 h.symm)
      (And.intro (fun h => (ht.2.2.2.2.2.2.2.2.2.1 z).2 h.symm) (And.intro ?_ (And.intro ?_ ?_))))
    . intro q hq; exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q).1 hq)
    . intro q hq; exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q).2 hq)
    . intro q hq
      rcases ht.2.2.2.2.2.2.2.2.2.2 q z hq with rfl | hp | hp
      . exact Or.inl rfl
      . rcases List.mem_cons.mp hp.2 with hzx | hzy
        . exact False.elim (ht.2.1 hzx.symm)
        . rcases List.mem_singleton.mp hzy with hzy'; exact False.elim (ht.2.2.2.1 hzy'.symm)
      . rcases List.mem_cons.mp hp.1 with rfl | hqm'
        . exact Or.inl rfl
        . rcases List.mem_singleton.mp hqm' with rfl; exact Or.inr rfl

/-- Type 2 step from `MPair u w` with `w notin {x, y, z, v}` gives `3` distinct missed states. -/
theorem mStep_t2_pair_out {A : BinSemiAut} {c : Bool} {x y z v u w : A.Q}
    (ht : IsType2 (fun q => A.step q c) x y z v)
    (hw : Not (LMem w [x, y, z, v])) :
    Not (x = z) /\ Not (x = A.step w c) /\ Not (z = A.step w c) /\
      mStep A (MPair u w) c x /\ mStep A (MPair u w) c z /\ mStep A (MPair u w) c (A.step w c) := by
  refine And.intro ht.2.1 (And.intro (fun h => (ht.2.2.2.2.2.2.2.2.2.1 w).1 h.symm)
    (And.intro (fun h => (ht.2.2.2.2.2.2.2.2.2.1 w).2 h.symm) (And.intro ?_ (And.intro ?_ ?_))))
  . intro q hq; exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q).1 hq)
  . intro q hq; exact False.elim ((ht.2.2.2.2.2.2.2.2.2.1 q).2 hq)
  . intro q hq
    rcases ht.2.2.2.2.2.2.2.2.2.2 q w hq with rfl | hp | hp
    . exact Or.inr rfl
    . exact False.elim (hw (by
        rcases List.mem_cons.mp hp.2 with rfl | hm'
        . exact List.mem_cons_self
        . rcases List.mem_singleton.mp hm' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self))
    . exact False.elim (hw (by
        rcases List.mem_cons.mp hp.2 with rfl | hm'
        . exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        . rcases List.mem_singleton.mp hm' with rfl
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Type 3 step from `MEmpty` gives `MSing x`. -/
theorem mStep_t3_empty {A : BinSemiAut} {c : Bool} {x y : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (q : A.Q) :
    mStep A MEmpty c q <-> MSing x q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact hqx
    . match isType3_surj_compl ht q hqx with
      | Exists.intro q' hq' => exact False.elim (h q' hq')
  . subst h; exact False.elim (ht.2.2.1 q' hq')

/-- Type 3 step from `MSing u` when `u in {x, y}` stays at `MSing x`. -/
theorem mStep_t3_sing_in {A : BinSemiAut} {c : Bool} {x y u : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (hu : u = x \/ u = y) (q : A.Q) :
    mStep A (MSing u) c q <-> MSing x q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact hqx
    . match isType3_surj_compl ht q hqx with
      | Exists.intro q' hq' =>
        have hq'u : q' = u := h q' hq'
        subst hq'u
        rcases hu with rfl | rfl
        . exact False.elim (ht.1 (h y (by rw [<- hq']; exact ht.2.1.symm)).symm)
        . exact False.elim (ht.1 (h x (by rw [<- hq']; exact ht.2.1)))
  . subst h; exact False.elim (ht.2.2.1 q' hq')

/-- Type 3 step from `MSing u` when `u notin {x, y}` gives `MPair x (step u c)`. -/
theorem mStep_t3_sing_out {A : BinSemiAut} {c : Bool} {x y u : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (hux : Not (u = x)) (huy : Not (u = y)) (q : A.Q) :
    mStep A (MSing u) c q <-> MPair x (A.step u c) q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . match isType3_surj_compl ht q hqx with
      | Exists.intro q' hq' =>
        have hq'u : q' = u := h q' hq'
        subst hq'u
        exact Or.inr hq'.symm
  . rcases h with rfl | rfl
    . exact False.elim (ht.2.2.1 q' hq')
    . rcases ht.2.2.2 q' u hq' with rfl | hp
      . rfl
      . rcases List.mem_cons.mp hp.2 with hux' | hm'
        . exact False.elim (hux hux')
        . rcases List.mem_singleton.mp hm' with huy'; exact False.elim (huy huy')

/-- Type 3 step from `MPair u v` when `{u, v} = {x, y}` gives `MPair x (step x c)`. -/
theorem mStep_t3_pair_xy {A : BinSemiAut} {c : Bool} {x y : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (q : A.Q) :
    mStep A (MPair x y) c q <-> MPair x (A.step x c) q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . match isType3_surj_compl ht q hqx with
      | Exists.intro q' hq' =>
        rcases h q' hq' with rfl | rfl
        . exact Or.inr hq'.symm
        . exact Or.inr (ht.2.1.trans hq').symm
  . rcases h with rfl | rfl
    . exact False.elim (ht.2.2.1 q' hq')
    . rcases ht.2.2.2 q' x hq' with rfl | hp
      . exact Or.inl rfl
      . rcases List.mem_cons.mp hp.1 with rfl | hqm'
        . exact Or.inl rfl
        . rcases List.mem_singleton.mp hqm' with rfl; exact Or.inr rfl

/-- Type 3 step from `MPair u v` when `u in {x, y}` and `v notin {x, y}` gives `MPair x (step v c)`. -/
theorem mStep_t3_pair_one {A : BinSemiAut} {c : Bool} {x y u v : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y)
    (hu : u = x \/ u = y) (hvx : Not (v = x)) (hvy : Not (v = y)) (q : A.Q) :
    mStep A (MPair u v) c q <-> MPair x (A.step v c) q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqx : q = x
    . exact Or.inl hqx
    . match isType3_surj_compl ht q hqx with
      | Exists.intro q' hq' =>
        rcases h q' hq' with rfl | rfl
        . rcases hu with rfl | rfl
          . exact False.elim (ht.1 (by
              have heq := h y (by rw [<- hq']; exact ht.2.1.symm)
              rcases heq with hyx | hyv
              . exact hyx.symm
              . exact False.elim (hvy hyv.symm)))
          . exact False.elim (ht.1 (by
              have heq := h x (by rw [<- hq']; exact ht.2.1)
              rcases heq with hxy | hxv
              . exact hxy
              . exact False.elim (hvx hxv.symm)))
        . exact Or.inr hq'.symm
  . rcases h with rfl | rfl
    . exact False.elim (ht.2.2.1 q' hq')
    . rcases ht.2.2.2 q' v hq' with rfl | hp
      . exact Or.inr rfl
      . rcases List.mem_cons.mp hp.2 with hvx' | hvm'
        . exact False.elim (hvx hvx')
        . rcases List.mem_singleton.mp hvm' with hvy'; exact False.elim (hvy hvy')

/-- Type 3 step from `MPair u v` when `u != v` and `u, v notin {x, y}` hits `3` distinct missed states. -/
theorem mStep_t3_pair_out {A : BinSemiAut} {c : Bool} {x y u v : A.Q}
    (ht : IsType3 (fun q => A.step q c) x y) (huv : Not (u = v))
    (hux : Not (u = x)) (huy : Not (u = y)) (hvx : Not (v = x)) (hvy : Not (v = y)) :
    Not (x = A.step u c) /\ Not (x = A.step v c) /\ Not (A.step u c = A.step v c) /\
      mStep A (MPair u v) c x /\ mStep A (MPair u v) c (A.step u c) /\ mStep A (MPair u v) c (A.step v c) := by
  refine And.intro (fun h => ht.2.2.1 u h.symm)
    (And.intro (fun h => ht.2.2.1 v h.symm) (And.intro (fun h => ?_) (And.intro ?_ (And.intro ?_ ?_))))
  . rcases ht.2.2.2 u v h with heq | hp
    . exact huv heq
    . rcases List.mem_cons.mp hp.1 with hux' | hm'
      . exact hux hux'
      . rcases List.mem_singleton.mp hm' with huy'; exact huy huy'
  . intro q hq; exact False.elim (ht.2.2.1 q hq)
  . intro q hq
    rcases ht.2.2.2 q u hq with rfl | hp
    . exact Or.inl rfl
    . rcases List.mem_cons.mp hp.2 with hux' | hm'
      . exact False.elim (hux hux')
      . rcases List.mem_singleton.mp hm' with huy'; exact False.elim (huy huy')
  . intro q hq
    rcases ht.2.2.2 q v hq with rfl | hp
    . exact Or.inr rfl
    . rcases List.mem_cons.mp hp.2 with hvx' | hm'
      . exact False.elim (hvx hvx')
      . rcases List.mem_singleton.mp hm' with hvy'; exact False.elim (hvy hvy')

/-- Type 4 step from `MEmpty` gives `MSing z`. -/
theorem mStep_t4_empty {A : BinSemiAut} {c : Bool} {x y z : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (q : A.Q) :
    mStep A MEmpty c q <-> MSing z q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqz : q = z
    . exact hqz
    . match isType4_surj_compl ht q hqz with
      | Exists.intro q' hq' => exact False.elim (h q' hq')
  . subst h; exact False.elim (ht.2.2.2.2.2.1 q' hq')

/-- Type 4 step from `MSing u` when `u in {x, y}` stays at `MSing z`. -/
theorem mStep_t4_sing_in {A : BinSemiAut} {c : Bool} {x y z u : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (hu : u = x \/ u = y) (q : A.Q) :
    mStep A (MSing u) c q <-> MSing z q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqz : q = z
    . exact hqz
    . match isType4_surj_compl ht q hqz with
      | Exists.intro q' hq' =>
        have hq'u : q' = u := h q' hq'
        subst hq'u
        rcases hu with rfl | rfl
        . exact False.elim (ht.1 (h y (by rw [<- hq']; exact ht.2.2.2.1.symm)).symm)
        . exact False.elim (ht.1 (h x (by rw [<- hq']; exact ht.2.2.2.1)))
  . subst h; exact False.elim (ht.2.2.2.2.2.1 q' hq')

/-- Type 4 step from `MSing u` when `u notin {x, y}` gives `MPair z (step u c)`. -/
theorem mStep_t4_sing_out {A : BinSemiAut} {c : Bool} {x y z u : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (hux : Not (u = x)) (huy : Not (u = y)) (q : A.Q) :
    mStep A (MSing u) c q <-> MPair z (A.step u c) q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqz : q = z
    . exact Or.inl hqz
    . match isType4_surj_compl ht q hqz with
      | Exists.intro q' hq' =>
        have hq'u : q' = u := h q' hq'
        subst hq'u
        exact Or.inr hq'.symm
  . rcases h with rfl | rfl
    . exact False.elim (ht.2.2.2.2.2.1 q' hq')
    . rcases ht.2.2.2.2.2.2 q' u hq' with rfl | hp
      . rfl
      . rcases List.mem_cons.mp hp.2 with hux' | hm'
        . exact False.elim (hux hux')
        . rcases List.mem_singleton.mp hm' with huy'; exact False.elim (huy huy')

/-- Type 4 step from `MPair x y` gives `MPair z (step x c)`. -/
theorem mStep_t4_pair_xy {A : BinSemiAut} {c : Bool} {x y z : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (q : A.Q) :
    mStep A (MPair x y) c q <-> MPair z (A.step x c) q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqz : q = z
    . exact Or.inl hqz
    . match isType4_surj_compl ht q hqz with
      | Exists.intro q' hq' =>
        rcases h q' hq' with rfl | rfl
        . exact Or.inr hq'.symm
        . exact Or.inr (ht.2.2.2.1.trans hq').symm
  . rcases h with rfl | rfl
    . exact False.elim (ht.2.2.2.2.2.1 q' hq')
    . rcases ht.2.2.2.2.2.2 q' x hq' with rfl | hp
      . exact Or.inl rfl
      . rcases List.mem_cons.mp hp.1 with rfl | hqm'
        . exact Or.inl rfl
        . rcases List.mem_singleton.mp hqm' with rfl; exact Or.inr rfl

/-- Type 4 step from `MPair u v` when `u in {x, y}` and `v notin {x, y}` gives `MPair z (step v c)`. -/
theorem mStep_t4_pair_one {A : BinSemiAut} {c : Bool} {x y z u v : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z)
    (hu : u = x \/ u = y) (hvx : Not (v = x)) (hvy : Not (v = y)) (q : A.Q) :
    mStep A (MPair u v) c q <-> MPair z (A.step v c) q := by
  refine Iff.intro (fun h => ?_) (fun h q' hq' => ?_)
  . classical
    by_cases hqz : q = z
    . exact Or.inl hqz
    . match isType4_surj_compl ht q hqz with
      | Exists.intro q' hq' =>
        rcases h q' hq' with rfl | rfl
        . rcases hu with rfl | rfl
          . exact False.elim (ht.1 (by
              have heq := h y (by rw [<- hq']; exact ht.2.2.2.1.symm)
              rcases heq with hyx | hyv
              . exact hyx.symm
              . exact False.elim (hvy hyv.symm)))
          . exact False.elim (ht.1 (by
              have heq := h x (by rw [<- hq']; exact ht.2.2.2.1)
              rcases heq with hxy | hxv
              . exact hxy
              . exact False.elim (hvx hxv.symm)))
        . exact Or.inr hq'.symm
  . rcases h with rfl | rfl
    . exact False.elim (ht.2.2.2.2.2.1 q' hq')
    . rcases ht.2.2.2.2.2.2 q' v hq' with rfl | hp
      . exact Or.inr rfl
      . rcases List.mem_cons.mp hp.2 with hvx' | hvm'
        . exact False.elim (hvx hvx')
        . rcases List.mem_singleton.mp hvm' with hvy'; exact False.elim (hvy hvy')

/-- Type 4 step from `MPair u v` when `u != v` and `u, v notin {x, y}` hits `3` distinct missed states. -/
theorem mStep_t4_pair_out {A : BinSemiAut} {c : Bool} {x y z u v : A.Q}
    (ht : IsType4 (fun q => A.step q c) x y z) (huv : Not (u = v))
    (hux : Not (u = x)) (huy : Not (u = y)) (hvx : Not (v = x)) (hvy : Not (v = y)) :
    Not (z = A.step u c) /\ Not (z = A.step v c) /\ Not (A.step u c = A.step v c) /\
      mStep A (MPair u v) c z /\ mStep A (MPair u v) c (A.step u c) /\ mStep A (MPair u v) c (A.step v c) := by
  refine And.intro (fun h => ht.2.2.2.2.2.1 u h.symm)
    (And.intro (fun h => ht.2.2.2.2.2.1 v h.symm) (And.intro (fun h => ?_) (And.intro ?_ (And.intro ?_ ?_))))
  . rcases ht.2.2.2.2.2.2 u v h with heq | hp
    . exact huv heq
    . rcases List.mem_cons.mp hp.1 with hux' | hm'
      . exact hux hux'
      . rcases List.mem_singleton.mp hm' with huy'; exact huy huy'
  . intro q hq; exact False.elim (ht.2.2.2.2.2.1 q hq)
  . intro q hq
    rcases ht.2.2.2.2.2.2 q u hq with rfl | hp
    . exact Or.inl rfl
    . rcases List.mem_cons.mp hp.2 with hux' | hm'
      . exact False.elim (hux hux')
      . rcases List.mem_singleton.mp hm' with huy'; exact False.elim (huy huy')
  . intro q hq
    rcases ht.2.2.2.2.2.2 q v hq with rfl | hp
    . exact Or.inr rfl
    . rcases List.mem_cons.mp hp.2 with hvx' | hm'
      . exact False.elim (hvx hvx')
      . rcases List.mem_singleton.mp hm' with hvy'; exact False.elim (hvy hvy')

/-! ## Section 4: Sauer-Stone (1991) `3`-Fullness via 4-State KMP DFA -/

/-- Transition function for the 4-state KMP factor DFA matching `[p0, p1, p2]`. -/
def kmp3Step (p0 p1 p2 : Bool) (q : Fin 4) (c : Bool) : Fin 4 :=
  match q with
  | Fin.mk 0 _ => if c == p0 then Fin.mk 1 (by decide) else Fin.mk 0 (by decide)
  | Fin.mk 1 _ =>
      if c == p1 then Fin.mk 2 (by decide)
      else if c == p0 then Fin.mk 1 (by decide)
      else Fin.mk 0 (by decide)
  | Fin.mk 2 _ =>
      if c == p2 then Fin.mk 3 (by decide)
      else if p1 == p0 && c == p1 then Fin.mk 2 (by decide)
      else if c == p0 then Fin.mk 1 (by decide)
      else Fin.mk 0 (by decide)
  | Fin.mk 3 _ => Fin.mk 3 (by decide)

/-- 4-state KMP `FinDFA` recognizing `{ w | IsFactor [p0, p1, p2] w }`. -/
def kmp3DFA (p0 p1 p2 : Bool) : FinDFA Bool where
  Q := Fin 4
  start := Fin.mk 0 (by decide)
  step := kmp3Step p0 p1 p2
  accept q := q == Fin.mk 3 (by decide)

/-- Semiautomaton underlying `kmp3DFA p0 p1 p2`. -/
def kmp3Aut (p0 p1 p2 : Bool) : BinSemiAut :=
  ofFinDFA (kmp3DFA p0 p1 p2)

/-- `kmp3Aut` has `4` states. -/
theorem kmp3Aut_stateCount (p0 p1 p2 : Bool) : (kmp3Aut p0 p1 p2).stateCount = 4 := by
  simp only [BinSemiAut.stateCount, kmp3Aut, kmp3DFA]
  rfl

/-- `kmp3Aut p0 p1 p2` maps every state to `3` on `[p0, p1, p2]`. -/
theorem kmp3Aut_compress_word (p0 p1 p2 : Bool) (q : Fin 4) :
    (kmp3Aut p0 p1 p2).act q [p0, p1, p2] = Fin.mk 3 (by decide) := by
  have hact : (ofFinDFA (kmp3DFA p0 p1 p2)).act q [p0, p1, p2] =
      (kmp3DFA p0 p1 p2).run q [p0, p1, p2] := ofFinDFA_act (kmp3DFA p0 p1 p2) q [p0, p1, p2]
  change (ofFinDFA (kmp3DFA p0 p1 p2)).act q [p0, p1, p2] = Fin.mk 3 (by decide)
  rw [hact]
  cases p0 <;> cases p1 <;> cases p2 <;>
    (match q with
     | Fin.mk v hv =>
       match v with
       | 0 => rfl
       | 1 => rfl
       | 2 => rfl
       | 3 => rfl
       | n + 4 => exact False.elim (by omega))

/-- `kmp3Aut p0 p1 p2` is `3`-compressible (witnessed by `[p0, p1, p2]`). -/
theorem kmp3Aut_3compressible (p0 p1 p2 : Bool) : IsKCompressible (kmp3Aut p0 p1 p2) 3 := by
  refine Exists.intro [p0, p1, p2] (And.intro (by intro h; cases h) ?_)
  have h1 : ((kmp3Aut p0 p1 p2).fullImage [p0, p1, p2]).length <= 1 := by
    have hsub : ((kmp3Aut p0 p1 p2).fullImage [p0, p1, p2]).length <=
        ([(Fin.mk 3 (by decide) : Fin 4)] : List (Fin 4)).length := by
      refine nodup_length_le_of_subset ((kmp3Aut p0 p1 p2).nodup_fullImage [p0, p1, p2]) (fun y hy => ?_)
      simp only [BinSemiAut.mem_fullImage] at hy
      match hy with
      | Exists.intro q hq =>
        rw [<- hq, kmp3Aut_compress_word p0 p1 p2 q]
        exact List.mem_cons_self
    simpa using hsub
  simp only [BinSemiAut.deficiency, kmp3Aut_stateCount]
  omega

private def kmpInv (p0 p1 p2 : Bool) (hist : BinWord) (q : Fin 4) : Prop :=
  match q with
  | Fin.mk 0 _ => True
  | Fin.mk 1 _ => Exists fun pre : BinWord => hist = pre ++ [p0]
  | Fin.mk 2 _ => Exists fun pre : BinWord => hist = pre ++ [p0, p1]
  | Fin.mk 3 _ => IsFactor [p0, p1, p2] hist

private theorem kmpInv_step (p0 p1 p2 : Bool) (hist : BinWord) (q : Fin 4) (c : Bool)
    (hq : kmpInv p0 p1 p2 hist q) :
    kmpInv p0 p1 p2 (hist ++ [c]) ((kmp3DFA p0 p1 p2).step q c) := by
  match q with
  | Fin.mk v hv =>
    match v with
    | 0 =>
        cases p0 <;> cases p1 <;> cases p2 <;> cases c <;>
          simp [kmp3DFA, kmp3Step, kmpInv]
    | 1 =>
        match hq with
        | Exists.intro pre hpre =>
          subst hpre
          cases p0 <;> cases p1 <;> cases p2 <;> cases c <;>
            (simp [kmp3DFA, kmp3Step, kmpInv, List.append_assoc]
             try exact Exists.intro pre rfl
             try exact Exists.intro (pre ++ [false]) (List.append_assoc pre [false] [false]).symm
             try exact Exists.intro (pre ++ [true]) (List.append_assoc pre [true] [true]).symm
             try trivial)
    | 2 =>
        match hq with
        | Exists.intro pre hpre =>
          subst hpre
          cases p0 <;> cases p1 <;> cases p2 <;> cases c <;>
            (simp [kmp3DFA, kmp3Step, kmpInv, List.append_assoc]
             try exact Exists.intro pre (Exists.intro [] (by simp))
             try exact Exists.intro (pre ++ [false]) (List.append_assoc pre [false] [false, false]).symm
             try exact Exists.intro (pre ++ [true]) (List.append_assoc pre [true] [true, true]).symm
             try exact Exists.intro (pre ++ [false, true]) (List.append_assoc pre [false, true] [false]).symm
             try exact Exists.intro (pre ++ [true, false]) (List.append_assoc pre [true, false] [true]).symm
             try trivial)
    | 3 =>
        match hq with
        | Exists.intro pre (Exists.intro suf hs) =>
          dsimp only [kmp3DFA, kmp3Step, kmpInv]
          exact Exists.intro pre (Exists.intro (suf ++ [c]) (by rw [hs]; simp [List.append_assoc]))
    | n + 4 => exact False.elim (by omega)

/-- If `kmp3DFA p0 p1 p2` reaches state `3` from `0` on `w`, then `[p0, p1, p2]` is a factor of `w`. -/
theorem kmp3DFA_run_eq_3_imp_factor (p0 p1 p2 : Bool) (w : BinWord)
    (h3 : (kmp3DFA p0 p1 p2).run (Fin.mk 0 (by decide)) w = Fin.mk 3 (by decide)) :
    IsFactor [p0, p1, p2] w := by
  have hrun : forall (ws hist : BinWord) (q : Fin 4), kmpInv p0 p1 p2 hist q ->
      kmpInv p0 p1 p2 (hist ++ ws) ((kmp3DFA p0 p1 p2).run q ws) := by
    intro ws
    induction ws with
    | nil => intro hist q hq; simpa [FinDFA.run] using hq
    | cons c cs ih =>
        intro hist q hq
        have hstep := kmpInv_step p0 p1 p2 hist q c hq
        have hrec := ih (hist ++ [c]) ((kmp3DFA p0 p1 p2).step q c) hstep
        simpa [FinDFA.run, List.append_assoc] using hrec
  have hfin := hrun w [] (Fin.mk 0 (by decide)) trivial
  rw [List.nil_append, h3] at hfin
  exact hfin

/-- Sauer-Stone (1991) `3`-fullness theorem: every `3`-collapsing binary word is `3`-full. -/
theorem collapsing3_imp_full3 (w : BinWord) (hw : IsKCollapsing 3 w) : Is3Full w := by
  intro p0 p1 p2
  have hdf := hw.2 (kmp3Aut p0 p1 p2) (kmp3Aut_3compressible p0 p1 p2)
  have hlen : ((kmp3Aut p0 p1 p2).fullImage w).length <= 1 := by
    simp only [BinSemiAut.deficiency, kmp3Aut_stateCount] at hdf
    omega
  have h3_in : LMem (Fin.mk 3 (by decide) : Fin 4) ((kmp3Aut p0 p1 p2).fullImage w) := by
    refine ((kmp3Aut p0 p1 p2).mem_fullImage w _).mpr (Exists.intro (Fin.mk 3 (by decide)) ?_)
    have hact := ofFinDFA_act (kmp3DFA p0 p1 p2) (Fin.mk 3 (by decide)) w
    change (ofFinDFA (kmp3DFA p0 p1 p2)).act (Fin.mk 3 (by decide)) w = Fin.mk 3 (by decide)
    rw [hact]
    have h3_fix : forall u : BinWord, (kmp3DFA p0 p1 p2).run (Fin.mk 3 (by decide)) u =
        Fin.mk 3 (by decide) := by
      intro u
      induction u with
      | nil => rfl
      | cons c cs ih => exact ih
    exact h3_fix w
  have h0_in : LMem ((kmp3Aut p0 p1 p2).act (Fin.mk 0 (by decide)) w) ((kmp3Aut p0 p1 p2).fullImage w) :=
    ((kmp3Aut p0 p1 p2).mem_fullImage w _).mpr (Exists.intro (Fin.mk 0 (by decide)) rfl)
  have h0_eq : (kmp3Aut p0 p1 p2).act (Fin.mk 0 (by decide)) w = Fin.mk 3 (by decide) := by
    exact Classical.byContradiction (fun hne => by
      have hnod : ([Fin.mk 3 (by decide),
          (kmp3Aut p0 p1 p2).act (Fin.mk 0 (by decide)) w] : List (Fin 4)).Nodup := by
        refine List.nodup_cons.mpr (And.intro ?_
          (List.nodup_cons.mpr (And.intro (fun h => by cases h) List.nodup_nil)))
        intro hm; rcases List.mem_singleton.mp hm with heq; exact hne heq.symm
      have h2 : 2 <= ((kmp3Aut p0 p1 p2).fullImage w).length := by
        refine nodup_length_le_of_subset hnod (fun q hq => ?_)
        rcases List.mem_cons.mp hq with rfl | hq'
        . exact h3_in
        . rcases List.mem_singleton.mp hq' with rfl; exact h0_in
      omega)
  have hact0 := ofFinDFA_act (kmp3DFA p0 p1 p2) (Fin.mk 0 (by decide)) w
  change (ofFinDFA (kmp3DFA p0 p1 p2)).act (Fin.mk 0 (by decide)) w = Fin.mk 3 (by decide) at h0_eq
  rw [hact0] at h0_eq
  exact kmp3DFA_run_eq_3_imp_factor p0 p1 p2 w h0_eq

/-! ## Section 5: Kernel-and-Missing-Set Classification (`Proposition 4`) -/

private def collisions {alpha beta : Type} [DecidableEq beta] (xs : List alpha) (f : alpha -> beta) : Nat :=
  xs.length - (dedupList (xs.map f)).length

private theorem collisions_cons {alpha beta : Type} [DecidableEq beta]
    (a : alpha) (xs : List alpha) (f : alpha -> beta) :
    collisions (a :: xs) f =
      collisions xs f + (if LMem (f a) (dedupList (xs.map f)) then 1 else 0) := by
  simp only [collisions, List.length_cons, List.map_cons, dedupList]
  have hle := dedupList_length_le (xs.map f)
  have hml : (xs.map f).length = xs.length := List.length_map _
  by_cases h : LMem (f a) (dedupList (xs.map f))
  . simp only [h, ite_true]; omega
  . simp only [h, ite_false, List.length_cons]; omega

private theorem collisions_zero_inj {alpha beta : Type} [DecidableEq beta]
    (xs : List alpha) (f : alpha -> beta) (hnd : xs.Nodup) (hz : collisions xs f = 0) :
    forall x y : alpha, LMem x xs -> LMem y xs -> f x = f y -> x = y := by
  induction xs with
  | nil => intro x _ hx; cases hx
  | cons a xs ih =>
      have hna := (List.nodup_cons.mp hnd).1
      have hnd' := (List.nodup_cons.mp hnd).2
      have hcc := collisions_cons a xs f
      rw [hz] at hcc
      by_cases hm : LMem (f a) (dedupList (xs.map f))
      . simp only [hm, ite_true] at hcc; omega
      . simp only [hm, ite_false] at hcc
        have hzc : collisions xs f = 0 := by omega
        have hna_img : forall b : alpha, LMem b xs -> Not (f a = f b) := by
          intro b hb heq
          apply hm
          simp only [mem_dedupList, List.mem_map]
          exact Exists.intro b (And.intro hb heq.symm)
        intro x y hx hy hxy
        rcases List.mem_cons.mp hx with rfl | hx'
        . rcases List.mem_cons.mp hy with rfl | hy'
          . rfl
          . exact False.elim (hna_img y hy' hxy)
        . rcases List.mem_cons.mp hy with rfl | hy'
          . exact False.elim (hna_img x hx' hxy.symm)
          . exact ih hnd' hzc x y hx' hy' hxy

private theorem collisions_one_pair {alpha beta : Type} [DecidableEq beta]
    (xs : List alpha) (f : alpha -> beta) (hnd : xs.Nodup) (h1 : collisions xs f = 1) :
    Exists fun x : alpha => Exists fun y : alpha =>
      LMem x xs /\ LMem y xs /\ Not (x = y) /\ f x = f y /\
        (forall a b : alpha, LMem a xs -> LMem b xs -> f a = f b ->
          a = b \/ (LMem a [x, y] /\ LMem b [x, y])) := by
  induction xs with
  | nil => simp [collisions] at h1
  | cons a xs ih =>
      have hna := (List.nodup_cons.mp hnd).1
      have hnd' := (List.nodup_cons.mp hnd).2
      have hcc := collisions_cons a xs f
      rw [h1] at hcc
      by_cases hm : LMem (f a) (dedupList (xs.map f))
      . simp only [hm, ite_true] at hcc
        have hz : collisions xs f = 0 := by omega
        have hinj := collisions_zero_inj xs f hnd' hz
        simp only [mem_dedupList, List.mem_map] at hm
        match hm with
        | Exists.intro y (And.intro hy hya) =>
          refine Exists.intro a (Exists.intro y (And.intro List.mem_cons_self
            (And.intro (List.mem_cons_of_mem a hy) (And.intro ?_ (And.intro hya.symm ?_)))))
          . intro heq; subst heq; exact hna hy
          . intro u v hu hv huv
            rcases List.mem_cons.mp hu with rfl | hu'
            . rcases List.mem_cons.mp hv with rfl | hv'
              . exact Or.inl rfl
              . have hvy : v = y := hinj v y hv' hy (huv.symm.trans hya.symm)
                subst hvy
                exact Or.inr (And.intro (by simp) (by simp))
            . rcases List.mem_cons.mp hv with rfl | hv'
              . have huy : u = y := hinj u y hu' hy (huv.trans hya.symm)
                subst huy
                exact Or.inr (And.intro (by simp) (by simp))
              . exact Or.inl (hinj u v hu' hv' huv)
      . simp only [hm, ite_false] at hcc
        have h1' : collisions xs f = 1 := by omega
        match ih hnd' h1' with
        | Exists.intro x (Exists.intro y (And.intro hx (And.intro hy (And.intro hne (And.intro hxy hrest))))) =>
          refine Exists.intro x (Exists.intro y (And.intro (List.mem_cons_of_mem a hx)
            (And.intro (List.mem_cons_of_mem a hy) (And.intro hne (And.intro hxy ?_)))))
          intro u v hu hv huv
          have hna_img : forall b : alpha, LMem b xs -> Not (f a = f b) := by
            intro b hb heq
            apply hm
            simp only [mem_dedupList, List.mem_map]
            exact Exists.intro b (And.intro hb heq.symm)
          rcases List.mem_cons.mp hu with rfl | hu'
          . rcases List.mem_cons.mp hv with rfl | hv'
            . exact Or.inl rfl
            . exact False.elim (hna_img v hv' huv)
          . rcases List.mem_cons.mp hv with rfl | hv'
            . exact False.elim (hna_img u hu' huv.symm)
            . exact hrest u v hu' hv' huv

private theorem collisions_two_cases {alpha beta : Type} [DecidableEq beta]
    (xs : List alpha) (f : alpha -> beta) (hnd : xs.Nodup) (h2 : collisions xs f = 2) :
    (Exists fun x : alpha => Exists fun y : alpha => Exists fun z : alpha =>
      LMem x xs /\ LMem y xs /\ LMem z xs /\
        Not (x = y) /\ Not (x = z) /\ Not (y = z) /\
        f x = f y /\ f y = f z /\
        (forall a b : alpha, LMem a xs -> LMem b xs -> f a = f b ->
          a = b \/ (LMem a [x, y, z] /\ LMem b [x, y, z]))) \/
    (Exists fun x : alpha => Exists fun y : alpha => Exists fun z : alpha => Exists fun v : alpha =>
      LMem x xs /\ LMem y xs /\ LMem z xs /\ LMem v xs /\
        Not (x = y) /\ Not (x = z) /\ Not (x = v) /\ Not (y = z) /\ Not (y = v) /\ Not (z = v) /\
        f x = f y /\ f z = f v /\ Not (f x = f z) /\
        (forall a b : alpha, LMem a xs -> LMem b xs -> f a = f b ->
          a = b \/ (LMem a [x, y] /\ LMem b [x, y]) \/ (LMem a [z, v] /\ LMem b [z, v]))) := by
  induction xs with
  | nil => simp [collisions] at h2
  | cons a xs ih =>
      have hna := (List.nodup_cons.mp hnd).1
      have hnd' := (List.nodup_cons.mp hnd).2
      have hcc := collisions_cons a xs f
      rw [h2] at hcc
      by_cases hm : LMem (f a) (dedupList (xs.map f))
      . simp only [hm, ite_true] at hcc
        have h1 : collisions xs f = 1 := by omega
        match collisions_one_pair xs f hnd' h1 with
        | Exists.intro x (Exists.intro y (And.intro hx (And.intro hy (And.intro hxy (And.intro hfxy hrest))))) =>
          simp only [LMem, mem_dedupList, List.mem_map] at hm
          match hm with
          | Exists.intro w (And.intro hw hwa) =>
            have haw : f a = f w := hwa.symm
            have hax : Not (a = x) := fun h => hna (by rw [h]; exact hx)
            have hay : Not (a = y) := fun h => hna (by rw [h]; exact hy)
            by_cases hfxw : f w = f x
            . -- Triple fiber `{a, x, y}`
              refine Or.inl (Exists.intro a (Exists.intro x (Exists.intro y
                (And.intro List.mem_cons_self (And.intro (List.mem_cons_of_mem a hx)
                (And.intro (List.mem_cons_of_mem a hy)
                (And.intro hax (And.intro hay (And.intro hxy (And.intro (haw.trans hfxw)
                (And.intro hfxy ?_)))))))))))
              intro u v hu hv huv
              have hun_eq : forall t : alpha, LMem t xs -> f a = f t -> LMem t [x, y] := fun t ht hat => by
                rcases hrest w t hw ht (hwa.trans hat) with heq | hm_pair
                . have hwt' : f t = f x := by rw [<- heq]; exact hfxw
                  rcases hrest t x ht hx hwt' with htx | hm_pair'
                  . exact (by rw [htx]; exact List.mem_cons_self)
                  . exact hm_pair'.1
                . exact hm_pair.2
              rcases List.mem_cons.mp hu with hua | hu'
              . rcases List.mem_cons.mp hv with hva | hv'
                . exact Or.inl (hua.trans hva.symm)
                . exact Or.inr (And.intro (by rw [hua]; exact List.mem_cons_self)
                    (List.mem_cons_of_mem a (hun_eq v hv' (by rw [<- hua]; exact huv))))
              . rcases List.mem_cons.mp hv with hva | hv'
                . exact Or.inr (And.intro (List.mem_cons_of_mem a (hun_eq u hu' (by rw [<- hva]; exact huv.symm)))
                    (by rw [hva]; exact List.mem_cons_self))
                . rcases hrest u v hu' hv' huv with heq | hp_uv
                  . exact Or.inl heq
                  . exact Or.inr (And.intro (List.mem_cons_of_mem a hp_uv.1) (List.mem_cons_of_mem a hp_uv.2))
            . -- Double pair `{x, y}` and `{a, w}`
              have hwx : Not (w = x) := fun h => hfxw (by rw [h])
              have hwy : Not (w = y) := fun h => hfxw (by rw [h, hfxy])
              have haw_ne : Not (a = w) := fun h => hna (by rw [h]; exact hw)
              refine Or.inr (Exists.intro x (Exists.intro y (Exists.intro a (Exists.intro w
                (And.intro (List.mem_cons_of_mem a hx) (And.intro (List.mem_cons_of_mem a hy)
                (And.intro List.mem_cons_self (And.intro (List.mem_cons_of_mem a hw)
                (And.intro hxy (And.intro (Ne.symm hax) (And.intro (Ne.symm hwx) (And.intro (Ne.symm hay)
                (And.intro (Ne.symm hwy) (And.intro haw_ne (And.intro hfxy (And.intro haw
                (And.intro (fun heq => hfxw (hwa.trans heq.symm)) ?_)))))))))))))))))
              intro u v hu hv huv
              have hunw : forall t : alpha, LMem t xs -> f a = f t -> t = w := by
                intro t ht hft
                rcases hrest t w ht hw (hft.symm.trans haw) with rfl | hpair_tw
                . rfl
                . rcases List.mem_cons.mp hpair_tw.2 with heq | hm'
                  . exact False.elim (hwx heq)
                  . rcases List.mem_singleton.mp hm' with heq; exact False.elim (hwy heq)
              rcases List.mem_cons.mp hu with rfl | hu'
              . rcases List.mem_cons.mp hv with rfl | hv'
                . exact Or.inl rfl
                . have hvw := hunw v hv' huv
                  subst hvw
                  exact Or.inr (Or.inr (And.intro (by simp) (by simp)))
              . rcases List.mem_cons.mp hv with rfl | hv'
                . have huw := hunw u hu' huv.symm
                  subst huw
                  exact Or.inr (Or.inr (And.intro (by simp) (by simp)))
                . rcases hrest u v hu' hv' huv with heq | hp_uv
                  . exact Or.inl heq
                  . exact Or.inr (Or.inl (And.intro hp_uv.1 hp_uv.2))
      . simp only [hm, ite_false] at hcc
        have h2' : collisions xs f = 2 := by omega
        have hna_img : forall b : alpha, LMem b xs -> Not (f a = f b) := by
          intro b hb heq
          apply hm
          simp only [LMem, mem_dedupList, List.mem_map]
          exact Exists.intro b (And.intro hb heq.symm)
        rcases ih hnd' h2' with h3_rec | h4_rec
        . match h3_rec with
          | Exists.intro x (Exists.intro y (Exists.intro z (And.intro hx (And.intro hy (And.intro hz
              (And.intro hxy (And.intro hxz (And.intro hyz (And.intro h1 (And.intro h2f hrest)))))))))) =>
            refine Or.inl (Exists.intro x (Exists.intro y (Exists.intro z
              (And.intro (List.mem_cons_of_mem a hx) (And.intro (List.mem_cons_of_mem a hy)
              (And.intro (List.mem_cons_of_mem a hz) (And.intro hxy (And.intro hxz
              (And.intro hyz (And.intro h1 (And.intro h2f ?_)))))))))))
            intro u v hu hv huv
            rcases List.mem_cons.mp hu with rfl | hu'
            . rcases List.mem_cons.mp hv with rfl | hv'
              . exact Or.inl rfl
              . exact False.elim (hna_img v hv' huv)
            . rcases List.mem_cons.mp hv with rfl | hv'
              . exact False.elim (hna_img u hu' huv.symm)
              . exact hrest u v hu' hv' huv
        . match h4_rec with
          | Exists.intro x (Exists.intro y (Exists.intro z (Exists.intro v (And.intro hx (And.intro hy
              (And.intro hz (And.intro hv (And.intro hxy (And.intro hxz (And.intro hxv
              (And.intro hyz (And.intro hyv (And.intro hzv (And.intro h1
              (And.intro h2f (And.intro hne hrest)))))))))))))))) =>
            refine Or.inr (Exists.intro x (Exists.intro y (Exists.intro z (Exists.intro v
              (And.intro (List.mem_cons_of_mem a hx) (And.intro (List.mem_cons_of_mem a hy)
              (And.intro (List.mem_cons_of_mem a hz) (And.intro (List.mem_cons_of_mem a hv)
              (And.intro hxy (And.intro hxz (And.intro hxv (And.intro hyz (And.intro hyv
              (And.intro hzv (And.intro h1 (And.intro h2f (And.intro hne ?_)))))))))))))))))
            intro u w hu hw huw
            rcases List.mem_cons.mp hu with rfl | hu'
            . rcases List.mem_cons.mp hw with rfl | hw'
              . exact Or.inl rfl
              . exact False.elim (hna_img w hw' huw)
            . rcases List.mem_cons.mp hw with rfl | hw'
              . exact False.elim (hna_img u hu' huw.symm)
              . exact hrest u w hu' hw' huw

/-- Proposition 4: Every letter of a proper `3`-compressible semiautomaton lies in `LetterClass`. -/
theorem prop4_letter_classification (A : BinSemiAut) (hprop : IsProper3Compressible A) (c : Bool) :
    LetterClass (fun q => A.step q c) := by
  have hdf_lt : A.deficiency [c] < 3 := hprop.2 [c] (by simp)
  have hcol : collisions (FinAlpha.univ : List A.Q) (fun q => A.step q c) = A.deficiency [c] := by
    simp only [collisions, BinSemiAut.deficiency, BinSemiAut.stateCount, BinSemiAut.fullImage,
      BinSemiAut.imageList]
    have hmap : (FinAlpha.univ.map (fun q : A.Q => A.act q [c])) =
        FinAlpha.univ.map (fun q : A.Q => A.step q c) := by
      refine List.map_congr_left (fun q _ => ?_)
      simp [BinSemiAut.act_cons, BinSemiAut.act_nil]
    rw [hmap]
  have hc_lt : collisions (FinAlpha.univ : List A.Q) (fun q => A.step q c) < 3 := by omega
  by_cases hc0 : collisions (FinAlpha.univ : List A.Q) (fun q => A.step q c) = 0
  . exact LetterClass.perm (isPerm_of_inj (fun x y heq =>
      collisions_zero_inj _ _ FinAlpha.nodup_univ hc0 x y (FinAlpha.mem_univ x) (FinAlpha.mem_univ y) heq))
  . by_cases hc1 : collisions (FinAlpha.univ : List A.Q) (fun q => A.step q c) = 1
    . -- `df = 1`: unique missing state `z`, unique collision `{x, y}`.
      have hml : (A.missingList [c]).length = 1 := by
        rw [<- A.deficiency_eq_missingList_length, <- hcol, hc1]
      cases hmiss : A.missingList [c] with
      | nil => rw [hmiss] at hml; simp at hml
      | cons z rest =>
          have hnil : rest = [] := by
            rw [hmiss] at hml; simp only [List.length_cons] at hml
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hnil
          have hz_miss : forall q : A.Q, Not (A.step q c = z) := by
            intro q hq
            have hm : LMem z (A.missingList [c]) := by rw [hmiss]; exact List.mem_cons_self
            rw [A.mem_missingList, A.mem_fullImage] at hm
            exact hm (Exists.intro q (by simpa [BinSemiAut.act_cons, BinSemiAut.act_nil] using hq))
          match collisions_one_pair (FinAlpha.univ : List A.Q) (fun q => A.step q c) FinAlpha.nodup_univ hc1 with
          | Exists.intro x (Exists.intro y (And.intro _ (And.intro _ (And.intro hxy (And.intro hfx hrest))))) =>
            have hinj_f : forall q1 q2 : A.Q, A.step q1 c = A.step q2 c ->
                q1 = q2 \/ (LMem q1 [x, y] /\ LMem q2 [x, y]) :=
              fun q1 q2 heq => hrest q1 q2 (FinAlpha.mem_univ q1) (FinAlpha.mem_univ q2) heq
            by_cases hzx : z = x
            . subst hzx
              exact LetterClass.type3 z y (And.intro hxy (And.intro hfx (And.intro hz_miss hinj_f)))
            . by_cases hzy : z = y
              . subst hzy
                refine LetterClass.type3 z x (And.intro (Ne.symm hxy) (And.intro hfx.symm (And.intro hz_miss ?_)))
                intro q1 q2 heq
                rcases hinj_f q1 q2 heq with rfl | hp
                . exact Or.inl rfl
                . exact Or.inr (And.intro (by simpa [or_comm] using hp.1) (by simpa [or_comm] using hp.2))
              . by_cases hfzx : A.step z c = x
                . exact LetterClass.type4 x y z (And.intro hxy (And.intro (Ne.symm hzx)
                    (And.intro (Ne.symm hzy) (And.intro hfx (And.intro hfzx (And.intro hz_miss hinj_f))))))
                . by_cases hfzy : A.step z c = y
                  . refine LetterClass.type4 y x z (And.intro (Ne.symm hxy) (And.intro (Ne.symm hzy)
                      (And.intro (Ne.symm hzx) (And.intro hfx.symm (And.intro hfzy (And.intro hz_miss ?_))))))
                    intro q1 q2 heq
                    rcases hinj_f q1 q2 heq with rfl | hp
                    . exact Or.inl rfl
                    . exact Or.inr (And.intro (by simpa [or_comm] using hp.1) (by simpa [or_comm] using hp.2))
                  . -- Non-proper item 4: `[c, c, c]` misses `z`, `step z c`, `step (step z c) c`!
                    exfalso
                    have h3 := hprop.2 [c, c, c] (by simp)
                    have hdz : Not (A.step z c = z) := fun h => hz_miss z h
                    have hdfz : Not (A.step (A.step z c) c = z) := fun h => hz_miss _ h
                    have hstep2_ne : Not (A.step (A.step z c) c = A.step z c) := by
                      intro heq
                      rcases hinj_f (A.step z c) z heq with hzz | hp
                      . exact hdz hzz
                      . rcases List.mem_cons.mp hp.2 with rfl | hm'
                        . exact hzx rfl
                        . rcases List.mem_singleton.mp hm' with rfl; exact hzy rfl
                    have hm1 : mRun A MEmpty [c] z :=
                      (mRun_empty_iff_mem_missingList A [c] z).mpr (by rw [hmiss]; exact List.mem_cons_self)
                    have hm2_z : mRun A MEmpty [c, c] z := fun q hq => False.elim (hz_miss q hq)
                    have hm2_fz : mRun A MEmpty [c, c] (A.step z c) := by
                      rw [<- List.singleton_append, mRun_append]
                      intro q hq
                      rcases hinj_f q z hq with rfl | hp
                      . exact hm1
                      . rcases List.mem_cons.mp hp.2 with rfl | hm'
                        . exact False.elim (hzx rfl)
                        . rcases List.mem_singleton.mp hm' with rfl; exact False.elim (hzy rfl)
                    have hm3_z : mRun A MEmpty [c, c, c] z := fun q hq => False.elim (hz_miss q hq)
                    have hm3_fz : mRun A MEmpty [c, c, c] (A.step z c) := by
                      have hsplit : ([c, c, c] : BinWord) = [c, c] ++ [c] := rfl
                      rw [hsplit, mRun_append]
                      intro q hq
                      rcases hinj_f q z hq with rfl | hp
                      . exact hm2_z
                      . rcases List.mem_cons.mp hp.2 with rfl | hm'
                        . exact False.elim (hzx rfl)
                        . rcases List.mem_singleton.mp hm' with rfl; exact False.elim (hzy rfl)
                    have hm3_ffz : mRun A MEmpty [c, c, c] (A.step (A.step z c) c) := by
                      have hsplit : ([c, c, c] : BinWord) = [c, c] ++ [c] := rfl
                      rw [hsplit, mRun_append]
                      intro q hq
                      rcases hinj_f q (A.step z c) hq with rfl | hp
                      . exact hm2_fz
                      . rcases List.mem_cons.mp hp.2 with hfx | hm'
                        . exact False.elim (hfzx hfx)
                        . rcases List.mem_singleton.mp hm' with hfy; exact False.elim (hfzy hfy)
                    have hge := deficiency_ge_3_of_triple A [c, c, c] (Ne.symm hdz) (Ne.symm hdfz)
                      (Ne.symm hstep2_ne) hm3_z hm3_fz hm3_ffz
                    omega
    . -- `df = 2`!
      have hc2 : collisions (FinAlpha.univ : List A.Q) (fun q => A.step q c) = 2 := by omega
      have hml : (A.missingList [c]).length = 2 := by
        rw [<- A.deficiency_eq_missingList_length, <- hcol, hc2]
      cases hmiss : A.missingList [c] with
      | nil => rw [hmiss] at hml; simp at hml
      | cons u rest =>
          cases rest with
          | nil => rw [hmiss] at hml; simp at hml
          | cons v rest2 =>
              have hnil : rest2 = [] := by
                rw [hmiss] at hml; simp only [List.length_cons] at hml
                exact List.eq_nil_of_length_eq_zero (by omega)
              subst hnil
              have huv_nd : ([u, v] : List A.Q).Nodup := by
                rw [<- hmiss]; exact A.nodup_missingList [c]
              have huv_ne : Not (u = v) := fun h => by
                exact (List.nodup_cons.mp huv_nd).1 (by rw [h]; exact List.mem_cons_self)
              have hu_miss : forall q : A.Q, Not (A.step q c = u) := by
                intro q hq
                have hm : LMem u (A.missingList [c]) := by rw [hmiss]; exact List.mem_cons_self
                rw [A.mem_missingList, A.mem_fullImage] at hm
                exact hm (Exists.intro q (by simpa [BinSemiAut.act_cons, BinSemiAut.act_nil] using hq))
              have hv_miss : forall q : A.Q, Not (A.step q c = v) := by
                intro q hq
                have hm : LMem v (A.missingList [c]) := by
                  rw [hmiss]; exact List.mem_cons_of_mem _ List.mem_cons_self
                rw [A.mem_missingList, A.mem_fullImage] at hm
                exact hm (Exists.intro q (by simpa [BinSemiAut.act_cons, BinSemiAut.act_nil] using hq))
              match collisions_two_cases (FinAlpha.univ : List A.Q) (fun q => A.step q c)
                  FinAlpha.nodup_univ hc2 with
              | Or.inl (Exists.intro x (Exists.intro y (Exists.intro z (And.intro _ (And.intro _ (And.intro _
                  (And.intro hxy (And.intro hxz (And.intro hyz (And.intro hfx (And.intro hfy hrest))))))))))) =>
                have hinj_f : forall q1 q2 : A.Q, A.step q1 c = A.step q2 c ->
                    q1 = q2 \/ (LMem q1 [x, y, z] /\ LMem q2 [x, y, z]) :=
                  fun q1 q2 heq => hrest q1 q2 (FinAlpha.mem_univ q1) (FinAlpha.mem_univ q2) heq
                by_cases hum : LMem u [x, y, z]
                . by_cases hvm : LMem v [x, y, z]
                  . -- `{u, v} <= {x, y, z}`: let `w3` be the remaining state in `{x, y, z} \ {u, v}`!
                    have hex_w : Exists fun w3 : A.Q => LMem w3 [x, y, z] /\ Not (w3 = u) /\ Not (w3 = v) := by
                      by_cases hxu : x = u
                      . by_cases hyv : y = v
                        . exact Exists.intro z (And.intro (by simp) (And.intro (by rw [<- hxu]; exact Ne.symm hxz)
                            (by rw [<- hyv]; exact Ne.symm hyz)))
                        . by_cases hyu : y = u
                          . exact False.elim (hxy (hxu.trans hyu.symm))
                          . exact Exists.intro y (And.intro (by simp) (And.intro hyu hyv))
                      . by_cases hxv : x = v
                        . by_cases hyu : y = u
                          . exact Exists.intro z (And.intro (by simp) (And.intro (by rw [<- hyu]; exact Ne.symm hyz)
                              (by rw [<- hxv]; exact Ne.symm hxz)))
                          . by_cases hyv : y = v
                            . exact False.elim (hxy (hxv.trans hyv.symm))
                            . exact Exists.intro y (And.intro (by simp) (And.intro hyu hyv))
                        . exact Exists.intro x (And.intro (by simp) (And.intro hxu hxv))
                    match hex_w with
                    | Exists.intro w3 (And.intro hw3 (And.intro hwu hwv)) =>
                      have hfa : forall t : A.Q, LMem t [x, y, z] -> A.step t c = A.step x c := by
                        intro t ht
                        rcases List.mem_cons.mp ht with rfl | ht'; rfl
                        rcases List.mem_cons.mp ht' with rfl | ht''; exact hfx.symm
                        rcases List.mem_singleton.mp ht'' with rfl; exact (hfx.trans hfy).symm
                      refine LetterClass.type1 u v w3 (And.intro huv_ne (And.intro (Ne.symm hwu)
                        (And.intro (Ne.symm hwv) (And.intro ((hfa u hum).trans (hfa v hvm).symm)
                        (And.intro ((hfa v hvm).trans (hfa w3 hw3).symm)
                        (And.intro (fun q => And.intro (hu_miss q) (hv_miss q))
                        (fun q1 q2 heq => ?_)))))))
                      rcases hinj_f q1 q2 heq with rfl | hp
                      . exact Or.inl rfl
                      . have hsub_xyz : forall t : A.Q, LMem t [x, y, z] -> LMem t [u, v, w3] := by
                          intro t ht
                          by_cases htu : t = u; exact (by rw [htu]; exact List.mem_cons_self)
                          by_cases htv : t = v; exact (by rw [htv]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                          by_cases htw : t = w3
                          . rw [htw]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                          . exfalso
                            have h4nd : ([t, u, v, w3] : List A.Q).Nodup := by
                              refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr
                                (And.intro ?_ (List.nodup_cons.mpr
                                  (And.intro (fun hm => hwv (List.mem_singleton.mp hm).symm) (by simp))))))
                              . intro hm
                                rcases List.mem_cons.mp hm with h | hm'; exact htu h
                                rcases List.mem_cons.mp hm' with h | hm''; exact htv h
                                exact htw (List.mem_singleton.mp hm'')
                              . intro hm
                                rcases List.mem_cons.mp hm with h | hm'; exact huv_ne h
                                exact hwu (List.mem_singleton.mp hm').symm
                            have h4len : ([t, u, v, w3] : List A.Q).length <= ([x, y, z] : List A.Q).length := by
                              refine nodup_length_le_of_subset h4nd (fun a ha => ?_)
                              rcases List.mem_cons.mp ha with rfl | ha1; exact ht
                              rcases List.mem_cons.mp ha1 with rfl | ha2; exact hum
                              rcases List.mem_cons.mp ha2 with rfl | ha3; exact hvm
                              rw [List.mem_singleton.mp ha3]; exact hw3
                            simp only [List.length_cons, List.length_nil] at h4len
                            omega
                        exact Or.inr (And.intro (hsub_xyz q1 hp.1) (hsub_xyz q2 hp.2))
                  . -- `v notin {x, y, z}` -> `[c, c]` misses `u, v, step v c`!
                    exfalso
                    have h3 := hprop.2 [c, c] (by simp)
                    have hm_v : mRun A MEmpty [c, c] (A.step v c) := by
                      rw [<- List.singleton_append, mRun_append]
                      intro q hq
                      rcases hinj_f q v hq with hqv | hp
                      . rw [hqv]
                        exact (mRun_empty_iff_mem_missingList A [c] v).mpr
                          (by rw [hmiss]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                      . exact False.elim (hvm hp.2)
                    have hm_u : mRun A MEmpty [c, c] u := fun q hq => False.elim (hu_miss q hq)
                    have hm_v0 : mRun A MEmpty [c, c] v := fun q hq => False.elim (hv_miss q hq)
                    have hge := deficiency_ge_3_of_triple A [c, c] huv_ne
                      (fun h => hu_miss v h.symm) (fun h => hv_miss v h.symm) hm_u hm_v0 hm_v
                    omega
                . -- `u notin {x, y, z}` -> `[c, c]` misses `u, v, step u c`!
                  exfalso
                  have h3 := hprop.2 [c, c] (by simp)
                  have hm_u : mRun A MEmpty [c, c] (A.step u c) := by
                    rw [<- List.singleton_append, mRun_append]
                    intro q hq
                    rcases hinj_f q u hq with hqu | hp
                    . rw [hqu]
                      exact (mRun_empty_iff_mem_missingList A [c] u).mpr (by rw [hmiss]; exact List.mem_cons_self)
                    . exact False.elim (hum hp.2)
                  have hm_u0 : mRun A MEmpty [c, c] u := fun q hq => False.elim (hu_miss q hq)
                  have hm_v0 : mRun A MEmpty [c, c] v := fun q hq => False.elim (hv_miss q hq)
                  have hge := deficiency_ge_3_of_triple A [c, c] huv_ne
                    (fun h => hu_miss u h.symm) (fun h => hv_miss u h.symm) hm_u0 hm_v0 hm_u
                  omega
              | Or.inr (Exists.intro x (Exists.intro y (Exists.intro z (Exists.intro w (And.intro _ (And.intro _
                  (And.intro _ (And.intro _ (And.intro hxy (And.intro hxz (And.intro hxw (And.intro hyz
                  (And.intro hyw (And.intro hzw (And.intro hfx (And.intro hfz
                  (And.intro hne_im hrest))))))))))))))))) =>
                have hinj_f : forall q1 q2 : A.Q, A.step q1 c = A.step q2 c ->
                    q1 = q2 \/ (LMem q1 [x, y] /\ LMem q2 [x, y]) \/ (LMem q1 [z, w] /\ LMem q2 [z, w]) :=
                  fun q1 q2 heq => hrest q1 q2 (FinAlpha.mem_univ q1) (FinAlpha.mem_univ q2) heq
                -- Helper: if `t in {u, v}` has no fiber-mate outside `{u, v}`, then `step t c` fails.
                have hcc_miss : forall t : A.Q, LMem t [u, v] ->
                    (forall q : A.Q, A.step q c = A.step t c -> LMem q [u, v]) -> False := by
                  intro t ht hpre
                  have h3 := hprop.2 [c, c] (by simp)
                  have hm_t : mRun A MEmpty [c, c] (A.step t c) := by
                    rw [<- List.singleton_append, mRun_append]
                    intro q hq
                    have hquv := hpre q hq
                    rw [mRun_empty_iff_mem_missingList, hmiss]
                    exact hquv
                  have hm_u0 : mRun A MEmpty [c, c] u := fun q hq => False.elim (hu_miss q hq)
                  have hm_v0 : mRun A MEmpty [c, c] v := fun q hq => False.elim (hv_miss q hq)
                  have hge := deficiency_ge_3_of_triple A [c, c] huv_ne
                    (fun h => hu_miss t h.symm) (fun h => hv_miss t h.symm) hm_u0 hm_v0 hm_t
                  omega
                by_cases huxy : LMem u [x, y]
                . by_cases hvxy : LMem v [x, y]
                  . exfalso
                    refine hcc_miss x (by
                      rcases List.mem_cons.mp huxy with rfl | huxy'; exact List.mem_cons_self
                      rcases List.mem_singleton.mp huxy' with rfl
                      rcases List.mem_cons.mp hvxy with rfl | hvxy'; exact List.mem_cons_of_mem _ List.mem_cons_self
                      rcases List.mem_singleton.mp hvxy' with rfl; exact False.elim (huv_ne rfl)) (fun q hq => ?_)
                    rcases hinj_f q x hq with rfl | hp | hp
                    . rcases List.mem_cons.mp huxy with rfl | huxy'; exact List.mem_cons_self
                      rcases List.mem_singleton.mp huxy' with rfl
                      rcases List.mem_cons.mp hvxy with rfl | hvxy'; exact List.mem_cons_of_mem _ List.mem_cons_self
                      rcases List.mem_singleton.mp hvxy' with rfl; exact False.elim (huv_ne rfl)
                    . rcases List.mem_cons.mp hp.1 with rfl | hq1'
                      . rcases List.mem_cons.mp huxy with rfl | huxy'; exact List.mem_cons_self
                        rcases List.mem_singleton.mp huxy' with rfl
                        rcases List.mem_cons.mp hvxy with rfl | hvxy'; exact List.mem_cons_of_mem _ List.mem_cons_self
                        rcases List.mem_singleton.mp hvxy' with rfl; exact False.elim (huv_ne rfl)
                      . rcases List.mem_singleton.mp hq1' with rfl
                        rcases List.mem_cons.mp huxy with rfl | huxy'
                        . rcases List.mem_cons.mp hvxy with rfl | hvxy'; exact False.elim (huv_ne rfl)
                          rcases List.mem_singleton.mp hvxy' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self
                        . rcases List.mem_singleton.mp huxy' with rfl; exact List.mem_cons_self
                    . rcases List.mem_cons.mp hp.2 with hxz' | hxw'
                      . exact False.elim (hxz hxz')
                      . exact False.elim (hxw (List.mem_singleton.mp hxw'))
                  . by_cases hvzw : LMem v [z, w]
                    . -- `u in {x, y}`, `v in {z, w}` -> `IsType2`!
                      have hex_yp : Exists fun yp : A.Q => LMem yp [x, y] /\ Not (yp = u) := by
                        rcases List.mem_cons.mp huxy with rfl | hu'
                        . exact Exists.intro y (And.intro (by simp) (Ne.symm hxy))
                        . rcases List.mem_singleton.mp hu' with rfl; exact Exists.intro x (And.intro (by simp) hxy)
                      have hex_vp : Exists fun vp : A.Q => LMem vp [z, w] /\ Not (vp = v) := by
                        rcases List.mem_cons.mp hvzw with rfl | hv'
                        . exact Exists.intro w (And.intro (by simp) (Ne.symm hzw))
                        . rcases List.mem_singleton.mp hv' with rfl; exact Exists.intro z (And.intro (by simp) hzw)
                      match hex_yp, hex_vp with
                      | Exists.intro yp (And.intro hyp hyu), Exists.intro vp (And.intro hvp hwv) =>
                        have hf_xy : forall t : A.Q, LMem t [x, y] -> A.step t c = A.step x c := by
                          intro t ht; rcases List.mem_cons.mp ht with rfl | ht'; rfl
                          rcases List.mem_singleton.mp ht' with rfl; exact hfx.symm
                        have hf_zw : forall t : A.Q, LMem t [z, w] -> A.step t c = A.step z c := by
                          intro t ht; rcases List.mem_cons.mp ht with rfl | ht'; rfl
                          rcases List.mem_singleton.mp ht' with rfl; exact hfz.symm
                        have hyu_ne : Not (u = yp) := Ne.symm hyu
                        have hwv_ne : Not (v = vp) := Ne.symm hwv
                        have huvp : Not (u = vp) := by
                          intro heq; subst heq
                          rcases List.mem_cons.mp huxy with rfl | hu'
                          . rcases List.mem_cons.mp hvp with hxz' | hxw'
                            . exact hxz hxz'
                            . exact hxw (List.mem_singleton.mp hxw')
                          . rcases List.mem_singleton.mp hu' with rfl
                            rcases List.mem_cons.mp hvp with hyz' | hyw'
                            . exact hyz hyz'
                            . exact hyw (List.mem_singleton.mp hyw')
                        have hypv : Not (yp = v) := by
                          intro heq; subst heq
                          rcases List.mem_cons.mp hyp with hxz' | hyz'
                          . rcases List.mem_cons.mp hvzw with hxz2 | hxw2
                            . exact hxz (hxz2.symm.trans hxz').symm
                            . exact hxw ((List.mem_singleton.mp hxw2).symm.trans hxz').symm
                          . rcases List.mem_singleton.mp hyz' with rfl
                            rcases List.mem_cons.mp hvzw with hyz2 | hyw2
                            . exact hyz hyz2
                            . exact hyw (List.mem_singleton.mp hyw2)
                        have hypvp : Not (yp = vp) := by
                          intro heq; subst heq
                          rcases List.mem_cons.mp hyp with hxz' | hyz'
                          . rcases List.mem_cons.mp hvp with hxz2 | hxw2
                            . exact hxz (hxz2.symm.trans hxz').symm
                            . exact hxw ((List.mem_singleton.mp hxw2).symm.trans hxz').symm
                          . rcases List.mem_singleton.mp hyz' with rfl
                            rcases List.mem_cons.mp hvp with hyz2 | hyw2
                            . exact hyz hyz2
                            . exact hyw (List.mem_singleton.mp hyw2)
                        refine LetterClass.type2 u yp v vp (And.intro hyu_ne (And.intro huv_ne
                          (And.intro huvp (And.intro hypv (And.intro hypvp (And.intro hwv_ne
                          (And.intro ((hf_xy u huxy).trans (hf_xy yp hyp).symm)
                          (And.intro ((hf_zw v hvzw).trans (hf_zw vp hvp).symm)
                          (And.intro (fun heq => hne_im (((hf_xy u huxy).symm.trans heq).trans (hf_zw v hvzw)))
                          (And.intro (fun q => And.intro (hu_miss q) (hv_miss q)) (fun q1 q2 heq => ?_)))))))))))
                        have hxy_sub : forall t : A.Q, LMem t [x, y] -> LMem t [u, yp] := by
                          intro t ht
                          rcases List.mem_cons.mp ht with rfl | ht'
                          . rcases List.mem_cons.mp huxy with rfl | hu'; exact List.mem_cons_self
                            rcases List.mem_singleton.mp hu' with rfl
                            rcases List.mem_cons.mp hyp with rfl | hp'; exact List.mem_cons_of_mem _ List.mem_cons_self
                            rcases List.mem_singleton.mp hp' with rfl; exact False.elim (hyu rfl)
                          . rcases List.mem_singleton.mp ht' with rfl
                            rcases List.mem_cons.mp huxy with rfl | hu'
                            . rcases List.mem_cons.mp hyp with rfl | hp'; exact False.elim (hyu rfl)
                              rcases List.mem_singleton.mp hp' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self
                            . rcases List.mem_singleton.mp hu' with rfl; exact List.mem_cons_self
                        have hzw_sub : forall t : A.Q, LMem t [z, w] -> LMem t [v, vp] := by
                          intro t ht
                          rcases List.mem_cons.mp ht with rfl | ht'
                          . rcases List.mem_cons.mp hvzw with rfl | hv'; exact List.mem_cons_self
                            rcases List.mem_singleton.mp hv' with rfl
                            rcases List.mem_cons.mp hvp with rfl | hp'; exact List.mem_cons_of_mem _ List.mem_cons_self
                            rcases List.mem_singleton.mp hp' with rfl; exact False.elim (hwv rfl)
                          . rcases List.mem_singleton.mp ht' with rfl
                            rcases List.mem_cons.mp hvzw with rfl | hv'
                            . rcases List.mem_cons.mp hvp with rfl | hp'; exact False.elim (hwv rfl)
                              rcases List.mem_singleton.mp hp' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self
                            . rcases List.mem_singleton.mp hv' with rfl; exact List.mem_cons_self
                        rcases hinj_f q1 q2 heq with rfl | hp | hp
                        . exact Or.inl rfl
                        . exact Or.inr (Or.inl (And.intro (hxy_sub q1 hp.1) (hxy_sub q2 hp.2)))
                        . exact Or.inr (Or.inr (And.intro (hzw_sub q1 hp.1) (hzw_sub q2 hp.2)))
                    . -- `v notin {x, y}` and `v notin {z, w}`!
                      exfalso
                      refine hcc_miss v (List.mem_cons_of_mem _ List.mem_cons_self) (fun q hq => ?_)
                      rcases hinj_f q v hq with rfl | hp | hp
                      . exact List.mem_cons_of_mem _ List.mem_cons_self
                      . exact False.elim (hvxy hp.2)
                      . exact False.elim (hvzw hp.2)
                . by_cases huzw : LMem u [z, w]
                  . by_cases hvxy : LMem v [x, y]
                    . -- `u in {z, w}`, `v in {x, y}` -> `IsType2` (swapping roles of `u, v`)!
                      have hex_yp : Exists fun yp : A.Q => LMem yp [x, y] /\ Not (yp = v) := by
                        rcases List.mem_cons.mp hvxy with rfl | hv'
                        . exact Exists.intro y (And.intro (by simp) (Ne.symm hxy))
                        . rcases List.mem_singleton.mp hv' with rfl; exact Exists.intro x (And.intro (by simp) hxy)
                      have hex_wp : Exists fun wp : A.Q => LMem wp [z, w] /\ Not (wp = u) := by
                        rcases List.mem_cons.mp huzw with rfl | hu'
                        . exact Exists.intro w (And.intro (by simp) (Ne.symm hzw))
                        . rcases List.mem_singleton.mp hu' with rfl; exact Exists.intro z (And.intro (by simp) hzw)
                      match hex_yp, hex_wp with
                      | Exists.intro yp (And.intro hyp hyv), Exists.intro wp (And.intro hwp hwu) =>
                        have hf_xy : forall t : A.Q, LMem t [x, y] -> A.step t c = A.step x c := by
                          intro t ht; rcases List.mem_cons.mp ht with rfl | ht'; rfl
                          rcases List.mem_singleton.mp ht' with rfl; exact hfx.symm
                        have hf_zw : forall t : A.Q, LMem t [z, w] -> A.step t c = A.step z c := by
                          intro t ht; rcases List.mem_cons.mp ht with rfl | ht'; rfl
                          rcases List.mem_singleton.mp ht' with rfl; exact hfz.symm
                        have huwp : Not (u = wp) := Ne.symm hwu
                        have hvyp : Not (v = yp) := Ne.symm hyv
                        have huyp : Not (u = yp) := by
                          intro heq; subst heq
                          rcases List.mem_cons.mp huzw with rfl | hu'
                          . rcases List.mem_cons.mp hyp with hzx | hzy
                            . exact hxz hzx.symm
                            . exact hyz (List.mem_singleton.mp hzy).symm
                          . rcases List.mem_singleton.mp hu' with rfl
                            rcases List.mem_cons.mp hyp with hwx | hwy
                            . exact hxw hwx.symm
                            . exact hyw (List.mem_singleton.mp hwy).symm
                        have hwpv : Not (wp = v) := by
                          intro heq; subst heq
                          rcases List.mem_cons.mp hwp with hwpz | hwpw
                          . rcases List.mem_cons.mp hvxy with hvx | hvy
                            . exact hxz (hvx.symm.trans hwpz)
                            . exact hyz ((List.mem_singleton.mp hvy).symm.trans hwpz)
                          . rcases List.mem_singleton.mp hwpw with rfl
                            rcases List.mem_cons.mp hvxy with hvx | hvy
                            . exact hxw hvx.symm
                            . exact hyw (List.mem_singleton.mp hvy).symm
                        have hwpyp : Not (wp = yp) := by
                          intro heq; subst heq
                          rcases List.mem_cons.mp hwp with hwpz | hwpw
                          . rcases List.mem_cons.mp hyp with hypx | hypy
                            . exact hxz (hypx.symm.trans hwpz)
                            . exact hyz ((List.mem_singleton.mp hypy).symm.trans hwpz)
                          . rcases List.mem_singleton.mp hwpw with rfl
                            rcases List.mem_cons.mp hyp with hypx | hypy
                            . exact hxw hypx.symm
                            . exact hyw (List.mem_singleton.mp hypy).symm
                        refine LetterClass.type2 u wp v yp (And.intro huwp (And.intro huv_ne
                          (And.intro huyp (And.intro hwpv (And.intro hwpyp (And.intro hvyp
                          (And.intro ((hf_zw u huzw).trans (hf_zw wp hwp).symm)
                          (And.intro ((hf_xy v hvxy).trans (hf_xy yp hyp).symm)
                          (And.intro (fun heq => hne_im (((hf_xy v hvxy).symm.trans heq.symm).trans (hf_zw u huzw)))
                          (And.intro (fun q => And.intro (hu_miss q) (hv_miss q)) (fun q1 q2 heq => ?_)))))))))))
                        have hzw_sub : forall t : A.Q, LMem t [z, w] -> LMem t [u, wp] := by
                          intro t ht
                          rcases List.mem_cons.mp ht with rfl | ht'
                          . rcases List.mem_cons.mp huzw with rfl | hu'; exact List.mem_cons_self
                            rcases List.mem_singleton.mp hu' with rfl
                            rcases List.mem_cons.mp hwp with rfl | hp'; exact List.mem_cons_of_mem _ List.mem_cons_self
                            rcases List.mem_singleton.mp hp' with rfl; exact False.elim (hwu rfl)
                          . rcases List.mem_singleton.mp ht' with rfl
                            rcases List.mem_cons.mp huzw with rfl | hu'
                            . rcases List.mem_cons.mp hwp with rfl | hp'; exact False.elim (hwu rfl)
                              rcases List.mem_singleton.mp hp' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self
                            . rcases List.mem_singleton.mp hu' with rfl; exact List.mem_cons_self
                        have hxy_sub : forall t : A.Q, LMem t [x, y] -> LMem t [v, yp] := by
                          intro t ht
                          rcases List.mem_cons.mp ht with rfl | ht'
                          . rcases List.mem_cons.mp hvxy with rfl | hv'; exact List.mem_cons_self
                            rcases List.mem_singleton.mp hv' with rfl
                            rcases List.mem_cons.mp hyp with rfl | hp'; exact List.mem_cons_of_mem _ List.mem_cons_self
                            rcases List.mem_singleton.mp hp' with rfl; exact False.elim (hyv rfl)
                          . rcases List.mem_singleton.mp ht' with rfl
                            rcases List.mem_cons.mp hvxy with rfl | hv'
                            . rcases List.mem_cons.mp hyp with rfl | hp'; exact False.elim (hyv rfl)
                              rcases List.mem_singleton.mp hp' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self
                            . rcases List.mem_singleton.mp hv' with rfl; exact List.mem_cons_self
                        rcases hinj_f q1 q2 heq with rfl | hp | hp
                        . exact Or.inl rfl
                        . exact Or.inr (Or.inr (And.intro (hxy_sub q1 hp.1) (hxy_sub q2 hp.2)))
                        . exact Or.inr (Or.inl (And.intro (hzw_sub q1 hp.1) (hzw_sub q2 hp.2)))
                    . by_cases hvzw : LMem v [z, w]
                      . -- Both `u, v in {z, w}`!
                        exfalso
                        refine hcc_miss z (by
                          rcases List.mem_cons.mp huzw with rfl | hu'; exact List.mem_cons_self
                          rcases List.mem_singleton.mp hu' with rfl
                          rcases List.mem_cons.mp hvzw with rfl | hv'; exact List.mem_cons_of_mem _ List.mem_cons_self
                          rcases List.mem_singleton.mp hv' with rfl; exact False.elim (huv_ne rfl)) (fun q hq => ?_)
                        rcases hinj_f q z hq with rfl | hp | hp
                        . rcases List.mem_cons.mp huzw with rfl | hu'; exact List.mem_cons_self
                          rcases List.mem_singleton.mp hu' with rfl
                          rcases List.mem_cons.mp hvzw with rfl | hv'; exact List.mem_cons_of_mem _ List.mem_cons_self
                          rcases List.mem_singleton.mp hv' with rfl; exact False.elim (huv_ne rfl)
                        . rcases List.mem_cons.mp hp.2 with hzx' | hzy'
                          . exact False.elim (hxz hzx'.symm)
                          . exact False.elim (hyz (List.mem_singleton.mp hzy').symm)
                        . rcases List.mem_cons.mp hp.1 with rfl | hq1'
                          . rcases List.mem_cons.mp huzw with rfl | hu'; exact List.mem_cons_self
                            rcases List.mem_singleton.mp hu' with rfl
                            rcases List.mem_cons.mp hvzw with rfl | hv'; exact List.mem_cons_of_mem _ List.mem_cons_self
                            rcases List.mem_singleton.mp hv' with rfl; exact False.elim (huv_ne rfl)
                          . rcases List.mem_singleton.mp hq1' with rfl
                            rcases List.mem_cons.mp huzw with rfl | hu'
                            . rcases List.mem_cons.mp hvzw with rfl | hv'; exact False.elim (huv_ne rfl)
                              rcases List.mem_singleton.mp hv' with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self
                            . rcases List.mem_singleton.mp hu' with rfl; exact List.mem_cons_self
                      . -- `v notin {x, y}` and `v notin {z, w}`!
                        exfalso
                        refine hcc_miss v (List.mem_cons_of_mem _ List.mem_cons_self) (fun q hq => ?_)
                        rcases hinj_f q v hq with rfl | hp | hp
                        . exact List.mem_cons_of_mem _ List.mem_cons_self
                        . exact False.elim (hvxy hp.2)
                        . exact False.elim (hvzw hp.2)
                  . -- `u notin {x, y}` and `u notin {z, w}`!
                    exfalso
                    refine hcc_miss u List.mem_cons_self (fun q hq => ?_)
                    rcases hinj_f q u hq with rfl | hp | hp
                    . exact List.mem_cons_self
                    . exact False.elim (huxy hp.2)
                    . exact False.elim (huzw hp.2)

/-- Not both letters of a `3`-compressible automaton can be permutations. -/
theorem not_both_perm_of_3compressible (A : BinSemiAut) (hc : IsKCompressible A 3)
    (ha : IsPerm (fun q => A.step q symA)) (hb : IsPerm (fun q => A.step q symB)) : False := by
  have hall : forall w : BinWord, forall q : A.Q, mRun A MEmpty w q <-> MEmpty q := by
    intro w
    induction w with
    | nil => intro q; rfl
    | cons c ws ih =>
        intro q
        have hst : forall y : A.Q, mStep A MEmpty c y <-> MEmpty y := by
          cases c with
          | false => exact mStep_perm_empty ha
          | true => exact mStep_perm_empty hb
        have hcon := mRun_congr A hst ws q
        rw [mRun]
        exact hcon.trans (ih q)
  match hc with
  | Exists.intro w (And.intro _ hdf) =>
    have hq0 : Exists fun q0 : A.Q => True := by
      have hsc := stateCount_ge_4_of_3compressible A hc
      cases huniv : (FinAlpha.univ : List A.Q) with
      | nil => simp [BinSemiAut.stateCount, huniv] at hsc
      | cons q0 _ => exact Exists.intro q0 trivial
    match hq0 with
    | Exists.intro q0 _ =>
      have hle2 : HasCardLe2 A (mRun A MEmpty w) :=
        Exists.intro q0 (Exists.intro q0 (fun y hy => False.elim ((hall w y).mp hy)))
      have h2 := deficiency_le_2_of_hasCardLe2 A w hle2
      omega

end PNP.CherubiniFL17
