/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20DTreeReductionCore

/-!
# Full SSRT Synthesis and Reverse Direction of Theorem 9 (Praveen 2020)

Formalizes reduced dependency trees, the full deterministic copyless SSRT construction
(`Construction 31`), its inductive invariant (`Lemma 32`), and the reverse direction of
`Theorem 9` from Section 4.3 and Appendix C.3 of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Reduced Dependency Trees and Canonical Parent/Middle Lemmas:**
   - `ReducedDTree` with `DecidableEq` and `FiniteAlpha` instances.
   - `isEmptyDTreeB`, `isEmptyDTreeB_iff`, `emptyReducedDTree`, `mem_concreteOriginBlocks_fOutMid_data`,
     `concreteOriginBlocks_shift_perm_mid`, `concreteOriginBlocks_fOutR_nil`,
     `canonical_parCls_fOutR_eq`, and `tripleToOutAtom`.
2. **Full SSRT Construction (`Construction 31`, `Lemma 32`, `Theorem 9` Reverse):**
   - `ssrtConstruct` lifting `ssrtIfl` with reduced dependency trees and simultaneous copyless
     variable updates.
   - `lemma32_ssrtConstruct` and `theorem9_reverse`.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Reduced Dependency Trees, `Construction 31`, `Lemma 32`, and `Theorem 9` (Reverse) -/

section SSRTConstructionFull

-- `DecidableEq` instance for `DTree K B`.
instance instDecidableEqDTree {K B : Nat} : DecidableEq (DTree K B) := fun T1 T2 =>
  if ha : T1.active = T2.active then
    if hp : T1.parent = T2.parent then
      if hl : T1.leafCls = T2.leafCls then
        if hb : T1.bl = T2.bl then
          isTrue (by cases T1; cases T2; simp only at ha hp hl hb; subst ha hp hl hb; rfl)
        else isFalse (fun h => hb (by cases h; rfl))
      else isFalse (fun h => hl (by cases h; rfl))
    else isFalse (fun h => hp (by cases h; rfl))
  else isFalse (fun h => ha (by cases h; rfl))

/-- Reduced dependency trees (`IsReducedDTree`) used as state components in `Construction 31`. -/
abbrev ReducedDTree (K B : Nat) : Type :=
  { T : DTree K B // IsReducedDTree T }

-- Raw bounded-list encoding used to derive `FiniteAlpha (ReducedDTree K B)`.
private abbrev RawBoundedDTree (K B : Nat) : Type :=
  Prod (Fin (3 * K + 1) -> Bool)
    (Prod (Fin (3 * K + 1) -> Option (Fin (3 * K + 1)))
      (Prod (Fin (3 * K + 1) -> Option (Fin K))
        (Fin (3 * K + 1) -> Fin B -> { l : List (DAtom K B) // l.length <= 2 * B + 1 })))

-- Decode a `RawBoundedDTree` into a `DTree`.
private def rawToDTree {K B : Nat} (r : RawBoundedDTree K B) : DTree K B where
  active := r.1
  parent := r.2.1
  leafCls := r.2.2.1
  bl := fun u i => (r.2.2.2 u i).val

-- `FiniteAlpha` instance for `ReducedDTree K B`.
noncomputable instance instFiniteAlphaReducedDTree (K B : Nat) : FiniteAlpha (ReducedDTree K B) :=
  let pred : RawBoundedDTree K B -> Bool :=
    fun r => @decide (IsReducedDTree (rawToDTree r)) (Classical.propDecidable _)
  letI : FiniteAlpha { r : RawBoundedDTree K B // pred r = true } := finiteAlphaSubtype pred
  finiteAlphaOfBij
    (fun s : { r : RawBoundedDTree K B // pred r = true } =>
      Subtype.mk (rawToDTree s.val) (@of_decide_eq_true _ (Classical.propDecidable _) s.property))
    (fun t : ReducedDTree K B =>
      Subtype.mk (t.val.active, (t.val.parent, (t.val.leafCls,
        fun u i => Subtype.mk (t.val.bl u i) (t.property.2.2.2.2 u i))))
        (@decide_eq_true _ (Classical.propDecidable _) t.property))
    (fun s => by
      cases s with | mk r hr =>
      cases r with | mk a rest1 =>
      cases rest1 with | mk p rest2 =>
      cases rest2 with | mk l b =>
      apply Subtype.ext; rfl)
    (fun t => by
      cases t with | mk T hT =>
      cases T; apply Subtype.ext; rfl)

/-- Computable Boolean test for `isEmptyDTree`. -/
def isEmptyDTreeB {K B : Nat} (T : DTree K B) : Bool :=
  T.active (rootNode K) &&
  (List.finRange (3 * K + 1)).all (fun u =>
    ((u == rootNode K) || !T.active u) &&
    (T.parent u).isNone && (T.leafCls u).isNone &&
    (List.finRange B).all (fun i => (T.bl u i).isEmpty))

/-- Reflection lemma: `isEmptyDTreeB T = true` iff `isEmptyDTree T`. -/
theorem isEmptyDTreeB_iff {K B : Nat} (T : DTree K B) :
    isEmptyDTreeB T = true <-> isEmptyDTree T := by
  simp only [isEmptyDTreeB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Option.isNone_iff_eq_none, List.isEmpty_iff]
  constructor
  . intro h
    refine And.intro h.1 (And.intro (fun u hne => ?_) (fun u => ?_))
    . have hu := h.2 u (List.mem_finRange u)
      rcases hu.1.1.1 with heq | hf
      . exact absurd heq hne
      . exact hf
    . have hu := h.2 u (List.mem_finRange u)
      exact And.intro hu.1.1.2 (And.intro hu.1.2 (fun i => hu.2 i (List.mem_finRange i)))
  . intro h
    refine And.intro h.1 (fun u _ => ?_)
    have hu := h.2.2 u
    refine And.intro (And.intro (And.intro ?_ hu.1) hu.2.1) (fun i _ => hu.2.2 i)
    by_cases hr : u = rootNode K
    . exact Or.inl hr
    . exact Or.inr (h.2.1 u hr)

/-- `emptyDTree K B` satisfies `isEmptyDTree`. -/
theorem isEmptyDTree_emptyDTree (K B : Nat) : isEmptyDTree (emptyDTree K B) := by
  refine And.intro (beq_iff_eq.mpr rfl)
    (And.intro (fun u hne => ?_) (fun _ => And.intro rfl (And.intro rfl (fun _ => rfl))))
  exact beq_eq_false_iff_ne.mpr hne

-- Helper: `foldl` summing a boolean indicator equals the filtered list length.
private theorem foldl_add_ind_eq_filter_len {alpha : Type} (p : alpha -> Bool) :
    forall (xs : List alpha) (init : Nat),
      xs.foldl (fun acc a => acc + if p a then 1 else 0) init = init + (xs.filter p).length
  | [], init => (Nat.add_zero init).symm
  | a :: xs, init => by
      simp only [List.foldl_cons, List.filter_cons]
      rw [foldl_add_ind_eq_filter_len p xs]
      cases p a with
      | false => simp [Nat.add_zero]
      | true => simp [List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- The empty dependency tree `T_bot` packaged as a `ReducedDTree K B` whenever `0 < K`. -/
def emptyReducedDTree {K : Nat} (hK : 0 < K) (B : Nat) : ReducedDTree K B :=
  Subtype.mk (emptyDTree K B) (by
    have hemp := isEmptyDTree_emptyDTree K B
    have hwf : DTreeWF (emptyDTree K B) := by
      refine And.intro hemp.1 (And.intro rfl (And.intro rfl (And.intro (fun _ => rfl)
        (And.intro (fun _ _ => And.intro rfl (And.intro rfl (fun _ => rfl)))
          (And.intro (fun u hu hne => by have h0 := hemp.2.1 u hne; rw [hu] at h0; cases h0)
            (And.intro (fun u hu => by
              have hur : u = rootNode K := beq_iff_eq.mp hu
              subst u; exact reachesRoot_mono _ (Nat.zero_le _) (beq_iff_eq.mpr rfl))
              (And.intro (Or.inl hemp) (And.intro ?_ ?_))))))))
      . intro x
        unfold countDVarTree
        have hrew : (fun acc (u : Fin (3 * K + 1)) =>
            acc + if (emptyDTree K B).active u then countDVarNode x ((emptyDTree K B).bl u) else 0) =
            (fun acc (_ : Fin (3 * K + 1)) => acc + 0) := by
          funext acc u
          have hz : countDVarNode x ((emptyDTree K B).bl u) = 0 := by
            unfold countDVarNode
            change (List.finRange B).foldl (fun a (_ : Fin B) => a + 0) 0 = 0
            exact foldl_add_zero (List.finRange B)
          rw [hz]; cases (emptyDTree K B).active u <;> rfl
        rw [hrew, foldl_add_zero]; exact Nat.zero_le 1
      . intro u _ j
        unfold countDPrefNode
        have h0 : (List.finRange B).foldl (fun acc (_ : Fin B) => acc + 0) 0 = 0 :=
          foldl_add_zero (List.finRange B)
        change (List.finRange B).foldl (fun acc (_ : Fin B) => acc + 0) 0 <= 1
        rw [h0]; exact Nat.zero_le 1
    have hact_le : (dtreeActiveNodes (emptyDTree K B)).length <= 2 * K := by
      unfold dtreeActiveNodes
      have hfl_ind := foldl_add_ind_eq_filter_len (fun u => (emptyDTree K B).active u)
        (List.finRange (3 * K + 1)) 0
      rw [Nat.zero_add] at hfl_ind
      rw [<- hfl_ind]
      have hrew : (fun acc (w : Fin (3 * K + 1)) => acc + if (emptyDTree K B).active w then 1 else 0) =
          (fun acc w => acc + if w = rootNode K then 1 else 0) := by
        funext acc w
        by_cases hwr : w = rootNode K
        . subst w; simp [emptyDTree]
        . simp [emptyDTree, beq_eq_false_iff_ne.mpr hwr, hwr]
      rw [hrew, foldl_add_ite_eq (rootNode K) 1 (List.finRange (3 * K + 1)) (List.nodup_finRange _)]
      simp only [LMem, List.mem_finRange, ite_true]
      rw [Nat.two_mul]
      exact Nat.le_trans hK (Nat.le_add_right K K)
    refine And.intro hwf (And.intro hact_le (And.intro ?_ (And.intro ?_ ?_)))
    . intro u hu
      have hur : u = rootNode K := beq_iff_eq.mp hu
      subst u; exact reachesRoot_mono _ (Nat.zero_le K) (beq_iff_eq.mpr rfl)
    . intro _ _ _ ha; cases ha
    . intro _ _; exact Nat.zero_le _)

-- Helper: `C.repOf (C.reps[c]) = c` for any `ClassSystem` of an equivalence relation.
private theorem classSystem_repOf_reps {alpha : Type} {Rel : alpha -> alpha -> Prop}
    (heqv : Equivalence Rel) (C : ClassSystem Rel) (c : Fin C.reps.length) :
    C.repOf C.reps[c] = c :=
  C.pairwise_ne (C.repOf C.reps[c]) c (heqv.symm (C.repOf_spec C.reps[c]))

-- Helper: one-step unfolding equation for `maximalRuns` on `x :: y :: ys`.
private theorem maximalRuns_step {alpha : Type} (p : alpha -> Bool)
    (x y : alpha) (ys : List alpha) :
    maximalRuns p (x :: y :: ys) =
      if p x then
        if p y then
          match maximalRuns p (y :: ys) with
          | [] => [[x]]
          | r :: rs => (x :: r) :: rs
        else [x] :: maximalRuns p (y :: ys)
      else maximalRuns p (y :: ys) := rfl

-- Helper: `mem_of_mem_maximalRuns`: every element in a block of `maximalRuns p xs` is in `xs`.
private theorem mem_of_mem_maximalRuns {alpha : Type} (p : alpha -> Bool) :
    forall (xs : List alpha) (blk : List alpha), LMem blk (maximalRuns p xs) ->
      forall a, LMem a blk -> LMem a xs
  | [], _, h, _, _ => by cases h
  | [x], blk, h, a, ha => by
      simp only [maximalRuns] at h
      by_cases hpx : p x = true
      . simp only [hpx, ite_true, LMem, List.mem_singleton] at h
        rw [h] at ha; exact ha
      . simp only [eq_false hpx, ite_false] at h; cases h
  | x :: y :: ys, blk, h, a, ha => by
      rw [maximalRuns_step] at h
      by_cases hpx : p x = true
      . simp only [hpx, ite_true] at h
        by_cases hpy : p y = true
        . simp only [hpy, ite_true] at h
          cases hmr : maximalRuns p (y :: ys) with
          | nil =>
              rw [hmr] at h
              simp only [LMem, List.mem_singleton] at h
              rw [h] at ha
              rcases List.mem_singleton.mp ha with rfl
              exact List.mem_cons_self ..
          | cons r rs =>
              rw [hmr] at h
              rcases List.mem_cons.mp h with rfl | htail
              . rcases List.mem_cons.mp ha with rfl | hat
                . exact List.mem_cons_self ..
                . exact List.mem_cons_of_mem x (mem_of_mem_maximalRuns p (y :: ys) r
                    (by rw [hmr]; exact List.mem_cons_self ..) a hat)
              . exact List.mem_cons_of_mem x (mem_of_mem_maximalRuns p (y :: ys) blk
                  (by rw [hmr]; exact List.mem_cons_of_mem r htail) a ha)
        . simp only [eq_false hpy, ite_false] at h
          rcases List.mem_cons.mp h with rfl | htail
          . rcases List.mem_singleton.mp ha with rfl
            exact List.mem_cons_self ..
          . exact List.mem_cons_of_mem x (mem_of_mem_maximalRuns p (y :: ys) blk htail a ha)
      . simp only [eq_false hpx, ite_false] at h
        exact List.mem_cons_of_mem x (mem_of_mem_maximalRuns p (y :: ys) blk h a ha)

-- Helper: every triple in a block of `concreteOriginBlocks (fOutMid f u [(sigma, d)] w)` has
-- data value either `d` or in `ifl f u`.
private theorem mem_concreteOriginBlocks_fOutMid_data {Sigma Gamma D : Type} [DecidableEq D]
    [Infinite D] {f : Transduction Sigma Gamma D} (hinv : PermInvariant f)
    (hn : WithoutDataPeeking f) {u w : Dataword Sigma D} {sigma : Sigma} {d : D}
    {blk : OriginWord Gamma D}
    (hblk : LMem blk (concreteOriginBlocks (fOutMid f u [(sigma, d)] w)))
    {t : OriginTriple Gamma D} (ht : LMem t blk) :
    t.2.1 = d \/ LMem t.2.1 (ifl f u) := by
  unfold concreteOriginBlocks at hblk
  cases List.mem_map.mp hblk with | intro fblk hfblk =>
  rw [<- hfblk.2] at ht
  cases List.mem_filterMap.mp ht with | intro a ha =>
  cases a with
  | abstract _ => cases ha.2
  | concrete g e o =>
      have hteq : (g, e, o.toNat) = t := Option.some.inj ha.2
      have hmem_f : LMem (.concrete g e o) (fOutMid f u [(sigma, d)] w) :=
        mem_of_mem_maximalRuns _ _ fblk hfblk.1 (.concrete g e o) ha.1
      rw [<- hteq]; dsimp only
      rcases lemma46_mid_dataVals hn hmem_f with rfl | hmem_m
      . exact Or.inl rfl
      . exact Or.inr (mem_ifl_of_influencing hinv hn (Or.inl hmem_m))

-- Helper: `factoredToOriginWord` on shifted `fOutMid f u_c [(sigma, d_c)] w_c` replaces every
-- origin by `u.length + 1`.
private theorem concreteOriginBlocks_shift_perm_mid {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (hn : WithoutDataPeeking f)
    (pi : DataPerm D) (u u_c : Dataword Sigma D) (sigma : Sigma) (d_c : D)
    (w_c : Dataword Sigma D) (u_rep_len : Nat) (hlen_eq : u_c.length = u_rep_len)
    (k : Nat) :
    (concreteOriginBlocks (permFactored pi.symm (shiftFactored ((u.length : Int) - (u_rep_len : Int))
        (fOutMid f u_c [(sigma, d_c)] w_c)))).getD k [] =
      ((concreteOriginBlocks (fOutMid f u_c [(sigma, d_c)] w_c)).getD k []).map
        (fun t => (t.1, pi.invFun t.2.1, u.length + 1)) := by
  let z : Int := (u.length : Int) - (u_rep_len : Int)
  rw [concreteOriginBlocks_permFactored]
  have hsh : concreteOriginBlocks (shiftFactored z (fOutMid f u_c [(sigma, d_c)] w_c)) =
      (concreteOriginBlocks (fOutMid f u_c [(sigma, d_c)] w_c)).map
        (List.map (fun t => (t.1, t.2.1, u.length + 1))) := by
    unfold concreteOriginBlocks
    rw [concreteFactoredBlocks_shiftFactored, List.map_map, List.map_map]
    refine List.map_congr_left (fun fblk hfblk => ?_)
    have hall : forall a, LMem a fblk ->
        match a with | .concrete _ _ o => o = Int.ofNat (u_rep_len + 1) | .abstract _ => True := by
      intro a ha
      cases a with
      | abstract _ => exact trivial
      | concrete g e o =>
          have hmf : LMem (.concrete g e o) (fOutMid f u_c [(sigma, d_c)] w_c) :=
            mem_of_mem_maximalRuns _ _ fblk hfblk (.concrete g e o) ha
          cases (dataVal_mem_of_mem_fOutMid hn hmf).2 with | intro o' ho' =>
          have h1 : u_c.length + 1 <= o' := Nat.succ_le_of_lt ho'.2.1
          have h2 : o' <= u_c.length + 1 := ho'.2.2
          have hoeq : o' = u_c.length + 1 := Nat.le_antisymm h2 h1
          rw [ho'.1, hoeq, hlen_eq]
    clear hfblk
    induction fblk with
    | nil => rfl
    | cons a rest ih =>
        have ha := hall a (List.mem_cons_self ..)
        have iht := ih (fun a' ha' => hall a' (List.mem_cons_of_mem _ ha'))
        cases a with
        | abstract b =>
            simp only [Function.comp_def, shiftFactored, shiftAtom, List.map_cons,
              factoredToOriginWord, List.filterMap_cons] at iht |-
            exact iht
        | concrete g e o =>
            dsimp only at ha
            simp only [Function.comp_def, shiftFactored, shiftAtom, List.map_cons,
              factoredToOriginWord, List.filterMap_cons] at iht |-
            have ho_add : (o + z).toNat = u.length + 1 := by
              rw [ha]
              have h1 : Int.ofNat (u_rep_len + 1) + ((u.length : Int) - (u_rep_len : Int)) =
                  Int.ofNat (u.length + 1) := by
                change ((u_rep_len : Int) + (1 : Int)) + ((u.length : Int) - (u_rep_len : Int)) =
                  (u.length : Int) + (1 : Int)
                rw [Int.add_right_comm (u_rep_len : Int) 1 _, Int.sub_eq_add_neg,
                  Int.add_left_comm (u_rep_len : Int) (u.length : Int) _,
                  Int.add_right_neg, Int.add_zero]
              rw [h1]; rfl
            rw [ho_add]
            exact congrArg (List.cons (g, e, u.length + 1)) iht
  rw [hsh, List.map_map]
  have hgetD_map : forall (alpha beta : Type) (fn : alpha -> beta) (xs : List alpha) (defA : alpha) (defB : beta),
      fn defA = defB -> (xs.map fn).getD k defB = fn (xs.getD k defA) := by
    intro alpha beta fn xs defA defB hdef
    by_cases hk : k < xs.length
    . have h1 : (xs.map fn)[k]? = some (fn (xs[k]'hk)) := by
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hk), List.getElem_map]
      have h2 : xs[k]? = some (xs[k]'hk) := List.getElem?_eq_getElem hk
      simp only [List.getD, h1, h2, Option.getD_some]
    . have h1 : (xs.map fn)[k]? = none :=
        List.getElem?_eq_none (by rw [List.length_map]; exact Nat.not_lt.mp hk)
      have h2 : xs[k]? = none := List.getElem?_eq_none (Nat.not_lt.mp hk)
      simp only [List.getD, h1, h2, Option.getD_none, hdef]
  rw [hgetD_map _ _ _ _ [] [] (by simp [permOriginWord])]
  simp only [Function.comp_def, permOriginWord, List.map_map]
  rfl

-- Helper: `fOutR f u []` concrete origin blocks flatten directly to `f.run u`.
private theorem concreteOriginBlocks_fOutR_nil {Sigma Gamma D : Type}
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) (B : Nat) (hB : 0 < B) :
    ((List.finRange B).map (fun i => (concreteOriginBlocks (fOutR f u [])).getD i.val [])).flatten =
      f.run u := by
  have hrun : fOutR f u [] = (f.run u).map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) := by
    unfold fOutR factorOut2 factorOut3
    rw [List.append_nil]
    have hmap : (f.run u).map (maskAtom3 false false true u.length 0) =
        (f.run u).map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) := by
      refine List.map_congr_left (fun t ht => ?_)
      have hv := (f.origins_valid u t.1 t.2.1 t.2.2 ht).2
      simp only [maskAtom3, hv, ite_true, Bool.false_eq_true, ite_false]
    rw [hmap]
    have hcoll : forall ts : OriginWord Gamma D,
        collapseAbstract (ts.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))) =
          ts.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih => simp only [List.map_cons, collapseAbstract, consCollapse, ih]
    exact hcoll (f.run u)
  have hblks : concreteOriginBlocks (fOutR f u []) = if f.run u = [] then [] else [f.run u] := by
    rw [hrun]
    have haux : forall ts : OriginWord Gamma D,
        concreteOriginBlocks (ts.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))) =
          if ts = [] then [] else [ts] := by
      intro ts
      cases ts with
      | nil => rfl
      | cons t ts =>
          simp only [List.cons_ne_nil, ite_false]
          have hmr : forall (a : OriginTriple Gamma D) (as : OriginWord Gamma D),
              concreteFactoredBlocks ((a :: as).map (fun t =>
                FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))) =
              [(a :: as).map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))] := by
            intro a as
            have hall_true : forall (x : OriginTriple Gamma D) (xs : OriginWord Gamma D),
                maximalRuns (fun _ => true) (x :: xs) = [x :: xs] := by
              intro x xs
              induction xs generalizing x with
              | nil => rfl
              | cons y ys ih =>
                  rw [maximalRuns_step, ih y]; rfl
            unfold concreteFactoredBlocks
            rw [maximalRuns_map (fun _ : OriginTriple Gamma D => true) _
              (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) (fun _ => rfl),
              hall_true a as]
            rfl
          unfold concreteOriginBlocks
          rw [hmr t ts, List.map_cons, List.map_nil]
          congr 1
          have hfto : forall ws : OriginWord Gamma D,
              factoredToOriginWord (ws.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))) = ws := by
            intro ws
            induction ws with
            | nil => rfl
            | cons w ws ihw =>
                simp only [List.map_cons, factoredToOriginWord, List.filterMap_cons]
                change (w.1, w.2.1, w.2.2) :: _ = w :: ws
                exact congrArg (List.cons w) ihw
          exact hfto (t :: ts)
    exact haux (f.run u)
  have hfinB : List.finRange B = Fin.mk 0 hB :: (List.finRange (B - 1)).map (fun j =>
      Fin.mk (j.val + 1) (Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (Nat.le_of_eq (Nat.sub_add_cancel hB)))) := by
    cases B with
    | zero => cases hB
    | succ m =>
        rw [List.finRange_succ]; rfl
  rw [hblks, hfinB, List.map_cons, List.flatten_cons, List.map_map]
  have htail_nil : ((List.finRange (B - 1)).map
      (Function.comp (fun i : Fin B => (if f.run u = [] then [] else [f.run u]).getD i.val [])
        (fun j : Fin (B - 1) => Fin.mk (j.val + 1)
          (Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (Nat.le_of_eq (Nat.sub_add_cancel hB)))))).flatten = [] := by
    suffices h : forall xs : List (Fin (B - 1)),
        (xs.map (Function.comp (fun i : Fin B => (if f.run u = [] then [] else [f.run u]).getD i.val [])
          (fun j : Fin (B - 1) => Fin.mk (j.val + 1)
            (Nat.lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (Nat.le_of_eq (Nat.sub_add_cancel hB)))))).flatten = [] from
      h (List.finRange (B - 1))
    intro xs
    induction xs with
    | nil => rfl
    | cons _ xs ihx =>
        rw [List.map_cons, List.flatten_cons, ihx, List.append_nil]
        dsimp only [Function.comp_def]
        by_cases hnil : f.run u = []
        . simp [hnil, List.getD]
        . simp [hnil, List.getD]
  rw [htail_nil, List.append_nil]
  by_cases hnil : f.run u = []
  . simp [hnil, List.getD]
  . simp [hnil, List.getD]

-- Helper: canonical parent-class equality (`hpar_eq` for `lemma30_reduce_complete`).
private theorem canonical_parCls_fOutR_eq {Sigma Gamma D : Type} [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (E : EqualizingScheme f) (CF : ClassSystem (EquivF f)) (CS : ClassSystem (EquivSuffix f E))
    (u : Dataword Sigma D) (sigma : Sigma) (d : D) (c : Fin CS.reps.length) :
    let u_c := E.eqWord CF.reps[CF.repOf u]
    let tag := findDatumIdx? d (ifl f u)
    let d_can := canonTagDatum E tag
    let u' := u ++ [(sigma, d)]
    let u'_c := u_c ++ [(sigma, d_can)]
    let parCls := CS.repOf ([(sigma, d_can)] ++ permWord (E.perm u'_c).symm CS.reps[c])
    fOutR f u ([(sigma, d)] ++ permWord (E.perm u').symm CS.reps[c]) =
      fOutR f u (permWord (E.perm u).symm CS.reps[parCls]) := by
  intro u_c tag d_can u' u'_c parCls
  let pi : DataPerm D := match tag with
    | some _ => E.perm u
    | none => (DataPerm.swap (E.canon 0) ((E.perm u).toFun d)).comp (E.perm u)
  let pi_1 := pi.comp (E.perm u').symm
  let pi_2 := (E.perm u'_c).symm
  let pi_sw := pi_2.comp pi_1.symm
  have heq_u : EquivF f u CF.reps[CF.repOf u] := CF.repOf_spec u
  have heq_ifl_u : (ifl f u).length = (ifl f (E.eqWord u)).length := by
    simp [EqualizingScheme.eqWord, ifl_perm hinv]
  have heq_ifl_cu : ifl f u_c = ifl f (E.eqWord u) :=
    (eqWord_ifl_eq_of_equivF hinv E heq_u).symm
  have hlen_cu : (ifl f u_c).length = (ifl f u).length := by
    rw [heq_ifl_cu, <- heq_ifl_u]
  have hpi_basic : pi.toFun d = d_can /\
      (forall j (hj : j < (ifl f u).length), pi.toFun ((ifl f u)[j]'hj) = E.canon (j + 1)) /\
      (forall z, Vulnerable f z (E.eqWord u) -> (pi.comp (E.perm u).symm).invFun z = z) := by
    cases htag : tag with
    | some k =>
        have hk := (findDatumIdx?_eq_some_iff d (ifl f u) (nodup_ifl f u) k).mp htag
        have hpi_eq : pi = E.perm u := by simp [pi, htag]
        have hd_can : d_can = E.canon (k + 1) := by simp [d_can, htag, canonTagDatum]
        refine And.intro (by rw [hpi_eq, hd_can, <- hk.2]; exact E.perm_ifl u k hk.1)
          (And.intro (fun j hj => by rw [hpi_eq]; exact E.perm_ifl u j hj)
            (fun z _ => by simp [hpi_eq, DataPerm.comp, DataPerm.symm, (E.perm u).right_inv]))
    | none =>
        have hnd_mem : Not (LMem d (ifl f u)) := (findDatumIdx?_eq_none_iff d (ifl f u)).mp htag
        have hnd : Not (Influencing f d u) := fun h => hnd_mem (mem_ifl_of_influencing hinv hn h)
        let sw := DataPerm.swap (E.canon 0) ((E.perm u).toFun d)
        have hpi_eq : pi = sw.comp (E.perm u) := by simp [pi, htag, sw]
        have hd_can : d_can = E.canon 0 := by simp [d_can, htag, canonTagDatum]
        have hsw_fix : forall z, Influencing f z (E.eqWord u) -> sw.toFun z = z := by
          intro z hz
          have hzm := mem_ifl_of_influencing hinv hn hz
          cases List.getElem_of_mem hzm with | intro j hj =>
          have hzc : z = E.canon (j + 1) := by
            rw [<- hj.2]; exact eqWord_ifl_getElem hinv E u j hj.1
          have hne0 : Not (z = E.canon 0) := fun h => by
            rw [h] at hzc; cases E.canon_inj 0 (j + 1) hzc
          have hned : Not (z = (E.perm u).toFun d) := fun h => by
            rw [h] at hz
            exact hnd (Or.elim hz (fun hm => Or.inl ((memorable_perm_iff hinv (E.perm u) d u).mp hm))
              (fun hv => Or.inr ((vulnerable_perm_iff hinv (E.perm u) d u).mp hv)))
          exact DataPerm.swap_other hne0 hned
        refine And.intro (by rw [hpi_eq, hd_can]; exact DataPerm.swap_right _ _) (And.intro ?_ ?_)
        . intro j hj
          rw [hpi_eq]; change sw.toFun ((E.perm u).toFun ((ifl f u)[j]'hj)) = E.canon (j + 1)
          rw [E.perm_ifl u j hj]
          have hmem_eq : LMem (E.canon (j + 1)) (ifl f (E.eqWord u)) := by
            rw [<- eqWord_ifl_getElem hinv E u j (by rw [<- heq_ifl_u]; exact hj)]
            exact List.getElem_mem _
          exact hsw_fix _ (mem_ifl_iff.mp hmem_eq).2
        . intro z hz
          simp only [hpi_eq, DataPerm.comp, DataPerm.symm, (E.perm u).right_inv, sw, DataPerm.swap_invFun]
          exact hsw_fix z (Or.inr hz)
  have hpi_ifl : (ifl f u').map pi.toFun = ifl f u'_c := by
    cases exists_tracksInfl hinv hn E CF with | intro T hT =>
    have hT_u := hT u sigma d
    have hT_c := hT u_c sigma d_can
    dsimp only at hT_u hT_c
    have hrep_c : CF.repOf u_c = CF.repOf u := by
      have heq1 : EquivF f u_c CF.reps[CF.repOf u] := eqWord_equivF f E CF.reps[CF.repOf u]
      have heq2 : EquivF f u_c u := (lemma8_equivF_equivalence hinv).trans heq1
        ((lemma8_equivF_equivalence hinv).symm heq_u)
      exact (classSystem_repOf_eq_iff (lemma8_equivF_equivalence hinv) CF u_c u).mpr heq2
    have htag_c : findDatumIdx? d_can (ifl f u_c) = tag := by
      cases htag : tag with
      | some k =>
          have hk := (findDatumIdx?_eq_some_iff d (ifl f u) (nodup_ifl f u) k).mp htag
          have hkc : k < (ifl f u_c).length := by rw [hlen_cu]; exact hk.1
          have hdc : d_can = (ifl f u_c)[k]'hkc := by
            simp only [d_can, htag, canonTagDatum]
            exact (eqWord_ifl_getElem hinv E CF.reps[CF.repOf u] k hkc).symm
          rw [hdc]
          exact (findDatumIdx?_eq_some_iff _ (ifl f u_c) (nodup_ifl f u_c) k).mpr
            (Exists.intro hkc rfl)
      | none =>
          have hdc : d_can = E.canon 0 := by simp [d_can, htag, canonTagDatum]
          rw [hdc]
          exact (findDatumIdx?_eq_none_iff _ _).mpr (canon0_not_mem_ifl hinv E CF.reps[CF.repOf u])
    rw [hrep_c, htag_c] at hT_c
    rw [<- hT_u.2.1, <- hT_c.2.1, List.map_map]
    refine List.map_congr_left (fun s hs => ?_)
    cases s with
    | none => exact hpi_basic.1
    | some j =>
        have hj := hT_u.2.2.1 j hs
        have hjc : j < (ifl f u_c).length := by rw [hlen_cu]; exact hj
        simp only [Function.comp_def, resolveInflSlot, List.getD, List.getElem?_eq_getElem hj,
          List.getElem?_eq_getElem hjc, Option.getD_some]
        rw [hpi_basic.2.1 j hj]
        exact (eqWord_ifl_getElem hinv E CF.reps[CF.repOf u] j hjc).symm
  have hpi_props : pi.toFun d = d_can /\
      (ifl f u').map pi.toFun = ifl f u'_c /\
      (forall z, Vulnerable f z (E.eqWord u) -> (pi.comp (E.perm u).symm).invFun z = z) :=
    And.intro hpi_basic.1 (And.intro hpi_ifl hpi_basic.2.2)
  have hpi_sd : permWord pi [(sigma, d)] = [(sigma, d_can)] := by
    simp only [permWord, List.map_cons, List.map_nil, hpi_props.1]
  have hfix_U : forall z, Vulnerable f z (permWord pi u') -> pi_sw.toFun z = z := by
    intro z hz
    have hm := mem_ifl_of_influencing hinv hn (Or.inr hz)
    rw [ifl_perm hinv pi u'] at hm
    cases List.mem_map.mp hm with | intro x hx =>
    cases List.getElem_of_mem hx.1 with | intro i hi =>
    have hi_c : i < (ifl f u'_c).length := by
      rw [<- hpi_props.2.1, List.length_map]; exact hi.1
    have hz_c : (ifl f u'_c)[i]'hi_c = z := by
      have hm_eq := congrArg (fun xs : List D => xs[i]?) hpi_props.2.1
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hi.1),
        List.getElem?_eq_getElem hi_c] at hm_eq
      have hget := Option.some.inj hm_eq
      rw [List.getElem_map] at hget
      rw [<- hget, hi.2, hx.2]
    have hpi1_i : pi_1.toFun (E.canon (i + 1)) = z := by
      change pi.toFun ((E.perm u').invFun (E.canon (i + 1))) = z
      have he1 : (E.perm u').invFun (E.canon (i + 1)) = (ifl f u')[i]'hi.1 := by
        rw [<- E.perm_ifl u' i hi.1]; exact (E.perm u').left_inv _
      rw [he1, hi.2, hx.2]
    have hpi1s_z : pi_1.symm.toFun z = E.canon (i + 1) := by
      rw [<- hpi1_i]; exact pi_1.left_inv _
    have hpi2_i : pi_2.toFun (E.canon (i + 1)) = z := by
      change (E.perm u'_c).invFun (E.canon (i + 1)) = z
      have he2 : (E.perm u'_c).invFun (E.canon (i + 1)) = (ifl f u'_c)[i]'hi_c := by
        rw [<- E.perm_ifl u'_c i hi_c]; exact (E.perm u'_c).left_inv _
      rw [he2]; exact hz_c
    change pi_2.toFun (pi_1.symm.toFun z) = z
    rw [hpi1s_z, hpi2_i]
  have hsw_v : permWord pi_sw (permWord pi_1 CS.reps[c]) = permWord pi_2 CS.reps[c] := by
    simp [pi_sw, <- permWord_comp]
  have hR_u' : fOutR f (permWord pi u ++ [(sigma, d_can)]) (permWord pi_1 CS.reps[c]) =
      fOutR f (permWord pi u ++ [(sigma, d_can)]) (permWord pi_2 CS.reps[c]) := by
    have hpw : permWord pi u ++ [(sigma, d_can)] = permWord pi u' := by
      rw [<- hpi_sd, <- permWord_append]
    rw [hpw, <- hsw_v]
    exact (lemma42_perm_non_vuln (u := permWord pi u') (v := permWord pi_1 CS.reps[c])
      (fun z hz => hfix_U z hz)).symm
  have hR_u1 : fOutR f (permWord pi u) ([(sigma, d_can)] ++ permWord pi_1 CS.reps[c]) =
      fOutR f (permWord pi u) ([(sigma, d_can)] ++ permWord pi_2 CS.reps[c]) :=
    lemma43_part3 f hR_u'
  let v_can := [(sigma, d_can)] ++ permWord pi_2 CS.reps[c]
  let tau := pi.comp (E.perm u).symm
  have htau_u : permWord tau (E.eqWord u) = permWord pi u := by
    simp [tau, EqualizingScheme.eqWord, <- permWord_comp, permWord_symm_apply]
  have hR_tau : fOutR f (E.eqWord u) (permWord tau.symm v_can) = fOutR f (E.eqWord u) v_can :=
    lemma42_perm_non_vuln (u := E.eqWord u) (v := v_can) (fun z hz => hpi_props.2.2 z hz)
  have hR_par : fOutR f (E.eqWord u) v_can = fOutR f (E.eqWord u) CS.reps[parCls] :=
    CS.repOf_spec v_can u
  have hR_u2 : fOutR f (permWord pi u) v_can = fOutR f (permWord pi u) (permWord tau CS.reps[parCls]) := by
    have h1 := lemma38_fOutR_perm hinv tau (E.eqWord u) (permWord tau.symm v_can)
    have h2 := lemma38_fOutR_perm hinv tau (E.eqWord u) CS.reps[parCls]
    rw [htau_u, permWord_apply_symm] at h1
    rw [htau_u] at h2
    rw [<- h1, hR_tau, hR_par, h2]
  have hcomb : fOutR f (permWord pi u) ([(sigma, d_can)] ++ permWord pi_1 CS.reps[c]) =
      fOutR f (permWord pi u) (permWord tau CS.reps[parCls]) :=
    hR_u1.trans hR_u2
  have hL_perm := lemma38_fOutR_perm hinv pi u ([(sigma, d)] ++ permWord (E.perm u').symm CS.reps[c])
  have hR_perm := lemma38_fOutR_perm hinv pi u (permWord (E.perm u).symm CS.reps[parCls])
  rw [permWord_append, hpi_sd, permWord_comp] at hL_perm
  rw [permWord_comp] at hR_perm
  have heq_p : permFactored pi (fOutR f u ([(sigma, d)] ++ permWord (E.perm u').symm CS.reps[c])) =
      permFactored pi (fOutR f u (permWord (E.perm u).symm CS.reps[parCls])) := by
    rw [hL_perm, hR_perm]; exact hcomb
  simpa using congrArg (permFactored pi.symm) heq_p

/-- Translate a concrete middle-block origin triple `(g, d_out, _)` into an SSRT output atom:
    `.reg g (ptr[j])` if `d_out = canon (j + 1)`, or `.curr g` otherwise. -/
def tripleToOutAtom {Gamma D : Type} [DecidableEq D] {K B I : Nat}
    (canon : Nat -> D) (ptr : List (Fin I)) (t : OriginTriple Gamma D) :
    OutAtom Gamma (Fin I) (DVar K B) :=
  match (List.finRange ptr.length).find? (fun j => canon (j.val + 1) == t.2.1) with
  | some j => .reg t.1 (ptr[j])
  | none => .curr t.1

-- Helper: canonical register valuation matching `E.canon (k + 1)` on `q.ptr[k]` and `none` elsewhere.
private noncomputable def probeRegIfl {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] {f : Transduction Sigma Gamma D} {hinv : PermInvariant f}
    {hn : WithoutDataPeeking f} {CF : ClassSystem (EquivF f)} (E : EqualizingScheme f)
    (q : (ssrtIfl f hinv hn CF E).Q) : (ssrtIfl f hinv hn CF E).R -> Option D := fun r =>
  match findDatumIdx? r q.ptr with
  | some k => some (E.canon (k + 1))
  | none => none

-- Helper: canonical parent-class map for `(q, sigma, idx)`.
private noncomputable def constructParCls {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] {f : Transduction Sigma Gamma D} {hinv : PermInvariant f}
    {hn : WithoutDataPeeking f} (CF : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (q : (ssrtIfl f hinv hn CF E).Q)
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) (c : Fin CS.reps.length) :
    Fin CS.reps.length :=
  let u_c := E.eqWord CF.reps[q.cls]
  let d_c := E.canon idx.val
  let u'_c := u_c ++ [(sigma, d_c)]
  CS.repOf ([(sigma, d_c)] ++ permWord (E.perm u'_c).symm CS.reps[c])

-- Helper: canonical skeleton family for `(q, sigma, idx)`.
private noncomputable def constructSkel {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D) {hinv : PermInvariant f}
    {hn : WithoutDataPeeking f} (CF : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (q : (ssrtIfl f hinv hn CF E).Q)
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) (c : Fin CS.reps.length) :
    List (List NonRightSym) :=
  let u_c := E.eqWord CF.reps[q.cls]
  let d_c := E.canon idx.val
  let u'_c := u_c ++ [(sigma, d_c)]
  skelOfAll (fOutAll f u_c [(sigma, d_c)] (permWord (E.perm u'_c).symm CS.reps[c]))

-- Helper: `constructSkel` satisfies `SkelWF B`.
private theorem constructSkel_wf {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D) {hinv : PermInvariant f}
    {hn : WithoutDataPeeking f} (CF : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat)
    (hB_R : forall u v : Dataword Sigma D, (concreteFactoredBlocks (fOutR f u v)).length <= B)
    (hB_M : forall (u : Dataword Sigma D) (sigma : Sigma) (d : D) (v : Dataword Sigma D),
      (concreteFactoredBlocks (fOutMid f u [(sigma, d)] v)).length <= B)
    (q : (ssrtIfl f hinv hn CF E).Q) (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) :
    SkelWF B (constructSkel f CF E CS q sigma idx) := fun _ =>
  skelOfAll_wf_single f _ _ _ B (hB_R _ _) (hB_M _ _ _ _) (hB_R _ _)

-- Helper: intermediate variable update `ud1` before trimming.
private noncomputable def constructUd1 {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D) {hinv : PermInvariant f}
    {hn : WithoutDataPeeking f} (CF : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat)
    (q : (ssrtIfl f hinv hn CF E).Q) (T : ReducedDTree CS.reps.length B)
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1))
    (y : DVar CS.reps.length B) :
    List (OutAtom Gamma (ssrtIfl f hinv hn CF E).R (DVar CS.reps.length B)) :=
  if T.val.active y.1 then
    [.var y]
  else
    match (List.finRange CS.reps.length).find? (fun c => allocNewLeafId T.val c == y.1) with
    | some c =>
        let u_c := E.eqWord CF.reps[q.cls]
        let d_c := E.canon idx.val
        let u'_c := u_c ++ [(sigma, d_c)]
        let w_c := permWord (E.perm u'_c).symm CS.reps[c]
        let midBlk := (concreteOriginBlocks (fOutMid f u_c [(sigma, d_c)] w_c)).getD y.2.val []
        midBlk.map (tripleToOutAtom E.canon q.ptr)
    | none => []

-- Helper: `countVarInAtoms z (constructUd1 ... y) <= if y = z then 1 else 0`.
private theorem countVarInAtoms_constructUd1_le {Sigma Gamma D : Type} [FiniteAlpha Sigma]
    [DecidableEq Sigma] [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D)
    {hinv : PermInvariant f} {hn : WithoutDataPeeking f} (CF : ClassSystem (EquivF f))
    (E : EqualizingScheme f) (CS : ClassSystem (EquivSuffix f E)) (B : Nat)
    (q : (ssrtIfl f hinv hn CF E).Q) (T : ReducedDTree CS.reps.length B)
    (sigma : Sigma) (idx : Fin (q.ptr.length + 1)) (z y : DVar CS.reps.length B) :
    countVarInAtoms z (constructUd1 f CF E CS B q T sigma idx y) <=
      if y == z then 1 else 0 := by
  unfold constructUd1
  cases T.val.active y.1 with
  | true =>
      simp only [ite_true, countVarInAtoms, List.filter_cons, List.filter_nil]
      by_cases hyz : y = z
      . simp [hyz]
      . simp [hyz, beq_false_of_ne hyz]
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases (List.finRange CS.reps.length).find? (fun c => allocNewLeafId T.val c == y.1) with
      | none => exact Nat.zero_le _
      | some c =>
          suffices h0 : forall ws : OriginWord Gamma D,
              countVarInAtoms z (ws.map (tripleToOutAtom (K := CS.reps.length) (B := B) E.canon q.ptr)) = 0 by
            dsimp only
            exact Nat.le_trans (Nat.le_of_eq (h0 _)) (Nat.zero_le _)
          intro ws
          induction ws with
          | nil => rfl
          | cons t ts ih =>
              simp only [List.map_cons, countVarInAtoms, List.filter_cons, tripleToOutAtom] at ih |-
              cases (List.finRange q.ptr.length).find? (fun j => E.canon (j.val + 1) == t.2.1) with
              | none => exact ih
              | some _ => exact ih

-- Helper: `countVarInAtoms z (xs.flatMap g)` bounded by `(xs.filter (fun y => y == z)).length`
-- when each `g y` uses `z` at most `1_{y == z}`.
private theorem countVarInAtoms_flatMap_le {Gamma R X : Type} [DecidableEq X] [BEq X]
    (g : X -> List (OutAtom Gamma R X)) (z : X)
    (hle : forall y, countVarInAtoms z (g y) <= if y == z then 1 else 0) :
    forall xs : List X, countVarInAtoms z (xs.flatMap g) <= (xs.filter (fun y => y == z)).length
  | [] => Nat.le_refl 0
  | y :: xs => by
      simp only [List.flatMap_cons, List.filter_cons]
      rw [countVarInAtoms_append]
      have h1 := hle y
      have h2 := countVarInAtoms_flatMap_le g z hle xs
      cases hy : y == z with
      | false =>
          simp only [hy, Bool.false_eq_true, ite_false] at h1 |-
          have h10 : countVarInAtoms z (g y) = 0 := Nat.le_zero.mp h1
          rw [h10, Nat.zero_add]; exact h2
      | true =>
          simp only [hy, ite_true, List.length_cons] at h1 |-
          rw [Nat.add_comm (xs.filter (fun y => y == z)).length 1]
          exact Nat.add_le_add h1 h2

-- Helper: single transition of `Construction 31` for `(q, T, sigma, idx)`.
private noncomputable def mkConstructTransition {Sigma Gamma D : Type} [FiniteAlpha Sigma]
    [DecidableEq Sigma] [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D)
    (hinv : PermInvariant f) (hn : WithoutDataPeeking f) (CF : ClassSystem (EquivF f))
    (E : EqualizingScheme f) (CS : ClassSystem (EquivSuffix f E)) (B : Nat) (hB : 0 < B)
    (hB_R : forall u v : Dataword Sigma D, (concreteFactoredBlocks (fOutR f u v)).length <= B)
    (hB_M : forall (u : Dataword Sigma D) (sigma : Sigma) (d : D) (v : Dataword Sigma D),
      (concreteFactoredBlocks (fOutMid f u [(sigma, d)] v)).length <= B)
    (qT : Prod (ssrtIfl f hinv hn CF E).Q (ReducedDTree CS.reps.length B))
    (sigma : Sigma) (idx : Fin (qT.1.ptr.length + 1)) :
    SSRTTransition Sigma Gamma
      (Prod (ssrtIfl f hinv hn CF E).Q (ReducedDTree CS.reps.length B))
      (ssrtIfl f hinv hn CF E).R (DVar CS.reps.length B) :=
  let S_ifl := ssrtIfl f hinv hn CF E
  let parCls := constructParCls CF E CS qT.1 sigma idx
  let skel := constructSkel f CF E CS qT.1 sigma idx
  let T1 := extendDTree hB qT.2.val (isEmptyDTreeB qT.2.val) parCls skel
  let T2 := shortenDTree T1
  let T3 := trimDTree hB T2
  have hred3 : IsReducedDTree T3 :=
    (lemma30_reduce_isReduced CS.nonempty hB qT.2.property (isEmptyDTreeB_iff qT.2.val)
      parCls skel (constructSkel_wf f CF E CS B hB_R hB_M qT.1 sigma idx)).1
  let dstTree : ReducedDTree CS.reps.length B := Subtype.mk T3 hred3
  let iflStep := findTransition S_ifl.transitions qT.1 sigma (E.canon idx.val) (probeRegIfl E qT.1)
  { src := qT
    sym := sigma
    guard := iflBranchGuard qT.1.ptr idx
    dst := (match iflStep with | some t => t.dst | none => qT.1, dstTree)
    assignRegs := match iflStep with | some t => t.assignRegs | none => []
    ud := fun x => (trimUd T2 x).flatMap (constructUd1 f CF E CS B qT.1 qT.2 sigma idx) }

/-- `Construction 31`: full deterministic copyless SSRT implementing transduction `f` by lifting
    `ssrtIfl` with reduced dependency trees and simultaneous copyless variable updates. -/
noncomputable def ssrtConstruct {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D)
    (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (CF : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat) (hB : 0 < B)
    (hB_R : forall u v : Dataword Sigma D, (concreteFactoredBlocks (fOutR f u v)).length <= B)
    (hB_M : forall (u : Dataword Sigma D) (sigma : Sigma) (d : D) (v : Dataword Sigma D),
      (concreteFactoredBlocks (fOutMid f u [(sigma, d)] v)).length <= B) : SSRT Sigma Gamma :=
  let S_ifl := ssrtIfl f hinv hn CF E
  let K := CS.reps.length
  let states : List (Prod S_ifl.Q (ReducedDTree K B)) :=
    S_ifl.states.flatMap (fun q => (FiniteAlpha.elems (alpha := ReducedDTree K B)).map (fun T => (q, T)))
  let transitions := states.flatMap (fun qT =>
    (FiniteAlpha.elems (alpha := Sigma)).flatMap (fun sigma =>
      (List.finRange (qT.1.ptr.length + 1)).map (fun idx =>
        mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M qT sigma idx)))
  let q0 : Prod S_ifl.Q (ReducedDTree K B) := (S_ifl.q0, emptyReducedDTree CS.nonempty B)
  have hst_nd : states.Nodup := by
    refine nodup_flatMap_of_disjoint S_ifl.states_nodup (fun q _ => ?_) ?_
    . exact nodup_map_of_inj_on _ _ FiniteAlpha.elems_nodup (fun _ _ _ _ h => (Prod.mk.inj h).2)
    . intro q1 q2 p _ _ hne hm1 hm2
      cases List.mem_map.mp hm1 with | intro _ h1 =>
      cases List.mem_map.mp hm2 with | intro _ h2 =>
      exact hne (Prod.mk.inj (h1.2.trans h2.2.symm)).1
  { Q := Prod S_ifl.Q (ReducedDTree K B)
    R := S_ifl.R
    X := DVar K B
    decQ := inferInstance
    decR := S_ifl.decR
    decX := inferInstance
    states := states
    states_nodup := hst_nd
    mem_states := fun qT => by
      simp only [states, LMem, List.mem_flatMap, List.mem_map]
      exact Exists.intro qT.1 (And.intro (S_ifl.mem_states qT.1)
        (Exists.intro qT.2 (And.intro (FiniteAlpha.mem_elems qT.2) rfl)))
    regs := S_ifl.regs
    regs_nodup := S_ifl.regs_nodup
    mem_regs := S_ifl.mem_regs
    vars := FiniteAlpha.elems (alpha := DVar K B)
    vars_nodup := FiniteAlpha.elems_nodup
    mem_vars := FiniteAlpha.mem_elems
    q0 := q0
    q0_mem := by
      simp only [states, LMem, List.mem_flatMap, List.mem_map]
      exact Exists.intro q0.1 (And.intro (S_ifl.mem_states q0.1)
        (Exists.intro q0.2 (And.intro (FiniteAlpha.mem_elems q0.2) rfl)))
    output := fun qT =>
      if isEmptyDTreeB qT.2.val then some []
      else
        let th := findLeafOfCls qT.2.val (CS.repOf [])
        some (((List.finRange B).flatMap (fun i => urDTree qT.2.val th (qT.2.val.bl th i))).map .var)
    init_output_vars_only := fun atoms hatoms => by
      have hemp : isEmptyDTreeB q0.2.val = true :=
        (isEmptyDTreeB_iff (emptyDTree K B)).mpr (isEmptyDTree_emptyDTree K B)
      simp only [hemp, ite_true, Option.some.injEq] at hatoms
      subst atoms; intro _ ha; cases ha
    output_copyless := fun qT atoms x hatoms => by
      by_cases hemp : isEmptyDTreeB qT.2.val = true
      . simp only [hemp, ite_true, Option.some.injEq] at hatoms
        subst atoms; exact Nat.zero_le 1
      . simp only [eq_false hemp, ite_false, Option.some.injEq] at hatoms
        subst atoms
        have hfl := findLeafOfCls_spec qT.2.property.1 (fun h => hemp ((isEmptyDTreeB_iff _).mpr h)) (CS.repOf [])
        have hcnt : forall xs : List (DVar K B),
            countVarInAtoms (Gamma := Gamma) (R := S_ifl.R) x (xs.map .var) =
              (xs.filter (fun y => y == x)).length := by
          intro xs
          induction xs with
          | nil => rfl
          | cons y ys ih =>
              simp only [List.map_cons, countVarInAtoms, List.filter_cons] at ih |-
              by_cases hyx : y = x
              . simp [hyx, ih]
              . simp [hyx, beq_false_of_ne hyx, ih]
        rw [hcnt]
        exact count_urDTree_blocks_le_one qT.2.property.1 hfl.1 x
    transitions := transitions
    transitions_regs_mem := fun _ r _ _ => S_ifl.mem_regs r
    transitions_copyless := fun t z ht => by
      simp only [transitions, LMem, List.mem_flatMap, List.mem_map] at ht
      cases ht with | intro qT hqT =>
      cases hqT.2 with | intro sigma hsig =>
      cases hsig.2 with | intro idx hidx =>
      rw [<- hidx.2]
      let parCls := constructParCls CF E CS qT.1 sigma idx
      let skel := constructSkel f CF E CS qT.1 sigma idx
      let T1 := extendDTree hB qT.2.val (isEmptyDTreeB qT.2.val) parCls skel
      let T2 := shortenDTree T1
      have hwf2 : DTreeWF T2 :=
        (lemma30_reduce_isReduced CS.nonempty hB qT.2.property (isEmptyDTreeB_iff qT.2.val)
          parCls skel (constructSkel_wf f CF E CS B hB_R hB_M qT.1 sigma idx)).2
      unfold countVarInUpdate
      refine Nat.le_trans ?_ (trimUd_copyless hwf2 z)
      refine foldl_add_le _ _ (FiniteAlpha.elems (alpha := DVar K B)) (fun x _ => ?_)
      exact countVarInAtoms_flatMap_le (constructUd1 f CF E CS B qT.1 qT.2 sigma idx) z
        (countVarInAtoms_constructUd1_le f CF E CS B qT.1 qT.2 sigma idx z) (trimUd T2 x)
    deterministic := by
      intro D' _ i j hi hj hne hsrc hsym d regVal hgs
      let fQ := fun qT => (FiniteAlpha.elems (alpha := Sigma)).flatMap (fun sigma =>
        (List.finRange (qT.1.ptr.length + 1)).map (fun idx =>
          mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M qT sigma idx))
      have hsplit1 := flatMap_getElem_split states fQ (fun t1 t2 => t1.src = t2.src) hst_nd
        (fun q1 q2 t1 t2 _ _ ht1 ht2 hsame => by
          simp only [fQ, List.mem_flatMap, List.mem_map] at ht1 ht2
          cases ht1 with | intro _ hs1 => cases hs1.2 with | intro _ h1 =>
          cases ht2 with | intro _ hs2 => cases hs2.2 with | intro _ h2 =>
          rw [<- h1.2, <- h2.2] at hsame; exact hsame)
        hi hj (by simp only [bne_iff_ne, ne_eq] at hne; exact hne) hsrc
      cases hsplit1 with | intro qT hqT =>
      cases hqT.2 with | intro i1 hi1 => cases hi1 with | intro j1 hj1 =>
      cases hj1 with | intro hi1_lt hj1' => cases hj1' with | intro hj1_lt hq_rest =>
      let fS := fun sigma => (List.finRange (qT.1.ptr.length + 1)).map (fun idx =>
        mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M qT sigma idx)
      have hsym' : ((fQ qT)[i1]'hi1_lt).sym = ((fQ qT)[j1]'hj1_lt).sym := by
        rw [<- hq_rest.2.1, <- hq_rest.2.2]; exact hsym
      have hsplit2 := flatMap_getElem_split (FiniteAlpha.elems (alpha := Sigma)) fS
        (fun t1 t2 => t1.sym = t2.sym) FiniteAlpha.elems_nodup
        (fun s1 s2 t1 t2 _ _ ht1 ht2 hsame => by
          simp only [fS, List.mem_map] at ht1 ht2
          cases ht1 with | intro _ h1 => cases ht2 with | intro _ h2 =>
          rw [<- h1.2, <- h2.2] at hsame; exact hsame)
        hi1_lt hj1_lt hq_rest.1 hsym'
      cases hsplit2 with | intro sigma hs =>
      cases hs.2 with | intro i2 hi2 => cases hi2 with | intro j2 hj2 =>
      cases hj2 with | intro hi2_lt hj2' => cases hj2' with | intro hj2_lt hs_rest =>
      have hi2' : i2 < (List.finRange (qT.1.ptr.length + 1)).length := by simpa [fS] using hi2_lt
      have hj2' : j2 < (List.finRange (qT.1.ptr.length + 1)).length := by simpa [fS] using hj2_lt
      have ht_i : transitions[i]'hi = mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M qT sigma
          ((List.finRange (qT.1.ptr.length + 1))[i2]'hi2') := by
        rw [hq_rest.2.1, hs_rest.2.1]; simp [fS]
      have ht_j : transitions[j]'hj = mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M qT sigma
          ((List.finRange (qT.1.ptr.length + 1))[j2]'hj2') := by
        rw [hq_rest.2.2, hs_rest.2.2]; simp [fS]
      have hne_idx : Not ((List.finRange (qT.1.ptr.length + 1))[i2]'hi2' =
          (List.finRange (qT.1.ptr.length + 1))[j2]'hj2') := fun heq =>
        hs_rest.1 (getElem_inj_of_nodup (List.nodup_finRange _) hi2' hj2' heq)
      have hg1 := hgs.1; have hg2 := hgs.2
      rw [ht_i] at hg1; rw [ht_j] at hg2
      exact iflBranchGuard_disjoint qT.1.ptr _ _ hne_idx d regVal hg1 hg2 }

-- Helper: `evalAtoms` on `xs.map .var` always succeeds and returns `evalDVars val.var xs`.
private theorem evalAtoms_map_var {Gamma R X D : Type} (pos : Nat) (curData : Option D)
    (val : SSRTVal R X Gamma D) :
    forall xs : List X, evalAtoms pos curData val (xs.map OutAtom.var) = some (evalDVars val.var xs)
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, evalAtoms, evalAtoms_map_var pos curData val xs,
        evalDVars, List.flatten_cons]

-- Helper: `evalAtoms` over `xs.flatMap g` succeeds with `evalDVars fn xs`
-- whenever each `g y` evaluates to `some (fn y)`.
private theorem evalAtoms_flatMap {Gamma R X D : Type} (pos : Nat) (curData : Option D)
    (val : SSRTVal R X Gamma D) (g : X -> List (OutAtom Gamma R X))
    (fn : X -> OriginWord Gamma D)
    (heval : forall y, evalAtoms pos curData val (g y) = some (fn y)) :
    forall xs : List X, evalAtoms pos curData val (xs.flatMap g) = some (evalDVars fn xs)
  | [] => rfl
  | y :: xs => by
      simp only [List.flatMap_cons, evalAtoms_append, heval y,
        evalAtoms_flatMap pos curData val g fn heval xs,
        evalDVars, List.map_cons, List.flatten_cons]

-- Helper: convert a `findDatumIdx?` tag into a branch index in `Fin (m + 1)`.
private def idxOfTag (m : Nat) : Option Nat -> Fin (m + 1)
  | some k => if hk : k < m then Fin.mk (k + 1) (Nat.succ_lt_succ hk) else Fin.mk 0 (Nat.zero_lt_succ m)
  | none => Fin.mk 0 (Nat.zero_lt_succ m)

-- Helper: reverse (`snoc`) induction on lists.
private theorem list_snoc_rec {alpha : Type} (P : List alpha -> Prop)
    (hbase : P []) (hstep : forall xs x, P xs -> P (xs ++ [x])) : forall xs, P xs := by
  intro xs
  rw [<- List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact hbase
  | cons y ys ih => rw [List.reverse_cons]; exact hstep ys.reverse y ih

-- Helper: evaluate `ws.map (tripleToOutAtom canon ptr)` on a register valuation matching `iflW`.
private theorem evalAtoms_tripleToOutAtom {Gamma D : Type} [DecidableEq D] {K B I : Nat}
    (canon : Nat -> D) (ptr : List (Fin I)) (pi : DataPerm D)
    (pos : Nat) (hpos : Not (pos = 0)) (d : D) (d_c : D)
    (val : SSRTVal (Fin I) (DVar K B) Gamma D)
    (iflW : List D) (iflUc : List D)
    (hlen : ptr.length = iflW.length) (hlenUc : iflUc.length = ptr.length)
    (hreg : forall (k : Nat) (hk1 : k < ptr.length) (hk2 : k < iflW.length),
      val.reg (ptr[k]'hk1) = some (iflW[k]'hk2))
    (hpi_d : pi.toFun d = d_c)
    (hpi_ifl : forall (j : Nat) (hj : j < iflW.length), pi.toFun (iflW[j]'hj) = canon (j + 1))
    (huc_ifl : forall (j : Nat) (hj : j < iflUc.length), iflUc[j]'hj = canon (j + 1)) :
    forall ws : OriginWord Gamma D,
      (forall tr, LMem tr ws -> tr.2.1 = d_c \/ LMem tr.2.1 iflUc) ->
      evalAtoms pos (some d) val (ws.map (tripleToOutAtom (K := K) (B := B) canon ptr)) =
        some (ws.map (fun tr => (tr.1, pi.invFun tr.2.1, pos)))
  | [], _ => rfl
  | tr :: rest, hws => by
      have htr := hws tr (List.mem_cons_self ..)
      have iht := evalAtoms_tripleToOutAtom canon ptr pi pos hpos d d_c val iflW iflUc
        hlen hlenUc hreg hpi_d hpi_ifl huc_ifl rest
        (fun tr' htr' => hws tr' (List.mem_cons_of_mem _ htr'))
      simp only [List.map_cons, tripleToOutAtom]
      cases hfj : (List.finRange ptr.length).find? (fun j => canon (j.val + 1) == tr.2.1) with
      | some j =>
          dsimp only [evalAtoms]
          have hpred : canon (j.val + 1) = tr.2.1 :=
            beq_iff_eq.mp (List.find?_some (p := fun j : Fin ptr.length =>
              canon (j.val + 1) == tr.2.1) hfj)
          have hj_ifl : j.val < iflW.length := by rw [<- hlen]; exact j.isLt
          have hreg_j : val.reg (ptr[j]) = some (iflW[j.val]'hj_ifl) := hreg j.val j.isLt hj_ifl
          rw [hreg_j, iht]
          simp only [eq_false hpos, ite_false, Option.some.injEq, List.cons.injEq]
          refine And.intro ?_ trivial
          have hinv_d : pi.invFun tr.2.1 = iflW[j.val]'hj_ifl := by
            rw [<- hpred, <- hpi_ifl j.val hj_ifl]; exact pi.left_inv _
          rw [hinv_d]
      | none =>
          dsimp only [evalAtoms]
          rw [iht]
          have hnot_ifl : Not (LMem tr.2.1 iflUc) := by
            intro hm
            cases List.getElem_of_mem hm with | intro j hj =>
            have hj_ptr : j < ptr.length := by rw [<- hlenUc]; exact hj.1
            have hcj : canon (j + 1) = tr.2.1 := by rw [<- hj.2]; exact (huc_ifl j hj.1).symm
            have hnone := List.find?_eq_none.mp hfj (Fin.mk j hj_ptr) (List.mem_finRange _)
            exact hnone (beq_iff_eq.mpr hcj)
          have htr_dc : tr.2.1 = d_c := htr.resolve_right hnot_ifl
          simp only [eq_false hpos, ite_false, Option.some.injEq, List.cons.injEq]
          refine And.intro ?_ trivial
          have hinv_d : pi.invFun tr.2.1 = d := by rw [htr_dc, <- hpi_d]; exact pi.left_inv d
          rw [hinv_d]

/-- `Lemma 32`: on any input data word `u`, `ssrtConstruct` reaches `((q, T), val, |u|)` such that
    `q` and `val.reg` track `CF.repOf u` and `ifl f u`, and `(T.val, val.var)` is `DTreeComplete`
    for `u`. -/
theorem lemma32_ssrtConstruct {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [DecidableEq D] [Infinite D] (f : Transduction Sigma Gamma D)
    (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (CF : ClassSystem (EquivF f)) (E : EqualizingScheme f)
    (CS : ClassSystem (EquivSuffix f E)) (B : Nat) (hB : 0 < B)
    (hB_R : forall u v : Dataword Sigma D, (concreteFactoredBlocks (fOutR f u v)).length <= B)
    (hB_M : forall (u : Dataword Sigma D) (sigma : Sigma) (d : D) (v : Dataword Sigma D),
      (concreteFactoredBlocks (fOutMid f u [(sigma, d)] v)).length <= B)
    (u : Dataword Sigma D) :
    let S := ssrtConstruct f hinv hn CF E CS B hB hB_R hB_M
    Exists fun q : (ssrtIfl f hinv hn CF E).Q =>
    Exists fun T : ReducedDTree CS.reps.length B =>
    Exists fun val : SSRTVal S.R S.X Gamma D =>
      runSSRT S u = some ((q, T), val, u.length) /\
      q.cls = CF.repOf u /\
      q.ptr.length = (ifl f u).length /\
      (forall (k : Nat) (hk1 : k < q.ptr.length) (hk2 : k < (ifl f u).length),
        val.reg (q.ptr[k]'hk1) = some ((ifl f u)[k]'hk2)) /\
      DTreeComplete E CS B T.val val.var u := by
  intro S
  let S_ifl := ssrtIfl f hinv hn CF E
  let K := CS.reps.length
  refine list_snoc_rec (fun w =>
    Exists fun q : S_ifl.Q => Exists fun T : ReducedDTree K B =>
    Exists fun val : SSRTVal S.R S.X Gamma D =>
      runSSRT S w = some ((q, T), val, w.length) /\
      q.cls = CF.repOf w /\ q.ptr.length = (ifl f w).length /\
      (forall (k : Nat) (hk1 : k < q.ptr.length) (hk2 : k < (ifl f w).length),
        val.reg (q.ptr[k]'hk1) = some ((ifl f w)[k]'hk2)) /\
      DTreeComplete E CS B T.val val.var w) ?_ ?_ u
  . cases lemma12_ssrtIfl f hinv hn CF E [] with | intro q0 hq0 =>
    cases hq0 with | intro val0 hval0 =>
    have hq0_eq : q0 = S_ifl.q0 := by
      have h0 := hval0.1
      simp only [runSSRT, runSSRTFrom, Option.some.injEq] at h0
      exact (Prod.mk.inj h0).1.symm
    subst hq0_eq
    refine Exists.intro S_ifl.q0 (Exists.intro (emptyReducedDTree CS.nonempty B)
      (Exists.intro initSSRTVal (And.intro rfl (And.intro hval0.2.1 (And.intro hval0.2.2.1
        (And.intro (fun k hk1 hk2 => by
          have h0 := hval0.1
          simp only [runSSRT, runSSRTFrom, Option.some.injEq] at h0
          have hv0 : val0 = initSSRTVal := (Prod.mk.inj (Prod.mk.inj h0).2).1.symm
          rw [hv0] at hval0
          exact hval0.2.2.2 k hk1 hk2)
          (And.intro (emptyReducedDTree CS.nonempty B).property.1
            (Or.inl (And.intro rfl (isEmptyDTree_emptyDTree K B))))))))))
  . intro w sd ih
    cases sd with | mk sigma d =>
    cases ih with | intro q hq =>
    cases hq with | intro T hT =>
    cases hT with | intro val hval =>
    have hrun := hval.1
    have hcls : q.cls = CF.repOf w := hval.2.1
    have hlen : q.ptr.length = (ifl f w).length := hval.2.2.1
    have hreg := hval.2.2.2.1
    have hcomp := hval.2.2.2.2
    let tag := findDatumIdx? d (ifl f w)
    let idx0 : Fin (q.ptr.length + 1) := idxOfTag q.ptr.length tag
    let pi : DataPerm D := match tag with
      | some _ => E.perm w
      | none => (DataPerm.swap (E.canon 0) ((E.perm w).toFun d)).comp (E.perm w)
    have hidx0_canon : E.canon idx0.val = canonTagDatum E tag := by
      cases htag : tag with
      | some k =>
          have hk := ((findDatumIdx?_eq_some_iff d (ifl f w) (nodup_ifl f w) k).mp htag).1
          have hk_ptr : k < q.ptr.length := by rw [hlen]; exact hk
          simp only [idx0, htag, idxOfTag, hk_ptr, dite_true, canonTagDatum]
      | none => simp only [idx0, htag, idxOfTag, canonTagDatum]
    have hpi_spec : pi.toFun d = E.canon idx0.val /\
        (forall j (hj : j < (ifl f w).length), pi.toFun ((ifl f w)[j]'hj) = E.canon (j + 1)) := by
      cases htag : tag with
      | some k =>
          have hk := (findDatumIdx?_eq_some_iff d (ifl f w) (nodup_ifl f w) k).mp htag
          have hpi_eq : pi = E.perm w := by simp [pi, htag]
          refine And.intro ?_ (fun j hj => by rw [hpi_eq]; exact E.perm_ifl w j hj)
          rw [hidx0_canon, hpi_eq, <- hk.2]; simp only [htag, canonTagDatum]; exact E.perm_ifl w k hk.1
      | none =>
          have hnd : Not (LMem d (ifl f w)) := (findDatumIdx?_eq_none_iff d (ifl f w)).mp htag
          let sw := DataPerm.swap (E.canon 0) ((E.perm w).toFun d)
          have hpi_eq : pi = sw.comp (E.perm w) := by simp [pi, htag, sw]
          refine And.intro ?_ ?_
          . rw [hidx0_canon, hpi_eq]; simp only [htag, canonTagDatum]; exact DataPerm.swap_right _ _
          . intro j hj
            rw [hpi_eq]; change sw.toFun ((E.perm w).toFun ((ifl f w)[j]'hj)) = E.canon (j + 1)
            rw [E.perm_ifl w j hj]
            have hne0 : Not (E.canon (j + 1) = E.canon 0) := fun h => by cases E.canon_inj (j + 1) 0 h
            have hned : Not (E.canon (j + 1) = (E.perm w).toFun d) := fun h => by
              have h1 : (E.perm w).toFun ((ifl f w)[j]'hj) = (E.perm w).toFun d := by
                rw [E.perm_ifl w j hj]; exact h
              exact hnd (by rw [<- (E.perm w).toFun_inj h1]; exact List.getElem_mem hj)
            exact DataPerm.swap_other hne0 hned
    have hguard : evalGuard d val.reg (iflBranchGuard q.ptr idx0) = true := by
      cases htag : tag with
      | some k =>
          have hk := (findDatumIdx?_eq_some_iff d (ifl f w) (nodup_ifl f w) k).mp htag
          have hk_ptr : k < q.ptr.length := by rw [hlen]; exact hk.1
          have hidx_val : idx0.val = k + 1 := by simp only [idx0, htag, idxOfTag, hk_ptr, dite_true]
          unfold iflBranchGuard
          rw [hidx_val]
          simp only [hk_ptr, dite_true]
          refine (evalGuard_andGuardList d val.reg _).mpr (fun g hg => ?_)
          cases List.mem_map.mp hg with | intro j hj =>
          have hj_ifl : j.val < (ifl f w).length := by rw [<- hlen]; exact j.isLt
          rw [<- hj.2]
          have hreg_j : val.reg (q.ptr[j]) = some ((ifl f w)[j.val]'hj_ifl) :=
            hreg j.val j.isLt hj_ifl
          by_cases hjk : j.val = k
          . simp only [hjk, ite_true, evalGuard]
            rw [hreg_j]
            simp only [beq_iff_eq, <- hk.2]
            congr 1; exact hjk.symm
          . simp only [eq_false hjk, ite_false, evalGuard]
            rw [hreg_j]
            have hne_d : Not (d = (ifl f w)[j.val]'hj_ifl) := fun heq => by
              rw [<- hk.2] at heq
              exact hjk (getElem_inj_of_nodup (nodup_ifl f w) hk.1 hj_ifl heq).symm
            simp [bne, beq_false_of_ne hne_d]
      | none =>
          have hnd : Not (LMem d (ifl f w)) := (findDatumIdx?_eq_none_iff d (ifl f w)).mp htag
          have hidx_val : idx0.val = 0 := by simp only [idx0, htag, idxOfTag]
          unfold iflBranchGuard
          rw [hidx_val]
          refine (evalGuard_andGuardList d val.reg _).mpr (fun g hg => ?_)
          cases List.mem_map.mp hg with | intro r hr =>
          cases List.getElem_of_mem hr.1 with | intro j hj =>
          have hj_ifl : j < (ifl f w).length := by rw [<- hlen]; exact hj.1
          rw [<- hr.2]
          simp only [evalGuard]
          have hr_val : val.reg r = some ((ifl f w)[j]'hj_ifl) := by rw [<- hj.2]; exact hreg j hj.1 hj_ifl
          rw [hr_val]
          have hne_d : Not (d = (ifl f w)[j]'hj_ifl) := fun heq =>
            hnd (by rw [heq]; exact List.getElem_mem hj_ifl)
          simp [bne, beq_false_of_ne hne_d]
    let t : SSRTTransition Sigma Gamma S.Q S.R S.X :=
      mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M (q, T) sigma idx0
    have ht_mem : LMem t S.transitions := by
      change LMem (mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M (q, T) sigma idx0)
        (ssrtConstruct f hinv hn CF E CS B hB hB_R hB_M).transitions
      simp only [ssrtConstruct, LMem, List.mem_flatMap, List.mem_map]
      refine Exists.intro (q, T) (And.intro ?_ (Exists.intro sigma
        (And.intro (FiniteAlpha.mem_elems sigma) (Exists.intro idx0 (And.intro (List.mem_finRange idx0) rfl)))))
      exact Exists.intro q (And.intro (S_ifl.mem_states q)
        (Exists.intro T (And.intro (FiniteAlpha.mem_elems T) rfl)))
    let qT : S.Q := (q, T)
    have hfind : findTransition S.transitions qT sigma d val.reg = some t :=
      findTransition_eq_some_of_mem S ht_mem rfl rfl hguard
    let regClean : S_ifl.R -> Option D := fun r =>
      match @findDatumIdx? S_ifl.R S_ifl.decR r q.ptr with
      | some k => if hk : k < (ifl f w).length then some ((ifl f w)[k]'hk) else none
      | none => none
    have hregClean_spec : forall (k : Nat) (hk1 : k < q.ptr.length) (hk2 : k < (ifl f w).length),
        regClean (q.ptr[k]'hk1) = some ((ifl f w)[k]'hk2) := by
      intro k hk1 hk2
      have hf : @findDatumIdx? S_ifl.R S_ifl.decR (q.ptr[k]'hk1) q.ptr = some k :=
        (findDatumIdx?_eq_some_iff _ q.ptr q.ptr_nodup k).mpr (Exists.intro hk1 rfl)
      dsimp only [regClean]; rw [hf]; simp only [hk2, dite_true]
    have hregClean_perm : (fun r => Option.map pi.toFun (regClean r)) = probeRegIfl E q := by
      funext r
      cases hf : @findDatumIdx? S_ifl.R S_ifl.decR r q.ptr with
      | none =>
          dsimp only [regClean, probeRegIfl]
          rw [hf]; rfl
      | some k =>
          have hk1 := ((findDatumIdx?_eq_some_iff r q.ptr q.ptr_nodup k).mp hf).1
          have hk2 : k < (ifl f w).length := by rw [<- hlen]; exact hk1
          dsimp only [regClean, probeRegIfl]
          rw [hf]; simp only [hk2, dite_true, Option.map_some, hpi_spec.2 k hk2]
    have hifl_step := ssrtIfl_step_spec f hinv hn CF E q { reg := regClean, var := Empty.elim }
      w sigma d hcls hlen hregClean_spec
    cases hifl_step with | intro q' hq' =>
    cases hq' with | intro val'_clean hval'_clean =>
    have hfind_clean : Exists fun t_c =>
        findTransition S_ifl.transitions q sigma d regClean = some t_c /\
        t_c.dst = q' /\
        (forall r, val'_clean.reg r = if memListB r t_c.assignRegs then some d else regClean r) := by
      have hst := hval'_clean.1
      unfold stepSSRT at hst
      cases hft : findTransition S_ifl.transitions q sigma d regClean with
      | none => rw [hft] at hst; cases hst
      | some t_c =>
          rw [hft] at hst
          dsimp only [S_ifl, ssrtIfl, allVarsDefinedB] at hst
          simp only [List.all_nil, ite_true, applyTransition, Option.some.injEq] at hst
          refine Exists.intro t_c (And.intro rfl (And.intro (Prod.mk.inj hst).1 (fun r => ?_)))
          have hrv := congrArg (fun v : SSRTVal S_ifl.R S_ifl.X Gamma D => v.reg r)
            (Prod.mk.inj (Prod.mk.inj hst).2).1
          exact hrv.symm
    cases hfind_clean with | intro t_c ht_c =>
    have hfind_probe : findTransition S_ifl.transitions q sigma (E.canon idx0.val) (probeRegIfl E q) = some t_c := by
      rw [<- hpi_spec.1, <- hregClean_perm, findTransition_perm]
      exact ht_c.1
    have htdst : t.dst.1 = q' := by
      change (mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M (q, T) sigma idx0).dst.1 = q'
      dsimp only [mkConstructTransition]
      change (match findTransition S_ifl.transitions q sigma (E.canon idx0.val) (probeRegIfl E q) with
        | some t0 => t0.dst | none => q) = q'
      rw [hfind_probe]; exact ht_c.2.1
    have htassign : t.assignRegs = t_c.assignRegs := by
      change (mkConstructTransition f hinv hn CF E CS B hB hB_R hB_M (q, T) sigma idx0).assignRegs = t_c.assignRegs
      dsimp only [mkConstructTransition]
      change (match findTransition S_ifl.transitions q sigma (E.canon idx0.val) (probeRegIfl E q) with
        | some t0 => t0.assignRegs | none => []) = t_c.assignRegs
      rw [hfind_probe]
    let u_rep := CF.reps[CF.repOf w]
    let u_c := E.eqWord u_rep
    let d_c := E.canon idx0.val
    let u' := w ++ [(sigma, d)]
    let u'_c := u_c ++ [(sigma, d_c)]
    let parCls := constructParCls CF E CS q sigma idx0
    let skel := constructSkel f CF E CS q sigma idx0
    let T1 := extendDTree hB T.val (isEmptyDTreeB T.val) parCls skel
    let T2 := shortenDTree T1
    let valVar1 : DVar K B -> OriginWord Gamma D := fun y =>
      if T.val.active y.1 then val.var y
      else match (List.finRange K).find? (fun c => allocNewLeafId T.val c == y.1) with
        | some c =>
            (concreteOriginBlocks (fOutMid f w [(sigma, d)] (permWord (E.perm u').symm CS.reps[c]))).getD y.2.val []
        | none => []
    have huc_q : E.eqWord CF.reps[q.cls] = u_c :=
      congrArg (fun c : Fin CF.reps.length => E.eqWord CF.reps[c]) hcls
    have hlen_uc : u_c.length = u_rep.length := permWord_length ..
    have heval_ud1 : forall y : DVar K B,
        evalAtoms (w.length + 1) (some d) val (constructUd1 f CF E CS B q T sigma idx0 y) =
          some (valVar1 y) := by
      intro y
      unfold constructUd1
      dsimp only [valVar1]
      cases hact : T.val.active y.1 with
      | true =>
          simp only [ite_true, evalAtoms, List.append_nil]
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hfc : (List.finRange K).find? (fun c => allocNewLeafId T.val c == y.1) with
          | none => rfl
          | some c =>
              let w_c := permWord (E.perm u'_c).symm CS.reps[c]
              let midBlk := (concreteOriginBlocks (fOutMid f u_c [(sigma, d_c)] w_c)).getD y.2.val []
              have hmid_eq : (concreteOriginBlocks (fOutMid f w [(sigma, d)]
                  (permWord (E.perm u').symm CS.reps[c]))).getD y.2.val [] =
                  midBlk.map (fun tr => (tr.1, pi.invFun tr.2.1, w.length + 1)) := by
                have hrep_c : CS.repOf (permWord (E.perm u') (permWord (E.perm u').symm CS.reps[c])) = c := by
                  rw [permWord_apply_symm]
                  exact classSystem_repOf_reps (lemma16_equivSuffix_equivalence f E) CS c
                have h20 : fOutMid f w [(sigma, d)] (permWord (E.perm u').symm CS.reps[c]) =
                    permFactored pi.symm (shiftFactored ((w.length : Int) - (u_rep.length : Int))
                      (fOutMid f u_c [(sigma, d_c)] w_c)) := by
                  cases htag : tag with
                  | some k =>
                      have hk := (findDatumIdx?_eq_some_iff d (ifl f w) (nodup_ifl f w) k).mp htag
                      have hpi_eq : pi = E.perm w := by simp [pi, htag]
                      have hdc_eq : d_c = E.canon (k + 1) := by
                        change E.canon idx0.val = E.canon (k + 1)
                        rw [hidx0_canon]; simp [htag, canonTagDatum]
                      have h20i : fOutMid f w [(sigma, d)] (permWord (E.perm u').symm CS.reps[c]) =
                          permFactored (E.perm w).symm (shiftFactored ((w.length : Int) - (u_rep.length : Int))
                            (fOutMid f u_c [(sigma, E.canon (k + 1))]
                              (permWord (E.perm (u_c ++ [(sigma, E.canon (k + 1))])).symm
                                CS.reps[CS.repOf (permWord (E.perm u') (permWord (E.perm u').symm CS.reps[c]))]))) := by
                        have hgen : forall x : D, x = (ifl f w)[k]'hk.1 ->
                            fOutMid f w [(sigma, x)] (permWord (E.perm (w ++ [(sigma, x)])).symm CS.reps[c]) =
                            permFactored (E.perm w).symm (shiftFactored ((w.length : Int) - (u_rep.length : Int))
                              (fOutMid f u_c [(sigma, E.canon (k + 1))]
                                (permWord (E.perm (u_c ++ [(sigma, E.canon (k + 1))])).symm
                                  CS.reps[CS.repOf (permWord (E.perm (w ++ [(sigma, x)]))
                                    (permWord (E.perm (w ++ [(sigma, x)])).symm CS.reps[c]))]))) := by
                          intro x hx; subst x
                          exact lemma20_fOutMid_infl hinv hn E CF CS w sigma hk.1 _
                        exact hgen d hk.2.symm
                      rw [hpi_eq]
                      have h1 := h20i.trans (congrArg (fun p : Fin CS.reps.length =>
                        permFactored (E.perm w).symm (shiftFactored ((w.length : Int) - (u_rep.length : Int))
                          (fOutMid f u_c [(sigma, E.canon (k + 1))]
                            (permWord (E.perm (u_c ++ [(sigma, E.canon (k + 1))])).symm CS.reps[p])))) hrep_c)
                      exact h1.trans (by simp only [u'_c, w_c, hdc_eq])
                  | none =>
                      have hnd : Not (LMem d (ifl f w)) := (findDatumIdx?_eq_none_iff d (ifl f w)).mp htag
                      have h20f := lemma20_fOutMid_fresh hinv hn E CF CS w sigma hnd
                        (permWord (E.perm u').symm CS.reps[c])
                      have hpi_eq : pi = (DataPerm.swap (E.canon 0) ((E.perm w).toFun d)).comp (E.perm w) := by
                        simp [pi, htag]
                      have hdc_eq : d_c = E.canon 0 := by
                        change E.canon idx0.val = E.canon 0
                        rw [hidx0_canon]; simp [htag, canonTagDatum]
                      rw [hpi_eq]
                      have h1 := h20f.trans (congrArg (fun p : Fin CS.reps.length =>
                        permFactored ((DataPerm.swap (E.canon 0) ((E.perm w).toFun d)).comp (E.perm w)).symm
                          (shiftFactored ((w.length : Int) - (u_rep.length : Int))
                            (fOutMid f u_c [(sigma, E.canon 0)]
                              (permWord (E.perm (u_c ++ [(sigma, E.canon 0)])).symm CS.reps[p])))) hrep_c)
                      exact h1.trans (by simp only [u'_c, w_c, hdc_eq])
                rw [h20]
                exact concreteOriginBlocks_shift_perm_mid f hn pi w u_c sigma d_c w_c u_rep.length
                  hlen_uc y.2.val
              dsimp only
              rw [hmid_eq]
              have huc_ifl_len : (ifl f u_c).length = q.ptr.length := by
                have heq_cu : ifl f u_c = ifl f (E.eqWord w) :=
                  (eqWord_ifl_eq_of_equivF hinv E (CF.repOf_spec w)).symm
                rw [heq_cu, hlen]; simp [EqualizingScheme.eqWord, ifl_perm hinv]
              have hmid_mem : forall tr, LMem tr midBlk -> tr.2.1 = d_c \/ LMem tr.2.1 (ifl f u_c) := by
                intro tr htr
                by_cases hylt : y.2.val < (concreteOriginBlocks (fOutMid f u_c [(sigma, d_c)] w_c)).length
                . have hblk_eq : midBlk = (concreteOriginBlocks (fOutMid f u_c [(sigma, d_c)] w_c))[y.2.val]'hylt := by
                    simp only [midBlk, List.getD, List.getElem?_eq_getElem hylt, Option.getD_some]
                  rw [hblk_eq] at htr
                  exact mem_concreteOriginBlocks_fOutMid_data hinv hn (List.getElem_mem hylt) htr
                . have hnil : midBlk = [] := by
                    simp only [midBlk, List.getD, List.getElem?_eq_none (Nat.not_lt.mp hylt), Option.getD_none]
                  rw [hnil] at htr; cases htr
              have huc_rew : E.eqWord CF.reps[q.cls] = u_c := huc_q
              have hmid_q : (concreteOriginBlocks (fOutMid f (E.eqWord CF.reps[q.cls]) [(sigma, E.canon idx0.val)]
                  (permWord (E.perm (E.eqWord CF.reps[q.cls] ++ [(sigma, E.canon idx0.val)])).symm CS.reps[c]))).getD
                  y.2.val [] = midBlk := by
                simp only [huc_rew, midBlk, w_c, u'_c, d_c]
              rw [hmid_q]
              exact evalAtoms_tripleToOutAtom E.canon q.ptr pi (w.length + 1) (Nat.succ_ne_zero w.length)
                d d_c val (ifl f w) (ifl f u_c) hlen huc_ifl_len hreg hpi_spec.1 hpi_spec.2
                (fun j hj => eqWord_ifl_getElem hinv E u_rep j hj) midBlk hmid_mem
    have heval_ud : forall x : DVar K B,
        evalAtoms (w.length + 1) (some d) val (t.ud x) = some (evalDVars valVar1 (trimUd T2 x)) := by
      intro x
      exact evalAtoms_flatMap (w.length + 1) (some d) val
        (constructUd1 f CF E CS B q T sigma idx0) valVar1 heval_ud1 (trimUd T2 x)
    have hall_def : allVarsDefinedB S.vars w.length d val t.ud = true := by
      unfold allVarsDefinedB
      refine List.all_eq_true.mpr (fun x _ => ?_)
      rw [heval_ud x]; rfl
    have hstep : stepSSRT S (qT, val, w.length) (sigma, d) =
        some (applyTransition t w.length d val) := by
      simp only [stepSSRT, hfind, hall_def, ite_true]
    let val' : SSRTVal S.R S.X Gamma D := (applyTransition t w.length d val).2.1
    have hval'_reg : forall (j : Nat) (hj1 : j < q'.ptr.length) (hj2 : j < (ifl f u').length),
        val'.reg (q'.ptr[j]'hj1) = some ((ifl f u')[j]'hj2) := by
      intro j hj1 hj2
      have hcl := hval'_clean.2.2.2 j hj1 hj2
      have hrc := ht_c.2.2 (q'.ptr[j]'hj1)
      have hv' : val'.reg (q'.ptr[j]'hj1) =
          if @memListB S_ifl.R S_ifl.decR (q'.ptr[j]'hj1) t_c.assignRegs then some d else val.reg (q'.ptr[j]'hj1) := by
        dsimp only [val', applyTransition]
        change (if @memListB S_ifl.R S_ifl.decR (q'.ptr[j]'hj1) t.assignRegs
          then some d else val.reg (q'.ptr[j]'hj1)) = _
        rw [htassign]
      rw [hv']
      by_cases hm : @memListB S_ifl.R S_ifl.decR (q'.ptr[j]'hj1) t_c.assignRegs = true
      . rw [hm] at hrc |-
        simp only [ite_true] at hrc |-
        rw [<- hrc]; exact hcl
      . simp only [eq_false hm, ite_false] at hrc |-
        rw [hrc] at hcl
        cases hfr : @findDatumIdx? S_ifl.R S_ifl.decR (q'.ptr[j]'hj1) q.ptr with
        | none =>
            have hcl_none : regClean (q'.ptr[j]'hj1) = none := by
              dsimp only [regClean]; rw [hfr]
            rw [hcl_none] at hcl; cases hcl
        | some m =>
            have hfr' : findDatumIdx? (q'.ptr[j]'hj1) q.ptr = some m := hfr
            have hm_spec := (findDatumIdx?_eq_some_iff _ q.ptr q.ptr_nodup m).mp hfr'
            have hm_ifl : m < (ifl f w).length := by rw [<- hlen]; exact hm_spec.1
            have hreg_eq : val.reg (q'.ptr[j]'hj1) = some ((ifl f w)[m]'hm_ifl) := by
              rw [<- hm_spec.2]; exact hreg m hm_spec.1 hm_ifl
            have hcl_eq : regClean (q'.ptr[j]'hj1) = some ((ifl f w)[m]'hm_ifl) := by
              dsimp only [regClean]; rw [hfr]; simp only [hm_ifl, dite_true]
            rw [hreg_eq, <- hcl_eq]; exact hcl
    have hval'_var : val'.var = fun x => evalDVars valVar1 (trimUd T2 x) := by
      funext x
      dsimp only [val', applyTransition]
      rw [heval_ud x]
    have hskel_eq : forall c : Fin K,
        skel c = skelOfAll (fOutAll f w [(sigma, d)] (permWord (E.perm u').symm CS.reps[c])) := by
      intro c
      have h20 := (lemma20_fOutAll_eq hinv hn E CF CS w sigma d (permWord (E.perm u').symm CS.reps[c])).1
      have hrep_c : CS.repOf (permWord (E.perm u') (permWord (E.perm u').symm CS.reps[c])) = c := by
        rw [permWord_apply_symm]
        exact classSystem_repOf_reps (lemma16_equivSuffix_equivalence f E) CS c
      have h20' := h20.trans (congrArg (fun p : Fin CS.reps.length =>
        fOutAll f u_c [(sigma, canonTagDatum E tag)]
          (permWord (E.perm (u_c ++ [(sigma, canonTagDatum E tag)])).symm CS.reps[p])) hrep_c)
      unfold skel constructSkel
      dsimp only
      rw [huc_q, hidx0_canon]
      exact congrArg skelOfAll h20'.symm
    have hpar_eq : Not (w = []) -> forall c : Fin K,
        concreteOriginBlocks (fOutR f w ([(sigma, d)] ++ permWord (E.perm u').symm CS.reps[c])) =
        concreteOriginBlocks (fOutR f w (permWord (E.perm w).symm CS.reps[parCls c])) := by
      intro _ c
      have hpc := canonical_parCls_fOutR_eq hinv hn E CF CS w sigma d c
      dsimp only at hpc
      have hpar_eq_c : parCls c = CS.repOf ([(sigma, canonTagDatum E tag)] ++
          permWord (E.perm (u_c ++ [(sigma, canonTagDatum E tag)])).symm CS.reps[c]) := by
        unfold parCls constructParCls
        simp only [huc_q, hidx0_canon]
      exact (congrArg concreteOriginBlocks hpc).trans
        (congrArg (fun p : Fin CS.reps.length =>
          concreteOriginBlocks (fOutR f w (permWord (E.perm w).symm CS.reps[p]))) hpar_eq_c.symm)
    have hval_old : forall u0, T.val.active u0 = true -> forall s : Fin (B * B + B),
        valVar1 (u0, s) = val.var (u0, s) := fun u0 hu0 s => by simp [valVar1, hu0]
    have hval_new : forall (c : Fin K) (k : Nat) (hk : k < B * B + B),
        valVar1 (allocNewLeafId T.val c, Fin.mk k hk) =
          (concreteOriginBlocks (fOutMid f w [(sigma, d)]
            (permWord (E.perm u').symm CS.reps[c]))).getD k [] := by
      intro c k hk
      have halloc := allocNewLeafId_spec T.property.2.1
      have hfind_c : (List.finRange K).find?
          (fun c' => allocNewLeafId T.val c' == allocNewLeafId T.val c) = some c := by
        cases hf : (List.finRange K).find? (fun c' => allocNewLeafId T.val c' == allocNewLeafId T.val c) with
        | none =>
            exfalso
            exact List.find?_eq_none.mp hf c (List.mem_finRange c) (beq_iff_eq.mpr rfl)
        | some c' =>
            have hp : allocNewLeafId T.val c' = allocNewLeafId T.val c :=
              beq_iff_eq.mp (List.find?_some (p := fun c' : Fin K =>
                allocNewLeafId T.val c' == allocNewLeafId T.val c) hf)
            exact congrArg some (halloc.2 c' c hp)
      simp only [valVar1, halloc.1 c, Bool.false_eq_true, ite_false, hfind_c]
    have hred_comp := lemma30_reduce_complete E CS B hB T.property hcomp sigma d
      (isEmptyDTreeB_iff T.val) parCls skel (constructSkel_wf f CF E CS B hB_R hB_M q sigma idx0)
      hskel_eq hpar_eq hval_old hval_new
    refine Exists.intro q' (Exists.intro t.dst.2 (Exists.intro val'
      (And.intro ?_ (And.intro hval'_clean.2.1 (And.intro hval'_clean.2.2.1 (And.intro hval'_reg ?_))))))
    . simp only [runSSRT] at hrun |-
      have hrun' : runSSRTFrom S (S.q0, initSSRTVal, 0) w = some (qT, val, w.length) := hrun
      rw [runSSRTFrom_append, hrun']
      dsimp only [runSSRTFrom]
      rw [hstep]
      have hdst_eq : (applyTransition t w.length d val).1 = ((q', t.dst.2) : S.Q) := by
        simp only [applyTransition]; exact Prod.ext htdst rfl
      have hlen_app : (w ++ [(sigma, d)]).length = w.length + 1 := by simp
      rw [hlen_app, <- hdst_eq]; rfl
    . rw [hval'_var]
      exact hred_comp.2

/-- Reverse direction of `Theorem 9`: every data word transduction `f` that is permutation-invariant,
    without data peeking, has linear blow-up, and has finite-index prefix congruence `EquivF f`
    is implemented by a deterministic copyless SSRT (`ssrtConstruct`). -/
theorem theorem9_reverse {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [FiniteAlpha Gamma] [DecidableEq Gamma] [DecidableEq D] [Infinite D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (hn : WithoutDataPeeking f)
    (hlb : LinearBlowup f) (hfinF : FiniteIndex (EquivF f)) :
    Exists fun S : SSRT Sigma Gamma => SSRTImplements S f := by
  let CF := classSystemOfFiniteIndex (lemma8_equivF_equivalence hinv) hfinF
  cases exists_equalizingScheme f with | intro E =>
  have hfinS := lemma16_equivSuffix_finiteIndex hinv hn hlb hfinF E
  let CS := classSystemOfFiniteIndex (lemma16_equivSuffix_equivalence f E) hfinS
  cases lemma18_block_bounds hinv hn hlb hfinF E with | intro B hB_spec =>
  let S := ssrtConstruct f hinv hn CF E CS B hB_spec.1 hB_spec.2.1 hB_spec.2.2.1
  refine Exists.intro S (fun u => ?_)
  cases lemma32_ssrtConstruct f hinv hn CF E CS B hB_spec.1 hB_spec.2.1 hB_spec.2.2.1 u with
  | intro q hq =>
  cases hq with | intro T hT =>
  cases hT with | intro val hval =>
  have hrun_u : runSSRT S u = some (((q, T) : S.Q), val, u.length) := hval.1
  unfold runSSRTFull
  rw [hrun_u]
  dsimp only [evalSSRTOutput]
  have hcomp := hval.2.2.2.2
  rcases hcomp.2 with hnil | hne
  . have hemp : isEmptyDTreeB T.val = true := (isEmptyDTreeB_iff T.val).mpr hnil.2
    have hout : S.output ((q, T) : S.Q) = some [] := by simp [S, ssrtConstruct, hemp]
    rw [hout, hnil.1, withoutDataPeeking_nil hn]; rfl
  . have hne_T : Not (isEmptyDTree T.val) := by
      intro hemp
      cases hne.2 (Fin.mk 0 CS.nonempty) with | intro th hth =>
      have h0 := hemp.2.2 th
      rw [hth.2.1] at h0; cases h0.2.1
    have hemp_f : isEmptyDTreeB T.val = false :=
      Bool.eq_false_iff.mpr (fun h => hne_T ((isEmptyDTreeB_iff T.val).mp h))
    let cEps := CS.repOf []
    let th := findLeafOfCls T.val cEps
    have hout : S.output ((q, T) : S.Q) =
        some (((List.finRange B).flatMap (fun i => urDTree T.val th (T.val.bl th i))).map .var) := by
      simp [S, ssrtConstruct, hemp_f, cEps, th]
    rw [hout]
    dsimp only
    refine (evalAtoms_map_var (X := DVar CS.reps.length B)
      u.length (Option.map Prod.snd (List.getLast? u)) val _).trans ?_
    congr 1
    have hfl := findLeafOfCls_spec T.property.1 hne_T cEps
    cases hne.2 cEps with | intro th0 hth0 =>
    have htheq : th0 = th := hfl.2.2 th0 hth0.1 hth0.2.1
    subst th0
    let valVar : DVar CS.reps.length B -> OriginWord Gamma D := val.var
    have hflat_eval : evalDVars valVar ((List.finRange B).flatMap (fun i => urDTree T.val th (T.val.bl th i))) =
        ((List.finRange B).map (fun i => evalDVars valVar (urDTree T.val th (T.val.bl th i)))).flatten := by
      suffices h : forall is : List (Fin B),
          evalDVars valVar (is.flatMap (fun i => urDTree T.val th (T.val.bl th i))) =
            (is.map (fun i => evalDVars valVar (urDTree T.val th (T.val.bl th i)))).flatten from
        h (List.finRange B)
      intro is
      induction is with
      | nil => rfl
      | cons i is ihis =>
          simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, evalDVars_append, ihis]
    have hcongr : (List.finRange B).map (fun i => evalDVars valVar (urDTree T.val th (T.val.bl th i))) =
        (List.finRange B).map (fun i => (concreteOriginBlocks (fOutR f u [])).getD i.val []) := by
      refine List.map_congr_left (fun i _ => ?_)
      rw [hth0.2.2 i]
      have hsuf : EquivSuffix f E [] CS.reps[cEps] := CS.repOf_spec []
      have hfr := equivSuffix_fOutR_unequalized hinv E hsuf u
      have hnil_p : permWord (E.perm u).symm ([] : Dataword Sigma D) = [] := rfl
      rw [hnil_p] at hfr
      rw [<- hfr]
    exact hflat_eval.trans ((congrArg List.flatten hcongr).trans (concreteOriginBlocks_fOutR_nil f u B hB_spec.1))

end SSRTConstructionFull

end PNP.Praveen20
